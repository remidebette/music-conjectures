# /// script
# requires-python = ">=3.11"
# dependencies = ["highspy>=1.7", "numpy>=1.26", "ortools>=9.10"]
# ///
"""K onsets on N pulses by the pair counts: contradictory sets of orders, learned from refuted choices.

The conditions are those of `fuglede_case_tree.py`, which splits on the orders one by one. Here a solver
chooses all the orders that occur, on both sides, under the rule on the powers of primes and the clauses found so
far; a linear program on one side refutes the choice; a smallest contradictory part of it is a new clause;
and so on until no choice is left. A clause whose certificate does not use that the side does not tile holds
for both sides, and is added twice. Floating point: nothing here is trusted. `fuglede_pair_steps.py` finds exact
certificates and writes the Lean file.

    uv run scripts/fuglede_pair_clauses.py 1008 84 [--jobs 8] [--limit 7200] [--shorten 600]

writes out/pair_clauses_N_K.json after each round (a run starts from what is there), a list of
[clause, side of the certificate, whether it uses the clauses "some order of a standard set occurs"]; a clause is a list
of [side, order, occurs].
"""
import argparse
import json
import random
import time
from multiprocessing import Pool
from pathlib import Path

import highspy
import numpy as np
from fuglede_case_tree import Problem
from ortools.sat.python import cp_model

INF = highspy.kHighsInf
OTHER = {"A": "B", "B": "A"}


class Rows:
    """The inequalities c . x >= b (or = b) of one side, each with the orders that must be absent on
    this side and the lists of orders of which one must occur on the other side."""

    def __init__(self, n, k):
        self.p = p = Problem(n, k)
        self.n, self.k, self.size = n, k, p.size
        one = np.ones(p.size, int)
        self.rows = []  # (tag, c, b, equal, absent, any, only)

        def add(tag, c, b, equal=False, absent=(), any_=(), only=False):
            self.rows.append((tag, np.array(c, int), int(b), equal, tuple(absent), tuple(map(tuple, any_)), only))

        add(("total",), one, k * (k - 1), True)
        for d in p.orders:
            c, c0 = p.power[d]
            add(("power", d), c, -c0)
            add(("powerZero", d), -c, c0, any_=[[d]])
        for q, e in p.f.items():
            for j in range(1, e + 1):
                c, c0 = p.agree[n // q**j]
                add(("cofactor", q, j), -c, c0 - k * q ** min(p.v[q], j))
        for m, orders, bound in p.standard:
            c, c0 = p.agree[n // m]
            add(("standard", m, *orders), -c, c0 - k * bound, absent=orders)
        for s in p.orders:
            if s < k:
                a, b = divmod(k, s)
                c, c0 = p.agree[s]
                add(("even", s), c, b * (a + 1) ** 2 + (s - b) * a * a - c0)
        for q, e in p.f.items():
            for s in p.orders:
                if s % q:
                    groups = [[d * q**i for i in range(e + 1)] for d in p.orders if s % d == 0]
                    bound = p.least_squares(s, q)
                    if bound is None:
                        add(("crowded", q, s), 0 * one, 1, any_=groups)
                    else:
                        c, c0 = p.agree[s]
                        add(("modular", q, s), c, bound - c0, any_=groups)
        for orders in p.clauses:
            c = np.zeros(p.size, int)
            c[[p.index[d] for d in orders]] = 1
            add(("clause", *orders), c, 2, only=True)
        for d in p.orders:
            c = np.zeros(p.size, int)
            c[p.index[d]] = 1
            add(("present", d), c, 2)  # active when d occurs on this side
        self.scale = np.array([max(1, abs(r[1]).max()) for r in self.rows], float)
        self.matrix = np.array([r[1] for r in self.rows]) / self.scale[:, None]
        self.low = np.array([r[2] for r in self.rows]) / self.scale

    def active(self, state, side, only):
        """The rows that hold, for a closed state."""
        out, best, other = [], {}, OTHER[side]
        for i, (tag, _, b, _, absent, any_, clause) in enumerate(self.rows):
            if clause and not only:
                continue
            if tag[0] == "present" and state.get((side, tag[1])) is not True:
                continue
            if any(state.get((side, d)) is not False for d in absent):
                continue
            if any(all(state.get((other, d)) is not True for d in g) for g in any_):
                continue
            if tag[0] == "standard":
                if tag[1] not in best or self.rows[best[tag[1]]][2] < b:
                    best[tag[1]] = i
                continue
            out.append(i)
        return out + list(best.values())

    def solve(self, state, side, only):
        """The largest t <= 1 such that every inequality holds with slack t, and the multipliers."""
        ix = self.active(state, side, only)
        free = [j for j, d in enumerate(self.p.orders) if state.get((side, d)) is not False]
        eq = np.array([self.rows[i][3] for i in ix])
        m = np.c_[self.matrix[ix][:, free], np.where(eq, 0.0, -1.0)]
        low = self.low[ix]
        nr, nv = m.shape
        lp = highspy.HighsLp()
        lp.num_col_, lp.num_row_ = nv, nr
        lp.col_cost_ = np.r_[np.zeros(nv - 1), -1.0]
        lp.col_lower_ = np.r_[np.zeros(nv - 1), -1e5]
        lp.col_upper_ = np.r_[np.full(nv - 1, INF), 1.0]
        lp.row_lower_, lp.row_upper_ = low, np.where(eq, low, INF)
        r, c = np.nonzero(m)
        lp.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
        lp.a_matrix_.start_ = np.r_[0, np.cumsum(np.bincount(r, minlength=nr))]
        lp.a_matrix_.index_ = c
        lp.a_matrix_.value_ = m[r, c]
        h = highspy.Highs()
        h.setOptionValue("output_flag", False)
        h.setOptionValue("threads", 1)
        h.passModel(lp)
        h.run()
        status = h.getModelStatus()
        if status == highspy.HighsModelStatus.kInfeasible:
            return -1.0
        if status != highspy.HighsModelStatus.kOptimal:
            return 1.0
        return -h.getInfo().objective_function_value

    def bad(self, lits, side, only):
        state = self.p.close({(s, d): v for s, d, v in lits})
        return state is None or self.solve(state, side, only) < -1e-6


R = None


def start(n, k):
    global R
    R = Rows(n, k)


def core(task):
    lits, seed = task
    rng = random.Random(seed)
    ways = [w for w in (("A", False), ("B", False), ("A", True)) if R.bad(lits, *w)]
    if not ways:
        return None
    side, only = rng.choice(ways[:2]) if ways[0][1] is False else ways[0]
    todo = list(lits)
    rng.shuffle(todo)
    mode = rng.random()
    if mode < 0.4:
        todo.sort(key=lambda x: x[2])
    elif mode < 0.6:
        todo.sort(key=lambda x: not x[2])
    k, i = 8, 0
    while i < len(todo):
        k = min(k, len(todo) - i)
        rest = todo[:i] + todo[i + k:]
        if R.bad(rest, side, only):
            todo, k = rest, min(8, 2 * k)
        elif k > 1:
            k //= 2
        else:
            i, k = i + 1, 4
    return tuple(sorted(todo)), side, only


def both(clauses):
    out = {}
    for c, (side, only) in clauses.items():
        out[c] = side, only
        if not only:
            out.setdefault(tuple(sorted((OTHER[s], d, v) for s, d, v in c)), (OTHER[side], only))
    return out


def sat(p, clauses, seed, jobs):
    """An assignment that no clause excludes, or None."""
    m = cp_model.CpModel()
    x = {(s, d): m.new_bool_var(f"{s}{d}") for s in "AB" for d in p.orders}
    for s in "AB":
        for q, e in p.f.items():
            m.add(sum(x[s, q**i] for i in range(1, e + 1)) <= p.v[q])
    for c in clauses:
        m.add_bool_or([x[s, d].Not() if v else x[s, d] for s, d, v in c])
    solver = cp_model.CpSolver()
    solver.parameters.random_seed = seed
    solver.parameters.num_workers = jobs
    solver.parameters.randomize_search = True
    status = solver.solve(m)
    if status == cp_model.INFEASIBLE:
        return None
    assert status in (cp_model.OPTIMAL, cp_model.FEASIBLE), status
    return [(s, d, bool(solver.value(v))) for (s, d), v in x.items()]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int)
    ap.add_argument("k", type=int)
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--limit", type=float, default=7200)
    ap.add_argument("--shorten", type=float, default=600)
    a = ap.parse_args()
    path = Path(f"out/pair_clauses_{a.n}_{a.k}.json")
    p, clauses = Problem(a.n, a.k), {}
    if path.exists():
        clauses = {tuple((s, d, v) for s, d, v in c): (side, only) for c, side, only in json.loads(path.read_text())}
    save = lambda cl: path.write_text(json.dumps([[c, *w] for c, w in cl.items()]))
    t0, step = time.time(), 0
    with Pool(a.jobs, start, (a.n, a.k)) as pool:
        while True:
            step += 1
            choice = sat(p, clauses, random.randrange(10**6), min(a.jobs, 8))
            if choice is None:
                break
            if time.time() - t0 > a.limit:
                raise SystemExit(f"{len(clauses)} clauses, choices are left")
            found = pool.map(core, [(choice, random.randrange(10**9)) for _ in range(2 * a.jobs)], chunksize=1)
            if None in found:
                raise SystemExit(f"NOT REFUTED: {[(s, d) for s, d, v in choice if v]}")
            clauses = both({**clauses, **{c: (side, only) for c, side, only in found}})
            if step % 20 == 0:
                save(clauses)
                print(f"{step} rounds, {len(clauses)} clauses, {time.time() - t0:.0f} s", flush=True)
    sets = {c: frozenset(c) for c in clauses}
    clauses = {c: w for c, w in clauses.items() if not any(e < sets[c] for e in sets.values())}
    save(clauses)
    print(f"no choice left: {step} rounds, {len(clauses)} clauses, {time.time() - t0:.0f} s", flush=True)
    t0, keep = time.time(), sorted(clauses, key=len, reverse=True)
    size, i = max(1, len(keep) // 4), 0
    while time.time() - t0 < a.shorten and i < len(keep):
        size = min(size, len(keep) - i)
        rest = keep[:i] + keep[i + size:]
        if sat(p, rest, 1, min(a.jobs, 8)) is None:
            keep = rest
        elif size > 1:
            size //= 2
        else:
            i += 1
    Path(f"out/pair_clauses_{a.n}_{a.k}_short.json").write_text(json.dumps([[c, *clauses[c]] for c in keep]))
    print(f"{len(keep)} clauses kept")


if __name__ == "__main__":
    main()
