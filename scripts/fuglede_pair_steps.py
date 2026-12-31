# /// script
# requires-python = ">=3.11"
# dependencies = ["highspy>=1.7", "numpy>=1.26", "ortools>=9.10"]
# ///
"""K onsets on N pulses: from the clauses of `fuglede_pair_clauses.py` to a Lean module, for
`TilingCanons.PairSteps.exists_isTiling_of_check` (MusicConjectures/Metre/SpectralPairSteps.lean).

    uv run scripts/fuglede_pair_steps.py improve 1008 84 [--rounds 3]     out/pair_good_N_K.json
    uv run scripts/fuglede_pair_steps.py certs 1008 84 [--jobs 8]         out/pair_certs_N_K.json
    uv run scripts/fuglede_pair_steps.py lean 1008 84 Name [--parts 64]   MusicConjectures/Metre/PairSteps/Name.lean

`improve` asks `fuglede_pair_proof.js` for a proof that the clauses leave no choice, and then the linear program
whether it refutes at once a set of orders that this proof meets: such a set, made smaller, is a better clause.
`certs` makes each clause a smallest set of orders that an exact combination of the inequalities, in natural
numbers, refutes; a clause without one is split on one more order. `lean` asks for the proof again, from these sets,
and writes it. Nothing here is trusted: the kernel checks the module.
"""
import argparse
import json
import itertools
import random
import subprocess
import sys
import time
from collections import Counter
from fractions import Fraction
from math import gcd, lcm
from multiprocessing import Pool
from pathlib import Path

import highspy
import numpy as np
from fuglede_case_tree import factor
import fuglede_pair_clauses as search
from fuglede_pair_clauses import OTHER, Rows

INF = highspy.kHighsInf
BITS, OFFSET = 40, 16384


class Exact(Rows):
    """The inequalities divided by a factor so that the coefficients are small, constant first."""

    def __init__(self, n, k):
        super().__init__(n, k)
        rows = []
        for tag, c, b, equal, absent, any_, only in self.rows:
            if tag[0] == "total":  # sum x <= k (k - 1); the other direction is `even 1`
                rows.append((("total",), [b, *(-c)], absent, any_, only))
                rows.append((("even", 1), [-b, *c], absent, any_, only))
            else:
                rows.append((tag, [-b, *c], absent, any_, only))
        self.facts = []
        for tag, v, absent, any_, only in rows:
            v = [int(x) for x in v]
            t = gcd(*v) or 1
            t *= -(-max(map(abs, v)) // (t * OFFSET)) or 1
            v = [-(-x // t) for x in v]  # rounded up when t is not a common factor: the counts are not negative
            need = [tag[1]] if tag[0] == "present" else []
            self.facts.append((tag, (1, t), np.array(v, dtype=object), absent, any_, only, need))
        # the same rows again, those with small coefficients multiplied: they need smaller multipliers
        self.half = len(self.facts)
        for tag, (_, t), v, *rest in self.facts[:self.half]:
            u = OFFSET // max(1, max(map(abs, v))) if t == 1 else 1
            self.facts.append((tag, (u, t), v * u, *rest))
        self.m = np.array([f[2] for f in self.facts], dtype=object)
        self.sc = np.array([max(1, max(map(abs, f[2]))) for f in self.facts], float)

    def usable(self, lits, side, only, allowed=None):
        st, other, out, best = {(s, d): v for s, d, v in lits}, OTHER[side], [], {}
        for i, (tag, t, v, absent, any_, clause, need) in enumerate(self.facts[:self.half]):
            if allowed is not None and i not in allowed:
                continue
            if clause and not only or any(st.get((side, d)) is not True for d in need):
                continue
            if any(st.get((side, d)) is not False for d in absent):
                continue
            if any(all(st.get((other, d)) is not True for d in g) for g in any_):
                continue
            if tag[0] == "standard":
                if tag[1] not in best or self.facts[best[tag[1]]][2][0] * self.facts[best[tag[1]]][1][1] > v[0] * t[1]:
                    best[tag[1]] = i
                continue
            out.append(i)
        out += best.values()
        free = [0] + [j + 1 for j, d in enumerate(self.p.orders) if st.get((side, d)) is not False]
        return out, free

    @staticmethod
    def lp(a, cost, lo, hi, clo, chi):
        m, n = a.shape
        lp = highspy.HighsLp()
        lp.num_col_, lp.num_row_ = n, m
        lp.col_cost_, lp.col_lower_, lp.col_upper_ = cost, clo, chi
        lp.row_lower_, lp.row_upper_ = lo, hi
        r, c = np.nonzero(a)
        lp.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
        lp.a_matrix_.start_ = np.r_[0, np.cumsum(np.bincount(r, minlength=m))]
        lp.a_matrix_.index_, lp.a_matrix_.value_ = c, a[r, c]
        h = highspy.Highs()
        h.setOptionValue("output_flag", False)
        h.setOptionValue("threads", 1)
        h.passModel(lp)
        h.run()
        if h.getModelStatus() != highspy.HighsModelStatus.kOptimal:
            return None
        return np.array(h.getSolution().col_value), h.getInfo().objective_function_value

    def refutes(self, lits, side, only):
        """Whether some multipliers refute the literals, in floating point."""
        ix, free = self.usable(lits, side, only)
        f = self.m[ix][:, free].astype(float) / self.sc[ix][:, None]
        nr, nc = f.shape
        r = self.lp(f.T, np.ones(nr), np.full(nc, -INF), np.r_[-1.0, np.zeros(nc - 1)], np.zeros(nr), np.full(nr, INF))
        return r is not None and r[0].max() < 1e6

    def cert(self, lits, side, only, allowed=None, large=False):
        """Natural multipliers of the rows that refute the literals, with their sum below 2^24; None if the
        literals are not refuted, False if no small multipliers were found."""
        ix, free = self.usable(lits, side, only, allowed)
        if large:
            ix = [i + self.half if self.facts[i + self.half][1][0] > 1 else i for i in ix]
        m = self.m[ix][:, free]
        sc = self.sc[ix]
        f = m.astype(float) / sc[:, None]
        nr, nc = f.shape

        def good(y):
            t = y @ m
            return t[0] < 0 and all(v <= 0 for v in t[1:]) and sum(y) < 2**24

        def finish(y):
            g = gcd(*map(int, y))
            return [(ix[i], int(v) // g) for i, v in enumerate(y) if v]

        r = self.lp(f.T, np.ones(nr), np.full(nc, -INF), np.r_[-1.0, np.zeros(nc - 1)], np.zeros(nr), np.full(nr, INF))
        if r is None:
            return None
        y = r[0]
        big = y.max()
        if big > 1e7:
            return None
        for limit in (12, 60, 1000):
            q = [Fraction(float(v / big)).limit_denominator(limit) / int(s) if v > 1e-9 * big else Fraction(0)
                 for v, s in zip(y, sc)]
            den = lcm(*(x.denominator for x in q))
            z = np.array([int(x * den) for x in q], dtype=object)
            if z.any():
                g = gcd(*map(int, z))
                z = np.array([v // g for v in z], dtype=object)
                if good(z):
                    return finish(z)
        for rows in (np.nonzero(y > 1e-9 * big)[0], np.arange(nr)):
            g, s = f[rows], sc[rows]
            a = np.r_[np.c_[g.T, np.ones(nc)], [np.r_[1 / s, 0]]]
            r = self.lp(a, np.r_[np.zeros(len(g)), -1.0], np.r_[np.full(nc, -INF), 0.0],
                        np.r_[np.zeros(nc), 1.0], np.zeros(len(g) + 1), np.full(len(g) + 1, INF))
            if r is None or r[1] > -1e-10:
                continue
            for b in (10, 12, 14, 16, 18, 20, 22, 23.9):
                z = np.zeros(nr, dtype=object)
                for i, v in zip(rows, np.rint(r[0][:-1] / s * 2**b)):
                    z[i] = int(v)
                if z.any() and good(z):
                    return finish(z)
                z = self.near(z, m)
                if z is not None and good(z):
                    return finish(z)
        return False

    @staticmethod
    def near(z, m):
        """Natural numbers near `z`, each step changing one of them by one, for which the combination is good."""
        rows = [i for i, v in enumerate(z) if v]
        if not rows or len(rows) > 60:
            return None
        a, z = m[rows].astype(np.int64), z.copy()
        t = z[rows].astype(np.int64) @ a
        goal = np.zeros(len(t), np.int64)
        goal[0] = -1
        cost = lambda t: np.maximum(t - goal, 0).astype(float).sum(axis=-1)
        for _ in range(200):
            if cost(t) == 0:
                return z
            tries = np.r_[t + a, t - a]
            c = cost(tries)
            i = int(c.argmin())
            if c[i] >= cost(t):
                return None
            t = tries[i]
            z[rows[i % len(rows)]] += 1 if i < len(rows) else -1
            if z[rows[i % len(rows)]] < 0:
                return None
        return None


E = None


def start(n, k):
    global E
    E = Exact(n, k)


def explicit(task):
    """A clause without the rule on the powers of primes, as small as possible, and its certificate."""
    clause, side, only, seed = task
    rng = random.Random(seed)
    state = E.p.close({(s, d): v for s, d, v in clause})
    lits = [(s, d, v) for (s, d), v in state.items()]
    own = set(map(tuple, clause))
    todo = sorted(lits, key=lambda x: (x in own, rng.random()))
    i, size = 0, 8
    while i < len(todo):
        size = min(size, len(todo) - i)
        rest = todo[:i] + todo[i + size:]
        if E.refutes(rest, side, only):
            todo = rest
        elif size > 1:
            size //= 2
        else:
            i += 1
    for x, large in ((todo, False), (todo, True), (lits, True)):
        best = E.cert(x, side, only, large=large)
        if best:
            return [(sorted(x), side, only, [(int(i), int(v)) for i, v in best])]
    return None


def halves(task):
    """The certificates of a clause; if there is none, those of the clause with one more order that occurs, and with
    that order absent, from which the clause follows."""
    clause, side, only, seed, depth = task
    r = explicit((clause, side, only, seed))
    if r or not depth:
        return r
    state = E.p.close({(s, d): v for s, d, v in clause})
    found = []
    for s in "AB":
        for d in E.p.orders:
            if (s, d) not in state:
                parts, slack = [], []
                for v in (True, False):
                    lits = [*clause, [s, d, v]]
                    closed = E.p.close({(a, b): w for a, b, w in lits})
                    if closed is not None:  # otherwise the rule on the powers of primes is enough
                        parts.append(lits)
                        slack.append(E.solve(closed, side, only))
                found.append((max(slack, default=-9), parts))
    for _, parts in sorted(found, key=lambda x: x[0])[:12]:
        out = [explicit((c, side, only, seed)) for c in parts]
        if all(out):
            return [r for x in out for r in x]
    for _, parts in sorted(found, key=lambda x: x[0])[:3]:
        out = [halves((c, side, only, seed, depth - 1)) for c in parts]
        if all(out):
            return [r for x in out for r in x]
    return None


def number(n):
    """The literals as numbers, as in `PairSteps.Lit`, and back."""
    orders = [d for d in range(1, n + 1) if n % d == 0]
    size = len(orders)
    names = [(s, d, v) for s in "AB" for v in (True, False) for d in orders]
    return size, names, {x: i for i, x in enumerate(names)}


def powers(n, k):
    """The sets of too many powers of one prime: (side, p, exponent of p in n, orders)."""
    return [(s, p, e, c) for s in "AB" for p, e in factor(n).items()
            for c in itertools.combinations([p**i for i in range(1, e + 1)], factor(k).get(p, 0) + 1)]


def prove(n, k, clauses, seconds):
    """A proof from the clauses (sets of literals) and the rule on the powers, by `fuglede_pair_proof.js`."""
    size, names, index = number(n)
    lists = [sorted(index[tuple(x)] for x in c) for c in clauses]
    lists += [[index[s, d, True] for d in c] for s, _, _, c in powers(n, k)]
    neg = [i + size if names[i][2] else i - size for i in range(4 * size)]
    source, target = Path(f"out/proof_in_{n}_{k}.json"), Path(f"out/proof_out_{n}_{k}.json")
    source.write_text(json.dumps({"size": 4 * size, "neg": neg, "clauses": lists}))
    run = subprocess.run(["node", "scripts/fuglede_pair_proof.js", str(source), str(target), str(seconds)],
                         capture_output=True, text=True)
    if run.returncode:
        raise SystemExit(run.stdout + run.stderr)
    print(run.stdout.strip().splitlines()[-1], flush=True)
    return json.loads(target.read_text())


def refute(task):
    lits, seed = task
    ways = [w for w in (("A", False), ("B", False), ("A", True)) if search.R.bad(lits, *w)]
    if not ways:
        return None
    out = []
    for side, only in ways[:2]:
        rng, todo, i = random.Random(seed), list(lits), 0
        rng.shuffle(todo)
        while i < len(todo):
            rest = todo[:i] + todo[i + 1:]
            if search.R.bad(rest, side, only):
                todo = rest
            else:
                i += 1
        out.append((tuple(sorted(todo)), side, only))
        if not only:
            break
    return out


def improve(n, k, jobs, rounds, seconds):
    good, source = Path(f"out/pair_good_{n}_{k}.json"), Path(f"out/pair_clauses_{n}_{k}.json")
    data = json.loads((good if good.exists() else source).read_text())
    clauses = {tuple(map(tuple, c)): (s, o) for c, s, o in data}
    size, names, _ = number(n)
    tried = set()
    with Pool(jobs, search.start, (n, k)) as pool:
        for step in range(rounds + 1):
            keys = list(clauses)
            proof = prove(n, k, keys, seconds)
            used = {keys[i]: clauses[keys[i]] for i in proof["used"] if i < len(keys)}
            good.write_text(json.dumps([[c, *w] for c, w in used.items()]))
            if step == rounds:
                break
            t0 = time.time()
            sets = [c for c in (tuple(names[i] for i in c) for c, _ in proof["steps"]) if c and c not in tried]
            tried.update(sets)
            found = pool.map(refute, [(c, i) for i, c in enumerate(sets)], chunksize=16)
            new = search.both({c: (s, o) for r in found if r for c, s, o in r})
            clauses = {**new, **used}
            print(f"round {step}: {sum(r is not None for r in found)} of {len(sets)} sets refuted at once, "
                  f"{len(set(clauses) - set(keys))} new clauses, {time.time() - t0:.0f} s", flush=True)


def certs(n, k, jobs):
    clauses = json.loads(Path(f"out/pair_good_{n}_{k}.json").read_text())
    t0, out, failed = time.time(), {}, 0
    with Pool(jobs, start, (n, k)) as pool:
        for r in pool.imap_unordered(halves, [(c, s, o, i, 2) for i, (c, s, o) in enumerate(clauses)], 16):
            if r is None:
                failed += 1
            for x in r or []:
                out[tuple(x[0])] = x
    Path(f"out/pair_certs_{n}_{k}.json").write_text(json.dumps(list(out.values())))
    used = Counter(i for r in out.values() for i, _ in r[3])
    print(f"{len(out)} certificates, {failed} clauses without, {len(used)} rows used, {time.time() - t0:.0f} s, "
          f"rows per certificate {sum(len(r[3]) for r in out.values()) / len(out):.1f}, literals "
          f"{sum(len(r[0]) for r in out.values()) / len(out):.1f}, largest sum "
          f"{max(sum(v for _, v in r[3]) for r in out.values())}")


HEADER = """module

public import MusicConjectures.Metre.SpectralPairSteps

/-!
# {k} onsets on {n} pulses: the steps of the proof

Generated by `scripts/fuglede_pair_steps.py`: {facts} inequalities, {certs} contradictions between orders, each a
combination of these inequalities, then {steps} contradictions that follow from earlier ones, with {entries} uses
of an earlier one. The kernel checks them in {parts} parts (`SpectralPairSteps.lean`).
-/

@[expose] public section

namespace TilingCanons.PairSteps.{name}

open PackedFarkas

"""


def write_lean(n, k, name, seconds, parts):
    data = json.loads(Path(f"out/pair_certs_{n}_{k}.json").read_text())
    ex, (size, names, index) = Exact(n, k), number(n)
    orders = [d for d in range(1, n + 1) if n % d == 0]
    place = {d: i for i, d in enumerate(orders)}
    primes = factor(n)
    proof = prove(n, k, [r[0] for r in data], seconds)
    base = [(r, None) for r in data] + [(None, p) for p in powers(n, k)]
    used = [base[i] for i in proof["used"]]
    facts = [i for i, _ in Counter(i for r, _ in used if r for i, _ in r[3]).most_common()]
    assert len(facts) <= 256, len(facts)
    row = {i: j for j, i in enumerate(facts)}

    def bit(d, occurs):
        return 1 << (BITS * (place[d] + (size if occurs else 0)) + BITS - 1)

    def standard(m, ds):
        """The set S whose standard set in Z/m has differences of the orders ds."""
        fm = factor(m)
        return sorted(p ** (fm[p] + 1 - i) for p, i in (next(iter(factor(d).items())) for d in ds if len(factor(d)) == 1))

    def label(tag):
        kind = tag[0]
        if kind == "total":
            return ".total"
        if kind in ("power", "powerZero", "present", "even"):
            return f".{kind} {tag[1]}"
        if kind == "cofactor":
            p, j = tag[1:]
            a, v = primes[p], factor(k).get(p, 0)
            if v > j:  # a class has p ** j places
                return f".standard {p**j} []"
            return f".cofactor {p} {a} {n // p**a} {v} {n // p**j}"
        if kind == "standard":
            return f".standard {tag[1]} {standard(tag[1], tag[2:])}"
        if kind == "clause":
            return f".clause {standard(n, tag[1:])}"
        p, s = tag[1:]
        c = next(c for c in range(p) if (c * s - k) % p == 0)
        return f".crowded {p} {s} {c}" if kind == "crowded" else f".modular {p} {s} {c + (k - c * s) // (p * s) * p}"

    def table(lo, hi):
        if hi - lo > 1:
            mid = (lo + hi) // 2
            return f"(.node {mid}\n{table(lo, mid)}\n{table(mid, hi)})"
        tag, t, v, absent, any_, only, need = ex.facts[facts[lo]]
        val = sum((int(x) + OFFSET) << (BITS * i) for i, x in enumerate(v)) + (1 << (BITS * size))
        bits = sum(bit(d, False) for d in absent) + sum(bit(d, True) for d in need)
        meet = ", ".join(hex(sum(bit(d, True) for d in g)) for g in any_)
        return f"(.one ({label(tag)}, {t[0]}, {t[1]})\n⟨{val:#x},\n{bits:#x}, [{meet}], {'true' if only else 'false'}⟩)"

    def mask(lits):
        return hex(sum(1 << i for i in lits))

    steps = []
    for r, p in used:
        if r:
            lits = sorted(index[tuple(x)] for x in r[0])
            width = max(v for _, v in r[3]).bit_length()
            code = 0
            assert len(r[3]) < 128
            for i, v in reversed(r[3]):
                code = code << (8 + width) | v << 8 | row[i]
            steps.append(f"(.cert {mask(lits)} {lits} {'true' if r[1] == 'A' else 'false'} {width} {code:#x})")
        else:
            s, q, e, ds = p
            steps.append(f"(.power {mask(index[s, d, True] for d in ds)} {'true' if s == 'A' else 'false'} {q} {e} "
                         f"{[place[d] for d in ds]})")
    certs, entries = len(steps), 0
    for lits, chain in proof["steps"]:
        # each entry has 8 bits for the literal and 16 for the step; the first one is in the lowest bits
        code = 0
        for i, (q, r) in enumerate(chain):
            code |= ((0 if q < 0 else q) | r << 8) << (24 * i)
        entries += len(chain)
        steps.append(f"(.chain {mask(lits)} {len(chain)} {code:#x})")
    assert len(steps) < 1 << 16 and 4 * size <= 256
    cut = [len(steps) * i // parts for i in range(parts + 1)]

    def tree(items, lo):
        if len(items) == 1:
            return items[0]
        mid = len(items) // 2
        return f"(.node {lo + mid}\n{tree(items[:mid], lo)}\n{tree(items[mid:], lo + mid)})"

    def join(lo, hi, leaf, node):
        if hi - lo == 1:
            return leaf(lo)
        mid = (lo + hi) // 2
        return node(cut[mid], join(lo, mid, leaf, node), join(mid, hi, leaf, node))

    ones = sum(1 << (BITS * i) for i in range(size))
    out = HEADER.format(n=n, k=k, name=name, facts=len(facts), certs=f"{certs:,}", steps=f"{len(proof['steps']):,}",
                        entries=f"{entries:,}", parts=parts)
    out += f"""/-- {k} onsets on {n} pulses. -/
def cycle : Cycle := ⟨{n}, {k}, {orders},
  {[(p, a) for p, a in primes.items()]}⟩

/-- The inequalities. -/
def data : Data (Fact × ℕ × ℕ) where
  base := {1 << (BITS * size):#x}
  half := {ones << (BITS - 1):#x}
  off := {ones * OFFSET:#x}
  moves := []
  rows := {table(0, len(facts))}

"""
    for i in range(parts):
        out += f"/-- Part {i} of the steps. -/\ndef part{i} : Steps :=\n{tree(steps[cut[i]:cut[i + 1]], cut[i])}\n\n"
    out += f"""/-- The steps. -/
def steps : Steps :=
  {join(0, parts, lambda i: f"part{i}", lambda m, x, y: f"(.node {m} {x} {y})")}

theorem cycle_valid : cycle.Valid := by decide +kernel

theorem data_compiled : Compiled cycle data := by
  unfold Compiled
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

"""
    for i in range(parts):
        out += f"theorem part{i}_check : part{i}.check cycle data steps {cut[i]} = true := by decide +kernel\n\n"
    out += f"""theorem steps_check : steps.check cycle data steps 0 = true := by
  have h : ∀ T, T = steps → steps.check cycle data T 0 = true := by
    rintro T rfl
    conv_lhs => unfold steps
    simp only [Steps.check_node, Bool.and_eq_true]
    exact {join(0, parts, lambda i: f"part{i}_check", lambda m, x, y: f"⟨{x}, {y}⟩")}
  exact h _ rfl

theorem mask_last : steps.mask {len(steps) - 1} = 0 := by decide +kernel

end TilingCanons.PairSteps.{name}
"""
    path = Path(f"MusicConjectures/Metre/PairSteps/{name}.lean")
    path.parent.mkdir(exist_ok=True)
    path.write_text(out, encoding="utf-8", newline="\n")
    print(path, len(out), "characters,", len(facts), "inequalities,", certs, "+", len(proof["steps"]), "steps,",
          entries, "entries")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("what", choices=["improve", "certs", "lean"])
    ap.add_argument("n", type=int)
    ap.add_argument("k", type=int)
    ap.add_argument("name", nargs="?")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--seconds", type=float, default=15)
    ap.add_argument("--rounds", type=int, default=3)
    ap.add_argument("--parts", type=int, default=16)
    a = ap.parse_args()
    if a.what == "improve":
        improve(a.n, a.k, a.jobs, a.rounds, a.seconds)
    elif a.what == "certs":
        certs(a.n, a.k, a.jobs)
    else:
        write_lean(a.n, a.k, a.name, a.seconds, a.parts)


if __name__ == "__main__":
    main()
