# /// script
# requires-python = ">=3.11"
# dependencies = ["highspy>=1.7", "numpy>=1.26", "ortools>=9.10"]
# ///
"""A case tree with exact certificates: no spectral rhythm of K onsets on N pulses is without a
standard complement.

Exploration, not a Lean proof. The question and the notation (a spectral pair A, B of size K, the
numbers x_d(A) of ordered pairs of A with a difference of order d) are those of
`fuglede_pair_counts.py`, which asks a solver. Here the answer is a finite tree. `fuglede_tree_export.py`
and `fuglede_tree_lean.py` turn it into a Lean proof (270, 360 and 378 pulses).

The splits. For an order d and one member of the pair, either no difference of it has order d, or some
has: then x_d >= 2, and Phi_d divides the mask of the other member. At most v_p(K) powers of p can
divide a mask in this way, so further powers of p are excluded at once.

The linear conditions at a node, on the x_d(A) and x_d(B), all >= 0. M_e is the number of ordered
pairs that agree modulo e: K plus the x_d with d | N / e.
  total     the x_d add up to K (K - 1);
  power     P_d = sum over e | d of mu(d/e) e M_e >= 0, and = 0 when Phi_d is known to divide the
            mask (P_d is the sum of |A(zeta)|^2 over the zeta of order d);
  present   x_d >= 2, or x_d = 0, by the splits;
  class     M_(N/m) <= K floor(m / |C|), for C a standard set of Z/m (free digits on chosen levels)
            none of whose orders occurs: then the translates of C by the points of one class are
            disjoint in it. Also M_(N/p^j) <= K p^min(j, v_p(K));
  even      M_s is at least its value for K points spread as evenly as possible over s classes;
  modular   for a prime p and s | N prime to p: if for each d | s, d > 1, some Phi_(d p^i) is known to
            divide the mask, the classes modulo s have the same count modulo p (the proof is in
            `fuglede_pair_counts.py`, condition 5, and in Lean `card_class_modEq`), and M_s is at least
            the least sum of squares of such counts;
  clause    for each standard set C of size N / K, some order of C occurs in A: otherwise A tiles.
A leaf is closed by multipliers of these conditions that add up to a contradiction. A solver (HiGHS,
floating point) proposes them; they are rounded to fractions and the contradiction is checked in exact
arithmetic, with 0 <= x_d <= K (K - 1). A leaf that fails the exact check is split again.

Usage:
    uv run scripts/fuglede_case_tree.py 270 15             the tree: number of cases
    uv run scripts/fuglede_case_tree.py 360 30 --jobs 26   about three minutes on 26 processes
    uv run scripts/fuglede_case_tree.py 180 30 --free      without `clause`: a control, must not close
    uv run scripts/fuglede_case_tree.py 360 30 --check     the conditions hold on real spectral pairs
"""
import argparse
import itertools
import random
import time
from fractions import Fraction
from functools import partial
from multiprocessing import Pool

import highspy
import numpy as np
from fuglede_pair_counts import factor, pair_counts, phi, random_pair

INF = highspy.kHighsInf


def mobius(m):
    f = factor(m)
    return 0 if any(e > 1 for e in f.values()) else (-1) ** len(f)


class Problem:
    def __init__(self, n, k, free=False):
        self.n, self.k = n, k
        self.f = f = factor(n)
        self.v = {p: factor(k).get(p, 0) for p in f}
        self.divisors = [d for d in range(1, n + 1) if n % d == 0]
        self.orders = self.divisors[1:]
        self.size = len(self.orders)
        self.index = {d: i for i, d in enumerate(self.orders)}
        # M_e and P_d, as (coefficients, constant)
        self.agree = {e: (np.array([int(n // e % d == 0) for d in self.orders]), k)
                      for e in self.divisors}
        self.power = {}
        for d in self.orders:
            c, c0 = np.zeros(self.size, int), 0
            for e in self.divisors:
                if d % e == 0:
                    m = mobius(d // e) * e
                    c, c0 = c + m * self.agree[e][0], c0 + m * k
            self.power[d] = c, c0
        self.modular = []
        for p, e in f.items():
            for s in self.orders:
                if s % p:
                    groups = [[d * p**i for i in range(e + 1)] for d in self.orders if s % d == 0]
                    self.modular.append((s, groups, self.least_squares(s, p)))
        self.standard = []
        for m in self.orders:
            g = factor(m)
            levels = [[(p, s) for j in range(e + 1)
                       for s in itertools.combinations(range(1, e + 1), j)] for p, e in g.items()]
            for choice in itertools.product(*levels):
                orders, size = self.orders_of(choice)
                if size > 1:
                    self.standard.append((m, orders, m // size))
        self.clauses = []
        if not free:
            levels = [[(p, s) for s in itertools.combinations(range(1, e + 1), e - self.v[p])]
                      for p, e in f.items()]
            self.clauses = [self.orders_of(c)[0] for c in itertools.product(*levels)]
        self.amgm = {d: self.amgm_bound(d) for d in self.orders}

    def amgm_bound(self, d):
        """Lower bound on P_d when Phi_d does not divide the mask: phi(d) in general, and
        ceil(phi(d) * p^(2 / phi(d))) when d = p^i with p | K."""
        ph = phi(d)
        f = factor(d)
        if len(f) == 1:
            p = next(iter(f))
            if self.k % p == 0:
                return int(-(-ph * (p ** (2.0 / ph)) // 1))
        return ph

    @staticmethod
    def orders_of(choice):
        """The orders of the differences of a standard set, and its size."""
        orders, size = [1], 1
        for p, s in choice:
            orders = [o * p**i for o in orders for i in (0, *s)]
            size *= p ** len(s)
        return [o for o in orders if o > 1], size

    def least_squares(self, s, p):
        """The least sum of squares of s numbers >= 0, equal modulo p, that add up to K."""
        c = next(c for c in range(p) if (c * s - self.k) % p == 0)
        q = (self.k - c * s) // p
        if q < 0:
            return None
        a, b = divmod(q, s)
        return b * (c + p * (a + 1)) ** 2 + (s - b) * (c + p * a) ** 2

    def close(self, state, use_phi=False):
        """Add the excluded powers of primes; None on a contradiction. state[side, d] says whether
        some difference of that side has order d; state['phi', side, d] says whether Phi_d divides
        the mask of that side."""
        state = dict(state)
        changed = True
        while changed:
            changed = False
            if use_phi:
                for side, other in (("A", "B"), ("B", "A")):
                    for d in self.orders:
                        if state.get((side, d)) is True and state.get(("phi", other, d)) is not True:
                            if state.get(("phi", other, d)) is False:
                                return None
                            state[("phi", other, d)] = True
                            changed = True
                        if state.get(("phi", side, d)) is False and state.get((other, d)) is not False:
                            if state.get((other, d)) is True:
                                return None
                            state[(other, d)] = False
                            changed = True
            for side in "AB":
                other = "B" if side == "A" else "A"
                for p, e in self.f.items():
                    powers = [p**i for i in range(1, e + 1)]
                    present = sum(1 for d in powers if state.get((side, d)) is True)
                    if present > self.v[p]:
                        return None
                    if present == self.v[p]:
                        for d in powers:
                            if (side, d) not in state:
                                state[(side, d)] = False
                                changed = True
                    if use_phi:
                        p_div = sum(1 for d in powers if state.get(("phi", other, d)) is True)
                        if p_div > self.v[p]:
                            return None
                        if p_div == self.v[p]:
                            for d in powers:
                                if ("phi", other, d) not in state:
                                    state[("phi", other, d)] = False
                                    changed = True
        return state

    def rows(self, state, use_amgm=False):
        """Conditions c . x >= b (or = b) on x = (x(A), x(B)); None on a contradiction."""
        rows, k, one = [], self.k, np.ones(self.size, int)
        for side, other, shift in (("A", "B", 0), ("B", "A", self.size)):
            def add(c, b, equal=False, shift=shift):
                z = np.zeros(2 * self.size, int)
                z[shift:shift + self.size] = c
                rows.append((z, b, equal))
            add(one, k * (k - 1), True)
            for d in self.orders:
                c, c0 = self.power[d]
                phi_val = state.get(("phi", side, d))
                if phi_val is False and use_amgm:
                    add(c, self.amgm[d] - c0, False)
                else:
                    add(c, -c0, bool(state.get((other, d)) or phi_val is True))
                if state.get((side, d)) is not None:
                    unit = np.zeros(self.size, int)
                    unit[self.index[d]] = 1
                    present = state[side, d]
                    add(unit, 2 if present else 0, not present)
            for p, e in self.f.items():
                for j in range(1, e + 1):
                    c, c0 = self.agree[self.n // p**j]
                    add(-c, c0 - k * p ** min(self.v[p], j))
            best = {}
            for m, orders, bound in self.standard:
                if bound < best.get(m, m) and all(state.get((side, d)) is False for d in orders):
                    best[m] = bound
            for m, bound in best.items():
                c, c0 = self.agree[self.n // m]
                add(-c, c0 - k * bound)
            for s in self.orders:
                if s < k:
                    a, b = divmod(k, s)
                    c, c0 = self.agree[s]
                    add(c, b * (a + 1) ** 2 + (s - b) * a * a - c0)
            for s, groups, bound in self.modular:
                if all(any(state.get((other, d)) or state.get(("phi", side, d)) for d in g) for g in groups):
                    if bound is None:
                        return None
                    c, c0 = self.agree[s]
                    add(c, bound - c0)
        for clause in self.clauses:
            z = np.zeros(2 * self.size, int)
            z[[self.index[d] for d in clause]] = 1
            rows.append((z, 2, False))
        return rows

    def solve(self, state, use_amgm=False):
        """The largest t <= 1 such that every inequality holds with slack t (negative: a
        contradiction), and whether the contradiction holds in exact arithmetic."""
        rows = self.rows(state, use_amgm=use_amgm)
        if rows is None:
            return -1.0, True
        nv = 2 * self.size + 1
        scale = [max(1, int(np.abs(c).max())) for c, _, _ in rows]
        m = np.zeros((len(rows), nv))
        low, high = np.zeros(len(rows)), np.full(len(rows), INF)
        for i, ((c, b, equal), s) in enumerate(zip(rows, scale)):
            m[i, :-1], low[i] = c / s, b / s
            if equal:
                high[i] = b / s
            else:
                m[i, -1] = -1
        lp = highspy.HighsLp()
        lp.num_col_, lp.num_row_ = nv, len(rows)
        lp.col_cost_ = np.r_[np.zeros(nv - 1), -1.0]
        lp.col_lower_ = np.r_[np.zeros(nv - 1), -1e4]
        lp.col_upper_ = np.r_[np.full(nv - 1, float(self.k * (self.k - 1))), 1.0]
        lp.row_lower_, lp.row_upper_ = low, high
        nonzero = [np.nonzero(r)[0] for r in m]
        lp.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
        lp.a_matrix_.start_ = np.r_[0, np.cumsum([len(j) for j in nonzero])]
        lp.a_matrix_.index_ = np.concatenate(nonzero)
        lp.a_matrix_.value_ = np.concatenate([m[i, j] for i, j in enumerate(nonzero)])
        h = highspy.Highs()
        h.setOptionValue("output_flag", False)
        h.setOptionValue("threads", 1)
        h.passModel(lp)
        h.run()
        status = h.getModelStatus()
        if status == highspy.HighsModelStatus.kInfeasible:
            # only the equalities can fail for every t: ask for multipliers of the infeasibility
            _, has, ray = h.getDualRay()
            y = np.array(ray) if has else None
            t = -1.0
        elif status == highspy.HighsModelStatus.kOptimal:
            t = -h.getInfo().objective_function_value
            y = np.array(h.getSolution().row_dual)
        else:
            return 1.0, False
        if t > -1e-7:
            return t, False
        return t, y is not None and (self.contradiction(rows, scale, y)
                                     or self.contradiction(rows, scale, -y))

    def contradiction(self, rows, scale, y):
        """Exact check: the combination of the rows with multipliers y has no solution with
        0 <= x <= K (K - 1)."""
        total, right = [Fraction(0)] * (2 * self.size), Fraction(0)
        for (c, b, equal), s, value in zip(rows, scale, y):
            if abs(value) < 1e-10 or (value < 0 and not equal):
                continue
            q = Fraction(float(value)).limit_denominator(10**7) / s
            right += q * b
            for j in np.nonzero(c)[0]:
                total[j] += q * int(c[j])
        return sum(max(q, 0) for q in total) * self.k * (self.k - 1) < right


def expand(problem, state, use_amgm=False):
    """Close a node, or split it on the order whose two sides are closest to a contradiction."""
    state = problem.close(state, use_phi=use_amgm)
    if state is None:
        return "leaf", None
    t, exact = problem.solve(state, use_amgm=use_amgm)
    if exact:
        return "leaf", None
    cands = []
    if use_amgm:
        cands += [("phi", s, d) for s in "AB" for d in problem.orders if ("phi", s, d) not in state]
    cands += [(s, d) for s in "AB" for d in problem.orders if (s, d) not in state]
    best = None
    for q in cands:
        gains = []
        for value in (True, False):
            child = problem.close({**state, q: value}, use_phi=use_amgm)
            u = -1.0 if child is None else problem.solve(child, use_amgm=use_amgm)[0]
            gains.append(t - u + (0.5 if u < -1e-7 else 0) + 1e-4)
        if best is None or gains[0] * gains[1] > best[0]:
            best = gains[0] * gains[1], q
    if best is None:
        return "open", state
    return "split", [{**state, best[1]: True}, {**state, best[1]: False}]


def tree(problem, jobs, limit, use_amgm=False):
    start, todo, leaves, left = time.time(), [{}], 0, []
    with Pool(jobs) as pool:
        while todo and time.time() - start < limit:
            batch, todo = todo[-1500:], todo[:-1500]
            for kind, value in pool.map(partial(expand, problem, use_amgm=use_amgm), batch, chunksize=1):
                if kind == "leaf":
                    leaves += 1
                elif kind == "open":
                    left.append(value)
                else:
                    todo += value
    tag = " (amgm)" if use_amgm else ""
    print(f"{problem.n} pulses, {problem.k} onsets{tag}: {leaves} cases closed exactly, {len(left)} not "
          f"closed, {len(todo)} not reached ({time.time() - start:.0f} s)")
    if left:
        print("  for example", sorted(q for q, value in left[0].items() if value))


def check(problem, trials):
    """On real spectral pairs, every condition but `clause`, at the root and with all orders known."""
    rng = random.Random(problem.n * problem.k)
    for _ in range(trials):
        pair = random_pair(problem.n, problem.k, rng)
        counts = [pair_counts(problem.n, x, problem.orders) for x in pair]
        x = np.array([2 * c[d] for c in counts for d in problem.orders])
        full = {(s, d): c[d] > 0 for s, c in zip("AB", counts) for d in problem.orders}
        part = {q: value for q, value in full.items() if rng.random() < 0.5}
        for state in ({}, part, full):
            state = problem.close(state)
            assert state is not None, "excluded powers"
            rows = problem.rows(state)
            assert rows is not None, "modular"
            for c, b, equal in rows:
                assert c @ x == b if equal else c @ x >= b, (sorted(pair[0]), c, b)
    print(f"{problem.n} pulses, {problem.k} onsets: the conditions hold on {trials} spectral pairs")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("n", type=int)
    ap.add_argument("k", type=int)
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--limit", type=float, default=3600, help="seconds")
    ap.add_argument("--amgm", action="store_true", help="also split on Phi_d | A with AM-GM lower bounds")
    ap.add_argument("--free", action="store_true")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--trials", type=int, default=60)
    a = ap.parse_args()
    if a.n % a.k:
        raise SystemExit(f"{a.k} does not divide {a.n}")
    problem = Problem(a.n, a.k, a.free or a.check)
    if a.check:
        check(problem, a.trials)
    else:
        tree(problem, a.jobs, a.limit, use_amgm=a.amgm)


if __name__ == "__main__":
    main()
