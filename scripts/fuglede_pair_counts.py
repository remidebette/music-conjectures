# /// script
# requires-python = ">=3.11"
# dependencies = ["ortools>=9.10"]
# ///
"""Can a spectral rhythm of K onsets on N pulses have no standard complement? A test on pair counts.

Exploration, not a proof: the answer "none" is that of an integer program solver (CP-SAT, on
constraints with integer coefficients), which gives no certificate.

Let (A, B) be a spectral pair of size K in Z/N: Phi_d divides the mask of A when d is the order of a
difference of two points of B, and the same with A and B exchanged. The unknowns are, for each
divisor d > 1 of N, the number x_d of unordered pairs of A whose difference has order d, the same
number y_d for B, and whether each is zero. Every spectral pair satisfies:

1. sum x_d = K (K - 1) / 2.
2. For each e | N, the mean of |A(zeta)|^2 over the zeta of order e is
       K + sum_d 2 x_d c_d(N/e) / phi(d) >= 0,   c_d the Ramanujan sum,
   and it is 0 when y_e > 0. (Delsarte's inequalities, with the zeros given by the spectrum.)
3. For a prime p, at most v_p(K) powers of p are orders of A: each gives a Phi_(p^i) in the mask of B,
   whose value at 1 is p, and their product divides K.
4. Let N = p^e r with p not dividing r. Two points of B in one class modulo r differ by an order p^i,
   so by 3 (for B) a class holds at most p^v points, v = v_p(K), and
       2 sum_i y_(p^i) <= K (p^v - 1).
5. If moreover v = 1, one of two things holds:
   a. some order d > 1, d | r, is missing from A modulo r: x_(d p^i) = 0 for i = 0, ..., e;
   b. every class of B modulo r holds 0 or p points: 2 sum_i y_(p^i) = K (p - 1).
   Proof. If no order is missing, then for each d | r, d > 1, some Phi_(d p^i) divides the mask of B.
   Modulo p it is a power of Phi_d. X^r - 1 is squarefree modulo p, so (X^r - 1)/(X - 1) divides the
   mask of B modulo r, modulo p: the r classes have the same count c modulo p. Then r c = K = 0
   modulo p, so c = 0, and by 4 a class holds at most p points. (For p = 2 and K odd, the same
   reduction is the argument of `SpectralOddSize.lean`.)
Conditions 3 to 5 also hold with A and B exchanged. The last condition says that A is not known to tile:

6. For a choice, for each prime p, of e - v_p(K) of the levels 1, ..., e, let C be the set of the N / K
   pulses whose base-p digits are free at these levels and 0 at the others. The differences of C have
   the orders prod p^(i_p), i_p = 0 or a chosen level. If none but 1 is the order of a difference of
   A, then A + C is direct and A tiles. So for each choice, one of these orders has x_d > 0.

When no counts satisfy 1 to 6, every spectral rhythm of K onsets on N pulses tiles, with such a C.
When some do, the test says nothing.

Usage:
    uv run scripts/fuglede_pair_counts.py 360 30            the test
    uv run scripts/fuglede_pair_counts.py 360 30 --free     without 6 (solutions must exist)
    uv run scripts/fuglede_pair_counts.py 360 30 --check    1 to 5 on spectral pairs built at random
"""
import argparse
import cmath
import itertools
import random
import time
from fractions import Fraction
from math import gcd, lcm

from ortools.sat.python import cp_model


def factor(n):
    f, p = {}, 2
    while n > 1:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    return f


def phi(n):
    r = n
    for p in factor(n):
        r = r // p * (p - 1)
    return r


def ramanujan(d, n):
    g = d // gcd(d, n)
    f = factor(g)
    mu = 0 if any(e > 1 for e in f.values()) else (-1) ** len(f)
    return mu * phi(d) // phi(g)


def model(n, k, free=False):
    """The program; returns it with the orders and the two families of counts."""
    f, v = factor(n), factor(k)
    orders = [d for d in range(2, n + 1) if n % d == 0]
    m = cp_model.CpModel()
    pairs = k * (k - 1) // 2

    def side(name):
        x = {d: m.NewIntVar(0, pairs, f"{name}{d}") for d in orders}
        used = {d: m.NewBoolVar(f"used_{name}{d}") for d in orders}
        m.Add(sum(x.values()) == pairs)
        for d in orders:
            m.Add(x[d] == 0).OnlyEnforceIf(used[d].Not())
            m.Add(x[d] >= 1).OnlyEnforceIf(used[d])
        power = {}
        for e in orders:
            c = {d: Fraction(ramanujan(d, n // e), phi(d)) for d in orders}
            scale = lcm(*[q.denominator for q in c.values()])
            power[e] = k * scale + sum(int(2 * scale * c[d]) * x[d] for d in orders)
            m.Add(power[e] >= 0)
        return x, used, power

    xa, ua, pa = side("a")
    xb, ub, pb = side("b")
    for d in orders:
        m.Add(pb[d] == 0).OnlyEnforceIf(ua[d])
        m.Add(pa[d] == 0).OnlyEnforceIf(ub[d])
    for used, x in ((ua, xb), (ub, xa)):
        for p, e in f.items():
            vp, r = v.get(p, 0), n // p**e
            powers = [p**i for i in range(e + 1)]
            m.Add(sum(used[q] for q in powers[1:]) <= vp)
            fibre = sum(x[q] for q in powers[1:])
            m.Add(2 * fibre <= k * (p**vp - 1))
            if vp == 1:
                missing = []
                for d in orders:
                    if r % d == 0:
                        t = m.NewBoolVar(f"missing_{p}_{d}")
                        missing.append(t)
                        for q in powers:
                            m.AddImplication(t, used[d * q].Not())
                full = m.NewBoolVar(f"full_{p}")
                m.Add(2 * fibre == k * (p - 1)).OnlyEnforceIf(full)
                m.AddBoolOr([*missing, full])
    if not free:
        choices = [[(p, s) for s in itertools.combinations(range(1, e + 1), e - v.get(p, 0))]
                   for p, e in f.items()]
        for choice in itertools.product(*choices):
            both = [1]
            for p, s in choice:
                both = [o * p**i for o in both for i in (0, *s)]
            m.AddBoolOr([ua[o] for o in both if o > 1])
    return m, orders, xa, xb


def is_spectral(n, a, b):
    z = [cmath.exp(2j * cmath.pi * i / n) for i in range(n)]
    return all(abs(sum(z[x * d % n] for x in a)) < 1e-7
               for d in {(s - t) % n for s in b for t in b if s != t})


def random_pair(n, k, rng):
    """A pair on digits (levels of A, dual levels of B), then moves of whole classes of A and of B
    kept when the pair stays spectral."""
    f = factor(n)
    levels = [(p, i) for p, e in f.items() for i in range(1, e + 1)]
    while True:
        chosen, size = [], 1
        for p, i in rng.sample(levels, len(levels)):
            if k % (size * p) == 0:
                chosen.append((p, i))
                size *= p
        if size == k:
            break
    a, b = [0], [0]
    for p, i in chosen:
        e = f[p]
        r = n // p**e
        a = [(x + t * r * p**(e - i)) % n for x in a for t in range(p)]
        b = [(x + t * r * p**(i - 1)) % n for x in b for t in range(p)]
    divisors = [d for d in range(2, n + 1) if n % d == 0]
    for _ in range(60):
        d = rng.choice(divisors)
        c, move = rng.randrange(d), rng.choice(divisors) * rng.randrange(n)
        a2 = [(x + move) % n if x % d == c else x for x in a]
        if len(set(a2)) == k and is_spectral(n, a2, b):
            a = a2
        if rng.random() < 0.5:
            a, b = b, a
    assert is_spectral(n, a, b) and is_spectral(n, b, a)
    return a, b


def pair_counts(n, x, orders):
    c = dict.fromkeys(orders, 0)
    for s, t in itertools.combinations(x, 2):
        c[n // gcd(s - t, n)] += 1
    return c


def check(n, k, trials):
    rng, seen = random.Random(n + k), set()
    for _ in range(trials):
        a, b = random_pair(n, k, rng)
        m, orders, xa, xb = model(n, k, free=True)
        ca, cb = pair_counts(n, a, orders), pair_counts(n, b, orders)
        seen.add((tuple(ca.values()), tuple(cb.values())))
        for d in orders:
            m.Add(xa[d] == ca[d])
            m.Add(xb[d] == cb[d])
        if cp_model.CpSolver().Solve(m) not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            raise SystemExit(f"a spectral pair breaks the conditions: {sorted(a)}, {sorted(b)}")
    print(f"{n} pulses, {k} onsets: {trials} spectral pairs, {len(seen)} different counts, "
          "all satisfy 1 to 5")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("n", type=int)
    ap.add_argument("k", type=int, nargs="+")
    ap.add_argument("--free", action="store_true")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--trials", type=int, default=60)
    ap.add_argument("--time", type=float, default=600)
    a = ap.parse_args()
    for k in a.k:
        if a.n % k:
            raise SystemExit(f"{k} does not divide {a.n}")
        if a.check:
            check(a.n, k, a.trials)
            continue
        m, orders, xa, xb = model(a.n, k, a.free)
        s = cp_model.CpSolver()
        s.parameters.max_time_in_seconds = a.time
        t = time.time()
        r = s.Solve(m)
        if r == cp_model.INFEASIBLE:
            print(f"{a.n} pulses, {k} onsets: no counts ({time.time() - t:.1f} s)")
        elif r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            print(f"{a.n} pulses, {k} onsets: some counts are left, for example")
            for name, x in (("A", xa), ("B", xb)):
                print(f"  {name}", {d: s.Value(x[d]) for d in orders if s.Value(x[d])})
        else:
            print(f"{a.n} pulses, {k} onsets: undecided after {a.time:.0f} s")


if __name__ == "__main__":
    main()
