# /// script
# requires-python = ">=3.11"
# dependencies = ["ortools>=9.10"]
# ///
"""60 onsets on 720 pulses: numbers of pairs by order, together with the sizes of the classes.

Exploration, not a proof: the solver gives no certificate. The model is that of
`fuglede_pair_counts.py` with the constraints of `notes/problems/fuglede-720.md` added: the sizes of the
classes modulo 3, 9, 5, 2, 4, 8, 16, both places in base 3 linked, and no full classes modulo 80.
"""
import argparse
import random
import sys
import time

sys.path.insert(0, __file__.rsplit("fuglede_720", 1)[0])
from fuglede_pair_counts import model, pair_counts, random_pair  # noqa: E402
from ortools.sat.python import cp_model  # noqa: E402

N, K = 720, 60


def build(linked=True, exclude=(3,), free=False):
    """The program. `exclude`: the primes p whose full classes modulo 720 / p^e are ruled out."""
    m, orders, xa, xb = model(N, K, free)

    def prod(u, v, hi):
        z = m.NewIntVar(0, hi, "")
        m.AddMultiplicationEquality(z, [u, v])
        return z

    cls = {}
    for name, x in (("a", xa), ("b", xb)):
        for e in (3, 9, 5, 2, 4, 8, 16):
            cap = 20 if e == 9 else K
            c = cls[name, e] = [m.NewIntVar(0, cap, f"{name}{e}_{i}") for i in range(e)]
            m.Add(sum(c) == K)
            same = sum(x[q] for q in orders if (N // e) % q == 0)  # pairs that agree modulo e
            m.Add(sum(prod(v, v, cap * cap) for v in c) == K + 2 * same)
        for big, small in ((9, 3), (4, 2), (8, 4), (16, 8)):
            for i in range(small):
                m.Add(cls[name, small][i] == sum(cls[name, big][j] for j in range(i, big, small)))
    # base 3: |A_(s,u)| |B_t| = 20 m_s + 60 r
    for one, two in (("a", "b"), ("b", "a")):
        ms = [m.NewIntVar(0, 20, f"m{one}{s}") for s in range(3)]
        for s in range(3):
            for u in range(3):
                for t in range(3):
                    r = m.NewIntVar(0, 20, "")
                    m.Add(prod(cls[one, 9][s + 3 * u], cls[two, 3][t], 1200) == 20 * ms[s] + 60 * r)
        if linked:
            m.Add(sum(ms) >= 1)
    # base 5: |A_u| |B_r| = 12 m + 60 r
    m5 = m.NewIntVar(0, 60, "m5")
    for u in cls["a", 5]:
        for v in cls["b", 5]:
            m.Add(prod(u, v, 3600) == 12 * m5 + 60 * m.NewIntVar(0, 60, ""))
    # base 2: 60 divides the products
    for h in (1, 2, 3):
        for u in cls["a", 2**h]:
            for v in cls["b", 2 ** (4 - h)]:
                m.Add(prod(u, v, 3600) == 60 * m.NewIntVar(0, 60, ""))
    # no full classes, so an order is missing
    for x in (xa, xb):
        for p in exclude:
            e = {3: 2, 5: 1}[p]
            miss = []
            for d in orders:
                if (N // p**e) % d == 0:
                    b = m.NewBoolVar("")
                    miss.append(b)
                    for i in range(e + 1):
                        m.Add(x[d * p**i] == 0).OnlyEnforceIf(b)
            m.AddBoolOr(miss)
    return m, orders, xa, xb, cls


def check(trials):
    """Spectral pairs built at random satisfy all but the last two assumptions."""
    rng, seen = random.Random(720), set()
    for _ in range(trials):
        a, b = random_pair(N, K, rng)
        m, orders, xa, xb, cls = build(linked=False, exclude=(), free=True)
        for name, x, pts in (("a", xa, a), ("b", xb, b)):
            for d, c in pair_counts(N, pts, orders).items():
                m.Add(x[d] == c)
            for e in (3, 9, 5, 2, 4, 8, 16):
                sizes = [sum(q % e == i for q in pts) for i in range(e)]
                for v, c in zip(cls[name, e], sizes):
                    m.Add(v == c)
                if e == 9:
                    seen.add((name, tuple(sizes)))
        if cp_model.CpSolver().Solve(m) not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            raise SystemExit(f"a spectral pair breaks the constraints: {sorted(a)}, {sorted(b)}")
    print(f"{trials} spectral pairs satisfy the constraints; {len(seen)} different sizes modulo 9")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--time", type=float, default=1800)
    ap.add_argument("--unlinked", action="store_true", help="do not ask that both places are linked")
    ap.add_argument("--free", action="store_true", help="a control: allow rhythms that tile")
    ap.add_argument("--exclude", type=int, nargs="*", default=[3])
    ap.add_argument("--check", type=int, default=0)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args()
    if a.check:
        return check(a.check)
    m, orders, xa, xb, cls = build(not a.unlinked, a.exclude, a.free)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = a.time
    s.parameters.num_workers = 14
    s.parameters.random_seed = a.seed
    t = time.time()
    r = s.Solve(m)
    print(vars(a), s.StatusName(r), f"{time.time() - t:.1f} s")
    if r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        for name, x in (("a", xa), ("b", xb)):
            print(name, {d: s.Value(x[d]) for d in orders if s.Value(x[d])})
            for e in (3, 9, 5, 2, 4, 8, 16):
                print("   mod", e, [s.Value(v) for v in cls[name, e]])


if __name__ == "__main__":
    main()
