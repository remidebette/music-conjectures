# /// script
# requires-python = ">=3.11"
# ///
"""Spectral rhythms of 15 or 45 onsets on 270 pulses, the last step: can a rhythm have one of the
zero sets that a counterexample to Fuglede's conjecture would need?

Exploration, not a Lean proof. Each infeasibility is a Farkas certificate checked in exact rational
arithmetic, by the branch and bound of `fuglede_36q_realise.py` (its docstring states the
certificate); GLPK (the `glpsol` program) only proposes the certificates.

The question. `fuglede_270_delsarte.py` and `fuglede_cyclic_cliques.cpp` list the zero sets P
that fail the tiling test and whose Cayley graph on Z/270 may have a K-clique: the minimal ones
with a clique, and those the clique search left undecided. A counterexample exists exactly when,
for one of them,

    a K-subset A of Z/270 has Phi_d | A for every d in P, and Z_A fails the tiling test

(the tiling test is stated in `fuglede_270_delsarte.py`).

Rational rows. Write a in Z/270 as (j, k, r, s, t): j = a mod 2, k = a mod 5, and
a mod 27 = r + 3 s + 9 t (base-3 digits). For d = 2^x 5^y 3^z, A(zeta_d) = 0 is, as in
`fuglede_36q_realise.py`, the tensor product of one rational condition per prime (the cyclotomic
fields of 2, 5 and 27 are linearly disjoint):
    2^x: x = 0 the sum over j; x = 1 the difference j = 0 minus j = 1;
    5^y: y = 0 the sum over k; y = 1 the values at k = 1..4 minus the value at k = 0;
    3^z: z = 0 the sum; z = 1 the sums at r = 1, 2 minus that at r = 0; z = 2 for each r, the
         sums at s = 1, 2 minus that at s = 0; z = 3 for each (r, s), the values at t = 1, 2
         minus that at t = 0.
Each row has coefficients in {-1, 0, 1}, there are phi(d) of them, and Phi_d | A iff all vanish.
`check_rows` compares this with exact division by Phi_d on random and structured rhythms.

Cases. Write G_i (i = 1, 2, 3) for "Phi_(3^i) and Phi_(5 * 3^i) both divide A". Through the rows,
G_i holds iff in every class k mod 5 the counts of A do not depend on the i-th digit (the earlier
digits fixed): F_i, the failure of G_i, says that for some k and earlier digits they do. With the
exclusions of `fuglede_270_delsarte.py`, Z_A fails the tiling test iff 5 is not in Z_A, or 5 is in
Z_A and F_1, F_2, F_3 all hold (K = 15), or at least two of them hold (K = 45). Symmetries that
keep Z_A and the size:
    translation by 54 moves k by -1 and keeps a mod 54; by 10 it moves r by 1 (the digit-1
    fibres onto each other) and keeps k; by 30 it moves s by 1 and keeps k and r; by 90 it
    moves t by 1 and keeps k, r and s;
    multiplication by a unit u = 1 mod 54 fixes the class k = 0 and every digit, and maps any
    class k != 0 to k = 1 (Galois conjugation keeps Z_A).
A counterexample is therefore, up to these, in one of the following cases, besides Phi_d | A for
d in P:
    "no5" (only if 5 is not in P): count(k = 0) > count(k = 1);
    otherwise Phi_5 | A and, writing F_1 for count(0, r = 0) > count(0, r = 1),
      K = 15: F_1, count(k2, r2, s = 0) > count(k2, r2, s = 1), and
              count(k3, r3, s3, t = 0) > count(k3, r3, s3, t = 1), with k2 in {0, 1}, and
              k3 in {0, 1} when k2 = 0;
      K = 45: F_1 with count(k2, r2, s = 0) > count(k2, r2, s = 1), k2 in {0, 1}; or F_1 with
              count(k3, r3, s3, t = 0) > count(k3, r3, s3, t = 1), k3 in {0, 1}; or
              count(0, 0, s = 0) > count(0, 0, s = 1) with that t-condition, k3 in {0, 1}.
Each case is an integer program in 270 variables in {0, 1}, decided by the branch and bound.

Usage (glpsol on PATH; the zero sets as `fuglede_cyclic_cliques.cpp` prints them):
    python scripts/fuglede_270_realise.py --k 15 --jobs 5 cliques15.txt
    python scripts/fuglede_270_realise.py --k 45 --cap 3000 cliques45.txt   at most 3000 nodes a case
    python scripts/fuglede_270_realise.py --k 15 --check                     only check the rows
"""
import argparse
import os
import random
import sys
import tempfile
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fuglede_36q_realise as bb  # noqa: E402

N = 270
K = 15
INDEX = {}


def configure(k):
    global K, INDEX
    K = k
    bb.N, bb.K = N, k
    bb.DIVISORS = [d for d in range(2, N + 1) if N % d == 0]
    INDEX = {coords(a): a for a in range(N)}


def coords(a):
    m = a % 27
    return (a % 2, a % 5, m % 3, (m // 3) % 3, m // 9)


def tiles(Z):
    t = [s for s in (3, 9, 27) if s in Z]
    return 5 in Z and len(t) == (1 if K == 15 else 2) and all(5 * s in Z for s in t)

# ---------- the rational rows ----------


DIGITS = [(r, s, t) for r in range(3) for s in range(3) for t in range(3)]


def ops3(z):
    if z == 0:
        return [[1] * 27]
    if z == 1:
        return [[(g[0] == r1) - (g[0] == 0) for g in DIGITS] for r1 in (1, 2)]
    if z == 2:
        return [[(g[0] == r0 and g[1] == s1) - (g[0] == r0 and g[1] == 0) for g in DIGITS]
                for r0 in range(3) for s1 in (1, 2)]
    return [[(g[:2] == (r0, s0) and g[2] == t1) - (g[:2] == (r0, s0) and g[2] == 0) for g in DIGITS]
            for r0 in range(3) for s0 in range(3) for t1 in (1, 2)]


def rows(d):
    x, y, z = bb.val(d, 2), bb.val(d, 5), bb.val(d, 3)
    o2 = [[1, 1]] if x == 0 else [[1, -1]]
    o5 = [[1] * 5] if y == 0 else [[(k == kk) - (k == 0) for k in range(5)] for kk in range(1, 5)]
    out = []
    for R2 in o2:
        for R5 in o5:
            for R3 in ops3(z):
                co = {}
                for (j, k, r, s, t), a in INDEX.items():
                    c = R2[j] * R5[k] * R3[9 * r + 3 * s + t]
                    if c:
                        co[a] = c
                out.append(co)
    return out


def check_rows(trials=600, seed=1):
    rnd = random.Random(seed)
    R = {d: rows(d) for d in bb.DIVISORS}
    tests = [rnd.sample(range(N), K) for _ in range(trials // 2)]
    for _ in range(trials // 2):
        A = set()
        while len(A) < K:
            g = rnd.choice([2, 3, 5, 6, 9, 10, 15, 27, 45])
            st = rnd.randrange(N)
            A |= {(st + N // g * i) % N for i in range(g)}
        tests.append(sorted(A))
    hits = 0
    for A in tests:
        S = set(A)
        for d in bb.DIVISORS:
            by_rows = all(sum(c for a, c in co.items() if a in S) == 0 for co in R[d])
            assert by_rows == bb.divides(d, A), (A, d)
            hits += by_rows
    return len(tests), hits

# ---------- cases ----------


def count(pred):
    return {a: 1 for key, a in INDEX.items() if pred(*key)}


def failure(i, k0, pre):
    """The row for count(k0, pre, digit i = 0) > count(k0, pre, digit i = 1), as <= -1."""
    def at(v):
        return count(lambda j, k, r, s, t: k == k0 and (r, s, t)[:i - 1] == pre
                     and (r, s, t)[i - 1] == v)
    return bb.minus(at(1), at(0))


def cases(P):
    """(name, equality rows, rows that must be <= -1)."""
    base = [co for d in P for co in rows(d)]
    out = []
    if 5 not in P:
        out.append(("no5", base, [bb.minus(count(lambda j, k, r, s, t: k == 1),
                                           count(lambda j, k, r, s, t: k == 0))]))
    eqs = base if 5 in P else base + rows(5)
    f1 = failure(1, 0, ())
    cells3 = lambda ks: [(k, r, s) for k in ks for r in range(3) for s in range(3)]
    if K == 15:
        for k2 in (0, 1):
            for r2 in range(3):
                f2 = failure(2, k2, (r2,))
                for k3, r3, s3 in cells3((0, 1) if k2 == 0 else range(5)):
                    out.append((f"F1 F2:k{k2}r{r2} F3:k{k3}r{r3}s{s3}", eqs,
                                [f1, f2, failure(3, k3, (r3, s3))]))
    else:
        for k2 in (0, 1):
            for r2 in range(3):
                out.append((f"F1 F2:k{k2}r{r2}", eqs, [f1, failure(2, k2, (r2,))]))
        for k3, r3, s3 in cells3((0, 1)):
            out.append((f"F1 F3:k{k3}r{r3}s{s3}", eqs, [f1, failure(3, k3, (r3, s3))]))
        f2 = failure(2, 0, (0,))
        for k3, r3, s3 in cells3((0, 1)):
            out.append((f"F2 F3:k{k3}r{r3}s{s3}", eqs, [f2, failure(3, k3, (r3, s3))]))
    return out

# ---------- branch and bound ----------


def decide(eqs, ineqs, tmp, cap):
    """The branch and bound of `fuglede_36q_realise.decide`, stopped after `cap` nodes."""
    stack, nodes = [{}], 0
    while stack:
        if cap and nodes >= cap:
            return "cap", nodes
        fixed = stack.pop()
        nodes += 1
        free = [a for a in range(N) if a not in fixed]
        if not free:
            xi = [fixed[a] for a in range(N)]
            if bb.exact_ok(xi, eqs, ineqs):
                return "solution", [a for a in range(N) if xi[a]]
            continue
        x = bb.primal(eqs, ineqs, fixed, tmp)
        if x is None:
            if bb.certified(eqs, ineqs, fixed, tmp):
                continue
            b = free[0]
        else:
            frac = [a for a in free if 1e-6 < x[a] < 1 - 1e-6]
            if not frac:
                xi = [round(v) for v in x]
                if bb.exact_ok(xi, eqs, ineqs):
                    return "solution", [a for a in range(N) if xi[a]]
                frac = free
            best = None
            for a in sorted(frac, key=lambda a: abs(x[a] - 0.5))[:8]:
                closed = sum(bb.primal(eqs, ineqs, {**fixed, a: v}, tmp) is None for v in (0, 1))
                if best is None or closed > best[0]:
                    best = (closed, a)
                if closed == 2:
                    break
            b = best[1]
        stack.append({**fixed, b: 0})
        stack.append({**fixed, b: 1})
    return "infeasible", nodes


def job(arg):
    k, cap, P, i = arg
    configure(k)
    name, eqs, ineqs = cases(P)[i]
    with tempfile.TemporaryDirectory() as tmp:
        status, info = decide(eqs, ineqs, tmp, cap)
    return P, name, status, info


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--k", type=int, choices=(15, 45), default=15)
    ap.add_argument("--cap", type=int, default=0, help="nodes a case at most (0: no limit)")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--check", action="store_true")
    ap.add_argument("patterns", nargs="?")
    args = ap.parse_args()
    configure(args.k)
    n, hits = check_rows()
    print(f"N = {N}, K = {K}: rows agree with division by Phi_d on {n} rhythms "
          f"({hits} divisibilities)", flush=True)
    if args.check:
        return
    pats = [P for kind, P in bb.read_patterns(args.patterns)]
    work = [(args.k, args.cap, P, i) for P in pats for i in range(len(cases(P)))]
    nodes, open_cases, found = {}, [], []
    with Pool(args.jobs) as pool:
        for P, name, status, info in pool.imap_unordered(job, work):
            key = tuple(P)
            if status == "solution":
                Z = bb.zero_set(info)
                print(f"{P}: case {name}: A = {info}, Z_A = {Z}, tiles: {tiles(Z)}", flush=True)
                found.append(P)
            elif status == "cap":
                print(f"{P}: case {name}: undecided after {info} nodes", flush=True)
                open_cases.append((P, name))
            else:
                nodes[key] = nodes.get(key, 0) + info
    for P in pats:
        n = len(cases(P))
        if tuple(P) in nodes and P not in found and all(Q != P for Q, _ in open_cases):
            print(f"{P}: no {K}-onset rhythm ({n} cases, {nodes[tuple(P)]} nodes)")
    print(f"zero sets: {len(pats)}; with a rhythm: {len(set(map(tuple, found)))}; cases left "
          f"undecided: {len(open_cases)}; nodes in the decided cases: {sum(nodes.values())}")


if __name__ == "__main__":
    main()
