# /// script
# requires-python = ">=3.11"
# ///
"""Spectral rhythms of 3q onsets on 36q pulses (q = 5: 15 on 180; q = 7: 21 on 252), step 2: can
a rhythm have one of the zero sets that a counterexample to Fuglede's conjecture would need?

Exploration, not a Lean proof. Each infeasibility below is a certificate checked in exact rational
arithmetic (`fractions`); GLPK (the `glpsol` program) only proposes the certificates.

The question. Write N = 36q, K = 3q. `fuglede_36q_delsarte.py` and `fuglede_36q_cliques.cpp`
list the zero sets P (sets of divisors d > 1 of N) that fail the tiling test and whose Cayley
graph on Z/N (the elements of order in P) may have a K-clique: the minimal ones with a clique,
and those the search left undecided. A rhythm A with |A| = K and Phi_d | A(X) for every d in P
is then spectral (a K-clique B is a spectrum), so a counterexample on N pulses exists exactly
when, for some P with a clique,

    a K-subset A of Z/N has Phi_d | A for every d in P, and Z_A fails the tiling test,

where the tiling test is "3, q, 3q all in Z_A, or 9, q, 9q all in Z_A" (Coven and Meyerowitz,
J. Algebra 212 (1999), Theorems A and B1: (T1) and (T2) for a size with two prime factors).

Rational rows. Write a in Z/N as (j, k, r, s) with j = a mod 4, k = a mod q, a mod 9 = r + 3s
(r, s in {0, 1, 2}). For d = 2^x q^y 3^z, A(zeta_d) = 0 is equivalent, after a Galois conjugation,
to sum over A of zeta_(2^x)^j zeta_(q^y)^k zeta_(3^z)^(r + 3s) = 0. The three cyclotomic fields
are linearly disjoint, so this is the tensor product of three rational conditions, one per prime:
    2^x: x = 0 the sum over j; x = 1 the alternating sum; x = 2 the two differences j=0 - j=2 and
         j=1 - j=3 (1, i are a basis);
    q^y: y = 0 the sum over k; y = 1 the values at k = 1..q-1 minus the value at k = 0;
    3^z: z = 0 the sum; z = 1 the sums over s at r = 1, 2 minus that at r = 0; z = 2 for each r,
         the values at s = 1, 2 minus that at s = 0 (1, zeta_9, zeta_9^2 are a basis over Q(zeta_3)).
Each row has coefficients in {-1, 0, 1} and there are phi(d) of them; Phi_d | A iff all vanish.
`check_rows` compares this with exact division by Phi_d on random and structured rhythms.

Cases. Z_A fails the tiling test iff q is not in Z_A, or q is in Z_A, (3, 3q) are not both in
Z_A and (9, 9q) are not both in Z_A. Through the rows:
    q not in Z_A       iff the counts of A modulo q are not all equal;
    3 and 3q in Z_A    iff for each k the counts of A at (k, r) do not depend on r;
    9 and 9q in Z_A    iff for each (k, r) the counts at (k, r, s) do not depend on s.
A translation by 36 moves k by 1 (36 = 1 mod 5 and mod 7); one by a multiple of 4q moves r by 1;
one by a multiple of 12q moves s by q (mod 3) and keeps k and r. So, up to translation, a
counterexample satisfies one of the following, besides Phi_d | A (d in P):
    "noq" (only if q is not in P): count(k = 0) > count(k = 1);
    "k<k0>r<r0>" (k0 in Z/q, r0 in Z/3): Phi_q | A, count(k=0, r=0) > count(k=0, r=1), and
        count(k0, r0, s=0) > count(k0, r0, s=1).
Each case is an integer program in N variables in {0, 1}. Branch and bound decides it, branching
on the variable (among 8 tried) whose two children the LP closes best: at every leaf a Farkas
certificate (multipliers for the rows, nonnegative ones for the inequalities) is found by GLPK in
floating point, rounded to rationals, and checked exactly: the combined inequality c . x <= beta
holds for every solution, and the minimum of c . x over the box of the leaf is above beta. A 0/1
point found on the way is checked exactly and reported.

Usage (glpsol on PATH; the zero sets as `fuglede_36q_cliques.cpp` prints them):
    python scripts/fuglede_36q_realise.py --q 5 cliques5.txt
    python scripts/fuglede_36q_realise.py --q 7 --check       only check the rows against Phi_d
"""
import os
import random
import re
import subprocess
import sys
import tempfile
from fractions import Fraction
from math import gcd

Q = 5
N, K = 36 * Q, 3 * Q
DIVISORS = []


def configure(q):
    global Q, N, K, DIVISORS, INDEX
    Q, N, K = q, 36 * q, 3 * q
    DIVISORS = [d for d in range(2, N + 1) if N % d == 0]
    INDEX = {coords(a): a for a in range(N)}


# ---------- exact cyclotomic divisibility (independent of the rows) ----------


def pdivmod(a, m):
    """Division of an integer polynomial by a monic one (coefficients low degree first)."""
    a = a[:]
    q = [0] * max(1, len(a) - len(m) + 1)
    while len(a) >= len(m) and any(a):
        c, k = a[-1], len(a) - len(m)
        q[k] = c
        for i, y in enumerate(m):
            a[k + i] -= c * y
        while a and a[-1] == 0:
            a.pop()
    return q, a


CYC = {}


def cyclotomic(n):
    if n not in CYC:
        num = [-1] + [0] * (n - 1) + [1]
        for d in range(1, n):
            if n % d == 0:
                num, r = pdivmod(num, cyclotomic(d))
                assert not any(r)
        while num and num[-1] == 0:
            num.pop()
        CYC[n] = num
    return CYC[n]


def divides(d, A):
    poly = [0] * (max(A) + 1)
    for a in A:
        poly[a] += 1
    return not any(pdivmod(poly, cyclotomic(d))[1])


def zero_set(A):
    return [d for d in DIVISORS if divides(d, A)]


def tiles(Z):
    return (3 in Z and Q in Z and 3 * Q in Z) or (9 in Z and Q in Z and 9 * Q in Z)


def find_spectrum(Z):
    """A K-clique containing 0 in the graph on Z/N joining x, y when the order of x - y is in Z."""
    S = {x for x in range(1, N) if N // gcd(x, N) in Z}

    def ext(cl, cands):
        if len(cl) == K:
            return cl
        for i, v in enumerate(cands):
            if len(cl) + len(cands) - i < K:
                return None
            r = ext(cl + [v], [u for u in cands[i + 1:] if (u - v) % N in S])
            if r:
                return r
        return None

    return ext([0], sorted(S))

# ---------- the rational rows ----------


def coords(a):
    return (a % 4, a % Q, (a % 9) % 3, (a % 9) // 3)


INDEX = {}


def val(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def ops(x, y, z):
    o2 = {0: [[1, 1, 1, 1]], 1: [[1, -1, 1, -1]], 2: [[1, 0, -1, 0], [0, 1, 0, -1]]}[x]
    o5 = [[1] * Q] if y == 0 else [[(k == kk) - (k == 0) for k in range(Q)] for kk in range(1, Q)]
    if z == 0:
        o3 = [[1] * 9]
    elif z == 1:
        o3 = [[(r == rr) - (r == 0) for r in range(3) for s in range(3)] for rr in (1, 2)]
    else:
        o3 = [[(r == r0 and s == ss) - (r == r0 and s == 0) for r in range(3) for s in range(3)]
              for r0 in range(3) for ss in (1, 2)]
    return o2, o5, o3


def rows(d):
    o2, o5, o3 = ops(val(d, 2), val(d, Q), val(d, 3))
    out = []
    for R2 in o2:
        for R5 in o5:
            for R3 in o3:
                co = {}
                for (j, k, r, s), a in INDEX.items():
                    c = R2[j] * R5[k] * R3[3 * r + s]
                    if c:
                        co[a] = c
                out.append(co)
    return out


def check_rows(trials=600, seed=1):
    rnd = random.Random(seed)
    R = {d: rows(d) for d in DIVISORS}
    tests = [[12 * i for i in range(K)]]
    for _ in range(trials // 2):
        tests.append(rnd.sample(range(N), K))
    for _ in range(trials // 2):
        A = set()
        while len(A) < K:
            g = rnd.choice([2, 3, 4, Q, 6, 9, 2 * Q, 3 * Q])
            st = rnd.randrange(N)
            A |= {(st + N // g * i) % N for i in range(g)}
        tests.append(sorted(A))
    hits = 0
    for A in tests:
        S = set(A)
        for d in DIVISORS:
            by_rows = all(sum(c for a, c in co.items() if a in S) == 0 for co in R[d])
            assert by_rows == divides(d, A), (A, d)
            hits += by_rows
    return len(tests), hits

# ---------- cases ----------


def count(pred):
    return {a: 1 for (j, k, r, s), a in INDEX.items() if pred(j, k, r, s)}


def minus(u, v):
    co = dict(u)
    for a, c in v.items():
        co[a] = co.get(a, 0) - c
    return {a: c for a, c in co.items() if c}


def cases(P):
    """(name, equality rows, rows that must be <= -1)."""
    base = [co for d in P for co in rows(d)]
    out = []
    if Q not in P:
        out.append(("noq", base, [minus(count(lambda j, k, r, s: k == 1),
                                        count(lambda j, k, r, s: k == 0))]))
    eqs = base if Q in P else base + rows(Q)
    q1 = minus(count(lambda j, k, r, s: k == 0 and r == 1), count(lambda j, k, r, s: k == 0 and r == 0))
    for k0 in range(Q):
        for r0 in range(3):
            q2 = minus(count(lambda j, k, r, s: (k, r, s) == (k0, r0, 1)),
                       count(lambda j, k, r, s: (k, r, s) == (k0, r0, 0)))
            out.append((f"k{k0}r{r0}", eqs, [q1, q2]))
    return out

# ---------- branch and bound with exact Farkas certificates ----------


def glpsol(text, tmp):
    lp, out = os.path.join(tmp, "p.lp"), os.path.join(tmp, "p.sol")
    with open(lp, "w") as f:
        f.write(text)
    res = subprocess.run(["glpsol", "--lp", lp, "-w", out], capture_output=True, text=True)
    if "HAS NO PRIMAL FEASIBLE" in res.stdout or "PROBLEM HAS NO" in res.stdout:
        return None
    vals = {}
    with open(out) as f:
        for line in f:
            p = line.split()
            if p and p[0] == "j":
                vals[int(p[1])] = float(p[3])
    return vals


def lin(co, name="x"):
    return " ".join(f"{'+' if c > 0 else '-'} {abs(c)} {name}{a}" for a, c in sorted(co.items()))


def primal(eqs, ineqs, fixed, tmp):
    L = ["Minimize", "obj: " + " + ".join(f"0 x{a}" for a in range(N)), "Subject To"]
    L.append("card: " + " ".join(f"+ x{a}" for a in range(N)) + f" = {K}")
    L += [f"e{n}: {lin(co)} = 0" for n, co in enumerate(eqs)]
    L += [f"q{n}: {lin(co)} <= -1" for n, co in enumerate(ineqs)]
    L.append("Bounds")
    L += [f"x{a} = {fixed[a]}" if a in fixed else f"0 <= x{a} <= 1" for a in range(N)]
    L.append("End")
    v = glpsol("\n".join(L) + "\n", tmp)
    return None if v is None else [v[a + 1] for a in range(N)]


def farkas(eqs, ineqs, fixed, tmp):
    """Multipliers (l_card, l_e..., m_q...) from GLPK, rounded; None if GLPK finds none."""
    allr = [{a: 1 for a in range(N)}] + eqs + ineqs
    ne = 1 + len(eqs)
    col = {a: {} for a in range(N)}
    for n, co in enumerate(allr):
        for a, c in co.items():
            col[a][n] = c
    names = [f"l{n}" for n in range(len(allr))]
    free = [a for a in range(N) if a not in fixed]
    objc = {n: 0 for n in range(len(allr))}
    objc[0] -= K
    for n in range(ne, len(allr)):
        objc[n] += 1
    for a, v in fixed.items():
        if v:
            for n, c in col[a].items():
                objc[n] += c
    terms = [f"{'+' if c >= 0 else '-'} {abs(c)} l{n}" for n, c in objc.items()]
    terms += [f"+ 1 w{a}" for a in free]
    L = ["Maximize", "obj: " + " ".join(terms), "Subject To"]
    for a in free:
        L.append(f"c{a}: w{a} " + " ".join(f"{'-' if c > 0 else '+'} {abs(c)} l{n}"
                                          for n, c in col[a].items()) + " <= 0")
    L.append("Bounds")
    L += [f"-1 <= l{n} <= 1" if n < ne else f"0 <= l{n} <= 1" for n in range(len(allr))]
    L += [f"-inf <= w{a} <= 0" for a in free]
    L.append("End")
    v = glpsol("\n".join(L) + "\n", tmp)
    if v is None:
        return None
    lam = [Fraction(v[n + 1]).limit_denominator(10 ** 6) for n in range(len(allr))]
    return lam, allr, ne


def certified(eqs, ineqs, fixed, tmp):
    """True if an exact Farkas certificate shows the leaf has no solution in its box."""
    got = farkas(eqs, ineqs, fixed, tmp)
    if got is None:
        return False
    lam, allr, ne = got
    if any(l < 0 for l in lam[ne:]):
        return False
    c = [Fraction(0)] * N
    for l, co in zip(lam, allr):
        if l:
            for a, x in co.items():
                c[a] += l * x
    beta = lam[0] * K - sum(lam[ne:])
    low = sum(min(Fraction(0), c[a]) if a not in fixed else c[a] * fixed[a] for a in range(N))
    return low > beta


def exact_ok(x, eqs, ineqs):
    return (sum(x) == K and all(sum(c * x[a] for a, c in co.items()) == 0 for co in eqs)
            and all(sum(c * x[a] for a, c in co.items()) <= -1 for co in ineqs))


def decide(eqs, ineqs, tmp):
    """('infeasible', nodes) or ('solution', A)."""
    stack, nodes = [{}], 0
    while stack:
        fixed = stack.pop()
        nodes += 1
        free = [a for a in range(N) if a not in fixed]
        if not free:
            xi = [fixed[a] for a in range(N)]
            if exact_ok(xi, eqs, ineqs):
                return "solution", [a for a in range(N) if xi[a]]
            continue
        x = primal(eqs, ineqs, fixed, tmp)
        if x is None:
            if certified(eqs, ineqs, fixed, tmp):
                continue
            b = free[0]
        else:
            frac = [a for a in free if 1e-6 < x[a] < 1 - 1e-6]
            if not frac:
                xi = [round(v) for v in x]
                if exact_ok(xi, eqs, ineqs):
                    return "solution", [a for a in range(N) if xi[a]]
                frac = free
            best = None
            for a in sorted(frac, key=lambda a: abs(x[a] - 0.5))[:8]:
                closed = sum(primal(eqs, ineqs, {**fixed, a: v}, tmp) is None for v in (0, 1))
                if best is None or closed > best[0]:
                    best = (closed, a)
                if closed == 2:
                    break
            b = best[1]
        stack.append({**fixed, b: 0})
        stack.append({**fixed, b: 1})
    return "infeasible", nodes


def read_patterns(path):
    pats = []
    with open(path) as f:
        for line in f:
            p = line.split()
            if len(p) == 2 and p[0] in ("clique", "undecided"):
                pats.append((p[0], [int(d) for d in p[1].split(",")]))
    return pats


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--q", type=int, default=5)
    ap.add_argument("--check", action="store_true")
    ap.add_argument("patterns", nargs="?")
    args = ap.parse_args()
    configure(args.q)
    n, hits = check_rows()
    print(f"N = {N}: rows agree with division by Phi_d on {n} rhythms ({hits} divisibilities)",
          flush=True)
    if args.check:
        return
    survivors, nodes = [], 0
    with tempfile.TemporaryDirectory() as tmp:
        for kind, P in read_patterns(args.patterns):
            total, found = 0, None
            for name, eqs, ineqs in cases(P):
                status, info = decide(eqs, ineqs, tmp)
                if status == "solution":
                    found = (name, info)
                    break
                total += info
            nodes += total
            if found:
                A = found[1]
                Z = zero_set(A)
                B = find_spectrum(Z)
                print(f"{P} ({kind}): case {found[0]}: A = {A}, Z_A = {Z}, tiles: {tiles(Z)}, "
                      f"B = {B}", flush=True)
                survivors.append((P, A))
            else:
                print(f"{P} ({kind}): no {K}-onset rhythm ({len(cases(P))} cases, {total} nodes)",
                      flush=True)
    print(f"patterns with a rhythm: {len(survivors)}; nodes in all: {nodes}")


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    main()
