# /// script
# requires-python = ">=3.11"
# ///
"""Spectral rhythms of 3q onsets on 36q pulses (q = 5: 15 on 180; q = 7: 21 on 252), the first
filter of step 1: zero sets whose Cayley graph has no 3q-clique by the Delsarte bound.

Exploration, not a Lean proof. Each bound is a dual certificate checked in exact rational
arithmetic (`fractions`); GLPK (the `glpsol` program) only proposes it.

A rhythm A of K = 3q onsets in Z/N, N = 36q, is spectral exactly when the Cayley graph on Z/N
joining x and y when the order of x - y is in Z_A has a K-clique B (Z_A: the divisors d > 1 of N
with Phi_d | A). The zero sets to look at are those that fail the tiling test (3, q, 3q all in Z,
or 9, q, 9q all in Z: Coven and Meyerowitz, J. Algebra 212 (1999), Theorems A and B1), with no
power of 2 and not both 3 and 9 (Phi_d(1) must divide K for the prime powers d in Z_A).

The Delsarte bound (P. Delsarte, Philips Res. Rep. Suppl. 10 (1973), the linear programming
bound). For a clique B, let b_d be the number of ordered pairs of B whose difference has order d,
divided by |B| phi(d). Then b_1 = 1, b_d >= 0, b_d = 0 for d not in Z, sum phi(d) b_d = |B|, and
for every divisor e, sum_d c_d(N/e) b_d >= 0, where c_d is Ramanujan's sum (it is |B^(chi)|^2 / |B|
summed over the characters chi of order e, up to a positive factor). A dual certificate is
y_e >= 0 with sum_e y_e c_d(N/e) <= -phi(d) for every d in Z; then |B| <= 1 + sum_e y_e. When
this is below K, no K-clique exists.

Usage:
    python scripts/fuglede_36q_delsarte.py --q 5 > need.txt   zero sets left for the clique search
"""
import argparse
import os
import subprocess
import sys
import tempfile
from fractions import Fraction
from math import gcd


def phi(n):
    return sum(1 for x in range(1, n + 1) if gcd(x, n) == 1)


def mobius(n):
    res, p = 1, 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            res = -res
        p += 1
    return -res if n > 1 else res


def ramanujan(d, y):
    """c_d(y): the sum of zeta_d^(u y) over the units u modulo d."""
    g = gcd(d, y)
    return mobius(d // g) * phi(d) // phi(d // g)


def setup(q):
    N, K = 36 * q, 3 * q
    DV = [d for d in range(1, N + 1) if N % d == 0]
    divs = [d for d in DV if d >= 3 and d != 4]
    R = {(d, e): ramanujan(d, N // e) for d in DV for e in DV}
    P = {d: phi(d) for d in DV}
    return N, K, DV, divs, R, P


def non_tiling(q, divs):
    ix = {d: i for i, d in enumerate(divs)}
    for m in range(1 << len(divs)):
        h = lambda d: m >> ix[d] & 1
        if h(3) and h(9):
            continue
        if h(q) and ((h(3) and h(3 * q)) or (h(9) and h(9 * q))):
            continue
        yield m, [d for d in divs if h(d)]


def certificate(Z, K, DV, R, P, tmp):
    """Exact y with 1 + sum y_e < K, or None."""
    allowed = [1] + Z
    L = ["Maximize", "obj: " + " + ".join(f"{P[d]} b{d}" for d in allowed), "Subject To",
         "one: b1 = 1"]
    for e in DV:
        L.append(f"c{e}: " + " ".join(f"{'+' if R[(d, e)] >= 0 else '-'} {abs(R[(d, e)])} b{d}"
                                      for d in allowed) + " >= 0")
    L.append("End")
    lp, out = os.path.join(tmp, "d.lp"), os.path.join(tmp, "d.out")
    with open(lp, "w") as f:
        f.write("\n".join(L) + "\n")
    subprocess.run(["glpsol", "--lp", lp, "-o", out], capture_output=True)
    y, rows = {}, False
    with open(out) as f:
        for line in f:
            if "Row name" in line:
                rows = True
            elif "Column name" in line:
                break
            elif rows:
                p = line.split()
                if len(p) >= 2 and p[1].startswith("c"):
                    e = int(p[1][1:])
                    if p[2] == "B" or line.rstrip().endswith("eps"):
                        y[e] = Fraction(0)
                    else:
                        y[e] = -Fraction(float(p[-1])).limit_denominator(10 ** 6)
    y = {e: max(Fraction(0), v) for e, v in y.items()}
    # rounding can leave a column a little short: scale y up (the conditions are homogeneous)
    t = Fraction(1)
    for d in Z:
        s = sum(y.get(e, 0) * R[(d, e)] for e in DV)
        if s >= 0:
            return None
        t = max(t, Fraction(-P[d]) / s)
    y = {e: t * v for e, v in y.items()}
    assert all(sum(y.get(e, 0) * R[(d, e)] for e in DV) <= -P[d] for d in Z)
    bound = 1 + sum(y.values())
    return y if bound < K else None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--q", type=int, default=5)
    q = ap.parse_args().q
    N, K, DV, divs, R, P = setup(q)
    total = cut = 0
    with tempfile.TemporaryDirectory() as tmp:
        for m, Z in non_tiling(q, divs):
            total += 1
            if certificate(Z, K, DV, R, P, tmp):
                cut += 1
            else:
                print(m)
    print(f"N = {N}, K = {K}: {total} non-tiling zero sets, {cut} with a Delsarte certificate "
          f"below {K}, {total - cut} left", file=sys.stderr)


if __name__ == "__main__":
    main()
