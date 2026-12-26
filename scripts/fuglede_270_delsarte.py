# /// script
# requires-python = ">=3.11"
# ///
"""Spectral rhythms of 15 or 45 onsets on 270 pulses, step 1: the zero sets that a counterexample
to Fuglede's conjecture could have, after the Delsarte filter.

Exploration, not a Lean proof. Each Delsarte bound is a dual certificate checked in exact rational
arithmetic (the function `certificate` of `fuglede_36q_delsarte.py`, which states the bound);
GLPK (the `glpsol` program) only proposes it.

A rhythm A of K onsets in Z/270 (270 = 2 * 3^3 * 5) has the zero set Z_A = {d | 270, d > 1 :
Phi_d | A}. The zero sets to look at:

* 2 is not in Z_A (K is odd), and Z_A holds at most v_3(K) of 3, 9, 27: the product of Phi_s(1)
  over the prime powers s in Z_A divides A(1) = K, since the Phi_s are coprime.
* Z_A fails the tiling test. K = 15 and K = 45 have two prime factors, so A tiles exactly when
  (T1) and (T2) hold (Coven and Meyerowitz, J. Algebra 212 (1999), Theorems A and B1): 5 is in
  Z_A, exactly v_3(K) of 3, 9, 27 are, and 5 * 3^i is in Z_A for each 3^i in Z_A.

A zero set Z with a spectrum B (a K-clique of the Cayley graph on Z/270 joining x and y when the
order of x - y is in Z) survives the Delsarte bound below K. The program prints, one per line in
an order where every subset comes before its supersets, the zero sets that survive, as lists of
divisors ("-" for the empty set), and a summary on standard error.

Usage:
    python scripts/fuglede_270_delsarte.py --k 15 > need15.txt
    python scripts/fuglede_270_delsarte.py --k 45 > need45.txt
"""
import argparse
import os
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fuglede_36q_delsarte as delsarte  # noqa: E402

N = 270
THREES = (3, 9, 27)


def tiles(Z, K):
    t = [s for s in THREES if s in Z]
    return 5 in Z and len(t) == (1 if K == 15 else 2) and all(5 * s in Z for s in t)


def zero_sets(K):
    divs = [d for d in range(3, N + 1) if N % d == 0]
    for m in range(1 << len(divs)):
        Z = [d for i, d in enumerate(divs) if m >> i & 1]
        if sum(s in Z for s in THREES) > (1 if K == 15 else 2) or tiles(Z, K):
            continue
        yield Z


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--k", type=int, choices=(15, 45), default=15)
    K = ap.parse_args().k
    DV = [d for d in range(1, N + 1) if N % d == 0]
    R = {(d, e): delsarte.ramanujan(d, N // e) for d in DV for e in DV}
    P = {d: delsarte.phi(d) for d in DV}
    total = cut = 0
    with tempfile.TemporaryDirectory() as tmp:
        for Z in zero_sets(K):
            total += 1
            if delsarte.certificate(Z, K, DV, R, P, tmp):
                cut += 1
            else:
                print(",".join(map(str, Z)) if Z else "-")
    print(f"N = {N}, K = {K}: {total} non-tiling zero sets, {cut} with a Delsarte certificate "
          f"below {K}, {total - cut} left", file=sys.stderr)


if __name__ == "__main__":
    main()
