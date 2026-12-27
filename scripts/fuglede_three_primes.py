# /// script
# requires-python = ">=3.11"
# ///
"""Which sizes of a spectral rhythm the general steps settle, on a pulse cycle of n pulses.

A plan check, not a proof: for each size k from 1 to n it says which step proves that a nonempty
spectral rhythm with k onsets tiles the cycle, or that no spectral rhythm has k onsets. The steps,
for n with prime factors p, each with exponent e = v_p(n) and cofactor r = n / p^e:

* `two`: n has at most two prime factors (`SpectralTwoPrimes.lean`).
* `drop p`: p odd, p does not divide k, and r is settled. Both members of a spectral pair then map
  one to one into Z/r, where they form a spectral pair (A. Uyar, doi:10.5281/zenodo.25109611,
  Lemma 1 p. 4, a preprint). The Lean proof of the step is needed for each e that appears.
* `bound p`: the frequencies of a spectrum that agree modulo r are at most p^m, with p^m dividing
  k and m <= e, so k <= r p^min(e, v_p(k)) (`card_class_le`, `SpectralCoprimeFactor.lean`). A size
  above this bound has no spectral rhythm.
* `class p`: r divides k. Then every class modulo r holds p^m onsets, and (T1) and (T2) hold
  (`cyclotomic_dvd_class`, the same file; there for r a prime power).
* `digits p`: p odd with p^2 exactly in n, k = p c with p ∤ c and r < p c. Two digits base p:
  the levels of the pair match, a digit is erased, and the rhythm tiles with a complement
  C_J × D, if every set of size c with a given spectrum in Z/r has a common complement D
  (A. Uyar, doi:10.5281/zenodo.25109611, §§3-4 pp. 5-8, a preprint;
  `SpectralTwoDigitsTiling.lean`; the complements in Z/10 and Z/20 are in `SpectralNinety.lean`).
* `odd p`: n = 2^e p^(m+1) q with p < q odd primes, and k = p^m q (`SpectralOddSize.lean`).
* `large q`: q > r, q once in n, and r with at most two prime factors; every size
  (`SpectralLargePrime.lean`).
* `full`: k = n.

The sizes that no step settles are printed as open, with the steps that would cover them.

Usage:
    python scripts/fuglede_three_primes.py 30 60 90 180
    python scripts/fuglede_three_primes.py --upto 400     orders with three primes, open sizes only
"""
import argparse


def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def vp(p, k):
    v = 0
    while k % p == 0:
        k //= p
        v += 1
    return v


def settled(n):
    return len(factor(n)) <= 2


def analyse(n):
    """Map each size k in 1..n to (step, note)."""
    f = factor(n)
    out = {}
    for k in range(1, n + 1):
        if settled(n):
            out[k] = ("two", "")
            continue
        if k == n:
            out[k] = ("full", "")
            continue
        step = None
        big = max(f)
        if f[big] == 1 and big > n // big and settled(n // big):
            out[k] = (f"large {big}", f"> {n // big}")
            continue
        for p, e in sorted(f.items()):
            r = n // p ** e
            if k > r * p ** min(e, vp(p, k)):
                step = (f"bound {p}", f"k > {r}*{p}^{min(e, vp(p, k))}")
                break
        if step is None:
            for p, e in sorted(f.items()):
                r = n // p ** e
                if k % r == 0:
                    step = (f"class {p}", f"{r} | k")
                    break
        if step is None:
            for p, e in sorted(f.items()):
                r = n // p ** e
                if p > 2 and k % p and settled(r):
                    step = (f"drop {p}", f"e = {e}")
                    break
        if step is None:
            for p, e in sorted(f.items()):
                r = n // p ** e
                if p > 2 and e == 2 and k % p == 0 and (k // p) % p and r < k:
                    step = (f"digits {p}", f"c = {k // p}, Z/{r}")
                    break
        if step is None:
            odd = sorted(p for p in f if p > 2)
            if len(odd) == 2:
                p, q = odd
                if f[q] == 1 and k == p ** (f[p] - 1) * q:
                    step = (f"odd {p}", f"k = {p}^{f[p] - 1}*{q}")
        out[k] = step or ("open", "")
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("orders", nargs="*", type=int)
    ap.add_argument("--upto", type=int)
    a = ap.parse_args()
    if a.upto:
        for n in range(2, a.upto + 1):
            if len(factor(n)) != 3:
                continue
            res = analyse(n)
            opn = [k for k, (s, _) in res.items() if s == "open"]
            drops = sorted({(s, x) for s, x in res.values() if s.startswith("drop") and x != "e = 1"})
            print(n, factor(n), "open:", opn, "drop with e > 1:", drops)
        return
    for n in a.orders:
        res = analyse(n)
        print(f"n = {n} = {factor(n)}")
        for k, (s, note) in res.items():
            if s.startswith("bound"):
                continue
            print(f"  k = {k:3d}: {s} {note}")


if __name__ == "__main__":
    main()
