"""60 onsets on 1800 pulses with a positive-definite weak complement, that neither tile nor are spectral.

The construction is that of S. Fan, G. Kiss, arXiv:2612.15147v1, Thm 1.3 p. 2, on smaller digit sets; see
`notes/problems/fuglede-literature.md`. Everything is checked in exact fractions.

    python scripts/fuglede_weak_complement.py
"""
from fractions import Fraction
from math import gcd

N, HALF = 1800, 900
# the weak complement at 2 x, by the order of x in Z/900; 0 at the other orders and at odd pulses
WEIGHT = {1: Fraction(1), 15: Fraction(1, 4), 10: Fraction(1, 6), 30: Fraction(1, 6),
          100: Fraction(1, 24), 300: Fraction(1, 24), 900: Fraction(1, 24),
          225: Fraction(3, 80), 450: Fraction(3, 80), 18: Fraction(1, 30), 90: Fraction(1, 30)}


def order(x, n):
    return n // gcd(x, n)


def product(a, b, c):
    """The elements of Z/900 with residues in a modulo 4, b modulo 9, c modulo 25."""
    return [x for x in range(HALF) if x % 4 in a and x % 9 in b and x % 25 in c]


def ramanujan(q, m):
    """The sum of e(j m / q) over the j prime to q, an integer."""
    def mobius(n):
        r, p = 1, 2
        while n > 1:
            if n % p == 0:
                n //= p
                if n % p == 0:
                    return 0
                r = -r
            p += 1
        return r
    return sum(d * mobius(q // d) for d in range(1, q + 1) if q % d == 0 and m % d == 0)


def main():
    f0 = product((0, 1), (0, 1, 2), range(0, 25, 5))
    f1 = product((0, 2), (0, 3, 6), range(5))
    a = {2 * x for x in f0} | {2 * x + 1 for x in f1}
    assert len(a) == 60
    h = [WEIGHT.get(order(x // 2, HALF), 0) if x % 2 == 0 else 0 for x in range(N)]
    assert all(sum(h[(x - y) % N] for y in a) == 1 for x in range(N))
    fourier = {d: sum(w * ramanujan(q, d) for q, w in WEIGHT.items()) for d in range(1, HALF + 1) if HALF % d == 0}
    assert min(fourier.values()) >= 0
    print("60 onsets, weak complement: exact; its Fourier transform is >= 0")
    orders = {order((x - y) % N, N) for x in a for y in a if x != y}
    assert {2, 4, 8} <= orders
    print("differences of order 2, 4 and 8, and 8 does not divide 60: not spectral")
    # Phi_s divides the mask, s = 2^i, when classes s/2 apart modulo s have the same size
    size = {s: [sum(x % s == i for x in a) for i in range(s)] for s in (4, 8)}
    assert all(any(c[i] != c[i + s // 2] for i in range(s // 2)) for s, c in size.items())
    print("Phi_4 and Phi_8 do not divide the mask, and 4 does not divide 30: no complement")


if __name__ == "__main__":
    main()
