"""Sections of W2(F_q) x F_q x F_q that are Sidon sets in the sense of Babai and Sós (q = 2^a).

W2(F_q) is the group of Witt vectors of length two, (a0, a1) + (b0, b1) = (a0 + b0, a1 + b1 + a0 b0),
which is (Z/4)^a (KnownResults/Combinatorics/Additive/SidonClocksOfFour.lean); so the group is
(Z/4)^a x (Z/2)^(2a), of order n = q^4. A section is the set of the q^2 points (x, g, y, h) for
(x, y) in F_q^2, with g and h functions of (x, y). It has sqrt(n) elements.

This script checks the section g = y^3, h = y^5 + x^2 y^2 directly in the group, by counting the
pairs of pairs with the same sum (the two doubles a + a = b + b are allowed). It is a Sidon set for
q = 2 and 8, not for q = 4, 16 or 32. For q = 8 it also checks the trace identity behind it:
Tr(r / (r^2 + r + 1)) = 1 for every r of F_8 outside {0, 1}.
Computation, not proof. Used for notes/problems/green31-sidon-open-region.md.

Use: python3 scripts/sidon_witt_sections.py [a ...]     (default: 1 2 3 4 5)
"""
import sys

POLY = {1: 0b11, 2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101}


def field(a):
    poly = POLY[a]

    def mul(x, y):
        r = 0
        for i in range(a):
            if y >> i & 1:
                r ^= x << i
        for i in range(2 * a - 2, a - 1, -1):
            if r >> i & 1:
                r ^= poly << (i - a)
        return r

    def pw(x, e):
        r = 1
        for _ in range(e):
            r = mul(r, x)
        return r

    return mul, pw


def bad_pairs(a):
    q = 1 << a
    mul, pw = field(a)
    pts = [(x, pw(y, 3), y, pw(y, 5) ^ mul(pw(x, 2), pw(y, 2))) for x in range(q) for y in range(q)]
    assert len(set(pts)) == q * q

    def add(p, r):
        return (p[0] ^ r[0], p[1] ^ r[1] ^ mul(p[0], r[0]), p[2] ^ r[2], p[3] ^ r[3])

    seen = {}
    for i in range(len(pts)):
        for j in range(i, len(pts)):
            seen.setdefault(add(pts[i], pts[j]), []).append((i, j))
    bad = 0
    for pairs in seen.values():
        for u in range(len(pairs)):
            for v in range(u + 1, len(pairs)):
                (i, j), (k, l) = pairs[u], pairs[v]
                if not (i == j and k == l):
                    bad += 1
    return bad


def trace_check():
    mul, pw = field(3)

    def inv(x):
        return pw(x, 6)

    def tr(x):
        return x ^ pw(x, 2) ^ pw(x, 4)

    return all(tr(mul(r, inv(mul(r, r) ^ r ^ 1))) == 1 for r in range(2, 8))


if __name__ == "__main__":
    for a in [int(s) for s in sys.argv[1:]] or [1, 2, 3, 4, 5]:
        b = bad_pairs(a)
        print(f"q = {1 << a}: {1 << 2 * a} points, pairs of pairs with the same sum: {b}"
              + ("  (Sidon set)" if b == 0 else ""))
    print("F_8: Tr(r / (r^2 + r + 1)) = 1 for r outside {0, 1}:", trace_check())
