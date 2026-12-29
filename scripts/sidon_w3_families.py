"""Collisions of structured sets of `r^3` elements in `(Z/8)^(2m)`, `r = 2^m`.

Usage: python scripts/sidon_w3_families.py [m ...]      (default: 1 2 3; m = 3 takes about a minute)

`(Z/8)^(2m)` is the group of Witt vectors of length 3 over `F_q`, `q = r^2`: triples `(a0, a1, a2)`
of `F_q` with the addition of `w3_add` (checked against `Z/8` for `q = 2`). A set of `r^3`
elements is the square root of the group: each family below takes `x` in `F_q` and `t` in the
subfield `F_r`. For each family the script prints the number of pairs of pairs with the same sum
and the largest number of pairs with one sum, next to the count expected for a random set of that
size. Section "More attempts" of notes/problems/green31-above-cube-root.md.
"""
import sys
from collections import Counter

sys.stdout.reconfigure(encoding="utf-8")

POLY = {1: 0b11, 2: 0b111, 4: 0b10011, 6: 0b1000011}


def field(k):
    """Multiplication table of the field of 2^k elements."""
    q = 1 << k

    def mul(a, b):
        out = 0
        while b:
            if b & 1:
                out ^= a
            b >>= 1
            a <<= 1
            if a >> k:
                a ^= POLY[k]
        return out

    return q, [[mul(a, b) for b in range(q)] for a in range(q)]


def w3_add(M):
    def add(x, y):
        a0, a1, a2 = x
        b0, b1, b2 = y
        p, s0 = M[a0][b0], a0 ^ b0
        return (s0, a1 ^ b1 ^ p, a2 ^ b2 ^ M[a1][b1] ^ M[p][a1 ^ b1] ^ M[p][M[s0][s0]])

    return add


def check_addition():
    _, M = field(1)
    add = w3_add(M)
    bits = lambda n: (n & 1, (n >> 1) & 1, n >> 2)
    assert all(add(bits(x), bits(y)) == bits((x + y) % 8) for x in range(8) for y in range(8))


def run(m):
    r = 1 << m
    q, M = field(2 * m)

    def power(a, e):
        out = 1
        for _ in range(e):
            out = M[out][a]
        return out

    sub = [x for x in range(q) if power(x, r) == x]
    om = next(x for x in range(q) if x not in sub)
    add = w3_add(M)
    families = {
        "(x, ω t, 0)": lambda x, t: (x, M[om][t], 0),
        "(x, ω t, x t)": lambda x, t: (x, M[om][t], M[x][t]),
        "(x, t, x t)": lambda x, t: (x, t, M[x][t]),
        "(x, x t, ω t)": lambda x, t: (x, M[x][t], M[om][t]),
        "(x, ω t, x³ t)": lambda x, t: (x, M[om][t], M[power(x, 3)][t]),
    }
    pairs = q * r * (q * r - 1) // 2
    print(f"r = {r}: {q * r} elements, {pairs} pairs, random set: about {pairs * pairs // (2 * q ** 3)}")
    for name, f in families.items():
        V = [f(x, t) for x in range(q) for t in sub]
        assert len(set(V)) == len(V)
        sums = Counter(add(V[i], V[j]) for i in range(len(V)) for j in range(i + 1, len(V)))
        print(f"  {name}: {sum(c * (c - 1) // 2 for c in sums.values())} collisions,"
              f" at most {max(sums.values())} pairs with one sum")


if __name__ == "__main__":
    check_addition()
    for m in [int(a) for a in sys.argv[1:]] or [1, 2, 3]:
        run(m)
