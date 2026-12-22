"""Loops allowed by chord-change rules, counted by matrix powers (pure Python, no dependency).

Checks the numbers quoted in MusicConjectures/Harmony/LoopCounts.lean: for P, L, R on 12 notes
(the triad graph of offsets 0, 4, 9) and for the strong root moves of the loop shapes
(up or down one, two or five places of the chain of the generator g), the number of loops of
p changes from one chord back to itself, the total trace(M^p), and the eigenvalues of M (closed
forms for these circulant and bicirculant matrices).

Run: python scripts/loop_counts.py
"""

import cmath
import math
from math import gcd


def mul(a, b):
    n = len(a)
    return [[sum(a[i][k] * b[k][j] for k in range(n) if a[i][k]) for j in range(n)]
            for i in range(n)]


def counts(m, ps, start=0):
    """(p, loops from `start`, trace of M^p) for each p in ps."""
    power, out = m, {1: m}
    if max(ps) == 1:
        return [(1, m[start][start], sum(m[i][i] for i in range(len(m))))]
    for p in range(2, max(ps) + 1):
        power = mul(power, m)
        out[p] = power
    return [(p, out[p][start][start], sum(out[p][i][i] for i in range(len(m)))) for p in ps]


def totient(n):
    return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)


def necklaces(m, p):
    """Loops of p changes up to their starting chord, by the Burnside formula
    (1/p) * sum over d | p of totient(d) * trace(M^(p/d))."""
    tr = {q: c[2] for q, c in zip(range(1, p + 1), counts(m, range(1, p + 1)))}
    total = sum(totient(d) * tr[p // d] for d in range(1, p + 1) if p % d == 0)
    assert total % p == 0
    return total // p


def necklaces_brute(m, p):
    """The same, by listing the closed walks and keeping the least rotation of each."""
    n = len(m)
    succ = [[j for j in range(n) if m[i][j]] for i in range(n)]
    seen = set()

    def walk(w):
        if len(w) == p:
            if m[w[-1]][w[0]]:
                seen.add(min(tuple(w[i:] + w[:i]) for i in range(p)))
            return
        for j in succ[w[-1]]:
            w.append(j)
            walk(w)
            w.pop()

    for a in range(n):
        walk([a])
    return len(seen)


def triad(n, offsets):
    """Major triad on r (index r) joined to the minor triad on r + c (index n + r + c)."""
    m = [[0] * (2 * n) for _ in range(2 * n)]
    for r in range(n):
        for c in offsets:
            i, j = r, n + (r + c) % n
            m[i][j] = m[j][i] = 1
    return m


def strong(n, g):
    steps = sorted({(k * g) % n for k in (1, -1, 2, -2, 5, -5)})
    return [[1 if (b - a) % n in steps else 0 for b in range(n)] for a in range(n)], steps


def main():
    ps = range(2, 9)
    print("P, L, R on 12 notes (p, from one triad, total):", counts(triad(12, (0, 4, 9)), ps))
    ev = sorted({round(s * abs(sum(cmath.exp(2j * math.pi * k * c / 12) for c in (0, 4, 9))), 6)
                 for k in range(12) for s in (1, -1)})
    print("  eigenvalues:", ev)
    plr = triad(12, (0, 4, 9))
    print("  loops up to their starting chord (p, Burnside, listed):",
          [(p, necklaces(plr, p), necklaces_brute(plr, p)) for p in ps])
    for n, g in ((12, 7), (19, 11), (31, 18)):
        m, steps = strong(n, g)
        print(f"strong moves on {n} notes, generator {g}, {len(steps)} intervals:", counts(m, ps))
        ev = sorted({round(sum(math.cos(2 * math.pi * k * s / n) for s in steps), 4)
                     for k in range(n)})
        print("  eigenvalues:", ev)
        if n == 12:
            print("  loops up to their starting chord (p, Burnside):",
                  [(p, necklaces(m, p)) for p in ps])
            print("  listed for p <= 6:", [(p, necklaces_brute(m, p)) for p in range(2, 7)])


if __name__ == "__main__":
    main()
