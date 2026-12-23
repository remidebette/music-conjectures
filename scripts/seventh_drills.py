"""Seventh chords joined by moving one note a half step (MusicConjectures/Harmony/SeventhChords.lean).

Chords as note sets on 12 notes: major, dominant, minor, half-diminished seventh on each root,
and the three diminished seventh chords. Prints degrees by type, edge count, bipartition,
closed-walk counts, spanning trees and the Perron eigenvalue, with and without major sevenths,
and a drill that plays each of the 96 changes once in one direction (`oneWayDrill`).
"""
from fractions import Fraction
from itertools import product

SHAPES = {"maj7": (0, 4, 7, 11), "dom7": (0, 4, 7, 10), "min7": (0, 3, 7, 10),
          "hdim7": (0, 3, 6, 10), "dim7": (0, 3, 6, 9)}


def chords(with_major=True):
    out = {}
    for name, sh in SHAPES.items():
        if name == "maj7" and not with_major:
            continue
        for r in range(12):
            s = frozenset((r + x) % 12 for x in sh)
            out.setdefault(s, (name, r))
    return out


def adj(s, t):
    a, b = s - t, t - s
    if len(a) != 1 or len(b) != 1:
        return False
    (x,), (y,) = a, b
    return (x - y) % 12 in (1, 11)


def det(m):
    m = [[Fraction(x) for x in row] for row in m]
    n, d = len(m), Fraction(1)
    for i in range(n):
        p = next(k for k in range(i, n) if m[k][i] != 0)
        if p != i:
            m[i], m[p] = m[p], m[i]
            d = -d
        d *= m[i][i]
        for k in range(i + 1, n):
            f = m[k][i] / m[i][i]
            m[k] = [a - f * b for a, b in zip(m[k], m[i])]
    return d


def matpow_trace(A, p, start=None):
    n = len(A)
    P = [[int(i == j) for j in range(n)] for i in range(n)]
    for _ in range(p):
        P = [[sum(P[i][k] * A[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    return sum(P[i][i] for i in range(n)), (P[start][start] if start is not None else None)


def report(with_major):
    cs = chords(with_major)
    keys = list(cs)
    n = len(keys)
    A = [[int(adj(s, t)) for t in keys] for s in keys]
    print(f"{n} chords, {sum(map(sum, A)) // 2} edges")
    for name in SHAPES:
        idx = [i for i, k in enumerate(keys) if cs[k][0] == name]
        if not idx:
            continue
        i = idx[0]
        nb = {}
        for j in range(n):
            if A[i][j]:
                nb[cs[keys[j]][0]] = nb.get(cs[keys[j]][0], 0) + 1
        print(f"  {name}: degree {sum(A[i])}, {nb}")
    c7 = keys.index(frozenset({0, 4, 7, 10}))
    for p in (2, 4, 6, 8):
        print(f"  closed walks of length {p}: {matpow_trace(A, p, c7)}")
    L = [[(sum(A[i]) if i == j else -A[i][j]) for j in range(1, n)] for i in range(1, n)]
    print(f"  spanning trees: {det(L)}")
    v = [1.0] * n
    for _ in range(2000):
        w = [sum(A[i][j] * v[j] for j in range(n)) + v[i] for i in range(n)]
        s = max(w)
        v = [x / s for x in w]
    lam = sum(A[0][j] * v[j] for j in range(n)) / v[0]
    print(f"  Perron eigenvalue {lam:.6f}, squared {lam * lam:.6f}")


def euler_circuit(with_major=True):
    """A closed walk using every edge once (Hierholzer), as a list of chords."""
    cs = chords(with_major)
    keys = list(cs)
    nb = {k: [t for t in keys if adj(k, t)] for k in keys}
    used = set()
    start = frozenset({0, 4, 7, 10})
    stack, out = [start], []
    while stack:
        v = stack[-1]
        free = [t for t in nb[v] if frozenset((v, t)) not in used]
        if free:
            used.add(frozenset((v, free[0])))
            stack.append(free[0])
        else:
            out.append(stack.pop())
    return [cs[k] for k in reversed(out)]


def lean_name(c):
    name, r = c
    if name == "dim7":
        return f"dim7 {r % 3}"
    return f"{name} {r}"


if __name__ == "__main__":
    report(True)
    report(False)
    c = euler_circuit()
    print(f"one-direction drill of {len(c) - 1} changes from C7:")
    print(", ".join(lean_name(x) for x in c))
