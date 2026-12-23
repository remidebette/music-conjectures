"""Practice drills: closed progressions that play every allowed chord change once (pure Python).

A change is directed (C to Am and Am to C are two changes). A drill is an Eulerian circuit of
the changes. Checks MusicConjectures/Paths/ChangeDrills.lean:

* every change between any two of k chords: the drills with a given first change, counted by
  brute force for k = 3, 4, against k^(k-2) * ((k-2)!)^k;
* P, L, R on 12 notes: the number of spanning trees of the triad graph (a determinant of the
  reduced Laplacian, exact fractions), hence the drills with a given first change,
  trees * 2^24 by the BEST theorem;
* the strong root moves on 12 notes (steps of 1, 2, 5 fifths either way): the same counts;
* drills that never step straight back (a change is never followed by the same change played
  back): none for 3 or 4 chords, one each for 5 and 6 chords, with the tables `f` (the chord
  after the change from u to v) and `g` (the chord before it) that the Lean file checks.

Run: python scripts/change_drills.py
"""
from fractions import Fraction
from math import factorial


def det(m):
    m = [[Fraction(x) for x in row] for row in m]
    n, d = len(m), Fraction(1)
    for i in range(n):
        p = next((r for r in range(i, n) if m[r][i] != 0), None)
        if p is None:
            return Fraction(0)
        if p != i:
            m[i], m[p] = m[p], m[i]
            d = -d
        d *= m[i][i]
        for r in range(i + 1, n):
            f = m[r][i] / m[i][i]
            for c in range(i, n):
                m[r][c] -= f * m[i][c]
    return d


def trees(vertices, adj):
    idx = {v: i for i, v in enumerate(vertices)}
    n = len(vertices)
    lap = [[0] * n for _ in range(n)]
    for v in vertices:
        for w in adj(v):
            lap[idx[v]][idx[v]] += 1
            lap[idx[v]][idx[w]] -= 1
    return int(det([row[1:] for row in lap[1:]]))


def euler_count(arrows, first):
    """Eulerian circuits starting with the arrow `first`, by depth-first search."""
    out = {}
    for a in arrows:
        out.setdefault(a[0], []).append(a)
    total = len(arrows)

    def go(v, used, k):
        if k == total:
            return 1 if v == first[0] else 0
        return sum(go(a[1], used | {a}, k + 1) for a in out.get(v, []) if a not in used)

    return go(first[1], {first}, 1)


def main():
    for k in (3, 4):
        arrows = [(u, v) for u in range(k) for v in range(k) if u != v]
        print(f"all changes between {k} chords: {euler_count(arrows, (0, 1))} drills with a given"
              f" first change, formula {k ** (k - 2) * factorial(k - 2) ** k}")
    k = 6
    print(f"k = 6 by the formula: {k ** (k - 2) * factorial(k - 2) ** k}")

    def plr(x):
        r, m = x
        if not m:
            return [((r + c) % 12, True) for c in (0, 4, 9)]
        return [((r - c) % 12, False) for c in (0, 4, 9)]

    triads = [(r, m) for r in range(12) for m in (False, True)]
    t = trees(triads, plr)
    print(f"P, L, R on 12 notes: {t} spanning trees, "
          f"{t * 2 ** 24} drills with a given first change")

    def strong(a):
        return [(a + 7 * s) % 12 for s in (1, -1, 2, -2, 5, -5)]

    t = trees(list(range(12)), strong)
    print(f"strong root moves on 12 notes: {t} spanning trees, "
          f"{t * factorial(5) ** 12} drills with a given first change")


def return_free(k):
    """A drill through every change between k chords that never steps straight back, or None."""
    total = k * (k - 1)

    def go(path, used):
        if len(path) == total:
            (a, b), f = path[-1], path[0]
            return list(path) if b == f[0] and f[1] != a else None
        a, b = path[-1]
        for c in range(k):
            if c not in (a, b) and (b, c) not in used:
                used.add((b, c))
                path.append((b, c))
                r = go(path, used)
                if r:
                    return r
                path.pop()
                used.discard((b, c))
        return None

    return go([(0, 1)], {(0, 1)})


def tables(k, chords):
    n = len(chords)
    f = [[0] * k for _ in range(k)]
    g = [[0] * k for _ in range(k)]
    for i in range(n):
        a, b, c = chords[i], chords[(i + 1) % n], chords[(i + 2) % n]
        f[a][b], g[b][c] = c, a

    def lean(t):
        return "![" + ", ".join("![" + ", ".join(map(str, row)) + "]" for row in t) + "]"

    return lean(f), lean(g)


def main_return_free():
    for k in (3, 4, 5, 6):
        r = return_free(k)
        if r is None:
            print(f"{k} chords: no drill that never steps straight back")
            continue
        chords = [a for a, _ in r]
        f, g = tables(k, chords)
        print(f"{k} chords: never steps back: {' '.join(map(str, chords))}\n  f = {f}\n  g = {g}")


if __name__ == "__main__":
    main_return_free()
    main()
