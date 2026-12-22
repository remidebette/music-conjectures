"""Edit distance between chord progressions and loops, by brute force (pure Python).

Checks MusicConjectures/Harmony/ProgressionDistance.lean and
KnownResultsCslib/Computability/CyclicEditDistance.lean:
- on all words up to a given length over small alphabets, with unit costs and with the distance
  on a cycle of 4 notes (gap cost 1 and 2), the least edit distance over rotations of both words
  equals the least over rotations of the first word only, and that cyclic distance satisfies the
  triangle inequality;
- examples on the P, L, R graph of triads on 12 notes: replacing a triad costs the number of
  P, L, R moves between the two (capped at 2 g), deleting or inserting one costs g; and the
  distances do not change when both progressions are transposed.

Run: python scripts/progression_distance.py
"""

import itertools
from collections import deque


def ed(x, y, g, d):
    n, m = len(x), len(y)
    D = [[0] * (m + 1) for _ in range(n + 1)]
    for i in range(1, n + 1):
        D[i][0] = D[i - 1][0] + g
    for j in range(1, m + 1):
        D[0][j] = D[0][j - 1] + g
    for i in range(1, n + 1):
        for j in range(1, m + 1):
            D[i][j] = min(D[i - 1][j] + g, D[i][j - 1] + g,
                          D[i - 1][j - 1] + min(d(x[i - 1], y[j - 1]), 2 * g))
    return D[n][m]


def rots(x):
    return [x[i:] + x[:i] for i in range(max(1, len(x)))]


def cyc_both(x, y, g, d):
    return min(ed(a, b, g, d) for a in rots(x) for b in rots(y))


def cyc_one(x, y, g, d):
    return min(ed(a, y, g, d) for a in rots(x))


def check(alpha, L, g, d, name):
    words = [tuple(w) for l in range(L + 1) for w in itertools.product(alpha, repeat=l)]
    B = {}
    for x in words:
        for y in words:
            b = cyc_both(x, y, g, d)
            assert b == cyc_one(x, y, g, d), (name, x, y)
            B[x, y] = b
    for x in words:
        for y in words:
            for z in words:
                assert B[x, z] <= B[x, y] + B[y, z], (name, x, y, z)
    print(f"{name}: {len(words)} words, one-sided rotation and triangle inequality hold")


def plr_dist():
    """Distances in the P, L, R graph: (r, False) major on r, (r, True) minor on r."""
    def nbrs(v):
        r, minor = v
        if not minor:
            return [((r + c) % 12, True) for c in (0, 4, 9)]
        return [((r - c) % 12, False) for c in (0, 4, 9)]
    verts = [(r, b) for r in range(12) for b in (False, True)]
    dist = {}
    for s in verts:
        seen = {s: 0}
        q = deque([s])
        while q:
            v = q.popleft()
            for w in nbrs(v):
                if w not in seen:
                    seen[w] = seen[v] + 1
                    q.append(w)
        for t, k in seen.items():
            dist[s, t] = k
    return lambda a, b: dist[a, b]


NAMES = ["C", "C#", "D", "Eb", "E", "F", "F#", "G", "Ab", "A", "Bb", "B"]


def name(v):
    return NAMES[v[0]] + ("m" if v[1] else "")


def main():
    check("ab", 5, 1, lambda a, b: 0 if a == b else 1, "unit costs, 2 letters, length <= 5")
    check("abc", 4, 1, lambda a, b: 0 if a == b else 1, "unit costs, 3 letters, length <= 4")
    c4 = lambda a, b: min((a - b) % 4, (b - a) % 4)
    check(range(4), 3, 1, c4, "cycle of 4 notes, g = 1, length <= 3")
    check(range(4), 3, 2, c4, "cycle of 4 notes, g = 2, length <= 3")
    d = plr_dist()
    C, Am, F, G, Dm, Em = (0, False), (9, True), (5, False), (7, False), (2, True), (4, True)
    loops = {
        "C Am F G": [C, Am, F, G],
        "C G Am F": [C, G, Am, F],
        "Am F C G": [Am, F, C, G],
        "C F G": [C, F, G],
        "C Dm G": [C, Dm, G],
        "C Em F G": [C, Em, F, G],
    }
    print("P, L, R distance between triads: C-Am", d(C, Am), " C-F", d(C, F), " C-G", d(C, G),
          " F-Dm", d(F, Dm))
    for g in (1, 2, 3):
        print(f"gap cost g = {g}:")
        keys = list(loops)
        for i, a in enumerate(keys):
            for b in keys[i + 1:]:
                x, y = loops[a], loops[b]
                lin, cyc = ed(x, y, g, d), cyc_both(x, y, g, d)
                tx = [((r + 5) % 12, m) for r, m in x]
                ty = [((r + 5) % 12, m) for r, m in y]
                assert cyc_both(tx, ty, g, d) == cyc and ed(tx, ty, g, d) == lin
                print(f"  {a:10} | {b:10}  edit {lin}, cyclic {cyc}")


if __name__ == "__main__":
    main()
