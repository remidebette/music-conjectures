# /// script
# requires-python = ">=3.11"
# ///
"""Flip distance between chords of one shape and the note distance on the folded Tonnetz.

Words. On a note clock of n notes take a three-note chord shape {0, a, a + b} and its
transpositions and mirror images (the 24 major and minor triads for n = 12, a = 4, b = 3). A
*flip* keeps two notes of a chord and mirrors the third about them (P, L, R). The *note graph*
joins two notes differing by an interval of the shape, either way: a, b, a + b (the Tonnetz folded
onto the note clock).

What this script checks, computed, nothing proved (the proof for every n is
`MusicConjectures/Chords/FlipDistance.lean`, `flipGraph_dist_false_false`): for every n below a bound
and every shape with no mirror symmetry, the fewest flips from the shape to its transposition by
k equals twice the fewest note-graph steps from 0 to k, and one is reachable exactly when the
other is. Usage: `uv run scripts/flip_distance.py [N]` (default N = 40); it also prints, for
n = 12 and n = 24, how many triads lie at each flip distance from the major triad on 0.
"""

import sys
from collections import deque


def flips(t, n):
    t = list(t)
    for i in range(3):
        x, y, z = t[i], t[(i + 1) % 3], t[(i + 2) % 3]
        yield frozenset({x, y, (x + y - z) % n})


def bfs(start, nbrs):
    d = {start: 0}
    q = deque([start])
    while q:
        u = q.popleft()
        for v in nbrs(u):
            if v not in d:
                d[v] = d[u] + 1
                q.append(v)
    return d


def check(n, a, b):
    start = frozenset({0, a % n, (a + b) % n})
    df = bfs(start, lambda t: flips(t, n))
    steps = {s % n for s in (a, -a, b, -b, a + b, -a - b)}
    dn = bfs(0, lambda x: ((x + s) % n for s in steps))
    for k in range(n):
        t = frozenset((x + k) % n for x in start)
        if (t in df) != (k in dn):
            return False, df
        if t in df and df[t] != 2 * dn[k]:
            return False, df
    return True, df


def symmetric(st, n):
    return any({(c - x) % n for x in st} == st for c in range(n))


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    bad, shapes = [], 0
    for n in range(5, N):
        for a in range(1, n):
            for b in range(1, n):
                st = {0, a % n, (a + b) % n}
                if len(st) < 3 or symmetric(st, n):
                    continue
                shapes += 1
                ok, _ = check(n, a, b)
                if not ok:
                    bad.append((n, a, b))
    print(f"note clocks 5..{N - 1}: {shapes} shapes checked, {len(bad)} failures {bad[:5]}")
    for n, a, b in ((12, 4, 3), (24, 8, 6), (24, 9, 5)):
        _, df = check(n, a, b)
        counts = {}
        for v in df.values():
            counts[v] = counts.get(v, 0) + 1
        print(f"n = {n}, shape (0, {a}, {a + b}): chords at each flip distance", dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
