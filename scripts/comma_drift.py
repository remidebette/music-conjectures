"""Which chord loops drift out of tune on the unrolled Tonnetz (pure Python).

A note is (a, b) in Z^2: a pure fifths and b pure major thirds, pitch class 7a + 4b mod 12, pure
ratio 3^a 5^b up to octaves. A major triad at v holds v, v + (1,0), v + (0,1); a minor triad at v
holds v, v + (1,0), v + (1,-1). A loop of chords on 12 notes unrolls from its first triad; the
drift is the displacement between its start and its end.

Counts closed walks from C major, and how many drift, for two move sets:
P, L, R (two common notes) and any move keeping at least one common note.
Checks MusicConjectures/Microtonal/CommaDrift.lean, whose word statements are proved by decide.

Run: python scripts/comma_drift.py
"""
from collections import Counter


def notes(x):
    (a, b), m = x
    return {(a, b), (a + 1, b), (a + 1, b - 1) if m else (a, b + 1)}


def pc(v):
    return (7 * v[0] + 4 * v[1]) % 12


def plr(x):
    (a, b), m = x
    s = -1 if m else 1
    return [((a, b), not m), ((a - s, b + s), not m), ((a, b + s), not m)]


def common(x):
    out = []
    for da in range(-3, 4):
        for db in range(-3, 4):
            for m in (False, True):
                y = ((x[0][0] + da, x[0][1] + db), m)
                if y != x and notes(x) & notes(y):
                    out.append(y)
    return out


def loops(moves, length):
    start = ((0, 0), False)
    tally, total = Counter(), 0
    frontier = [start]
    for _ in range(length):
        frontier = [y for x in frontier for y in moves(x)]
    for y in frontier:
        if pc(y[0]) == 0 and y[1] is False:
            total += 1
            d = (y[0][0], y[0][1])
            if d != (0, 0):
                tally[d] += 1
    return total, tally


def main():
    for k in (2, 4, 6, 8):
        t, d = loops(plr, k)
        print(f"P,L,R, {k} moves: {t} loops, {sum(d.values())} drift", dict(d))
    print("neighbours keeping a common note:", len(common(((0, 0), False))))
    for k in (2, 3, 4):
        t, d = loops(common, k)
        print(f"common note, {k} moves: {t} loops, {sum(d.values())} drift")


if __name__ == "__main__":
    main()
