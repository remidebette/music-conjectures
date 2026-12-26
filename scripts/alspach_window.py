"""One finite pattern for a whole family of note graphs with six neighbours.

Colour every edge x -> x + s of a note clock by its step s. For three steps a, b, c this gives one
bundle of closed tours per step. Exchange colours only on edges that start in a window of W places,
with W + max(a, b, c) <= n. If the result is three closed tours through all n notes, the same exchanges
work on n + j * lcm(a, b, c) notes for every j >= 0: the notes added lie outside the window, and
going through lcm(a, b, c) of them brings every strand back to the place, mod its step, where it was.

    python scripts/alspach_window.py                 check the pattern for steps 2, 3, 6 on 6 m notes
    python scripts/alspach_window.py 2,3,9 24        search a pattern for steps 2, 3, 9 from 24 notes
    python scripts/alspach_window.py 2,3,9 24 --lean  the same, printed for WindowTours.Pattern

The search is a computation; MusicConjectures/Paths/WindowTours.lean proves that a pattern repeats, and
checks the patterns written there.
"""

import math
import random
import sys

# (step number, start, new colour): 18 notes, steps 2, 3, 6, all starts below 12.
PATTERN_2_3_6 = [
    (0, 0, 2), (0, 1, 2), (0, 3, 1), (0, 4, 2), (0, 6, 1), (0, 8, 1), (0, 9, 2), (0, 11, 1),
    (1, 1, 0), (1, 3, 0), (1, 5, 2), (1, 7, 2), (1, 8, 0), (1, 10, 0),
    (2, 0, 0), (2, 1, 1), (2, 2, 0), (2, 3, 0), (2, 4, 1), (2, 5, 0),
]


def cycles(n, steps, changes):
    """Closed tours in each colour, or None if some note does not have two neighbours in each."""
    near = [[[] for _ in range(n)] for _ in steps]
    for i, s in enumerate(steps):
        for x in range(n):
            c = changes.get((i, x), i)
            near[c][x].append((x + s) % n)
            near[c][(x + s) % n].append(x)
    out = []
    for a in near:
        if any(len(set(v)) != 2 for v in a):
            return None
        seen, count = set(), 0
        for start in range(n):
            if start in seen:
                continue
            count += 1
            before, x = None, start
            while x not in seen:
                seen.add(x)
                before, x = x, a[x][1] if a[x][0] == before else a[x][0]
        out.append(count)
    return out


def search(n, steps, rounds=200, seed=0):
    """Random exchanges on squares inside the window, until three closed tours are left."""
    rnd = random.Random(seed)
    w = n - max(steps)
    squares = [(i, j, x) for i in range(3) for j in range(i + 1, 3)
               for x in range(w - max(steps[i], steps[j]))]
    for _ in range(rounds):
        changes, best, heat = {}, sum(cycles(n, steps, {})), 1.0
        for _ in range(4000):
            i, j, x = rnd.choice(squares)
            e, f = [(i, x), (i, x + steps[j])], [(j, x), (j, x + steps[i])]
            c, d = changes.get(e[0], i), changes.get(f[0], j)
            if c == d or changes.get(e[1], i) != c or changes.get(f[1], j) != d:
                continue
            new = {**changes, e[0]: d, e[1]: d, f[0]: c, f[1]: c}
            total = sum(cycles(n, steps, new))
            if total <= best or rnd.random() < math.exp((best - total) / heat):
                changes, best = new, total
            heat = max(0.25, heat * 0.999)
            if best == 3:
                return {k: v for k, v in changes.items() if v != k[0]}
    return None


def tours_of(n, steps, changes):
    """The closed tour of each colour, from 0."""
    tours = []
    for c in range(len(steps)):
        near = {x: [] for x in range(n)}
        for i, s in enumerate(steps):
            for x in range(n):
                if changes.get((i, x), i) == c:
                    near[x].append((x + s) % n)
                    near[(x + s) % n].append(x)
        tour, before = [0], None
        while len(tour) < n:
            x = tour[-1]
            before, y = x, near[x][1] if near[x][0] == before else near[x][0]
            tour.append(y)
        tours.append(tour)
    return tours


def lean(n, steps, changes):
    """The pattern as a Lean statement, with one tour of each colour."""
    tours = tours_of(n, steps, changes)
    rows = [(i, x, c) for (i, x), c in sorted(changes.items())]
    w = 1 + max(x for _, x, _ in rows)
    return (f"theorem pattern : Pattern !{list(steps)} {n} {w}\n    {rows}\n    !["
            + ",\n      ".join(map(str, tours)) + "] := by\n  constructor <;> decide +kernel")


def main():
    if len(sys.argv) in (3, 4):
        steps, n = tuple(int(s) for s in sys.argv[1].split(",")), int(sys.argv[2])
        changes = search(n, steps)
        if changes is None:
            print("no pattern found (this proves nothing)")
            return
        print(lean(n, steps, changes) if "--lean" in sys.argv else
              sorted((i, x, c) for (i, x), c in changes.items()))
        sizes = 20
    else:
        steps, n, sizes = (2, 3, 6), 18, 298
        changes = {(i, x): c for i, x, c in PATTERN_2_3_6}
    period = math.lcm(*steps)
    for j in range(sizes):
        assert cycles(n + j * period, steps, changes) == [1, 1, 1], n + j * period
    print(f"steps {steps}: three closed tours on {n} + {period} j notes, checked for j < {sizes}")


if __name__ == "__main__":
    main()
