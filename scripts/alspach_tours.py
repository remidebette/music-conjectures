# /// script
# requires-python = ">=3.10"
# ///
"""The tours of the Lean construction, note by note, for a demonstration on the pads.

Follows `KnownResultsPaperLib/Combinatorics/Graph/FourNeighbours.lean` on a note clock of n notes with
two steps a, b that generate it: columns (the multiples of a, moved by b), one colour switch per gap at
the heights `word r`, one more on the wrap when the greatest common divisor of the offset and the
height is even and the number of columns is odd (`Grid.good`). With a third step that goes all round,
that step alone is the third tour (`SixNeighbours.lean`). Each result is checked from scratch: every
tour plays every note once, and together they use every edge once. Also one splitting for steps
2, 3, 6 on 18 notes, found by the random search of `alspach_six.py`, not by a general construction.

Usage:
    python scripts/alspach_tours.py            # the examples, as JSON
    python scripts/alspach_tours.py --test 60  # the construction on every pair of steps up to 60 notes
"""
import json
import sys
from math import gcd

from alspach_six import Group, search


def word(r: int, i: int) -> int:
    return i % 2 if i < 2 * r else i - 2 * r


def switches(n: int, a: int, b: int) -> set[int]:
    """The corners of the switched squares, for the pair (a, b) or, if there are too few columns,
    for (b, a): the squares are the same, so the set serves both."""
    L = n // gcd(a, n)
    h = gcd(a, n)
    c = next(c for c in range(L) if (h * b - c * a) % n == 0)
    g = gcd(c, L)
    if g > h:
        return switches(n, b, a)
    H = h - 1
    extra = None
    if H == 0:
        r = 0
    elif g % 2 == h % 2:
        if g == 1:
            r = (H - 2) // 2
            d = next(d for d in range(1, L) if (d * c - 1) % L == 0)
            if 2 * d > L:  # read b backwards; the corner of each square moves by b
                return {(x - b) % n for x in corners(n, a, -b, H, r)}
        else:
            r = (h - g) // 2
    elif g == 2:
        r, extra = (H - 2) // 2, 1 - c
    elif g % 2 == 0:
        r, extra = (H + 2 - g) // 2, g - 2
    else:
        r = (H - g) // 2
    s = corners(n, a, b, H, r)
    if extra is not None:
        s.add((H * b + extra * a) % n)
    return s


def corners(n: int, a: int, b: int, H: int, r: int) -> set[int]:
    return {(i * b + word(r, i) * a) % n for i in range(H)}


def colour(n: int, a: int, b: int, s: set[int]) -> list[tuple[int, int]]:
    """The edges of `switched a b S`."""
    e = []
    for x in range(n):
        if x not in s and (x - b) % n not in s:
            e.append((x, (x + a) % n))
        if x in s or (x - a) % n in s:
            e.append((x, (x + b) % n))
    return e


def follow(n: int, edges: list[tuple[int, int]]) -> list[int]:
    nb: dict[int, list[int]] = {x: [] for x in range(n)}
    for x, y in edges:
        nb[x].append(y)
        nb[y].append(x)
    assert all(len(v) == 2 for v in nb.values())
    t = [0, min(nb[0])]
    while len(t) < n:
        u, v = nb[t[-1]]
        t.append(v if u == t[-2] else u)
    return t


def check(n: int, steps: list[int], tours: list[list[int]]) -> None:
    want = {frozenset((x, (x + s) % n)) for x in range(n) for s in steps}
    got = [frozenset((t[i], t[(i + 1) % n])) for t in tours for i in range(n)]
    assert all(sorted(t) == list(range(n)) for t in tours)
    assert len(got) == len(set(got)) and set(got) == want


def build(n: int, a: int, b: int) -> list[list[int]]:
    s = switches(n, a, b)
    return [follow(n, colour(n, a, b, s)), follow(n, colour(n, b, a, s))]


def example(name: str, n: int, steps: list[int], tours: list[list[int]], source: str) -> dict:
    check(n, steps, tours)
    return {"name": name, "notes": n, "steps": steps, "source": source, "tours": tours}


def main() -> None:
    if sys.argv[1:2] == ["--test"]:
        count = 0
        for n in range(5, int(sys.argv[2]) + 1):
            for a in range(1, n):
                for b in range(1, n):
                    if gcd(a, b, n) == 1 and len({a, n - a, b, n - b}) == 4:
                        check(n, [a, b], build(n, a, b))
                        count += 1
        print(f"{count} pairs of steps, all split into two tours")
        return
    four, six = "FourNeighbours.lean", "SixNeighbours.lean"
    out = [
        example("thirds on 12 notes", 12, [3, 4], build(12, 3, 4), four),
        example("major thirds and fifths on 12 notes", 12, [4, 7], build(12, 4, 7), four),
    ]
    for n in (12, 24):
        fifths = [7 * i % n for i in range(n)]
        out.append(example(f"steps 3, 4, 7 on {n} notes", n, [3, 4, 7],
                           [fifths] + build(n, 3, 4), six))
    found = search((18, 1, (2, 3, 6), 10 ** 6))
    out.append(example("steps 2, 3, 6 on 18 notes", 18, [2, 3, 6], found,
                       "random search (alspach_six.py), not a general construction"))
    print("[\n" + ",\n".join(json.dumps(e) for e in out) + "\n]")


if __name__ == "__main__":
    main()
