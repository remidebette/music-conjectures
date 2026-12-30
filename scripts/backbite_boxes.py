# /// script
# requires-python = ">=3.11"
# ///
"""Closed rows on d lines of notes: checks for the paper proofs in `notes/problems/arxiv-2610.05068.md`,
section "Two steps: paper proofs towards all rows". Computation, not a Lean proof.

    python scripts/backbite_boxes.py pictures    # the 16 pictures of "Separate boxes", 4 lines or more
    python scripts/backbite_boxes.py turned      # the same on 2 and 3 lines, where notes of a picture may
                                                 # coincide: lines of 4 to 14 notes with every shift, and
                                                 # long lines with every shift that matters
    python scripts/backbite_boxes.py zigzags     # follows the moves of "Zigzags"
    python scripts/backbite_boxes.py nested      # follows the moves of "The lowest closed rows"

The proof of "Separate boxes" rests on the first two: they are its finite check. The others only test.

A note is (line, column); a rail joins two neighbouring columns, a rung two neighbouring lines. The
box (l, c) has its rails at the columns c, c + 1 of the lines l and l + 1. In a picture some boxes and
rails of a closed row are known; the rest of the row is a set of arcs between the notes with fewer
than two known edges. For each way the arcs can join them into one cycle, backbites that use only
known notes must lead to a closed row with fewer rungs or to the target, level never above the start.
"""

from __future__ import annotations

import random
import sys
from collections import Counter
from collections.abc import Callable, Iterator

Note = tuple[int, int]
BETA, GAMMA1, GAMMA2, DELTA1, DELTA2 = (0, 0), (-1, 1), (-1, 2), (1, 1), (1, 2)


def rails(a: str = "", b: str = "", below: str = "") -> list[Note]:
    """Rails known to be in the row, by their first column: on the lines 0, 1 and -1."""
    return [(0, int(c)) for c in a] + [(1, int(c)) for c in b] + [(-1, int(c)) for c in below]


# number: (least distance D of two boxes of one type, boxes besides beta, rails, target)
PICTURES: dict[int, tuple[int, list[Note], list[Note], Note | None]] = {
    1: (3, [], rails("1", "1"), (0, 1)),
    2: (4, [GAMMA1], rails("2", "12"), (0, 2)),
    3: (2, [GAMMA1, (0, 2)], rails("", "1"), None),
    4: (3, [GAMMA1, (0, 3)], rails("2", "12"), None),
    5: (4, [DELTA1], rails("12", "2"), (0, 2)),
    6: (2, [DELTA1, (0, 2)], rails("1", ""), None),
    7: (3, [DELTA1, (0, 3)], rails("12", "2"), None),
    8: (5, [GAMMA1, DELTA2], rails("23", "13"), (0, 3)),
    9: (3, [GAMMA1, DELTA2, (0, 3)], rails("2", "1"), None),
    10: (4, [GAMMA1, DELTA2, (0, 4)], rails("23", "13"), None),
    11: (5, [DELTA1, GAMMA2], rails("13", "23"), (0, 3)),
    12: (3, [DELTA1, GAMMA2, (0, 3)], rails("1", "2"), None),
    13: (4, [DELTA1, GAMMA2, (0, 4)], rails("13", "23"), None),
    14: (4, [GAMMA1, DELTA1], rails("2", "2", "2"), (0, 2)),
    15: (2, [GAMMA1, DELTA1, (0, 2)], [], None),
    16: (3, [GAMMA1, DELTA1, (0, 3)], rails("2", "2"), None),
}


def joinings(ends: list[int]) -> Iterator[list[tuple[int, int]]]:
    """Every way to join the listed ends two by two, never a note with itself."""
    if not ends:
        yield []
        return
    for i in range(1, len(ends)):
        if ends[i] != ends[0]:
            for rest in joinings(ends[1:i] + ends[i + 1 :]):
                yield [(ends[0], ends[i]), *rest]


def tour(edges: set[frozenset[int]], n: int) -> list[int] | None:
    """The cycle through all n points made by the edges, or None."""
    near: list[list[int]] = [[] for _ in range(n)]
    for e in edges:
        a, b = e
        near[a].append(b)
        near[b].append(a)
    if any(len(x) != 2 for x in near):
        return None
    out, before, at = [0], -1, 0
    while True:
        nxt = near[at][0] if near[at][0] != before else near[at][1]
        before, at = at, nxt
        if at == 0:
            return out if len(out) == n else None
        out.append(at)


class Impossible(Exception):
    """The picture cannot occur: two of its boxes or rails contradict each other."""


def solve(
    boxes: list[Note], known: list[Note], target: Note | None, d: int | None, same: Callable[[Note], Note]
) -> tuple[Counter[int], int]:
    """For every joining: backbites needed. Returns how many joinings need each number, and failures."""

    def corners(box: Note) -> tuple[Note, Note, Note, Note]:
        l, c = box
        return same((l, c)), same((l, c + 1)), same((l + 1, c)), same((l + 1, c + 1))

    def edge(x: Note, y: Note) -> frozenset[Note]:
        return frozenset((x, y))

    gaps, crossed = set(), set()
    for box in boxes:
        p, q, r, s = corners(box)
        for e in (edge(p, q), edge(r, s)):
            if e in gaps:
                raise Impossible
            gaps.add(e)
        for e in (edge(p, r), edge(q, s)):
            if e in crossed or len(e) < 2:
                raise Impossible
            crossed.add(e)
    kept = {edge(same((l, c)), same((l, c + 1))) for l, c in known}
    if gaps & kept:
        raise Impossible
    notes = sorted({x for e in gaps | kept for x in e})
    number = {x: i for i, x in enumerate(notes)}
    base = len(notes)
    every_rung = set(crossed)
    for l, c in notes:
        up = same((l + 1, c))
        if up in number:
            every_rung.add(edge((l, c), up))

    def by_number(edges: set[frozenset[Note]]) -> set[frozenset[int]]:
        return {frozenset(number[x] for x in e) for e in edges}

    start = by_number(kept | crossed)
    rung = by_number(every_rung)
    unknown = rung - by_number(crossed)
    usable = by_number(gaps | kept | every_rung)
    degree = Counter(v for e in start for v in e)
    if any(degree[v] > 2 for v in range(base)):
        raise Impossible
    goal = None
    if target is not None:
        p, q, r, s = corners(BETA)
        w, x, y, z = corners(target)
        moved = (kept | crossed) - {edge(p, r), edge(q, s)} | {edge(p, q), edge(r, s)}
        assert edge(w, x) in moved and edge(y, z) in moved
        goal = by_number(moved - {edge(w, x), edge(y, z)} | {edge(w, y), edge(x, z)})

    def lines_apart(a: int, b: int) -> int:
        h = abs(notes[a][0] - notes[b][0])
        return h if d is None else min(h % d, -h % d)

    out: Counter[int] = Counter()
    failures = 0
    seen_joinings = set()
    ends = [v for v in range(base) for _ in range(2 - degree[v])]
    for joining in joinings(ends):
        key = tuple(sorted(tuple(sorted(a)) for a in joining))
        if key in seen_joinings:
            continue
        seen_joinings.add(key)
        # an arc is drawn with two points of its own; no path of the search may end on them
        n = base + 2 * len(joining)
        arcs: set[frozenset[int]] = set()
        for i, (a, b) in enumerate(joining):
            u, v = base + 2 * i, base + 2 * i + 1
            arcs |= {frozenset((a, u)), frozenset((u, v)), frozenset((v, b))}
        cycle = tour(start | arcs, n)
        if cycle is None:
            continue
        near: list[set[int]] = [set() for _ in range(n)]
        # an arc may be one unknown rung: then this rung cannot be added
        blocked = {frozenset(a) for a in joining} & unknown
        for e in (usable - blocked) | arcs:
            a, b = e
            near[a].add(b)
            near[b].add(a)

        def rungs(path: tuple[int, ...]) -> int:
            return sum(frozenset(e) in rung for e in zip(path, path[1:]))

        level = rungs((*cycle, cycle[0]))
        goal_edges = goal | arcs if goal is not None and tour(goal | arcs, n) else None
        queue = [
            (tuple(cycle[i:] + cycle[:i]), 0)
            for i in range(n)
            if frozenset((cycle[i - 1], cycle[i])) in rung
        ]
        seen = {min(w, w[::-1]) for w, _ in queue}
        found = None
        for w, steps in queue:
            for path in (w, w[::-1]):
                for y in near[path[0]]:
                    i = path.index(y)
                    if i < 2 or path[i - 1] >= base:
                        continue
                    new = path[:i][::-1] + path[i:]
                    inside = rungs(new)
                    if inside + lines_apart(new[0], new[-1]) > level:
                        continue
                    if new[-1] < base and new[-1] in near[new[0]]:
                        closing = frozenset((new[0], new[-1]))
                        done = {frozenset(e) for e in zip(new, new[1:])} | {closing}
                        if inside + (closing in rung) < level or done == goal_edges:
                            found = steps + 1
                            break
                    small = min(new, new[::-1])
                    if small not in seen:
                        seen.add(small)
                        queue.append((new, steps + 1))
                if found:
                    break
            if found:
                break
        if found:
            out[found] += 1
        else:
            failures += 1
    return out, failures


def run(d: int | None, length: int | None, shift: int) -> tuple[Counter[int], int, int]:
    """All pictures on d lines (None: 4 or more) of `length` notes (None: long), with this shift."""

    def same(x: Note) -> Note:
        if d is None:
            return x
        c = x[1] + shift * (x[0] // d)
        return x[0] % d, c if length is None else c % length

    total: Counter[int] = Counter()
    failures = solved = 0
    for least, extra, known, target in PICTURES.values():
        if length is not None and length < 2 * least:
            continue
        boxes = [BETA, *extra]
        places = sorted({same(b) for b in boxes})
        if len(places) < len(boxes):  # two names for one box: covered by another picture or impossible
            if d is None:
                raise AssertionError
            boxes = [BETA, *[b for b in dict.fromkeys(map(same, extra)) if b != BETA]]
        columns = [
            (y[1] - x[1]) % length if length else abs(y[1] - x[1])
            for x in places
            for y in places
            if x != y and x[0] == y[0]
        ]
        if columns and min(columns) < least:  # against the choice of the closest pair
            continue
        try:
            count, bad = solve(boxes, known, target, d, same)
        except Impossible:
            continue
        solved += 1
        total += count
        failures += bad
    return total, failures, solved


def pictures() -> int:
    total, failures, solved = run(None, None, 0)
    print(f"4 lines or more: {solved} pictures, {sum(total.values())} joinings, at most {max(total)} backbites, {failures} failures")
    return failures


def turned() -> int:
    failures = 0
    for d in (2, 3):
        total: Counter[int] = Counter()
        runs = [(None, h) for h in range(-7, 8)] + [(n, h) for n in range(4, 15) for h in range(n)]
        for length, shift in runs:
            if d == 2 and shift == 0:  # a step of half the octave: two rungs to the same note
                continue
            count, bad, _ = run(d, length, shift)
            total += count
            failures += bad
        print(f"{d} lines: {sum(total.values())} joinings, at most {max(total)} backbites, {failures} failures", flush=True)
    return failures


class Ring:
    """d lines of n notes; the last line meets the first with a shift."""

    def __init__(self, d: int, n: int, shift: int) -> None:
        self.d, self.n, self.shift = d, n, shift

    def at(self, l: int, c: int) -> Note:
        return l % self.d, (c + self.shift * (l // self.d)) % self.n

    def neighbours(self, x: Note) -> list[Note]:
        l, c = x
        return [self.at(l, c + 1), self.at(l, c - 1), self.at(l + 1, c), self.at(l - 1, c)]

    def level(self, row: list[Note]) -> int:
        h = (row[0][0] - row[-1][0]) % self.d
        return sum(a[0] != b[0] for a, b in zip(row, row[1:])) + min(h, self.d - h)


def bite(ring: Ring, row: list[Note], y: Note) -> list[Note]:
    """The backbite at the first note of the row along the edge to y."""
    i = row.index(y)
    assert i >= 2 and y in ring.neighbours(row[0])
    return row[:i][::-1] + row[i:]


def unzip_all(ring: Ring, cycle: list[Note], lengths: Counter[int]) -> None:
    """Find the zigzags of a closed row and follow the moves on each."""
    size = len(cycle)
    edges = {frozenset((cycle[i - 1], cycle[i])) for i in range(size)}
    rungs = sum(cycle[i - 1][0] != cycle[i][0] for i in range(size))
    for a0 in cycle:
        for side in (1, -1):
            for way in (1, -1):

                def low(j: int) -> Note:
                    return ring.at(a0[0], a0[1] + way * j)

                def high(j: int) -> Note:
                    return ring.at(a0[0] + side, a0[1] + way * j)

                def has(x: Note, y: Note) -> bool:
                    return frozenset((x, y)) in edges

                if not has(low(0), high(0)):
                    continue
                r = 1
                while r < ring.n and has(low(r), high(r)):
                    here, there = (high, low) if r % 2 else (low, high)
                    if not has(here(r - 1), here(r)) or has(there(r - 1), there(r)):
                        break
                    r += 1
                if r < 3:
                    continue
                i = cycle.index(a0)
                row = cycle[i:] + cycle[:i]
                if row[1] == high(0):
                    row = [row[0], *row[:0:-1]]
                assert row[-1] == high(0) and ring.level(row) == rungs
                row = bite(ring, row, low(1))
                assert row[0] == low(2) and ring.level(row) <= rungs
                for j in range(2, r - 1):
                    here, there = (low, high) if j % 2 == 0 else (high, low)
                    assert row[0] == here(j)
                    row = bite(ring, row, here(j + 1))
                    assert row[0] == there(j + 1) and ring.level(row) <= rungs
                assert sum(x[0] != y[0] for x, y in zip(row, row[1:])) == rungs - r + 2
                lengths[r] += 1


def family(m: int) -> list[Note]:
    """The closed row on three lines of m notes, m odd, with a zigzag of m - 2 rungs."""
    out: list[Note] = [(0, 0), (1, 0), *[(1, c) for c in range(1, m)], (2, m - 1), (2, 0)]
    for c in range(1, m - 1):
        out += [(2, c), (0, c)] if c % 2 else [(0, c), (2, c)]
    return [*out, (0, m - 1)]


def random_closed(ring: Ring, rng: random.Random, steps: int) -> Iterator[list[Note]]:
    """Closed rows met by random backbites."""
    row = [(l, c) for l in range(ring.d) for c in range(l * -1, l * -1 + ring.n)]
    row = [(l, c % ring.n) for l, c in row]
    for _ in range(steps):
        if rng.random() < 0.5:
            row.reverse()
        y = rng.choice(ring.neighbours(row[0]))
        if row.index(y) >= 2:
            row = bite(ring, row, y)
            if row[-1] in ring.neighbours(row[0]):
                yield row


def zigzags() -> int:
    lengths: Counter[int] = Counter()
    for m in range(5, 60, 2):
        ring, cycle = Ring(3, m, 0), family(m)
        assert sorted(cycle) == [(l, c) for l in range(3) for c in range(m)]
        assert all(cycle[i] in ring.neighbours(cycle[i - 1]) for i in range(3 * m))
        unzip_all(ring, cycle, lengths)
    rng = random.Random(1)
    for d, n, shift in ((2, 9, 2), (3, 5, 0), (3, 7, 1), (4, 6, 0), (5, 5, 2)):
        for cycle in random_closed(Ring(d, n, shift), rng, 20000):
            unzip_all(Ring(d, n, shift), cycle, lengths)
    print(f"{sum(lengths.values())} zigzags of 3 to {max(lengths)} rungs followed, no failure")
    return 0


def nested() -> int:
    rng, done = random.Random(1), 0
    for _ in range(20000):
        d, n = rng.randint(2, 9), rng.randint(4, 14)
        ring = Ring(d, n, 0)
        place = [rng.randrange(n) for _ in range(d - 1)]  # the box between the lines l and l + 1
        if any(place[i] == place[i + 1] for i in range(d - 2)):
            continue
        for l in range(1, d - 1):  # stacking: one of the two directions is never blocked
            for way in (1, -1):
                at, free = place[l], True
                while free and (place[l - 1] - at) % n not in (1, n - 1):
                    at = (at + way) % n
                    free = at != place[l - 1] and not (l + 1 < d - 1 and at == place[l + 1])
                if free:
                    place[l] = at
                    break
            else:
                raise AssertionError("stacking blocked")
        edges = {frozenset(((l, c), (l, (c + 1) % n))) for l in range(d) for c in range(n)}
        for l, c in enumerate(place):
            e = (c + 1) % n
            edges -= {frozenset(((l, c), (l, e))), frozenset(((l + 1, c), (l + 1, e)))}
            edges |= {frozenset(((l, c), (l + 1, c))), frozenset(((l, e), (l + 1, e)))}
        near: dict[Note, list[Note]] = {}
        for edge in edges:
            a, b = edge
            near.setdefault(a, []).append(b)
            near.setdefault(b, []).append(a)
        row, before = [(0, place[0])], (1, place[0])
        while row[-1] != (1, place[0]):
            nxt = [x for x in near[row[-1]] if x != before][0]
            before = row[-1]
            row.append(nxt)
        assert len(row) == d * n and (d == 2 and n < 3 or ring.level(row) == 2 * (d - 1))
        row.reverse()  # the end on the second line first
        for l in range(1, d - 1):
            assert row[0][0] == l
            for way in (1, -1):
                y = (l, (row[0][1] + way) % n)
                i = row.index(y)
                if i >= 2 and row[i - 1][0] == l + 1:
                    row = bite(ring, row, y)
                    break
            else:
                raise AssertionError("unstacking blocked")
            assert ring.level(row) <= 2 * (d - 1)
        assert sum(a[0] != b[0] for a, b in zip(row, row[1:])) == d - 1
        done += 1
    print(f"{done} closed rows stacked and unstacked, no failure")
    return 0


if __name__ == "__main__":
    modes = {"pictures": pictures, "turned": turned, "zigzags": zigzags, "nested": nested}
    if len(sys.argv) != 2 or sys.argv[1] not in modes:
        sys.exit(__doc__)
    sys.exit(1 if modes[sys.argv[1]]() else 0)
