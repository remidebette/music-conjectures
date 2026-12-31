# /// script
# requires-python = ">=3.11"
# ///
"""Closed rows for two odd steps: follows the proof of "All closed rows are linked, for two odd steps" in
`notes/problems/arxiv-2610.05068.md`, step 1 backbite by backbite, step 4 turn by turn. Computation, not a Lean proof.

    python scripts/backbite_two_odd.py all 14        # every closed row with 8 to 14 notes, each pair of odd steps
    python scripts/backbite_two_odd.py random 4500 1 # 4500 random pairs of closed rows with 16 to 90 notes, seed 1

A tile is the cycle x, x + a, x + a + b, x + b of an even note x. Step 1 of the proof settles a closed row (each tile
has two opposite edges in it); step 4 turns tiles until two settled rows agree. The program stops with an error if a
backbite is not allowed, a turn does not give one cycle, no tile is free (step 2), or the graph of the tiles that
alternate is not connected (step 3, looked at when a round of step 4 starts).
"""

from __future__ import annotations

import random
import sys
from collections.abc import Iterator
from itertools import pairwise
from math import gcd

Edge = frozenset[int]
Row = list[int]


class Tiles:
    """The tiles of the steps a and b on n notes."""

    def __init__(self, n: int, a: int, b: int) -> None:
        self.n, self.steps = n, (a, -a, b, -b)
        self.corners = [(x, (x + a) % n, (x + a + b) % n, (x + b) % n) for x in range(0, n, 2)]
        self.of_edge: dict[Edge, int] = {}
        self.of_note: list[list[int]] = [[] for _ in range(n)]
        for i, tile in enumerate(self.corners):
            for j, x in enumerate(tile):
                edge = frozenset((x, tile[(j + 1) % 4]))
                assert edge not in self.of_edge, "an edge in two tiles"
                self.of_edge[edge] = i
                self.of_note[x].append(i)
        assert len(self.of_edge) == 2 * n
        assert all(len(set(two)) == 2 for two in self.of_note)

    def edges(self, tile: int) -> set[Edge]:
        c = self.corners[tile]
        return {frozenset((c[j], c[(j + 1) % 4])) for j in range(4)}

    def around(self, tile: int, y: int) -> tuple[int, int, int]:
        """The two neighbours of the corner y, and the opposite corner."""
        c = self.corners[tile]
        k = c.index(y)
        return c[(k + 1) % 4], c[(k - 1) % 4], c[(k + 2) % 4]


def edges_of(row: Row) -> set[Edge]:
    return {frozenset(two) for two in pairwise(row)}


def closed_edges(row: Row) -> set[Edge]:
    return edges_of(row) | {frozenset((row[-1], row[0]))}


def one_cycle(edges: set[Edge], n: int) -> Row | None:
    """The closed row with these edges, if they are one cycle."""
    near: list[list[int]] = [[] for _ in range(n)]
    for edge in edges:
        x, y = edge
        near[x].append(y)
        near[y].append(x)
    row, before = [0], -1
    while True:
        x = row[-1]
        after = near[x][1] if near[x][0] == before else near[x][0]
        if after == 0:
            return row if len(row) == n else None
        before = x
        row.append(after)


def backbite(t: Tiles, row: Row, w: int) -> Row:
    """The front (the last note) takes w."""
    assert frozenset((row[-1], w)) in t.of_edge
    k = row.index(w)
    assert k < len(row) - 2, "the edge is in the row"
    return row[: k + 1] + row[k + 1 :][::-1]


def settle(t: Tiles, closed: Row) -> Row:
    """Step 1."""
    while True:
        used: list[list[Edge]] = [[] for _ in t.corners]
        for edge in closed_edges(closed):
            used[t.of_edge[edge]].append(edge)
        rough = [i for i, es in enumerate(used) if any(sum(x in e for e in es) != 1 for x in t.corners[i])]
        if not rough:
            return closed
        three = [i for i in rough if len(used[i]) == 3]
        if not three:
            assert all(len(used[i]) == 2 for i in rough)
        tile = (three or rough)[0]
        stays = next(x for x in t.corners[tile] if sum(x in e for e in used[tile]) == 2)
        one, other, opposite = t.around(tile, stays)
        front = next(x for x in (one, other) if sum(x in e for e in used[tile]) == 2) if three else one
        k = closed.index(stays)
        row = closed[k:] + closed[:k]
        if row[1] == front:
            row = row[:1] + row[1:][::-1]
        assert row[-1] == front
        ahead, y = (False, front) if three else (True, opposite)
        while not (ahead and y == stays):
            tile = next(i for i in t.of_note[y] if i != tile)
            one, other, opposite = t.around(tile, y)
            now = [e for e in edges_of(row) if t.of_edge[e] == tile]
            if ahead:
                assert frozenset((y, one)) in now and frozenset((y, other)) in now
                row = backbite(t, row, y)
                assert row[-1] in (one, other)
                if len(now) == 2:
                    y = opposite
                else:
                    u = one if frozenset((one, opposite)) in now else other
                    if row[-1] != u:
                        row = backbite(t, row, opposite)
                    assert row[-1] == u
                    ahead, y = False, u
            else:
                assert row[-1] == y and not any(y in e for e in now)
                if len(now) == 2:
                    u = one if row[row.index(one) + 1] == opposite else other
                    row = backbite(t, row, u)
                    assert row[-1] == opposite
                    y = opposite
                else:
                    ahead, y = True, next(z for z in (one, other) if not any(z in e for e in now))
        assert frozenset((row[0], row[-1])) in t.of_edge
        closed = row


def turn(t: Tiles, closed: Row, tile: int) -> Row | None:
    """The closed row with this tile turned, or None if the tile is not free."""
    return one_cycle(closed_edges(closed) ^ t.edges(tile), t.n)


def turned(t: Tiles, closed: Row, tile: int) -> Row:
    row = turn(t, closed, tile)
    assert row is not None, "not one cycle"
    return row


def alternate(one: list[int], other: list[int]) -> bool:
    """Do these two pairs of places alternate round the row?"""
    (p, q), (r, s) = one, other
    return (p < r < q) != (p < s < q)


def link(t: Tiles, a: Row, b: Row) -> int:
    """Step 4, with steps 2 and 3 tested at each round. The number of turns."""
    turns, goal = 0, closed_edges(b)
    while True:
        differ = sorted({t.of_edge[e] for e in closed_edges(a) - goal})
        if not differ:
            return turns
        places: dict[int, list[int]] = {}
        for i, x in enumerate(a):
            places.setdefault(t.of_edge[frozenset((x, a[(i + 1) % t.n]))], []).append(i)

        reached = [0]
        for i in reached:
            reached += [j for j in places if j not in reached and alternate(places[i], places[j])]
        assert len(reached) == len(places), "the graph of the tiles is not connected"
        free = {i for i in places if turn(t, a, i)}
        assert free, "no tile is free"
        easy = [i for i in differ if i in free]
        if easy:
            a = turned(t, a, easy[0])
            turns += 1
            continue
        e, f = next((i, j) for i in differ for j in differ if i < j and alternate(places[i], places[j]))
        back: dict[int, int] = {}
        queue, last = [e, f], -1
        for i in queue:
            if i in free:
                last = i
                break
            for j, two in places.items():
                if j not in queue and alternate(places[i], two):
                    back[j] = i
                    queue.append(j)
        path = []
        while last not in (e, f):
            path.append(last)
            last = back[last]
        for i in path:
            a = turned(t, a, i)
        for i in (e, f) if turn(t, a, e) else (f, e):
            a = turned(t, a, i)
        for i in reversed(path):
            a = turned(t, a, i)
        turns += 2 * len(path) + 2


def pairs(n: int) -> Iterator[tuple[int, int]]:
    for a in range(1, n // 2 + 1, 2):
        for b in range(1, n // 2 + 1, 2):
            if a != b and 2 * a != n and 2 * b != n and gcd(a, b, n) == 1:
                yield a, b


def closed_rows(t: Tiles) -> Iterator[Row]:
    """Every closed row once."""
    row, seen = [0], {0}

    def extend() -> Iterator[Row]:
        x = row[-1]
        near = [(x + s) % t.n for s in t.steps]
        if len(row) == t.n:
            if 0 in near and row[1] < x:
                yield row[:]
            return
        for y in near:
            if y not in seen:
                row.append(y)
                seen.add(y)
                yield from extend()
                seen.remove(row.pop())

    yield from extend()


def random_closed_row(t: Tiles, rng: random.Random) -> Row:
    while True:
        row = [rng.randrange(t.n)]
        for tries in range(200 * t.n):
            y = (row[-1] + rng.choice(t.steps)) % t.n
            if y not in row:
                row.append(y)
            elif row.index(y) < len(row) - 2:
                row = backbite(t, row, y)
            if len(row) == t.n and tries > 3 * t.n and frozenset((row[0], row[-1])) in t.of_edge:
                return row


def main() -> None:
    if sys.argv[1] == "all":
        total = 0
        for n in range(8, int(sys.argv[2]) + 1, 2):
            count = 0
            for a, b in pairs(n):
                t, first = Tiles(n, a, b), None
                for closed in closed_rows(t):
                    row = settle(t, closed)
                    first = first or row
                    link(t, row, first)
                    count += 1
            print(f"{n} notes: {count} closed rows, each linked to the first one of its steps")
            total += count
        print(f"{total} closed rows in all")
    else:
        count, rng, most = int(sys.argv[2]), random.Random(int(sys.argv[3])), 0
        for _ in range(count):
            n = 2 * rng.randint(8, 45)
            t = Tiles(n, *rng.choice(list(pairs(n))))
            a, b = (settle(t, random_closed_row(t, rng)) for _ in range(2))
            most = max(most, link(t, a, b))
        print(f"{count} pairs of closed rows linked, at most {most} turns")


if __name__ == "__main__":
    main()
