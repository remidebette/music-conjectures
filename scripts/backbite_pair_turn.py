# /// script
# requires-python = ">=3.11"
# ///
"""Grids with one-way streets, closed up both ways: turning two tiles together by three backbites. See "Steps that both
change a colour" in `notes/problems/arxiv-2610.05068.md`; the theorem is in Lean (`Paths/BackbiteOddSteps.lean`), this
is a computation on small grids.

    python scripts/backbite_pair_turn.py 4,4,0 6,4,2 6,6,0   # grids: columns, lines, twist

The grid `l,m,t` has the notes `(i, j)`, `i` modulo `l`, `0 <= j < m`, with `(i, m) = (i + t, 0)`; `l`, `m`, `t` are
even. A rail joins `(i, j)` and `(i + 1, j)`, a rung `(i, j)` and `(i, j + 1)`. A tile is the square with lower left
corner `(i, j)`, `i + j` even. For each grid the program

- lists the settled closed rows (two opposite edges of every tile, one cycle);
- checks that each follows the one-way streets (line `j` read towards `i + 1` when `j` is even, column `i` read
  towards `j + 1` when `i` is even), in one of its two directions;
- for every note `v` of every such row, where the tiles `B` (edge into `v`) and `A` (edge out of `v`) are met in the
  order `B A ... B ... A`: does the three backbites of the note, each checked to be allowed, and checks that the
  result is the closed row with exactly `A` and `B` turned;
- checks that these pair turns join all the settled closed rows, and that turning one tile never gives a row;
- checks that no set of tiles has fewer than four notes between it and the other tiles (cuts of one, two or three).

It stops with an error at the first check that fails.
"""

from __future__ import annotations

import sys
from itertools import combinations, pairwise, product

Edge = frozenset[int]
Row = list[int]


class Grid:
    """The notes, their neighbours and the tiles of the grid `l, m, t`."""

    def __init__(self, l: int, m: int, t: int) -> None:
        if l % 2 or m % 2 or t % 2:
            raise SystemExit("columns, lines and twist must be even")
        self.l, self.m, self.n = l, m, l * m

        def note(i: int, j: int) -> int:
            if j >= m:
                i, j = i + t, j - m
            if j < 0:
                i, j = i - t, j + m
            return i % l + l * j

        self.nb: list[list[int]] = [[] for _ in range(self.n)]
        self.tiles: list[tuple[int, int, int, int]] = []
        self.tile_of: dict[Edge, int] = {}
        self.tiles_at: list[list[int]] = [[] for _ in range(self.n)]
        for j in range(m):
            for i in range(l):
                x = note(i, j)
                self.nb[x] = [
                    note(i + 1, j),
                    note(i - 1, j),
                    note(i, j + 1),
                    note(i, j - 1),
                ]
                if (i + j) % 2 == 0:
                    c = (x, note(i + 1, j), note(i + 1, j + 1), note(i, j + 1))
                    for q in range(4):
                        e = frozenset((c[q], c[(q + 1) % 4]))
                        assert len(e) == 2 and e not in self.tile_of
                        self.tile_of[e] = len(self.tiles)
                        self.tiles_at[c[q]].append(len(self.tiles))
                    self.tiles.append(c)
        if any(len(set(v)) != 4 for v in self.nb):
            raise SystemExit("a note does not have four different neighbours")
        assert len(self.tile_of) == 2 * self.n and all(
            len(set(v)) == 2 for v in self.tiles_at
        )

    def along(self, x: int, y: int) -> bool:
        """Is the edge read from `x` to `y` in the direction of its street?"""
        i, j = x % self.l, x // self.l
        if y == self.nb[x][0]:
            return j % 2 == 0
        if y == self.nb[x][1]:
            return j % 2 == 1
        if y == self.nb[x][2]:
            return i % 2 == 0
        return i % 2 == 1


def cycle_of(n: int, edges: list[tuple[int, int]]) -> Row | None:
    """The edges as one cycle through all the notes, from note 0, or None."""
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    if any(len(a) != 2 for a in adj):
        return None
    row, prev, cur = [0], 0, adj[0][0]
    while cur != 0:
        row.append(cur)
        prev, cur = cur, adj[cur][0] if adj[cur][0] != prev else adj[cur][1]
    return row if len(row) == n else None


def settled_rows(g: Grid) -> dict[tuple[int, ...], Row]:
    """Each choice rails (0) or rungs (1) for every tile that gives one cycle."""
    out = {}
    for state in product((0, 1), repeat=len(g.tiles)):
        edges = []
        for c, s in zip(g.tiles, state):
            edges += [(c[0], c[3]), (c[1], c[2])] if s else [(c[0], c[1]), (c[3], c[2])]
        row = cycle_of(g.n, edges)
        if row:
            out[state] = row
    return out


def backbite(g: Grid, row: Row, w: int) -> Row:
    """At the last note of the row, add the edge to `w`."""
    assert w in g.nb[row[-1]] and w != row[-2] and w != row[0], "backbite not allowed"
    k = row.index(w)
    return row[: k + 1] + row[k + 1 :][::-1]


def pair_turn(g: Grid, row: Row, k: int) -> Row | None:
    """The three backbites at the note `row[k]` of a settled closed row read in its direction; None if the two
    tiles are not met in the order B A ... B ... A."""
    c = row[k:] + row[:k]
    v, w, u = c[0], c[1], c[-1]
    b_tile, a_tile = g.tile_of[frozenset((u, v))], g.tile_of[frozenset((v, w))]
    assert a_tile != b_tile and set(g.tiles[a_tile]) & set(g.tiles[b_tile]) == {v}
    p = next(x for x in g.nb[v] if x != u and g.tile_of[frozenset((x, v))] == b_tile)
    q = next(x for x in g.tiles[b_tile] if x not in (u, v, p))
    s = next(x for x in g.nb[v] if x != w and g.tile_of[frozenset((x, v))] == a_tile)
    r = next(x for x in g.tiles[a_tile] if x not in (v, w, s))
    assert c.index(q) == c.index(p) + 1 and c.index(s) == c.index(r) + 1, (
        "a tile read against its streets"
    )
    if c.index(p) > c.index(r):
        return None
    new = backbite(g, c[::-1], s)
    assert new[-1] == r
    new = backbite(g, new[::-1], q)
    assert new[-1] == p
    new = backbite(g, new, v)
    assert new[-1] == w and new[0] == r and w in g.nb[r]
    return new


def check(l: int, m: int, t: int) -> None:
    g = Grid(l, m, t)
    rows = settled_rows(g)
    by_edges = {
        frozenset(frozenset(e) for e in pairwise(row + row[:1])): state
        for state, row in rows.items()
    }
    for state, row in rows.items():
        assert all(g.along(x, y) for x, y in pairwise(row + row[:1])) or all(
            g.along(y, x) for x, y in pairwise(row + row[:1])
        ), "a settled closed row against the one-way streets"
        for i in range(len(state)):
            assert state[:i] + (1 - state[i],) + state[i + 1 :] not in rows, (
                "one tile turned gives a row"
            )
    index = {state: i for i, state in enumerate(rows)}
    parent = list(range(len(rows)))

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    turns = 0
    for state, row in rows.items():
        if not g.along(row[0], row[1]):
            row = row[:1] + row[1:][::-1]
        for k in range(g.n):
            new = pair_turn(g, row, k)
            if new is None:
                continue
            other = by_edges[frozenset(frozenset(e) for e in pairwise(new + new[:1]))]
            v = row[k]
            assert {i for i in range(len(state)) if state[i] != other[i]} == set(
                g.tiles_at[v]
            )
            parent[find(index[state])] = find(index[other])
            turns += 1
    groups = len({find(i) for i in range(len(rows))})
    assert groups == 1, f"{groups} groups of settled closed rows"
    links = [tuple(g.tiles_at[x]) for x in range(g.n)]
    for size in (1, 2, 3):
        for cut in combinations(range(len(links)), size):
            adj: list[list[int]] = [[] for _ in g.tiles]
            for i, (x, y) in enumerate(links):
                if i not in cut:
                    adj[x].append(y)
                    adj[y].append(x)
            seen, stack = {0}, [0]
            while stack:
                for y in adj[stack.pop()]:
                    if y not in seen:
                        seen.add(y)
                        stack.append(y)
            assert len(seen) == len(g.tiles), (
                "a set of tiles with fewer than four notes to the others"
            )
    print(
        f"{l} columns, {m} lines, twist {t}: {len(rows)} settled closed rows, all along the one-way streets, "
        f"none with one tile turned; {turns} pair turns by three backbites, one group; no cut under four notes",
        flush=True,
    )


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise SystemExit(__doc__)
    for arg in sys.argv[1:]:
        check(*(int(x) for x in arg.split(",")))
