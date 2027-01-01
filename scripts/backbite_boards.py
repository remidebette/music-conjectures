# /// script
# requires-python = ">=3.10"
# ///
"""Backbites on boards of tiles that are not note graphs: all rows, and the groups that backbites make of them.

A board is a graph H with four edges at each vertex, put in a cyclic order there. The notes are the edges of H, and two
of them are neighbours when they follow each other round a vertex (a tile). A row goes through every note once; a row
and its reverse are counted once. Enumeration, not a proof: see "Any board" in `notes/problems/arxiv-2610.05068.md`.

    python scripts/backbite_boards.py

* The cuboctahedron, built as in `MusicConjectures/Paths/BackbiteBoards.lean`, where the theorem proves one group.
* Two boards that two notes do cut, which the theorem leaves out: triangles with two sides doubled, joined in a ring by
  single edges.
"""

from collections.abc import Hashable

Note = Hashable
Graph = dict[Note, set[Note]]


def board(tiles: dict[str, list[Note]]) -> Graph:
    """The notes and their neighbours; checks that each note is in two tiles and two neighbours are in one only."""
    graph: Graph = {}
    pairs: set[frozenset[Note]] = set()
    for tile in tiles.values():
        assert len(set(tile)) == 4
        for x, y in zip(tile, tile[1:] + tile[:1]):
            assert frozenset((x, y)) not in pairs
            pairs.add(frozenset((x, y)))
            graph.setdefault(x, set()).add(y)
            graph.setdefault(y, set()).add(x)
    notes = [x for tile in tiles.values() for x in tile]
    assert all(notes.count(x) == 2 for x in graph)
    return graph


def survey(name: str, graph: Graph) -> None:
    """Prints the number of rows, of closed rows, and the sizes of the groups under backbites."""
    notes = sorted(graph)
    n = len(notes)
    near = [{notes.index(y) for y in graph[x]} for x in notes]
    rows: set[tuple[int, ...]] = set()

    def one_way(row: tuple[int, ...]) -> tuple[int, ...]:
        return min(row, row[::-1])

    def extend(row: list[int], used: int) -> None:
        if len(row) == n:
            rows.add(one_way(tuple(row)))
            return
        for x in near[row[-1]]:
            if not used >> x & 1:
                extend([*row, x], used | 1 << x)

    for x in range(n):
        extend([x], 1 << x)
    closed = sum(row[-1] in near[row[0]] for row in rows)
    seen: set[tuple[int, ...]] = set()
    groups = []
    for start in rows:
        if start in seen:
            continue
        seen.add(start)
        todo, size = [start], 0
        while todo:
            row = todo.pop()
            size += 1
            for r in (row, row[::-1]):
                for i in range(2, n):
                    if r[i] in near[r[0]]:
                        new = one_way(r[:i][::-1] + r[i:])
                        if new not in seen:
                            seen.add(new)
                            todo.append(new)
        groups.append(size)
    print(f"{name}: {n} notes, {len(rows)} rows, {closed} of them closed, groups {sorted(groups)}", flush=True)


def cuboctahedron() -> dict[str, list[Note]]:
    """Six squares; each corner of a square is a corner of another."""

    def corner(t: int, k: int, m: int) -> tuple[int, int]:
        if k:
            return ((t + 4) % 6, 1) if m else ((t + 5) % 6, 0)
        return (t, m)

    return {str(t): [corner(t, *c) for c in ((0, 0), (1, 0), (1, 1), (0, 1))] for t in range(6)}


def triangle(name: str, before: str, after: str) -> dict[str, list[Note]]:
    """A triangle x y z with the sides x y and x z doubled, and single edges out of y and z."""
    a, b, c, d, e = (name + k for k in "abcde")
    return {name + "x": [a, c, b, d], name + "y": [a, e, b, before], name + "z": [c, e, d, after]}


if __name__ == "__main__":
    survey("cuboctahedron", board(cuboctahedron()))
    survey("two triangles in a ring", board(triangle("P", "u", "v") | triangle("Q", "u", "v")))
    survey(
        "three triangles in a ring",
        board(triangle("P", "u", "v") | triangle("Q", "v", "w") | triangle("R", "w", "u")),
    )
