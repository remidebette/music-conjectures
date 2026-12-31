# /// script
# requires-python = ">=3.11"
# ///
"""A graph with four neighbours at every vertex and no cut vertex whose Hamiltonian paths are
NOT all linked by backbites.

So "every vertex has four neighbours" is not what links the rows of the note graphs with two
steps (`notes/problems/arxiv-2610.05068.md`): among the connected graphs with four neighbours at
every vertex, all those on at most 14 vertices have their Hamiltonian paths linked
(`scripts/backbite_regular.cpp`), and this one, on 22 vertices, has not.

The graph. One **side** has 11 vertices: a complete graph on 5 vertices with the edge between
`a` and `b` left out, a complete graph on 4 vertices `x y z w`, and two **door** vertices: `p`,
joined to `a`, `x`, `y`, and `q`, joined to `b`, `z`, `w`. Two copies of the side are joined by
the two **door edges** `p p'` and `q q'`. Every vertex then has four neighbours, and the graph
stays connected when any one vertex is removed.

Why the paths split (checked below, and short enough to read):

1. A side has no path through all its 11 vertices from `p` to `q`. The 5 vertices are joined to
   the rest by `a p` and `b q` only, so such a path would be `p, a, ..., b, q` and miss the 4;
   and the 4 are joined to the rest through `p` and `q` only.
2. So no Hamiltonian path of the graph uses both door edges: between them it would walk through
   all of one side, from its `p` to its `q`. Every Hamiltonian path uses exactly one.
3. A backbite adds one edge and removes one edge that has a vertex in common with it. The door
   edges have no vertex in common, and by 2 they are never both in a path: so a backbite never
   exchanges one for the other. The paths through `p p'` and the paths through `q q'` are two
   families closed under backbites.

Found by looking for a **trap**: a side and a family of its paths, all leaving by the same door,
whose free end never comes to the other door (`scripts/backbite_regular.cpp`, mode `trap`).

Usage:
    uv run scripts/backbite_two_doors.py      # checks everything said above, under a minute

Limits: the counts are by plain enumeration (`scripts/backbite.py`). The search that found the
graph says nothing of graphs between 16 and 21 vertices with no cut vertex.
"""
import sys
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from backbite import backbites, groups, hamiltonian_paths  # noqa: E402

SIDE = 11
A, B, P, Q = 0, 1, 9, 10


def side_edges() -> list[tuple[int, int]]:
    five = [e for e in combinations(range(5), 2) if e != (A, B)]
    four = list(combinations(range(5, 9), 2))
    return five + four + [(P, A), (P, 5), (P, 6), (Q, B), (Q, 7), (Q, 8)]


def graph() -> list[list[int]]:
    adj: list[set[int]] = [set() for _ in range(2 * SIDE)]
    edges = side_edges()
    for u, v in edges + [(u + SIDE, v + SIDE) for u, v in edges] + [(P, P + SIDE), (Q, Q + SIDE)]:
        adj[u].add(v)
        adj[v].add(u)
    return [sorted(x) for x in adj]


def connected(adj: list[list[int]], without: int | None = None) -> bool:
    rest = [v for v in range(len(adj)) if v != without]
    seen, todo = {rest[0]}, [rest[0]]
    while todo:
        for w in adj[todo.pop()]:
            if w != without and w not in seen:
                seen.add(w)
                todo.append(w)
    return len(seen) == len(rest)


def main() -> None:
    sys.stdout.reconfigure(encoding="utf-8")  # type: ignore[union-attr]
    adj = graph()
    assert all(len(x) == 4 for x in adj)
    assert connected(adj) and all(connected(adj, v) for v in range(len(adj)))
    print("22 vertices, four neighbours each, connected with any one vertex removed")

    side = [[w for w in adj[v] if w < SIDE] for v in range(SIDE)]
    through = [p for p in hamiltonian_paths(side) if {p[0], p[-1]} == {P, Q}]
    assert not through
    print("a side has no path through all its vertices from one door to the other")

    paths = hamiltonian_paths(adj)

    def door(path: tuple[int, ...], d: int) -> bool:
        return any({u, v} == {d, d + SIDE} for u, v in zip(path, path[1:]))

    by_p = {p for p in paths if door(p, P)}
    by_q = {p for p in paths if door(p, Q)}
    assert not by_p & by_q and by_p | by_q == paths
    assert all(backbites(adj, p) <= by_p for p in by_p)
    assert all(backbites(adj, p) <= by_q for p in by_q)
    sizes = groups(adj, paths)
    print(f"{len(paths)} Hamiltonian paths: {len(by_p)} through one door edge, {len(by_q)} through the other,")
    print(f"no backbite from one family to the other; groups linked by backbites: {sizes}")
    assert sizes == [len(by_p), len(by_q)] == [46656, 46656]


if __name__ == "__main__":
    main()
