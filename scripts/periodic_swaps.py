# /// script
# requires-python = ">=3.11"
# ///
"""Test the general swap claim on small periodic graphs of the plane (beyond mo-92966).

The general claim (`notes/drafts/periodic-swaps.lean`): a group acts freely on a graph with
finitely many orbits of vertices; a connected fundamental domain is a set of vertices in one
piece with exactly one vertex in each orbit; two of them are neighbours when they differ in
exactly one vertex; then every connected fundamental domain is reached from any other, up to
the group. For any graph this is false (a comb, `MusicConjectures.Periodic.not_general`); the
draft keeps it for Cayley graphs, and every pattern below is one.

Here the graph is a pattern of cells of the plane: a vertex is (a, b, t), t a kind of cell at
the place (a, b); the group is the subgroup of ℤ² of the places with the note of (0, 0), the note
of (a, b) being `sa * a + sb * b` on a note clock of m notes, acting by translation. Patterns:

- `square`: one cell per place, touching by four sides (the grid of mo-92966);
- `hex`: touching also along (1, 1) and (−1, −1) (hexagonal pads; with steps 4, 3 the Tonnetz);
- `king`: the eight neighbours of a chess king;
- `triangle`: two triangles per place, (a, b), (a+1, b), (a+1, b+1) and (a, b), (a, b+1),
  (a+1, b+1), touching by a side: on the Tonnetz the triads, joined by P, L and R, 2m orbits.

Two readings are tested. Domains are listed up to the group: those that hold the vertex
(0, 0, 0), one copy of each. Two are joined when a swap leads from one to a copy of the other,
and the translation of that copy is remembered (a weighted union-find).

- **Up to the group** (the claim): the domains form one group. A chain may then also move a
  whole domain by an element of the group.
- **Swaps alone** (stronger): moreover the translations met round the loops generate the whole
  subgroup, so a domain is linked to each of its own copies. This one is **false**: with steps
  (0, 1) on the square grid the note depends on the row only, a domain is a column of m cells,
  and no swap leaves the column, while the copy one column further is another domain.

Enumeration, not a proof.

Usage:
    uv run scripts/periodic_swaps.py                  # note clocks up to 7, every pair of steps
    uv run scripts/periodic_swaps.py --clock 12 --steps 4 3 --patterns square hex
    uv run scripts/periodic_swaps.py --max-domains 3000000
"""

from __future__ import annotations

import argparse
import math
import sys
from collections.abc import Callable

Vertex = tuple[int, int, int]


def flat(dirs: list[tuple[int, int]]) -> Callable[[Vertex], list[Vertex]]:
    return lambda v: [(v[0] + da, v[1] + db, 0) for da, db in dirs]


def triangle(v: Vertex) -> list[Vertex]:
    a, b, t = v
    if t == 0:
        return [(a, b, 1), (a, b - 1, 1), (a + 1, b, 1)]
    return [(a, b, 0), (a, b + 1, 0), (a - 1, b, 0)]


SQUARE = [(1, 0), (-1, 0), (0, 1), (0, -1)]
PATTERNS: dict[str, tuple[Callable[[Vertex], list[Vertex]], int]] = {
    "square": (flat(SQUARE), 1),
    "hex": (flat(SQUARE + [(1, 1), (-1, -1)]), 1),
    "king": (flat(SQUARE + [(1, 1), (-1, -1), (1, -1), (-1, 1)]), 1),
    "triangle": (triangle, 2),
}


def connected(cells: frozenset[Vertex], near: Callable[[Vertex], list[Vertex]]) -> bool:
    start = next(iter(cells))
    seen = {start}
    stack = [start]
    while stack:
        for w in near(stack.pop()):
            if w in cells and w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == len(cells)


def lattice_index(vectors: set[tuple[int, int]]) -> int:
    """The index in ℤ² of the subgroup the vectors generate: the greatest common divisor of the
    determinants of its pairs (0 when the subgroup is not of finite index)."""
    listed = sorted(vectors)
    index = 0
    for i, (a, b) in enumerate(listed):
        for c, d in listed[i + 1:]:
            index = math.gcd(index, a * d - b * c)
    return index


def check(m: int, sa: int, sb: int, pattern: str, limit: int) -> tuple[int, int, int] | None:
    """(domains holding the origin vertex, groups, index of the loops' translations), or None
    when there are more domains than `limit`."""
    near, kinds = PATTERNS[pattern]
    orbit = lambda v: ((sa * v[0] + sb * v[1]) % m, v[2])
    origin = (0, 0, 0)
    level = {frozenset([origin])}
    for _ in range(m * kinds - 1):
        grown = set()
        for cells in level:
            used = {orbit(v) for v in cells}
            for v in cells:
                for w in near(v):
                    if w not in cells and orbit(w) not in used:
                        grown.add(cells | {w})
        level = grown
        if len(level) > limit:
            return None
    domains = {cells: i for i, cells in enumerate(level)}
    parent = list(range(len(domains)))
    shift = [(0, 0)] * len(domains)            # translation from a domain to its root

    def find(x: int) -> tuple[int, tuple[int, int]]:
        path = []
        while parent[x] != x:
            path.append(x)
            x = parent[x]
        total = (0, 0)
        for y in reversed(path):
            total = (total[0] + shift[y][0], total[1] + shift[y][1])
            parent[y], shift[y] = x, total
        return x, (shift[path[0]] if path else (0, 0))

    loops: set[tuple[int, int]] = set()
    for cells, i in domains.items():
        for x in cells:
            rest = cells - {x}
            seen: set[Vertex] = set()
            for v in rest:
                for w in near(v):
                    if w in cells or w in seen or orbit(w) != orbit(x):
                        continue
                    seen.add(w)
                    swapped = rest | {w}
                    if not connected(swapped, near):
                        continue
                    move = (w[0] - x[0], w[1] - x[1]) if x == origin else (0, 0)
                    if move != (0, 0):
                        swapped = frozenset((a - move[0], b - move[1], t) for a, b, t in swapped)
                    j = domains[swapped]
                    (ri, si), (rj, sj) = find(i), find(j)
                    # walking i -> j adds `move`; compare with the translations already known
                    gap = (si[0] + move[0] - sj[0], si[1] + move[1] - sj[1])
                    if ri == rj:
                        if gap != (0, 0):
                            loops.add(gap)
                    else:
                        parent[rj], shift[rj] = ri, gap
    groups = len({find(i)[0] for i in range(len(domains))})
    return len(domains), groups, lattice_index(loops)


def main() -> None:
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--clock", type=int, help="one note clock size (default: 2 to --upto)")
    parser.add_argument("--upto", type=int, default=7)
    parser.add_argument("--steps", type=int, nargs=2, metavar=("A", "B"), help="one pair of steps")
    parser.add_argument("--patterns", nargs="+", choices=sorted(PATTERNS), default=sorted(PATTERNS))
    parser.add_argument("--max-domains", type=int, default=400_000)
    args = parser.parse_args()

    tried, skipped = 0, 0
    failed: list[tuple[int, int, int, str]] = []
    alone: list[tuple[int, int, int, str]] = []
    for m in [args.clock] if args.clock else range(2, args.upto + 1):
        pairs = [tuple(args.steps)] if args.steps else [
            (sa, sb) for sa in range(m) for sb in range(m) if math.gcd(sa, sb, m) == 1
        ]
        for sa, sb in pairs:
            for pattern in args.patterns:
                found = check(m, sa, sb, pattern, args.max_domains)
                if found is None:
                    skipped += 1
                    continue
                tried += 1
                count, groups, index = found
                if args.clock:
                    print(f"{m} notes, steps ({sa}, {sb}), {pattern}: {count} domains, "
                          f"{groups} group(s), loops of index {index} (the subgroup's: {m})")
                if groups != 1:
                    failed.append((m, sa, sb, pattern))
                if index != m:
                    alone.append((m, sa, sb, pattern))
    print(f"{tried} cases tried, {skipped} skipped (too many domains)")
    print(f"up to the group, several groups in: {failed or 'none'}")
    print(f"swaps alone do not reach every copy in: {alone or 'none'}")


if __name__ == "__main__":
    main()
