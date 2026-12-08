# /// script
# requires-python = ">=3.11"
# ///
"""Count the connected one-octave regions of a note grid (the small case of mo-92966).

A grid of cells (a, b), a and b whole numbers, carries the note `step_a * a + step_b * b` on a
note clock of `n` notes (Hearsight's pads, `MusicSpec/Pads.lean`: +4 up-right and +3 up-left on 12).
The cells that carry the same note as (0, 0) are a subgroup of ℤ² of index `n`; a set of `n`
cells with every note once is a fundamental domain of it: its copies moved by the subgroup
cover the grid with no overlap. The script counts those that are connected, up to translation,
for two meanings of "touching":

- `square`: the four neighbours (±1, 0), (0, ±1), the grid graph the problem is asked on;
- `hex`: those and (1, 1), (−1, −1), the six neighbours of a hexagonal pad (on 12 notes with
  steps 4 and 3 the third direction is the fifth: the Tonnetz).

Method: grow connected sets one cell at a time, keeping only sets whose notes are all
different (every connected set of n cells has a connected subset of n − 1, so none is missed),
each stored moved to the corner. Enumeration, not a proof; nothing here is checked in Lean.

`--swaps` tests the idea of the question's one answer (R. Bacher, MathOverflow 92966, 2012): call
two regions neighbours when, one of them moved, they share all cells but one (a pad of the region
is given up for another pad with the same note). It prints into how many groups the regions fall
when neighbours are joined: 1 means every region is reached from any other, one pad at a time.

`--stats` (hex touching, steps a and a + b forming triads as on the Tonnetz) prints the regions'
widths (the longest shortest path inside one) and how many whole triads each holds: a triad is
three pads touching each other, (a, b), (a + 1, b + 1) and one of (a + 1, b), (a, b + 1).

Usage:
    uv run scripts/tonnetz_regions.py                    # 12 notes, steps 4 and 3
    uv run scripts/tonnetz_regions.py --n 7 --steps 2 1
    uv run scripts/tonnetz_regions.py --show 3           # print a few regions
    uv run scripts/tonnetz_regions.py --swaps --stats
"""

from __future__ import annotations

import argparse
import sys
from collections import Counter, defaultdict, deque

Cell = tuple[int, int]
SQUARE: list[Cell] = [(1, 0), (-1, 0), (0, 1), (0, -1)]
HEX: list[Cell] = SQUARE + [(1, 1), (-1, -1)]


def regions(n: int, step_a: int, step_b: int, touching: list[Cell]) -> list[frozenset[Cell]]:
    """The connected sets of `n` cells with every note of the note clock once, up to translation."""

    def note(cell: Cell) -> int:
        return (step_a * cell[0] + step_b * cell[1]) % n

    level = {frozenset([(0, 0)])}
    for _ in range(n - 1):
        grown = set()
        for cells in level:
            used = {note(cell) for cell in cells}
            for a, b in cells:
                for da, db in touching:
                    new = (a + da, b + db)
                    if new not in cells and note(new) not in used:
                        grown.add(at_corner(cells | {new}))
        level = grown
    return sorted(level, key=sorted)


def at_corner(cells: frozenset[Cell]) -> frozenset[Cell]:
    low_a = min(a for a, _ in cells)
    low_b = min(b for _, b in cells)
    return frozenset((a - low_a, b - low_b) for a, b in cells)


def swap_groups(found: list[frozenset[Cell]]) -> int:
    """The number of groups the regions fall into when two that share all cells but one, up to
    translation, are joined (union-find over the regions with a common part)."""
    by_part: dict[frozenset[Cell], list[int]] = defaultdict(list)
    for index, cells in enumerate(found):
        for cell in cells:
            if len(cells) > 1:
                by_part[at_corner(cells - {cell})].append(index)
    parent = list(range(len(found)))

    def root(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for same in by_part.values():
        for other in same[1:]:
            parent[root(other)] = root(same[0])
    return len({root(x) for x in range(len(found))})


def width(cells: frozenset[Cell], touching: list[Cell]) -> int:
    """The longest shortest path between two cells, walking inside the region."""
    longest = 0
    for start in cells:
        steps = {start: 0}
        queue = deque([start])
        while queue:
            a, b = queue.popleft()
            for da, db in touching:
                new = (a + da, b + db)
                if new in cells and new not in steps:
                    steps[new] = steps[(a, b)] + 1
                    queue.append(new)
        longest = max(longest, max(steps.values()))
    return longest


def whole_triads(cells: frozenset[Cell]) -> int:
    """Triangles of three touching pads inside the region (hex touching)."""
    return sum(
        ((a + 1, b + 1) in cells) * (((a + 1, b) in cells) + ((a, b + 1) in cells))
        for a, b in cells
    )


def drawing(cells: frozenset[Cell], n: int, step_a: int, step_b: int) -> str:
    """The region as rows of note numbers (b grows upwards)."""
    width = len(str(n - 1))
    rows = []
    for b in range(max(b for _, b in cells), -1, -1):
        row = [
            str((step_a * a + step_b * b) % n).rjust(width) if (a, b) in cells else " " * width
            for a in range(max(a for a, _ in cells) + 1)
        ]
        rows.append(" ".join(row).rstrip())
    return "\n".join(rows)


def main() -> None:
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--n", type=int, default=12, help="notes on the note clock")
    parser.add_argument("--steps", type=int, nargs=2, default=[4, 3], metavar=("A", "B"))
    parser.add_argument("--show", type=int, default=0, help="print this many regions of each kind")
    parser.add_argument("--swaps", action="store_true", help="are all regions linked by one-pad swaps")
    parser.add_argument("--stats", action="store_true", help="widths and whole triads (hex)")
    args = parser.parse_args()
    step_a, step_b = args.steps
    for name, touching in (("square", SQUARE), ("hex", HEX)):
        found = regions(args.n, step_a, step_b, touching)
        print(f"{name}: {len(found)} connected regions of {args.n} cells, every note once")
        for cells in found[: args.show]:
            print(drawing(cells, args.n, step_a, step_b), end="\n\n")
        if args.swaps:
            print(f"  one-pad swaps join them into {swap_groups(found)} group(s)")
        if args.stats and name == "hex":
            widths = Counter(width(cells, touching) for cells in found)
            triads = Counter(whole_triads(cells) for cells in found)
            print("  width: regions  ", dict(sorted(widths.items())))
            print("  triads: regions ", dict(sorted(triads.items())))


if __name__ == "__main__":
    main()
