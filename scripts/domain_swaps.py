# /// script
# requires-python = ">=3.11"
# ///
"""Test on small cases that one-cell swaps link all connected fundamental domains (mo-92966).

For a subgroup L of ℤⁿ of finite index, a fundamental domain is a set of cells with one cell in
each class modulo L; it is connected when its cells are linked through cells touching by a side.
The one answer to the question (R. Bacher, MathOverflow 92966, 2012) calls two of them
neighbours when, one of them moved, they share all cells but one, and leaves open whether every
connected fundamental domain is then reached from any other. That would give a way to list them
all: start from one, swap one cell at a time. This script looks for a subgroup where it fails:

- every subgroup of ℤ² up to an index, from its Hermite normal form (rows (d1, 0) and (c, d2),
  0 <= c < d1, index d1 * d2), with cells touching by four sides, and by six (hexagonal pads);
- in ℤ³, the subgroups whose quotient is cyclic: the cells with `s · x = 0` on a note clock of n notes.

It prints how many subgroups were tried and those where the domains fall into several groups.
Enumeration, not a proof. `scripts/tonnetz_regions.py --swaps` does the same for one note grid.

Usage:
    uv run scripts/domain_swaps.py                 # ℤ² up to index 11, ℤ³ up to index 7: minutes
    uv run scripts/domain_swaps.py --plane 8 --space 5
"""

from __future__ import annotations

import argparse
import itertools
import math
import sys
from collections import defaultdict
from collections.abc import Callable

Cell = tuple[int, ...]


def at_corner(cells: frozenset[Cell]) -> frozenset[Cell]:
    low = [min(cell[i] for cell in cells) for i in range(len(next(iter(cells))))]
    return frozenset(tuple(x - l for x, l in zip(cell, low)) for cell in cells)


def domains(index: int, cls: Callable[[Cell], object], touching: list[Cell]) -> list[frozenset[Cell]]:
    """The connected fundamental domains, up to translation: grown one cell at a time, keeping
    sets whose cells are in different classes (`cls` names a cell's class modulo the subgroup)."""
    level = {frozenset([tuple(0 for _ in touching[0])])}
    for _ in range(index - 1):
        grown = set()
        for cells in level:
            used = {cls(cell) for cell in cells}
            for cell in cells:
                for step in touching:
                    new = tuple(x + d for x, d in zip(cell, step))
                    if new not in cells and cls(new) not in used:
                        grown.add(at_corner(cells | {new}))
        level = grown
    return list(level)


def swap_groups(found: list[frozenset[Cell]]) -> int:
    """The number of groups when two domains sharing all cells but one are joined."""
    by_part: dict[frozenset[Cell], list[int]] = defaultdict(list)
    for index, cells in enumerate(found):
        for cell in cells:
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


def main() -> None:
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--plane", type=int, default=11, help="largest index tried in ℤ²")
    parser.add_argument("--space", type=int, default=7, help="largest index tried in ℤ³")
    args = parser.parse_args()

    square: list[Cell] = [(1, 0), (-1, 0), (0, 1), (0, -1)]
    hexagonal = square + [(1, 1), (-1, -1)]
    tried, failed = 0, []
    for index in range(2, args.plane + 1):
        for d2 in (d for d in range(1, index + 1) if index % d == 0):
            d1 = index // d2
            for c in range(d1):
                def cls(x: Cell, d1: int = d1, d2: int = d2, c: int = c) -> object:
                    return (x[1] % d2, (x[0] - (x[1] // d2) * c) % d1)
                for name, touching in (("four sides", square), ("six sides", hexagonal)):
                    found = domains(index, cls, touching)
                    groups = swap_groups(found)
                    tried += 1
                    if groups != 1:
                        failed.append((f"(d1, c, d2) = ({d1}, {c}, {d2})", name, len(found), groups))
    print(f"ℤ²: {tried} cases up to index {args.plane}; several groups in: {failed or 'none'}")

    cube: list[Cell] = [tuple(s * (i == j) for j in range(3)) for i in range(3) for s in (1, -1)]
    tried, failed = 0, []
    for n in range(2, args.space + 1):
        for steps in itertools.product(range(n), repeat=3):
            if math.gcd(*steps, n) != 1:
                continue
            def cls3(x: Cell, steps: Cell = steps, n: int = n) -> object:
                return sum(a * b for a, b in zip(steps, x)) % n
            found = domains(n, cls3, cube)
            groups = swap_groups(found)
            tried += 1
            if groups != 1:
                failed.append((f"steps {steps} on {n}", len(found), groups))
    print(f"ℤ³: {tried} cases up to index {args.space}; several groups in: {failed or 'none'}")


if __name__ == "__main__":
    main()
