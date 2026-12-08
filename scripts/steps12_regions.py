# /// script
# requires-python = ">=3.11"
# ///
"""The regions of the note grid with steps 1 and 2 (square pads): checks for the count.

The note of the cell (a, b) is a + 2b on a note clock of m notes. The proof in
`notes/problems/mo-92966.md` ("Steps 1 and 2: the count is tribonacci") says:

- give each cell the whole number f = a + 2b. A region whose values are m numbers in a row is
  a **run**; the runs number I(m), with I(1) = I(2) = 1, I(3) = 3 and
  I(m) = I(m − 1) + I(m − 2) + I(m − 3);
- any other region is a run of m − 2k notes with a column of k cells under its lowest cell and
  a column of k cells over its highest, so its values spread over m + 2k numbers;
- hence N(m) = I(m) + I(m − 2) + I(m − 4) + ...

This script enumerates the regions and checks each of these on them: the spread of the values,
the count of each spread against I, the shape (columns under and over a run), and the total.

Enumeration, not a proof.

Usage:
    uv run scripts/steps12_regions.py --upto 13
"""

from __future__ import annotations

import argparse
import sys
from collections import Counter

Cell = tuple[int, int]
SQUARE = [(1, 0), (-1, 0), (0, 1), (0, -1)]


def regions(m: int) -> set[frozenset[Cell]]:
    """The regions up to translation, each with its least cell at (0, 0)."""
    note = lambda c: (c[0] + 2 * c[1]) % m
    level = {frozenset([(0, 0)])}
    for _ in range(m - 1):
        grown = set()
        for cells in level:
            used = {note(c) for c in cells}
            for x, y in cells:
                for dx, dy in SQUARE:
                    w = (x + dx, y + dy)
                    if w not in cells and note(w) not in used:
                        grown.add(cells | {w})
        level = grown
    out = set()
    for cells in level:
        mx, my = min(cells)
        out.add(frozenset((x - mx, y - my) for x, y in cells))
    return out


def columns_round_a_run(cells: frozenset[Cell], m: int, k: int) -> bool:
    """Is the region a run of m − 2k values with k cells in a column under its lowest cell and
    k over its highest?"""
    by_value = {x + 2 * y: (x, y) for x, y in cells}
    low = min(by_value)
    wanted = ([low + 2 * j for j in range(k)] + list(range(low + 2 * k, low + m))
              + [low + m + 1 + 2 * j for j in range(k)])
    if sorted(by_value) != wanted:
        return False
    x, y = by_value[low + 2 * k]
    under = all(by_value[low + 2 * j] == (x, y - (k - j)) for j in range(k))
    x, y = by_value[low + m - 1]
    over = all(by_value[low + m + 1 + 2 * j] == (x, y + 1 + j) for j in range(k))
    return under and over


def main() -> None:
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--upto", type=int, default=12)
    args = parser.parse_args()
    runs = {1: 1, 2: 1, 3: 3}
    for m in range(4, args.upto + 1):
        runs[m] = runs[m - 1] + runs[m - 2] + runs[m - 3]
    wrong = 0
    for m in range(2, args.upto + 1):
        found = regions(m)
        spread: Counter[int] = Counter()
        shaped = True
        for cells in found:
            values = [x + 2 * y for x, y in cells]
            extra = max(values) - min(values) + 1 - m
            spread[extra] += 1
            shaped &= extra % 2 == 0 and columns_round_a_run(cells, m, extra // 2)
        predicted = {2 * k: runs[m - 2 * k] for k in range((m + 1) // 2)}
        ok = shaped and dict(spread) == predicted and len(found) == sum(predicted.values())
        wrong += not ok
        print(f"{m:2d} notes: {len(found)} regions, runs {spread[0]} (I = {runs[m]}), "
              f"by extra spread {dict(sorted(spread.items()))}: {'as proved' if ok else 'NOT'}")
    print(f"note clocks 2 to {args.upto}: {wrong} disagree")


if __name__ == "__main__":
    main()
