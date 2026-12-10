# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy"]
# ///
"""The weighted count of the one-octave regions of a note grid, against the plain count.

A region (connected fundamental domain, `notes/problems/mo-92966.md`) with a spanning tree
chosen inside it is the same thing as a spanning tree of the grid folded by the subgroup: on a
note clock of m notes with steps sa and sb, the circulant graph on ℤ/m with the steps ±sa, ±sb (and
±(sa + sb) for hexagonal pads). So

    spanning trees of the folded graph  =  m · Σ over the regions up to translation of
                                               (spanning trees inside the region)

and the left side has a closed form (Y. Zhang, X. Yong and M. Golin, "The number of spanning
trees in circulant graphs", Discrete Math. 223 (2000), Lemma 1, p. 339, there with roots of
unity and credited to N. Biggs, Algebraic Graph Theory; it rests on Kirchhoff's matrix-tree
theorem, 1847), the steps taken with both signs:

    (1 / m) · Π for k = 1 .. m − 1 of  Σ over the steps ±s of (1 − cos(2π k s / m)).

This script computes, for each note grid: the closed form; the regions by enumeration with the
spanning trees inside each (a determinant); and checks the identity. It prints the plain count
N, the weighted count W (the sum above), and how the trees are spread over the regions.

Enumeration and floating-point determinants rounded to integers: a check, not a proof.

Usage:
    uv run scripts/weighted_count.py --clock 12 --steps 4 3 --spread
    uv run scripts/weighted_count.py --upto 11            # every pair of steps, a summary
    uv run scripts/weighted_count.py --formula 24 7 2     # closed form only (any size)
"""

from __future__ import annotations

import argparse
import math
import sys
from collections import Counter

import numpy as np

Cell = tuple[int, int]
SQUARE = [(1, 0), (-1, 0), (0, 1), (0, -1)]
HEX = SQUARE + [(1, 1), (-1, -1)]


def closed_form(m: int, sa: int, sb: int, dirs: list[Cell]) -> int:
    """Spanning trees of the folded graph, by the product of its nonzero eigenvalues over m."""
    steps = [sa * da + sb * db for da, db in dirs]
    log = 0.0
    for k in range(1, m):
        log += math.log(sum(1 - math.cos(2 * math.pi * k * s / m) for s in steps))
    return round(math.exp(log - math.log(m)))


def folded_trees_by_matrix(m: int, sa: int, sb: int, dirs: list[Cell]) -> int:
    """The same number by the determinant of the Laplacian with one row and column removed."""
    lap = np.zeros((m, m))
    for v in range(m):
        for da, db in dirs:
            w = (v + sa * da + sb * db) % m
            if w != v:
                lap[v, v] += 1
                lap[v, w] -= 1
    return round(np.linalg.det(lap[1:, 1:]))


def regions_at_origin(m: int, sa: int, sb: int, dirs: list[Cell]) -> set[frozenset[Cell]]:
    """The connected sets of m cells with every note once that hold (0, 0): each region up to
    translation appears m times, once for each of its cells put at the origin."""
    note = lambda c: (sa * c[0] + sb * c[1]) % m
    level = {frozenset([(0, 0)])}
    for _ in range(m - 1):
        grown = set()
        for cells in level:
            used = {note(c) for c in cells}
            for a, b in cells:
                for da, db in dirs:
                    w = (a + da, b + db)
                    if w not in cells and note(w) not in used:
                        grown.add(cells | {w})
        level = grown
    return level


def trees_inside(cells: frozenset[Cell], dirs: list[Cell]) -> int:
    order = {c: i for i, c in enumerate(cells)}
    n = len(order)
    lap = np.zeros((n, n))
    for (a, b), i in order.items():
        for da, db in dirs:
            j = order.get((a + da, b + db))
            if j is not None:
                lap[i, i] += 1
                lap[i, j] -= 1
    return round(np.linalg.det(lap[1:, 1:]))


def measure(m: int, sa: int, sb: int, dirs: list[Cell]) -> tuple[int, int, int, Counter[int]]:
    """(N regions up to translation, W their trees in all, trees of the folded graph by the
    closed form, the spread: trees inside -> regions)."""
    found = regions_at_origin(m, sa, sb, dirs)
    spread: Counter[int] = Counter()
    for cells in found:
        spread[trees_inside(cells, dirs)] += 1
    assert all(count % m == 0 for count in spread.values())
    spread = Counter({trees: count // m for trees, count in spread.items()})
    plain = sum(spread.values())
    weighted = sum(trees * count for trees, count in spread.items())
    return plain, weighted, closed_form(m, sa, sb, dirs), spread


def main() -> None:
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--clock", type=int)
    parser.add_argument("--steps", type=int, nargs=2, metavar=("A", "B"))
    parser.add_argument("--upto", type=int, help="every note clock from 3 to this, every pair of steps")
    parser.add_argument("--spread", action="store_true", help="print trees inside -> regions")
    parser.add_argument("--formula", type=int, nargs=3, metavar=("M", "A", "B"),
                        help="closed form only")
    args = parser.parse_args()

    if args.formula:
        m, sa, sb = args.formula
        for name, dirs in (("square", SQUARE), ("hex", HEX)):
            total = closed_form(m, sa, sb, dirs)
            print(f"{m} notes, steps ({sa}, {sb}), {name}: folded graph {total} trees, "
                  f"weighted count {total / m:.0f}")
        return

    if args.clock:
        cases = [(args.clock, *args.steps)]
    else:
        cases = [(m, sa, sb) for m in range(3, args.upto + 1)
                 for sa in range(1, m) for sb in range(sa, m) if math.gcd(sa, sb, m) == 1]
    wrong = 0
    summary: dict[tuple[int, str], list[tuple[int, int]]] = {}
    for m, sa, sb in cases:
        for name, dirs in (("square", SQUARE), ("hex", HEX)):
            plain, weighted, formula, spread = measure(m, sa, sb, dirs)
            by_matrix = folded_trees_by_matrix(m, sa, sb, dirs)
            ok = formula == by_matrix == m * weighted
            wrong += not ok
            summary.setdefault((m, name), []).append((plain, weighted))
            if args.clock or not ok:
                print(f"{m} notes, steps ({sa}, {sb}), {name}: N = {plain} regions, "
                      f"W = {weighted} trees in all, folded graph {formula} = {m} · W: "
                      f"{'yes' if ok else 'NO'}; mean {weighted / plain:.2f} per region, "
                      f"from {min(spread)} to {max(spread)}")
            if args.spread:
                print("  trees inside: regions  " +
                      ", ".join(f"{t}: {c}" for t, c in sorted(spread.items())))
    if not args.clock:
        print(f"{2 * len(cases)} cases, identity wrong in {wrong}")
        print("notes pattern   N from..to      W from..to     N^(1/m) max  W^(1/m) max")
        for (m, name), rows in sorted(summary.items()):
            ns = [r[0] for r in rows]
            ws = [r[1] for r in rows]
            print(f"{m:5d} {name:7s} {min(ns):6d}..{max(ns):<8d} {min(ws):8d}..{max(ws):<10d}"
                  f" {max(ns) ** (1 / m):8.3f} {max(ws) ** (1 / m):11.3f}")


if __name__ == "__main__":
    main()
