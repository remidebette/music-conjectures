# /// script
# requires-python = ">=3.10"
# ///
"""Three tours on a finite quotient that close at different heights, for three steps s, r, t.

A choice of steps is the lattice L of its relations, as in alspach_lattices.py. A pattern is three closed walks
that share out the edges of the group of a larger lattice M. The walk c closes with a sum of steps v(c) in M. When
each v(c) generates M modulo L, there are three Hamilton cycles (MusicConjectures/Paths/WalkSheet.lean). The
patterns of alspach_lattices.py ask for the same v for the three walks.

1. `python scripts/alspach_walk_patterns.py --search 161 240 72`: patterns for the choices in groups of 161 to 240
   elements that alspach_lattices.py leaves, on quotients of 72 classes at most, added to
   scripts/alspach_walk_patterns.json.
2. `... --lean`: writes MusicConjectures/Paths/WalkSheets1.lean and 2 from that file (see COVERED). These files and
   WalkSheet.lean are no longer in the repository: the theorem for six neighbours in every group covers them.

Computation; Lean checks each pattern.
"""
import json
import sys
from functools import partial
from itertools import permutations, product
from pathlib import Path

from alspach_own_patterns import (Lattice, add, close, generates, greedy, hermite, least, places, search, size,
                                  tables, tup, wrap)
from alspach_small_turns import build

DATA = Path(__file__).with_suffix(".json")
LEAN = Path(__file__).parents[1] / "MusicConjectures" / "Paths"
PARTS = 3  # modules, so that each kernel check stays small
MOVES = tuple(tuple(w * (i == j) for i in range(3)) for j in range(3) for w in (1, -1))


def forms(h: tuple) -> list[Lattice]:
    """The lattice (a, b, c, d, e, f) of alspach_lattices.py, under the names and the signs of the steps."""
    rows = [(h[0], h[1], h[2]), (0, h[3], h[4]), (0, 0, h[5])]
    return sorted({hermite([[s[i] * r[p[i]] for i in range(3)] for r in rows])
                   for p in permutations(range(3)) for s in product((1, -1), repeat=3)})


def walks(m: Lattice, seed: int) -> dict | None:
    spots = places(m)
    at = {p: i for i, p in enumerate(spots)}
    go = [[at[add(m, p, MOVES[2 * j])] for p in spots] for j in range(3)]
    return close(m, go, [[(2 * j, 2 * j + 1)] * len(spots) for j in range(3)], MOVES, seed)


def above(h: tuple, patterns: list[dict]) -> bool:
    """Some pattern serves the choice."""
    options = forms(h)
    sizes = {size(options[0]) // size(p["m"]) for p in patterns if size(options[0]) % size(p["m"]) == 0}
    if not sizes:
        return False
    for p in patterns:
        m = tuple(map(tuple, p["m"]))
        for x in options:
            if not any(any(least(m, r)) for r in x) and all(generates(m, x, v) for v in p["v"]):
                return True
    return False


def lean(p: dict, name: str) -> str:
    sizes, step, following, times = tables(p, MOVES)
    heights = "![" + ", ".join("!" + str(list(v)) for v in p["v"]) + "]"
    return (f"/-- {len(times[0])} classes. -/\ndef {name} : Sheet where\n"
            f"  k := {sizes[0] - 1}\n  m := {sizes[1] - 1}\n  n := {sizes[2] - 1}\n"
            f"  e := ![{', '.join(map(tup, step))}]\n  v := 0\n"
            f"  next :=\n{wrap('!' + str(following))}\n  pos :=\n{wrap('!' + str(times))}\n\n"
            f"theorem {name}_each :\n    {name}.Each {heights} := by\n  decide +kernel\n")


HEAD = '''module

public import MusicConjectures.Paths.WalkSheet

/-!
# Sheets for `WalkSheet.lean`

Written by `scripts/alspach_walk_patterns.py --lean` from
`scripts/alspach_walk_patterns.json`; do not edit by hand. The kernel checks each sheet.
-/

@[expose] public section

namespace LiftedTours.Sheet

'''


# files not written: LiftedIndexFive.lean settles every group that their sheets serve
COVERED = {3}


def main() -> None:
    found = json.loads(DATA.read_text()) if DATA.exists() else []
    if sys.argv[1] == "--lean":
        found.sort(key=lambda p: (size(p["m"]), p["m"], p["v"]))
        cost, parts = [size(p["m"]) ** 2 for p in found], [[] for _ in range(PARTS)]
        for i, p in enumerate(found):
            parts[(sum(cost[:i]) + cost[i] // 2) * PARTS // sum(cost)].append(lean(p, f"walk{i + 1}"))
        for i, part in enumerate(parts):
            if i + 1 in COVERED:
                continue
            LEAN.joinpath(f"WalkSheets{i + 1}.lean").write_text(
                HEAD + "\n".join(part) + "\nend LiftedTours.Sheet\n")
        print(len(found), "sheets")
        return
    from multiprocessing import Pool

    from alspach_lattices import BLOCKS, DATA as SHEETS, sort

    build()
    lo, hi, most = map(int, sys.argv[2:5])
    sheets, stocks = json.loads(SHEETS.read_text()), json.loads(BLOCKS.read_text())
    with Pool(6) as pool:
        left = [h for _, some in pool.imap_unordered(sort, [(n, sheets, stocks, found) for n in range(hi, lo - 1, -1)])
                for h in some]
        rest = {i: forms(h) for i, h in enumerate(sorted(left))}
        greedy(pool, rest, found, most, MOVES, partial(search, walks=walks), DATA)


if __name__ == "__main__":
    main()
