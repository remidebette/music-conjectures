# /// script
# requires-python = ">=3.10"
# ///
"""Three tours for six steps equal to their own opposite (MusicConjectures/Paths/SixOwnOpposites.lean).

The group has 2^k elements, k from 3 to 6. Choose k of the six steps that generate it: they are 1, 2, 4, ... and
the others are sums of these, as binary numbers; the sum is the exclusive or. This script takes every set of
6 - k others, looks for three tours that share out the edges (alspach_exchange.c) and writes
MusicConjectures/Paths/SixOwnStocks.lean.

`python scripts/alspach_six_own.py` (about a minute). Computation; Lean checks each piece.
"""
import random
from itertools import combinations
from pathlib import Path

from alspach_small_turns import build, colour

LEAN = Path(__file__).parents[1] / "MusicConjectures" / "Paths" / "SixOwnStocks.lean"


def piece(k: int, steps: list[int], rng: random.Random) -> tuple[list[int], list[list[int]]]:
    """For each step its colours, as a number in base 4 with a digit for each place, and for each colour a tour."""
    size, perm = 2 ** k, []
    for x, y in zip(steps[::2], steps[1::2]):
        mask = next(m for m in range(size) if (m & x).bit_count() % 2 and (m & y).bit_count() % 2)
        perm.append([p ^ (y if (p & mask).bit_count() % 2 else x) for p in range(size)])
    while not (col := colour(perm, (0, 0, 0), size, 2, rng.getrandbits(32))):
        pass
    at = {}
    for i in range(3):
        for p in range(size):
            j = steps.index(p ^ perm[i][p])
            at[p, j] = at[perm[i][p], j] = col[i][p]
    tours = []
    for c in range(3):
        p, last, tour = 0, None, []
        while len(tour) < size - 1:
            last = next(j for j in range(6) if at[p, j] == c and j != last)
            tour.append(last)
            p ^= steps[last]
        tours.append(tour)
    return [sum(at[p, j] << (2 * p) for p in range(size)) for j in range(6)], tours


def wrap(text: str, first: str, rest: str) -> str:
    lines, line = [], first
    for part in text.split(" "):
        if len(line) + len(part) > 98:
            lines.append(line.rstrip())
            line = rest
        line += part + " "
    return "\n".join([*lines, line.rstrip()])


def main() -> None:
    build()
    rng = random.Random(1)
    out = ['''module

public import MusicConjectures.Paths.SixOwnSteps

/-!
# Three tours for six steps equal to their own opposite

Written by `scripts/alspach_six_own.py`; do not edit by hand. The kernel checks each piece, and
`SixOwnOpposites.lean` uses them.
-/

@[expose] public section

namespace SixOwn
''']
    for k in range(3, 7):
        basis = [1 << i for i in range(k)]
        rest = [x for x in range(1, 2 ** k) if x not in basis]
        found = []
        for more in combinations(rest, 6 - k):
            steps = basis + list(more)
            colours, tours = piece(k, steps, rng)
            found.append(wrap(f"⟨{steps}, {colours}, {tours}⟩", "  ", "    "))
        out.append(f"/-- The pieces for {2 ** k} elements. -/\ndef pieces{k} : List Piece := [\n" + ",\n".join(found)
                   + f"]\n\ntheorem pieces{k}_ok : ∀ T ∈ pieces{k}, T.Ok {k} := by\n  decide +kernel\n")
        print(k, len(found), "pieces", flush=True)
    LEAN.write_text("\n".join(out) + "\nend SixOwn\n")


if __name__ == "__main__":
    main()
