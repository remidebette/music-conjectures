# /// script
# requires-python = ">=3.10"
# ///
"""Starts and blocks for four steps equal to their own opposite (MusicConjectures/Paths/FourOwnOpposites.lean).

Six neighbours s, -s, a, b, c, d, with 2 a = 2 b = 2 c = 2 d = 0. The four reach a layer of 8 or 16 places, and s
climbs one layer. A place is a sum of basis elements, as a binary number. Three kinds of layer, up to the names:
a, b, c, d are 1, 2, 4, 7 (their sum is 0), or 1, 2, 4, 3 (a + b = d), or 1, 2, 4, 8. One permutation of a layer
goes round the cycles of a and b, another round those of c and d. n layers up is the first layer moved by some
place, the closing: each kind has a piece for each closing and each parity of n.

`python scripts/alspach_four_turns.py --search` looks for the pieces (alspach_small_turns.py, a few minutes) and
writes scripts/alspach_four_turns.json; `--lean` writes MusicConjectures/Paths/FourOwnStocks1.lean and the next
ones from that file.

Computation; Lean checks each piece.
"""
import json
import sys
from multiprocessing import Pool
from pathlib import Path

from alspach_small_turns import build, find, turn

DATA = Path(__file__).with_suffix(".json")
LEAN = Path(__file__).parents[1] / "MusicConjectures" / "Paths"
KINDS = {"sum": (8, (1, 2, 4, 7), 3, 4), "pair": (8, (1, 2, 4, 3), 3, 6), "free": (16, (1, 2, 4, 8), 3, 12)}


def layer(kind: str, closing: int) -> tuple:
    """The three steps, those that climb, the closing. The last two numbers of a kind say where each round adds
    its first step: where an even number of these places occur in p."""
    size, (a, b, c, d), one, two = KINDS[kind]
    go = lambda mask, x, y: [p ^ (y if (p & mask).bit_count() % 2 else x) for p in range(size)]
    return [list(range(size)), go(one, a, b), go(two, c, d)], (1, 0, 0), [p ^ closing for p in range(size)]


def job(x: tuple) -> dict | None:
    kind, closing, odd = x
    sizes = (3,) if odd else (2,) if closing else (4,)
    for seed in range(5):
        if found := find(layer(kind, closing), sizes, 120, seed):
            return {"kind": kind, "closing": closing, **found}
    return None


HEAD = '''module

public import MusicConjectures.Paths.FourOwnSteps

/-!
# Starts and blocks for four steps equal to their own opposite

Written by `scripts/alspach_four_turns.py --lean` from `scripts/alspach_four_turns.json`; do not
edit by hand. The kernel checks each one, and `FourOwnOpposites.lean` uses them.
-/

@[expose] public section

namespace TurnBlocks.Four

'''


def main() -> None:
    if sys.argv[1] == "--search":
        build()
        jobs = [(k, c, odd) for k, (size, *_) in KINDS.items() for c in range(size) for odd in (0, 1)]
        with Pool(4) as pool:
            out = pool.map(job, jobs, chunksize=1)
        print([j for j, x in zip(jobs, out) if not x] or f"all {len(out)} found")
        DATA.write_text(json.dumps([x for x in out if x]))
        return
    parts = {i: [] for i in range(1, 6)}
    for x in json.loads(DATA.read_text()):
        kind, c = x["kind"], x["closing"]
        size = KINDS[kind][0]
        name = f"{kind}{c}{'odd' if x['n'] % 2 else 'even'}"
        bits = ", ".join(str(c >> i & 1) for i in range(size.bit_length() - 1))
        text = turn(name, f"The closing `({bits})`, {x['n']} layers.", layer(kind, c), x)
        text += (f"\ntheorem {name}_good : {name}.Good (twoRounds {kind}One {kind}Two) climbFirst\n"
                 f"    (Equiv.addRight ({bits})) 0 {kind}Rank := by\n  decide +kernel\n")
        parts[1 if size == 8 else 2 + c // 4].append(text)
    for i, part in parts.items():
        LEAN.joinpath(f"FourOwnStocks{i}.lean").write_text(HEAD + "\n".join(part) + "\nend TurnBlocks.Four\n")


if __name__ == "__main__":
    main()
