# /// script
# requires-python = ">=3.10"
# ///
"""Six neighbours, two layers of 6 to 18 places: a step a of index 2 with c among its multiples.

The group is Z_2 x Z_2r, r from 3 to 9, with a = (0, 1), b = (1, l) and c = (0, 2 k). Up to the signs of b
and c, and to the choice of the element (1, 0), l is from 1 to r / 2 and 2 k is below r. The three steps b, c
and 2 a do not all lie in a smaller group when gcd(k, l, r) = 1.

`python scripts/alspach_two_layers.py` looks for three tours of each group, by the search of
alspach_lattices.py, and writes MusicConjectures/Paths/TwoLayerSheets.lean (about two minutes).

Computation; Lean checks each sheet.
"""
import sys
from math import gcd
from multiprocessing import Pool

from alspach_lattices import LEAN, Quotient, reduced, search, sheet_lean

HEAD = '''module

public import MusicConjectures.Paths.QuotientPattern

/-!
# Two layers of 6 to 18 places

Written by `scripts/alspach_two_layers.py`; do not edit by hand. Three tours of
`ZMod 2 × ZMod (2 r)`, `r` from 3 to 9, for the steps `(0, 1)`, `(1, l)` and `(0, 2 k)`. The kernel
checks each sheet. `IndexTwoBeside.lean` uses them.
-/

@[expose] public section

namespace LiftedTours.Sheet

'''


def find(choice: tuple[int, int, int]) -> tuple[tuple[int, int, int], dict]:
    r, l, k = choice
    h = reduced([[2 * r, 0, 0], [-2 * l, 2, 0], [-2 * k, 0, 1]])
    assert Quotient(h).size == 4 * r
    for seed in range(1, 100):
        if sheet := search((h, 20.0, seed))[1]:
            return choice, sheet
    raise AssertionError(choice)


def main() -> None:
    choices = [(r, l, k) for r in range(3, 10) for l in range(1, r // 2 + 1) for k in range(1, (r + 1) // 2)
               if gcd(gcd(k, l), r) == 1]
    with Pool() as pool:
        found = dict(pool.imap_unordered(find, choices))
    text = [HEAD]
    for i, (r, l, k) in enumerate(choices):
        place = (1, 2, 2 * r), [(0, 0, 1), (0, 1, l), (0, 0, 2 * k)]
        text.append(sheet_lean(f"pair{i + 1}", found[r, l, k], place).split("\ntheorem")[0] + "\n")
    names = ", ".join(f"pair{i + 1}" for i in range(len(choices)))
    lines, line = [], "  ["
    for word in names.split(" "):
        if len(line) + len(word) > 98:
            lines.append(line.rstrip())
            line = "   "
        line += word + " "
    lines.append(line.rstrip() + "]")
    text.append("/-- All of them. -/\ndef pairs : List Sheet :=\n" + "\n".join(lines) + "\n\n")
    text.append("theorem pairs_good : ∀ T ∈ pairs, T.Good := by decide +kernel\n\n")
    text.append('''/-- The steps of the sheet are `(0, 1)`, `(1, l)` and `(0, 2 k)` in `ZMod 2 × ZMod (2 r)`. -/
def Has (r l k : ℕ) (T : Sheet) : Prop :=
  T.k = 0 ∧ T.m = 1 ∧ T.n = 2 * r - 1 ∧ T.e = ![(0, 0, 1), (0, 1, l), (0, 0, 2 * k)]

instance (r l k : ℕ) (T : Sheet) : Decidable (T.Has r l k) := by unfold Has; infer_instance

/-- The choices of the steps, up to signs. -/
def Ask (r l k : ℕ) : Prop :=
  3 ≤ r ∧ 1 ≤ l ∧ 2 * l ≤ r ∧ 1 ≤ k ∧ 2 * k < r ∧ Nat.gcd (Nat.gcd k l) r = 1

instance (r l k : ℕ) : Decidable (Ask r l k) := by unfold Ask; infer_instance

/-- There is a sheet for each choice of the steps. -/
theorem exists_pair : ∀ r < 10, ∀ l < 10, ∀ k < 10, Ask r l k → ∃ T ∈ pairs, T.Has r l k := by
  decide +kernel

end LiftedTours.Sheet
''')
    LEAN.joinpath("TwoLayerSheets.lean").write_text("".join(text), encoding="utf8")
    print(len(choices), "sheets", file=sys.stderr)


if __name__ == "__main__":
    main()
