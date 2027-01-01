module

public import MusicConjectures.Paths.GroupSquares

/-!
# Lists of squares for the group `ZMod 2 × ZMod 4`

Written by `scripts/alspach_small_groups.js`; do not edit by hand. The kernel checks each list
(`GroupSquares.lean`).
-/

public section

namespace GroupSquares

open LayerStages

private abbrev add2_4 : ℕ → ℕ → ℕ :=
  addPair 2 4

private def ng2_4 : ℕ :=
  0xa183840208180

private def auts2_4 : List ℕ := [0xe182840608080, 0xa183840208180, 0x6180840e08280,
  0x2181840a08380, 0xa103860608080, 0xe102860208180, 0x2101860e08280, 0x6100860a08380]

private def parts2_4 : List (List ℕ) := [[0, 2, 4, 6], [0, 1, 2, 3], [0, 2, 5, 7]]

/-- **Eight neighbours in `ZMod 2 × ZMod 4`.** -/
theorem settlesEight_2_4 : SettlesEight (ZMod 2 × ZMod 4) :=
  settlesEight_of (ng := ng2_4) (G := [4, 1])
    (A := auts2_4) (B := parts2_4)
    ⟨coding_pair 2 4, by simp [place], by decide, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checked_of (L := []) (List.forall_mem_nil _)
      (by decide +kernel))

end GroupSquares
