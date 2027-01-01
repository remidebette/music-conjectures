module

public import MusicConjectures.Paths.GroupSquares

/-!
# Lists of squares for the group `ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2`

Written by `scripts/alspach_small_groups.js`; do not edit by hand. The kernel checks each list
(`GroupSquares.lean`).
-/

public section

namespace GroupSquares

open LayerStages

private abbrev add2_2_2_2_2_2 : ℕ → ℕ → ℕ :=
  fun x y => (x / 32 + y / 32) % 2 * 32 + ((fun x y =>
    (x / 16 + y / 16) % 2 * 16 + ((fun x y => (x / 8 + y / 8) % 2 * 8 + ((fun x y => (x / 4 + y /
    4) % 2 * 4 + (addPair 2 2) (x % 4) (y % 4))) (x % 8) (y % 8))) (x % 16) (y % 16))) (x % 32) (y
    % 32)

private def ng2_2_2_2_2_2 : ℕ :=
  0x7ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080

private def auts2_2_2_2_2_2 : List ℕ := []

private def parts2_2_2_2_2_2 : List (List ℕ) := []

/-- **Eight neighbours in `ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2`.** -/
theorem settlesEight_2_2_2_2_2_2 : SettlesEight (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) :=
  settlesEight_of (ng := ng2_2_2_2_2_2) (G := [32, 16, 8, 4, 2, 1])
    (A := auts2_2_2_2_2_2) (B := parts2_2_2_2_2_2)
    ⟨((coding_zmod 2).prod (((coding_zmod 2).prod (((coding_zmod 2).prod (((coding_zmod 2).prod (coding_pair 2 2)))))))), by simp [place], by decide, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checked_of (L := []) (List.forall_mem_nil _)
      (by decide +kernel))

end GroupSquares
