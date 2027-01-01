module

public import MusicConjectures.Paths.GroupSquares

/-!
# Lists of squares for the group `ZMod 2 × ZMod 2 × ZMod 3`

Written by `scripts/alspach_small_groups.js`; do not edit by hand. The kernel checks each list
(`GroupSquares.lean`).
-/

public section

namespace GroupSquares

open LayerStages

private abbrev add2_2_3 : ℕ → ℕ → ℕ :=
  fun x y => (x / 6 + y / 6) % 2 * 6 + (addPair 2 3) (x % 6)
    (y % 6)

private def ng2_2_3 : ℕ :=
  0x142c48710182050604100

private def auts2_2_3 : List ℕ := [0x16284880e182840608080, 0x1628485080c4070c08080,
  0x142c4840a0c3880c04100, 0x142c48710182050604100, 0x101c305080c58a1208080,
  0xa101880e1858a1208080, 0x101c30b14242840608080, 0x814187101850b1204100, 0xe2030a16242050604100,
  0xe203040a0c50b1204100, 0xa1018b14244070c08080, 0x81418a16243880c04100]

private def parts2_2_3 : List (List ℕ) := [[0, 1, 2, 6, 7, 8], [0, 1, 2, 3, 4, 5], [0, 1, 2, 9, 10,
  11], [0, 3, 6, 9]]

private def l2_2_3_10_0 : List ℕ := [0x1406d1300f0476640b]

private theorem c2_2_3_10 : Checked 12 add2_2_3 ng2_2_3 auts2_2_3 parts2_2_3 10 :=
  ⟨l2_2_3_10_0, by decide +kernel⟩

/-- **Eight neighbours in `ZMod 2 × ZMod 2 × ZMod 3`.** -/
theorem settlesEight_2_2_3 : SettlesEight (ZMod 2 × ZMod 2 × ZMod 3) :=
  settlesEight_of (ng := ng2_2_3) (G := [6, 3, 1])
    (A := auts2_2_3) (B := parts2_2_3)
    ⟨((coding_zmod 2).prod (coding_pair 2 3)), by simp [place], by decide, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checked_of (L := [10]) (List.forall_mem_cons.2 ⟨c2_2_3_10, (List.forall_mem_nil _)⟩)
      (by decide +kernel))

end GroupSquares
