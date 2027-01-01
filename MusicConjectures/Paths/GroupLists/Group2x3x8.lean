module

public import MusicConjectures.Paths.GroupLists.Group2x3x8P1
public import MusicConjectures.Paths.GroupLists.Group2x3x8P2
public import MusicConjectures.Paths.GroupLists.Group2x3x8P3

/-!
# Eight neighbours in the group `ZMod 2 × ZMod 3 × ZMod 8`

Written by `scripts/alspach_small_groups.js`; do not edit by hand. The kernel checks each list
(`GroupSquares.lean`).
-/

public section

namespace GroupSquares

open LayerStages

/-- **Eight neighbours in `ZMod 2 × ZMod 3 × ZMod 8`.** -/
theorem settlesEight_2_3_8 : SettlesEight (ZMod 2 × ZMod 3 × ZMod 8) :=
  settlesEight_of (ng := ng2_3_8) (G := [24, 8, 1])
    (A := auts2_3_8) (B := parts2_3_8)
    ⟨((coding_zmod 2).prod (coding_pair 3 8)), by simp [place], by decide, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checked_of (L := [25, 26, 27, 32, 33, 34, 35, 36, 37, 38]) (List.forall_mem_cons.2 ⟨c2_3_8_25,
      (List.forall_mem_cons.2 ⟨c2_3_8_26, (List.forall_mem_cons.2 ⟨c2_3_8_27,
      (List.forall_mem_cons.2 ⟨c2_3_8_32, (List.forall_mem_cons.2 ⟨c2_3_8_33,
      (List.forall_mem_cons.2 ⟨c2_3_8_34, (List.forall_mem_cons.2 ⟨c2_3_8_35,
      (List.forall_mem_cons.2 ⟨c2_3_8_36, (List.forall_mem_cons.2 ⟨c2_3_8_37,
      (List.forall_mem_cons.2 ⟨c2_3_8_38, (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
      (by decide +kernel))

end GroupSquares
