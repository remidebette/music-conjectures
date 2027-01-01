module

public import MusicConjectures.Paths.GroupLists.Group2x3x3x3P1
public import MusicConjectures.Paths.GroupLists.Group2x3x3x3P2

/-!
# Eight neighbours in the group `ZMod 2 × ZMod 3 × ZMod 3 × ZMod 3`

Written by `scripts/alspach_small_groups.js`; do not edit by hand. The kernel checks each list
(`GroupSquares.lean`).
-/

public section

namespace GroupSquares

open LayerStages

/-- **Eight neighbours in `ZMod 2 × ZMod 3 × ZMod 3 × ZMod 3`.** -/
theorem settlesEight_2_3_3_3 : SettlesEight (ZMod 2 × ZMod 3 × ZMod 3 × ZMod 3) :=
  settlesEight_of (ng := ng2_3_3_3) (G := [27, 9, 3, 1])
    (A := auts2_3_3_3) (B := parts2_3_3_3)
    ⟨((coding_zmod 2).prod (((coding_zmod 3).prod (coding_pair 3 3)))), by simp [place], by decide, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checked_of (L := [28, 30, 31, 32, 36, 37, 38, 39, 40, 41, 42]) (List.forall_mem_cons.2
      ⟨c2_3_3_3_28, (List.forall_mem_cons.2 ⟨c2_3_3_3_30, (List.forall_mem_cons.2 ⟨c2_3_3_3_31,
      (List.forall_mem_cons.2 ⟨c2_3_3_3_32, (List.forall_mem_cons.2 ⟨c2_3_3_3_36,
      (List.forall_mem_cons.2 ⟨c2_3_3_3_37, (List.forall_mem_cons.2 ⟨c2_3_3_3_38,
      (List.forall_mem_cons.2 ⟨c2_3_3_3_39, (List.forall_mem_cons.2 ⟨c2_3_3_3_40,
      (List.forall_mem_cons.2 ⟨c2_3_3_3_41, (List.forall_mem_cons.2 ⟨c2_3_3_3_42,
      (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
      (by decide +kernel))

end GroupSquares
