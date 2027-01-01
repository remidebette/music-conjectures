module

public import MusicConjectures.Paths.GroupLists.Group2x2x3x5P1
public import MusicConjectures.Paths.GroupLists.Group2x2x3x5P2
public import MusicConjectures.Paths.GroupLists.Group2x2x3x5P3

/-!
# Eight neighbours in the group `ZMod 2 × ZMod 2 × ZMod 3 × ZMod 5`

Written by `scripts/alspach_small_groups.js`; do not edit by hand. The kernel checks each list
(`GroupSquares.lean`).
-/

public section

namespace GroupSquares

open LayerStages

/-- **Eight neighbours in `ZMod 2 × ZMod 2 × ZMod 3 × ZMod 5`.** -/
theorem settlesEight_2_2_3_5 : SettlesEight (ZMod 2 × ZMod 2 × ZMod 3 × ZMod 5) :=
  settlesEight_of (ng := ng2_2_3_5) (G := [30, 15, 5, 1])
    (A := auts2_2_3_5) (B := parts2_2_3_5)
    ⟨((coding_zmod 2).prod (((coding_zmod 2).prod (coding_pair 3 5)))), by simp [place], by decide, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checked_of (L := [31, 32, 35, 36, 37, 38, 46, 47, 50, 51]) (List.forall_mem_cons.2 ⟨c2_2_3_5_31,
      (List.forall_mem_cons.2 ⟨c2_2_3_5_32, (List.forall_mem_cons.2 ⟨c2_2_3_5_35,
      (List.forall_mem_cons.2 ⟨c2_2_3_5_36, (List.forall_mem_cons.2 ⟨c2_2_3_5_37,
      (List.forall_mem_cons.2 ⟨c2_2_3_5_38, (List.forall_mem_cons.2 ⟨c2_2_3_5_46,
      (List.forall_mem_cons.2 ⟨c2_2_3_5_47, (List.forall_mem_cons.2 ⟨c2_2_3_5_50,
      (List.forall_mem_cons.2 ⟨c2_2_3_5_51, (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
      (by decide +kernel))

end GroupSquares
