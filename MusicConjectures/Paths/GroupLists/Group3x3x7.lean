module

public import MusicConjectures.Paths.GroupLists.Group3x3x7P1
public import MusicConjectures.Paths.GroupLists.Group3x3x7P2
public import MusicConjectures.Paths.GroupLists.Group3x3x7P3

/-!
# Eight neighbours in the group `ZMod 3 × ZMod 3 × ZMod 7`

Written by `scripts/alspach_small_groups.js`; do not edit by hand. The kernel checks each list
(`GroupSquares.lean`).
-/

public section

namespace GroupSquares

open LayerStages

/-- **Eight neighbours in `ZMod 3 × ZMod 3 × ZMod 7`.** -/
theorem settlesEight_3_3_7 : SettlesEight (ZMod 3 × ZMod 3 × ZMod 7) :=
  settlesEight_of (ng := ng3_3_7) (G := [21, 7, 1])
    (A := auts3_3_7) (B := parts3_3_7)
    ⟨((coding_zmod 3).prod (coding_pair 3 7)), by simp [place], by decide, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checked_of (L := [21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 35, 36]) (List.forall_mem_cons.2
      ⟨c3_3_7_21, (List.forall_mem_cons.2 ⟨c3_3_7_22, (List.forall_mem_cons.2 ⟨c3_3_7_23,
      (List.forall_mem_cons.2 ⟨c3_3_7_24, (List.forall_mem_cons.2 ⟨c3_3_7_25,
      (List.forall_mem_cons.2 ⟨c3_3_7_28, (List.forall_mem_cons.2 ⟨c3_3_7_29,
      (List.forall_mem_cons.2 ⟨c3_3_7_30, (List.forall_mem_cons.2 ⟨c3_3_7_31,
      (List.forall_mem_cons.2 ⟨c3_3_7_32, (List.forall_mem_cons.2 ⟨c3_3_7_35,
      (List.forall_mem_cons.2 ⟨c3_3_7_36, (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
      (by decide +kernel))

end GroupSquares
