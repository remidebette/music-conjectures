module

public import MusicConjectures.Paths.GroupLists.Group2x4x7P1
public import MusicConjectures.Paths.GroupLists.Group2x4x7P2
public import MusicConjectures.Paths.GroupLists.Group2x4x7P3

/-!
# Eight neighbours in the group `ZMod 2 × ZMod 4 × ZMod 7`

Written by `scripts/alspach_small_groups.js`; do not edit by hand. The kernel checks each list
(`GroupSquares.lean`).
-/

public section

namespace GroupSquares

open LayerStages

/-- **Eight neighbours in `ZMod 2 × ZMod 4 × ZMod 7`.** -/
theorem settlesEight_2_4_7 : SettlesEight (ZMod 2 × ZMod 4 × ZMod 7) :=
  settlesEight_of (ng := ng2_4_7) (G := [28, 7, 1])
    (A := auts2_4_7) (B := parts2_4_7)
    ⟨((coding_zmod 2).prod (coding_pair 4 7)), by simp [place], by decide, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checked_of (L := [29, 30, 31, 35, 36, 37, 38, 39, 43]) (List.forall_mem_cons.2 ⟨c2_4_7_29,
      (List.forall_mem_cons.2 ⟨c2_4_7_30, (List.forall_mem_cons.2 ⟨c2_4_7_31,
      (List.forall_mem_cons.2 ⟨c2_4_7_35, (List.forall_mem_cons.2 ⟨c2_4_7_36,
      (List.forall_mem_cons.2 ⟨c2_4_7_37, (List.forall_mem_cons.2 ⟨c2_4_7_38,
      (List.forall_mem_cons.2 ⟨c2_4_7_39, (List.forall_mem_cons.2 ⟨c2_4_7_43, (List.forall_mem_nil
      _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
      (by decide +kernel))

end GroupSquares
