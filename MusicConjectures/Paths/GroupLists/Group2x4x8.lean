module

public import MusicConjectures.Paths.GroupLists.Group2x4x8P1
public import MusicConjectures.Paths.GroupLists.Group2x4x8P2

/-!
# Eight neighbours in the group `ZMod 2 × ZMod 4 × ZMod 8`

Written by `scripts/alspach_small_groups.js`; do not edit by hand. The kernel checks each list
(`GroupSquares.lean`).
-/

public section

namespace GroupSquares

open LayerStages

/-- **Eight neighbours in `ZMod 2 × ZMod 4 × ZMod 8`.** -/
theorem settlesEight_2_4_8 : SettlesEight (ZMod 2 × ZMod 4 × ZMod 8) :=
  settlesEight_of (ng := ng2_4_8) (G := [32, 8, 1])
    (A := auts2_4_8) (B := parts2_4_8)
    ⟨((coding_zmod 2).prod (coding_pair 4 8)), by simp [place], by decide, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checked_of (L := [33, 34, 35, 40, 41, 42, 44, 46, 50]) (List.forall_mem_cons.2 ⟨c2_4_8_33,
      (List.forall_mem_cons.2 ⟨c2_4_8_34, (List.forall_mem_cons.2 ⟨c2_4_8_35,
      (List.forall_mem_cons.2 ⟨c2_4_8_40, (List.forall_mem_cons.2 ⟨c2_4_8_41,
      (List.forall_mem_cons.2 ⟨c2_4_8_42, (List.forall_mem_cons.2 ⟨c2_4_8_44,
      (List.forall_mem_cons.2 ⟨c2_4_8_46, (List.forall_mem_cons.2 ⟨c2_4_8_50, (List.forall_mem_nil
      _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
      (by decide +kernel))

end GroupSquares
