module

public import MusicConjectures.Paths.GroupLists.Group2x2x16P1
public import MusicConjectures.Paths.GroupLists.Group2x2x16P2

/-!
# Eight neighbours in the group `ZMod 2 × ZMod 2 × ZMod 16`

Written by `scripts/alspach_small_groups.js`; do not edit by hand. The kernel checks each list
(`GroupSquares.lean`).
-/

public section

namespace GroupSquares

open LayerStages

/-- **Eight neighbours in `ZMod 2 × ZMod 2 × ZMod 16`.** -/
theorem settlesEight_2_2_16 : SettlesEight (ZMod 2 × ZMod 2 × ZMod 16) :=
  settlesEight_of (ng := ng2_2_16) (G := [32, 16, 1])
    (A := auts2_2_16) (B := parts2_2_16)
    ⟨((coding_zmod 2).prod (coding_pair 2 16)), by simp [place], by decide, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checked_of (L := [33, 34, 36, 49, 50, 52, 54]) (List.forall_mem_cons.2 ⟨c2_2_16_33,
      (List.forall_mem_cons.2 ⟨c2_2_16_34, (List.forall_mem_cons.2 ⟨c2_2_16_36,
      (List.forall_mem_cons.2 ⟨c2_2_16_49, (List.forall_mem_cons.2 ⟨c2_2_16_50,
      (List.forall_mem_cons.2 ⟨c2_2_16_52, (List.forall_mem_cons.2 ⟨c2_2_16_54,
      (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
      (by decide +kernel))

end GroupSquares
