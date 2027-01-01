module

public import MusicConjectures.Paths.GroupLists.Group2x32P1
public import MusicConjectures.Paths.GroupLists.Group2x32P2
public import MusicConjectures.Paths.GroupLists.Group2x32P3
public import MusicConjectures.Paths.GroupLists.Group2x32P4

/-!
# Eight neighbours in the group `ZMod 2 × ZMod 32`

Written by `scripts/alspach_small_groups.js`; do not edit by hand. The kernel checks each list
(`GroupSquares.lean`).
-/

public section

namespace GroupSquares

open LayerStages

/-- **Eight neighbours in `ZMod 2 × ZMod 32`.** -/
theorem settlesEight_2_32 : SettlesEight (ZMod 2 × ZMod 32) :=
  settlesEight_of (ng := ng2_32) (G := [32, 1])
    (A := auts2_32) (B := parts2_32)
    ⟨coding_pair 2 32, by simp [place], by decide, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checked_of (L := [33, 34, 35, 36, 37, 38, 40, 41, 42, 44]) (List.forall_mem_cons.2 ⟨c2_32_33,
      (List.forall_mem_cons.2 ⟨c2_32_34, (List.forall_mem_cons.2 ⟨c2_32_35, (List.forall_mem_cons.2
      ⟨c2_32_36, (List.forall_mem_cons.2 ⟨c2_32_37, (List.forall_mem_cons.2 ⟨c2_32_38,
      (List.forall_mem_cons.2 ⟨c2_32_40, (List.forall_mem_cons.2 ⟨c2_32_41, (List.forall_mem_cons.2
      ⟨c2_32_42, (List.forall_mem_cons.2 ⟨c2_32_44, (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
      (by decide +kernel))

end GroupSquares
