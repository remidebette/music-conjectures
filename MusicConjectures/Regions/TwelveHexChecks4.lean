module

public import MusicConjectures.Regions.TwelveHexData

/-!
# Kernel checks of the levels, step 4 to 5 (generated)

Printed by `scripts/gen_level_trees.py` (do not edit by hand). Part of the count proved from
`MusicConjectures.TwelveHexData`: each part of a level is checked by the kernel (`decide +kernel`) with
the checks of `MusicConjectures.LevelCheck`, and the parts are put together with
`KTree.all_node_true`. The levels are split into parts so that no single kernel check holds too
much memory, and the steps into modules so that they build in parallel.
-/

@[expose] public section

namespace MusicConjectures.TwelveHex

open MusicConjectures MusicConjectures.NoteGrid MusicConjectures.LevelCheck MusicConjectures.TwelveHexData

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem valid_hx5_0 : hx5_0.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx5_1 : hx5_1.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx5_2 : hx5_2.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx5_3 : hx5_3.all (fun k _ => validB k) = true := by decide +kernel
theorem valid5 : validAll hx5 = true :=
  (KTree.all_node_true (KTree.all_node_true valid_hx5_0
    (by decide +kernel : (fun k _ => validB k) 25770721281 201333760 = true) valid_hx5_1)
    (by decide +kernel : (fun k _ => validB k) 137440788483 1879051366 = true) (KTree.all_node_true valid_hx5_2
    (by decide +kernel : (fun k _ => validB k) 2251902893293569 17592991353856 = true) valid_hx5_3))

theorem grow_hx4_0 : hx4_0.all (growsB 12 4 3 hexDirs hx5) = true := by decide +kernel
theorem grow4 : checkA 12 4 3 hexDirs hx4 hx5 = true :=
  grow_hx4_0

theorem parent_hx5_0 : hx5_0.all (parentOK 12 4 3 hexDirs hx4) = true := by decide +kernel
theorem parent_hx5_1 : hx5_1.all (parentOK 12 4 3 hexDirs hx4) = true := by decide +kernel
theorem parent_hx5_2 : hx5_2.all (parentOK 12 4 3 hexDirs hx4) = true := by decide +kernel
theorem parent_hx5_3 : hx5_3.all (parentOK 12 4 3 hexDirs hx4) = true := by decide +kernel
theorem parent4 : checkB 12 4 3 hexDirs hx4 hx5 = true :=
  (KTree.all_node_true (KTree.all_node_true parent_hx5_0
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx4) 25770721281 201333760 = true) parent_hx5_1)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx4) 137440788483 1879051366 = true) (KTree.all_node_true parent_hx5_2
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx4) 2251902893293569 17592991353856 = true) parent_hx5_3))

end MusicConjectures.TwelveHex
