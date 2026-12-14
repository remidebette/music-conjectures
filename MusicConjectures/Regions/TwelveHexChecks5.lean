module

public import MusicConjectures.Regions.TwelveHexData

/-!
# Kernel checks of the levels, step 5 to 6 (generated)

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

theorem valid_hx6_0 : hx6_0.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx6_1 : hx6_1.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx6_2 : hx6_2.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx6_3 : hx6_3.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx6_4 : hx6_4.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx6_5 : hx6_5.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx6_6 : hx6_6.all (fun k _ => validB k) = true := by decide +kernel
theorem valid_hx6_7 : hx6_7.all (fun k _ => validB k) = true := by decide +kernel
theorem valid6 : validAll hx6 = true :=
  (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true valid_hx6_0
    (by decide +kernel : (fun k _ => validB k) 30065623042 30787130886209 = true) valid_hx6_1)
    (by decide +kernel : (fun k _ => validB k) 68720787471 1342192741 = true) (KTree.all_node_true valid_hx6_2
    (by decide +kernel : (fun k _ => validB k) 281505041874948 30786728235137 = true) valid_hx6_3))
    (by decide +kernel : (fun k _ => validB k) 1688901400264705 1152974281567634562 = true) (KTree.all_node_true (KTree.all_node_true valid_hx6_4
    (by decide +kernel : (fun k _ => validB k) 3377742670462979 3458799698461068386 = true) valid_hx6_5)
    (by decide +kernel : (fun k _ => validB k) 110682153296412606465 37780661249612185601187 = true) (KTree.all_node_true valid_hx6_6
    (by decide +kernel : (fun k _ => validB k) 442723546636069502977 151117456851677877372069 = true) valid_hx6_7)))

theorem grow_hx5_0 : hx5_0.all (growsB 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem grow_hx5_1 : hx5_1.all (growsB 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem grow_hx5_2 : hx5_2.all (growsB 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem grow_hx5_3 : hx5_3.all (growsB 12 4 3 hexDirs hx6) = true := by decide +kernel
theorem grow5 : checkA 12 4 3 hexDirs hx5 hx6 = true :=
  (KTree.all_node_true (KTree.all_node_true grow_hx5_0
    (by decide +kernel : (growsB 12 4 3 hexDirs hx6) 25770721281 201333760 = true) grow_hx5_1)
    (by decide +kernel : (growsB 12 4 3 hexDirs hx6) 137440788483 1879051366 = true) (KTree.all_node_true grow_hx5_2
    (by decide +kernel : (growsB 12 4 3 hexDirs hx6) 2251902893293569 17592991353856 = true) grow_hx5_3))

theorem parent_hx6_0 : hx6_0.all (parentOK 12 4 3 hexDirs hx5) = true := by decide +kernel
theorem parent_hx6_1 : hx6_1.all (parentOK 12 4 3 hexDirs hx5) = true := by decide +kernel
theorem parent_hx6_2 : hx6_2.all (parentOK 12 4 3 hexDirs hx5) = true := by decide +kernel
theorem parent_hx6_3 : hx6_3.all (parentOK 12 4 3 hexDirs hx5) = true := by decide +kernel
theorem parent_hx6_4 : hx6_4.all (parentOK 12 4 3 hexDirs hx5) = true := by decide +kernel
theorem parent_hx6_5 : hx6_5.all (parentOK 12 4 3 hexDirs hx5) = true := by decide +kernel
theorem parent_hx6_6 : hx6_6.all (parentOK 12 4 3 hexDirs hx5) = true := by decide +kernel
theorem parent_hx6_7 : hx6_7.all (parentOK 12 4 3 hexDirs hx5) = true := by decide +kernel
theorem parent5 : checkB 12 4 3 hexDirs hx5 hx6 = true :=
  (KTree.all_node_true (KTree.all_node_true (KTree.all_node_true parent_hx6_0
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx5) 30065623042 30787130886209 = true) parent_hx6_1)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx5) 68720787471 1342192741 = true) (KTree.all_node_true parent_hx6_2
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx5) 281505041874948 30786728235137 = true) parent_hx6_3))
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx5) 1688901400264705 1152974281567634562 = true) (KTree.all_node_true (KTree.all_node_true parent_hx6_4
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx5) 3377742670462979 3458799698461068386 = true) parent_hx6_5)
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx5) 110682153296412606465 37780661249612185601187 = true) (KTree.all_node_true parent_hx6_6
    (by decide +kernel : (parentOK 12 4 3 hexDirs hx5) 442723546636069502977 151117456851677877372069 = true) parent_hx6_7)))

end MusicConjectures.TwelveHex
