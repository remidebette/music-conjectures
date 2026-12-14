module

public import MusicConjectures.Regions.TwelveHexData

/-!
# Kernel checks of the levels, step 0 to 1 (generated)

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

theorem valid_hx0_0 : hx0_0.all (fun k _ => validB k) = true := by decide +kernel
theorem valid0 : validAll hx0 = true :=
  valid_hx0_0

theorem valid_hx1_0 : hx1_0.all (fun k _ => validB k) = true := by decide +kernel
theorem valid1 : validAll hx1 = true :=
  valid_hx1_0

theorem grow_hx0_0 : hx0_0.all (growsB 12 4 3 hexDirs hx1) = true := by decide +kernel
theorem grow0 : checkA 12 4 3 hexDirs hx0 hx1 = true :=
  grow_hx0_0

theorem parent_hx1_0 : hx1_0.all (parentOK 12 4 3 hexDirs hx0) = true := by decide +kernel
theorem parent0 : checkB 12 4 3 hexDirs hx0 hx1 = true :=
  parent_hx1_0

end MusicConjectures.TwelveHex
