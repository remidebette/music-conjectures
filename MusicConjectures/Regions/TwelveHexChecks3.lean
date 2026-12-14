module

public import MusicConjectures.Regions.TwelveHexData

/-!
# Kernel checks of the levels, step 3 to 4 (generated)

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

theorem valid_hx4_0 : hx4_0.all (fun k _ => validB k) = true := by decide +kernel
theorem valid4 : validAll hx4 = true :=
  valid_hx4_0

theorem grow_hx3_0 : hx3_0.all (growsB 12 4 3 hexDirs hx4) = true := by decide +kernel
theorem grow3 : checkA 12 4 3 hexDirs hx3 hx4 = true :=
  grow_hx3_0

theorem parent_hx4_0 : hx4_0.all (parentOK 12 4 3 hexDirs hx3) = true := by decide +kernel
theorem parent3 : checkB 12 4 3 hexDirs hx3 hx4 = true :=
  parent_hx4_0

end MusicConjectures.TwelveHex
