module

public import MusicConjectures.Paths.BackbiteHexData

/-!
# Kernel checks of the hexagonal-pad certificate, seeds 0 to 9 (generated)

Printed by `python scripts/backbite_keys.py checks 0` (do not edit by hand). Each theorem runs
the enumerator from one seed and checks the witness of every path it lists
(`MusicConjectures.BackbiteKeys.chunkOK`).
-/

@[expose] public section

namespace MusicConjectures.BackbiteHexData

open MusicConjectures.BackbiteKeys

set_option maxRecDepth 100000

theorem chunk0 : chunkOK cert (seedsT.getD 0 []) 9 = true := by
  decide +kernel

theorem chunk1 : chunkOK cert (seedsT.getD 1 []) 9 = true := by
  decide +kernel

theorem chunk2 : chunkOK cert (seedsT.getD 2 []) 9 = true := by
  decide +kernel

theorem chunk3 : chunkOK cert (seedsT.getD 3 []) 9 = true := by
  decide +kernel

theorem chunk4 : chunkOK cert (seedsT.getD 4 []) 9 = true := by
  decide +kernel

theorem chunk5 : chunkOK cert (seedsT.getD 5 []) 9 = true := by
  decide +kernel

theorem chunk6 : chunkOK cert (seedsT.getD 6 []) 9 = true := by
  decide +kernel

theorem chunk7 : chunkOK cert (seedsT.getD 7 []) 9 = true := by
  decide +kernel

theorem chunk8 : chunkOK cert (seedsT.getD 8 []) 9 = true := by
  decide +kernel

theorem chunk9 : chunkOK cert (seedsT.getD 9 []) 9 = true := by
  decide +kernel

end MusicConjectures.BackbiteHexData
