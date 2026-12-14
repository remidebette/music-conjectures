module

public import MusicConjectures.Paths.BackbiteHexData

/-!
# Kernel checks of the hexagonal-pad certificate, seeds 20 to 29 (generated)

Printed by `python scripts/backbite_keys.py checks 2` (do not edit by hand). Each theorem runs
the enumerator from one seed and checks the witness of every path it lists
(`MusicConjectures.BackbiteKeys.chunkOK`).
-/

@[expose] public section

namespace MusicConjectures.BackbiteHexData

open MusicConjectures.BackbiteKeys

set_option maxRecDepth 100000

theorem chunk20 : chunkOK cert (seedsT.getD 20 []) 9 = true := by
  decide +kernel

theorem chunk21 : chunkOK cert (seedsT.getD 21 []) 9 = true := by
  decide +kernel

theorem chunk22 : chunkOK cert (seedsT.getD 22 []) 9 = true := by
  decide +kernel

theorem chunk23 : chunkOK cert (seedsT.getD 23 []) 9 = true := by
  decide +kernel

theorem chunk24 : chunkOK cert (seedsT.getD 24 []) 9 = true := by
  decide +kernel

theorem chunk25 : chunkOK cert (seedsT.getD 25 []) 9 = true := by
  decide +kernel

theorem chunk26 : chunkOK cert (seedsT.getD 26 []) 9 = true := by
  decide +kernel

theorem chunk27 : chunkOK cert (seedsT.getD 27 []) 9 = true := by
  decide +kernel

theorem chunk28 : chunkOK cert (seedsT.getD 28 []) 9 = true := by
  decide +kernel

theorem chunk29 : chunkOK cert (seedsT.getD 29 []) 9 = true := by
  decide +kernel

end MusicConjectures.BackbiteHexData
