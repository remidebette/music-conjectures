module

public import MusicConjectures.Paths.BackbiteHexData

/-!
# Kernel checks of the hexagonal-pad certificate, seeds 10 to 19 (generated)

Printed by `python scripts/backbite_keys.py checks 1` (do not edit by hand). Each theorem runs
the enumerator from one seed and checks the witness of every path it lists
(`MusicConjectures.BackbiteKeys.chunkOK`).
-/

@[expose] public section

namespace MusicConjectures.BackbiteHexData

open MusicConjectures.BackbiteKeys

set_option maxRecDepth 100000

theorem chunk10 : chunkOK cert (seedsT.getD 10 []) 9 = true := by
  decide +kernel

theorem chunk11 : chunkOK cert (seedsT.getD 11 []) 9 = true := by
  decide +kernel

theorem chunk12 : chunkOK cert (seedsT.getD 12 []) 9 = true := by
  decide +kernel

theorem chunk13 : chunkOK cert (seedsT.getD 13 []) 9 = true := by
  decide +kernel

theorem chunk14 : chunkOK cert (seedsT.getD 14 []) 9 = true := by
  decide +kernel

theorem chunk15 : chunkOK cert (seedsT.getD 15 []) 9 = true := by
  decide +kernel

theorem chunk16 : chunkOK cert (seedsT.getD 16 []) 9 = true := by
  decide +kernel

theorem chunk17 : chunkOK cert (seedsT.getD 17 []) 9 = true := by
  decide +kernel

theorem chunk18 : chunkOK cert (seedsT.getD 18 []) 9 = true := by
  decide +kernel

theorem chunk19 : chunkOK cert (seedsT.getD 19 []) 9 = true := by
  decide +kernel

end MusicConjectures.BackbiteHexData
