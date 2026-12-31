module

public import MusicConjectures.Paths.ClockPatterns.Choices
public import MusicConjectures.Paths.MiddleTable

/-!
# The table for 1260 to 1403 notes

The kernel goes through all numbers of classes (`MiddleTable.lean`). In parts, so that it needs less
memory.
-/

public section

namespace EightSteps.MiddleTable

open ClockPatterns (choices)

set_option maxRecDepth 100000

theorem rows1260 : rows choices 1260 36 = true := by decide +kernel

theorem rows1296 : rows choices 1296 54 = true := by decide +kernel

theorem rows1350 : rows choices 1350 54 = true := by decide +kernel

end EightSteps.MiddleTable
