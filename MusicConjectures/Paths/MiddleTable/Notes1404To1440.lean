module

public import MusicConjectures.Paths.ClockPatterns.Choices
public import MusicConjectures.Paths.MiddleTable

/-!
# The table for 1404 to 1440 notes

The kernel goes through all numbers of classes (`MiddleTable.lean`). In parts, so that it needs less
memory.
-/

public section

namespace EightSteps.MiddleTable

open ClockPatterns (choices)

set_option maxRecDepth 100000

theorem rows1404 : rows choices 1404 37 = true := by decide +kernel

end EightSteps.MiddleTable
