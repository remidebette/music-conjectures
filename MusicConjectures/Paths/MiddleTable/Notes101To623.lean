module

public import MusicConjectures.Paths.ClockPatterns.Choices
public import MusicConjectures.Paths.MiddleTable

/-!
# The table for 101 to 623 notes

The kernel goes through all numbers of classes (`MiddleTable.lean`). In parts, so that it needs less
memory.
-/

public section

namespace EightSteps.MiddleTable

open ClockPatterns (choices)

set_option maxRecDepth 100000

theorem rows101 : rows choices 101 259 = true := by decide +kernel

theorem rows360 : rows choices 360 144 = true := by decide +kernel

theorem rows504 : rows choices 504 120 = true := by decide +kernel

end EightSteps.MiddleTable
