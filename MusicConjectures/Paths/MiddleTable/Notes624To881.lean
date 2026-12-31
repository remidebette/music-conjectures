module

public import MusicConjectures.Paths.ClockPatterns.Choices
public import MusicConjectures.Paths.MiddleTable

/-!
# The table for 624 to 881 notes

The kernel goes through all numbers of classes (`MiddleTable.lean`). In parts, so that it needs less
memory.
-/

public section

namespace EightSteps.MiddleTable

open ClockPatterns (choices)

set_option maxRecDepth 100000

theorem rows624 : rows choices 624 96 = true := by decide +kernel

theorem rows720 : rows choices 720 84 = true := by decide +kernel

theorem rows804 : rows choices 804 78 = true := by decide +kernel

end EightSteps.MiddleTable
