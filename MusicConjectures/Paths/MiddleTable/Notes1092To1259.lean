module

public import MusicConjectures.Paths.ClockPatterns.Choices
public import MusicConjectures.Paths.MiddleTable

/-!
# The table for 1092 to 1259 notes

The kernel goes through all numbers of classes (`MiddleTable.lean`). In parts, so that it needs less
memory.
-/

public section

namespace EightSteps.MiddleTable

open ClockPatterns (choices)

set_option maxRecDepth 100000

theorem rows1092 : rows choices 1092 78 = true := by decide +kernel

theorem rows1170 : rows choices 1170 62 = true := by decide +kernel

theorem rows1232 : rows choices 1232 28 = true := by decide +kernel

end EightSteps.MiddleTable
