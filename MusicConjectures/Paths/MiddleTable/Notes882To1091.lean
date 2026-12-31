module

public import MusicConjectures.Paths.ClockPatterns.Choices
public import MusicConjectures.Paths.MiddleTable

/-!
# The table for 882 to 1091 notes

The kernel goes through all numbers of classes (`MiddleTable.lean`). In parts, so that it needs less
memory.
-/

public section

namespace EightSteps.MiddleTable

open ClockPatterns (choices)

set_option maxRecDepth 100000

theorem rows882 : rows choices 882 78 = true := by decide +kernel

theorem rows960 : rows choices 960 66 = true := by decide +kernel

theorem rows1026 : rows choices 1026 66 = true := by decide +kernel

end EightSteps.MiddleTable
