module

public import KnownResults.Combinatorics.Graph.CutSmall
public import KnownResults.Combinatorics.Graph.CutSmallRows

/-!
# The table of numbers of cuts, checked from 1700 to 1999

One of the three parts that `CutSmallCheck.lean` puts together: they build at the same time, and each check frees
its memory before the next one.
-/

@[expose] public section

namespace CyclicCut

set_option maxRecDepth 100000 in
theorem checkFrom_1700 : checkFrom smallRows 150 1700 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checkFrom_1850 : checkFrom smallRows 150 1850 = true := by
  decide +kernel

end CyclicCut
