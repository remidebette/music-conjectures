module

public import KnownResults.Combinatorics.Graph.CutSmall
public import KnownResults.Combinatorics.Graph.CutSmallRows

/-!
# The table of numbers of cuts, checked from 1250 to 1699

One of the three parts that `CutSmallCheck.lean` puts together: they build at the same time, and each check frees
its memory before the next one.
-/

@[expose] public section

namespace CyclicCut

set_option maxRecDepth 100000 in
theorem checkFrom_1250 : checkFrom smallRows 150 1250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checkFrom_1400 : checkFrom smallRows 150 1400 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checkFrom_1550 : checkFrom smallRows 150 1550 = true := by
  decide +kernel

end CyclicCut
