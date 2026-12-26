module

public import KnownResults.Combinatorics.Graph.CutSmall
public import KnownResults.Combinatorics.Graph.CutSmallRows

/-!
# The table of numbers of cuts, checked from 3 to 1249

One of the three parts that `CutSmallCheck.lean` puts together: they build at the same time, and each check frees
its memory before the next one.
-/

@[expose] public section

namespace CyclicCut

set_option maxRecDepth 100000 in
theorem checkFrom_3 : checkFrom smallRows 597 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checkFrom_600 : checkFrom smallRows 250 600 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checkFrom_850 : checkFrom smallRows 200 850 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checkFrom_1050 : checkFrom smallRows 200 1050 = true := by
  decide +kernel

end CyclicCut
