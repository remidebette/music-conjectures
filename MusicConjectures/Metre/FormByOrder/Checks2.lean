module

public import MusicConjectures.Metre.FormByOrder.Base

/-!
# The form examples on every note clock: the checks on the clocks of 28 to 36 notes

One of the four parts of the finite check of `MusicConjectures.FormByOrder`, in a module of its
own so that the parts are built side by side (each clock takes about 5 s of kernel time).
-/

@[expose] public section

noncomputable section

namespace ProgressionClock

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- The check on every clock of 28 to 36 notes. -/
theorem formChecks_28_36 (m : ℕ) (h1 : 28 ≤ m) (h2 : m ≤ 36) : formChecks m = true := by
  interval_cases m <;> decide +kernel

end ProgressionClock

end
