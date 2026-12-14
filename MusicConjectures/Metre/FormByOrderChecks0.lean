module

public import MusicConjectures.Metre.FormByOrderBase

/-!
# The form examples on every note clock: the checks on the clocks of 9 to 18 notes

One of the four parts of the finite check of `MusicConjectures.FormByOrder`, in a module of its
own so that the parts are built side by side (each clock takes about 5 s of kernel time).
-/

@[expose] public section

noncomputable section

namespace ProgressionClock

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The check on the integers. -/
theorem formChecks_int : formChecks 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The check on every clock of 9 to 18 notes. -/
theorem formChecks_9_18 (m : ℕ) (h1 : 9 ≤ m) (h2 : m ≤ 18) : formChecks m = true := by
  interval_cases m <;> decide +kernel

end ProgressionClock

end
