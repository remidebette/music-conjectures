module

public import MusicConjectures.Harmony.EndingsByOrder
public import MusicConjectures.Harmony.HarmonyClock
public import MusicConjectures.Harmony.LerdahlClock

/-!
# More of the harmony on every clock, by the order of the generator: Lerdahl's values, orders 16 to 30

One of the four parts of `MusicConjectures.ClockByOrder`, in a module of its own so that the parts
are built side by side: each order below 31 is computed by `simp`.
-/

@[expose] public section

namespace LerdahlClock

open ProgressionClock

set_option maxHeartbeats 16000000 in
theorem lerdahl_of_large {n : ℕ} (g : ZMod n) (hm : 31 ≤ addOrderOf g) : lerdahlHolds g := by
  have nd : ∀ k : ℤ, k ≠ 0 → k.natAbs < 31 → ((addOrderOf g : ℤ) ∣ k) = False := fun k h0 h1 =>
    not_dvd_small g k h0 (by omega) (by omega)
  have r7 : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
  simp only [lerdahlHolds, dist, chordSteps, newNotes, levels, Region.places, Region.low, r7]
  simp (config := { decide := true }) [List.dedup_cons_of_mem, List.dedup_cons_of_notMem,
    iv_zero', iv_sub', iv_add', neg_iv, iv_eq_iv, iv_eq_zero, zero_eq_iv, nd, Q.third, Q.fifth]

set_option maxHeartbeats 64000000 in
/-- Lerdahl's values on a generator of order 16 to 30. -/
theorem lerdahl_orders_16_30 {n : ℕ} (g : ZMod n) (m : ℕ) (h : addOrderOf g = m) (h1 : 16 ≤ m)
    (h2 : m ≤ 30) : lerdahlHolds g ↔ 11 ≤ m := by
  have r7 : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
  interval_cases m <;>
    · simp only [lerdahlHolds, dist, chordSteps, newNotes, levels, Region.places, Region.low, r7]
      simp (config := { decide := true }) [List.dedup_cons_of_mem, List.dedup_cons_of_notMem,
        iv_zero', iv_sub', iv_add', neg_iv, iv_eq_iv, iv_eq_zero, zero_eq_iv, Q.third, Q.fifth, h]

end LerdahlClock
