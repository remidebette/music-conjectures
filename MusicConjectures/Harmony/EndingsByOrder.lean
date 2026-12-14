module

public import MusicConjectures.Harmony.ProgressionClock
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.IntervalCases

/-!
# The endings on every clock: only the order of the generator matters

`ProgressionClock.endingsHold g` gathers the endings of `Progression.lean` (authentic, plagal,
Mixolydian, Aeolian and Lydian endings close; half and deceptive cadences stay open) on a clock
with generator `g`. Evaluated on every clock up to 39 notes, they held exactly when `g` goes round
the clock in at least 4 steps. This file proves it on every clock (`endingsByOrder`).

**Why.** Every root in the rules is a place on the chain, `iv g p`, and two places are the same
note exactly when the order of `g` divides their difference (`iv_eq_iv`). So the whole computation
sees only which small differences the order divides. When the order is more than 30, none does
(the differences met are at most 30): the endings behave as on the chain without end. When it is
at most 30, each order is checked. Orders 1, 2 and 3 merge notes the endings need apart.
-/

@[expose] public section

namespace ProgressionClock

open Progression (Quality Mode Rule Family)

variable {n : ℕ} (g : ZMod n)

theorem iv_eq_iv (a b : ℤ) : iv g a = iv g b ↔ (addOrderOf g : ℤ) ∣ a - b := by
  have e : ∀ c : ℤ, iv g c = c • g := fun c => by simp [iv, zsmul_eq_mul]
  rw [e, e, addOrderOf_dvd_iff_zsmul_eq_zero, sub_zsmul, add_neg_eq_zero]

theorem iv_zero' : iv g 0 = 0 := by simp [iv]

theorem iv_eq_zero (a : ℤ) : iv g a = 0 ↔ (addOrderOf g : ℤ) ∣ a := by
  rw [← iv_zero' g, iv_eq_iv, sub_zero]

theorem zero_eq_iv (a : ℤ) : 0 = iv g a ↔ (addOrderOf g : ℤ) ∣ a := by
  rw [eq_comm, iv_eq_zero]

theorem iv_sub' (a b : ℤ) : iv g a - iv g b = iv g (a - b) := by simp [iv, sub_mul]

theorem iv_add' (a b : ℤ) : iv g a + iv g b = iv g (a + b) := by simp [iv, add_mul]

theorem neg_iv (a : ℤ) : -iv g a = iv g (-a) := by simp [iv]

theorem sub_iv_eq_iv (a b c : ℤ) : iv g a - iv g b = iv g c ↔ (addOrderOf g : ℤ) ∣ a - b - c := by
  rw [iv_sub', iv_eq_iv]

/-- A small difference that is not zero is not a multiple of a larger order. -/
theorem not_dvd_small (k : ℤ) (h0 : k ≠ 0) (h1 : -(addOrderOf g : ℤ) < k)
    (h2 : k < addOrderOf g) : ((addOrderOf g : ℤ) ∣ k) = False := by
  exact eq_false fun h => h0 (Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega))

theorem endings_of_large (hm : 31 ≤ addOrderOf g) : endingsHold g := by
  simp only [endingsHold, Closes, leftOpen, pileOf, Pile.pileOf, Pile.step, waits, dep, ch,
    Key.tonicChord, List.foldl, Pile.settle]
  simp (disch := omega) [Pile.settle, waits, dep, depRel, inScale, Quality.chain, Mode.chain,
    iv_zero', iv_sub', iv_add', neg_iv, iv_eq_iv, iv_eq_zero, zero_eq_iv, Mode.tonicFamily,
    Quality.family, not_dvd_small g, List.filter_cons, Chord.mk.injEq]

set_option maxHeartbeats 8000000 in
/-- **The endings hold exactly when the generator goes round the clock in at least 4 steps.**
On an order up to 30 each case is computed; past 30 the endings behave as on the chain without
end (`endings_of_large`). -/
theorem endingsByOrder : EndingsByOrder := by
  intro n _ g
  have hpos : 0 < addOrderOf g := addOrderOf_pos g
  by_cases hm : 31 ≤ addOrderOf g
  · exact ⟨fun _ => by omega, fun _ => endings_of_large g hm⟩
  · generalize h : addOrderOf g = m at hpos hm ⊢
    interval_cases m <;>
    · simp only [endingsHold, Closes, leftOpen, pileOf, Pile.pileOf, Pile.step, waits, dep, ch,
        Key.tonicChord, List.foldl, Pile.settle]
      simp [Pile.settle, waits, dep, depRel, inScale, Quality.chain, Mode.chain, iv_zero',
        iv_sub', iv_add', neg_iv, iv_eq_iv, iv_eq_zero, zero_eq_iv, Mode.tonicFamily,
        Quality.family, Chord.mk.injEq, h]

end ProgressionClock
