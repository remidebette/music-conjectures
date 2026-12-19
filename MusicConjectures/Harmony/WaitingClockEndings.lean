module

public import MusicConjectures.Harmony.WaitingClock
public import MusicConjectures.Harmony.EndingsByOrder

/-!
# Hearsight's endings on every clock: the order of the generator, and one exception

`WaitingClock.endingsHold g` gathers, for Hearsight's rules (`WaitingClock.lean`), the endings
that `ProgressionClock.endingsHold` gathers for `ProgressionClock`'s. They hold exactly when the
generator goes round the clock in at least 4 steps and not in 5 (`endingsByOrder`), where
`ProgressionClock`'s hold from 4 steps on (`EndingsByOrder.lean`). The method is that file's: two
places are one note exactly when the order of `g` divides their difference (`iv_eq_iv`), so past
an order of 5 none of the differences met is a multiple of it (`endings_of_large`), and each
smaller order is computed.
-/

@[expose] public section

namespace WaitingClock

open ProgressionClock (iv iv_sub iv_add iv_zero neg_iv iv_eq_iv iv_eq_zero zero_eq_iv not_dvd_small)

variable {n : ℕ} (g : ZMod n)

/-- The endings hold exactly when the generator goes round the clock in at least 4 steps, but not
in 5: on a clock where five fifths make the octave, V–vi reads as ♭VI–♭VII (four fifths down is
one up), and Hearsight's pop step ♭VI → ♭VII settles it whatever the family of ♭VII, so V no
longer waits after the deceptive cadence. `ProgressionClock`'s ♭VI → ♭VII asks for a major
♭VII, and its endings hold on 5 too (`ProgressionClock.endingsByOrder`). -/
def EndingsByOrder : Prop :=
  ∀ (n : ℕ) [NeZero n] (g : ZMod n), endingsHold g ↔ 4 ≤ addOrderOf g ∧ addOrderOf g ≠ 5

theorem range_seven : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl

theorem endings_of_large (hm : 6 ≤ addOrderOf g) : endingsHold g := by
  simp only [endingsHold, Closes, leftOpen, pileOf, Pile.pileOf, Pile.step, waits, dep, ch,
    Key.tonicChord, List.foldl, Pile.settle]
  simp (disch := omega) [Pile.settle, waits, dep, isAt, inMode, Family.places, Mode.low,
    Mode.tonicFamily, popSteps, Chord.majorLike, Chord.dominant, range_seven, iv_zero, iv_sub,
    iv_add, neg_iv, iv_eq_iv, iv_eq_zero, zero_eq_iv, not_dvd_small g, List.filter_cons,
    Chord.mk.injEq]

/-- **The endings hold exactly when the generator goes round the clock in at least 4 steps, and
not in 5.** On an order up to 5 each case is computed; past 5 the endings behave as on the chain
without end (`endings_of_large`). -/
theorem endingsByOrder : EndingsByOrder := by
  intro n _ g
  have hpos : 0 < addOrderOf g := addOrderOf_pos g
  by_cases hm : 6 ≤ addOrderOf g
  · exact ⟨fun _ => by omega, fun _ => endings_of_large g hm⟩
  · generalize h : addOrderOf g = m at hpos hm ⊢
    interval_cases m <;>
    · simp only [endingsHold, Closes, leftOpen, pileOf, Pile.pileOf, Pile.step, waits, dep, ch,
        Key.tonicChord, List.foldl, Pile.settle]
      simp [Pile.settle, waits, dep, isAt, inMode, Family.places, Mode.low, Mode.tonicFamily,
        popSteps, Chord.majorLike, Chord.dominant, range_seven, iv_zero, iv_sub, iv_add, neg_iv,
        iv_eq_iv, iv_eq_zero, zero_eq_iv, Chord.mk.injEq, h]

end WaitingClock
