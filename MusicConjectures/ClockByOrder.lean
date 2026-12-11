import MusicConjectures.EndingsByOrder
import MusicConjectures.HarmonyClock
import MusicConjectures.LerdahlClock

/-!
# More of the harmony on every clock, by the order of the generator

As for the endings (`EndingsByOrder.lean`), the colour chords and modal cadences of
`HarmonyClock.colourHolds` and Lerdahl's distances of `LerdahlClock.lerdahlHolds` only compare
places on the chain, so they depend on the generator only through its order:

* `colourByOrder`: the blues, sus and colour chords and the modal cadences behave as on 12 notes
  exactly when the generator has order at least 3;
* `lerdahlByOrder`: Lerdahl's values come out exactly when the order is at least 11.

The proof is the one of `EndingsByOrder`: past order 30 no compared difference is a multiple of
the order; below, each order is computed.
-/

namespace ProgressionClock

open Progression (Quality Mode Rule Family)

set_option maxHeartbeats 16000000 in
theorem colour_of_large {n : ℕ} (g : ZMod n) (hm : 31 ≤ addOrderOf g) : colourHolds g := by
  simp only [colourHolds, Closes, leftOpen, pileOf, Pile.pileOf, Pile.step, waits, dep, ch,
    Key.tonicChord, List.foldl, Pile.settle]
  simp (disch := omega) [Pile.settle, waits, dep, depRel, inScale, Quality.chain, Mode.chain,
    iv_zero', iv_sub', iv_add', neg_iv, iv_eq_iv, iv_eq_zero, zero_eq_iv, Mode.tonicFamily,
    Quality.family, not_dvd_small g, List.filter_cons, Chord.mk.injEq]

set_option maxHeartbeats 64000000 in
/-- **The colour chords and modal cadences behave as on 12 notes exactly when the generator has
order at least 3.** -/
theorem colourByOrder {n : ℕ} [NeZero n] (g : ZMod n) : colourHolds g ↔ 3 ≤ addOrderOf g := by
  have hpos : 0 < addOrderOf g := addOrderOf_pos g
  by_cases hm : 31 ≤ addOrderOf g
  · exact ⟨fun _ => by omega, fun _ => colour_of_large g hm⟩
  · generalize h : addOrderOf g = m at hpos hm ⊢
    interval_cases m <;>
    · simp only [colourHolds, Closes, pileOf, Pile.pileOf, Pile.step, waits, dep, ch,
        Key.tonicChord, List.foldl, Pile.settle]
      simp [Pile.settle, waits, dep, depRel, inScale, Quality.chain, Mode.chain, iv_zero',
        iv_sub', iv_add', neg_iv, iv_eq_iv, iv_eq_zero, zero_eq_iv, Mode.tonicFamily,
        Quality.family, Chord.mk.injEq, h]


end ProgressionClock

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
/-- **Lerdahl's values come out exactly when the generator has order at least 11.** -/
theorem lerdahlByOrder {n : ℕ} [NeZero n] (g : ZMod n) : lerdahlHolds g ↔ 11 ≤ addOrderOf g := by
  have hpos : 0 < addOrderOf g := addOrderOf_pos g
  by_cases hm : 31 ≤ addOrderOf g
  · exact ⟨fun _ => by omega, fun _ => lerdahl_of_large g hm⟩
  · have r7 : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
    generalize h : addOrderOf g = m at hpos hm ⊢
    interval_cases m <;>
    · simp only [lerdahlHolds, dist, chordSteps, newNotes, levels, Region.places, Region.low, r7]
      simp (config := { decide := true }) [List.dedup_cons_of_mem, List.dedup_cons_of_notMem,
        iv_zero', iv_sub', iv_add', neg_iv, iv_eq_iv, iv_eq_zero, zero_eq_iv, Q.third, Q.fifth, h]

end LerdahlClock
