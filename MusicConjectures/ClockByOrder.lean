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

/-! ## 24 notes (quarter tones) -/

namespace ProgressionClock

/-- On 24 notes the fifth is 14 steps; it goes round in 12 moves, so its chain is a copy of the
12-note one and never reaches the quarter tones (the odd steps). -/
theorem addOrderOf_fifth_twentyFour : addOrderOf (14 : ZMod 24) = 12 := by
  have := ZMod.addOrderOf_coe 14 (by norm_num : (24 : ℕ) ≠ 0)
  simpa using this

/-- **On 24 notes with the fifth**, the endings, the colour chords and modal cadences, and
Lerdahl's values all come out as on 12 notes (the generator's order is 12). -/
theorem twentyFour :
    endingsHold (14 : ZMod 24) ∧ colourHolds (14 : ZMod 24) ∧
      LerdahlClock.lerdahlHolds (14 : ZMod 24) := by
  have h := addOrderOf_fifth_twentyFour
  exact ⟨(endingsByOrder 24 14).2 (by omega), (colourByOrder (14 : ZMod 24)).2 (by omega),
    (LerdahlClock.lerdahlByOrder (14 : ZMod 24)).2 (by omega)⟩

/-- The homes found by the metre, on 24 notes: the same as on 12, though the keys searched
include the 72 on quarter tones. -/
theorem metreHome_twentyFour : metreHomesHold (14 : ZMod 24) := by decide +kernel

end ProgressionClock
