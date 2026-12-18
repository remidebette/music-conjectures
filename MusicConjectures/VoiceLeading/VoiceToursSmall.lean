module

public import MusicConjectures.VoiceLeading.VoiceToursEnns
public import MusicConjectures.VoiceLeading.Data.VoiceToursSmallData
public import Mathlib.Tactic.IntervalCases

/-!
# Enns's theorems on note clocks of at most 9 notes

T. C. Enns, "Hamiltonian circuits and paths in subset graphs with circular adjacency",
*Discrete Math.* 122 (1993) 153–165: Thm 1 p. 154 (closed tours), Thm 2 p. 164 (tours). Here
both are proved for every note clock of at most 9 notes, every number of voices
(`ennsTours_of_le_nine`, `ennsClosedTours_of_le_nine`):

* "only if": for every note clock (`HasTour.not_even`, `HasClosedTour.conditions`);
* one voice, two voices on an odd note clock, and their complements, for every note clock
  (`VoiceToursEnns`);
* the rest from six closed tours printed by `scripts/voice_tours.py lean-small` into
  `VoiceToursSmallData` (2 notes of 5; 3 notes of 6, 7, 8, 9; 4 notes of 9) and checked by the
  kernel (`decide +kernel`, no `native_decide`), with their complements (3 of 5, 4 of 7, 5 of 8,
  6 and 5 of 9).

These are the base cases a proof of the general theorems by Enns's induction (from `n - 2` notes
to `n`) would start from (`notes/problems/voice-leading-tours.md`).
-/

@[expose] public section

namespace VoiceTours

open VoiceToursData

/-- A printed list of note sets as chords of `k` notes (an entry of another size is dropped,
which the length check catches). -/
def chordsOf {n : ℕ} (k : ℕ) (l : List (Finset (ZMod n))) : List (Chord n k) :=
  l.filterMap fun s => if h : s.card = k then some ⟨s, h⟩ else none

theorem hasClosedTour_five_two : HasClosedTour 5 2 :=
  hasClosedTour_of_list (chordsOf 2 tour5x2) (by decide +kernel) (by decide +kernel)
    (by rw [Fintype.card_finset_len, ZMod.card]; decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem hasClosedTour_six_three : HasClosedTour 6 3 :=
  hasClosedTour_of_list (chordsOf 3 tour6x3) (by decide +kernel) (by decide +kernel)
    (by rw [Fintype.card_finset_len, ZMod.card]; decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem hasClosedTour_seven_three : HasClosedTour 7 3 :=
  hasClosedTour_of_list (chordsOf 3 tour7x3) (by decide +kernel) (by decide +kernel)
    (by rw [Fintype.card_finset_len, ZMod.card]; decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
theorem hasClosedTour_eight_three : HasClosedTour 8 3 :=
  hasClosedTour_of_list (chordsOf 3 tour8x3) (by decide +kernel) (by decide +kernel)
    (by rw [Fintype.card_finset_len, ZMod.card]; decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
theorem hasClosedTour_nine_three : HasClosedTour 9 3 :=
  hasClosedTour_of_list (chordsOf 3 tour9x3) (by decide +kernel) (by decide +kernel)
    (by rw [Fintype.card_finset_len, ZMod.card]; decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
theorem hasClosedTour_nine_four : HasClosedTour 9 4 :=
  hasClosedTour_of_list (chordsOf 4 tour9x4) (by decide +kernel) (by decide +kernel)
    (by rw [Fintype.card_finset_len, ZMod.card]; decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- A closed tour of the complements. -/
theorem HasClosedTour.compl' {n k k' : ℕ} (h : HasClosedTour n k) (hn : n ≠ 0)
    (hk : k + k' = n) : HasClosedTour n k' := by
  have := (hasClosedTour_compl_iff (n := n) (k := k) hn (by omega)).1 h
  rwa [show n - k = k' by omega] at this

/-- **Enns's Thm 2 for at most 9 notes**: the `k`-note chords on `n ≤ 9` notes,
`1 ≤ k ≤ n - 1`, have a tour iff `n` and `k` are not both even. -/
theorem ennsTours_of_le_nine (n k : ℕ) (hn : n ≤ 9) (h1 : 1 ≤ k) (h2 : k + 1 ≤ n) :
    HasTour n k ↔ ¬ (Even n ∧ Even k) := by
  refine ⟨fun h => h.not_even h1 h2, fun h => ?_⟩
  rcases Nat.lt_or_ge k 2 with hk | hk
  · obtain rfl : k = 1 := by omega
    exact hasTour_one (by omega)
  rcases Nat.lt_or_ge (n - k) 2 with hk' | hk'
  · obtain rfl : k = n - 1 := by omega
    exact hasTour_sub_one (by omega)
  have : k ≤ 7 := by omega
  interval_cases n <;> interval_cases k <;> (try omega) <;> first
    | (refine absurd ?_ h; decide)
    | exact hasTour_two_of_odd (M := 3) (by norm_num)
    | exact hasTour_sub_two_of_odd (M := 3) (by norm_num)
    | exact hasTour_two_of_odd (M := 4) (by norm_num)
    | exact hasTour_sub_two_of_odd (M := 4) (by norm_num)
    | exact hasClosedTour_five_two.hasTour
    | (refine (hasClosedTour_five_two.compl' ?_ ?_).hasTour <;> decide)
    | exact hasClosedTour_six_three.hasTour
    | exact hasClosedTour_seven_three.hasTour
    | (refine (hasClosedTour_seven_three.compl' ?_ ?_).hasTour <;> decide)
    | exact hasClosedTour_eight_three.hasTour
    | (refine (hasClosedTour_eight_three.compl' ?_ ?_).hasTour <;> decide)
    | exact hasClosedTour_nine_three.hasTour
    | (refine (hasClosedTour_nine_three.compl' ?_ ?_).hasTour <;> decide)
    | exact hasClosedTour_nine_four.hasTour
    | (refine (hasClosedTour_nine_four.compl' ?_ ?_).hasTour <;> decide)

/-- **Enns's Thm 1 for at most 9 notes**: the `k`-note chords on `3 ≤ n ≤ 9` notes,
`1 ≤ k ≤ n - 1`, have a closed tour iff `n` and `k` are not both even, and not `n = 7` or `9`
with `k = 2` or `n - 2`. -/
theorem ennsClosedTours_of_le_nine (n k : ℕ) (hn : n ≤ 9) (h1 : 1 ≤ k) (h2 : k + 1 ≤ n)
    (h3 : 3 ≤ n) :
    HasClosedTour n k ↔ ¬ (Even n ∧ Even k) ∧ ¬ (7 ≤ n ∧ (k = 2 ∨ k + 2 = n)) := by
  refine ⟨fun h => h.conditions h1 h2, fun ⟨h, h'⟩ => ?_⟩
  rcases Nat.lt_or_ge k 2 with hk | hk
  · obtain rfl : k = 1 := by omega
    exact hasClosedTour_one h3
  rcases Nat.lt_or_ge (n - k) 2 with hk' | hk'
  · obtain rfl : k = n - 1 := by omega
    exact hasClosedTour_sub_one h3
  have : k ≤ 7 := by omega
  interval_cases n <;> interval_cases k <;> (try omega) <;> first
    | (refine absurd ?_ h; decide)
    | exact hasClosedTour_five_two
    | (refine hasClosedTour_five_two.compl' ?_ ?_ <;> decide)
    | exact hasClosedTour_six_three
    | exact hasClosedTour_seven_three
    | (refine hasClosedTour_seven_three.compl' ?_ ?_ <;> decide)
    | exact hasClosedTour_eight_three
    | (refine hasClosedTour_eight_three.compl' ?_ ?_ <;> decide)
    | exact hasClosedTour_nine_three
    | (refine hasClosedTour_nine_three.compl' ?_ ?_ <;> decide)
    | exact hasClosedTour_nine_four
    | (refine hasClosedTour_nine_four.compl' ?_ ?_ <;> decide)

/-- **When two voices have a closed tour**: on 3 and on 5 notes only (from 3 notes on). On 3
notes the dyads are the complements of single notes; on 4 both numbers are even; on 6 notes or
more a dyad of two neighbouring notes forces the tour (`not_hasClosedTour_two`). -/
theorem hasClosedTour_two_iff {n : ℕ} (hn : 3 ≤ n) : HasClosedTour n 2 ↔ n = 3 ∨ n = 5 := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hc
    rcases Nat.lt_or_ge n 6 with h6 | h6
    · obtain rfl : n = 4 := by omega
      exact (h.conditions (by norm_num) (by norm_num)).1 ⟨by decide, by decide⟩
    · exact not_hasClosedTour_two h6 h
  · rintro (rfl | rfl)
    · exact hasClosedTour_sub_one (n := 3) le_rfl
    · exact hasClosedTour_five_two

end VoiceTours
