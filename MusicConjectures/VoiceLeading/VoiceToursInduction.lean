module

public import MusicConjectures.VoiceLeading.VoiceToursSquare
public import MusicConjectures.VoiceLeading.VoiceToursSmall

/-!
# Enns's theorems, down to the four-note chords on an odd note clock

Enns's induction (T. C. Enns, *Discrete Math.* 122 (1993) 153–165, pp. 157–164) goes from
`n - 2` notes to `n` by `hasClosedTour_add_two` (`VoiceToursSquare`), from the cases proved
directly: one voice (`hasClosedTour_one`), the small note clocks, `n ≤ 9` (`VoiceToursSmall`), and
complements (`hasClosedTour_compl_iff`).

* **`hasClosedTour_of_even`**, **`hasTour_of_even`**: on an even note clock, the chords of an odd number
  of notes have a closed tour (so a tour). With `HasTour.not_even` this is Enns's Thm 1 and Thm 2
  for every even `n`.
* **`ennsClosedTours_iff_four`**, **`ennsTours_of_four`**: on an odd note clock the induction needs one
  more base, the four-note chords: Enns's two theorems follow from closed tours of the four-note
  chords on every odd note clock of 11 notes or more, and the closed-tour theorem is equivalent to it.
  The step cannot make these: it would need a closed tour of the dyads on `n - 2` notes, and there
  is none (`not_hasClosedTour_two`). Enns builds them in his Lemma 6 (pp. 158–160), an induction
  of its own on `G(n, 4)` that follows the shape of the tours it builds; that is not formalised
  here.
-/

@[expose] public section

namespace VoiceTours

open Window

theorem even_iff_mod {n : ℕ} : Even n ↔ n % 2 = 0 := Nat.even_iff

theorem odd_iff_mod {n : ℕ} : Odd n ↔ n % 2 = 1 := Nat.odd_iff

/-- **The induction**: a closed tour for every `k` Enns allows on `n` notes, given closed tours of
the four-note chords on the odd note clocks of 11 notes or more, up to `n` and of the parity of `n` (on
an even note clock, nothing is assumed). -/
theorem hasClosedTour_of_four (n : ℕ)
    (H : ∀ n' ≤ n, n' % 2 = n % 2 → Odd n' → 11 ≤ n' → HasClosedTour n' 4) :
    ∀ k, 1 ≤ k → k + 1 ≤ n → 3 ≤ n → ¬ (Even n ∧ Even k) →
      ¬ (7 ≤ n ∧ (k = 2 ∨ k + 2 = n)) → HasClosedTour n k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k h1 h2 h3 hpar h7
  simp only [even_iff_mod] at hpar
  by_cases hn9 : n ≤ 9
  · exact (ennsClosedTours_of_le_nine n k hn9 h1 h2 h3).2 ⟨by simpa [even_iff_mod] using hpar, h7⟩
  have : NeZero n := ⟨by omega⟩
  by_cases hk1 : k = 1
  · subst hk1; exact hasClosedTour_one h3
  by_cases hkn : k + 1 = n
  · obtain rfl : k = n - 1 := by omega
    exact hasClosedTour_sub_one h3
  have hk3 : 3 ≤ k := by omega
  have hkn3 : k + 3 ≤ n := by omega
  -- the chords of at most half the notes
  have hs : ∀ j, 3 ≤ j → 2 * j ≤ n → ¬ (n % 2 = 0 ∧ j % 2 = 0) → HasClosedTour n j := by
    intro j hj3 hjn hjpar
    by_cases hj4 : j = 4
    · subst hj4
      exact H n le_rfl rfl (odd_iff_mod.2 (by omega)) (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have H' : ∀ n' ≤ m, n' % 2 = m % 2 → Odd n' → 11 ≤ n' → HasClosedTour n' 4 :=
      fun n' hn' hp ho h11 => H n' (by omega) (by omega) ho h11
    have hA := ih m (by omega) H' j (by omega) (by omega) (by omega)
      (by simp only [even_iff_mod]; omega) (by omega)
    have hB := ih m (by omega) H' (j - 2) (by omega) (by omega) (by omega)
      (by simp only [even_iff_mod]; omega) (by omega)
    rw [hasClosedTour_compl_iff (by omega) (by omega),
      show m - (j - 2) = m + 2 - j by omega] at hB
    have : NeZero m := ⟨by omega⟩
    exact hasClosedTour_add_two hj3 (by omega) hA hB
  by_cases hhalf : 2 * k ≤ n
  · exact hs k hk3 hhalf hpar
  · rw [hasClosedTour_compl_iff (by omega) (by omega)]
    exact hs (n - k) (by omega) (by omega) (by omega)

/-- **Enns's Thm 1 on an even note clock**: the chords of an odd number of notes have a closed tour. -/
theorem hasClosedTour_of_even {n k : ℕ} (hn : Even n) (hk : Odd k) (h2 : k + 1 ≤ n)
    (h3 : 3 ≤ n) : HasClosedTour n k := by
  rw [even_iff_mod] at hn; rw [odd_iff_mod] at hk
  refine hasClosedTour_of_four n (fun n' _ hp ho _ => ?_) k (by omega) h2 (by omega)
    (by simp only [even_iff_mod]; omega) (by omega)
  rw [odd_iff_mod] at ho; omega

/-- **Enns's Thm 2 on an even note clock**: the chords of an odd number of notes have a tour. -/
theorem hasTour_of_even {n k : ℕ} (hn : Even n) (hk : Odd k) (h2 : k + 1 ≤ n) : HasTour n k := by
  rcases Nat.lt_or_ge n 3 with h | h
  · rw [Nat.odd_iff] at hk
    obtain rfl : k = 1 := by omega
    exact hasTour_one (by omega)
  · exact (hasClosedTour_of_even hn hk h2 h).hasTour

/-- **Enns's Thm 1 comes down to the four-note chords on odd note clocks**: it holds exactly when the
four-note chords on every odd note clock of 11 notes or more have a closed tour. -/
theorem ennsClosedTours_iff_four :
    EnnsClosedTours ↔ ∀ n, Odd n → 11 ≤ n → HasClosedTour n 4 := by
  constructor
  · intro h n hn h11
    rw [odd_iff_mod] at hn
    exact (h n 4 (by omega) (by omega) (by omega)).2
      ⟨by simp only [even_iff_mod]; omega, by omega⟩
  · intro H n k h1 h2 h3
    exact ⟨fun h => h.conditions h1 h2, fun ⟨hp, h7⟩ =>
      hasClosedTour_of_four n (fun n' _ _ ho h11 => H n' ho h11) k h1 h2 h3 hp h7⟩

/-- **Enns's Thm 2 follows from closed tours of the four-note chords on odd note clocks.** -/
theorem ennsTours_of_four (H : ∀ n, Odd n → 11 ≤ n → HasClosedTour n 4) : EnnsTours := by
  intro n k h1 h2
  refine ⟨fun h => h.not_even h1 h2, fun hp => ?_⟩
  by_cases hk : k ≤ 2 ∨ n ≤ k + 2
  · exact (ennsTours_of_small n k h1 h2 hk).2 hp
  · exact (hasClosedTour_of_four n (fun n' _ _ ho h11 => H n' ho h11) k h1 h2 (by omega) hp
      (by omega)).hasTour

end VoiceTours
