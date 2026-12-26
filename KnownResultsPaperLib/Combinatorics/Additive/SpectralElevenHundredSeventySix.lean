module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSixHundred

/-!
# Fuglede's conjecture on 1176 pulses (reduction to 21 onsets)

On a pulse cycle of `1176 = 2³ · 3 · 7²` pulses, a nonempty rhythm tiles if and only if it is
spectral (`TilingCanons.fugledeOnClock_elevenHundredSeventySix_of_twentyOne`), given the 21-onset
case.

To our knowledge, `1176 = 2³ · 3 · 7²` is outside the cyclic-group families listed in
`notes/problems/fuglede-dim-1.md`.

**The proof**, by the number `k` of onsets of a spectral rhythm `A`:

1. `3 ∤ k` or `7 ∤ k`: that odd prime power is removed, leaving two primes (`ℤ/392` or `ℤ/24`),
   settled by `SpectralUnusedPrimePower.lean` and `SpectralTwoPrimes.lean`.
2. `24 ∣ k`, `147 ∣ k`, or `392 ∣ k`: the classes modulo that cofactor give (T1) and (T2)
   (`SpectralCofactorClasses.lean`).
3. `k ∈ {63, 105, 126}`: erasing one base-7 digit gives a spectral set of size `9`, `15`, or `18`
   in `ℤ/24`, contradicting `fugledeOnClock_twentyfour` via `card_dvd_of_twoDigits`.
4. `k ∈ {42, 84}`: erasing one base-7 digit gives a spectral set of size `6` or `12` in `ℤ/24`,
   reusing `complement_twentyFour_six` and `complement_twentyFour_twelve` from
   `SpectralSixHundred.lean`.
5. `k = 21`: left to `SpectralElevenHundredSeventySixFull.lean`.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

theorem primeFactors_elevenHundredSeventySix : Nat.primeFactors 1176 = {2, 3, 7} := by decide +kernel

/-- **42 onsets on 1176 pulses.** -/
theorem exists_isTiling_of_card_eq_fortyTwo_1176 {A B : Finset (ZMod 1176)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 42) : ∃ C, IsTiling A C := by
  have : NeZero (2 ^ 3 * 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact exists_isTiling_of_twoDigits_of_eq (p := 7) (b := 2 ^ 3 * 3) (c := 6) (by norm_num)
    (by norm_num) (by norm_num) h (by lia) (by norm_num) (by norm_num) complement_twentyFour_six

/-- **84 onsets on 1176 pulses.** -/
theorem exists_isTiling_of_card_eq_eightyFour_1176 {A B : Finset (ZMod 1176)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 84) : ∃ C, IsTiling A C := by
  have : NeZero (2 ^ 3 * 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact exists_isTiling_of_twoDigits_of_eq (p := 7) (b := 2 ^ 3 * 3) (c := 12) (by norm_num)
    (by norm_num) (by norm_num) h (by lia) (by norm_num) (by norm_num) complement_twentyFour_twelve

/-- **Fuglede's conjecture on 1176 pulses**, given the 21-onset case. -/
theorem fugledeOnClock_elevenHundredSeventySix_of_twentyOne
    (htwentyOne : ∀ {A B : Finset (ZMod 1176)}, ZMod.IsSpectralPair A B → A.card = 21 → ∃ C, IsTiling A C) :
    FugledeOnClock 1176 := by
  intro A hA
  constructor
  · rintro ⟨B, hB⟩
    exact (isSpectral_of_isTiling_of_card_sq_primeFactors_le_two
      (by rw [primeFactors_elevenHundredSeventySix]; decide) hB).1
  · intro hs
    obtain ⟨B, h⟩ := ZMod.isSpectral_iff.1 ((isSpectral_iff_zmod_isSpectral A).1 hs)
    have hk : A.card ≤ 1176 := (Finset.card_le_univ _).trans (by rw [ZMod.card])
    by_cases h3 : 3 ∣ A.card
    swap
    · have : NeZero (2 ^ 3 * 7 ^ 2) := ⟨by norm_num⟩
      exact exists_isTiling_of_not_dvd_card_pow (p := 3) (e := 1) (b := 2 ^ 3 * 7 ^ 2) (by norm_num)
        Nat.prime_three (by norm_num) (by norm_num) (fugledeOnClock_of_card_primeFactors_le_two
          (by decide +kernel)) hA h h3
    by_cases h7 : 7 ∣ A.card
    swap
    · have : NeZero (2 ^ 3 * 3) := ⟨by norm_num⟩
      exact exists_isTiling_of_not_dvd_card_pow (p := 7) (e := 2) (b := 2 ^ 3 * 3) (by norm_num)
        (by decide : Nat.Prime 7) (by norm_num) (by norm_num) (fugledeOnClock_of_card_primeFactors_le_two
          (by decide +kernel)) hA h h7
    by_cases h24 : 24 ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := 7) (k := 2) (r := 24) (by norm_num)
        (by decide : Nat.Prime 7) (by norm_num) (by norm_num) hA h h24
    by_cases h147 : 147 ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := 2) (k := 3) (r := 147) (by norm_num)
        Nat.prime_two (by norm_num) (by norm_num) hA h h147
    by_cases h392 : 392 ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := 3) (k := 1) (r := 392) (by norm_num)
        Nat.prime_three (by norm_num) (by norm_num) hA h h392
    have hpos := hA.card_pos
    have h21 : 21 ∣ A.card := (show Nat.Coprime 3 7 by norm_num).mul_dvd_of_dvd_of_dvd h3 h7
    obtain ⟨m, hm⟩ := h21
    have h49A : ¬ 49 ∣ A.card := fun h49 => h147 ((show Nat.Coprime 3 49 by norm_num).mul_dvd_of_dvd_of_dvd h3 h49)
    have h7m : ¬ 7 ∣ m := fun ⟨u, hu⟩ => h49A ⟨3 * u, by rw [hm, hu]; ring⟩
    have h8m : ¬ 8 ∣ m := fun ⟨u, hu⟩ => h24 ⟨7 * u, by rw [hm, hu]; ring⟩
    have h168 : A.card ≤ 168 := by
      have h4 := card_eq_sum_class_of_dvd (show 24 ∣ 1176 by norm_num) B
      have h6 : ∀ y ∈ Finset.range 24, (B.filter fun b => b.val % 24 = y).card ≤ 7 := by
        intro y _
        refine (card_class_le (p := 7) (k := 2) (r := 24) (by decide : Nat.Prime 7) (by norm_num)
          (by norm_num) h y).trans ?_
        have h7p := pow_card_levels_dvd (n := 1176) (k := 2) (by decide : Nat.Prime 7) (by norm_num) A
        by_contra h8
        have h10 : 2 ≤ (levels 7 2 A).card := by
          by_contra h11
          exact h8 ((Nat.pow_le_pow_right (by norm_num) (by lia : _ ≤ 1)).trans (by norm_num))
        exact h49A ((pow_dvd_pow 7 h10).trans h7p)
      rw [h.card_eq, h4]
      exact (Finset.sum_le_sum h6).trans (by simp)
    have hm8_le : m ≤ 8 := by lia
    have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by
      omega
    have hno_c : ∀ c, A.card = 7 * c → ¬ 7 ∣ c → 24 < 7 * c → ¬ c ∣ 24 → False := by
      intro c hc hnc hlt hnd
      have : NeZero (2 ^ 3 * 3) := ⟨by norm_num⟩
      have : Fact (Nat.Prime 7) := ⟨by decide⟩
      have hd := card_dvd_of_twoDigits (N := 1176) (p := 7) (b := 2 ^ 3 * 3) (c := c)
        (by norm_num) (by norm_num) (by norm_num) h hc hnc (by norm_num; exact hlt)
        (fugledeOnClock_of_card_primeFactors_le_two (by decide +kernel))
      exact hnd hd
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact htwentyOne h (by lia)
    · exact exists_isTiling_of_card_eq_fortyTwo_1176 h (by lia)
    · exact (hno_c 9 (by lia) (by norm_num) (by norm_num) (by norm_num)).elim
    · exact exists_isTiling_of_card_eq_eightyFour_1176 h (by lia)
    · exact (hno_c 15 (by lia) (by norm_num) (by norm_num) (by norm_num)).elim
    · exact (hno_c 18 (by lia) (by norm_num) (by norm_num) (by norm_num)).elim

end TilingCanons
