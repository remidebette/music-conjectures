module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralOneHundredEighty
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPairCounts
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralThreeHundredSixtyTree

/-!
# Fuglede's conjecture on 360 pulses

On a pulse cycle of `360 = 2³ · 3² · 5` pulses, a nonempty rhythm tiles if and only if it is
spectral (`TilingCanons.fugledeOnClock_threeHundredSixty`).

To our knowledge, 360 is the first cyclic order outside the families proved in the literature
listed in `notes/problems/fuglede-dim-1.md`.

**The proof**, by the number `k` of onsets of a spectral rhythm `A`:

1. `3 ∤ k` or `5 ∤ k`: that odd prime power is removed, leaving two primes (`ℤ/40` or `ℤ/72`),
   settled by `SpectralUnusedPrimePower.lean` and `SpectralTwoPrimes.lean`.
2. `40 ∣ k`, `45 ∣ k`, or `72 ∣ k`: the classes modulo that cofactor give (T1) and (T2)
   (`SpectralCofactorClasses.lean`).
3. `k = 15`: the size is odd (`3¹ · 5` on `2³ · 3² · 5`), settled by `SpectralOddSize.lean`.
4. `k = 60`: one base-3 digit is erased (`SpectralTwoDigitsTiling.lean`), and two points of
   `ℤ/40` complete every set of size 20 with a given spectrum (`SpectralCommonComplement.lean`).
5. `k = 30`: by the numbers of pairs of each order, in 22,811 cases, each closed by a combination
   of linear inequalities (`SpectralPairTree.lean`, with the tree of
   `SpectralThreeHundredSixtyTree.lean`).
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

theorem primeFactors_threeHundredSixty : Nat.primeFactors 360 = {2, 3, 5} := by decide +kernel

/-- **60 onsets on 360 pulses.** -/
theorem exists_isTiling_of_card_eq_sixty {A B : Finset (ZMod 360)} (h : ZMod.IsSpectralPair A B)
    (hA : A.card = 60) : ∃ C, IsTiling A C := by
  have : NeZero (2 ^ 3 * 5) := ⟨by norm_num⟩
  exact exists_isTiling_of_twoDigits_of_eq (p := 3) (b := 2 ^ 3 * 5) (c := 20) (by norm_num)
    (by norm_num) (by norm_num) h (by lia) (by norm_num) (by norm_num)
    (complement_pow_mul (p := 2) (a := 3) (r := 5) (j := 2) rfl Nat.prime_two (by norm_num)
      (by norm_num))

/-- **30 onsets on 360 pulses.** -/
theorem exists_isTiling_of_card_eq_thirty_360 {A B : Finset (ZMod 360)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 30) : ∃ C, IsTiling A C :=
  have : NeZero ThreeHundredSixty.cycle.n := ⟨by decide⟩
  ThreeHundredSixty.cycle.exists_isTiling_of_check ThreeHundredSixty.cycle_valid
    ThreeHundredSixty.data_compiled ThreeHundredSixty.tree_check h hA

/-- **Fuglede's conjecture on 360 pulses.** -/
theorem fugledeOnClock_threeHundredSixty : FugledeOnClock 360 := by
  intro A hA
  constructor
  · rintro ⟨B, hB⟩
    exact (isSpectral_of_isTiling_of_card_sq_primeFactors_le_two
      (by rw [primeFactors_threeHundredSixty]; decide) hB).1
  · intro hs
    obtain ⟨B, h⟩ := ZMod.isSpectral_iff.1 ((isSpectral_iff_zmod_isSpectral A).1 hs)
    have hk : A.card ≤ 360 := (Finset.card_le_univ _).trans (by rw [ZMod.card])
    by_cases h3 : 3 ∣ A.card
    swap
    · have : NeZero (2 ^ 3 * 5) := ⟨by norm_num⟩
      exact exists_isTiling_of_not_dvd_card_pow (p := 3) (e := 2) (b := 2 ^ 3 * 5) (by norm_num)
        Nat.prime_three (by norm_num) (by norm_num) (fugledeOnClock_of_card_primeFactors_le_two
          (by decide +kernel)) hA h h3
    by_cases h5 : 5 ∣ A.card
    swap
    · have : NeZero (2 ^ 3 * 3 ^ 2) := ⟨by norm_num⟩
      exact exists_isTiling_of_not_dvd_card_pow (p := 5) (e := 1) (b := 2 ^ 3 * 3 ^ 2) (by norm_num)
        Nat.prime_five (by norm_num) (by norm_num) (fugledeOnClock_of_card_primeFactors_le_two
          (by decide +kernel)) hA h h5
    by_cases h40 : 40 ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := 3) (k := 2) (r := 40) (by norm_num)
        Nat.prime_three (by norm_num) (by norm_num) hA h h40
    by_cases h45 : 45 ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := 2) (k := 3) (r := 45) (by norm_num)
        Nat.prime_two (by norm_num) (by norm_num) hA h h45
    by_cases h72 : 72 ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := 5) (k := 1) (r := 72) (by norm_num)
        Nat.prime_five (by norm_num) (by norm_num) hA h h72
    have hpos := hA.card_pos
    have hcases : A.card = 15 ∨ A.card = 30 ∨ A.card = 60 := by
      have h15 : 15 ∣ A.card := (show Nat.Coprime 3 5 by norm_num).mul_dvd_of_dvd_of_dvd h3 h5
      obtain ⟨m, hm⟩ := h15
      have hm_le : m ≤ 24 := by lia
      have hm_pos : 0 < m := by lia
      have hm8 : ¬ 8 ∣ m := fun ⟨u, hu⟩ => h40 ⟨3 * u, by rw [hm, hu]; ring⟩
      have hm3 : ¬ 3 ∣ m := fun ⟨u, hu⟩ => h45 ⟨u, by rw [hm, hu]; ring⟩
      have hm24 : ¬ 24 ∣ m := fun ⟨u, hu⟩ => h72 ⟨5 * u, by rw [hm, hu]; ring⟩
      by_cases h2 : 2 ∣ m
      · -- Since `9 ∤ A.card`, each class modulo 40 holds at most 3 points, so `A.card ≤ 120`.
        have h9A : ¬ 9 ∣ A.card := fun h9 => h45 ((show Nat.Coprime 5 9 by norm_num).mul_dvd_of_dvd_of_dvd h5 h9)
        have : NeZero (3 ^ 2 * 40) := ⟨by norm_num⟩
        have h120 : A.card ≤ 120 := by
          have h4 := card_eq_sum_class_of_dvd (show 40 ∣ 360 by norm_num) B
          have h6 : ∀ y ∈ Finset.range 40, (B.filter fun b => b.val % 40 = y).card ≤ 3 := by
            intro y _
            refine (card_class_le (p := 3) (k := 2) (r := 40) Nat.prime_three (by norm_num)
              (by norm_num) h y).trans ?_
            have h7 := pow_card_levels_dvd (n := 360) (k := 2) Nat.prime_three (by norm_num) A
            by_contra h8
            have h10 : 2 ≤ (levels 3 2 A).card := by
              by_contra h11
              exact h8 ((Nat.pow_le_pow_right (by norm_num) (by lia : _ ≤ 1)).trans (by norm_num))
            exact h9A ((pow_dvd_pow 3 h10).trans h7)
          rw [h.card_eq, h4]
          exact (Finset.sum_le_sum h6).trans (by simp)
        have hm8_le : m ≤ 8 := by lia
        have hval : m = 2 ∨ m = 4 := by
          obtain ⟨t, rfl⟩ := h2
          have : t = 1 ∨ t = 2 := by
            have ht4 : t ≤ 4 := by omega
            have ht3 : t ≠ 3 := fun h3 => hm3 (by omega)
            have ht4' : t ≠ 4 := fun h4 => hm8 (by omega)
            omega
          rcases this with rfl | rfl <;> simp
        rcases hval with rfl | rfl
        · right; left; lia
        · right; right; lia
      · -- Odd size: `2 ∤ A.card`, so `A.card ≤ 45`.
        have h2A : ¬ 2 ∣ A.card := by
          rw [hm]; intro hd; rcases Nat.prime_two.dvd_mul.1 hd with h' | h' <;> omega
        have h45le := card_le_of_not_dvd (p := 2) (k := 3) (r := 45) (by norm_num) Nat.prime_two
          (by norm_num) (by norm_num) h h2A
        rw [← h.card_eq, hm] at h45le
        have : m = 1 := by omega
        left; lia
    rcases hcases with h15 | h30 | h60
    · exact exists_isTiling_of_card_eq_pow_mul (e := 3) (p := 3) (n := 1) (q := 5)
        Nat.prime_three Nat.prime_five (by norm_num) (by norm_num) h h15
    · exact exists_isTiling_of_card_eq_thirty_360 h h30
    · exact exists_isTiling_of_card_eq_sixty h h60

end TilingCanons
