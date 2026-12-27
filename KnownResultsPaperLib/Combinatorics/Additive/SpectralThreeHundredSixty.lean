module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralOneHundredEighty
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
4. `k = 60`: one base-3 digit is erased (`SpectralDigitTiling.lean`), and two points of
   `ℤ/40` complete every set of size 20 with a given spectrum (`SpectralCommonComplement.lean`).
5. `k = 30`: by the numbers of pairs of each order, in 22,811 cases, each closed by a combination
   of linear inequalities (`SpectralPairTree.lean`, with the tree of
   `SpectralThreeHundredSixtyTree.lean`).

Step 5 is a case of a theorem of the Lean project `Er1c0v0/fuglede-cyclic-lean`
(`Fuglede.all_powers_common`: sets of `p q r` elements of `ℤ/p^a q^b r^n`), by another proof; nothing is
taken from it.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

/-- **60 onsets on 360 pulses.** -/
theorem exists_isTiling_of_card_eq_sixty {A B : Finset (ZMod 360)} (h : ZMod.IsSpectralPair A B)
    (hA : A.card = 60) : ∃ C, IsTiling A C := by
  have : NeZero (2 ^ 3 * 5) := ⟨by norm_num⟩
  exact (hasCommonComplement_of_card_eq_pow_mul (p := 3) (a := 2) (v := 1) (b := 2 ^ 3 * 5) (c := 20) (by norm_num)
    Nat.prime_three (by norm_num) (by norm_num)
    (hasCommonComplements_of_card_primeFactors_le_two (by decide +kernel)) (h.card_eq.symm.trans hA)
    (by norm_num) (by norm_num)).exists_isTiling (Finset.card_pos.1 (by lia)) h

/-- **30 onsets on 360 pulses.** -/
theorem exists_isTiling_of_card_eq_thirty_360 {A B : Finset (ZMod 360)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 30) : ∃ C, IsTiling A C :=
  have : NeZero ThreeHundredSixty.cycle.n := ⟨by decide⟩
  ThreeHundredSixty.cycle.exists_isTiling_of_check ThreeHundredSixty.cycle_valid
    ThreeHundredSixty.data_compiled ThreeHundredSixty.tree_check h hA

/-- **Fuglede's conjecture on 360 pulses.** -/
theorem fugledeOnClock_threeHundredSixty : FugledeOnClock 360 := by
  refine fugledeOnClock_of_spectral_of_sq (by decide +kernel) fun A B hA h => ?_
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
  -- a class modulo 40 holds at most 3 onsets, and one modulo 45 at most 1 if the size is odd
  have h120 := h.card_eq ▸ card_le_of_not_pow_dvd (p := 3) (k := 2) (r := 40) (v := 1)
    (by norm_num) Nat.prime_three (by norm_num) (by norm_num) h (by lia)
  have hodd := fun h2 : ¬ 2 ∣ A.card => h.card_eq ▸ card_le_of_not_dvd (p := 2) (k := 3) (r := 45)
    (by norm_num) Nat.prime_two (by norm_num) (by norm_num) h h2
  obtain h15 | h30 | h60 : A.card = 15 ∨ A.card = 30 ∨ A.card = 60 := by lia
  · exact exists_isTiling_of_card_eq_pow_mul (e := 3) (p := 3) (n := 1) (q := 5)
      Nat.prime_three Nat.prime_five (by norm_num) (by norm_num) h h15
  · exact exists_isTiling_of_card_eq_thirty_360 h h30
  · exact exists_isTiling_of_card_eq_sixty h h60

end TilingCanons
