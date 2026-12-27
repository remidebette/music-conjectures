module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralCommonComplement
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralTwoDigitsTiling
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralTwoPrimes

/-!
# Fuglede's conjecture on 90 pulses, and the spectral rhythms of 30 onsets on 180 pulses

* `TilingCanons.fugledeOnClock_ninety`: on a pulse cycle of `90 = 2·3²·5` pulses, a nonempty
  rhythm tiles if and only if it is spectral.
* `TilingCanons.exists_isTiling_of_card_eq_thirty`: on `180 = 2²·3²·5` pulses, a spectral rhythm
  of 30 onsets tiles. The other sizes of 180 pulses are in `SpectralOneHundredEighty.lean`.

**Sources.** 90 is of the form `p^n q r`: T. Zhang, *A group ring approach to Fuglede's conjecture
in cyclic groups*, Combinatorica 44 (2024) 393-416, Theorem 1.2, p. 2 of arXiv:2210.15174v2. The
proof here follows instead A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n
q^a m*, preprint (not refereed), doi:10.5281/zenodo.25109611, §§3-4 pp. 5-8 (Proposition 7 pp.
7-8), for the sizes `p c` with `p ∤ c` and `b < p c` (`SpectralTwoDigitsTiling.lean`): 15 onsets on
90 (`p = 3`, `b = 10`), 30 onsets on 180 (`p = 3`, `b = 20`). The other sizes on 90 follow from the
removal of an odd prime (`SpectralUnusedPrimePower.lean`) and from the classes modulo a cofactor
(`SpectralCofactorClasses.lean`). The common complements in `ℤ/10` and `ℤ/20` are those of
`SpectralCommonComplement.lean`, for the prime 2.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

/-- The same as `exists_isTiling_of_twoDigits` on a pulse cycle of `N = p ^ 2 * b` pulses. -/
theorem exists_isTiling_of_twoDigits_of_eq {N p b c : ℕ} [NeZero N] [Fact p.Prime] [NeZero b]
    (hN : N = p ^ (1 + 1) * b) (hpb : p.Coprime b) (hp2 : p ≠ 2) {A B : Finset (ZMod N)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = p * c) (hc : ¬ p ∣ c) (hb : b < p * c)
    (hD : ∀ Y₀ : Finset (ZMod b), ∃ D : Finset (ZMod b), D.card * c = b ∧
      ∀ X : Finset (ZMod b), ZMod.IsSpectralPair X Y₀ → X.card = c →
        ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ d₁ ∈ D, ∀ d₂ ∈ D, x₁ - x₂ = d₁ - d₂ → x₁ = x₂) :
    ∃ T, IsTiling A T := by
  subst hN
  exact exists_isTiling_of_twoDigits hpb hp2 h hA hc hb hD

/-- **Spectral rhythms of 30 onsets on 180 pulses tile.** -/
theorem exists_isTiling_of_card_eq_thirty {A B : Finset (ZMod 180)} (h : ZMod.IsSpectralPair A B)
    (hA : A.card = 30) : ∃ T, IsTiling A T := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact exists_isTiling_of_twoDigits_of_eq (p := 3) (b := 20) (c := 10) (by norm_num)
    (by norm_num) (by norm_num) h (by rw [hA]) (by norm_num) (by norm_num)
    (complement_pow_mul (p := 2) (a := 2) (r := 5) (j := 1) (by norm_num) Nat.prime_two
      (by norm_num) (by norm_num))

/-- If `p ^ (v + 1)` does not divide the size of a spectral set, it has at most `p ^ v` elements for
each class modulo the cofactor of `p`. -/
theorem card_le_of_not_pow_dvd {N p k r v : ℕ} [NeZero N] (hN : N = p ^ k * r) (hp : p.Prime)
    (hr : 0 < r) (hpr : p.Coprime r) {A B : Finset (ZMod N)} (h : ZMod.IsSpectralPair A B)
    (hk : ¬ p ^ (v + 1) ∣ A.card) : B.card ≤ p ^ v * r := by
  subst hN
  have h0 : (levels p k A).card ≤ v := by
    by_contra h0
    exact hk ((pow_dvd_pow p (by lia)).trans (pow_card_levels_dvd hp (dvd_mul_right _ _) A))
  rw [card_eq_sum_class (dvd_mul_left _ _) B]
  refine (Finset.sum_le_sum fun y _ => (card_class_le hp hr hpr h y).trans
    (Nat.pow_le_pow_right hp.pos h0)).trans ?_
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

/-- A spectral set whose size is prime to `p` has at most as many elements as the cofactor. -/
theorem card_le_of_not_dvd {N p k r : ℕ} [NeZero N] (hN : N = p ^ k * r) (hp : p.Prime)
    (hr : 0 < r) (hpr : p.Coprime r) {A B : Finset (ZMod N)} (h : ZMod.IsSpectralPair A B)
    (hk : ¬ p ∣ A.card) : B.card ≤ r := by
  simpa using card_le_of_not_pow_dvd (v := 0) hN hp hr hpr h (by simpa using hk)

/-- **Fuglede's conjecture on 90 pulses.** -/
theorem fugledeOnClock_ninety : FugledeOnClock 90 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine fugledeOnClock_of_spectral_of_sq (by decide +kernel) fun A B hA h => ?_
  by_cases h3 : 3 ∣ A.card
  swap
  · exact exists_isTiling_of_not_dvd_card_pow (p := 3) (e := 2) (b := 10) (by norm_num)
      Nat.prime_three (by norm_num) (by norm_num)
      (fugledeOnClock_of_card_primeFactors_le_two (by decide +kernel)) hA h h3
  by_cases h5 : 5 ∣ A.card
  swap
  · exact exists_isTiling_of_not_dvd_card (p := 5) (b := 18) (by norm_num) Nat.prime_five
      (by norm_num) (by norm_num)
      (fugledeOnClock_of_card_primeFactors_le_two (by decide +kernel)) hA h h5
  by_cases h45 : 45 ∣ A.card
  · exact exists_isTiling_of_dvd_card_of_eq (p := 2) (k := 1) (r := 45) (by norm_num)
      Nat.prime_two (by norm_num) (by norm_num) hA h h45
  by_cases h10 : 10 ∣ A.card
  · exact exists_isTiling_of_dvd_card_of_eq (p := 3) (k := 2) (r := 10) (by norm_num)
      Nat.prime_three (by norm_num) (by norm_num) hA h h10
  -- a class modulo 10 holds at most 3 onsets, so 15 onsets are left
  have hle := h.card_eq ▸ card_le_of_not_pow_dvd (p := 3) (k := 2) (r := 10) (v := 1) (by norm_num)
    Nat.prime_three (by norm_num) (by norm_num) h (by lia)
  have hpos := hA.card_pos
  exact exists_isTiling_of_twoDigits_of_eq (p := 3) (b := 10) (c := 5) (by norm_num)
    (by norm_num) (by norm_num) h (by lia) (by norm_num) (by norm_num)
    (complement_pow_mul (p := 2) (a := 1) (r := 5) (j := 0) (by norm_num) Nat.prime_two
      (by norm_num) (by norm_num))

end TilingCanons
