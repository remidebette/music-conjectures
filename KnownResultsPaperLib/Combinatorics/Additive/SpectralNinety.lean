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

private theorem primeFactors_ninety : Nat.primeFactors 90 = {2, 3, 5} := by
  rw [show (90 : ℕ) = 2 * 3 ^ 2 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors Nat.prime_two,
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three, Nat.Prime.primeFactors Nat.prime_five]
  decide

private theorem primeFactors_ten : Nat.primeFactors 10 = {2, 5} := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_five]
  decide

private theorem primeFactors_eighteen : Nat.primeFactors 18 = {2, 3} := by
  rw [show (18 : ℕ) = 2 * 3 ^ 2 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors Nat.prime_two, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
  decide

/-- **Fuglede's conjecture on 90 pulses.** -/
theorem fugledeOnClock_ninety : FugledeOnClock 90 := by
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro A hA
  constructor
  · rintro ⟨B, hB⟩
    exact (isSpectral_of_isTiling_of_card_sq_primeFactors_le_two
      (by rw [primeFactors_ninety]; decide) hB).1
  · intro hs
    obtain ⟨B, h⟩ := ZMod.isSpectral_iff.1 ((isSpectral_iff_zmod_isSpectral A).1 hs)
    have hk : A.card ≤ 90 := by
      calc A.card ≤ (Finset.univ : Finset (ZMod 90)).card := Finset.card_le_univ _
        _ = 90 := by rw [Finset.card_univ, ZMod.card]
    by_cases h3k : 3 ∣ A.card
    · by_cases h5k : 5 ∣ A.card
      · have h15 : 15 ∣ A.card := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3k h5k
        by_cases h45 : 45 ∣ A.card
        · exact exists_isTiling_of_dvd_card_of_eq (p := 2) (k := 1) (r := 45) (by norm_num)
            Nat.prime_two (by norm_num) (by norm_num) hA h h45
        by_cases h10 : 10 ∣ A.card
        · exact exists_isTiling_of_dvd_card_of_eq (p := 3) (k := 2) (r := 10) (by norm_num)
            Nat.prime_three (by norm_num) (by norm_num) hA h h10
        obtain ⟨m, hm⟩ := h15
        have hm6 : m ≤ 6 := by lia
        interval_cases m
        · exact absurd hm (by rw [Nat.mul_zero]; exact (Finset.card_pos.2 hA).ne')
        · exact exists_isTiling_of_twoDigits_of_eq (p := 3) (b := 10) (c := 5) (by norm_num)
            (by norm_num) (by norm_num) h (by rw [hm]) (by norm_num) (by norm_num)
            (complement_pow_mul (p := 2) (a := 1) (r := 5) (j := 0) (by norm_num) Nat.prime_two
              (by norm_num) (by norm_num))
        · exact absurd ⟨3, by rw [hm]⟩ h10
        · exact absurd ⟨1, by rw [hm]⟩ h45
        · exact absurd ⟨6, by rw [hm]⟩ h10
        · -- 75 onsets: no spectral set, the classes modulo 45 have at most one frequency
          have := card_le_of_not_dvd (N := 90) (p := 2) (k := 1) (r := 45) (by norm_num)
            Nat.prime_two (by norm_num) (by norm_num) h (by rw [hm]; norm_num)
          rw [← h.card_eq, hm] at this
          norm_num at this
        · exact absurd ⟨2, by rw [hm]⟩ h45
      · have : NeZero (18 : ℕ) := ⟨by norm_num⟩
        exact exists_isTiling_of_not_dvd_card_pow (N := 90) (p := 5) (e := 1) (b := 18)
          (by norm_num) Nat.prime_five (by norm_num) (by norm_num)
          (fugledeOnClock_of_card_primeFactors_le_two (by rw [primeFactors_eighteen]; decide)) hA h
          h5k
    · exact exists_isTiling_of_not_dvd_card_pow (N := 90) (p := 3) (e := 2) (b := 10)
        (by norm_num) Nat.prime_three (by norm_num) (by norm_num)
        (fugledeOnClock_of_card_primeFactors_le_two (by rw [primeFactors_ten]; decide)) hA h h3k

end TilingCanons
