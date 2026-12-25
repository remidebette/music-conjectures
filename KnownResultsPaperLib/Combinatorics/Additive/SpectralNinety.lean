module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralTwoDigitsTiling
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralThreePrimes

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
(`SpectralCofactorClasses.lean`). The common complements in `ℤ/10` and `ℤ/20` are proved here: `{0,
5}` in `ℤ/10`; `{0, 5}` or `{0, 10}` in `ℤ/20`, as level 1 of the spectrum for the prime 2 is there
or not (Uyar's Theorem A on `ℤ/20`, there in general).
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

/-- A vanishing sum of a set at `ξ` puts `Φ` of the order of `ξ` in its mask. -/
theorem cyclotomic_dvd_of_sum_eq_zero {n : ℕ} [NeZero n] {Y : Finset (ZMod n)} {ξ : ZMod n}
    (h : ∑ y ∈ Y, stdAddChar (y * ξ) = 0) :
    cyclotomic (n / Nat.gcd (-ξ).val n) ℤ ∣ setMaskPoly Y := by
  rw [← sum_stdAddChar_neg_eq_zero_iff]
  simpa using h

theorem dvd_card_of_cyclotomic_prime_dvd {n q : ℕ} [NeZero n] (hq : q.Prime)
    {Y : Finset (ZMod n)} (h : cyclotomic q ℤ ∣ setMaskPoly Y) : q ∣ Y.card := by
  have hev := Polynomial.eval_dvd (x := (1 : ℤ)) h
  have := Fact.mk hq
  rw [eval_one_cyclotomic_prime, eval_one_setMaskPoly] at hev
  exact_mod_cast hev

/-- **The common complement in `ℤ/10`.** Every set of size 5 with a spectrum tiles with
`{0, 5}`. -/
theorem complement_ten (Y₀ : Finset (ZMod 10)) :
    ∃ D : Finset (ZMod 10), D.card * 5 = 10 ∧
      ∀ X : Finset (ZMod 10), ZMod.IsSpectralPair X Y₀ → X.card = 5 →
        ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ d₁ ∈ D, ∀ d₂ ∈ D, x₁ - x₂ = d₁ - d₂ → x₁ = x₂ := by
  refine ⟨{0, 5}, by decide, fun X hX hXc x₁ hx₁ x₂ hx₂ d₁ hd₁ d₂ hd₂ hxd => ?_⟩
  by_contra hne
  have hsum := hX.symm.sum_stdAddChar_sub_eq_zero hx₁ hx₂ hne
  have hY : Y₀.card = 5 := by rw [← hX.card_eq, hXc]
  have h5 : x₁ - x₂ = 5 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd₁ hd₂
    rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
    · exact absurd (sub_eq_zero.1 (by rw [hxd]; decide)) hne
    · rw [hxd]; decide
    · rw [hxd]; decide
    · exact absurd (sub_eq_zero.1 (by rw [hxd]; decide)) hne
  rw [h5] at hsum
  have h2 := cyclotomic_dvd_of_sum_eq_zero hsum
  rw [show 10 / Nat.gcd (-(5 : ZMod 10)).val 10 = 2 by decide] at h2
  have := dvd_card_of_cyclotomic_prime_dvd Nat.prime_two h2
  rw [hY] at this
  exact absurd this (by decide)

/-- **A common complement of two points.** Let 4 divide `n` and not `c`, let `u` have order 4 and
`v` order 2 in `ℤ/n`. Every set of size `c` with spectrum `Y₀` has no difference in common with
`{0, u}` if level 1 of `Y₀` for the prime 2 is there, and with `{0, v}` if not. -/
theorem complement_of_order_four {n c : ℕ} [NeZero n] (h4n : 4 ∣ n) (hc : ¬ 4 ∣ c)
    (hcn : 2 * c = n) {u v : ZMod n} (hu0 : 0 ≠ u) (hv0 : 0 ≠ v)
    (hu : n / Nat.gcd (-(0 - u)).val n = 4)
    (hu' : n / Nat.gcd (-(u - 0)).val n = 4) (hv : n / Nat.gcd (-v).val n = 2) (hvv : 0 - v = v)
    (Y₀ : Finset (ZMod n)) :
    ∃ D : Finset (ZMod n), D.card * c = n ∧
      ∀ X : Finset (ZMod n), ZMod.IsSpectralPair X Y₀ → X.card = c →
        ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ d₁ ∈ D, ∀ d₂ ∈ D, x₁ - x₂ = d₁ - d₂ → x₁ = x₂ := by
  classical
  by_cases h10 : ∑ y ∈ Y₀, stdAddChar (y * v) = 0
  · refine ⟨{0, u}, by rw [Finset.card_pair hu0, hcn],
      fun X hX hXc x₁ hx₁ x₂ hx₂ d₁ hd₁ d₂ hd₂ hxd => ?_⟩
    by_contra hne
    have hsum := hX.symm.sum_stdAddChar_sub_eq_zero hx₁ hx₂ hne
    have hY : Y₀.card = c := by rw [← hX.card_eq, hXc]
    have h2 := cyclotomic_dvd_of_sum_eq_zero h10
    rw [hv] at h2
    have h4 : cyclotomic 4 ℤ ∣ setMaskPoly Y₀ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd₁ hd₂
      rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
      · exact absurd (sub_eq_zero.1 (by rw [hxd, sub_self])) hne
      · rw [hxd] at hsum
        have := cyclotomic_dvd_of_sum_eq_zero hsum
        rwa [hu] at this
      · rw [hxd] at hsum
        have := cyclotomic_dvd_of_sum_eq_zero hsum
        rwa [hu'] at this
      · exact absurd (sub_eq_zero.1 (by rw [hxd, sub_self])) hne
    have hsub : ({2, 4} : Finset ℕ) ⊆ primePowCyclotomicDivisors Y₀ := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact mem_primePowCyclotomicDivisors_iff.2
          ⟨(by norm_num : 2 ∣ 4).trans h4n, Nat.prime_two.isPrimePow, h2⟩
      · exact mem_primePowCyclotomicDivisors_iff.2
          ⟨h4n, ⟨2, 2, Nat.prime_two.prime, by norm_num, rfl⟩, h4⟩
    have h1 := (Finset.prod_dvd_prod_of_subset _ _ Nat.minFac hsub).trans (prod_minFac_dvd_card Y₀)
    rw [hY, show ∏ s ∈ ({2, 4} : Finset ℕ), Nat.minFac s = 4 by decide] at h1
    exact hc h1
  · refine ⟨{0, v}, by rw [Finset.card_pair hv0, hcn],
      fun X hX hXc x₁ hx₁ x₂ hx₂ d₁ hd₁ d₂ hd₂ hxd => ?_⟩
    by_contra hne
    have hsum := hX.symm.sum_stdAddChar_sub_eq_zero hx₁ hx₂ hne
    have h10' : x₁ - x₂ = v := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd₁ hd₂
      rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
      · exact absurd (sub_eq_zero.1 (by rw [hxd, sub_self])) hne
      · rw [hxd, hvv]
      · rw [hxd, sub_zero]
      · exact absurd (sub_eq_zero.1 (by rw [hxd, sub_self])) hne
    rw [h10'] at hsum
    exact h10 hsum

/-- **The common complement in `ℤ/20`.** Every set of size 10 with spectrum `Y₀` tiles with
`{0, 5}` if level 1 of `Y₀` for the prime 2 is there, and with `{0, 10}` if not. -/
theorem complement_twenty (Y₀ : Finset (ZMod 20)) :
    ∃ D : Finset (ZMod 20), D.card * 10 = 20 ∧
      ∀ X : Finset (ZMod 20), ZMod.IsSpectralPair X Y₀ → X.card = 10 →
        ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ d₁ ∈ D, ∀ d₂ ∈ D, x₁ - x₂ = d₁ - d₂ → x₁ = x₂ :=
  complement_of_order_four (u := 5) (v := 10) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) Y₀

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
    (by norm_num) (by norm_num) h (by rw [hA]) (by norm_num) (by norm_num) complement_twenty

/-- A spectral set whose size is prime to `p` has at most as many elements as the cofactor. -/
theorem card_le_of_not_dvd {N p k r : ℕ} [NeZero N] (hN : N = p ^ k * r) (hp : p.Prime)
    (hr : 0 < r) (hpr : p.Coprime r) {A B : Finset (ZMod N)} (h : ZMod.IsSpectralPair A B)
    (hk : ¬ p ∣ A.card) : B.card ≤ r := by
  subst hN
  have h0 : (levels p k A).card = 0 := by
    by_contra h0
    exact hk ((dvd_pow_self p h0).trans (pow_card_levels_dvd hp (dvd_mul_right _ _) A))
  rw [card_eq_sum_class hr B]
  calc ∑ y ∈ Finset.range r, (B.filter fun b => b.val % r = y).card
      ≤ ∑ _y ∈ Finset.range r, 1 := Finset.sum_le_sum fun y _ => by
        have := card_class_le hp hr hpr h y
        rwa [h0, pow_zero] at this
    _ = r := by simp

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
            complement_ten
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
