module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralCoprimeFactor

/-!
# A common complement of the sets with one spectrum, for one prime

Let `n = p ^ a * r` with `p` a prime that does not divide `r`, let `j ≤ a`, and let `Y₀` be a set
of `ℤ/n`. There is a set `D` with `|D| r p ^ j = n` such that no set `X` of size `r p ^ j` with
spectrum `Y₀` has a nonzero difference in common with `D` (`TilingCanons.complement_pow_mul`): so
`D` completes all of them to a tiling. It is used in `SpectralSharedComplement.lean`.

For any size of `Y₀` the same set packs with every set of spectrum `Y₀`, without filling the cycle
(`TilingCanons.exists_packing`, used in `SpectralHighDensity.lean`).

**The proof.** The size of `Y₀` is `r p ^ j`, so at most `j` of the `a` levels of `p` are there, and
at least `a - j` are missing. `D` is the standard set of PaperLib (`spectrumStandardSet`) on
`a - j` missing levels: each of its nonzero differences has the order `p ^ i` of one of them, and
such a difference in `X` would put level `i` in `Y₀`.

**Source.** The use of a common complement is that of A. Uyar, *Fuglede's conjecture on cyclic
groups of orders p^n m and p^n q^a m*, preprint (not refereed), doi:10.5281/zenodo.25109611,
Proposition 7 pp. 7-8, there from his Theorem A. The standard sets are those of
E. M. Coven, A. Meyerowitz, *Tiling the integers with translates of one finite set*, J. Algebra
212 (1999) 161-174, proof of Theorem A.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

/-- **A tiling from injective sums.** If `|A| |T| = M` and `a + t` determines `a`, then `A ⊕ T`. -/
theorem isTiling_of_card_of_inj {M : ℕ} [NeZero M] {A T : Finset (ZMod M)}
    (hcard : A.card * T.card = M)
    (hinj : ∀ a ∈ A, ∀ a' ∈ A, ∀ t ∈ T, ∀ t' ∈ T, a + t = a' + t' → a = a') : IsTiling A T := by
  classical
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp [hcard]⟩
  rintro ⟨⟨a, ha⟩, t, ht⟩ ⟨⟨a', ha'⟩, t', ht'⟩ heq
  obtain rfl := hinj a ha a' ha' t ht t' ht' heq
  exact Prod.ext rfl (Subtype.ext (add_left_cancel heq))

/-- **A set that packs with every set of spectrum `Y₀`.** On `n = p ^ a * r` pulses, `p` a prime
that does not divide `r`, let `p ^ (j + 1)` not divide the size of `Y₀`, `j ≤ a`. There is a set `D`
of `p ^ (a - j)` elements that has no nonzero difference in common with a set of spectrum `Y₀`. -/
theorem exists_packing {n p a r j : ℕ} [NeZero n] (hn : n = p ^ a * r) (hp : p.Prime)
    (hr : ¬ p ∣ r) (hj : j ≤ a) {Y₀ : Finset (ZMod n)} (hY : ¬ p ^ (j + 1) ∣ Y₀.card) :
    ∃ D : Finset (ZMod n), D.card = p ^ (a - j) ∧
      ∀ X : Finset (ZMod n), ZMod.IsSpectralPair X Y₀ →
        ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ d₁ ∈ D, ∀ d₂ ∈ D, x₁ - x₂ = d₁ - d₂ → x₁ = x₂ := by
  classical
  have hr0 : r ≠ 0 := fun h => hr (h ▸ dvd_zero p)
  subst hn
  -- `a - j` levels, missing in `Y₀`
  obtain ⟨T, hTI, hTc, hT⟩ : ∃ T ⊆ Finset.Icc 1 a, T.card = a - j ∧
      ∀ i ∈ T, ¬ cyclotomic (p ^ i) ℤ ∣ setMaskPoly Y₀ := by
    have hc := Finset.card_sdiff_add_card_eq_card (s := levels p a Y₀) (t := Finset.Icc 1 a)
      (Finset.filter_subset _ _)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    have hle : (levels p a Y₀).card ≤ j := by
      by_contra hlt
      exact hY ((pow_dvd_pow p (by lia)).trans
        (pow_card_levels_dvd hp (dvd_mul_right _ _ : p ^ a ∣ p ^ a * r) Y₀))
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq
      (show a - j ≤ (Finset.Icc 1 a \ levels p a Y₀).card by lia)
    exact ⟨T, hT.trans Finset.sdiff_subset, hTc, fun i hi h =>
      (Finset.mem_sdiff.1 (hT hi)).2 (mem_levels.2
        ⟨Finset.mem_Icc.1 (Finset.mem_sdiff.1 (hT hi)).1, h⟩)⟩
  have hinj : Set.InjOn (fun i => p ^ (a + 1 - i)) (T : Set ℕ) := fun i hi k hk h => by
    have h1 := Finset.mem_Icc.1 (hTI hi)
    have h2 := Finset.mem_Icc.1 (hTI hk)
    have := Nat.pow_right_injective hp.two_le h
    lia
  have hS : T.image (fun i => p ^ (a + 1 - i)) ⊆ (p ^ a * r).divisors.filter IsPrimePow := fun s hs => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
    have := Finset.mem_Icc.1 (hTI hi)
    exact Finset.mem_filter.2 ⟨Nat.mem_divisors.2
      ⟨(pow_dvd_pow p (by lia)).trans (dvd_mul_right _ _), NeZero.ne _⟩,
      hp.isPrimePow.pow (by lia)⟩
  refine ⟨spectrumStandardSet _ (T.image fun i => p ^ (a + 1 - i)), ?_,
    fun X hX x₁ hx₁ x₂ hx₂ d₁ hd₁ d₂ hd₂ hxd => ?_⟩
  · rw [card_spectrumStandardSet hS, Finset.prod_image hinj, Finset.prod_congr rfl fun i hi =>
      hp.pow_minFac (by have := Finset.mem_Icc.1 (hTI hi); lia), Finset.prod_const, hTc]
  · by_contra hne
    have hdvd := cyclotomic_dvd_of_isSpectralPair hX.symm hx₁ hx₂ hne
    obtain ⟨-, hall⟩ := mem_of_mem_divSet_standard
      (mem_divSet_iff.2 ⟨d₁, hd₁, d₂, hd₂, by rw [← hxd]⟩ :
        Nat.gcd (x₁ - x₂).val (p ^ a * r) ∈ divSet (spectrumStandardSet _ _))
    have hall' := fun {q : ℕ} (hq : q.Prime) (v : ℕ) h1 h2 (h3 : q ^ (v + 1) ∣ p ^ a * r) =>
      Finset.mem_image.1 (hall q (Nat.mem_primeFactors.2
        ⟨hq, (dvd_pow_self q v.succ_ne_zero).trans h3, NeZero.ne _⟩) v h1 h2 h3)
    -- outside `p`, the gcd has the whole power of the prime
    have hrg : r ∣ Nat.gcd (x₁ - x₂).val (p ^ a * r) :=
      (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun q k hq => by
        induction k with
        | zero => simp
        | succ k ih =>
          intro h1
          by_contra h2
          obtain ⟨i, hi, he⟩ := hall' hq k (ih ((pow_dvd_pow q k.le_succ).trans h1)) h2
            (h1.mul_left _)
          have := Finset.mem_Icc.1 (hTI hi)
          exact hr ((he ▸ dvd_pow_self p (by lia)).trans h1)
    obtain ⟨v, hv, hg, hq⟩ := exists_gcd_eq_of_dvd hp (Nat.pos_of_ne_zero hr0) (sub_ne_zero.2 hne)
      (hrg.trans (Nat.gcd_dvd_left _ _))
    obtain ⟨i, hi, he⟩ := hall' hp v (hg ▸ dvd_mul_right _ _) (fun h => hr
      (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos v) (by rwa [hg, pow_succ] at h)))
      ((pow_dvd_pow p hv).trans (dvd_mul_right _ _))
    have h1 := Finset.mem_Icc.1 (hTI hi)
    have h2 := Nat.pow_right_injective hp.two_le he
    rw [hq, show a - v = i by lia] at hdvd
    exact hT i hi hdvd

/-- **A common complement.** On `n = p ^ a * r` pulses, `p` a prime that does not divide `r`, all
the sets of size `r * p ^ j` with spectrum `Y₀` have a common complement `D`. -/
theorem complement_pow_mul {n p a r j : ℕ} [NeZero n] (hn : n = p ^ a * r) (hp : p.Prime)
    (hr : ¬ p ∣ r) (hj : j ≤ a) (Y₀ : Finset (ZMod n)) :
    ∃ D : Finset (ZMod n), D.card * (r * p ^ j) = n ∧
      ∀ X : Finset (ZMod n), ZMod.IsSpectralPair X Y₀ → X.card = r * p ^ j →
        ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ d₁ ∈ D, ∀ d₂ ∈ D, x₁ - x₂ = d₁ - d₂ → x₁ = x₂ := by
  have hcard : p ^ (a - j) * (r * p ^ j) = n := by
    rw [hn, mul_left_comm, ← pow_add, Nat.sub_add_cancel hj, mul_comm]
  by_cases hY : Y₀.card = r * p ^ j
  · obtain ⟨D, hD, h⟩ := exists_packing (Y₀ := Y₀) hn hp hr hj (by
      rw [hY, pow_succ', Nat.mul_dvd_mul_iff_right (pow_pos hp.pos j)]
      exact hr)
    exact ⟨D, by rw [hD, hcard], fun X hX _ => h X hX⟩
  · obtain ⟨D, -, hD⟩ := Finset.exists_subset_card_eq
      (show p ^ (a - j) ≤ (Finset.univ : Finset (ZMod n)).card by
        rw [Finset.card_univ, ZMod.card]
        exact Nat.le_of_dvd (NeZero.pos n) ⟨_, hcard.symm⟩)
    exact ⟨D, by rw [hD, hcard], fun X hX hXc => absurd (hX.card_eq.symm.trans hXc) hY⟩

end TilingCanons
