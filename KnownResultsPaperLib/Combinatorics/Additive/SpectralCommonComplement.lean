module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralCoprimeFactor
public import PaperLib.Combinatorics.IntegerTiling.StandardSet

/-!
# A common complement of the sets with one spectrum, for one prime

Let `n = p ^ a * r` with `p` a prime that does not divide `r`, let `j ≤ a`, and let `Y₀` be a set
of `ℤ/n`. There is a set `D` with `|D| r p ^ j = n` such that no set `X` of size `r p ^ j` with
spectrum `Y₀` has a nonzero difference in common with `D` (`TilingCanons.complement_pow_mul`): so
`D` completes all of them to a tiling. It is what `SpectralTwoDigitsTiling.lean` asks for.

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

/-- **A common complement.** On `n = p ^ a * r` pulses, `p` a prime that does not divide `r`, all
the sets of size `r * p ^ j` with spectrum `Y₀` have a common complement `D`. -/
theorem complement_pow_mul {n p a r j : ℕ} [NeZero n] (hn : n = p ^ a * r) (hp : p.Prime)
    (hr : ¬ p ∣ r) (hj : j ≤ a) (Y₀ : Finset (ZMod n)) :
    ∃ D : Finset (ZMod n), D.card * (r * p ^ j) = n ∧
      ∀ X : Finset (ZMod n), ZMod.IsSpectralPair X Y₀ → X.card = r * p ^ j →
        ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ d₁ ∈ D, ∀ d₂ ∈ D, x₁ - x₂ = d₁ - d₂ → x₁ = x₂ := by
  classical
  have hr0 : r ≠ 0 := fun h => hr (h ▸ dvd_zero p)
  have hfac : n.factorization p = a := by
    rw [hn, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hr0, add_apply,
      hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hr,
      add_zero]
  -- `a - j` levels, missing in `Y₀` as soon as it is the spectrum of a set of size `r * p ^ j`
  obtain ⟨T, hTI, hTc, hT⟩ : ∃ T ⊆ Finset.Icc 1 a, T.card = a - j ∧ (Y₀.card = r * p ^ j →
      ∀ i ∈ T, ¬ cyclotomic (p ^ i) ℤ ∣ setMaskPoly Y₀) := by
    have hc := Finset.card_sdiff_add_card_eq_card (s := levels p a Y₀) (t := Finset.Icc 1 a)
      (Finset.filter_subset _ _)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    by_cases hY : Y₀.card = r * p ^ j
    · have hle : (levels p a Y₀).card ≤ j := by
        have h1 := pow_card_levels_dvd hp (hn ▸ dvd_mul_right _ _ : p ^ a ∣ n) Y₀
        rw [hY] at h1
        exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1
          (((Nat.Prime.coprime_iff_not_dvd hp).2 hr).pow_left _ |>.dvd_of_dvd_mul_left h1)
      obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq
        (show a - j ≤ (Finset.Icc 1 a \ levels p a Y₀).card by lia)
      exact ⟨T, hT.trans Finset.sdiff_subset, hTc, fun _ i hi h =>
        (Finset.mem_sdiff.1 (hT hi)).2 (mem_levels.2
          ⟨Finset.mem_Icc.1 (Finset.mem_sdiff.1 (hT hi)).1, h⟩)⟩
    · obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq
        (show a - j ≤ (Finset.Icc 1 a).card by simp)
      exact ⟨T, hT, hTc, fun h => absurd h hY⟩
  have hinj : Set.InjOn (fun i => p ^ (a + 1 - i)) (T : Set ℕ) := fun i hi k hk h => by
    have h1 := Finset.mem_Icc.1 (hTI hi)
    have h2 := Finset.mem_Icc.1 (hTI hk)
    have := Nat.pow_right_injective hp.two_le h
    lia
  have hS : T.image (fun i => p ^ (a + 1 - i)) ⊆ n.divisors.filter IsPrimePow := fun s hs => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
    have := Finset.mem_Icc.1 (hTI hi)
    exact Finset.mem_filter.2 ⟨Nat.mem_divisors.2
      ⟨(pow_dvd_pow p (by lia)).trans (hn ▸ dvd_mul_right _ _), NeZero.ne n⟩,
      hp.isPrimePow.pow (by lia)⟩
  refine ⟨spectrumStandardSet n (T.image fun i => p ^ (a + 1 - i)), ?_,
    fun X hX hXc x₁ hx₁ x₂ hx₂ d₁ hd₁ d₂ hd₂ hxd => ?_⟩
  · rw [card_spectrumStandardSet hS, Finset.prod_image hinj, Finset.prod_congr rfl fun i hi =>
      hp.pow_minFac (by have := Finset.mem_Icc.1 (hTI hi); lia), Finset.prod_const, hTc,
      mul_left_comm, ← pow_add, Nat.sub_add_cancel hj, hn, mul_comm]
  · by_contra hne
    have hdvd := cyclotomic_dvd_of_isSpectralPair hX.symm hx₁ hx₂ hne
    set g := Nat.gcd (x₁ - x₂).val n
    obtain ⟨hgn, hall⟩ := mem_divSet_spectrumStandardSet_iff.1
      (mem_divSet_iff.2 ⟨d₁, hd₁, d₂, hd₂, by rw [← hxd]⟩ : g ∈ divSet (spectrumStandardSet n _))
    have hg0 : g ≠ 0 := (Nat.pos_of_dvd_of_pos hgn (NeZero.pos n)).ne'
    -- outside `p`, the gcd has the whole power of the prime
    have hother : ∀ q, q ≠ p → g.factorization q = n.factorization q := fun q hq => by
      by_cases hqn : q ∈ n.primeFactors
      · refine (hall q hqn).resolve_right fun hmem => ?_
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
        have hqp := Nat.prime_of_mem_primeFactors hqn
        exact hq ((Nat.prime_dvd_prime_iff_eq hqp hp).1
          (hqp.dvd_of_dvd_pow (hi ▸ dvd_pow_self q (Nat.succ_ne_zero _))))
      · have h1 : n.factorization q = 0 := Finsupp.notMem_support_iff.1 hqn
        exact (Nat.le_zero.1 (h1 ▸ (Nat.factorization_le_iff_dvd hg0 (NeZero.ne n)).2 hgn q)).trans
          h1.symm
    have hgp : g.factorization p = a ∨ ∃ i ∈ T, g.factorization p + i = a := by
      rcases eq_or_ne a 0 with ha | ha
      · refine Or.inl (Nat.le_antisymm ?_ (ha ▸ Nat.zero_le _))
        exact hfac ▸ (Nat.factorization_le_iff_dvd hg0 (NeZero.ne n)).2 hgn p
      · refine (hall p (Nat.mem_primeFactors.2 ⟨hp, (dvd_pow_self p ha).trans
          (hn ▸ dvd_mul_right _ _), NeZero.ne n⟩)).imp (·.trans hfac) fun hmem => ?_
        obtain ⟨i, hi, h1⟩ := Finset.mem_image.1 hmem
        have := Finset.mem_Icc.1 (hTI hi)
        exact ⟨i, hi, by have := Nat.pow_right_injective hp.two_le h1; lia⟩
    have hmul : ∀ i, g.factorization p + i = a → g * p ^ i = n := fun i hi =>
      Nat.eq_of_factorization_eq (mul_ne_zero hg0 (pow_ne_zero _ hp.ne_zero)) (NeZero.ne n)
        fun q => by
          rw [Nat.factorization_mul hg0 (pow_ne_zero _ hp.ne_zero), add_apply,
            hp.factorization_pow]
          rcases eq_or_ne q p with rfl | hq
          · rw [Finsupp.single_eq_same, hi, hfac]
          · rw [Finsupp.single_eq_of_ne hq, add_zero, hother q hq]
    rcases hgp with h0 | ⟨i, hi, hia⟩
    · have hgn' : g = n := by simpa using hmul 0 h0
      exact hne (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt
        (hgn'.symm.dvd.trans (Nat.gcd_dvd_left _ _)) (ZMod.val_lt _))))
    · rw [Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero hg0) (hmul i hia).symm] at hdvd
      exact hT (by rw [← hX.card_eq, hXc]) i hi hdvd

end TilingCanons
