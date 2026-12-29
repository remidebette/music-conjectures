module

public import KnownResults.Combinatorics.Additive.CovenMeyerowitzT2
public import KnownResultsPaperLib.Combinatorics.Additive.TilingCanons

/-!
# The conjecture of Coven and Meyerowitz, and tile ⇒ spectral for every length

A rhythmic canon on a pulse cycle of `n` pulses is a pair of sets `A ⊕ B = ℤ/n`, the rhythm and the entries. For
every `n`:

* `TilingCanons.covenMeyerowitzConjecture`: both satisfy the condition (T2) of Coven and Meyerowitz, in
  PaperLib's statement (`ZMod.CovenMeyerowitzConjecture`); `satisfiesT2_of_isTiling` is the same for one canon;
* `TilingCanons.isSpectral_of_isTiling`: both are spectral. This is one half of Fuglede's conjecture on the
  cycles; the other half, spectral ⇒ tile, is open for a general `n`.
* `TilingCanons.exists_forall_isSpectralPair_of_isTiling`: the partners `B` of one `A` have a spectrum in
  common, a *universal spectrum* of `A`.

`SpectralCanons.lean` has the same for `n` with at most two squared primes, from PaperLib alone, by an older and
published theorem.

The proof is in `KnownResults/Combinatorics/Additive/CovenMeyerowitzT2.lean`; here the sets are changed to
polynomials. From (T1), which PaperLib proves for tiles, and (T2) to a spectrum:
`isSpectral_of_isTiling_of_satisfiesT2`.

## Sources

* E. M. Coven, A. Meyerowitz, *Tiling the integers with translates of one finite set*, J. Algebra 212 (1999)
  161–174, https://arxiv.org/abs/math/9802122, p. 2 (the conditions); stated as a conjecture by S. Konyagin, I.
  Łaba, *Spectra of certain types of polynomials and tiling of integers with translates of finite sets*, J.
  Number Theory 103 (2003) 267–280, Conj. 1.3.
* W. Hu, C. Li, C. Wang, E. Wang, J. Wu, F. Zhu, https://arxiv.org/abs/2609.14026v2, Thm 1.1 and Cor. 1.2(i) p.
  2 (preprint).
* P. Prajapati, https://arxiv.org/abs/2609.22280v1, Thm 1 p. 1 and Thm 6 p. 6 (preprint).
* I. Łaba, *The spectral set conjecture and multiplicative properties of roots of polynomials*, J. London Math.
  Soc. 65 (2002) 661–671, https://arxiv.org/abs/math/0010169, Thm 1.5(i) p. 3.
* Universal spectra: J. C. Lagarias, S. Szabó, *Universal spectra and Tijdeman's conjecture on factorization of
  cyclic groups*, J. Fourier Anal. Appl. 7 (2001) 63–70, https://arxiv.org/abs/math/0008132.
-/

@[expose] public section

open Finset Polynomial

namespace TilingCanons

open ZMod CyclicTiling

variable {n : ℕ} [NeZero n]

/-- The mask of a set of `ℤ/n`, with natural coefficients. -/
noncomputable def natMask (A : Finset (ZMod n)) : ℕ[X] := ∑ a ∈ A, X ^ a.val

omit [NeZero n] in
/-- Over the integers it is PaperLib's mask. -/
theorem map_natMask (A : Finset (ZMod n)) : (natMask A).map (Nat.castRingHom ℤ) = setMaskPoly A := by
  simp [natMask, setMaskPoly_def, Polynomial.map_sum]

omit [NeZero n] in
/-- Vanishing at an order is divisibility of PaperLib's mask. -/
theorem vanishes_natMask_iff {A : Finset (ZMod n)} {d : ℕ} (hd : 0 < d) :
    Vanishes (natMask A) d ↔ cyclotomic d ℤ ∣ setMaskPoly A := by
  rw [vanishes_iff_dvd hd, map_natMask]

/-- The masks of a canon `A ⊕ B = ℤ/n` are a pair of length `n`. -/
theorem isPair_natMask {A B : Finset (ZMod n)} (h : IsTiling A B) : IsPair n (natMask A) (natMask B) := by
  refine ⟨?_, fun z hz hz1 => ?_⟩
  · have := h.card_mul_card
    simp only [natMask, ev, map_sum, map_pow, aeval_X, one_pow, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast this
  · have hs := orderOf_dvd_of_pow_eq_one hz
    have hs0 : 0 < orderOf z := Nat.pos_of_dvd_of_pos hs (NeZero.pos n)
    have hprim := IsPrimitiveRoot.orderOf z
    rcases h.cyclotomic_dvd_or hs (by rwa [Ne, orderOf_eq_one_iff]) with h1 | h1
    · rw [(vanishes_natMask_iff hs0).2 h1 z hprim, zero_mul]
    · rw [(vanishes_natMask_iff hs0).2 h1 z hprim, mul_zero]

/-- **(T2) for every length.** Each voice of a canon `A ⊕ B = ℤ/n` satisfies (T2). -/
theorem satisfiesT2_of_isTiling {A B : Finset (ZMod n)} (h : IsTiling A B) : SatisfiesT2 A := by
  refine satisfiesT2_iff.2 fun S hS hcop hne => ?_
  have hmem {s : ℕ} (hs : s ∈ S) := mem_primePowCyclotomicDivisors_iff.1 (hS hs)
  have hS0 : ∀ s ∈ S, s ≠ 0 := fun s hs => (hmem hs).2.1.ne_zero
  have hdvd : ∏ s ∈ S, s ∣ n := prod_dvd_of_pairwise_coprime hcop fun s hs => (hmem hs).1
  have hpos : 0 < ∏ s ∈ S, s := Nat.pos_of_ne_zero (prod_ne_zero_iff.2 hS0)
  refine (vanishes_natMask_iff hpos).1 ((isPair_natMask h).hasT2 (NeZero.pos n) _ hdvd ?_ ?_)
  · obtain ⟨s, hs⟩ := hne
    exact fun h1 => (hmem hs).2.1.ne_one (Nat.dvd_one.1 (h1 ▸ dvd_prod_of_mem _ hs))
  · intro q hq hqd
    obtain ⟨s, hs, hqs⟩ := (hq.prime.dvd_finsetProd_iff _).1 hqd
    -- the exact power of `q` in the product is `s`
    have hfac : (∏ t ∈ S, t).factorization q = s.factorization q := by
      rw [Nat.factorization_prod hS0, sum_apply, sum_eq_single_of_mem s hs fun t ht hts => ?_]
      refine Nat.factorization_eq_zero_of_not_dvd fun hqt => hq.one_lt.ne' ?_
      exact Nat.dvd_one.1 (hcop ht hs hts ▸ Nat.dvd_gcd hqt hqs)
    obtain ⟨r, k, hr, hk, rfl⟩ := (hmem hs).2.1
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hr.nat_prime).1 (hq.dvd_of_dvd_pow hqs)
    rw [hfac, hq.factorization_pow, Finsupp.single_eq_same]
    exact (vanishes_natMask_iff (pow_pos hq.pos _)).2 (hmem hs).2.2

/-- The conjecture of Coven and Meyerowitz, as PaperLib states it. -/
theorem covenMeyerowitzConjecture : CovenMeyerowitzConjecture := fun _ _ _ _ h => satisfiesT2_of_isTiling h

/-- **Tile ⇒ spectral, for every length**: both voices of a rhythmic canon are spectral. -/
theorem isSpectral_of_isTiling {A B : Finset (ZMod n)} (h : IsTiling A B) :
    TilingCanons.IsSpectral A ∧ TilingCanons.IsSpectral B :=
  ⟨isSpectral_of_isTiling_of_satisfiesT2 h (satisfiesT2_of_isTiling h),
    isSpectral_of_isTiling_of_satisfiesT2 h.symm (satisfiesT2_of_isTiling h.symm)⟩

/-- **One spectrum for all partners.** All the sets `B` with `A ⊕ B = ℤ/n` have one spectrum in common: Łaba's
spectrum is read on the prime powers `s` with `Φ_s ∣ B(X)`, which are those that `A` leaves. -/
theorem exists_forall_isSpectralPair_of_isTiling (A : Finset (ZMod n)) :
    ∃ Λ : Finset (ZMod n), ∀ B, IsTiling A B → IsSpectralPair B Λ := by
  by_cases h0 : ∃ B, IsTiling A B
  · obtain ⟨B₀, h₀⟩ := h0
    refine ⟨t2DualSpectrum B₀, fun B h => ?_⟩
    have hB : t2DualSpectrum B₀ = t2DualSpectrum B := by
      rw [t2DualSpectrum_def, t2DualSpectrum_def, h₀.primePowCyclotomicDivisors_right_eq_sdiff,
        h.primePowCyclotomicDivisors_right_eq_sdiff]
    exact hB ▸ isSpectralPair_t2DualSpectrum h.satisfiesT1_right (satisfiesT2_of_isTiling h.symm)
  · exact ⟨∅, fun B h => absurd ⟨B, h⟩ h0⟩

end TilingCanons
