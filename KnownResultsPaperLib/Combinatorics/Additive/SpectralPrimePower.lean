module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralCanons

/-!
# Fuglede's conjecture on prime-power pulse cycles

On a pulse cycle of `p ^ k` pulses (`p` prime: 8, 9, 16, 25, 27, 32, …) a nonempty rhythm tiles
the cycle exactly when it is spectral (`TilingCanons.IsSpectral`): as many frequencies as it has
onsets are pairwise orthogonal on it.

* `card_le_of_orthogonal_prime_pow`: pairwise orthogonal frequencies on a rhythm `A` are at most
  `p ^ m`, where `m` counts the `j ≥ 1` with `Φ_{p^j}` dividing the mask polynomial of `A`.
* `satisfiesT1_of_isSpectral_prime_pow`: a nonempty spectral rhythm meets the condition (T1) of
  Coven and Meyerowitz.
* `exists_isTiling_of_isSpectral_prime_pow`: so it tiles the cycle.
* `exists_isTiling_iff_isSpectral_prime_pow`: the two are the same.
* `not_fugledeOnClock`: `TilingCanons.FugledeOnClock`, which quantifies over every set, fails for
  the empty set alone: it is spectral (with no frequency) and tiles nothing. This is why the
  statements here ask for a nonempty rhythm.

The proof. Two frequencies `l ≠ l'` are orthogonal on `A` when `Φ_{p^j}` divides the mask of `A`,
where `p ^ j` is the order of `l - l'`. The first base-`p` digit where `l` and `l'` differ, from
the lowest, is then the digit of index `k - j`. So the frequencies of a spectrum are told apart by
their digits at the `m` indices `k - j` with `Φ_{p^j}` dividing the mask, and there are at most
`p ^ m` of them. On the other side the product of these `m` cyclotomic polynomials divides the
mask, whose value at 1 is `|A|`, so `p ^ m ∣ |A|`. A spectrum has `|A|` frequencies: `|A| = p ^ m`,
which is (T1). (T2) concerns powers of different primes and holds trivially, and (T1) with (T2)
give a tiling.

## Sources

* I. Łaba, *The spectral set conjecture and multiplicative properties of roots of polynomials*,
  J. London Math. Soc. 65 (2002) 661–671, https://doi.org/10.1112/S0024610702003149, Thm 1.5(ii)
  (a spectrum in `p^{-α} ℤ` gives (T1) and a size that is a power of `p`) and Cor. 1.6(ii) (such a
  spectral set tiles), p. 3 of https://arxiv.org/abs/math/0010169v2, stated there for finite sets
  of integers and unions of unit intervals of the line; here in `ℤ/p^k`.
* (T1) and (T2) give a tiling: E. M. Coven, A. Meyerowitz, *Tiling the integers with translates
  of one finite set*, https://arxiv.org/abs/math/9802122, Thm A p. 2; used through PaperLib's
  `ZMod.isTiling_complementStandardSet_of_satisfiesT1_of_satisfiesT2` (AI-written and
  agent-reviewed), like the link between vanishing sums and cyclotomic divisors
  (`ZMod.dft_setRealWeight_eq_zero_iff_cyclotomic_dvd`).
* Tile ⇒ spectral is `isSpectral_of_isTiling_of_card_sq_primeFactors_le_two` (`SpectralCanons`).
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

/-- The empty set is spectral and tiles nothing, so `FugledeOnClock n`, which does not ask for a
nonempty set, is false for every `n`. -/
theorem not_fugledeOnClock (n : ℕ) [NeZero n] : ¬ FugledeOnClock n := by
  intro h
  obtain ⟨B, hB⟩ := (h ∅).2 ⟨∅, rfl, by simp⟩
  have := hB.card_mul_card
  simp only [Finset.card_empty, zero_mul] at this
  exact NeZero.ne n this.symm

section CyclotomicDivisors

variable {n : ℕ} [NeZero n]

/-- A vanishing sum over `A` at the frequency `-ξ` says that `Φ_m` divides the mask of `A`, for
`m` the order `n / gcd(ξ, n)` of `ξ`. -/
theorem cyclotomic_dvd_of_sum_stdAddChar_eq_zero {A : Finset (ZMod n)} {ξ : ZMod n}
    (h : ∑ a ∈ A, stdAddChar (-(a * ξ)) = 0) :
    cyclotomic (n / Nat.gcd ξ.val n) ℤ ∣ setMaskPoly A := by
  have hg : Nat.gcd ξ.val n ∣ n := Nat.gcd_dvd_right _ _
  have hm0 : n / Nat.gcd ξ.val n ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hg) (Nat.pos_of_dvd_of_pos hg (NeZero.pos n))).ne'
  refine (dft_setRealWeight_eq_zero_iff_cyclotomic_dvd (Nat.div_dvd_of_dvd hg) hm0 A
    (ξ := ξ) ?_).1 ?_
  · rw [mem_gcdStratum_iff, Nat.div_div_self hg (NeZero.ne n)]
  · rw [dft_apply, ← h]
    simp [setRealWeight_apply, apply_ite Complex.ofReal]

/-- The product of `Φ_s(1)` over the prime powers `s ∣ n` with `Φ_s` dividing the mask of `A`
divides `|A|`. -/
theorem prod_minFac_dvd_card (A : Finset (ZMod n)) :
    ∏ s ∈ primePowCyclotomicDivisors A, s.minFac ∣ A.card := by
  classical
  -- the product of the distinct irreducible `Φ_s` divides the mask; evaluate at 1
  have hdvd : ∏ s ∈ primePowCyclotomicDivisors A, cyclotomic s ℤ ∣ setMaskPoly A := by
    have hirr : ∀ s ∈ primePowCyclotomicDivisors A, Irreducible (cyclotomic s ℤ) := fun s hs =>
      cyclotomic.irreducible (mem_primePowCyclotomicDivisors_iff.1 hs).2.1.pos
    refine Finset.prod_dvd_of_isRelPrime (fun s hs t ht hst => ?_) fun s hs =>
      (mem_primePowCyclotomicDivisors_iff.1 hs).2.2
    refine (hirr s hs).isRelPrime_iff_not_dvd.2 fun hd => hst ?_
    exact cyclotomic_injective (eq_of_monic_of_associated (cyclotomic.monic s ℤ)
      (cyclotomic.monic t ℤ) ((hirr s hs).associated_of_dvd (hirr t ht) hd))
  have h1 := map_dvd (evalRingHom 1) hdvd
  rw [map_prod, coe_evalRingHom, eval_one_setMaskPoly] at h1
  rw [← Int.natCast_dvd_natCast, Nat.cast_prod]
  refine (Finset.prod_congr rfl fun s hs => ?_).dvd.trans h1
  obtain ⟨q, j, hq, hj, rfl⟩ :=
    (isPrimePow_nat_iff s).1 (mem_primePowCyclotomicDivisors_iff.1 hs).2.1
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have : Fact q.Prime := ⟨hq⟩
  rw [eval_one_cyclotomic_prime_pow, hq.pow_minFac hj.ne']

end CyclotomicDivisors

variable {p k : ℕ} [NeZero (p ^ k)]

/-- **At most `p ^ m` orthogonal frequencies.** On a pulse cycle of `p ^ k` pulses, frequencies
that are pairwise orthogonal on `A` are at most the product of the primes `s.minFac = p` over the
prime powers `s` with `Φ_s` dividing the mask of `A`. -/
theorem card_le_of_orthogonal_prime_pow (hp : p.Prime) {A Λ : Finset (ZMod (p ^ k))}
    (h : ∀ l ∈ Λ, ∀ l' ∈ Λ, l ≠ l' → ∑ a ∈ A, stdAddChar (a * (l - l')) = 0) :
    Λ.card ≤ ∏ s ∈ primePowCyclotomicDivisors A, s.minFac := by
  classical
  have hmin : ∀ s ∈ primePowCyclotomicDivisors A, s.minFac = p := by
    intro s hs
    obtain ⟨hsn, hspp, -⟩ := mem_primePowCyclotomicDivisors_iff.1 hs
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hsn
    exact hp.pow_minFac (by rintro rfl; exact not_isPrimePow_one (by simpa using hspp))
  rw [Finset.prod_congr rfl hmin, Finset.prod_const]
  -- the digits of a frequency at the indices `k - j` with `Φ_{p^j}` dividing the mask
  let f : ZMod (p ^ k) → (primePowCyclotomicDivisors A → Fin p) := fun l s =>
    ⟨l.val / (p ^ k / s) % p, Nat.mod_lt _ hp.pos⟩
  have hcard := Finset.card_le_card_of_injOn (s := Λ) (t := Finset.univ) f (by simp) ?_
  · simpa using hcard
  intro l hl l' hl' hf
  by_contra hne
  set ξ := l - l' with hξ
  obtain ⟨v, hvk, hv⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right ξ.val (p ^ k))
  have hξv : p ^ v ∣ ξ.val := hv ▸ Nat.gcd_dvd_left _ _
  have hvlt : v < k := by
    refine lt_of_le_of_ne hvk ?_
    rintro rfl
    exact sub_ne_zero.2 hne ((ZMod.val_eq_zero ξ).1 (Nat.eq_zero_of_dvd_of_lt hξv ξ.val_lt))
  have hdiv : p ^ k / p ^ v = p ^ (k - v) := Nat.pow_div hvk hp.pos
  have hmem : p ^ (k - v) ∈ primePowCyclotomicDivisors A := by
    refine mem_primePowCyclotomicDivisors_iff.2 ⟨pow_dvd_pow p (Nat.sub_le _ _),
      hp.isPrimePow.pow (Nat.sub_ne_zero_of_lt hvlt), ?_⟩
    have := cyclotomic_dvd_of_sum_stdAddChar_eq_zero (A := A) (ξ := ξ) (by
      simpa only [hξ, ← mul_neg, neg_sub] using h l' hl' l hl (Ne.symm hne))
    rwa [hv, hdiv] at this
  have hdigit : l.val / p ^ v % p = l'.val / p ^ v % p := by
    have := congrArg Fin.val (congrFun hf ⟨_, hmem⟩)
    have hback : p ^ k / p ^ (k - v) = p ^ v := by
      rw [Nat.pow_div (Nat.sub_le _ _) hp.pos, Nat.sub_sub_self hvk]
    simpa only [f, hback] using this
  -- `l = ξ + l'` modulo every divisor of `p ^ k`
  have hmod : ∀ d, d ∣ p ^ k → l.val ≡ ξ.val + l'.val [MOD d] := by
    intro d hd
    have : l.val = (ξ.val + l'.val) % p ^ k := by rw [← ZMod.val_add, hξ, sub_add_cancel]
    rw [this]
    exact (Nat.mod_modEq _ _).of_dvd hd
  have hlow : l.val % p ^ v = l'.val % p ^ v := by
    have h1 := hmod _ (pow_dvd_pow p hvk)
    have h2 : ξ.val + l'.val ≡ 0 + l'.val [MOD p ^ v] :=
      Nat.ModEq.add_right _ ((Nat.modEq_zero_iff_dvd).2 hξv)
    have h3 := h1.trans h2
    rwa [zero_add] at h3
  have hnext : l.val ≡ l'.val [MOD p ^ (v + 1)] := by
    rw [Nat.ModEq, Nat.mod_pow_succ, Nat.mod_pow_succ, hlow, hdigit]
  have hzero : ξ.val ≡ 0 [MOD p ^ (v + 1)] := by
    refine Nat.ModEq.add_right_cancel' l'.val ?_
    rw [zero_add]
    exact (hmod _ (pow_dvd_pow p hvlt)).symm.trans hnext
  have hdvd : p ^ (v + 1) ∣ p ^ v :=
    hv ▸ Nat.dvd_gcd ((Nat.modEq_zero_iff_dvd).1 hzero) (pow_dvd_pow p hvlt)
  exact absurd ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 hdvd) (by lia)

/-- **Spectral ⇒ (T1)** on a prime-power pulse cycle (I. Łaba, J. London Math. Soc. 65 (2002),
Thm 1.5(ii), here in `ℤ/p^k`). -/
theorem satisfiesT1_of_isSpectral_prime_pow (hp : p.Prime) {A : Finset (ZMod (p ^ k))}
    (hA : A.Nonempty) (h : TilingCanons.IsSpectral A) : SatisfiesT1 A := by
  obtain ⟨Λ, hcard, horth⟩ := h
  refine satisfiesT1_iff_nat.2 (le_antisymm ?_ ?_)
  · exact hcard ▸ card_le_of_orthogonal_prime_pow hp horth
  · exact Nat.le_of_dvd hA.card_pos (prod_minFac_dvd_card A)

/-- On a prime-power pulse cycle (T2) holds for every rhythm: it asks for divisors at products of
powers of different primes, and there is only one prime. -/
theorem satisfiesT2_prime_pow (hp : p.Prime) (A : Finset (ZMod (p ^ k))) : SatisfiesT2 A := by
  refine satisfiesT2_iff.2 fun S hS hcop hne => ?_
  obtain ⟨s, hs⟩ := hne
  have hpow : ∀ t ∈ S, p ∣ t := by
    intro t ht
    obtain ⟨htn, htpp, -⟩ := mem_primePowCyclotomicDivisors_iff.1 (hS ht)
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 htn
    exact dvd_pow_self p (by rintro rfl; exact not_isPrimePow_one (by simpa using htpp))
  have hS1 : S = {s} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hs, fun t ht => ?_⟩
    by_contra hts
    exact hp.one_lt.ne' (Nat.dvd_one.1 (hcop ht hs hts ▸ Nat.dvd_gcd (hpow t ht) (hpow s hs)))
  rw [hS1, Finset.prod_singleton]
  exact (mem_primePowCyclotomicDivisors_iff.1 (hS hs)).2.2

/-- **Spectral ⇒ tile** on a prime-power pulse cycle: every nonempty spectral rhythm is the
rhythm of a tiling canon (I. Łaba, J. London Math. Soc. 65 (2002), Cor. 1.6(ii), here in
`ℤ/p^k`). -/
theorem exists_isTiling_of_isSpectral_prime_pow (hp : p.Prime) {A : Finset (ZMod (p ^ k))}
    (hA : A.Nonempty) (h : TilingCanons.IsSpectral A) : ∃ B, IsTiling A B :=
  ⟨_, isTiling_complementStandardSet_of_satisfiesT1_of_satisfiesT2
    (satisfiesT1_of_isSpectral_prime_pow hp hA h) (satisfiesT2_prime_pow hp A)⟩

/-- **Fuglede's conjecture on a prime-power pulse cycle**: a nonempty rhythm on `p ^ k` pulses
tiles the cycle if and only if it is spectral. -/
theorem exists_isTiling_iff_isSpectral_prime_pow (hp : p.Prime) {A : Finset (ZMod (p ^ k))}
    (hA : A.Nonempty) : (∃ B, IsTiling A B) ↔ TilingCanons.IsSpectral A := by
  refine ⟨fun ⟨B, hB⟩ => (isSpectral_of_isTiling_of_card_sq_primeFactors_le_two ?_ hB).1,
    exists_isTiling_of_isSpectral_prime_pow hp hA⟩
  calc _ ≤ (p ^ k).primeFactors.card := Finset.card_filter_le _ _
    _ ≤ ({p} : Finset ℕ).card := Finset.card_le_card fun q hq => by
      have hqp := Nat.prime_of_mem_primeFactors hq
      exact Finset.mem_singleton.2 ((Nat.prime_dvd_prime_iff_eq hqp hp).1
        (hqp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hq)))
    _ ≤ 2 := by simp

/-- The 16-pulse cycle: a nonempty rhythm tiles it if and only if it is spectral. -/
theorem exists_isTiling_iff_isSpectral_sixteen {A : Finset (ZMod 16)} (hA : A.Nonempty) :
    (∃ B, IsTiling A B) ↔ TilingCanons.IsSpectral A :=
  haveI : NeZero (2 ^ 4) := ⟨by norm_num⟩
  exists_isTiling_iff_isSpectral_prime_pow (p := 2) (k := 4) Nat.prime_two hA

end TilingCanons
