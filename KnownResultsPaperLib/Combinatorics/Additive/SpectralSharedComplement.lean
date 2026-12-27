module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralCommonComplement
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralTwoPrimes
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralUnusedPrimePower
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# One tiling complement for all the sets with a given spectrum

`ℤ/n` *has common complements* when, for each `Λ`, all the nonempty sets with spectrum `Λ` have a
tiling complement in common (`TilingCanons.HasCommonComplements`; `HasCommonComplement` for one
`Λ`). In particular every spectral set tiles, and Fuglede's conjecture holds on `ℤ/n` when at most
two primes are squared in `n` (`HasCommonComplements.fugledeOnClock`). It is the hypothesis on the
starting length in `SpectralLargePrime.lean` and `SpectralPrimeChain.lean`.

**The steps**, by the size of `Λ`:

1. An odd prime power prime to the size is removed
   (`HasCommonComplements.hasCommonComplement_of_not_dvd_card`).
2. `n = p ^ a * r` with `r` prime to `p`, and `r` divides the size
   (`hasCommonComplement_of_dvd_card`).
3. If the sets with spectrum `Λ` tile, and the spectral sets `p` times larger of `ℤ/pn` tile too, for
   the primes `p` squared in `n` that divide the size, then `Λ` has a common complement
   (`hasCommonComplement_of_isTiling`).

A fourth step, two digits in base `p`, is in `SpectralTwoDigitsTiling.lean`. By step 3 a length with
at most two prime factors has common complements
(`hasCommonComplements_of_card_primeFactors_le_two`). Three prime factors: `SpectralThreePrimes.lean`,
`SpectralNinety.lean`, `SpectralOneHundredEighty.lean`, `SpectralTwoPowOddPrimeSq.lean`.

**Proof of step 3.** A set of `ℤ/pM` is the *interleaving* of `p` sets of `ℤ/M`, its *voices*: the
voice `j` holds the `x` with `j + p x` in the set. If `Φ_d(T^p)` divides the mask of an interleaving,
`Φ_d` divides the masks of all the voices (`cyclotomic_dvd_of_expand_dvd`), and voices with a common
spectrum interleave to a spectral set (`isSpectralPair_interleave`). When (T1) holds on `ℤ/pM`, it
follows that two sets with a common spectrum have the same divisors `Φ_{p^i}`
(`levels_subset_of_common_spectrum`). The standard complement of Coven and Meyerowitz depends only on
these.

**Sources.** The use of a common complement: G. Somlai, *Fuglede's conjecture on cyclic groups of
square-free order: the case of rapidly growing prime factors*, arXiv:2607.26534v1, remark p. 10;
A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*, preprint (not
refereed), doi:10.5281/zenodo.25109611, Lemma 1 p. 4 (step 1) and Proposition 7 pp. 7-8. For two
prime factors it also follows from S. Fan, G. Kiss, *pd-tilings of cyclic groups with two prime
divisors*, arXiv:2612.15147v1, Lemma 3.1 p. 9 and Corollary 1.4 p. 3. A sufficient condition for a
common complement is Proposition 4 p. 5 of B. Farkas, M. Matolcsi, P. Móra, *On Fuglede's conjecture
and the existence of universal spectra*, J. Fourier Anal. Appl. 12 (2006), arXiv:math/0612016v1; it
is not used here.

**From PaperLib** (google-deepmind/formal-papers, AI-written and agent-reviewed), in
`Combinatorics/IntegerTiling/`: masks, (T1) and (T2) (`Defs.lean`), the standard complement
(`StandardSet.lean`, `isTiling_complementStandardSet_of_satisfiesT1_of_satisfiesT2`), and the uniform
distribution given by `Φ_p` (`Basic.lean`, `cyclotomic_prime_pow_dvd_setMaskPoly_iff`). The voices are
the `cosetSlice` of `SubgroupReduction.lean`, there sets of `ℤ/(n/p)`; here the length is written
`p M` and they are sets of `ℤ/M`, so that sets of `ℤ/M` can be interleaved.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

section Interleave

variable {p M : ℕ} [NeZero M]

/-- The interleaving of `p` sets of `ℤ/M`: the `j + p x` for `j < p` and `x` in the set `j`. -/
def interleave (p : ℕ) (V : ℕ → Finset (ZMod M)) : Finset (ZMod (p * M)) :=
  (Finset.range p).biUnion fun j => (V j).image fun x => ((j + p * x.val : ℕ) : ZMod (p * M))

/-- The voice `j` of a set of `ℤ/pM`: the `x` with `j + p x` in the set. -/
def voice (A : Finset (ZMod (p * M))) (j : ℕ) : Finset (ZMod M) :=
  Finset.univ.filter fun x => ((j + p * x.val : ℕ) : ZMod (p * M)) ∈ A

theorem val_interleave {j : ℕ} (hj : j < p) (x : ZMod M) :
    ((j + p * x.val : ℕ) : ZMod (p * M)).val = j + p * x.val :=
  ZMod.val_natCast_of_lt (calc
    j + p * x.val < p * (x.val + 1) := by rw [mul_add_one]; lia
    _ ≤ p * M := Nat.mul_le_mul_left p x.val_lt)

theorem interleave_inj {j j' : ℕ} (hj : j < p) (hj' : j' < p) {x x' : ZMod M}
    (h : ((j + p * x.val : ℕ) : ZMod (p * M)) = ((j' + p * x'.val : ℕ) : ZMod (p * M))) :
    j = j' ∧ x = x' := by
  have h1 := congrArg ZMod.val h
  rw [val_interleave hj, val_interleave hj'] at h1
  have hjj : j = j' := by
    have := congrArg (· % p) h1
    simpa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] using this
  subst hjj
  exact ⟨rfl, ZMod.val_injective M
    (Nat.eq_of_mul_eq_mul_left (by lia : 0 < p) (Nat.add_left_cancel h1))⟩

theorem sum_interleave {β : Type*} [AddCommMonoid β] (V : ℕ → Finset (ZMod M))
    (f : ZMod (p * M) → β) : ∑ a ∈ interleave p V, f a =
      ∑ j ∈ Finset.range p, ∑ x ∈ V j, f ((j + p * x.val : ℕ) : ZMod (p * M)) := by
  rw [interleave, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun j hj => Finset.sum_image fun x _ x' _ h =>
      (interleave_inj (Finset.mem_range.1 hj) (Finset.mem_range.1 hj) h).2
  · intro j hj j' hj' hne
    refine Finset.disjoint_left.2 fun a ha ha' => hne ?_
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨x', -, h⟩ := Finset.mem_image.1 ha'
    exact (interleave_inj (Finset.mem_range.1 hj') (Finset.mem_range.1 hj) h).1.symm

theorem card_interleave (V : ℕ → Finset (ZMod M)) :
    (interleave p V).card = ∑ j ∈ Finset.range p, (V j).card := by
  simpa using sum_interleave (p := p) V fun _ => (1 : ℕ)

theorem interleave_voice (hp : 0 < p) (A : Finset (ZMod (p * M))) : interleave p (voice A) = A := by
  have : NeZero (p * M) := ⟨(Nat.mul_pos hp (NeZero.pos M)).ne'⟩
  ext a
  simp only [interleave, voice, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, -, x, hx, rfl⟩
    exact hx
  · intro ha
    have hlt : a.val / p < M := Nat.div_lt_of_lt_mul a.val_lt
    have key : ((a.val % p + p * ((a.val / p : ℕ) : ZMod M).val : ℕ) : ZMod (p * M)) = a := by
      rw [ZMod.val_natCast_of_lt hlt, Nat.mod_add_div, ZMod.natCast_zmod_val]
    exact ⟨a.val % p, Nat.mod_lt _ hp, _, key.symm ▸ ha, key⟩

theorem setMaskPoly_interleave (V : ℕ → Finset (ZMod M)) : setMaskPoly (interleave p V) =
    ∑ j ∈ Finset.range p, X ^ j * expand ℤ p (setMaskPoly (V j)) := by
  rw [setMaskPoly_def, sum_interleave]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [setMaskPoly_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [val_interleave (Finset.mem_range.1 hj), map_pow, expand_X, pow_add, pow_mul]

/-- If `Φ_d(T^p)` divides the mask of an interleaving, `Φ_d` divides the mask of each voice. -/
theorem cyclotomic_dvd_of_expand_dvd {V : ℕ → Finset (ZMod M)} {d : ℕ}
    (h : expand ℤ p (cyclotomic d ℤ) ∣ setMaskPoly (interleave p V)) {j : ℕ} (hj : j < p)
    (hd : 1 < d) : cyclotomic d ℤ ∣ setMaskPoly (V j) := by
  have hp0 : p ≠ 0 := by lia
  -- multiply by `T ^ (p - j)` and keep the exponents that are multiples of `p`
  have hc : contract p (X ^ (p - j) * setMaskPoly (interleave p V)) = X * setMaskPoly (V j) := by
    have h1 : X ^ (p - j) * setMaskPoly (interleave p V) =
        ∑ i ∈ Finset.range p, X ^ (p - j + i) * expand ℤ p (setMaskPoly (V i)) := by
      rw [setMaskPoly_interleave, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← pow_add]
    have h2 : ∀ i ∈ Finset.range p, i ≠ j →
        contract p (X ^ (p - j + i) * expand ℤ p (setMaskPoly (V i))) = 0 := by
      intro i hi hij
      rw [contract_mul_expand hp0]
      have : contract p (X ^ (p - j + i) : ℤ[X]) = 0 := by
        ext n
        rw [coeff_contract hp0, coeff_X_pow, coeff_zero, ite_eq_right]
        intro hn
        have hi := Finset.mem_range.1 hi
        rcases Nat.lt_or_ge i j with hlt | hge
        · have : p ∣ p - j + i := ⟨n, by rw [← hn, mul_comm]⟩
          exact absurd (Nat.le_of_dvd (by lia) this) (by lia)
        · have : p ∣ i - j := (Nat.dvd_add_right (dvd_refl p)).1
            ⟨n, by rw [mul_comm p n, hn]; lia⟩
          exact absurd (Nat.le_of_dvd (by lia) this) (by lia)
      rw [this, zero_mul]
    have h3 : contract p (X ^ (p - j + j) * expand ℤ p (setMaskPoly (V j))) =
        X * setMaskPoly (V j) := by
      rw [contract_mul_expand hp0, Nat.sub_add_cancel hj.le]
      congr 1
      have := contract_expand (R := ℤ) (p := p) (f := X) hp0
      rwa [expand_X] at this
    rw [h1, ← h3]
    ext n
    rw [coeff_contract hp0, coeff_contract hp0, finsetSum_coeff]
    refine Finset.sum_eq_single j (fun i hi hij => ?_) fun hn =>
      absurd (Finset.mem_range.2 hj) hn
    rw [← coeff_contract hp0, h2 i hi hij, coeff_zero]
  obtain ⟨G, hG⟩ := h
  rw [hG, mul_left_comm, mul_comm, contract_mul_expand hp0] at hc
  -- `Φ_d` is prime to `T`
  obtain ⟨K, hK⟩ : X ∣ contract p (X ^ (p - j) * G) := by
    refine (prime_X.dvd_or_dvd ⟨_, hc⟩).resolve_right fun h0 => ?_
    rw [X_dvd_iff, cyclotomic_coeff_zero ℤ hd] at h0
    exact one_ne_zero h0
  rw [hK, mul_assoc] at hc
  exact ⟨K, by rw [← mul_left_cancel₀ X_ne_zero hc, mul_comm]⟩

/-- When `Φ_p` divides the mask of a set, for `p` prime, its voices have the same size: PaperLib's
uniform distribution (`cyclotomic_prime_pow_dvd_setMaskPoly_iff`) for the classes modulo `p`. -/
theorem card_voice_eq_of_cyclotomic_dvd (hp : p.Prime) {A : Finset (ZMod (p * M))}
    (h : cyclotomic p ℤ ∣ setMaskPoly A) {m : ℕ} (hm : A.card = p * m) {j : ℕ} (hj : j < p) :
    (voice A j).card = m := by
  classical
  have : NeZero (p * M) := ⟨mul_ne_zero hp.ne_zero (NeZero.ne M)⟩
  have hjv : ((j : ℕ) : ZMod (p * M)).val = j :=
    ZMod.val_natCast_of_lt (hj.trans_le (Nat.le_mul_of_pos_right p (NeZero.pos M)))
  have h1 := (cyclotomic_prime_pow_dvd_setMaskPoly_iff hp le_rfl
    (by simp) A).1 (by simpa using h) (j : ZMod (p * M))
  have h2 : A ∩ plane p (1 - 1) (j : ZMod (p * M)) = A := by
    rw [Nat.sub_self, plane_zero, Finset.inter_univ]
  have h3 : A ∩ plane p 1 (j : ZMod (p * M)) =
      (voice A j).image fun x => ((j + p * x.val : ℕ) : ZMod (p * M)) := by
    ext a
    simp only [plane_def, pow_one, Finset.mem_inter, mem_grid_iff_mod_eq (dvd_mul_right p M),
      Finset.mem_image, voice, Finset.mem_filter, Finset.mem_univ, true_and, hjv,
      Nat.mod_eq_of_lt hj]
    constructor
    · rintro ⟨ha, haj⟩
      have key : ((j + p * ((a.val / p : ℕ) : ZMod M).val : ℕ) : ZMod (p * M)) = a := by
        rw [ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul a.val_lt), ← haj, Nat.mod_add_div,
          ZMod.natCast_zmod_val]
      exact ⟨_, key.symm ▸ ha, key⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, by rw [val_interleave hj, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]⟩
  rw [h2, h3, Finset.card_image_of_injective _ fun x y hxy => (interleave_inj hj hj hxy).2,
    hm] at h1
  exact Nat.eq_of_mul_eq_mul_left hp.pos h1

end Interleave

section CommonSpectrum

variable {p M : ℕ} [NeZero M]

/-- A spectral pair, from the divisors `Φ` of the mask. -/
theorem isSpectralPair_of_cyclotomic_dvd {A B : Finset (ZMod M)} (hcard : A.card = B.card)
    (h : ∀ l ∈ B, ∀ l' ∈ B, l ≠ l' → cyclotomic (M / Nat.gcd (l - l').val M) ℤ ∣ setMaskPoly A) :
    ZMod.IsSpectralPair A B :=
  isSpectralPair_iff.2 ⟨hcard, fun l hl l' hl' hne => by
    simpa only [← mul_neg, neg_sub] using
      (sum_stdAddChar_neg_eq_zero_iff A (l' - l)).2 (h l' hl' l hl hne.symm)⟩

/-- **Voices with a common spectrum interleave to a spectral set.** -/
theorem isSpectralPair_interleave [NeZero (p * M)] (hp : p.Prime) {V : ℕ → Finset (ZMod M)}
    {Λ : Finset (ZMod M)} (h : ∀ j < p, ZMod.IsSpectralPair (V j) Λ) :
    ZMod.IsSpectralPair (interleave p V) ((Λ ×ˢ Finset.range p).image fun u =>
      ((u.1.val + M * u.2 : ℕ) : ZMod (p * M))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hinj : Set.InjOn (fun u : ZMod M × ℕ => ((u.1.val + M * u.2 : ℕ) : ZMod (p * M)))
      (Λ ×ˢ Finset.range p : Finset (ZMod M × ℕ)) := by
    rintro ⟨l, t⟩ hu ⟨l', t'⟩ hu' he
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hu hu' he
    have hlt : ∀ (l : ZMod M) (t : ℕ), t < p → l.val + M * t < p * M := fun l t ht => calc
      l.val + M * t < M * (t + 1) := by rw [mul_add_one]; have := l.val_lt; lia
      _ ≤ p * M := by rw [mul_comm p]; exact Nat.mul_le_mul_left M ht
    have h1 := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (hlt l t hu.2), ZMod.val_natCast_of_lt (hlt l' t' hu'.2)] at h1
    have hl : l = l' := ZMod.val_injective M (by
      have := congrArg (· % M) h1
      simpa [Nat.mod_eq_of_lt l.val_lt, Nat.mod_eq_of_lt l'.val_lt] using this)
    subst hl
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (NeZero.pos M) (Nat.add_left_cancel h1))
  refine isSpectralPair_iff.2 ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, card_interleave,
      Finset.sum_congr rfl fun j hj => (h j (Finset.mem_range.1 hj)).card_eq]
    simp [mul_comm]
  · intro l₁ hl₁ l₂ hl₂ hne
    obtain ⟨⟨l, t⟩, hu, rfl⟩ := Finset.mem_image.1 hl₁
    obtain ⟨⟨l', t'⟩, hu', rfl⟩ := Finset.mem_image.1 hl₂
    simp only [Finset.mem_product, Finset.mem_range] at hu hu'
    set D : ℤ := l.val + M * t - (l'.val + M * t') with hD
    have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    -- the character at `j + p x` splits
    have hchar : ∀ (j : ℕ) (x : ZMod M),
        stdAddChar (((j + p * x.val : ℕ) : ZMod (p * M)) *
          (((l.val + M * t : ℕ) : ZMod (p * M)) - ((l'.val + M * t' : ℕ) : ZMod (p * M)))) =
        stdAddChar ((j * D : ℤ) : ZMod (p * M)) * stdAddChar (x * (l - l')) := by
      intro j x
      have e1 : ((j + p * x.val : ℕ) : ZMod (p * M)) *
          (((l.val + M * t : ℕ) : ZMod (p * M)) - ((l'.val + M * t' : ℕ) : ZMod (p * M))) =
          ((j * D : ℤ) : ZMod (p * M)) + ((p * (x.val * D) : ℤ) : ZMod (p * M)) := by
        rw [hD]; push_cast; ring
      have e2 : x * (l - l') = ((x.val * D : ℤ) : ZMod M) := by
        rw [hD]; push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
          ZMod.natCast_self]
        ring
      rw [e1, AddChar.map_add_eq_mul, e2, ZMod.stdAddChar_coe (p * (x.val * D)),
        ZMod.stdAddChar_coe (x.val * D)]
      congr 2
      push_cast
      field_simp
    rw [sum_interleave]
    simp only [hchar, ← Finset.mul_sum]
    by_cases hll : l = l'
    · subst hll
      have htt : t ≠ t' := fun h0 => hne (by rw [h0])
      have hcard : ∀ j ∈ Finset.range p, ∑ x ∈ V j, stdAddChar (x * (l - l)) = (Λ.card : ℂ) :=
        fun j hj => by simp [(h j (Finset.mem_range.1 hj)).card_eq]
      rw [Finset.sum_congr rfl fun j hj => by rw [hcard j hj], ← Finset.sum_mul]
      refine mul_eq_zero_of_left ?_ _
      have hD' : D = M * ((t : ℤ) - t') := by rw [hD]; ring
      set z : ℂ := stdAddChar (((t : ℤ) - t' : ℤ) : ZMod p) with hz
      have hpow : ∀ j ∈ Finset.range p,
          (stdAddChar ((j * D : ℤ) : ZMod (p * M)) : ℂ) = z ^ j := fun j _ => by
        have e3 : (j : ZMod p) * (((t : ℤ) - t' : ℤ) : ZMod p) =
            ((j * ((t : ℤ) - t') : ℤ) : ZMod p) := by push_cast; ring
        rw [hz, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, e3, ZMod.stdAddChar_coe,
          ZMod.stdAddChar_coe, hD']
        congr 1
        push_cast
        field_simp
      rw [Finset.sum_congr rfl hpow]
      have hz1 : z ≠ 1 := fun h1 => htt (by
        have h2 := injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one _).symm)
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
        have := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; lia)
        lia)
      have hzp : z ^ p = 1 := by
        rw [hz, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
          AddChar.map_zero_eq_one]
      rw [geom_sum_eq hz1, hzp, sub_self, zero_div]
    · exact Finset.sum_eq_zero fun j hj => by
        rw [(h j (Finset.mem_range.1 hj)).sum_stdAddChar_sub_eq_zero hu.1 hu'.1 hll, mul_zero]

/-- (T1) gives the power of `p` in the size: one factor for each level. -/
theorem le_card_levels_of_satisfiesT1 {n k v : ℕ} [NeZero n] (hp : p.Prime)
    (hk : ¬ p ^ (k + 1) ∣ n) {A : Finset (ZMod n)} (h1 : SatisfiesT1 A) (hv : p ^ v ∣ A.card) :
    v ≤ (levels p k A).card := by
  classical
  rw [satisfiesT1_iff_nat.1 h1, ← Finset.prod_filter_mul_prod_filter_not _ (fun s => p ∣ s)] at hv
  have hcop : (p ^ v).Coprime
      (∏ s ∈ (primePowCyclotomicDivisors A).filter fun s => ¬ p ∣ s, s.minFac) :=
    Nat.Coprime.pow_left v (Nat.Coprime.prod_right fun s hs => by
      obtain ⟨hs, hps⟩ := Finset.mem_filter.1 hs
      have hspp := (mem_primePowCyclotomicDivisors_iff.1 hs).2.1
      exact (Nat.coprime_primes hp (Nat.minFac_prime hspp.ne_one)).2
        fun he => hps (he ▸ s.minFac_dvd))
  have h2 := hcop.dvd_of_dvd_mul_right hv
  have h3 : (primePowCyclotomicDivisors A).filter (fun s => p ∣ s) ⊆
      (levels p k A).image (p ^ ·) := fun s hs => by
    obtain ⟨hs, hps⟩ := Finset.mem_filter.1 hs
    obtain ⟨hsn, hspp, hsd⟩ := mem_primePowCyclotomicDivisors_iff.1 hs
    obtain ⟨r, i, hr, hi, rfl⟩ := (isPrimePow_nat_iff s).1 hspp
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hr).1 (hp.dvd_of_dvd_pow hps)
    refine Finset.mem_image.2 ⟨i, mem_levels.2 ⟨⟨hi, ?_⟩, hsd⟩, rfl⟩
    by_contra hik
    exact hk ((pow_dvd_pow p (by lia)).trans hsn)
  have h4 := h2.trans (Finset.prod_dvd_prod_of_subset _ _ _ h3)
  rw [prod_minFac_image_levels hp] at h4
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h4

/-- **Two sets with a common spectrum have the same levels**, when (T1) holds for the spectral sets
of `ℤ/pM` of `p` times their size: interleave one copy of `Y` with `p - 1` copies of `Z`. -/
theorem levels_subset_of_common_spectrum [NeZero (p * M)] (hp : p.Prime) {k : ℕ}
    (hk : p ^ k ∣ M) (hk' : ¬ p ^ (k + 1) ∣ M)
    {Y Z Λ : Finset (ZMod M)} (hT1 : ∀ L B : Finset (ZMod (p * M)), L.card = p * Λ.card →
      ZMod.IsSpectralPair L B → SatisfiesT1 L) (hYΛ : ZMod.IsSpectralPair Y Λ)
    (hZΛ : ZMod.IsSpectralPair Z Λ) : levels p k Y ⊆ levels p k Z := by
  classical
  set W : ℕ → Finset (ZMod M) := fun j => if j = 0 then Y else Z with hW
  have hWΛ : ∀ j < p, ZMod.IsSpectralPair (W j) Λ := fun j _ => by
    by_cases hj : j = 0 <;> simp [hW, hj, hYΛ, hZΛ]
  have hcard : (interleave p W).card = p * Y.card := by
    rw [card_interleave, Finset.sum_congr rfl fun j hj =>
      (hWΛ j (Finset.mem_range.1 hj)).card_eq.trans hYΛ.card_eq.symm]
    simp
  have h1 := hT1 _ _ (hcard.trans (by rw [hYΛ.card_eq])) (isSpectralPair_interleave hp hWΛ)
  have hv : p ^ ((levels p k Y).card + 1) ∣ (interleave p W).card := by
    rw [hcard, pow_succ']
    exact Nat.mul_dvd_mul_left p (pow_card_levels_dvd hp hk Y)
  have hle := le_card_levels_of_satisfiesT1 (k := k + 1) hp (fun hd => hk'
    (Nat.dvd_of_mul_dvd_mul_left hp.pos (pow_succ' p (k + 1) ▸ hd))) h1 hv
  -- a level `i + 1 ≥ 2` of the interleaving is a level `i` of both
  have hsub : levels p (k + 1) (interleave p W) ⊆
      insert 1 ((levels p k Y ∩ levels p k Z).image (· + 1)) := fun i hi => by
    obtain ⟨⟨hi1, hik⟩, hid⟩ := mem_levels.1 hi
    rcases Nat.lt_or_ge 1 i with h2 | h2
    swap
    · exact Finset.mem_insert.2 (Or.inl (by lia))
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by lia⟩
    have hi0 : i ≠ 0 := by lia
    rw [pow_succ, ← cyclotomic_expand_eq_cyclotomic hp (dvd_pow_self p hi0)] at hid
    have hall : ∀ j < p, cyclotomic (p ^ i) ℤ ∣ setMaskPoly (W j) := fun j hj =>
      cyclotomic_dvd_of_expand_dvd hid hj (Nat.one_lt_pow hi0 hp.one_lt)
    refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_inter.2
      ⟨mem_levels.2 ⟨⟨by lia, by lia⟩, ?_⟩, mem_levels.2 ⟨⟨by lia, by lia⟩, ?_⟩⟩))
    · simpa [hW] using hall 0 hp.pos
    · simpa [hW] using hall 1 hp.one_lt
  have hcount := hle.trans ((Finset.card_le_card hsub).trans (Finset.card_insert_le _ _))
  rw [Finset.card_image_of_injective _ (add_left_injective 1)] at hcount
  exact Finset.inter_eq_left.1
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by lia))

/-- When `p²` does not divide the length, (T1) alone gives it: the only level is `1`, and it is there
exactly when `p` divides the size. -/
theorem levels_subset_of_card_eq (hp : p.Prime) {k : ℕ} (hk : p ^ k ∣ M)
    (hk' : ¬ p ^ (k + 1) ∣ M) (hk1 : k ≤ 1) {Y Z : Finset (ZMod M)} (hYZ : Y.card = Z.card)
    (h1 : SatisfiesT1 Z) : levels p k Y ⊆ levels p k Z := fun i hi => by
  have hle := le_card_levels_of_satisfiesT1 hp hk' h1 (hYZ ▸ pow_card_levels_dvd hp hk Y)
  obtain ⟨j, hj⟩ := Finset.card_pos.1 ((Finset.card_pos.2 ⟨i, hi⟩).trans_le hle)
  obtain ⟨⟨hi1, hik⟩, -⟩ := mem_levels.1 hi
  obtain ⟨⟨hj1, hjk⟩, -⟩ := mem_levels.1 hj
  rwa [show i = j by lia]

end CommonSpectrum

section CommonComplement

variable {n : ℕ} [NeZero n]

/-- All the nonempty sets with spectrum `Λ` have one tiling complement in common. -/
def HasCommonComplement (Λ : Finset (ZMod n)) : Prop :=
  ∃ C : Finset (ZMod n), ∀ A : Finset (ZMod n), A.Nonempty → ZMod.IsSpectralPair A Λ →
    IsTiling A C

/-- `ℤ/n` has *common complements* when each `Λ` has one: all the nonempty sets with spectrum `Λ`
have one tiling complement in common. -/
def HasCommonComplements (n : ℕ) : Prop :=
  ∀ [NeZero n] (Λ : Finset (ZMod n)), HasCommonComplement Λ

theorem HasCommonComplement.exists_isTiling {A Λ : Finset (ZMod n)} (h : HasCommonComplement Λ)
    (hA : A.Nonempty) (hAΛ : ZMod.IsSpectralPair A Λ) : ∃ C, IsTiling A C :=
  h.imp fun _ hC => hC A hA hAΛ

/-- It is enough to look at a spectrum of some nonempty set. -/
theorem hasCommonComplement_of_imp {Λ : Finset (ZMod n)}
    (h : ∀ A : Finset (ZMod n), A.Nonempty → ZMod.IsSpectralPair A Λ → HasCommonComplement Λ) :
    HasCommonComplement Λ := by
  by_cases h0 : ∃ A : Finset (ZMod n), A.Nonempty ∧ ZMod.IsSpectralPair A Λ
  · obtain ⟨A, hA, hAΛ⟩ := h0
    exact h A hA hAΛ
  · exact ⟨∅, fun A hA hAΛ => absurd ⟨A, hA, hAΛ⟩ h0⟩

/-- With common complements, and at most two primes squared in the length, Fuglede's conjecture
holds. -/
theorem HasCommonComplements.fugledeOnClock (h : HasCommonComplements n)
    (hn : (n.primeFactors.filter fun t => t ^ 2 ∣ n).card ≤ 2) : FugledeOnClock n :=
  fugledeOnClock_of_spectral_of_sq hn fun _ B hA hAB => (h B).exists_isTiling hA hAB

/-- When at most two primes are squared in the length, a tile satisfies (T1) and (T2). -/
theorem satisfiesT1_and_satisfiesT2_of_isTiling
    (hn : (n.primeFactors.filter fun t => t ^ 2 ∣ n).card ≤ 2) {A C : Finset (ZMod n)}
    (h : IsTiling A C) : SatisfiesT1 A ∧ SatisfiesT2 A :=
  ⟨h.satisfiesT1_left, (h.satisfiesT2_of_card_primeFactors_gcd_le_two
    ((Finset.card_le_card (primeFactors_gcd_subset_of_isTiling h)).trans hn)).1⟩

/-- With common complements, and at most two primes squared in the length, the spectral sets
satisfy (T1) and (T2). -/
theorem HasCommonComplements.satisfiesT1_and_satisfiesT2 (h : HasCommonComplements n)
    (hn : (n.primeFactors.filter fun t => t ^ 2 ∣ n).card ≤ 2)
    {A B : Finset (ZMod n)} (hA : A.Nonempty) (hAB : ZMod.IsSpectralPair A B) :
    SatisfiesT1 A ∧ SatisfiesT2 A :=
  let ⟨_, hC⟩ := (h B).exists_isTiling hA hAB
  satisfiesT1_and_satisfiesT2_of_isTiling hn hC

/-- **From tilings to a common complement.** Let at most two primes be squared in `n`. If the sets
with spectrum `Λ` tile, and so do, for each prime `p` with `p² ∣ n` and `p ∣ |Λ|`, the spectral sets
of size `p |Λ|` of `ℤ/pn`, then the sets with spectrum `Λ` have a common complement: they have the
same prime-power divisors `Φ_s`, and the standard complement depends only on these. -/
theorem hasCommonComplement_of_isTiling
    (hn : (n.primeFactors.filter fun t => t ^ 2 ∣ n).card ≤ 2) {Λ : Finset (ZMod n)}
    (h0 : ∀ A : Finset (ZMod n), A.Nonempty → ZMod.IsSpectralPair A Λ → ∃ C, IsTiling A C)
    (h1 : ∀ p : ℕ, p.Prime → p ^ 2 ∣ n → p ∣ Λ.card → ∀ [NeZero (p * n)]
      (L B : Finset (ZMod (p * n))), L.Nonempty → L.card = p * Λ.card → ZMod.IsSpectralPair L B →
        ∃ C, IsTiling L C) : HasCommonComplement Λ := by
  refine hasCommonComplement_of_imp fun A₀ hA₀ h₀ => ?_
  have hT : ∀ A : Finset (ZMod n), A.Nonempty → ZMod.IsSpectralPair A Λ →
      SatisfiesT1 A ∧ SatisfiesT2 A := fun A hA h =>
    let ⟨_, hC⟩ := h0 A hA h
    satisfiesT1_and_satisfiesT2_of_isTiling hn hC
  have hsub : ∀ Y Z : Finset (ZMod n), Z.Nonempty → ZMod.IsSpectralPair Y Λ →
      ZMod.IsSpectralPair Z Λ → primePowCyclotomicDivisors Y ⊆ primePowCyclotomicDivisors Z := by
    intro Y Z hZ hYΛ hZΛ s hs
    obtain ⟨hsn, hspp, hsd⟩ := mem_primePowCyclotomicDivisors_iff.1 hs
    obtain ⟨p, i, hp, hi, rfl⟩ := (isPrimePow_nat_iff s).1 hspp
    have hk := Nat.ordProj_dvd n p
    have hk' := Nat.pow_succ_factorization_not_dvd (NeZero.ne n) hp
    have hmem : i ∈ levels p (n.factorization p) Y :=
      mem_levels.2 ⟨⟨hi, (hp.pow_dvd_iff_le_factorization (NeZero.ne n)).1 hsn⟩, hsd⟩
    refine mem_primePowCyclotomicDivisors_iff.2 ⟨hsn, hspp, (mem_levels.1 (?_ :
      i ∈ levels p (n.factorization p) Z)).2⟩
    by_cases hp2 : p ^ 2 ∣ n
    · have : NeZero (p * n) := ⟨mul_ne_zero hp.ne_zero (NeZero.ne n)⟩
      have hpΛ : p ∣ Λ.card := hYΛ.card_eq ▸ (dvd_pow_self p
        (Finset.card_ne_zero_of_mem hmem)).trans (pow_card_levels_dvd hp hk Y)
      exact levels_subset_of_common_spectrum hp hk hk' (fun L B hL hLB =>
        let ⟨_, hC⟩ := h1 p hp hp2 hpΛ L B (Finset.card_pos.1 (hL ▸
          Nat.mul_pos hp.pos (h₀.card_eq ▸ hA₀.card_pos))) hL hLB
        hC.satisfiesT1_left) hYΛ hZΛ hmem
    · refine levels_subset_of_card_eq hp hk hk' ?_ (hYΛ.card_eq.trans hZΛ.card_eq.symm)
        (hT Z hZ hZΛ).1 hmem
      by_contra hk1
      exact hp2 ((pow_dvd_pow p (by lia)).trans hk)
  refine ⟨complementStandardSet A₀, fun A hA h => ?_⟩
  rw [complementStandardSet_def, (hsub A₀ A hA h₀ h).antisymm (hsub A A₀ hA₀ h h₀),
    ← complementStandardSet_def]
  exact isTiling_complementStandardSet_of_satisfiesT1_of_satisfiesT2 (hT A hA h).1 (hT A hA h).2

/-- **A length with at most two prime factors has common complements.** -/
theorem hasCommonComplements_of_card_primeFactors_le_two {n : ℕ} (hn : n.primeFactors.card ≤ 2) :
    HasCommonComplements n := by
  intro _ Λ
  have hT : ∀ {m : ℕ} [NeZero m], m.primeFactors.card ≤ 2 → ∀ A B : Finset (ZMod m),
      A.Nonempty → ZMod.IsSpectralPair A B → ∃ C, IsTiling A C := fun hm A B hA h =>
    (fugledeOnClock_of_card_primeFactors_le_two hm A hA).2
      ((isSpectral_iff_zmod_isSpectral A).2 (ZMod.isSpectral_iff.2 ⟨B, h⟩))
  refine hasCommonComplement_of_isTiling ((Finset.card_filter_le _ _).trans hn)
    (fun A hA h => hT hn A Λ hA h) fun p hp hp2 _ _ L B hL _ hLB => hT ?_ L B hL hLB
  rwa [Nat.primeFactors_mul hp.ne_zero (NeZero.ne n), hp.primeFactors, Finset.union_eq_right.2
    (Finset.singleton_subset_iff.2 (Nat.mem_primeFactors.2
      ⟨hp, (dvd_pow_self p two_ne_zero).trans hp2, NeZero.ne n⟩))]

/-- **Size a multiple of the cofactor.** On `n = p ^ a * r` pulses, `p` a prime that does not divide
`r`, a spectrum whose size is a multiple of `r` has a common complement. -/
theorem hasCommonComplement_of_dvd_card {p a r : ℕ} (hn : n = p ^ a * r) (hp : p.Prime)
    (hpr : p.Coprime r) {Λ : Finset (ZMod n)} (hr : r ∣ Λ.card) : HasCommonComplement Λ := by
  refine hasCommonComplement_of_imp fun A₀ hA₀ h₀ => ?_
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => NeZero.ne n (by rw [hn, h, mul_zero])
  obtain ⟨T, hT⟩ := exists_isTiling_of_dvd_card_of_eq hn hp hr0 hpr hA₀ h₀ (h₀.card_eq ▸ hr)
  obtain ⟨m, hm⟩ := hr
  have hmn : r * m ∣ r * p ^ a := by
    rw [mul_comm r (p ^ a), ← hn, ← hm, ← h₀.card_eq]
    exact ⟨T.card, hT.card_mul_card.symm⟩
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).1 (Nat.dvd_of_mul_dvd_mul_left hr0 hmn)
  obtain ⟨D, hD, hinj⟩ := complement_pow_mul hn hp (hp.coprime_iff_not_dvd.1 hpr) hj Λ
  refine ⟨D, fun A _ h => isTiling_of_card_of_inj (by rw [h.card_eq, hm, mul_comm, hD]) ?_⟩
  exact fun a ha a' ha' t ht t' ht' he => hinj A h (h.card_eq.trans hm) a ha a' ha' t' ht' t ht
    (by linear_combination he)

open UnusedPrime UnusedPrimePow in
/-- **An odd prime power prime to the size of the spectrum can be removed**, for common
complements. -/
theorem HasCommonComplements.hasCommonComplement_of_not_dvd_card {n p e b : ℕ} [NeZero n] [NeZero b]
    (hb : HasCommonComplements b) (hn : n = p ^ e * b) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpb : p.Coprime b) {Λ : Finset (ZMod n)} (hk : ¬ p ∣ Λ.card) :
    HasCommonComplement Λ := by
  classical
  subst hn
  have := Fact.mk hp
  obtain ⟨T, hT⟩ := hb (Λ.image fun β => modB (p ^ e) b β * (invP (p ^ e) b : ZMod b))
  refine ⟨Finset.univ.filter fun x => modB (p ^ e) b x ∈ T, fun A hA h => ?_⟩
  obtain ⟨hinj, hspec⟩ := isSpectralPair_image_modB_pow hp2 hpb h (h.card_eq ▸ hk)
  exact isTiling_of_image_castHom (dvd_mul_left b (p ^ e)) hinj (hT _ (hA.image _) hspec)

end CommonComplement

end TilingCanons
