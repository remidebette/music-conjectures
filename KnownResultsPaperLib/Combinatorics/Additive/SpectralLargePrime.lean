module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralTwoPrimes
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralThreePrimes
public import KnownResultsPaperLib.Combinatorics.Additive.VuzaConstruction
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Fuglede's conjecture when one prime is larger than the rest of the length

Let `M` have at most two prime factors and let `q > M` be a prime. On `q M` pulses a nonempty rhythm
tiles if and only if it is spectral (`TilingCanons.fugledeOnClock_prime_mul_of_lt`). So it is on
`72 q` pulses for every prime `q > 72` (`fugledeOnClock_seventyTwo_mul_prime`).

**Source.** G. Somlai, *Fuglede's conjecture on cyclic groups of square-free order: the case of
rapidly growing prime factors*, arXiv:2607.26534v1: step 3 below is his Proposition 3.2 p. 8, for
every `M`; Theorem 1.1 p. 3 is the statement for `M` square-free; the remark p. 10 says what a
general `M` needs, namely one complement for all the sets with a given spectrum. For two prime
factors that is supplied by S. Fan, G. Kiss, *pd-tilings of cyclic groups with two prime divisors*,
arXiv:2612.15147v1, Lemma 3.1 p. 9 and Corollary 1.4 p. 3. Step 2 is another way to the same end.
This file adds to Somlai's step the case of `M` with repeated primes and at most two prime factors.
A sufficient condition for a common complement is Proposition 4 p. 5 of B. Farkas, M. Matolcsi,
P. Móra, *On Fuglede's conjecture and the existence of universal spectra*, J. Fourier Anal. Appl. 12
(2006), arXiv:math/0612016v1; it is not used here.
For tilings with one large prime: I. Łaba, I. Londner, *Splitting for integer tilings*,
arXiv:2407.11374v1, Theorem 1.2 p. 2 (not used here). The argument in full is in
`notes/problems/fuglede-large-prime.md`.

**The proof.** A set of `ℤ/pM` is the *interleaving* of `p` sets of `ℤ/M`, its *voices*: the voice
`j` holds the `x` with `j + p x` in the set.

1. If `Φ_d(T^p)` divides the mask of an interleaving, `Φ_d` divides the masks of all the voices
   (`cyclotomic_dvd_of_expand_dvd`).
2. Voices with a common spectrum interleave to a spectral set (`isSpectralPair_interleave`). When
   (T1) holds on `ℤ/pM`, it follows that two sets with a common spectrum have the same divisors
   `Φ_{p^i}` (`levels_subset_of_common_spectrum`).
3. For `A` spectral in `ℤ/qM`, `q > M`, one class modulo `q` of the spectrum is a spectrum of
   every voice of `A` (`exists_common_spectrum`): the frequencies that no other frequency meets
   modulo `M` are at most `M`, so some class has none. The class depends only on the spectrum.
4. Say that `ℤ/n` *has common complements* when all the sets with one spectrum have a tiling
   complement in common (`HasCommonComplements`). By step 2 it holds when `n` has at most two prime
   factors: the standard complement of Coven and Meyerowitz depends only on the divisors `Φ_{p^i}`
   (`hasCommonComplements_of_card_primeFactors_le_two`).
5. It passes from `ℤ/M` to `ℤ/qM` (`HasCommonComplements.prime_mul_of_lt`): a common complement of
   the voices, on the multiples of `q`, completes the set (`isTiling_interleave_of_voice`); when `q`
   does not divide the size it can be removed (`HasCommonComplements.exists_of_not_dvd_card`).
   `SpectralPrimeChain.lean` repeats this step.

**From PaperLib** (google-deepmind/formal-papers, AI-written and agent-reviewed), in
`Combinatorics/IntegerTiling/`: masks, (T1) and (T2) (`Defs.lean`), the standard complement
(`StandardSet.lean`, `isTiling_complementStandardSet_of_satisfiesT1_of_satisfiesT2`), and the uniform
distribution given by `Φ_p` (`Basic.lean`, `cyclotomic_prime_pow_dvd_setMaskPoly_iff`). The voices are the `cosetSlice` of
`SubgroupReduction.lean`, there sets of `ℤ/(n/p)`; here the length is written `p M` and they are
sets of `ℤ/M`, so that sets of `ℤ/M` can be interleaved.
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
of `ℤ/pM`: interleave one copy of `Y` with `p - 1` copies of `Z`. -/
theorem levels_subset_of_common_spectrum [NeZero (p * M)] (hp : p.Prime) {k : ℕ}
    (hk : p ^ k ∣ M) (hk' : ¬ p ^ (k + 1) ∣ M)
    (hT1 : ∀ L B : Finset (ZMod (p * M)), L.Nonempty → ZMod.IsSpectralPair L B → SatisfiesT1 L)
    {Y Z Λ : Finset (ZMod M)} (hY : Y.Nonempty) (hYΛ : ZMod.IsSpectralPair Y Λ)
    (hZΛ : ZMod.IsSpectralPair Z Λ) : levels p k Y ⊆ levels p k Z := by
  classical
  set W : ℕ → Finset (ZMod M) := fun j => if j = 0 then Y else Z with hW
  have hWΛ : ∀ j < p, ZMod.IsSpectralPair (W j) Λ := fun j _ => by
    by_cases hj : j = 0 <;> simp [hW, hj, hYΛ, hZΛ]
  have hcard : (interleave p W).card = p * Y.card := by
    rw [card_interleave, Finset.sum_congr rfl fun j hj =>
      (hWΛ j (Finset.mem_range.1 hj)).card_eq.trans hYΛ.card_eq.symm]
    simp
  have hne : (interleave p W).Nonempty :=
    Finset.card_pos.1 (hcard ▸ Nat.mul_pos hp.pos hY.card_pos)
  have h1 := hT1 _ _ hne (isSpectralPair_interleave hp hWΛ)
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

end CommonSpectrum

section LargePrime

variable {q M : ℕ}

/-- The order of a multiple of `q` in `ℤ/qM`. -/
theorem order_of_dvd (hq : q.Prime) (hqM : q.Coprime M) {x : ℕ} (hx : q ∣ x) :
    q * M / Nat.gcd x (q * M) = M / Nat.gcd x M := by
  rw [hqM.gcd_mul x, Nat.gcd_eq_right hx, Nat.mul_div_mul_left _ _ hq.pos]

/-- The order of a number prime to `q` in `ℤ/qM`. -/
theorem order_of_not_dvd (hq : q.Prime) (hqM : q.Coprime M) {x : ℕ} (hx : ¬ q ∣ x) :
    q * M / Nat.gcd x (q * M) = q * (M / Nat.gcd x M) := by
  rw [hqM.gcd_mul x, Nat.Coprime.symm ((hq.coprime_iff_not_dvd).2 hx), one_mul,
    Nat.mul_div_assoc _ (Nat.gcd_dvd_right x M)]

variable [NeZero M] [NeZero (q * M)]

/-- Two elements of `A` agree modulo `M`: so `Φ_q` divides the mask of a spectrum. -/
theorem cyclotomic_prime_dvd_of_lt (hq : q.Prime) (hqM : q.Coprime M)
    {A B : Finset (ZMod (q * M))} (h : ZMod.IsSpectralPair A B) (hlt : M < A.card) :
    cyclotomic q ℤ ∣ setMaskPoly B := by
  obtain ⟨a, ha, a', ha', hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := A) (t := Finset.range M) (f := fun a => a.val % M) (by simpa using hlt)
    fun a _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ (NeZero.pos M)))
  have hM := (dvd_val_sub_iff (dvd_mul_left M q) a a').2 he
  have hqn : ¬ q ∣ (a - a').val := fun hd => hne (sub_eq_zero.1 ((ZMod.val_eq_zero _).1
    (Nat.eq_zero_of_dvd_of_lt (hqM.mul_dvd_of_dvd_of_dvd hd hM) (a - a').val_lt)))
  have := cyclotomic_dvd_of_isSpectralPair h.symm ha ha' hne
  rwa [order_of_not_dvd hq hqM hqn, Nat.gcd_eq_right hM, Nat.div_self (NeZero.pos M),
    mul_one] at this

/-- **One class of the spectrum serves for all the voices**, when `q > M`. -/
theorem exists_common_spectrum (hq : q.Prime) (hMq : M < q) {B : Finset (ZMod (q * M))} {m : ℕ}
    (hm : B.card = q * m) (hm0 : 0 < m) :
    ∃ Λ : Finset (ZMod M), ∀ A : Finset (ZMod (q * M)), ZMod.IsSpectralPair A B →
      ∀ j < q, ZMod.IsSpectralPair (voice A j) Λ ∧ (voice A j).card = m := by
  classical
  have hqM : q.Coprime M := (hq.coprime_iff_not_dvd).2 fun hd =>
    absurd (Nat.le_of_dvd (NeZero.pos M) hd) (by lia)
  have hlt : M < B.card := hm ▸ hMq.trans_le (Nat.le_mul_of_pos_right q hm0)
  -- the frequencies that no other one meets modulo `M`
  set E := B.filter fun b => ∀ c ∈ B, c.val % M = b.val % M → c = b with hE
  have hEcard : E.card ≤ M := by
    have := Finset.card_le_card_of_injOn (s := E) (t := Finset.range M) (fun b => b.val % M)
      (fun b _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ (NeZero.pos M))))
      fun b hb c hc he => (Finset.mem_filter.1 hc).2 b (Finset.mem_filter.1 hb).1 he
    simpa using this
  obtain ⟨i, hi, hiE⟩ : ∃ i ∈ Finset.range q, i ∉ E.image fun b => b.val % q :=
    Finset.exists_mem_notMem_of_card_lt_card
      ((Finset.card_image_le.trans hEcard).trans_lt (by simpa using hMq))
  replace hi := Finset.mem_range.1 hi
  -- the class `i` of `B`, read modulo `M`
  let e : ZMod M → ZMod (q * M) := fun x => ((i + q * x.val : ℕ) : ZMod (q * M))
  have hev : ∀ x, (e x).val = i + q * x.val := fun x => val_interleave hi x
  have heinj : ∀ x y, (e x).val % M = (e y).val % M → x = y := fun x y hxy => by
    rw [hev, hev] at hxy
    have h1 : q * x.val ≡ q * y.val [MOD M] := Nat.ModEq.add_left_cancel' i hxy
    have h2 : x.val ≡ y.val [MOD M] := Nat.ModEq.cancel_left_of_coprime hqM.symm h1
    exact ZMod.val_injective M (by
      rwa [Nat.ModEq, Nat.mod_eq_of_lt x.val_lt, Nat.mod_eq_of_lt y.val_lt] at h2)
  set π := ZMod.castHom (dvd_mul_left M q) (ZMod M)
  have hπ : ∀ z : ZMod (q * M), (π z).val = z.val % M := fun z => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  have hπinj : Function.Injective fun x => π (e x) := fun x y hxy => heinj x y (by
    rw [← hπ, ← hπ]; exact congrArg ZMod.val hxy)
  refine ⟨(voice B i).image fun x => π (e x), fun A h j hj => ?_⟩
  have hvA : (voice A j).card = m := card_voice_eq_of_cyclotomic_dvd hq
    (cyclotomic_prime_dvd_of_lt hq hqM h.symm hlt) (h.card_eq.trans hm) hj
  have hvB : (voice B i).card = m := card_voice_eq_of_cyclotomic_dvd hq
    (cyclotomic_prime_dvd_of_lt hq hqM h (h.card_eq ▸ hlt)) hm hi
  refine ⟨?_, hvA⟩
  refine isSpectralPair_of_cyclotomic_dvd
    (by rw [Finset.card_image_of_injective _ hπinj, hvA, hvB]) ?_
  intro l hl l' hl' hne
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hl'
  have hxB : e x ∈ B := (Finset.mem_filter.1 hx).2
  have hyB : e y ∈ B := (Finset.mem_filter.1 hy).2
  have hexy : e x ≠ e y := fun h0 => hne (by simp only [h0])
  -- another frequency `c` meets `e x` modulo `M`
  obtain ⟨c, hcB, hcM, hcx⟩ : ∃ c ∈ B, c.val % M = (e x).val % M ∧ c ≠ e x := by
    by_contra hcon
    push Not at hcon
    refine hiE (Finset.mem_image.2 ⟨e x, Finset.mem_filter.2 ⟨hxB, hcon⟩, ?_⟩)
    rw [hev, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  have hq1 : q ∣ (e x - e y).val := (dvd_val_sub_iff (dvd_mul_right q M) _ _).2 (by
    rw [hev, hev, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left])
  have hq2 : ¬ q ∣ (c - e y).val := fun hd => hcx (by
    have h1 := (dvd_val_sub_iff (dvd_mul_right q M) _ _).1 hd
    have h2 := (dvd_val_sub_iff (dvd_mul_right q M) _ _).1 hq1
    have h3 : q ∣ (c - e x).val := (dvd_val_sub_iff (dvd_mul_right q M) _ _).2 (h1.trans h2.symm)
    have h4 : M ∣ (c - e x).val := (dvd_val_sub_iff (dvd_mul_left M q) _ _).2 hcM
    exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt
      (hqM.mul_dvd_of_dvd_of_dvd h3 h4) (c - e x).val_lt)))
  have hcy : c ≠ e y := fun h0 => hq2 (by rw [h0, sub_self, ZMod.val_zero]; exact dvd_zero q)
  have hπc : π c = π (e x) := ZMod.val_injective M (by rw [hπ, hπ, hcM])
  have hg : ∀ z w : ZMod (q * M), Nat.gcd (z - w).val M = Nat.gcd (π z - π w).val M :=
    fun z w => by rw [← map_sub, hπ, Nat.gcd_comm _ M, Nat.gcd_rec M, Nat.gcd_comm]
  set d := M / Nat.gcd (π (e x) - π (e y)).val M with hd
  have hd1 := cyclotomic_dvd_of_isSpectralPair h hxB hyB hexy
  rw [order_of_dvd hq hqM hq1, hg, ← hd] at hd1
  have hd2 := cyclotomic_dvd_of_isSpectralPair h hcB hyB hcy
  rw [order_of_not_dvd hq hqM hq2, hg, hπc, ← hd] at hd2
  have hdM : d ∣ M := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
  have hqd : ¬ q ∣ d := fun h0 => absurd (Nat.le_of_dvd (NeZero.pos M) (h0.trans hdM)) (by lia)
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdM (NeZero.pos M)
  have hd1' : 1 < d := by
    refine lt_of_le_of_ne hd0 fun h0 => hne ?_
    have h1 : Nat.gcd (π (e x) - π (e y)).val M = M := by
      have := Nat.div_mul_cancel (Nat.gcd_dvd_right (π (e x) - π (e y)).val M)
      rwa [← hd, ← h0, one_mul] at this
    exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt
      (h1.symm.dvd.trans (Nat.gcd_dvd_left _ _)) (ZMod.val_lt _)))
  refine cyclotomic_dvd_of_expand_dvd (p := q) (V := voice A) ?_ hj hd1'
  rw [interleave_voice hq.pos, cyclotomic_expand_eq_cyclotomic_mul hq hqd, mul_comm d q]
  have hirr := cyclotomic.irreducible (Nat.mul_pos hq.pos hd0)
  refine IsRelPrime.mul_dvd ((hirr.isRelPrime_iff_not_dvd).2 fun h0 => ?_) hd2 hd1
  exact hqd (cyclotomic_injective (eq_of_monic_of_associated (cyclotomic.monic _ ℤ)
    (cyclotomic.monic _ ℤ) (hirr.associated_of_dvd (cyclotomic.irreducible hd0) h0)) ▸
      dvd_mul_right q d)

end LargePrime

section CommonComplement

/-- `ℤ/n` has *common complements* when, for each `Λ`, all the nonempty sets with spectrum `Λ` have
one tiling complement in common. -/
def HasCommonComplements (n : ℕ) : Prop :=
  ∀ [NeZero n] (Λ : Finset (ZMod n)), ∃ C : Finset (ZMod n), ∀ A : Finset (ZMod n),
    A.Nonempty → ZMod.IsSpectralPair A Λ → IsTiling A C

/-- With common complements, and at most two primes squared in the length, Fuglede's conjecture
holds. -/
theorem HasCommonComplements.fugledeOnClock {n : ℕ} [NeZero n] (h : HasCommonComplements n)
    (hn : (n.primeFactors.filter fun t => t ^ 2 ∣ n).card ≤ 2) : FugledeOnClock n :=
  fugledeOnClock_of_spectral_of_sq hn fun A B hA hAB => (h B).imp fun _ hC => hC A hA hAB

/-- With common complements, and at most two primes squared in the length, the spectral sets
satisfy (T1) and (T2). -/
theorem HasCommonComplements.satisfiesT1_and_satisfiesT2 {n : ℕ} [NeZero n]
    (h : HasCommonComplements n) (hn : (n.primeFactors.filter fun t => t ^ 2 ∣ n).card ≤ 2)
    {A B : Finset (ZMod n)} (hA : A.Nonempty) (hAB : ZMod.IsSpectralPair A B) :
    SatisfiesT1 A ∧ SatisfiesT2 A := by
  obtain ⟨C, hC⟩ := h B
  have hT := hC A hA hAB
  exact ⟨hT.satisfiesT1_left, (hT.satisfiesT2_of_card_primeFactors_gcd_le_two
    ((Finset.card_le_card (primeFactors_gcd_subset_of_isTiling hT)).trans hn)).1⟩

/-- **A length with at most two prime factors has common complements**: the sets with spectrum `Λ`
have the same prime-power divisors `Φ_s`, and the standard complement depends only on these. -/
theorem hasCommonComplements_of_card_primeFactors_le_two {n : ℕ} (hn : n.primeFactors.card ≤ 2) :
    HasCommonComplements n := by
  intro _ Λ
  have hT : ∀ {m : ℕ} [NeZero m], m.primeFactors.card ≤ 2 → ∀ A B : Finset (ZMod m),
      A.Nonempty → ZMod.IsSpectralPair A B → SatisfiesT1 A ∧ SatisfiesT2 A := by
    intro m _ hm A B hA h
    obtain ⟨C, hC⟩ := (fugledeOnClock_of_card_primeFactors_le_two hm A hA).2
      ((isSpectral_iff_zmod_isSpectral A).2 (ZMod.isSpectral_iff.2 ⟨B, h⟩))
    exact (tiles_iff_satisfiesT1_and_satisfiesT2 ((Finset.card_le_card (Nat.primeFactors_mono
      ⟨C.card, hC.card_mul_card.symm⟩ (NeZero.ne m))).trans hm)).1 ⟨C, hC⟩
  have hsub : ∀ Y Z : Finset (ZMod n), Y.Nonempty → ZMod.IsSpectralPair Y Λ →
      ZMod.IsSpectralPair Z Λ → primePowCyclotomicDivisors Y ⊆ primePowCyclotomicDivisors Z := by
    intro Y Z hY hYΛ hZΛ s hs
    obtain ⟨hsn, hspp, hsd⟩ := mem_primePowCyclotomicDivisors_iff.1 hs
    obtain ⟨p, i, hp, hi, rfl⟩ := (isPrimePow_nat_iff s).1 hspp
    have : NeZero (p * n) := ⟨mul_ne_zero hp.ne_zero (NeZero.ne n)⟩
    have hpn : (p * n).primeFactors = n.primeFactors := by
      rw [Nat.primeFactors_mul hp.ne_zero (NeZero.ne n), hp.primeFactors, Finset.union_eq_right.2
        (Finset.singleton_subset_iff.2 (Nat.mem_primeFactors.2
          ⟨hp, (dvd_pow_self p hi.ne').trans hsn, NeZero.ne n⟩))]
    have := levels_subset_of_common_spectrum hp (Nat.ordProj_dvd n p)
      (Nat.pow_succ_factorization_not_dvd (NeZero.ne n) hp)
      (fun L B hL hLB => (hT (hpn ▸ hn) L B hL hLB).1) hY hYΛ hZΛ
      (mem_levels.2 ⟨⟨hi, (hp.pow_dvd_iff_le_factorization (NeZero.ne n)).1 hsn⟩, hsd⟩)
    exact mem_primePowCyclotomicDivisors_iff.2 ⟨hsn, hspp, (mem_levels.1 this).2⟩
  by_cases h0 : ∃ A : Finset (ZMod n), A.Nonempty ∧ ZMod.IsSpectralPair A Λ
  · obtain ⟨A₀, hA₀, h₀⟩ := h0
    refine ⟨complementStandardSet A₀, fun A hA h => ?_⟩
    rw [complementStandardSet_def, (hsub A₀ A hA₀ h₀ h).antisymm (hsub A A₀ hA h h₀),
      ← complementStandardSet_def]
    exact isTiling_complementStandardSet_of_satisfiesT1_of_satisfiesT2 (hT hn A Λ hA h).1
      (hT hn A Λ hA h).2
  · exact ⟨∅, fun A hA h => absurd ⟨A, hA, h⟩ h0⟩

/-- A common complement of the voices, on the multiples of `q`, is a complement of the set. -/
theorem isTiling_interleave_of_voice {q M : ℕ} [NeZero M] [NeZero (q * M)] (hq : 0 < q)
    {A : Finset (ZMod (q * M))} {D : Finset (ZMod M)} (h : ∀ j < q, IsTiling (voice A j) D) :
    IsTiling A (D.image fun d => ((q * d.val : ℕ) : ZMod (q * M))) := by
  classical
  refine isTiling_of_forall_exists_add_eq (fun z => ?_) ?_
  · have hz : z.val % q < q := Nat.mod_lt _ hq
    obtain ⟨⟨x, d⟩, ⟨hxd, hsum⟩, -⟩ :=
      isTiling_iff_existsUnique.1 (h _ hz) ((z.val / q : ℕ) : ZMod M)
    obtain ⟨hx, hd⟩ := Finset.mem_product.1 hxd
    refine ⟨_, (Finset.mem_filter.1 hx).2, _, Finset.mem_image_of_mem _ hd, ?_⟩
    have h1 : x.val + d.val ≡ z.val / q [MOD M] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact hsum)
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 ((h1.mul_left' q).add_left (z.val % q))
    rw [Nat.mod_add_div, ZMod.natCast_zmod_val] at h2
    refine Eq.trans ?_ h2
    push_cast
    ring
  · have h1 : A.card = ∑ j ∈ Finset.range q, (voice A j).card := by
      rw [← card_interleave, interleave_voice hq]
    calc A.card * _ ≤ A.card * D.card := Nat.mul_le_mul_left _ Finset.card_image_le
      _ = q * M := by
        rw [h1, Finset.sum_mul, Finset.sum_congr rfl fun j hj =>
          (h j (Finset.mem_range.1 hj)).card_mul_card]
        simp
      _ ≤ q * M := le_rfl

open UnusedPrime UnusedPrimePow in
/-- **An odd prime power prime to the size of the spectrum can be removed**, for common
complements. -/
theorem HasCommonComplements.exists_of_not_dvd_card {n p e b : ℕ} [NeZero n] [NeZero b]
    (hb : HasCommonComplements b) (hn : n = p ^ e * b) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpb : p.Coprime b) {Λ : Finset (ZMod n)} (hk : ¬ p ∣ Λ.card) :
    ∃ C : Finset (ZMod n), ∀ A : Finset (ZMod n), A.Nonempty → ZMod.IsSpectralPair A Λ →
      IsTiling A C := by
  classical
  subst hn
  have := Fact.mk hp
  obtain ⟨T, hT⟩ := hb (Λ.image fun β => modB (p ^ e) b β * (invP (p ^ e) b : ZMod b))
  refine ⟨Finset.univ.filter fun x => modB (p ^ e) b x ∈ T, fun A hA h => ?_⟩
  obtain ⟨hinj, hspec⟩ := isSpectralPair_image_modB_pow hp2 hpb h (h.card_eq ▸ hk)
  exact isTiling_of_image_castHom (dvd_mul_left b (p ^ e)) hinj (hT _ (hA.image _) hspec)

/-- **From `M` to `q M`, for a prime `q > M`**: common complements pass from `ℤ/M` to `ℤ/qM`. -/
theorem HasCommonComplements.prime_mul_of_lt {q M : ℕ} (hq : q.Prime) (hMq : M < q)
    (hM : HasCommonComplements M) : HasCommonComplements (q * M) := by
  classical
  intro hqM0 Λ
  have : NeZero M := ⟨right_ne_zero_of_mul hqM0.out⟩
  have hqM : q.Coprime M := (hq.coprime_iff_not_dvd).2 fun hd =>
    absurd (Nat.le_of_dvd (NeZero.pos M) hd) (by lia)
  rcases Λ.eq_empty_or_nonempty with rfl | hΛ
  · exact ⟨∅, fun A hA h => absurd h.card_eq (by simpa using hA.ne_empty)⟩
  by_cases hqΛ : q ∣ Λ.card
  · obtain ⟨m, hm⟩ := hqΛ
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => hΛ.card_pos.ne' (by rw [hm, h0, mul_zero])
    obtain ⟨Λ', h'⟩ := exists_common_spectrum hq hMq hm hm0
    obtain ⟨D, hD⟩ := hM Λ'
    exact ⟨_, fun A _ h => isTiling_interleave_of_voice hq.pos fun j hj =>
      hD _ (Finset.card_pos.1 ((h' A h j hj).2.symm ▸ hm0)) (h' A h j hj).1⟩
  by_cases hq2 : q = 2
  · -- `q = 2`, `M = 1`
    have hM1 : M = 1 := by have := NeZero.pos M; lia
    refine hasCommonComplements_of_card_primeFactors_le_two ?_ Λ
    rw [hM1, mul_one, hq.primeFactors]
    simp
  · exact hM.exists_of_not_dvd_card (e := 1) (by rw [pow_one]) hq hq2 hqM hqΛ

/-- **Fuglede's conjecture on `q M` pulses**, for `M` with at most two prime factors and every
prime `q > M`. -/
theorem fugledeOnClock_prime_mul_of_lt {q M : ℕ} [NeZero (q * M)] (hq : q.Prime)
    (hM : M.primeFactors.card ≤ 2) (hMq : M < q) : FugledeOnClock (q * M) :=
  HasCommonComplements.fugledeOnClock
    (HasCommonComplements.prime_mul_of_lt hq hMq
      (hasCommonComplements_of_card_primeFactors_le_two hM))
    (mul_comm M q ▸ card_sq_primeFactors_mul_prime_le (right_ne_zero_of_mul (NeZero.ne (q * M)))
      hq hM)

/-- **Fuglede's conjecture on `72 q` pulses**, for every prime `q > 72`. -/
theorem fugledeOnClock_seventyTwo_mul_prime {q : ℕ} [NeZero (72 * q)] (hq : q.Prime)
    (h : 72 < q) : FugledeOnClock (72 * q) := by
  have : NeZero (q * 72) := ⟨mul_ne_zero hq.ne_zero (by norm_num)⟩
  exact (fugledeOnClock_prime_mul_of_lt hq
    (card_primeFactors_pow_mul_pow_le Nat.prime_two Nat.prime_three 3 2) h).of_eq (mul_comm q 72)

end CommonComplement

end TilingCanons
