module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPrimePowerMulPrimeSq
public import MusicConjectures.Metre.SpectralSinglePrime
public import Mathlib.Tactic.NormNum.Prime

/-!
# The mirror law for the levels of a spectral pair, and the case of 720 pulses

For a rhythm `A` of `M` pulses and a prime power `q ^ j` that divides `M`, `j ≥ 1`, call `j` a *level* of `A` at `q`
when the mask of `A` vanishes at the roots of unity of order `q ^ j`, that is when `Φ_(q ^ j)` divides it. PaperLib's
`primePowCyclotomicDivisors A` is the set of these prime powers.

**Statements.** Let `M` have common complements (`HasCommonComplements`), `e` be the exponent of `q` in `M`, and `L` a
spectrum of a nonempty rhythm `A`.
* `HasCommonComplements.primePowCyclotomicDivisors_eq`: two nonempty rhythms with one spectrum have the same levels.
* `HasCommonComplements.cyclotomic_dvd_iff_mirror`: `j` is a level of `A` at `q` exactly when `e + 1 - j` is a level
  of `L` at `q`. So the levels of a spectrum are those of the rhythm, read backwards.
* `cyclotomic_dvd_iff_mirror_of_card_primeFactors_le_two`: this holds for every `M` with at most two prime factors.
* `EqualClasses.of_satisfiesT1`: for a prime `p` that does not divide `M`, the piece `EqualClasses p M` of
  `SpectralSinglePrime.lean` follows from (T1) for the spectral rhythms of `p M` pulses.
* `EqualClasses.of_fugledeOnClock`: so this piece is true whenever Fuglede's conjecture holds on `p M` pulses.
* `fugledeOnClock_sevenHundredTwenty_of`: on `720 = 5 * 144` pulses only `EqualClasses 5 144` and
  `OrthogonalClasses 5 144` are missing.

**Proof of the mirror law.** All the rhythms with one spectrum tile with one complement, and the prime powers that
divide `M` are shared out between the two voices of a tiling: so they have the same levels. By the symmetry of
spectral pairs, all the spectra of `A` have the same levels. One of them is Łaba's spectrum, whose levels are those
of `A` read backwards by its construction.

**Sources.** The mirror law for one odd prime `p`, `M = p ^ n b`, for sizes `p ^ v c` with `b < p c`: A. Uyar,
*Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*, preprint (not refereed),
doi:10.5281/zenodo.25109611, Lemma 3 (reflection) p. 5. A part of it for a spectral set of `p ^ m q ^ n` pulses that
would not tile: R. D. Malikiosis, *On the structure of spectral and tiling subsets of cyclic groups*, Forum Math.
Sigma 10 (2022), e23, Lemma 10.3 p. 22. Łaba's spectrum: I. Łaba, *The spectral set conjecture and multiplicative
properties of roots of polynomials*, J. London Math. Soc. 65 (2002), Thm 1.5(i) p. 3, through PaperLib
(`ZMod.isSpectralPair_t2DualSpectrum`; AI-written, agent-reviewed).
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial UnusedPrime

variable {M : ℕ} [NeZero M]

/-- **Two rhythms with one spectrum have the same levels**, on a length with common complements. -/
theorem HasCommonComplements.primePowCyclotomicDivisors_eq (hM : HasCommonComplements M)
    {Y Z Λ : Finset (ZMod M)} (hY : Y.Nonempty) (hZ : Z.Nonempty) (hYΛ : IsSpectralPair Y Λ)
    (hZΛ : IsSpectralPair Z Λ) : primePowCyclotomicDivisors Y = primePowCyclotomicDivisors Z := by
  obtain ⟨C, hC⟩ := hM Λ
  rw [(hC Y hY hYΛ).symm.primePowCyclotomicDivisors_right_eq_sdiff,
    (hC Z hZ hZΛ).symm.primePowCyclotomicDivisors_right_eq_sdiff]

/-- The levels of Łaba's spectrum are those of the rhythm, read backwards. -/
theorem mem_primePowCyclotomicDivisors_t2DualSpectrum_iff (A : Finset (ZMod M)) {q j : ℕ} (hq : q.Prime)
    (hj : 1 ≤ j) (hjM : j ≤ M.factorization q) :
    q ^ j ∈ primePowCyclotomicDivisors (t2DualSpectrum A) ↔
      q ^ (M.factorization q + 1 - j) ∈ primePowCyclotomicDivisors A := by
  classical
  -- the levels read backwards
  set S : Finset ℕ := (M.divisors.filter IsPrimePow).filter fun s =>
    s.minFac ^ (M.factorization s.minFac + 1 - s.factorization s.minFac) ∈ primePowCyclotomicDivisors A with hS
  have hmem {r i : ℕ} (hr : r.Prime) (hi : 1 ≤ i) (hiM : i ≤ M.factorization r) :
      r ^ i ∈ S ↔ r ^ (M.factorization r + 1 - i) ∈ primePowCyclotomicDivisors A := by
    rw [hS, Finset.mem_filter, hr.pow_minFac (by lia), hr.factorization_pow, Finsupp.single_eq_same]
    refine and_iff_right (Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨?_, NeZero.ne M⟩, hr.isPrimePow.pow (by lia)⟩)
    exact (hr.pow_dvd_iff_le_factorization (NeZero.ne M)).2 hiM
  have hdual : t2DualSpectrum A = spectrumStandardSet M S := by
    ext l
    rw [mem_t2DualSpectrum_iff, mem_spectrumStandardSet_iff]
    refine forall₂_congr fun r hr => ⟨fun h i hi hn => ?_, fun h i hi hn => ?_⟩
    · obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
      refine h (i - 1) (by lia) ?_
      rwa [hmem (Nat.prime_of_mem_primeFactors hr) hi1 hi2,
        show M.factorization r + 1 - i = M.factorization r - (i - 1) by lia] at hn
    · refine h (i + 1) (Finset.mem_Icc.2 ⟨by lia, by lia⟩) ?_
      rwa [hmem (Nat.prime_of_mem_primeFactors hr) (by lia) (by lia),
        show M.factorization r + 1 - (i + 1) = M.factorization r - i by lia]
  rw [hdual, primePowCyclotomicDivisors_spectrumStandardSet (Finset.filter_subset _ _), hmem hq hj hjM]

/-- **The mirror law.** On a length `M` with common complements, `Φ_(q ^ j)` divides the mask of a rhythm exactly when
`Φ_(q ^ (e + 1 - j))` divides that of its spectrum, `e` the exponent of `q` in `M`. -/
theorem HasCommonComplements.cyclotomic_dvd_iff_mirror (hM : HasCommonComplements M) {A L : Finset (ZMod M)}
    (hA : A.Nonempty) (h : IsSpectralPair A L) {q j : ℕ} (hq : q.Prime) (hj : 1 ≤ j)
    (hjM : j ≤ M.factorization q) :
    cyclotomic (q ^ j) ℤ ∣ setMaskPoly A ↔
      cyclotomic (q ^ (M.factorization q + 1 - j)) ℤ ∣ setMaskPoly L := by
  obtain ⟨C, hC⟩ := (hM L).exists_isTiling hA h
  have hd := isSpectralPair_t2DualSpectrum hC.satisfiesT1_left (satisfiesT2_of_isTiling hC)
  have hL : L.Nonempty := Finset.card_pos.1 (h.card_eq ▸ hA.card_pos)
  have hD : (t2DualSpectrum A).Nonempty := Finset.card_pos.1 (hd.card_eq ▸ hA.card_pos)
  have hiff (X : Finset (ZMod M)) {i : ℕ} (hi : 1 ≤ i) (hiM : i ≤ M.factorization q) :
      q ^ i ∈ primePowCyclotomicDivisors X ↔ cyclotomic (q ^ i) ℤ ∣ setMaskPoly X := by
    rw [mem_primePowCyclotomicDivisors_iff, ← and_assoc]
    exact and_iff_right ⟨(hq.pow_dvd_iff_le_factorization (NeZero.ne M)).2 hiM, hq.isPrimePow.pow (by lia)⟩
  rw [← hiff L (by lia) (by lia), hM.primePowCyclotomicDivisors_eq hL hD h.symm hd.symm,
    mem_primePowCyclotomicDivisors_t2DualSpectrum_iff A hq (by lia) (by lia), ← hiff A hj hjM]
  rw [show M.factorization q + 1 - (M.factorization q + 1 - j) = j by lia]

/-- **The mirror law on a length with at most two prime factors.** -/
theorem cyclotomic_dvd_iff_mirror_of_card_primeFactors_le_two (hM : M.primeFactors.card ≤ 2)
    {A L : Finset (ZMod M)} (hA : A.Nonempty) (h : IsSpectralPair A L) {q j : ℕ} (hq : q.Prime) (hj : 1 ≤ j)
    (hjM : j ≤ M.factorization q) :
    cyclotomic (q ^ j) ℤ ∣ setMaskPoly A ↔
      cyclotomic (q ^ (M.factorization q + 1 - j)) ℤ ∣ setMaskPoly L :=
  HasCommonComplements.cyclotomic_dvd_iff_mirror (hasCommonComplements_of_card_primeFactors_le_two hM) hA h hq hj hjM

/-! ### The first piece is a part of (T1) -/

section SinglePrime

variable {p : ℕ} [NeZero (p * M)]

omit [NeZero M] in
/-- If `Φ_p` divides the mask, the classes modulo `p` have equal sizes. -/
theorem card_residueClass_of_cyclotomic_dvd (hp : p.Prime) (hpM : p.Coprime M) {A : Finset (ZMod (p * M))}
    (h : cyclotomic p ℤ ∣ setMaskPoly A) (i : ZMod p) : p * (residueClass p M i A).card = A.card := by
  obtain ⟨x, rfl⟩ := ZMod.castHom_surjective (dvd_mul_right p M) i
  rw [card_residueClass hpM, ← mul_classCount_prime hp (dvd_mul_right p M) h x, classCount]
  congr 2
  exact Finset.filter_congr fun x _ => by rw [← natCast_val_eq_castHom (dvd_mul_right p M)]

omit [NeZero M] in
/-- **(T1) gives the first piece.** -/
theorem EqualClasses.of_satisfiesT1 (hp : p.Prime) (hpM : p.Coprime M)
    (h : ∀ A L : Finset (ZMod (p * M)), A.Nonempty → IsSpectralPair A L → SatisfiesT1 A) : EqualClasses p M := by
  intro A L hA hAL i j
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp only [residueClass, Finset.filter_empty, Finset.image_empty]
  have hk : ¬ p ^ (1 + 1) ∣ p * M := fun hd => hp.coprime_iff_not_dvd.1 hpM
    (Nat.dvd_of_mul_dvd_mul_left hp.pos (by rwa [pow_succ, pow_one] at hd))
  obtain ⟨r, hr⟩ := Finset.card_pos.1 (le_card_levels_of_satisfiesT1 (v := 1) hp hk (h A L hne hAL)
    (by rwa [pow_one]))
  obtain ⟨⟨hr1, hr2⟩, hd⟩ := mem_levels.1 hr
  obtain rfl : r = 1 := by lia
  rw [pow_one] at hd
  exact Nat.eq_of_mul_eq_mul_left hp.pos ((card_residueClass_of_cyclotomic_dvd hp hpM hd i).trans
    (card_residueClass_of_cyclotomic_dvd hp hpM hd j).symm)

omit [NeZero M] in
/-- **The first piece is necessary**: it holds whenever Fuglede's conjecture does on `p M` pulses. -/
theorem EqualClasses.of_fugledeOnClock (hp : p.Prime) (hpM : p.Coprime M) (hF : FugledeOnClock (p * M)) :
    EqualClasses p M :=
  .of_satisfiesT1 hp hpM fun A L hA hAL =>
    let ⟨_, hB⟩ := (hF A hA).2 ((isSpectral_iff_zmod_isSpectral A).2 (ZMod.isSpectral_iff.2 ⟨L, hAL⟩))
    hB.satisfiesT1_left

end SinglePrime

/-! ### 720 pulses -/

/-- **Fuglede's conjecture on 720 pulses, from two pieces**: `720 = 5 * 144`, and 144 has common complements. -/
theorem fugledeOnClock_sevenHundredTwenty_of (h1 : EqualClasses 5 144) (h2 : OrthogonalClasses 5 144) :
    FugledeOnClock 720 :=
  fugledeOnClock_prime_mul (p := 5) (M := 144) Nat.prime_five (by decide) (by decide)
    (hasCommonComplements_of_card_primeFactors_le_two (by decide +kernel)) h1 h2

end TilingCanons
