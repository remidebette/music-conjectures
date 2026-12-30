module

public import KnownResultsPaperLib.Combinatorics.Additive.CovenMeyerowitzConjecture
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSharedComplement

/-!
# Spectral rhythms and a prime that occurs once in the length: a reduction, with its open pieces

A pulse cycle of `N = p M` pulses, `p` a prime that does not divide `M`. A rhythm `A` has `p` *classes*, one for
each remainder `i` modulo `p`: the onsets that are `i` modulo `p`, read modulo `M` (`residueClass p M i A`). For a
spectrum `L` of `A`, `spectrumClass p M L` holds the multiples of `p` in `L`, divided by `p`, as frequencies on `M`
pulses.

Whether a spectral rhythm of `p M` pulses tiles, when this is known on `M` pulses, is open. Here it is cut into
pieces with a name.

**Open pieces.** They are definitions, never assumed in silence: a theorem that uses one has it as a hypothesis.
* `EqualClasses p M`: if `p` divides the number of onsets of a spectral rhythm, its classes have equal sizes.
* `OrthogonalClasses p M`: for such a rhythm, the frequencies of `spectrumClass p M L` are pairwise orthogonal on
  each class.
* `ClassesShareSpectrum p M`: for such a rhythm, `spectrumClass p M L` is a spectrum of each class. This is the two
  others together (`classesShareSpectrum_iff`).
* All the rhythms of `M` pulses with one given spectrum have a tiling complement in common: this is
  `HasCommonComplements M`, already in `SpectralSharedComplement.lean`.

**Proved.**
* `isTiling_of_forall_residueClass`: if all the classes tile with one complement `B'`, then `A` tiles, with the
  multiples of `p` that are in `B'` modulo `M`.
* `HasCommonComplements.prime_mul`: from the pieces on `p` and `M`, to common complements on `p M` pulses, `p` odd.
  So the step can be repeated with another prime. `exists_isTiling_of_classesShareSpectrum` and
  `fugledeOnClock_prime_mul` are the consequences for the tiling of spectral rhythms and for Fuglede's conjecture.
  That Fuglede's conjecture holds on `M` pulses is not a hypothesis: the part used follows from
  `HasCommonComplements M`.

**The prime must occur once.** On 4 pulses, with `p = M = 2`, the first piece is false: the rhythm `{0, 2}` has the
spectrum `{0, 1}`, and its classes have 2 and 0 onsets (`not_equalClasses_two_two`). Exchanging the two, the rhythm
`{0, 1}` with the spectrum `{0, 2}` has equal classes, but `spectrumClass` has 2 frequencies and each class 1 onset.

**Checked on a small case.** The pieces hold on 6 pulses, `p = 3` and `M = 2` (`equalClasses_three_two`,
`orthogonalClasses_three_two`), by going through all pairs of sets with the sums of roots of unity read in the field
with 7 elements.

**Sources.** The case where `p` does not divide the number of onsets
(`HasCommonComplements.hasCommonComplement_of_not_dvd_card`), and the use of a common complement: A. Uyar, *Fuglede's
conjecture on cyclic groups of orders p^n m and p^n q^a m*, preprint (not refereed), doi:10.5281/zenodo.25109611,
Lemma 1 p. 4 and Proposition 7 pp. 7-8.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial UnusedPrime

/-! ### The classes and the pieces -/

section Defs

variable (p M : ℕ)

/-- The class `i` of a rhythm of `p M` pulses: its onsets that are `i` modulo `p`, read modulo `M`. -/
noncomputable def residueClass (i : ZMod p) (A : Finset (ZMod (p * M))) : Finset (ZMod M) :=
  (A.filter fun x => modP p M x = i).image (modB p M)

/-- The multiples of `p` in a set of frequencies on `p M` pulses, divided by `p`. -/
def spectrumClass [NeZero M] (L : Finset (ZMod (p * M))) : Finset (ZMod M) :=
  Finset.univ.filter fun y => ((p * y.val : ℕ) : ZMod (p * M)) ∈ L

variable [NeZero M] [NeZero (p * M)]

/-- **Open piece.** If `p` divides the number of onsets of a spectral rhythm of `p M` pulses, its classes modulo `p`
have equal sizes. Meant for a prime `p` that does not divide `M`. -/
def EqualClasses : Prop :=
  ∀ A L : Finset (ZMod (p * M)), p ∣ A.card → IsSpectralPair A L →
    ∀ i j, (residueClass p M i A).card = (residueClass p M j A).card

/-- **Open piece.** If `p` divides the number of onsets of a rhythm with spectrum `L`, the multiples of `p` in `L`,
divided by `p`, are pairwise orthogonal on each class. Meant for a prime `p` that does not divide `M`. -/
def OrthogonalClasses : Prop :=
  ∀ A L : Finset (ZMod (p * M)), p ∣ A.card → IsSpectralPair A L → ∀ i,
    ∀ y ∈ spectrumClass p M L, ∀ y' ∈ spectrumClass p M L, y ≠ y' →
      ∑ a ∈ residueClass p M i A, stdAddChar (a * (y - y')) = 0

/-- **Open piece.** If `p` divides the number of onsets of a rhythm with spectrum `L`, the multiples of `p` in `L`,
divided by `p`, are a spectrum of each class. Meant for a prime `p` that does not divide `M`. -/
def ClassesShareSpectrum : Prop :=
  ∀ A L : Finset (ZMod (p * M)), p ∣ A.card → IsSpectralPair A L →
    ∀ i, IsSpectralPair (residueClass p M i A) (spectrumClass p M L)

end Defs

variable {p M : ℕ} [NeZero M] [NeZero (p * M)]

omit [NeZero M] [NeZero (p * M)] in
theorem mem_residueClass {i : ZMod p} {A : Finset (ZMod (p * M))} {y : ZMod M} :
    y ∈ residueClass p M i A ↔ ∃ a ∈ A, modP p M a = i ∧ modB p M a = y := by
  simp only [residueClass, Finset.mem_image, Finset.mem_filter, and_assoc]

omit [NeZero M] in
theorem card_residueClass (hpM : p.Coprime M) (i : ZMod p) (A : Finset (ZMod (p * M))) :
    (residueClass p M i A).card = (A.filter fun x => modP p M x = i).card :=
  Finset.card_image_of_injOn fun _ hx _ hy h => (eq_iff_modP_modB hpM).2
    ⟨(Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm, h⟩

omit [NeZero M] in
theorem sum_card_residueClass [NeZero p] (hpM : p.Coprime M) (A : Finset (ZMod (p * M))) :
    ∑ i, (residueClass p M i A).card = A.card := by
  simp only [card_residueClass hpM]
  exact (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)).symm

/-- `spectrumClass` has as many elements as the class `0`. -/
theorem card_spectrumClass (hpM : p.Coprime M) (L : Finset (ZMod (p * M))) :
    (spectrumClass p M L).card = (residueClass p M 0 L).card := by
  have hp : 0 < p := Nat.pos_of_ne_zero (left_ne_zero_of_mul (NeZero.ne (p * M)))
  have hval (y : ZMod M) : ((p * y.val : ℕ) : ZMod (p * M)).val = p * y.val :=
    ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left y.val_lt hp)
  rw [card_residueClass hpM]
  refine Finset.card_bij (fun y _ => ((p * y.val : ℕ) : ZMod (p * M))) (fun y hy => ?_)
    (fun y _ y' _ h => ?_) fun x hx => ?_
  · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy).2, by simp⟩
  · have h1 := congrArg ZMod.val h
    rw [hval, hval] at h1
    exact ZMod.val_injective M (Nat.eq_of_mul_eq_mul_left hp h1)
  · obtain ⟨hxL, hx0⟩ := Finset.mem_filter.1 hx
    obtain ⟨t, ht⟩ := (dvd_val_iff (dvd_mul_right p M) x).2 hx0
    have htM : t < M := Nat.lt_of_mul_lt_mul_left (a := p) (ht ▸ x.val_lt)
    have he : ((p * (t : ZMod M).val : ℕ) : ZMod (p * M)) = x := by
      rw [ZMod.val_natCast_of_lt htM, ← ht, ZMod.natCast_zmod_val]
    exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, he ▸ hxL⟩, he⟩

/-- The third piece is the first two together. -/
theorem classesShareSpectrum_iff (hp : p.Prime) (hpM : p.Coprime M) :
    ClassesShareSpectrum p M ↔ EqualClasses p M ∧ OrthogonalClasses p M := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨fun h => ⟨fun A L hA hAL i j => ?_, fun A L hA hAL i => (isSpectralPair_iff.1 (h A L hA hAL i)).2⟩,
    fun ⟨h1, h2⟩ A L hA hAL i => isSpectralPair_iff.2 ⟨?_, h2 A L hA hAL i⟩⟩
  · rw [(h A L hA hAL i).card_eq, (h A L hA hAL j).card_eq]
  · -- each class of `A` and of `L` has `|A| / p` elements
    have key (X Y : Finset (ZMod (p * M))) (hX : p ∣ X.card) (hXY : IsSpectralPair X Y) (i : ZMod p) :
        X.card = p * (residueClass p M i X).card := by
      rw [← sum_card_residueClass hpM X, Finset.sum_congr rfl fun j _ => h1 X Y hX hXY j i]
      simp [ZMod.card]
    rw [card_spectrumClass hpM]
    refine Nat.eq_of_mul_eq_mul_left hp.pos ?_
    rw [← key A L hA hAL, ← key L A (hAL.card_eq ▸ hA) hAL.symm, hAL.card_eq]

/-! ### The reduction -/

omit [NeZero M] in
/-- **Classes that tile with one complement.** If every class of `A` tiles the cycle of `M` pulses with the same
complement `B'`, then `A` tiles the cycle of `p M` pulses, with the multiples of `p` that are in `B'` modulo `M`. -/
theorem isTiling_of_forall_residueClass (hpM : p.Coprime M) {A : Finset (ZMod (p * M))} {B' : Finset (ZMod M)}
    (h : ∀ i, IsTiling (residueClass p M i A) B') :
    IsTiling A (Finset.univ.filter fun x => p ∣ x.val ∧ modB p M x ∈ B') := by
  rw [isTiling_iff_existsUnique]
  intro x
  obtain ⟨⟨y, t⟩, ⟨hmem, hsum⟩, huniq⟩ := isTiling_iff_existsUnique.1 (h (modP p M x)) (modB p M x)
  obtain ⟨hy, ht⟩ := Finset.mem_product.1 hmem
  obtain ⟨a, ha, hai, rfl⟩ := mem_residueClass.1 hy
  refine ⟨(a, x - a), ⟨Finset.mem_product.2 ⟨ha, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩⟩, by simp⟩, ?_⟩
  · rw [dvd_val_iff (dvd_mul_right p M), map_sub, hai, sub_self]
  · rw [map_sub, ← hsum]
    simpa using ht
  · rintro ⟨b, c⟩ ⟨hbc, rfl⟩
    obtain ⟨hb, hc⟩ := Finset.mem_product.1 hbc
    obtain ⟨-, hc0, hcB⟩ := Finset.mem_filter.1 hc
    rw [dvd_val_iff (dvd_mul_right p M)] at hc0
    have hbi : modP p M b = modP p M (b + c) := by rw [map_add, hc0, add_zero]
    have h1 := huniq (modB p M b, modB p M c)
      ⟨Finset.mem_product.2 ⟨mem_residueClass.2 ⟨b, hb, hbi, rfl⟩, hcB⟩, (map_add _ b c).symm⟩
    obtain rfl : b = a := (eq_iff_modP_modB hpM).2 ⟨hbi.trans hai.symm, congrArg Prod.fst h1⟩
    simp

/-- **From `M` to `p M` pulses**, for an odd prime `p` that does not divide `M`: if the classes of the spectral
rhythms share a spectrum, common complements pass from `M` to `p M`. -/
theorem HasCommonComplements.prime_mul (hp : p.Prime) (hp2 : p ≠ 2) (hpM : p.Coprime M)
    (hM : HasCommonComplements M) (h : ClassesShareSpectrum p M) : HasCommonComplements (p * M) := by
  intro _ Λ
  by_cases hk : p ∣ Λ.card
  swap
  · exact hM.hasCommonComplement_of_not_dvd_card (e := 1) (by rw [pow_one]) hp hp2 hpM hk
  obtain ⟨C, hC⟩ := hM (spectrumClass p M Λ)
  refine ⟨_, fun A hA hAΛ => isTiling_of_forall_residueClass hpM fun i => hC _ ?_ (h A Λ (hAΛ.card_eq ▸ hk) hAΛ i)⟩
  -- one class is not empty, and all have the same size
  obtain ⟨a, ha⟩ := hA
  have h1 (j) := (h A Λ (hAΛ.card_eq ▸ hk) hAΛ j).card_eq
  rw [← Finset.card_pos, h1 i, ← h1 (modP p M a)]
  exact Finset.card_pos.2 ⟨_, mem_residueClass.2 ⟨a, ha, rfl, rfl⟩⟩

/-- **Every nonempty spectral rhythm of `p M` pulses tiles**, from the pieces on `p` and `M`. -/
theorem exists_isTiling_of_classesShareSpectrum (hp : p.Prime) (hp2 : p ≠ 2) (hpM : p.Coprime M)
    (hM : HasCommonComplements M) (h1 : EqualClasses p M) (h2 : OrthogonalClasses p M)
    {A : Finset (ZMod (p * M))} (hA : A.Nonempty) (hs : TilingCanons.IsSpectral A) : ∃ C, IsTiling A C := by
  obtain ⟨Λ, hΛ⟩ := ZMod.isSpectral_iff.1 ((isSpectral_iff_zmod_isSpectral A).1 hs)
  exact (hM.prime_mul hp hp2 hpM ((classesShareSpectrum_iff hp hpM).2 ⟨h1, h2⟩) Λ).exists_isTiling hA hΛ

/-- **Fuglede's conjecture on `p M` pulses**, from the pieces on `p` and `M`. -/
theorem fugledeOnClock_prime_mul (hp : p.Prime) (hp2 : p ≠ 2) (hpM : p.Coprime M)
    (hM : HasCommonComplements M) (h1 : EqualClasses p M) (h2 : OrthogonalClasses p M) :
    FugledeOnClock (p * M) := fun _ hA =>
  ⟨fun ⟨_, hB⟩ => (isSpectral_of_isTiling hB).1,
    exists_isTiling_of_classesShareSpectrum hp hp2 hpM hM h1 h2 hA⟩

/-! ### Small cases -/

section Examples

/-- A sum of `n`-th roots of unity that vanishes in `ℂ` vanishes in every ring without zero divisors, at a primitive
root there. -/
theorem sum_pow_val_eq_zero {n : ℕ} [NeZero n] {R : Type*} [CommRing R] [IsDomain R] {g : R}
    (hg : IsPrimitiveRoot g n) {A : Finset (ZMod n)} {ξ : ZMod n} (h : ∑ a ∈ A, stdAddChar (a * ξ) = 0) :
    ∑ a ∈ A, g ^ (a * ξ).val = 0 := by
  have hprim := isPrimitiveRoot_zeta (N := n)
  have h0 : aeval (zeta n) (∑ a ∈ A, X ^ (a * ξ).val : ℤ[X]) = 0 := by
    simpa [stdAddChar_eq_zeta_pow] using h
  have h1 := minpoly.isIntegrallyClosed_dvd (hprim.isIntegral (NeZero.pos n)) h0
  rw [← cyclotomic_eq_minpoly hprim (NeZero.pos n)] at h1
  obtain ⟨q, hq⟩ := h1
  have h2 := congrArg (eval₂ (Int.castRingHom R) g) hq
  have h3 : eval₂ (Int.castRingHom R) g (cyclotomic n ℤ) = 0 := by
    rw [← eval_map, map_cyclotomic]
    exact hg.isRoot_cyclotomic (NeZero.pos n)
  rw [eval₂_mul, h3, zero_mul, eval₂_finsetSum] at h2
  simpa using h2

/-- `3` is a primitive sixth root of unity modulo 7. -/
private theorem isPrimitiveRoot_three : IsPrimitiveRoot (3 : ZMod 7) (3 * 2) :=
  IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide) fun l h0 h1 => by interval_cases l <;> decide

set_option synthInstance.maxSize 256 in
/-- On 6 pulses, through all pairs of sets: a rhythm with a spectrum and 0, 3 or 6 onsets has equal classes modulo
3, and they are full when two frequencies are multiples of 3. -/
private theorem check_six : ∀ A L : Finset (ZMod (3 * 2)), 3 ∣ A.card → A.card = L.card →
    (∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → ∑ a ∈ A, (3 : ZMod 7) ^ (a * (l - l')).val = 0) →
    ∀ i, (∀ j, (residueClass 3 2 i A).card = (residueClass 3 2 j A).card) ∧
      (1 < (spectrumClass 3 2 L).card → residueClass 3 2 i A = Finset.univ) := by
  decide +kernel

private theorem check_six_of_isSpectralPair {A L : Finset (ZMod (3 * 2))} (hA : 3 ∣ A.card)
    (h : IsSpectralPair A L) (i : ZMod 3) :
    (∀ j, (residueClass 3 2 i A).card = (residueClass 3 2 j A).card) ∧
      (1 < (spectrumClass 3 2 L).card → residueClass 3 2 i A = Finset.univ) :=
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  check_six A L hA h.card_eq (fun _ hl _ hl' hne =>
    sum_pow_val_eq_zero isPrimitiveRoot_three (h.sum_stdAddChar_sub_eq_zero hl hl' hne)) i

/-- The first piece on 6 pulses. -/
theorem equalClasses_three_two : EqualClasses 3 2 :=
  fun _ _ hA h i => (check_six_of_isSpectralPair hA h i).1

/-- The second piece on 6 pulses. -/
theorem orthogonalClasses_three_two : OrthogonalClasses 3 2 := by
  intro A L hA h i y hy y' hy' hne
  rw [(check_six_of_isSpectralPair hA h i).2 (Finset.one_lt_card.2 ⟨y, hy, y', hy', hne⟩)]
  simpa [sub_ne_zero.2 hne] using
    AddChar.sum_mulShift (y - y') (ZMod.isPrimitive_stdAddChar 2)

/-- The third piece on 6 pulses. -/
theorem classesShareSpectrum_three_two : ClassesShareSpectrum 3 2 :=
  (classesShareSpectrum_iff Nat.prime_three (by decide)).2 ⟨equalClasses_three_two, orthogonalClasses_three_two⟩

/-- Common complements on 2 pulses. -/
theorem hasCommonComplements_two : HasCommonComplements 2 :=
  hasCommonComplements_of_card_primeFactors_le_two (by rw [Nat.prime_two.primeFactors]; simp)

/-- The reduction from 6 to 2 pulses, with all its hypotheses proved. -/
example : FugledeOnClock (3 * 2) := fugledeOnClock_prime_mul Nat.prime_three (by decide) (by decide)
  hasCommonComplements_two equalClasses_three_two orthogonalClasses_three_two

/-- The rhythm `{0, 1, 2}` of 6 pulses has the classes `{0}`, `{1}`, `{0}` modulo 3. All tile the cycle of 2 pulses
with `{0, 1}`, so the rhythm tiles, with `{0, 3}`. -/
example : IsTiling ({0, 1, 2} : Finset (ZMod (3 * 2))) {0, 3} := by
  have h := isTiling_of_forall_residueClass (p := 3) (M := 2) (A := {0, 1, 2}) (B' := {0, 1}) (by decide)
    (by simp only [isTiling_iff_weightConv_setWeight, funext_iff]; decide +kernel)
  convert h using 1
  decide +kernel

/-- **Without "`p` occurs once" the first piece is false**: on 4 pulses the rhythm `{0, 2}` has the spectrum
`{0, 1}`, and its classes modulo 2 have 2 and 0 onsets. -/
theorem not_equalClasses_two_two : ¬ EqualClasses 2 2 := by
  intro h
  have h2 : (stdAddChar (2 : ZMod (2 * 2)) : ℂ) = -1 := by
    have hsq : (stdAddChar (2 : ZMod (2 * 2)) : ℂ) * stdAddChar (2 : ZMod (2 * 2)) = 1 := by
      rw [← AddChar.map_add_eq_mul, show (2 : ZMod (2 * 2)) + 2 = 0 by decide, AddChar.map_zero_eq_one]
    refine (mul_self_eq_one_iff.1 hsq).resolve_left fun h1 => ?_
    exact absurd (injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one _).symm)) (by decide)
  have hs : IsSpectralPair ({0, 2} : Finset (ZMod (2 * 2))) {0, 1} := by
    refine isSpectralPair_iff.2 ⟨by decide, fun l hl l' hl' hne => ?_⟩
    have hd : (2 : ZMod (2 * 2)) * (l - l') = 2 := by revert l l'; decide
    rw [Finset.sum_pair (by decide), zero_mul, AddChar.map_zero_eq_one, hd, h2, add_neg_cancel]
  exact absurd (h _ _ (by decide) hs 0 1) (by decide +kernel)

end Examples

end TilingCanons
