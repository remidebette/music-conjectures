module

public import MusicConjectures.Metre.SpectralRepeating
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.CharP.Lemmas

/-!
# Dropping a prime that does not divide the size

A pulse cycle of `p M` pulses, `p` an odd prime that does not divide `M`. The open statement of
`SpectralSinglePrimeBlocks.lean` says that the classes modulo `p` of a spectral pair whose size `p` divides are spectral
pairs (`ClassesShareSpectrum p M`). Let `r` be an odd prime with `M = r ^ e b`, `r` not dividing `b`.

* `isSpectralPair_residueClass_of_not_dvd_card`: if the statement holds with `b` in place of `M`, it holds on `p M` pulses
  for the pairs whose size `r` does not divide.
* `isSpectralPair_residueClass_of_prime_pow_mul`: so it holds without hypothesis for these pairs when `b` is a power of a
  prime.

**The proof.** Read modulo `p b`, the pair is still a spectral pair (`isSpectralPair_image_modB_pow`), so its classes
`A_i` and `L_j` read modulo `b` are spectral pairs, by hypothesis. Take the matrix with rows and columns the onsets `y`,
`y'` of `A_i` and entries the sums of `e((y - y') l / M)` over `l` in `L_j`. In a field of
characteristic `r`, the roots of unity of order a power of `r` become 1, and the matrix becomes `|L_j|` times the
identity. As `r` does not divide `|L_j|`, its determinant is not 0. So no function on `A_i`, except `0`, has the transform
`0` on `L_j`, and `isSpectralPair_residueClass_of_injective` applies.

**Sources.** That an odd prime which does not divide the size can be dropped, for the pair itself: A. Uyar, *Fuglede's
conjecture on cyclic groups of orders p^n m and p^n q^a m*, preprint (not refereed), doi:10.5281/zenodo.25109611,
Lemma 1 p. 4. The step for the classes modulo `p`: not found in the sources checked.
-/

@[expose] public section

namespace TilingCanons

open ZMod UnusedPrime UnusedPrimePow

private theorem exists_ringHom_of_prime {r : ℕ} (hr : r.Prime) :
    ∃ (K : Type) (_ : Field K) (_ : integralClosure ℤ ℂ →+* K), CharP K r := by
  have hne : Ideal.span {(r : integralClosure ℤ ℂ)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    obtain ⟨x, hx⟩ := hu.exists_right_inv
    have h1 : (r : ℂ) * (x : ℂ) = 1 := by simpa using congrArg (Subtype.val) hx
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne_zero
    have h2 : (x : ℂ) = algebraMap ℚ ℂ (r : ℚ)⁻¹ := by
      rw [map_inv₀, map_natCast]
      exact eq_inv_of_mul_eq_one_right h1
    have h3 : IsIntegral ℤ ((r : ℚ)⁻¹) := isIntegral_algebraMap_iff.1 (h2 ▸ x.2)
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h3
    have hr1 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne_zero
    have h4 : (r : ℤ) * y = 1 := by
      have : (r : ℚ) * y = 1 := by
        rw [show (y : ℚ) = (r : ℚ)⁻¹ from hy, mul_inv_cancel₀ hr1]
      exact_mod_cast this
    exact hr.one_lt.ne' (by exact_mod_cast Int.eq_one_of_mul_eq_one_right (by positivity) h4)
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
  refine ⟨_, Ideal.Quotient.field P, Ideal.Quotient.mk P, (CharP.charP_iff_prime_eq_zero hr).2 ?_⟩
  rw [← map_natCast (Ideal.Quotient.mk P)]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.mem_span_singleton_self _))

/-- The character with values in the algebraic integers. -/
private noncomputable def chi {N : ℕ} [NeZero N] (x : ZMod N) : integralClosure ℤ ℂ :=
  ⟨stdAddChar x, IsIntegral.of_pow (NeZero.pos N) (by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
    exact isIntegral_one)⟩

private theorem eq_zero_of_transform_eq_zero {r e b : ℕ} [NeZero b] [NeZero (r ^ e * b)] (hr : r.Prime)
    (hrb : r.Coprime b) {S T : Finset (ZMod (r ^ e * b))} {u : ZMod (r ^ e * b)} (hT : ¬ r ∣ T.card)
    (h : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' →
      ∑ l ∈ T, stdAddChar (modB (r ^ e) b (l * u) * (modB (r ^ e) b y - modB (r ^ e) b y') *
        (invP (r ^ e) b : ZMod b)) = 0)
    {f : ZMod (r ^ e * b) → ℂ} (hf : ∀ l ∈ T, ∑ y ∈ S, f y * stdAddChar (y * (l * u)) = 0) :
    ∀ y ∈ S, f y = 0 := by
  classical
  have : NeZero (r ^ e) := ⟨pow_ne_zero _ hr.ne_zero⟩
  have := Fact.mk hr
  obtain ⟨K, _, φ, _⟩ := exists_ringHom_of_prime hr
  let G : Matrix S S (integralClosure ℤ ℂ) := Matrix.of fun y y' => ∑ l ∈ T, chi (l * u * ((y : ZMod (r ^ e * b)) - (y' : ZMod (r ^ e * b))))
  have hφ1 (x : ZMod (r ^ e)) : φ (chi x) = 1 := by
    have h1 : chi x ^ r ^ e = 1 := Subtype.ext (by
      change stdAddChar x ^ r ^ e = 1
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one])
    have h2 : (φ (chi x) - 1) ^ r ^ e = 0 := by
      rw [sub_pow_char_pow, one_pow, ← map_pow, h1, map_one, sub_self]
    exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero h2)
  have hG : φ.mapMatrix G = Matrix.diagonal fun _ => (T.card : K) := by
    ext y y'
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs with hy
    · subst hy
      have h0 : chi (0 : ZMod (r ^ e * b)) = 1 := Subtype.ext (AddChar.map_zero_eq_one _)
      simp [G, h0]
    · have h1 := h y y.2 y' y'.2 fun h0 => hy (Subtype.ext h0)
      have h2 : ∑ l ∈ T, chi (modB (r ^ e) b (l * u) * (modB (r ^ e) b y - modB (r ^ e) b y') * (invP (r ^ e) b : ZMod b)) =
          0 := Subtype.ext (by
        change algebraMap (integralClosure ℤ ℂ) ℂ _ = 0
        rw [map_sum]
        exact h1)
      have h3 := congrArg φ h2
      rw [map_sum, map_zero] at h3
      simp only [G, Matrix.of_apply]
      rw [map_sum, ← h3]
      refine Finset.sum_congr rfl fun l _ => ?_
      have h4 : chi (l * u * ((y : ZMod (r ^ e * b)) - (y' : ZMod (r ^ e * b)))) =
          chi (modP (r ^ e) b (l * u * ((y : ZMod (r ^ e * b)) - (y' : ZMod (r ^ e * b)))) * (invB r e b : ZMod (r ^ e))) *
          chi (modB (r ^ e) b (l * u * ((y : ZMod (r ^ e * b)) - (y' : ZMod (r ^ e * b)))) * (invP (r ^ e) b : ZMod b)) :=
        Subtype.ext (stdAddChar_eq_mul hrb _)
      rw [h4, map_mul, hφ1, one_mul, map_mul (modB (r ^ e) b) (l * u), map_sub]
  have hdet : G.det ≠ 0 := fun h0 => by
    have h1 := RingHom.map_det φ G
    rw [h0, map_zero, hG, Matrix.det_diagonal, Finset.prod_const] at h1
    exact hT ((CharP.cast_eq_zero_iff K r _).1 (eq_zero_of_pow_eq_zero h1.symm))
  have hdetC : ((algebraMap (integralClosure ℤ ℂ) ℂ).mapMatrix G).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact fun h0 => hdet (Subtype.ext h0)
  have hv : Matrix.vecMul (fun y : S => f y) ((algebraMap (integralClosure ℤ ℂ) ℂ).mapMatrix G) = 0 := by
    ext y'
    have h1 : ∀ y : S, ((algebraMap (integralClosure ℤ ℂ) ℂ).mapMatrix G) y y' =
        ∑ l ∈ T, stdAddChar (l * u * ((y : ZMod (r ^ e * b)) - (y' : ZMod (r ^ e * b)))) := fun y => by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply]
      simp only [G, Matrix.of_apply, map_sum]
      rfl
    simp only [Matrix.vecMul, dotProduct, h1, Finset.mul_sum, Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l hl => ?_
    have h2 := congrArg (· * stdAddChar (-(l * u * (y' : ZMod (r ^ e * b))))) (hf l hl)
    simp only [zero_mul, Finset.sum_mul] at h2
    rw [← h2, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_assoc (f y), ← AddChar.map_add_eq_mul]
    congr 2
    ring
  have h0 := Matrix.eq_zero_of_vecMul_eq_zero hdetC hv
  exact fun y hy => congrFun h0 ⟨y, hy⟩

private theorem isSpectralPair_image_of_not_dvd_card {n r e b : ℕ} [NeZero n] [NeZero b] (hn : n = r ^ e * b)
    (hd : b ∣ n) (hr : r.Prime) (hr2 : r ≠ 2) (hrb : r.Coprime b) {A L : Finset (ZMod n)} (h : IsSpectralPair A L)
    (hA : ¬ r ∣ A.card) : Set.InjOn (castHom hd (ZMod b)) A ∧ Set.InjOn (castHom hd (ZMod b)) L ∧
      IsSpectralPair (A.image (castHom hd (ZMod b))) (L.image (castHom hd (ZMod b))) := by
  classical
  subst hn
  have := Fact.mk hr
  obtain ⟨h1, h2⟩ := isSpectralPair_image_modB_pow hr2 hrb h hA
  have h3 := (isSpectralPair_image_modB_pow hr2 hrb h.symm (h.card_eq ▸ hA)).1
  refine ⟨h1, h3, isSpectralPair_iff.2 ⟨?_, fun x hx x' hx' hne => ?_⟩⟩
  · rw [Finset.card_image_of_injOn h1, Finset.card_image_of_injOn h3, h.card_eq]
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hx'
    have hu : ((r ^ e : ℕ) : ZMod b) * (invP (r ^ e) b : ZMod b) = 1 := by
      rw [invP, ZMod.natCast_zmod_val]
      exact ZMod.coe_mul_inv_eq_one _ (hrb.pow_left e)
    have h4 := (isSpectralPair_iff.1 h2).2 _ (Finset.mem_image_of_mem _ hl) _ (Finset.mem_image_of_mem _ hl')
      fun he => hne (by linear_combination ((r ^ e : ℕ) : ZMod b) * he -
        (modB (r ^ e) b l - modB (r ^ e) b l') * hu)
    have h5 := sum_stdAddChar_mul_natCast_mul (hrb.pow_left e) h4
    rwa [show ((r ^ e : ℕ) : ZMod b) * (modB (r ^ e) b l * (invP (r ^ e) b : ZMod b) -
      modB (r ^ e) b l' * (invP (r ^ e) b : ZMod b)) = modB (r ^ e) b l - modB (r ^ e) b l' by
        linear_combination (modB (r ^ e) b l - modB (r ^ e) b l') * hu] at h5

/-- **A prime of `M` that does not divide the size can be dropped.** On `p M` pulses, `M = r ^ e b`, `p` and `r` two odd
primes that do not divide `b`: if the classes modulo `p` of the spectral pairs on `p b` pulses are spectral pairs, so are
those of every pair on `p M` pulses whose size `p` divides and `r` does not. -/
theorem isSpectralPair_residueClass_of_not_dvd_card {p r e b : ℕ} [NeZero b] [NeZero (r ^ e * b)] [NeZero (p * b)]
    [NeZero (p * (r ^ e * b))] (hp : p.Prime) (hp2 : p ≠ 2) (hr : r.Prime) (hr2 : r ≠ 2) (hpr : p ≠ r)
    (hpb : p.Coprime b) (hrb : r.Coprime b) (H : ClassesShareSpectrum p b)
    {A L : Finset (ZMod (p * (r ^ e * b)))} (h : IsSpectralPair A L) (hpA : p ∣ A.card) (hrA : ¬ r ∣ A.card)
    (i j : ZMod p) : IsSpectralPair (residueClass p (r ^ e * b) i A) (residueClass p (r ^ e * b) j L) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hc : p.Coprime r := (Nat.coprime_primes hp hr).2 hpr
  have hpM : p.Coprime (r ^ e * b) := (hc.pow_right e).mul_right hpb
  have hd : p * b ∣ p * (r ^ e * b) := ⟨r ^ e, by ring⟩
  have hne : A.Nonempty := Finset.ne_empty_iff_nonempty.1 fun h0 => hrA (by simp [h0])
  obtain ⟨hiA, hiL, h'⟩ := isSpectralPair_image_of_not_dvd_card (e := e) (by ring) hd hr hr2 (hc.symm.mul_right hrb) h hrA
  have hP (x) : modP p b (castHom hd (ZMod (p * b)) x) = modP p (r ^ e * b) x :=
    RingHom.congr_fun (Subsingleton.elim ((modP p b).comp (castHom hd (ZMod (p * b)))) (modP p (r ^ e * b))) x
  have hB (x) : modB p b (castHom hd (ZMod (p * b)) x) = modB (r ^ e) b (modB p (r ^ e * b) x) :=
    RingHom.congr_fun (Subsingleton.elim ((modB p b).comp (castHom hd (ZMod (p * b))))
      ((modB (r ^ e) b).comp (modB p (r ^ e * b)))) x
  -- the classes read modulo `b`, without loss
  have himg (X : Finset (ZMod (p * (r ^ e * b)))) (i) : (residueClass p (r ^ e * b) i X).image (modB (r ^ e) b) =
      residueClass p b i (X.image (castHom hd (ZMod (p * b)))) := by
    ext y
    simp only [Finset.mem_image, mem_residueClass]
    constructor
    · rintro ⟨_, ⟨a, ha, hi, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, by rw [hP, hi], hB a⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, hi, rfl⟩
      exact ⟨_, ⟨a, ha, by rw [← hP, hi], rfl⟩, (hB a).symm⟩
  have hinj (X : Finset (ZMod (p * (r ^ e * b)))) (hX : Set.InjOn (castHom hd (ZMod (p * b))) X) (i) :
      Set.InjOn (modB (r ^ e) b) (residueClass p (r ^ e * b) i X) := by
    intro y hy y' hy' he
    obtain ⟨a, ha, hi, rfl⟩ := mem_residueClass.1 (Finset.mem_coe.1 hy)
    obtain ⟨a', ha', hi', rfl⟩ := mem_residueClass.1 (Finset.mem_coe.1 hy')
    rw [hX ha ha' ((eq_iff_modP_modB hpb).2 ⟨by rw [hP, hP, hi, hi'], by rw [hB, hB, he]⟩)]
  have hA' : p ∣ (A.image (castHom hd (ZMod (p * b)))).card := by rwa [Finset.card_image_of_injOn hiA]
  have key := (classesShareSpectrum_iff_forall hp hpb).1 H _ _ hA' h'
  refine isSpectralPair_residueClass_of_injective hp hp2 hpM h hpA hne (fun i j f hf => ?_) i j
  refine eq_zero_of_transform_eq_zero hr hrb (fun h0 => hrA ?_) (fun y hy y' hy' hyy => ?_) hf
  · -- the classes of `L` have the size `|A| / p`
    have h1 : ∀ j', (residueClass p b j' (L.image (castHom hd (ZMod (p * b))))).card =
        (residueClass p (r ^ e * b) j L).card := fun j' => by
      rw [← (key 0 j').card_eq, (key 0 j).card_eq, ← himg, Finset.card_image_of_injOn (hinj L hiL j)]
    have h2 := sum_card_residueClass hpb (L.image (castHom hd (ZMod (p * b))))
    rw [Finset.sum_congr rfl fun j' _ => h1 j', Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
      Finset.card_image_of_injOn hiL, ← h.card_eq] at h2
    exact h2 ▸ h0.mul_left p
  · have h1 := (isSpectralPair_iff.1 (key i j).symm).2 _ (himg A i ▸ Finset.mem_image_of_mem _ hy) _
      (himg A i ▸ Finset.mem_image_of_mem _ hy') fun he => hyy (hinj A hiA i hy hy' he)
    have hu1 : ((r ^ e : ℕ) : ZMod b) * (invP (r ^ e) b : ZMod b) = 1 := by
      rw [invP, ZMod.natCast_zmod_val]
      exact ZMod.coe_mul_inv_eq_one _ (hrb.pow_left e)
    have hu2 : ((p : ℕ) : ZMod (r ^ e * b)) * (invP p (r ^ e * b) : ZMod (r ^ e * b)) = 1 := by
      rw [invP, ZMod.natCast_zmod_val]
      exact ZMod.coe_mul_inv_eq_one _ hpM
    have hc1 : (invP (r ^ e) b).Coprime b :=
      (ZMod.isUnit_iff_coprime _ _).1 (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hu1))
    have hc2 : (invP p (r ^ e * b)).Coprime b := Nat.Coprime.coprime_mul_left_right
      ((ZMod.isUnit_iff_coprime _ _).1 (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hu2)))
    have h2 := sum_stdAddChar_mul_natCast_mul hc1 (sum_stdAddChar_mul_natCast_mul hc2 h1)
    rw [← himg L j, Finset.sum_image (hinj L hiL j)] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul (modB (r ^ e) b), map_natCast]
    congr 1
    ring

/-- **Three primes, a size that one of them does not divide**: on `p r ^ e q ^ k` pulses, `p` and `r` odd, the classes
modulo `p` of a spectral pair are spectral pairs when `p` divides its size and `r` does not. -/
theorem isSpectralPair_residueClass_of_prime_pow_mul {p r q e k : ℕ} [NeZero (r ^ e * q ^ k)]
    [NeZero (p * (r ^ e * q ^ k))] (hp : p.Prime) (hp2 : p ≠ 2) (hr : r.Prime) (hr2 : r ≠ 2) (hq : q.Prime)
    (hpr : p ≠ r) (hpq : p ≠ q) (hrq : r ≠ q) {A L : Finset (ZMod (p * (r ^ e * q ^ k)))} (h : IsSpectralPair A L)
    (hpA : p ∣ A.card) (hrA : ¬ r ∣ A.card) (i j : ZMod p) :
    IsSpectralPair (residueClass p (r ^ e * q ^ k) i A) (residueClass p (r ^ e * q ^ k) j L) :=
  have : NeZero (q ^ k) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have : NeZero (p * q ^ k) := ⟨mul_ne_zero hp.ne_zero (NeZero.ne _)⟩
  isSpectralPair_residueClass_of_not_dvd_card hp hp2 hr hr2 hpr
    (((Nat.coprime_primes hp hq).2 hpq).pow_right k) (((Nat.coprime_primes hr hq).2 hrq).pow_right k)
    (classesShareSpectrum_prime_pow hp hq hpq k) h hpA hrA i j

end TilingCanons
