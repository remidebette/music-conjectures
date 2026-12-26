module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralReduction
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPrimePowerMulPrime
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Algebra.Field.GeomSum

/-!
# Powers of a prime in sums of roots of unity, and the two reductions of `ℤ/p b`

What `SpectralUnusedPrimePower.lean`, `SpectralTwoDigits.lean` and `SpectralPairCounts.lean` use:

* `UnusedPrime.IsPMul N c l z`: `z` is `c ^ l` times an integer combination of `N`-th roots of
  unity. A number for which this holds with every `l` is `0` (`eq_zero_of_forall_isPMul`), through
  the cyclotomic polynomial, the minimal polynomial of a primitive root.
* `modP`, `modB`: the reductions of `ℤ/p b` modulo `p` and `b`, `p` prime to `b`; `eB` is the
  element that is `0` modulo `p` and `1` modulo `b`, and `stdAddChar_mul_eB` gives the character at
  its multiples.

The argument with powers of `p` is that of A. Uyar, *Fuglede's conjecture on cyclic groups of orders
p^n m and p^n q^a m*, preprint (not refereed), doi:10.5281/zenodo.25109611, Lemma 1 p. 4.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

namespace UnusedPrime

/-! ### Roots of unity and powers of a number -/

section Integral

variable {N : ℕ} [NeZero N]

/-- The primitive root `χ(1)` of order `N`. -/
noncomputable def zeta (N : ℕ) [NeZero N] : ℂ := stdAddChar (1 : ZMod N)

theorem isPrimitiveRoot_zeta : IsPrimitiveRoot (zeta N) N := by
  have h := stdAddChar_coe (N := N) 1
  simp only [Int.cast_one, mul_one] at h
  rw [zeta, h]
  exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)

theorem stdAddChar_eq_zeta_pow (x : ZMod N) : stdAddChar x = zeta N ^ x.val := by
  rw [zeta, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

/-- `z` is `c ^ l` times an integer combination of powers of `ζ_N`. -/
def IsPMul (N : ℕ) [NeZero N] (c l : ℕ) (z : ℂ) : Prop :=
  ∃ f : ℤ[X], z = (c : ℂ) ^ l * aeval (zeta N) f

variable {c : ℕ}

theorem isPMul_zero_stdAddChar (x : ZMod N) : IsPMul N c 0 (stdAddChar x) :=
  ⟨X ^ x.val, by simp [stdAddChar_eq_zeta_pow]⟩

theorem IsPMul.add {l : ℕ} {z w : ℂ} (hz : IsPMul N c l z) (hw : IsPMul N c l w) :
    IsPMul N c l (z + w) := by
  obtain ⟨f, rfl⟩ := hz
  obtain ⟨g, rfl⟩ := hw
  exact ⟨f + g, by rw [map_add, mul_add]⟩

theorem isPMul_zero_val (l : ℕ) : IsPMul N c l 0 := ⟨0, by simp⟩

theorem isPMul_sum {ι : Type*} (s : Finset ι) {l : ℕ} {g : ι → ℂ}
    (h : ∀ i ∈ s, IsPMul N c l (g i)) : IsPMul N c l (∑ i ∈ s, g i) :=
  Finset.sum_induction _ _ (fun _ _ => IsPMul.add) (isPMul_zero_val l) h

theorem IsPMul.mul {l l' : ℕ} {z w : ℂ} (hz : IsPMul N c l z) (hw : IsPMul N c l' w) :
    IsPMul N c (l + l') (z * w) := by
  obtain ⟨f, rfl⟩ := hz
  obtain ⟨g, rfl⟩ := hw
  exact ⟨f * g, by rw [map_mul, pow_add]; ring⟩

theorem IsPMul.intCast_mul {l : ℕ} {z : ℂ} (hz : IsPMul N c l z) (m : ℤ) :
    IsPMul N c l ((m : ℂ) * z) := by
  obtain ⟨f, rfl⟩ := hz
  exact ⟨C m * f, by rw [map_mul, aeval_C, algebraMap_int_eq, eq_intCast]; ring⟩

theorem IsPMul.pow_mul {l : ℕ} {z : ℂ} (hz : IsPMul N c 0 z) :
    IsPMul N c l ((c : ℂ) ^ l * z) := by
  obtain ⟨f, rfl⟩ := hz
  exact ⟨f, by ring⟩

theorem IsPMul.mono {l l' : ℕ} {z : ℂ} (hz : IsPMul N c l z) (h : l' ≤ l) : IsPMul N c l' z := by
  obtain ⟨f, rfl⟩ := hz
  refine ⟨C ((c : ℤ) ^ (l - l')) * f, ?_⟩
  rw [map_mul, aeval_C, algebraMap_int_eq, eq_intCast, ← mul_assoc]
  push_cast
  rw [← pow_add, Nat.add_sub_cancel' h]

/-- **Bézout.** If `m z` is a multiple of `c ^ l` and `m` is prime to `c`, so is `z`. -/
theorem IsPMul.of_intCast_mul {l : ℕ} {z : ℂ} {m : ℤ} (hm : IsCoprime m ((c : ℤ) ^ l))
    (h0 : IsPMul N c 0 z) (h : IsPMul N c l ((m : ℂ) * z)) : IsPMul N c l z := by
  obtain ⟨x, y, hxy⟩ := hm
  have h1 : z = (x : ℂ) * ((m : ℂ) * z) + (c : ℂ) ^ l * ((y : ℂ) * z) := by
    have := congrArg (fun t : ℤ => (t : ℂ) * z) hxy
    push_cast at this
    linear_combination -this
  rw [h1]
  refine (h.intCast_mul x).add ?_
  exact (h0.intCast_mul y).pow_mul

/-- A combination of powers of `ζ_N` that is a multiple of every power of `c ≥ 2` is zero. -/
theorem eq_zero_of_forall_isPMul (hc : 2 ≤ c) {z : ℂ} (h : ∀ l, IsPMul N c l z) : z = 0 := by
  have hprim := isPrimitiveRoot_zeta (N := N)
  have hpos : 0 < N := NeZero.pos N
  have hint := hprim.isIntegral hpos
  set Φ := cyclotomic N ℤ
  have hmon : Φ.Monic := cyclotomic.monic N ℤ
  have hΦm : Φ = minpoly ℤ (zeta N) := cyclotomic_eq_minpoly hprim hpos
  have hΦ : aeval (zeta N) Φ = 0 := by
    rw [hΦm]
    exact minpoly.aeval ℤ _
  have hmod : ∀ f : ℤ[X], aeval (zeta N) (f %ₘ Φ) = aeval (zeta N) f := fun f => by
    conv_rhs => rw [← modByMonic_add_div f Φ]
    rw [map_add, map_mul, hΦ, zero_mul, add_zero]
  choose f hf using h
  set g := f 0 %ₘ Φ
  have hcoeff : ∀ l i, (c : ℤ) ^ l ∣ g.coeff i := by
    intro l i
    have hz0 : aeval (zeta N) (C ((c : ℤ) ^ l) * (f l %ₘ Φ) - g) = 0 := by
      have h0 := hf 0
      rw [pow_zero, one_mul] at h0
      rw [map_sub, map_mul, aeval_C, algebraMap_int_eq, eq_intCast, hmod, hmod]
      push_cast
      rw [← hf l, ← h0, sub_self]
    have hdiff : C ((c : ℤ) ^ l) * (f l %ₘ Φ) - g = 0 := by
      refine eq_zero_of_dvd_of_degree_lt (p := Φ) ?_ ?_
      · have hdvdm := minpoly.isIntegrallyClosed_dvd hint hz0
        rwa [← hΦm] at hdvdm
      · refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ (degree_modByMonic_lt _ hmon))
        rw [← smul_eq_C_mul]
        exact lt_of_le_of_lt (degree_smul_le _ _) (degree_modByMonic_lt _ hmon)
    have := congrArg (fun q => q.coeff i) hdiff
    simp only [coeff_sub, coeff_C_mul, coeff_zero, sub_eq_zero] at this
    exact ⟨_, this.symm⟩
  have hg : g = 0 := by
    ext i
    rw [coeff_zero]
    have h1 := hcoeff (g.coeff i).natAbs i
    refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h1 ?_
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    calc (g.coeff i).natAbs < 2 ^ (g.coeff i).natAbs := Nat.lt_two_pow_self
      _ ≤ c ^ (g.coeff i).natAbs := Nat.pow_le_pow_left hc _
  have hg0 : aeval (zeta N) g = 0 := by rw [hg, map_zero]
  rw [hf 0, pow_zero, one_mul, ← hmod]
  exact hg0

end Integral

/-! ### Characters -/

section Characters

variable {N : ℕ} [NeZero N]

/-- A geometric sum of the character. -/
theorem sum_range_stdAddChar_nsmul {w : ZMod N} (m : ℕ) (hw : m • w = 0) :
    ∑ j ∈ Finset.range m, stdAddChar (j • w) = if w = 0 then (m : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · have h1 : stdAddChar w ≠ 1 := fun h1 =>
      h (injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one _).symm))
    simp only [AddChar.map_nsmul_eq_pow]
    rw [geom_sum_eq h1, ← AddChar.map_nsmul_eq_pow, hw, AddChar.map_zero_eq_one, sub_self,
      zero_div]

omit [NeZero N] in
theorem gcd_val_natCast_mul {u : ℕ} (hu : u.Coprime N) (ξ : ZMod N) :
    Nat.gcd ((u : ZMod N) * ξ).val N = Nat.gcd ξ.val N := by
  have hu' : (u % N).Coprime N := by
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hu
  rw [ZMod.val_mul, ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm]
  exact Nat.Coprime.gcd_mul_left_cancel _ hu'

/-- The sum over a set at a frequency vanishes also at its multiples by a unit. -/
theorem sum_stdAddChar_mul_natCast_mul {u : ℕ} (hu : u.Coprime N) {B : Finset (ZMod N)}
    {ξ : ZMod N} (h : ∑ β ∈ B, stdAddChar (β * ξ) = 0) :
    ∑ β ∈ B, stdAddChar (β * ((u : ZMod N) * ξ)) = 0 := by
  have h1 : ∑ β ∈ B, stdAddChar (-(β * -ξ)) = 0 := by simpa using h
  rw [sum_stdAddChar_neg_eq_zero_iff] at h1
  have h2 := (sum_stdAddChar_neg_eq_zero_iff B ((u : ZMod N) * -ξ)).2
    (by rwa [gcd_val_natCast_mul hu])
  simpa [mul_neg] using h2

end Characters

/-! ### The two reductions -/

variable {p b : ℕ} [NeZero (p * b)]

/-- Reduction modulo `p`. -/
noncomputable abbrev modP (p b : ℕ) : ZMod (p * b) →+* ZMod p :=
  ZMod.castHom (dvd_mul_right p b) (ZMod p)

/-- Reduction modulo `b`. -/
noncomputable abbrev modB (p b : ℕ) : ZMod (p * b) →+* ZMod b :=
  ZMod.castHom (dvd_mul_left b p) (ZMod b)

theorem eq_iff_modP_modB (hpb : p.Coprime b) {x y : ZMod (p * b)} :
    x = y ↔ modP p b x = modP p b y ∧ modB p b x = modB p b y := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => ?_⟩
  rw [← sub_eq_zero, ← ZMod.val_eq_zero]
  have hp : p ∣ (x - y).val := (dvd_val_iff (dvd_mul_right p b) _).2 (by rw [map_sub, h1, sub_self])
  have hb : b ∣ (x - y).val := (dvd_val_iff (dvd_mul_left b p) _).2 (by rw [map_sub, h2, sub_self])
  exact Nat.eq_zero_of_dvd_of_lt (hpb.mul_dvd_of_dvd_of_dvd hp hb) (ZMod.val_lt _)

/-- An inverse of `p` modulo `b`, as a number. -/
noncomputable def invP (p b : ℕ) : ℕ := ((p : ZMod b)⁻¹).val

/-- The idempotent that is `0` modulo `p` and `1` modulo `b`. -/
noncomputable def eB (p b : ℕ) : ZMod (p * b) := ((p * invP p b : ℕ) : ZMod (p * b))

omit [NeZero (p * b)] in
theorem modP_eB : modP p b (eB p b) = 0 := by
  simp [eB]

omit [NeZero (p * b)] in
theorem modB_eB [NeZero b] (hpb : p.Coprime b) : modB p b (eB p b) = 1 := by
  rw [eB, map_natCast, Nat.cast_mul, invP, ZMod.natCast_zmod_val]
  exact ZMod.coe_mul_inv_eq_one p hpb

/-- The character at `x e` is the character of `ℤ/b` at `x v`, `v` the inverse of `p`. -/
theorem stdAddChar_mul_eB [NeZero b] (x : ZMod (p * b)) :
    stdAddChar (x * eB p b) = stdAddChar (modB p b x * (invP p b : ZMod b)) := by
  have := stdAddChar_mul_mul (N := p * b) (M := b) (l := p) rfl (dvd_mul_left b p) x
    (invP p b : ℤ)
  rw [eB]
  push_cast at this ⊢
  exact this

end UnusedPrime

end TilingCanons
