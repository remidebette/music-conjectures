module

public import Cui.Triple.Reduction

/-!
# Lifting the vanishing of a cubic matrix

If a matrix B satisfies B³ = m² B and reduces to zero, the determinant
of m² I − B² reduces to one when m is odd. This argument lifts the matrix
identity without lifting individual orthogonality relations.
-/

@[expose] public section

namespace TriplePriority

open Matrix Polynomial ZMod AddChar

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : Type*} [Field K] [CharP K 2]
variable {m N M c : ℕ} [NeZero N]

private theorem map_square_scalar {R F : Type*} [CommRing R] [CommRing F]
    (f : R →+* F) (n : ℕ) :
    f.mapMatrix (((n : R)^2) • (1 : Matrix ι ι R)) =
      ((n : F)^2) • (1 : Matrix ι ι F) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  split <;> simp

/-- A common coefficient ring with two evaluation maps suffices. The map
into the complex numbers need not be injective. -/
theorem odd_lift_matrix {R : Type*} [CommRing R] (f : R →+* ℂ) (g : R →+* K)
    (hfg : ∀ t : R, f t = 0 → g t = 0) (hm : Odd m)
    (U : Matrix ι ι R) (B : Matrix ι ι ℂ)
    (hf : f.mapMatrix U = B) (hg : g.mapMatrix U = 0)
    (hpoly : B^3 = ((m : ℂ)^2) • B) : B = 0 := by
  let D := ((m : R)^2) • (1 : Matrix ι ι R) - U^2
  have hred : g.mapMatrix D = 1 := by
    have hm' : (m : K) = 1 := by rw [CharP.cast_eq_mod K 2, Nat.odd_iff.mp hm, Nat.cast_one]
    rw [show D = _ from rfl, map_sub, map_square_scalar, map_pow, hg, hm', one_pow,
      one_smul, pow_two, Matrix.zero_mul, sub_zero]
  have hdet : (f.mapMatrix D).det ≠ 0 := by
    intro hz
    rw [← RingHom.map_det] at hz
    have hc := hfg D.det hz
    rw [RingHom.map_det, hred, Matrix.det_one] at hc
    exact one_ne_zero hc
  have hkill : B * f.mapMatrix D = 0 := by
    unfold D
    rw [map_sub, map_square_scalar, map_pow, hf, mul_sub, Matrix.mul_smul, Matrix.mul_one,
      ← pow_succ' B 2, hpoly, sub_self]
  calc
    B = B * (f.mapMatrix D * (f.mapMatrix D)⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, hkill, Matrix.zero_mul]

/-- Every polynomial identity with integral coefficients at the complex
primitive root survives each primitive odd-order substitution at two. -/
theorem odd_aeval_zero (hN : N = 2^c*M) (ho : Odd M)
    {w : K} (hw : IsPrimitiveRoot w M) (P : ℤ[X])
    (h : aeval (stdAddChar (1 : ZMod N)) P = 0) : aeval w P = 0 := by
  have hζ : IsPrimitiveRoot (stdAddChar (1 : ZMod N)) N := by
    simpa only [ZMod.addOrderOf_one] using primitive_value (1 : ZMod N)
  have hd : cyclotomic N ℤ ∣ P := by
    rw [cyclotomic_eq_minpoly hζ (NeZero.pos N)]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral (NeZero.pos N)) h
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : NeZero (M : K) := ⟨fun h0 => Nat.not_even_iff_odd.mpr ho
    (even_iff_two_dvd.mpr ((CharP.cast_eq_zero_iff K 2 M).mp h0))⟩
  have hroot : (cyclotomic N K).IsRoot w := by
    rw [hN]
    exact isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mpr hw
  have hd' : (cyclotomic N ℤ).map (algebraMap ℤ K) ∣ P.map (algebraMap ℤ K) :=
    Polynomial.map_dvd (algebraMap ℤ K) hd
  rw [map_cyclotomic] at hd'
  rw [← eval_map_algebraMap]
  exact hroot.dvd hd'

/-- A masked difference of actual complex character sums. Only active
entries need be tested, and one primitive substitution suffices. -/
theorem odd_lift (hN : N = 2^c*M) (ho : Odd M) (hm : Odd m)
    {w : K} (hw : IsPrimitiveRoot w M)
    (B : Matrix ι ι ℂ) (C D : Finset (ZMod N)) (g : ι → ι → ZMod N)
    (P : ι → ι → Prop) [DecidableRel P]
    (hb : ∀ x y, B x y = if P x y then mask C (g x y) - mask D (g x y) else 0)
    (hz : ∀ x y, P x y →
      (∑ z ∈ C, w ^ (z*g x y).val) = ∑ z ∈ D, w ^ (z*g x y).val)
    (hpoly : B^3 = ((m : ℂ)^2) • B) : B = 0 := by
  let ζ := stdAddChar (1 : ZMod N)
  let F : ℤ[X] →+* ℂ := (aeval ζ).toRingHom
  let G : ℤ[X] →+* K := (aeval w).toRingHom
  let W (S : Finset (ZMod N)) (t : ZMod N) : ℤ[X] :=
    ∑ z ∈ S, (Polynomial.X : ℤ[X]) ^ (z*t).val
  let U : Matrix ι ι ℤ[X] := Matrix.of fun x y =>
    if P x y then W C (g x y) - W D (g x y) else 0
  have hF (S : Finset (ZMod N)) (t : ZMod N) : F (W S t) = mask S t := by
    change aeval ζ (W S t) = _
    simp only [W, ζ, map_sum, map_pow, aeval_X, ← map_nsmul_eq_pow, nsmul_eq_mul,
      mul_one, ZMod.natCast_zmod_val, mask]
  have hG (S : Finset (ZMod N)) (t : ZMod N) : G (W S t) = ∑ z ∈ S, w ^ (z*t).val := by
    change aeval w (W S t) = _
    simp only [W, map_sum, map_pow, aeval_X]
  refine odd_lift_matrix F G (odd_aeval_zero hN ho hw) hm U B ?_ ?_ hpoly
  · ext x y
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, hb]
    by_cases h : P x y
    · simp only [U, Matrix.of_apply, ite_eq_left h, map_sub, hF]
    · simp only [U, Matrix.of_apply, ite_eq_right h, map_zero]
  · ext x y
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply]
    by_cases h : P x y
    · simp only [U, Matrix.of_apply, ite_eq_left h, map_sub, hG, hz x y h, sub_self]
    · simp only [U, Matrix.of_apply, ite_eq_right h, map_zero]

end TriplePriority
