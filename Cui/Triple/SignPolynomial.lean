module

public import Cui.Triple.SignFactor
public import Cui.Triple.LocalDenominator

/-! One common column space controls every off-block. The sign factor
detects its dimension via a determinant with prime-to-p numerator. -/

@[expose] public section

namespace TriplePriority
open Matrix Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {p : ℕ} [NeZero p]

theorem signFactor_scalar_right (d : DigitSystem X p) (ho : 2 < p) :
    offBlock d.f (d.Q 0) * sameBlock d.f (d.Q 0) = (p:ℂ)⁻¹ • offBlock d.f (d.Q 0) := by
  have hd := sameBlock_hermitian d.f (d.Q 0) (d.herm 0)
  have hz : (offBlock d.f (d.Q 0))ᴴ = offBlock d.f (d.Q 0) := by
    rw [offBlock,conjTranspose_sub,d.herm,hd]
  have h := congrArg Matrix.conjTranspose (signFactor_scalar d ho)
  simpa only [conjTranspose_mul,hd,hz,conjTranspose_smul,star_inv₀,star_natCast] using h

theorem signFactor_polynomial (d : DigitSystem X p) (hp : p.Prime) (ho : 2<p) :
    let T := signFactor d * (signFactor d)ᴴ
    (T-1) * ((p:ℂ) • T - (4:ℂ) • 1) * ((p:ℂ) • T - (((p:ℂ)-2)^2) • 1) = 0 := by
  intro T
  apply local_denominator hp ho _ _ T (signFactor_gram d) (signFactor_scalar d ho)
    (signFactor_scalar_right d ho)
  rw [offBlock,add_sub_cancel, d.mul, ite_eq_left rfl]

theorem offBlock_column_scalar (d : DigitSystem X p) (ho : 2 < p) (j : Fin p) :
    sameBlock d.f (d.Q 0) * offBlock d.f (d.Q j) =
      (p:ℂ)⁻¹ • offBlock d.f (d.Q j) := by
  let U := Matrix.diagonal (fun x ↦ d.θ (d.f x) j)
  let D := sameBlock d.f (d.Q 0)
  let Z := offBlock d.f (d.Q 0)
  have hU : offBlock d.f (d.Q j) = U * Z * Uᴴ := by
    ext x y
    unfold U Z
    rw [diagonal_conjTranspose,Matrix.mul_diagonal, Matrix.diagonal_mul,Pi.star_apply,
      offBlock_apply,offBlock_apply]
    by_cases h : d.f x = d.f y
    · simp [h]
    · rw [ite_eq_right h,ite_eq_right h,d.phase x y h];ring
  have hcomm : D * U = U * D := by
    ext x y
    unfold U D
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    simp only [sameBlock,Matrix.of_apply]
    by_cases he : d.f x = d.f y <;> simp [he,mul_comm]
  rw [hU]
  change D * (U*Z*Uᴴ) = (p:ℂ)⁻¹ • (U*Z*Uᴴ)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc D, hcomm, Matrix.mul_assoc U D Z,
    show D*Z=(p:ℂ)⁻¹ • Z from signFactor_scalar d ho, Matrix.mul_smul, Matrix.smul_mul]

theorem offBlock_common_factor (d : DigitSystem X p) (ho : 2 < p) (j : Fin p) :
    ∃ R : Matrix X X ℂ, offBlock d.f (d.Q j) = offBlock d.f (d.Q 0) * R := by
  let c := (p:ℂ)⁻¹
  let D := sameBlock d.f (d.Q 0)
  let Z := offBlock d.f (d.Q 0)
  let Y := offBlock d.f (d.Q j)
  have hh : (D+Z)*(D+Z)=D+Z := by
    unfold D Z
    rw [offBlock,add_sub_cancel,d.mul,ite_eq_left rfl]
  have he := offBlock_support D Z c (signFactor_scalar d ho) (signFactor_scalar_right d ho) hh
  have hy : D*Y=c • Y := offBlock_column_scalar d ho j
  have hc0 : (p:ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hc1 : (p:ℂ) ≠ 1 := by exact_mod_cast (show p ≠ 1 by omega)
  have hc : c - c*c ≠ 0 := by
    rw [← mul_one_sub]
    exact mul_ne_zero (inv_ne_zero hc0) (sub_ne_zero.mpr (Ne.symm (inv_ne_one.mpr hc1)))
  have he' : Z*(Z+(2*c-1) • 1)=D-D*D := by
    rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,he]
  refine ⟨(c-c*c)⁻¹ • ((Z+(2*c-1) • 1)*Y), ?_⟩
  change Y = Z * _
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, he', Matrix.sub_mul, Matrix.mul_assoc,
    hy, Matrix.mul_smul, hy, smul_smul, ← sub_smul, inv_smul_smul₀ hc]

end
end TriplePriority
