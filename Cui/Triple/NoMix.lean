module

public import Cui.Triple.GramCut
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat

/-!
# Inactive cuts at primes missing the cardinality

A nonzero defect supplies the eigenvalue m/p for a matrix of algebraic
integers. Rational integrality forces p to divide m. In the remaining case
the complex projection has zero off-cut block.
-/

@[expose] public section

namespace TriplePriority

open Matrix
open scoped ComplexOrder

variable {X : Type*} [Fintype X] [DecidableEq X] {p m : ℕ}

/-- A rational scalar that is integral over the integers is an integer. -/
theorem dvd_of_integral_quotient (hp : 0 < p)
    (hi : IsIntegral ℤ ((m : ℂ) / (p : ℂ))) : p ∣ m := by
  let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  have hq : IsIntegral ℤ ((m : ℚ) / (p : ℚ)) := by
    apply (isIntegral_algebraMap_iff (B := ℂ)).mp
    simpa only [map_div₀, map_natCast] using hi
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  have hn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : (m : ℚ) = (p : ℚ) * z := by
    rw [eq_div_iff hn] at hz
    change (z : ℚ) * p = m at hz
    rw [mul_comm]
    exact hz.symm
  have hd : (p : ℤ) ∣ (m : ℤ) := ⟨z,by exact_mod_cast he⟩
  exact_mod_cast hd

/-- Matrix-valued eigenvector form. The integral closure is used as
the coefficient ring of the characteristic polynomial. -/
theorem integral_of_scalar_action (A D : Matrix X X ℂ) (z : ℂ)
    (hi : ∀ x y, IsIntegral ℤ (A x y)) (hd : D ≠ 0)
    (ha : (z • (1 : Matrix X X ℂ) - A) * D = 0) : IsIntegral ℤ z := by
  let B : Matrix X X (integralClosure ℤ ℂ) := Matrix.of fun x y => ⟨A x y,hi x y⟩
  have he : B.map (algebraMap (integralClosure ℤ ℂ) ℂ) = A := rfl
  have hr : IsIntegral (integralClosure ℤ ℂ) z := by
    refine ⟨B.charpoly, B.charpoly_monic, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, ← Matrix.charpoly_map, he, Matrix.eval_charpoly,
      Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
    by_contra h
    have hu := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)
    apply hd
    calc
      D = (z • (1 : Matrix X X ℂ) - A)⁻¹ * ((z • (1 : Matrix X X ℂ) - A) * D) := by
        rw [← Matrix.mul_assoc,hu,Matrix.one_mul]
      _ = 0 := by rw [ha,Matrix.mul_zero]
  exact isIntegral_trans (R := ℤ) z hr


/-- The defect is zero at a prime absent from the cardinality. -/
theorem integral_defect_zero (hp : p.Prime) (hm : ¬ p ∣ m)
    (A : Matrix X X ℂ) (hint : ∀ x y, IsIntegral ℤ ((m : ℂ) * A x y))
    (hpoly : (A - (p : ℂ)⁻¹ • 1) * (A - A*A) = 0) : A - A*A = 0 := by
  by_contra hd
  apply hm
  apply dvd_of_integral_quotient hp.pos
  refine integral_of_scalar_action ((m : ℂ) • A) (A - A*A) _ ?_ hd ?_
  · intro x y
    exact hint x y
  rw [div_eq_mul_inv, ← smul_smul, ← smul_sub, ← neg_sub, Matrix.smul_mul,
    neg_mul, hpoly, neg_zero, smul_zero]

/-- For a self-adjoint projection the defect of its cut is the product
of the off-cut block and its conjugate transpose. -/
theorem cutGram_cross_zero (S : Finset X) (Q : Matrix X X ℂ)
    (hstar : Qᴴ = Q) (hid : Q * Q = Q)
    (hd : cutGram S Q - cutGram S Q * cutGram S Q = 0) :
    ∀ x ∈ S, ∀ y ∉ S, Q x y = 0 := by
  let P := cutP S
  let A := cutGram S Q
  let B := P * Q * (1-P)
  have hp : P * P = P := cutP_idem S
  have hps : Pᴴ = P := cutP_star S
  have hbp : B * P = 0 := by
    unfold B
    rw [Matrix.mul_assoc, sub_mul, one_mul, hp, sub_self, Matrix.mul_zero]
  have hap : A * P = A := by
    change P * Q * P * P = P * Q * P
    rw [Matrix.mul_assoc, hp]
  have hb : B = 0 := by
    apply Matrix.self_mul_conjTranspose_eq_zero.mp
    have hbstar : Bᴴ = (1-P) * (Q*P) := by
      unfold B
      rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hps, conjTranspose_mul,
        hstar,hps]
    rw [hbstar, ← Matrix.mul_assoc, mul_sub, mul_one, hbp, sub_zero]
    have hba : B = P * Q - A := by
      unfold B
      rw [mul_sub,mul_one]
      rfl
    have he : A * (Q * P) = A * A := by
      calc
        _ = (A * P) * (Q * P) := by rw [hap]
        _ = A * A := by rw [Matrix.mul_assoc A, ← Matrix.mul_assoc P]; rfl
    rw [hba, sub_mul, he, ← Matrix.mul_assoc, Matrix.mul_assoc P Q Q, hid]
    exact hd
  intro x hx y hy
  have hz := congrArg (fun M : Matrix X X ℂ => M x y) hb
  change (cutP S * Q * (1-cutP S)) x y = (0 : Matrix X X ℂ) x y at hz
  simpa [mul_sub, hx, hy] using hz

/-- An irrelevant prime cannot mix the row cut with its complement.
No commutation of Q with the cut is assumed. -/
theorem no_mixing (hp : p.Prime) (hm : ¬ p ∣ m) (S : Finset X) (Q : Matrix X X ℂ)
    (hstar : Qᴴ = Q) (hid : Q * Q = Q)
    (hint : ∀ x y, IsIntegral ℤ ((m : ℂ) * Q x y))
    (hpoly : let A := cutGram S Q; (A - (p : ℂ)⁻¹ • 1) * (A - A*A) = 0) :
    ∀ x ∈ S, ∀ y ∉ S, Q x y = 0 := by
  apply cutGram_cross_zero S Q hstar hid
  refine integral_defect_zero hp hm _ ?_ hpoly
  intro x y
  rw [cutGram_apply]
  split
  · exact hint x y
  · rw [mul_zero]
    exact isIntegral_zero

end TriplePriority
