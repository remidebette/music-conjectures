/-
Copyright (c) 2026 Rémi Debette. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion

/-!
# The cokernel of a polynomial in a companion matrix

For a monic polynomial `g` of degree `d`, the companion matrix `C` of `g` is multiplication by the
variable on `R[X] / (g)`, in the basis `1, X, …, X^(d - 1)`. So a polynomial `q` in `C` is
multiplication by `q`, and its cokernel is `R[X] / (g, q)`.

The quotient on the right does not see which of `g` and `q` was the modulus. When `q` is monic
too, the cokernel of `q` in the companion matrix of `g` is therefore the cokernel of `g` in the
companion matrix of `q`: a large matrix can be traded for a small one.

The companion matrix is Tau Ceti's `Polynomial.companion`. For `R = ℤ` and a cyclic shift in place
of the companion matrix of `Xⁿ - 1`, PaperLib had this isomorphism up to its release v4.36.0
(`Matrix.intCokerAevalLeftShiftEquivCompanion`,
`PaperLib/LinearAlgebra/Matrix/CirculantCompanion.lean`).
-/

@[expose] public section

open Matrix

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- The range of the matrix of multiplication by `a` is the ideal of `a`, in coordinates. -/
theorem _root_.Algebra.range_mulVecLin_leftMulMatrix {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing A] [Algebra R A] (b : Module.Basis ι R A) (a : A) :
    LinearMap.range (Algebra.leftMulMatrix b a).mulVecLin =
      ((Ideal.span {a}).restrictScalars R).map b.equivFun.toLinearMap := by
  ext v
  obtain ⟨y, rfl⟩ := b.equivFun.surjective v
  simp only [LinearMap.mem_range, mulVecLin_apply, Submodule.mem_map_equiv,
    LinearEquiv.symm_apply_apply, Submodule.restrictScalars_mem, Ideal.mem_span_singleton',
    b.equivFun.surjective.exists]
  exact exists_congr fun z => by
    rw [← b.equivFun.injective.eq_iff, mul_comm]
    exact Iff.of_eq (congrArg (· = _) (Algebra.leftMulMatrix_mulVec_repr b a z))

/-- A polynomial in the companion matrix of `g` is multiplication by it in `R[X] / (g)`. -/
theorem aeval_companion {g : R[X]} (hg : g.Monic) (q : R[X]) :
    aeval g.companion q =
      Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hg) (AdjoinRoot.mk g q) := by
  have h : Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hg) (AdjoinRoot.root g) =
      g.companion := leftMulMatrix_root_eq_companion hg
  rw [← h, aeval_algHom_apply, AdjoinRoot.aeval_eq]

/-- **The cokernel of a polynomial in a companion matrix**: for `g` monic with companion matrix
`C`, the cokernel of `q(C)` is `R[X] / (g, q)`. -/
noncomputable def cokernelAevalCompanionMatrixEquiv {g : R[X]} (hg : g.Monic) (q : R[X]) :
    ((Fin g.natDegree → R) ⧸ LinearMap.range (aeval g.companion q).mulVecLin) ≃ₗ[R]
      R[X] ⧸ Ideal.span {g, q} :=
  let J : Ideal (R[X] ⧸ Ideal.span {g}) := (Ideal.span {q}).map (Ideal.Quotient.mk _)
  have hJ : J = Ideal.span {AdjoinRoot.mk g q} := by
    simp only [J, Ideal.map_span, Set.image_singleton]; rfl
  (Submodule.Quotient.equiv (J.restrictScalars R) _ (AdjoinRoot.powerBasisAux' hg).equivFun (by
      rw [aeval_companion hg, Algebra.range_mulVecLin_leftMulMatrix, hJ]; rfl)).symm.trans
    ((Submodule.Quotient.restrictScalarsEquiv R J).trans
      ((DoubleQuot.quotQuotEquivQuotSupₐ R (Ideal.span {g}) (Ideal.span {q})).trans
        (Ideal.quotientEquivAlgOfEq R (Ideal.span_insert g {q}).symm)).toLinearEquiv)

end Polynomial
