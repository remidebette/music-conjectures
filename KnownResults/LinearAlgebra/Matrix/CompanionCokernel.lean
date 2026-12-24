/-
Copyright (c) 2026 Rémi Debette. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The cokernel of a polynomial in a companion matrix

For a monic polynomial `g` of degree `d`, the companion matrix `C` of `g` is multiplication by the
variable on `R[X] / (g)`, in the basis `1, X, …, X^(d - 1)`. So a polynomial `q` in `C` is
multiplication by `q`, and its cokernel is `R[X] / (g, q)`.

The quotient on the right does not see which of `g` and `q` was the modulus. When `q` is monic
too, the cokernel of `q` in the companion matrix of `g` is therefore the cokernel of `g` in the
companion matrix of `q`: a large matrix can be traded for a small one.
-/

@[expose] public section

open Matrix

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- The companion matrix of the first `d` coefficients of `g`: ones under the diagonal, and the
coefficients of `g` with the opposite sign in the last column. It is meant for `g` monic of
degree `d`. -/
def companionMatrix (g : R[X]) (d : ℕ) : Matrix (Fin d) (Fin d) R :=
  .of fun i j => if (j : ℕ) + 1 = d then -g.coeff i else if (i : ℕ) = j + 1 then 1 else 0

theorem companionMatrix_apply (g : R[X]) (d : ℕ) (i j : Fin d) :
    companionMatrix g d i j =
      if (j : ℕ) + 1 = d then -g.coeff i else if (i : ℕ) = j + 1 then 1 else 0 := rfl

/-- The companion matrix of `g` is multiplication by the root in `R[X] / (g)`. -/
theorem leftMulMatrix_root {g : R[X]} (hg : g.Monic) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hg) (AdjoinRoot.root g) =
      companionMatrix g g.natDegree := by
  nontriviality R
  ext i j
  have hj : AdjoinRoot.powerBasisAux' hg j = AdjoinRoot.mk g (X ^ (j : ℕ)) := by
    rw [map_pow, AdjoinRoot.mk_X]
    exact (AdjoinRoot.powerBasis' hg).basis_eq_pow j
  rw [Algebra.leftMulMatrix_eq_repr_mul, hj, ← AdjoinRoot.mk_X, ← map_mul, ← pow_succ',
    AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.modByMonicHom_mk,
    companionMatrix_apply]
  split_ifs with h
  · have hd : (X ^ ((j : ℕ) + 1) - g).degree < g.degree := by
      have h1 : (X ^ g.natDegree : R[X]).degree = g.degree := by
        rw [degree_X_pow, degree_eq_natDegree hg.ne_zero]
      rw [h, ← h1]
      exact degree_sub_lt_left h1 (monic_X_pow _).ne_zero (by simp [hg.leadingCoeff])
    rw [(div_modByMonic_unique (1 : R[X]) _ hg ⟨by ring, hd⟩).2, coeff_sub, coeff_X_pow,
      ite_eq_right (by omega), zero_sub]
  all_goals
    rw [(modByMonic_eq_self_iff hg).mpr (by
      rw [degree_X_pow, degree_eq_natDegree hg.ne_zero]; exact_mod_cast (by omega)), coeff_X_pow]
    simp [*]

/-- A polynomial in the companion matrix of `g` is multiplication by it in `R[X] / (g)`. -/
theorem aeval_companionMatrix {g : R[X]} (hg : g.Monic) (q : R[X]) :
    aeval (companionMatrix g g.natDegree) q =
      Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hg) (AdjoinRoot.mk g q) := by
  rw [← leftMulMatrix_root hg, aeval_algHom_apply, AdjoinRoot.aeval_eq]

/-- **The cokernel of a polynomial in a companion matrix**: for `g` monic of degree `d` with
companion matrix `C`, the cokernel of `q(C)` is `R[X] / (g, q)`. -/
noncomputable def cokernelAevalCompanionMatrixEquiv {g : R[X]} (hg : g.Monic) {d : ℕ}
    (hd : g.natDegree = d) (q : R[X]) :
    ((Fin d → R) ⧸ LinearMap.range (aeval (companionMatrix g d) q).mulVecLin) ≃ₗ[R]
      R[X] ⧸ Ideal.span {g, q} :=
  let b := (AdjoinRoot.powerBasisAux' hg).reindex (finCongr hd)
  let π : R[X] →ₗ[R] (Fin d → R) ⧸ LinearMap.range (aeval (companionMatrix g d) q).mulVecLin :=
    (Submodule.mkQ _) ∘ₗ b.equivFun.toLinearMap ∘ₗ (AdjoinRoot.mkₐ g).toLinearMap
  ((Submodule.quotEquivOfEq ((Ideal.span {g, q}).restrictScalars R) _ (by
    subst hd
    ext p
    have hπ : π p = Submodule.Quotient.mk (b.equivFun (AdjoinRoot.mk g p)) := rfl
    have hb : b = AdjoinRoot.powerBasisAux' hg := by simp [b]
    rw [LinearMap.mem_ker, hπ, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range,
      Submodule.restrictScalars_mem, Ideal.mem_span_pair, hb]
    have key (s : R[X]) : (aeval (companionMatrix g g.natDegree) q).mulVecLin
        ((AdjoinRoot.powerBasisAux' hg).equivFun (AdjoinRoot.mk g s)) =
          (AdjoinRoot.powerBasisAux' hg).equivFun (AdjoinRoot.mk g (q * s)) := by
      rw [mulVecLin_apply, aeval_companionMatrix hg, map_mul]
      exact Algebra.leftMulMatrix_mulVec_repr _ _ _
    constructor
    · rintro ⟨a, c, rfl⟩
      refine ⟨(AdjoinRoot.powerBasisAux' hg).equivFun (AdjoinRoot.mk g c), ?_⟩
      rw [key]
      simp [mul_comm]
    · rintro ⟨v, hv⟩
      obtain ⟨y, rfl⟩ := (AdjoinRoot.powerBasisAux' hg).equivFun.surjective v
      obtain ⟨s, rfl⟩ := AdjoinRoot.mk_surjective y
      rw [key] at hv
      obtain ⟨a, ha⟩ := AdjoinRoot.mk_eq_mk.mp ((LinearEquiv.injective _) hv)
      exact ⟨-a, s, by linear_combination ha⟩)).trans
    (π.quotKerEquivOfSurjective ((Submodule.mkQ_surjective _).comp
      (b.equivFun.surjective.comp AdjoinRoot.mk_surjective)))).symm.trans
    (Submodule.Quotient.restrictScalarsEquiv R (Ideal.span {g, q}))

end Polynomial
