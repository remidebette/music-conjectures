/-
Copyright (c) 2026 Rémi Debette. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KnownResults.LinearAlgebra.Matrix.CompanionCokernel
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
import TauCeti.Algebra.MonoidAlgebra.Circulant

/-!
# The Laplacian of a circulant graph from a small matrix

The circulant graph on `n` vertices with jumps `S` joins `a` and `b` when `a - b` or `b - a` is in
`S`. Its Laplacian is an `n × n` matrix. When the largest jump `r` has `2 r < n`, its cokernel over
`ℤ` is that of `Cⁿ - 1`, where `C` is a companion matrix of size `2 r` which depends on `S` only,
not on `n`. The torsion of this cokernel is the critical (sandpile) group of the graph when it is
connected.

## Main results

* `SimpleGraph.lapMatrix_circulantGraph`: the Laplacian is a polynomial in the cyclic shift.
* `SimpleGraph.nonempty_lapMatrix_circulantGraph_cokernel_equiv`: the two cokernels are isomorphic.
* `SimpleGraph.nonempty_lapMatrix_circulantGraph_one_cokernel_equiv`: for the cycle on `n ≥ 3`
  vertices, it is `ℤ × ℤ/n`.

## Sources

A. D. Mednykh, I. A. Mednykh, "Cyclic coverings of graphs. Counting rooted spanning forests and
trees, Kirchhoff index, and Jacobians", Russian Math. Surveys 78(3) (2023), Theorem 11.1 p. 537.
The statement and the proof follow the Lean files of Left to Solve problem `mo-484430`
(https://mathoverflow.net/questions/484430; https://github.com/lefttosolve2/open-math-agents,
Apache-2.0), which compare the two cokernels through one quotient of `ℤ[X]`. Here that step is
`Polynomial.cokernelAevalCompanionMatrixEquiv`, on Mathlib's basis of `ℤ[X] / (g)` and Tau Ceti's
companion matrix, and the Laplacian is Mathlib's `lapMatrix` of `circulantGraph`. Both halves of the problem's statement are
here, the general jumps and the cycle, for this Laplacian.
-/

@[expose] public section

open Matrix Polynomial Finset

namespace SimpleGraph

variable {n : ℕ} [NeZero n]

/-- The powers of the cyclic shift `circulant (Pi.single 1 1)`, which sends the basis vector `b` to
`b + 1`. -/
theorem circulant_single_one_pow (k : ℕ) :
    circulant (Pi.single (1 : ZMod n) (1 : ℤ)) ^ k = circulant (Pi.single (k : ZMod n) 1) := by
  rw [← AddMonoidAlgebra.leftMulMatrix_basis_single, ← map_pow, AddMonoidAlgebra.single_pow,
    one_pow, nsmul_one, AddMonoidAlgebra.leftMulMatrix_basis_single]

/-- The Laplacian of the circulant graph with jumps `S`, as a polynomial in the shift:
`2 |S| - ∑ (X^j + X^(n - j))`. -/
noncomputable def circulantPoly (n : ℕ) (S : Finset ℕ) : ℤ[X] :=
  C (2 * (#S : ℤ)) - ∑ j ∈ S, (X ^ j + X ^ (n - j))

/-- The recurrence polynomial of the jumps `S`, of degree `2 r` for `r` the largest jump:
`∑ (X^(r + j) + X^(r - j)) - 2 |S| X^r`. -/
noncomputable def jumpPoly (r : ℕ) (S : Finset ℕ) : ℤ[X] :=
  ∑ j ∈ S, (X ^ (r + j) + X ^ (r - j)) - C (2 * (#S : ℤ)) * X ^ r

omit [NeZero n] in
open scoped Classical in
/-- Below half of `n`, a class is `j` or `-j` for at most one jump `j` and one sign. -/
private theorem sum_jump_eq {r : ℕ} {S : Finset ℕ} (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) (hn : 2 * r < n)
    (d : ZMod n) :
    ∑ j ∈ S, ((if d = j then (1 : ℤ) else 0) + if d = -j then 1 else 0) =
      if d ∈ ((↑) '' (S : Set ℕ) : Set (ZMod n)) ∨ -d ∈ ((↑) '' (S : Set ℕ) : Set (ZMod n))
        then 1 else 0 := by
  have inj {i j : ℕ} (hi : i ≤ r) (hj : j ≤ r) (h : (i : ZMod n) = j) : i = j := by
    have := (ZMod.natCast_eq_natCast_iff' i j n).mp h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have opp {i j : ℕ} (hi : 0 < i ∧ i ≤ r) (hj : 0 < j ∧ j ≤ r) (h : (i : ZMod n) = -j) :
      False := by
    have h0 : ((i + j : ℕ) : ZMod n) = 0 := by rw [Nat.cast_add, h, neg_add_cancel]
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    omega
  split_ifs with h
  · obtain ⟨i, hi, hd⟩ | ⟨i, hi, hd⟩ := h
    · subst hd
      rw [Finset.sum_eq_single_of_mem i hi fun j hj hne => by
        rw [ite_eq_right fun h => hne (inj (hS i hi).2 (hS j hj).2 h).symm,
          ite_eq_right fun h => opp (hS i hi) (hS j hj) h, add_zero]]
      rw [ite_eq_left rfl, ite_eq_right fun h => opp (hS i hi) (hS i hi) h, add_zero]
    · obtain rfl : d = -i := by rw [hd, neg_neg]
      rw [Finset.sum_eq_single_of_mem i hi fun j hj hne => by
        rw [ite_eq_right fun h => opp (hS j hj) (hS i hi) h.symm,
          ite_eq_right fun h => hne (inj (hS i hi).2 (hS j hj).2 (neg_injective h)).symm,
          add_zero]]
      rw [ite_eq_left rfl, ite_eq_right fun h => opp (hS i hi) (hS i hi) h.symm, zero_add]
  · push Not at h
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [ite_eq_right fun hd => h.1 ⟨j, hj, hd.symm⟩,
      ite_eq_right fun hd => h.2 ⟨j, hj, by rw [hd, neg_neg]⟩, add_zero]

open scoped Classical in
/-- The Laplacian of a circulant graph is a polynomial in the cyclic shift. -/
theorem lapMatrix_circulantGraph {r : ℕ} {S : Finset ℕ} (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r)
    (hn : 2 * r < n) :
    (circulantGraph ((↑) '' (S : Set ℕ) : Set (ZMod n))).lapMatrix ℤ =
      aeval (circulant (Pi.single (1 : ZMod n) (1 : ℤ))) (circulantPoly n S) := by
  set G := circulantGraph ((↑) '' (S : Set ℕ) : Set (ZMod n))
  have h0 : (0 : ZMod n) ∉ ((↑) '' (S : Set ℕ) : Set (ZMod n)) := by
    rintro ⟨j, hj, h⟩
    have := Nat.le_of_dvd (hS j hj).1 ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have := (hS j hj).2
    omega
  have hadj (a b : ZMod n) : (if G.Adj a b then (1 : ℤ) else 0) =
      ∑ j ∈ S, ((if a - b = j then (1 : ℤ) else 0) + if a - b = -j then 1 else 0) := by
    rw [sum_jump_eq hS hn]
    have hiff : G.Adj a b ↔ a - b ∈ ((↑) '' (S : Set ℕ) : Set (ZMod n)) ∨
        -(a - b) ∈ ((↑) '' (S : Set ℕ) : Set (ZMod n)) := by
      rw [circulantGraph_adj, neg_sub]
      refine and_iff_right_of_imp ?_
      rintro h rfl
      rw [sub_self, or_self] at h
      exact h0 h
    simp only [hiff]
  have hdeg (a : ZMod n) : (G.degree a : ℤ) = 2 * #S := by
    rw [degree_eq_sum_if_adj]
    simp_rw [hadj]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_add_distrib, sub_eq_iff_eq_add', ← sub_eq_iff_eq_add]
    simp [two_mul]
  have hpow {j : ℕ} (hj : j ∈ S) : ((n - j : ℕ) : ZMod n) = -j := by
    rw [Nat.cast_sub (by have := (hS j hj).2; omega), ZMod.natCast_self, zero_sub]
  ext a b
  rw [lapMatrix, circulantPoly, map_sub, aeval_C, map_sum, Matrix.sub_apply, Matrix.sub_apply,
    degMatrix, adjMatrix_apply, hadj, Matrix.sum_apply, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
  congr 1
  · rw [hdeg, smul_eq_mul, mul_ite, mul_one, mul_zero]
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp only [map_add, map_pow, aeval_X, Matrix.add_apply, circulant_single_one_pow,
      circulant_apply, Pi.single_apply, hpow hj]

theorem jumpPoly_monic {r : ℕ} {S : Finset ℕ} (hr : r ∈ S) (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) :
    (jumpPoly r S).Monic ∧ (jumpPoly r S).natDegree = 2 * r := by
  have hr0 := (hS r hr).1
  have hcoeff : (jumpPoly r S).coeff (2 * r) = 1 := by
    rw [jumpPoly, coeff_sub, finsetSum_coeff, Finset.sum_eq_single_of_mem r hr fun j hj hne => by
      have := (hS j hj).2
      rw [coeff_add, coeff_X_pow, coeff_X_pow, ite_eq_right (by omega), ite_eq_right (by omega),
        add_zero]]
    rw [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X_pow, coeff_X_pow, ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, add_zero, sub_zero]
  have hdeg : (jumpPoly r S).natDegree ≤ 2 * r := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [jumpPoly, coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega),
      mul_zero, sub_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := (hS j hj).2
    rw [coeff_add, coeff_X_pow, coeff_X_pow, ite_eq_right (by omega), ite_eq_right (by omega),
      add_zero]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hdeg hcoeff,
    natDegree_eq_of_le_of_coeff_ne_zero hdeg (by rw [hcoeff]; exact one_ne_zero)⟩

omit [NeZero n] in
/-- Modulo `Xⁿ - 1`, the two polynomials are the same up to the unit `-X^r`. -/
theorem span_circulantPoly {r : ℕ} {S : Finset ℕ} (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) (hn : r ≤ n) :
    Ideal.span {X ^ n - 1, circulantPoly n S} = Ideal.span {jumpPoly r S, X ^ n - 1} := by
  have key : X ^ r * circulantPoly n S =
      -jumpPoly r S - (∑ j ∈ S, X ^ (r - j)) * (X ^ n - 1) := by
    have h : ∑ j ∈ S, (X : ℤ[X]) ^ r * (X ^ j + X ^ (n - j)) =
        ∑ j ∈ S, ((X ^ (r + j) + X ^ (r - j)) + X ^ (r - j) * (X ^ n - 1)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have := (hS j hj).2
      have e : (X : ℤ[X]) ^ r * X ^ (n - j) = X ^ (r - j) * X ^ n := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [mul_add, e, pow_add]; ring
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at h
    rw [circulantPoly, jumpPoly]
    linear_combination -h
  have hX : (X : ℤ[X]) ^ (n - r) * X ^ r = X ^ n := by rw [← pow_add, Nat.sub_add_cancel hn]
  apply le_antisymm <;> rw [Ideal.span_le] <;> rintro x (rfl | rfl) <;>
    refine Ideal.mem_span_pair.mpr ?_
  · exact ⟨0, 1, by ring⟩
  · exact ⟨-X ^ (n - r), -X ^ (n - r) * (∑ j ∈ S, X ^ (r - j)) - circulantPoly n S, by
      linear_combination -X ^ (n - r) * key + circulantPoly n S * hX⟩
  · exact ⟨-∑ j ∈ S, X ^ (r - j), -X ^ r, by linear_combination -key⟩
  · exact ⟨1, 0, by ring⟩

/-- The cyclic shift is the companion matrix of `Xⁿ - 1`. -/
theorem circulant_single_one_eq_submatrix :
    ∃ e : ZMod n ≃ Fin (X ^ n - 1 : ℤ[X]).natDegree,
      circulant (Pi.single 1 1) = (X ^ n - 1 : ℤ[X]).companion.submatrix e e := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hd : (X ^ (m + 1) - 1 : ℤ[X]).natDegree = m + 1 := natDegree_X_pow_sub_C (a := (1 : ℤ))
  refine ⟨finCongr hd.symm, ?_⟩
  ext a b
  simp only [circulant_apply, Pi.single_apply, sub_eq_iff_eq_add', submatrix_apply,
    companion_apply, hd]
  change (if a = b + 1 then (1 : ℤ) else 0) = if Fin.val a = Fin.val b + 1 then 1
    else if Fin.val b + 1 = m + 1 then -(X ^ (m + 1) - 1 : ℤ[X]).coeff (Fin.val a) else 0
  have ha : Fin.val a ≠ m + 1 := a.isLt.ne
  have hab : a = b + 1 ↔ Fin.val a = Fin.val (b + 1) := Fin.ext_iff
  have hv (c : Fin (m + 1)) : (c + 1).val = if c.val + 1 = m + 1 then 0 else c.val + 1 := by
    rw [Fin.val_add_one]
    exact if_congr (by rw [Fin.ext_iff, Fin.val_last]; omega) rfl rfl
  have hb : Fin.val (b + 1) = if Fin.val b + 1 = m + 1 then 0 else Fin.val b + 1 := hv b
  rw [if_congr (hab.trans (by rw [hb])) rfl rfl]
  split_ifs <;> simp_all [coeff_X_pow, coeff_one]

/-- Renaming the basis does not change the cokernel. -/
private theorem nonempty_cokernel_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (M : Matrix κ κ ℤ) :
    Nonempty (((ι → ℤ) ⧸ LinearMap.range (M.submatrix e e).mulVecLin) ≃ₗ[ℤ]
      (κ → ℤ) ⧸ LinearMap.range M.mulVecLin) := by
  refine ⟨(Submodule.Quotient.equiv _ _ (LinearEquiv.funCongrLeft ℤ ℤ e) ?_).symm⟩
  rw [mulVecLin_submatrix, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top]
  · rfl
  · exact LinearMap.range_eq_top.2 (LinearEquiv.funCongrLeft ℤ ℤ e.symm).surjective

open scoped Classical in
/-- **The Laplacian of a circulant graph from a small matrix** (Mednykh and Mednykh, 2023,
Theorem 11.1 p. 537): for jumps `S` with largest jump `r` and `2 r < n`, the cokernel of the
`n × n` Laplacian is the cokernel of `Cⁿ - 1`, with `C` the companion matrix of `jumpPoly r S`, of
size `2 r` (`jumpPoly_monic`). -/
theorem nonempty_lapMatrix_circulantGraph_cokernel_equiv {r : ℕ} {S : Finset ℕ} (hr : r ∈ S)
    (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) (hn : 2 * r < n) :
    Nonempty (((ZMod n → ℤ) ⧸ LinearMap.range
        ((circulantGraph ((↑) '' (S : Set ℕ) : Set (ZMod n))).lapMatrix ℤ).mulVecLin) ≃ₗ[ℤ]
      (Fin (jumpPoly r S).natDegree → ℤ) ⧸ LinearMap.range
        ((jumpPoly r S).companion ^ n - 1).mulVecLin) := by
  obtain ⟨e, he⟩ := circulant_single_one_eq_submatrix (n := n)
  have hL : (circulantGraph ((↑) '' (S : Set ℕ) : Set (ZMod n))).lapMatrix ℤ =
      (aeval (X ^ n - 1 : ℤ[X]).companion (circulantPoly n S)).submatrix e e := by
    rw [lapMatrix_circulantGraph hS hn, he]
    exact aeval_algHom_apply (Matrix.reindexAlgEquiv ℤ ℤ e.symm).toAlgHom
      (X ^ n - 1 : ℤ[X]).companion (circulantPoly n S)
  have hC : (jumpPoly r S).companion ^ n - 1 =
      aeval (jumpPoly r S).companion (X ^ n - 1 : ℤ[X]) := by simp
  obtain ⟨e'⟩ := nonempty_cokernel_submatrix e
    (aeval (X ^ n - 1 : ℤ[X]).companion (circulantPoly n S))
  rw [hL, hC]
  exact ⟨e'.trans
    ((cokernelAevalCompanionMatrixEquiv (monic_X_pow_sub_one (NeZero.ne n)) _).trans
      ((Ideal.quotientEquivAlgOfEq ℤ (span_circulantPoly hS (by omega))).toLinearEquiv.trans
        (cokernelAevalCompanionMatrixEquiv (jumpPoly_monic hr hS).1 _).symm))⟩

/-- For the single jump `1`, `Cⁿ - 1` has the entries `± n`. -/
private theorem companion_jumpPoly_one_pow (e : Fin 2 ≃ Fin (jumpPoly 1 {1}).natDegree)
    (he : ∀ i, (e i : ℕ) = i) (k : ℕ) :
    ((jumpPoly 1 {1}).companion ^ k).submatrix e e = !![1 - (k : ℤ), -k; k, 1 + k] := by
  have hd : (jumpPoly 1 {1}).natDegree = 2 := (jumpPoly_monic (by simp) (by simp)).2
  have hC : (jumpPoly 1 {1}).companion.submatrix e e = !![0, -1; 1, 2] := by
    ext i j
    rw [submatrix_apply, companion_apply, he, he, hd]
    fin_cases i <;> fin_cases j <;> simp [jumpPoly, coeff_X_pow, coeff_X, coeff_one]
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ← submatrix_mul_equiv _ _ _ e, ih, hC]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

open scoped Classical in
/-- **The cycle**: for `n ≥ 3` vertices joined by the jump `1`, the cokernel of the Laplacian is
`ℤ × ℤ/n`. -/
theorem nonempty_lapMatrix_circulantGraph_one_cokernel_equiv (hn : 3 ≤ n) :
    Nonempty (((ZMod n → ℤ) ⧸ LinearMap.range
        ((circulantGraph ((↑) '' (({1} : Finset ℕ) : Set ℕ) : Set (ZMod n))).lapMatrix
          ℤ).mulVecLin) ≃ₗ[ℤ] ℤ × ZMod n) := by
  obtain ⟨e⟩ := nonempty_lapMatrix_circulantGraph_cokernel_equiv (n := n) (r := 1) (S := {1})
    (by simp) (by simp) (by omega)
  have hd : (jumpPoly 1 {1}).natDegree = 2 := (jumpPoly_monic (by simp) (by simp)).2
  let ε : Fin 2 ≃ Fin (jumpPoly 1 {1}).natDegree := finCongr hd.symm
  obtain ⟨e'⟩ := nonempty_cokernel_submatrix ε ((jumpPoly 1 {1}).companion ^ n - 1)
  let φ : (Fin 2 → ℤ) →ₗ[ℤ] ℤ × ZMod n :=
    LinearMap.prod ((LinearMap.proj 0 : (Fin 2 → ℤ) →ₗ[ℤ] ℤ) + LinearMap.proj 1)
      ((Int.castAddHom (ZMod n)).toIntLinearMap ∘ₗ (LinearMap.proj 0 : (Fin 2 → ℤ) →ₗ[ℤ] ℤ))
  have hφ (v : Fin 2 → ℤ) : φ v = (v 0 + v 1, (v 0 : ZMod n)) := rfl
  have hsurj : Function.Surjective φ := by
    rintro ⟨a, k⟩
    exact ⟨![k.val, a - k.val], by rw [hφ]; simp⟩
  refine ⟨e.trans (e'.symm.trans
    ((Submodule.quotEquivOfEq _ _ ?_).trans (φ.quotKerEquivOfSurjective hsurj)))⟩
  rw [submatrix_sub, Pi.sub_apply, Pi.sub_apply, submatrix_one_equiv,
    companion_jumpPoly_one_pow ε fun _ => rfl]
  ext v
  rw [LinearMap.mem_ker, hφ, LinearMap.mem_range, Prod.mk_eq_zero,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨w, rfl⟩
    simp only [mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply]
    simp
    exact ⟨by ring, -(w 0 + w 1), by ring⟩
  · rintro ⟨h, k, hk⟩
    refine ⟨![-k, 0], funext fun i => ?_⟩
    fin_cases i <;> simp <;> linarith

end SimpleGraph
