module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.BigOperators.Associated

/-!
# Exact denominator of the determinant of a local Gram factor

The unitary eigenbasis counts the non-unit eigenvalues with multiplicity.
Each contributes exactly one factor of p in the denominator, since its
numerator is 4 or (p − 2)² and p is an odd prime.
-/

@[expose] public section

namespace TriplePriority

open Matrix Finset Unitary

variable {m : Type*} [Fintype m] [DecidableEq m] {p : ℕ}

theorem det_factor_roots (p : ℕ) (T : Matrix m m ℂ) (hT : T.IsHermitian)
    (hpoly : (T-1) * ((p:ℂ) • T - (4:ℂ) • 1) *
      ((p:ℂ) • T - (((p:ℂ)-2)^2) • 1) = 0) (i : m) :
    let z := (hT.eigenvalues i : ℂ)
    (z-1) * ((p:ℂ)*z-4) * ((p:ℂ)*z-((p:ℂ)-2)^2) = 0 := by
  have h := congrArg (conjStarAlgAut ℂ _ (star hT.eigenvectorUnitary)) hpoly
  simp only [map_mul, map_sub, map_one, map_zero, map_smul,
    hT.conjStarAlgAut_star_eigenvectorUnitary] at h
  simp only [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub,
    Matrix.diagonal_mul_diagonal] at h
  have hi := congrArg (fun A : Matrix m m ℂ => A i i) h
  simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, Pi.smul_apply,
    smul_eq_mul, mul_one, Function.comp_apply] at hi
  exact hi

theorem det_factor_rank (T : Matrix m m ℂ) (hT : T.IsHermitian) :
    (T-1).rank = (univ.filter (fun i => (hT.eigenvalues i : ℂ) ≠ 1)).card := by
  classical
  let f : m → ℂ := RCLike.ofReal ∘ hT.eigenvalues
  have he : T-1 = conjStarAlgAut ℂ _ hT.eigenvectorUnitary (diagonal f - 1) := by
    rw [map_sub,map_one]
    exact congrArg (fun A : Matrix m m ℂ => A-1) hT.spectral_theorem
  have hr : (T-1).rank = (diagonal f - 1).rank := by
    rw [he, conjStarAlgAut_apply, ← coe_star]
    simp [-isUnit_iff_ne_zero,-coe_star]
  rw [hr, ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.rank_diagonal,
    Fintype.card_subtype]
  simp only [sub_ne_zero, f, Function.comp_apply]
  rfl

omit [DecidableEq m] in
theorem det_factor_product (hp : p.Prime) (ho : 2 < p) (f : m → ℂ)
    (hf : ∀ i, (f i-1) * ((p:ℂ)*f i-4) * ((p:ℂ)*f i-((p:ℂ)-2)^2) = 0) :
    ∃ u : ℕ, ¬p ∣ u ∧
      (p:ℂ) ^ (univ.filter (fun i => f i ≠ 1)).card * (∏ i, f i) = u := by
  classical
  let S := univ.filter (fun i => f i ≠ 1)
  let g (i : m) : ℕ := if (p:ℂ)*f i = 4 then 4 else (p-2)^2
  have h2 : ¬ p ∣ 2 := fun h => ho.not_ge (Nat.le_of_dvd (by decide) h)
  have h4 : ¬ p ∣ 4 := fun h => h2 (hp.dvd_of_dvd_pow (show p ∣ 2^2 from h))
  have hsq : ¬ p ∣ (p-2)^2 := by
    intro h
    have hle := Nat.le_of_dvd (show 0 < p-2 by omega) (hp.dvd_of_dvd_pow h)
    omega
  have hg (i : m) : ¬p ∣ g i := by
    unfold g
    split
    · exact h4
    · exact hsq
  have he (i : m) (hi : i ∈ S) : (p:ℂ)*f i = (g i : ℂ) := by
    have hne := sub_ne_zero.mpr (mem_filter.mp hi).2
    unfold g
    split
    · rename_i h
      rw [h]
      norm_num
    · rename_i h
      have hb := (mul_eq_zero.mp (hf i)).resolve_left (mul_ne_zero hne (sub_ne_zero.mpr h))
      rw [sub_eq_zero.mp hb, Nat.cast_pow, Nat.cast_sub ho.le]
      norm_num
  have hs : (∏ i ∈ S, f i) = ∏ i, f i := by
    apply prod_subset (subset_univ _)
    intro i _ hi
    by_contra h
    exact hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine ⟨∏ i ∈ S, g i, fun h => ?_, ?_⟩
  · obtain ⟨i,_,hi⟩ := (hp.prime.dvd_finsetProd_iff g).mp h
    exact hg i hi
  · change (p:ℂ)^S.card * (∏ i, f i) = _
    rw [← hs, ← Finset.prod_const, ← Finset.prod_mul_distrib, Nat.cast_prod]
    exact prod_congr rfl he

theorem det_factor (hp : p.Prime) (ho : 2 < p) (T : Matrix m m ℂ) (hT : T.IsHermitian)
    (hpoly : (T-1) * ((p:ℂ) • T - (4:ℂ) • 1) *
      ((p:ℂ) • T - (((p:ℂ)-2)^2) • 1) = 0) :
    ∃ u : ℕ, ¬p ∣ u ∧ (p:ℂ)^((T-1).rank) * T.det = u := by
  rw [det_factor_rank T hT, hT.det_eq_prod_eigenvalues]
  exact det_factor_product hp ho (fun i => (hT.eigenvalues i : ℂ))
    (det_factor_roots p T hT hpoly)

end TriplePriority
