module

public import Cui.Triple.PrimePower
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Tactic.Ring

/-!
# Column projections for a cyclic spectral pair

The matrix is the sum of the rank-one projections of the chosen columns,
normalized by the row count. No primality or factorization assumption on
the ambient modulus is needed.
-/

@[expose] public section

namespace TriplePriority

open Matrix Finset AddChar ZMod

variable {N : ℕ} [NeZero N] {A B C D : Finset (ZMod N)}

noncomputable def colProj (A C : Finset (ZMod N)) : Matrix A A ℂ :=
  Matrix.of fun x y ↦ (A.card : ℂ)⁻¹ * mask C (x.val - y.val)

theorem colProj_apply (A C : Finset (ZMod N)) (x y : A) :
    colProj A C x y = (A.card : ℂ)⁻¹ * mask C (x.val - y.val) := rfl

theorem colProj_diag (A C : Finset (ZMod N)) (x : A) :
    colProj A C x x = (A.card : ℂ)⁻¹ * C.card := by
  simp [colProj_apply, mask]

theorem colProj_hermitian (A C : Finset (ZMod N)) :
    (colProj A C).IsHermitian := by
  have hstar (x : ZMod N) : star (stdAddChar x) = stdAddChar (-x) := by
    rw [Complex.star_def, stdAddChar_apply, ← Circle.coe_inv_eq_conj, stdAddChar_apply,
      map_neg_eq_inv]
  unfold Matrix.IsHermitian
  ext x y
  rw [conjTranspose_apply, colProj_apply, colProj_apply, star_mul, star_inv₀,
    star_natCast, mul_comm]
  simp only [mask, star_sum, hstar, ← mul_neg, neg_sub]

theorem colProj_empty (A : Finset (ZMod N)) : colProj A ∅ = 0 := by
  ext x y
  simp [colProj_apply, mask]

theorem colProj_union (A : Finset (ZMod N)) (hd : Disjoint C D) :
    colProj A (C ∪ D) = colProj A C + colProj A D := by
  ext x y
  simp only [colProj_apply, Matrix.add_apply, mask, Finset.sum_union hd, mul_add]

theorem colProj_singletons (A C : Finset (ZMod N)) :
    colProj A C = ∑ u ∈ C, colProj A {u} := by
  ext x y
  simp only [Matrix.sum_apply, colProj_apply, mask, sum_singleton, Finset.mul_sum]

theorem colProj_full (hs : SpectralPair A B) : colProj A B = 1 := by
  ext x y
  rw [Matrix.one_apply]
  by_cases h : x = y
  · subst y
    have hp : 0 < A.card := card_pos.mpr ⟨x.val, x.property⟩
    have hn : (A.card : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [ite_eq_left rfl, colProj_diag, ← hs.1, inv_mul_cancel₀ hn]
  · rw [ite_eq_right h, colProj_apply]
    have hz : mask B (x.val - y.val) = 0 :=
      hs.symm.2 _ x.property _ y.property (fun e => h (Subtype.ext e))
    rw [hz, mul_zero]

theorem colProj_singleton_mul (hs : SpectralPair A B) {u v : ZMod N}
    (hu : u ∈ B) (hv : v ∈ B) :
    colProj A {u} * colProj A {v} = if u = v then colProj A {u} else 0 := by
  ext x y
  have hp : 0 < A.card := card_pos.mpr ⟨x.val, x.property⟩
  have hn : (A.card : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Matrix.mul_apply]
  have he : (∑ z : A, colProj A {u} x z * colProj A {v} z y) =
      ((A.card : ℂ)⁻¹ * (A.card : ℂ)⁻¹ * stdAddChar (u*x.val - v*y.val)) *
        ∑ z : A, stdAddChar (z.val * (v - u)) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [colProj_apply, mask, sum_singleton]
    rw [mul_mul_mul_comm]
    conv_rhs => rw [mul_assoc]
    rw [← map_add_eq_mul, ← map_add_eq_mul]
    congr 2
    ring
  rw [he, sum_coe_sort A (fun z => stdAddChar (z * (v - u)))]
  by_cases h : u = v
  · subst v
    simp only [sub_self, mul_zero, map_zero_eq_one, sum_const, nsmul_eq_mul, mul_one,
      ite_true, colProj_apply, mask, sum_singleton, ← mul_sub]
    rw [mul_right_comm, mul_assoc ((A.card : ℂ)⁻¹) ((A.card : ℂ)⁻¹) (A.card : ℂ),
      inv_mul_cancel₀ hn, mul_one]
  · rw [ite_eq_right h, hs.2 v hv u hu (Ne.symm h), mul_zero, Matrix.zero_apply]

theorem colProj_mul (hs : SpectralPair A B) (hC : C ⊆ B) (hD : D ⊆ B) :
    colProj A C * colProj A D = colProj A (C ∩ D) := by
  rw [colProj_singletons A C, colProj_singletons A D, colProj_singletons A (C ∩ D),
    Matrix.sum_mul, ← filter_mem_eq_inter, Finset.sum_filter]
  refine sum_congr rfl fun u hu => ?_
  rw [Matrix.mul_sum]
  calc
    _ = ∑ v ∈ D, if u = v then colProj A {u} else 0 :=
      sum_congr rfl fun _ hv => colProj_singleton_mul hs (hC hu) (hD hv)
    _ = _ := sum_ite_eq D u (fun _ => colProj A {u})

theorem colProj_idempotent (hs : SpectralPair A B) (hC : C ⊆ B) :
    colProj A C * colProj A C = colProj A C := by
  rw [colProj_mul hs hC hC, inter_self]

theorem colProj_disjoint (hs : SpectralPair A B) (hC : C ⊆ B) (hD : D ⊆ B)
    (hd : Disjoint C D) : colProj A C * colProj A D = 0 := by
  rw [colProj_mul hs hC hD, disjoint_iff_inter_eq_empty.mp hd, colProj_empty]

/-- The trace of a compression gives the product of the two populations,
divided by the size of the spectrum. -/
theorem colProj_trace (A C : Finset (ZMod N)) (S : Finset A) (hA : 0 < A.card) :
    (Matrix.diagonal (fun x : A ↦ if x ∈ S then (1 : ℂ) else 0) *
      colProj A C * Matrix.diagonal (fun x : A ↦ if x ∈ S then (1 : ℂ) else 0)).trace *
        (A.card : ℂ) = (S.card : ℂ) * C.card := by
  have hn : (A.card : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, colProj_diag]
  rw [Finset.sum_mul]
  calc
    _ = ∑ x : A, if x ∈ S then (C.card : ℂ) else 0 := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ S
      · simp only [ite_eq_left hx, one_mul, mul_one]
        rw [mul_right_comm, inv_mul_cancel₀ hn, one_mul]
      · simp [hx]
    _ = _ := by
      rw [← Finset.sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]

/-- Residue modulo the next power records the parent and one more digit. -/
theorem child_residue_iff {p t a : ℕ} (hp : 0 < p) (ha : a < p^t)
    (x : ℕ) (j : Fin p) :
    x % p^(t+1) = a + j.val * p^t ↔ x % p^t = a ∧ x / p^t % p = j.val := by
  rw [pow_succ]
  constructor
  · intro he
    constructor
    · rw [← Nat.mod_mul_right_mod x (p^t) p, he, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt ha]
    · rw [← Nat.mod_mul_right_div_self, he, Nat.add_mul_div_right _ _ (pow_pos hp t),
        Nat.div_eq_of_lt ha, zero_add]
  · rintro ⟨hx, hj⟩
    rw [← hx, ← hj, mul_comm _ (p^t), ← Nat.mod_mul_right_mod x (p^t) p,
      ← Nat.mod_mul_right_div_self, Nat.mod_add_div]

/-- Partitioning a column prefix into its p children decomposes its projection. -/
theorem colProj_children (A B : Finset (ZMod N)) {p t a : ℕ}
    (hp : 0 < p) (ha : a < p^t) :
    (∑ j : Fin p, colProj A (B.filter fun x ↦ x.val % p^(t+1) = a + j.val * p^t)) =
      colProj A (B.filter fun x ↦ x.val % p^t = a) := by
  simp_rw [colProj_singletons A (B.filter _), Finset.sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  let d : Fin p := ⟨x.val / p^t % p, Nat.mod_lt _ hp⟩
  rw [sum_eq_single_of_mem d (mem_univ d)]
  · simp only [child_residue_iff hp ha x.val d, show x.val / p^t % p = d.val from rfl, and_true]
  · intro j _ hn
    exact ite_eq_right fun he => hn (Fin.ext ((child_residue_iff hp ha x.val j).mp he).2.symm)

/-- Distinct children give mutually orthogonal projections, including when
some of the children are empty. -/
theorem colProj_children_disjoint (hs : SpectralPair A B) {p t a : ℕ}
    (hp : 0 < p) (ha : a < p^t) {i j : Fin p} (hij : i ≠ j) :
    colProj A (B.filter fun x ↦ x.val % p^(t+1) = a + i.val * p^t) *
      colProj A (B.filter fun x ↦ x.val % p^(t+1) = a + j.val * p^t) = 0 := by
  apply colProj_disjoint hs (filter_subset _ _) (filter_subset _ _)
  refine Finset.disjoint_left.mpr ?_
  intro x hi hj
  have hi' := ((child_residue_iff hp ha x.val i).mp (mem_filter.mp hi).2).2
  have hj' := ((child_residue_iff hp ha x.val j).mp (mem_filter.mp hj).2).2
  exact hij (Fin.ext (hi'.symm.trans hj'))

/-- Every compression of the projection is a Gram matrix. -/
theorem colProj_gram (hs : SpectralPair A B) (hC : C ⊆ B) {I : Type*} (E : Matrix A I ℂ) :
    Eᴴ * colProj A C * E = (colProj A C * E)ᴴ * (colProj A C * E) := by
  have hh : (colProj A C)ᴴ = colProj A C := colProj_hermitian A C
  rw [conjTranspose_mul, hh]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (colProj A C) (colProj A C), colProj_idempotent hs hC]

end TriplePriority
