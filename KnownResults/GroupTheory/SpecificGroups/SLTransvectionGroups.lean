module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# The transvections with a given centre, or with a given axis

The transvections of `SL(n, F)` are the matrices `1 + v w`, for a column `v` and a row `w` with
`w v = 0`: `v` spans the *centre*, and the hyperplane `w x = 0` is the *axis*. Those with a given
centre, with 1, form a group (`centreGroup v`), and those with a given axis as well (`axisGroup w`).

* `exists_mul_eq`: the elements of `SL(n, F)` that fix `v` permute the axes that contain `v`
  transitively, for `n ≥ 3`.
* `eq_top_of_axisGroup_le`: a subgroup of `SL(n, F)` that is irreducible and contains all the
  transvections with one axis is the whole group.

E. Artin, *Geometric Algebra*, Interscience, 1957, chapter IV, sections 1 and 2.
-/

@[expose] public section

namespace Matrix.SpecialLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

local notation "SLₙ" => Matrix.SpecialLinearGroup n F

/-- The matrix `1 + v w`, of determinant 1 if `w v = 0`. -/
def rankOne (v w : n → F) (h : w ⬝ᵥ v = 0) : SLₙ :=
  ⟨1 + vecMulVec v w, by
    have := det_smul_one_add_vecMulVec (1 : F) v w
    simpa [dotProduct_comm v w, h] using this⟩

@[simp]
theorem coe_rankOne (v w : n → F) (h : w ⬝ᵥ v = 0) :
    (rankOne v w h : Matrix n n F) = 1 + vecMulVec v w := rfl

theorem rankOne_mulVec (v w x : n → F) (h : w ⬝ᵥ v = 0) :
    (rankOne v w h : Matrix n n F) *ᵥ x = x + (w ⬝ᵥ x) • v := by
  rw [coe_rankOne, add_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul]

theorem vecMul_rankOne (v w x : n → F) (h : w ⬝ᵥ v = 0) :
    x ᵥ* (rankOne v w h : Matrix n n F) = x + (x ⬝ᵥ v) • w := by
  rw [coe_rankOne, vecMul_add, vecMul_one, vecMul_vecMulVec]

theorem rankOne_mul_rankOne_left (v w w' : n → F) (h : w ⬝ᵥ v = 0) (h' : w' ⬝ᵥ v = 0) :
    rankOne v w h * rankOne v w' h' =
      rankOne v (w + w') (by rw [add_dotProduct, h, h', add_zero]) := by
  apply Subtype.ext
  rw [coe_mul, coe_rankOne, coe_rankOne, coe_rankOne, vecMulVec_add, mul_add, mul_one,
    add_mul, one_mul, vecMulVec_mul_vecMulVec, h]
  simp [add_assoc]

theorem rankOne_mul_rankOne_right (v v' w : n → F) (h : w ⬝ᵥ v = 0) (h' : w ⬝ᵥ v' = 0) :
    rankOne v w h * rankOne v' w h' =
      rankOne (v + v') w (by rw [dotProduct_add, h, h', add_zero]) := by
  apply Subtype.ext
  rw [coe_mul, coe_rankOne, coe_rankOne, coe_rankOne, add_vecMulVec, mul_add, mul_one,
    add_mul, one_mul, vecMulVec_mul_vecMulVec, h']
  simp [add_assoc]

theorem transvection_eq_rankOne {i j : n} (hij : i ≠ j) (c : F) :
    (Matrix.SpecialLinearGroup.transvection hij c : SLₙ) =
      rankOne (Pi.single i c) (Pi.single j 1) (by simp [hij.symm]) := by
  apply Subtype.ext
  rw [transvection_coe, coe_rankOne]
  ext k l
  simp only [Matrix.add_apply, vecMulVec_apply, Matrix.single_apply, Pi.single_apply]
  congr 1
  by_cases h1 : k = i <;> by_cases h2 : l = j <;> simp [h1, h2, @eq_comm _ i k, @eq_comm _ j l]

/-- The conjugate of a transvection: its centre and its axis are moved. -/
theorem mul_rankOne (g : SLₙ) (v w w' : n → F) (h : w ⬝ᵥ v = 0) (hw : w' ᵥ* g.val = w) :
    g * rankOne v w h = rankOne (g.val *ᵥ v) w' (by rw [dotProduct_mulVec, hw, h]) * g := by
  apply Subtype.ext
  rw [coe_mul, coe_mul, coe_rankOne, coe_rankOne, mul_add, add_mul, mul_one, one_mul, mul_vecMulVec,
    vecMulVec_mul, hw]

/-- The transvections with centre `v`, and 1. -/
def centreGroup (v : n → F) : Subgroup SLₙ where
  carrier := {A | ∃ w h, A = rankOne v w h}
  one_mem' := ⟨0, zero_dotProduct _, Subtype.ext (by simp)⟩
  mul_mem' := by
    rintro _ _ ⟨w, h, rfl⟩ ⟨w', h', rfl⟩
    exact ⟨_, _, rankOne_mul_rankOne_left v w w' h h'⟩
  inv_mem' := by
    rintro _ ⟨w, h, rfl⟩
    refine ⟨-w, by rw [neg_dotProduct, h, neg_zero], ?_⟩
    rw [inv_eq_iff_mul_eq_one, rankOne_mul_rankOne_left]
    exact Subtype.ext (by simp)

/-- The transvections with axis `w x = 0`, and 1. -/
def axisGroup (w : n → F) : Subgroup SLₙ where
  carrier := {A | ∃ v h, A = rankOne v w h}
  one_mem' := ⟨0, dotProduct_zero _, Subtype.ext (by simp)⟩
  mul_mem' := by
    rintro _ _ ⟨v, h, rfl⟩ ⟨v', h', rfl⟩
    exact ⟨_, _, rankOne_mul_rankOne_right v v' w h h'⟩
  inv_mem' := by
    rintro _ ⟨v, h, rfl⟩
    refine ⟨-v, by rw [dotProduct_neg, h, neg_zero], ?_⟩
    rw [inv_eq_iff_mul_eq_one, rankOne_mul_rankOne_right]
    exact Subtype.ext (by simp)

theorem mem_centreGroup {v : n → F} {A : SLₙ} : A ∈ centreGroup v ↔ ∃ w h, A = rankOne v w h :=
  Iff.rfl

theorem mem_axisGroup {w : n → F} {A : SLₙ} : A ∈ axisGroup w ↔ ∃ v h, A = rankOne v w h :=
  Iff.rfl

/-! ### Rows and columns -/

omit [DecidableEq n] in
/-- Two rows that are not proportional take any two values at some column. -/
theorem exists_dotProduct_eq {w w' : n → F} (h : LinearIndependent F ![w, w']) (a b : F) :
    ∃ x : n → F, w ⬝ᵥ x = a ∧ w' ⬝ᵥ x = b := by
  classical
  have h1 : LinearIndependent F (Matrix.of ![w, w']).row := h
  have hf := mulVec_surjective_iff_rank_eq_card.2 h1.rank_matrix
  obtain ⟨x, hx⟩ := hf ![a, b]
  exact ⟨x, congrFun hx 0, congrFun hx 1⟩

omit [DecidableEq n] in
theorem exists_dotProduct_eq_one {w : n → F} (h : w ≠ 0) : ∃ x : n → F, w ⬝ᵥ x = 1 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact ⟨Pi.single i (w i)⁻¹, by simpa using mul_inv_cancel₀ hi⟩

/-- A row that kills the subspace `W`, and not the vector `x`. -/
theorem exists_dotProduct_eq_zero_of_notMem {W : Submodule F (n → F)} {x : n → F} (hx : x ∉ W) :
    ∃ w : n → F, (∀ y ∈ W, w ⬝ᵥ y = 0) ∧ w ⬝ᵥ x ≠ 0 := by
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_notMem hx
  have hw : ∀ y, f y = (fun i => f (Pi.single i 1)) ⬝ᵥ y := fun y => by
    conv_lhs => rw [pi_eq_sum_univ' y, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  exact ⟨_, fun y hy => by rw [← hw]; exact hf' hy, by rwa [← hw]⟩

/-- An element of `SL(n, F)` that carries the row `w` to the row `w'`, and fixes the column `v`. -/
theorem exists_mul_eq_of_linearIndependent {v w w' : n → F} (hw : w ⬝ᵥ v = 0) (hw' : w' ⬝ᵥ v = 0)
    (h : LinearIndependent F ![w, w']) :
    ∃ g : SLₙ, g.val *ᵥ v = v ∧ w ᵥ* g.val = w' := by
  obtain ⟨x, h1, h2⟩ := exists_dotProduct_eq h 1 1
  refine ⟨rankOne x (w' - w) (by rw [sub_dotProduct, h1, h2, sub_self]), ?_, ?_⟩
  · rw [rankOne_mulVec, sub_dotProduct, hw, hw', sub_self, zero_smul, add_zero]
  · rw [vecMul_rankOne, h1, one_smul, add_sub_cancel]

omit [DecidableEq n] in
/-- For `n ≥ 3`, a third row through `v`. -/
theorem exists_linearIndependent (hn : 3 ≤ Fintype.card n) (v w : n → F) (hw0 : w ≠ 0) :
    ∃ u : n → F, u ⬝ᵥ v = 0 ∧ LinearIndependent F ![w, u] := by
  classical
  let f : (n → F) →ₗ[F] F := (dotProductBilin F F).flip v
  have hf : ∀ u, f u = u ⬝ᵥ v := fun _ => rfl
  have h1 : 2 ≤ Module.finrank F (LinearMap.ker f) := by
    have h2 := f.finrank_range_add_finrank_ker
    have h3 : Module.finrank F (LinearMap.range f) ≤ 1 :=
      (Submodule.finrank_le _).trans (Module.finrank_self F).le
    rw [Module.finrank_fintype_fun_eq_card] at h2
    omega
  obtain ⟨u, hu, hu'⟩ : ∃ u ∈ LinearMap.ker f, u ∉ Submodule.span F {w} := by
    by_contra! h
    have := (Submodule.finrank_mono (show LinearMap.ker f ≤ Submodule.span F {w} from h)).trans
      (finrank_span_singleton hw0).le
    omega
  refine ⟨u, hu, ?_⟩
  rw [LinearIndependent.pair_iff' hw0]
  exact fun a ha => hu' (Submodule.mem_span_singleton.2 ⟨a, ha⟩)

/-- For `n ≥ 3`, the elements of `SL(n, F)` that fix `v` permute the rows `w` with `w v = 0`
transitively. -/
theorem exists_mul_eq (hn : 3 ≤ Fintype.card n) {v w w' : n → F} (hw : w ⬝ᵥ v = 0)
    (hw' : w' ⬝ᵥ v = 0) (h0 : w ≠ 0) (h0' : w' ≠ 0) :
    ∃ g : SLₙ, g.val *ᵥ v = v ∧ w ᵥ* g.val = w' := by
  by_cases h : LinearIndependent F ![w, w']
  · exact exists_mul_eq_of_linearIndependent hw hw' h
  · obtain ⟨u, hu, h1⟩ := exists_linearIndependent hn v w h0
    have h2 : LinearIndependent F ![u, w'] := by
      rw [LinearIndependent.pair_iff' h0] at h
      push Not at h
      obtain ⟨a, rfl⟩ := h
      have ha : a ≠ 0 := by rintro rfl; simp at h0'
      rw [LinearIndependent.pair_symm_iff, LinearIndependent.pair_iff' h0']
      rw [LinearIndependent.pair_iff' h0] at h1
      exact fun b hb => h1 (b * a) (by rw [mul_smul, hb])
    obtain ⟨g, hg, hg'⟩ := exists_mul_eq_of_linearIndependent hw hu h1
    obtain ⟨k, hk, hk'⟩ := exists_mul_eq_of_linearIndependent hu hw' h2
    exact ⟨g * k, by rw [coe_mul, ← mulVec_mulVec, hk, hg],
      by rw [coe_mul, ← vecMul_vecMul, hg', hk']⟩

/-! ### Generation -/

/-- **Generation by the transvections with one axis.** A subgroup of `SL(n, F)` that contains all
the transvections with one axis, and keeps no subspace, is `SL(n, F)`. -/
theorem eq_top_of_axisGroup_le {H : Subgroup SLₙ} {w : n → F} (hw : w ≠ 0) (h : axisGroup w ≤ H)
    (hH : ∀ W : Submodule F (n → F), (∀ A ∈ H, ∀ x ∈ W, A.val *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤) :
    H = ⊤ := by
  -- the rows whose transvections are all in `H`
  have hmul : ∀ {u : n → F}, axisGroup u ≤ H → ∀ A ∈ H, axisGroup (u ᵥ* A.val) ≤ H := by
    rintro u hu A hA _ ⟨v, hv, rfl⟩
    have h1 := mul_rankOne A v _ u hv rfl
    have h2 : rankOne (A.val *ᵥ v) u (by rw [dotProduct_mulVec, hv]) ∈ H := hu ⟨_, _, rfl⟩
    rw [show rankOne v (u ᵥ* A.val) hv = A⁻¹ * (A * rankOne v (u ᵥ* A.val) hv) by group, h1]
    exact H.mul_mem (H.inv_mem hA) (H.mul_mem h2 hA)
  have hsmul : ∀ {u : n → F} (a : F), axisGroup u ≤ H → axisGroup (a • u) ≤ H := by
    rintro u a hu _ ⟨v, hv, rfl⟩
    rcases eq_or_ne a 0 with rfl | ha
    · rw [show rankOne v ((0 : F) • u) hv = 1 from Subtype.ext (by simp)]
      exact H.one_mem
    · refine hu ⟨a • v, ?_, Subtype.ext ?_⟩
      swap
      · rw [coe_rankOne, coe_rankOne, vecMulVec_smul, smul_vecMulVec]
      rw [smul_dotProduct, smul_eq_mul, mul_eq_zero] at hv
      rw [dotProduct_smul, hv.resolve_left ha, smul_zero]
  let L : Submodule F (n → F) :=
    { carrier := {u | axisGroup u ≤ H}
      zero_mem' := by simpa using hsmul 0 h
      smul_mem' := fun a _ hu => hsmul a hu
      add_mem' := fun {u u'} hu hu' => by
        change axisGroup (u + u') ≤ H
        rcases eq_or_ne u' 0 with rfl | hu0
        · simpa using hu
        by_cases hi : LinearIndependent F ![u', u]
        · obtain ⟨x, h1, h2⟩ := exists_dotProduct_eq hi 0 1
          have := hmul hu (rankOne x u' h1) (hu' ⟨x, h1, rfl⟩)
          rwa [vecMul_rankOne, h2, one_smul] at this
        · rw [LinearIndependent.pair_iff' hu0] at hi
          push Not at hi
          obtain ⟨a, rfl⟩ := hi
          rw [show a • u' + u' = (a + 1) • u' by rw [add_smul, one_smul]]
          exact hsmul _ hu' }
  let W : Submodule F (n → F) := ⨅ u : L, LinearMap.ker (dotProductBilin F F u.val)
  have hWmem : ∀ x, x ∈ W ↔ ∀ u ∈ L, u ⬝ᵥ x = 0 := fun x => by
    simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]; rfl
  have hW : W = ⊥ := by
    refine (hH W fun A hA x hx => ?_).resolve_right fun ht => ?_
    · rw [hWmem] at hx ⊢
      intro u hu
      rw [dotProduct_mulVec]
      exact hx _ (hmul hu A hA)
    · obtain ⟨x, hx⟩ := exists_dotProduct_eq_one hw
      have h1 : x ∈ W := ht ▸ Submodule.mem_top
      exact one_ne_zero (hx.symm.trans ((hWmem x).1 h1 w h))
  have hL : L = ⊤ := by
    by_contra hL
    obtain ⟨u, hu⟩ : ∃ u, u ∉ L := by
      by_contra! hc; exact hL (Submodule.eq_top_iff'.2 hc)
    obtain ⟨x, hx, hx'⟩ := exists_dotProduct_eq_zero_of_notMem hu
    have h1 : x ∈ W := (hWmem x).2 fun y hy => by rw [dotProduct_comm]; exact hx y hy
    rw [hW, Submodule.mem_bot] at h1
    exact hx' (by rw [h1, zero_dotProduct])
  rw [eq_top_iff, ← closure_range_toSpecialLinearGroup_eq_top_of_field, Subgroup.closure_le]
  rintro _ ⟨t, rfl⟩
  have h1 : axisGroup (Pi.single t.j 1 : n → F) ≤ H := (hL ▸ Submodule.mem_top : _ ∈ L)
  exact h1 ⟨_, _, transvection_eq_rankOne t.hij t.c⟩

end Matrix.SpecialLinearGroup
