module

public import KnownResults.GroupTheory.SpecificGroups.SLTransvectionGroups
public import KnownResults.GroupTheory.SpecificGroups.PSLActions
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# The groups of transvections in `PSL(n, F)`

Let `F` be a finite field of characteristic `p`, and `n ≥ 3`.

* `le_map_centreGroup`: in the stabiliser of a point of the projective space, the transvections with
  this centre form the largest normal `p`-subgroup.
* `unipotentGroup W`: the matrices that act trivially on the subspace `W` and on the quotient. If
  they are all transvections, `W` is a line or a hyperplane (`unipotentGroup_eq`).

They are used in `PSLAutomorphisms.lean`. R. A. Wilson, *The Finite Simple Groups*, Graduate Texts
in Mathematics 251, Springer, 2009, chapter 3.
-/

@[expose] public section

namespace Matrix.ProjectiveSpecialLinearGroup

open Matrix.SpecialLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

local notation "SLₙ" => Matrix.SpecialLinearGroup n F
local notation "PSLₙ" => Matrix.ProjectiveSpecialLinearGroup n F

theorem mk_eq_one_iff_exists_smul {A : SLₙ} :
    (A : PSLₙ) = 1 ↔ ∃ s : F, (A : Matrix n n F) = s • 1 := by
  rw [← QuotientGroup.mk_one, eq_comm, mk_eq_mk_iff_exists_smul, coe_one]

section PGroup

variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- An element of `PSL(n, F)` that keeps the line of `v`, and whose order is a power of the
characteristic, is the class of a matrix that fixes `v`. -/
theorem exists_mulVec_eq {B : SLₙ} {v : n → F} (hv : v ≠ 0) {l : F} (hB : B.val *ᵥ v = l • v)
    {k : ℕ} (h : (B : PSLₙ) ^ p ^ k = 1) :
    ∃ A : SLₙ, (A : PSLₙ) = B ∧ A.val *ᵥ v = v ∧ A ^ p ^ k = 1 := by
  rw [← QuotientGroup.mk_pow, mk_eq_one_iff_exists_smul, coe_pow] at h
  obtain ⟨s, hs⟩ := h
  have hpow : ∀ m : ℕ, B.val ^ m *ᵥ v = l ^ m • v := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mulVec_mulVec, hB, mulVec_smul, ih, smul_smul, pow_succ']
  have hl : l ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hB
    refine hv ?_
    rw [← one_mulVec v, ← coe_one, ← inv_mul_cancel B, coe_mul, ← mulVec_mulVec, hB, mulVec_zero]
  have hsl : s = l ^ p ^ k := by
    have := hpow (p ^ k)
    rw [hs, smul_mulVec, one_mulVec] at this
    exact smul_left_injective F hv this
  have h1 : (l⁻¹ • B.val) ^ p ^ k = 1 := by
    rw [smul_pow, hs, hsl, smul_smul, ← mul_pow, inv_mul_cancel₀ hl, one_pow, one_smul]
  have hdet : (l⁻¹ • B.val).det = 1 := by
    refine iterateFrobenius_inj F p k ?_
    rw [iterateFrobenius_def, iterateFrobenius_def, one_pow, ← det_pow, h1, det_one]
  refine ⟨⟨_, hdet⟩, ?_, ?_, Subtype.ext ?_⟩
  · exact mk_eq_mk_iff_exists_smul.2 ⟨l, by rw [smul_smul, mul_inv_cancel₀ hl, one_smul]⟩
  · rw [smul_mulVec, hB, smul_smul, inv_mul_cancel₀ hl, one_smul]
  · exact (coe_pow _ _).trans h1

variable [Finite F]

/-- A `p`-group of matrices that fix `v` fixes a row `w ≠ 0` with `w v = 0`. -/
theorem exists_vecMul_eq (hn : 3 ≤ Fintype.card n) {v : n → F} {N : Subgroup SLₙ}
    (hN : IsPGroup p N) (hv : ∀ A ∈ N, A.val *ᵥ v = v) :
    ∃ w : n → F, w ≠ 0 ∧ w ⬝ᵥ v = 0 ∧ ∀ A ∈ N, w ᵥ* A.val = w := by
  classical
  let K : Submodule F (n → F) := LinearMap.ker ((dotProductBilin F F).flip v)
  have hK : ∀ w, w ∈ K ↔ w ⬝ᵥ v = 0 := fun _ => Iff.rfl
  let := Fintype.ofFinite F
  let : MulAction N K :=
    { smul := fun A w => ⟨w.val ᵥ* (A⁻¹ : N).val.val, by
        rw [hK, ← dotProduct_mulVec, hv _ (A⁻¹ : N).2]; exact w.2⟩
      one_smul := fun w => Subtype.ext (by
        change w.val ᵥ* ((1 : N)⁻¹).val.val = w.val
        simp)
      mul_smul := fun A B w => Subtype.ext (by
        change w.val ᵥ* ((A * B)⁻¹ : N).val.val = (w.val ᵥ* (B⁻¹ : N).val.val) ᵥ* (A⁻¹ : N).val.val
        rw [vecMul_vecMul, ← coe_mul, show (A * B)⁻¹ = B⁻¹ * A⁻¹ from _root_.mul_inv_rev A B]
        rfl) }
  have hsmul : ∀ (A : N) (w : K), (A • w).val = w.val ᵥ* (A⁻¹ : N).val.val := fun _ _ => rfl
  -- a nonzero row through `v`
  obtain ⟨w₀, hw₀, h₀⟩ : ∃ w : n → F, w ⬝ᵥ v = 0 ∧ w ≠ 0 := by
    have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨u, hu⟩ := exists_ne (0 : n → F)
    obtain ⟨w, hw, hw'⟩ := exists_linearIndependent hn v u hu
    exact ⟨w, hw, hw'.ne_zero 1⟩
  have : Nontrivial K := ⟨⟨⟨w₀, hw₀⟩, 0, fun h => h₀ (congrArg Subtype.val h)⟩⟩
  have hcard : p ∣ Nat.card K := by
    obtain ⟨m, hm, h⟩ := FiniteField.card F p
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, h, ← pow_mul]
    exact dvd_pow_self p (Nat.mul_pos m.pos Module.finrank_pos).ne'
  obtain ⟨w, hw, hw0⟩ := hN.exists_fixed_point_of_prime_dvd_card_of_fixed_point K hcard (a := 0)
    (fun A => Subtype.ext (by rw [hsmul]; simp))
  refine ⟨w, fun h => hw0 (Subtype.ext h.symm), w.2, fun A hA => ?_⟩
  have := congrArg Subtype.val (hw (⟨A, hA⟩⁻¹ : N))
  simpa [hsmul] using this

/-- **The largest normal `p`-subgroup** of the stabiliser of a point of the projective space, in
`PSL(n, F)` with `n ≥ 3` and `F` of characteristic `p`, is the group of the transvections with this
centre. -/
theorem le_map_centreGroup (hn : 3 ≤ Fintype.card n) {v : n → F} (hv : v ≠ 0)
    {N : Subgroup PSLₙ} (hN : IsPGroup p N)
    (h1 : ∀ B : SLₙ, (B : PSLₙ) ∈ N → ∃ l : F, B.val *ᵥ v = l • v)
    (h2 : ∀ g : SLₙ, g.val *ᵥ v = v → ∀ x ∈ N, (g : PSLₙ) * x * (g : PSLₙ)⁻¹ ∈ N) :
    N ≤ (centreGroup v).map (QuotientGroup.mk' _) := by
  let M : Subgroup SLₙ :=
    { carrier := {A | (A : PSLₙ) ∈ N ∧ A.val *ᵥ v = v}
      one_mem' := ⟨by simp, by simp⟩
      mul_mem' := fun {A B} hA hB => ⟨by rw [QuotientGroup.mk_mul]; exact N.mul_mem hA.1 hB.1, by
        rw [coe_mul, ← mulVec_mulVec, hB.2, hA.2]⟩
      inv_mem' := fun {A} hA => ⟨by rw [QuotientGroup.mk_inv]; exact N.inv_mem hA.1, by
        conv_lhs => rw [← hA.2, mulVec_mulVec, ← coe_mul, inv_mul_cancel, coe_one, one_mulVec]⟩ }
  have hlift : ∀ B : SLₙ, (B : PSLₙ) ∈ N → ∃ A ∈ M, (A : PSLₙ) = B ∧ ∃ k, A ^ p ^ k = 1 := by
    intro B hB
    obtain ⟨l, hl⟩ := h1 B hB
    obtain ⟨k, hk⟩ := hN ⟨_, hB⟩
    obtain ⟨A, hA, hA', hA''⟩ := exists_mulVec_eq hv hl (k := k) (congrArg Subtype.val hk)
    exact ⟨A, ⟨hA ▸ hB, hA'⟩, hA, k, hA''⟩
  have hM : IsPGroup p M := by
    rintro ⟨A, hA⟩
    obtain ⟨C, hC, hCA, k, hk⟩ := hlift A hA.1
    obtain ⟨s, hs⟩ := mk_eq_mk_iff_exists_smul.1 hCA
    have : A = C := Subtype.ext (by
      have h3 := hA.2
      rw [hs, smul_mulVec, hC.2] at h3
      have : s = 1 := smul_left_injective F hv (h3.trans (one_smul F v).symm)
      rw [hs, this, one_smul])
    exact ⟨k, Subtype.ext (by simpa [this] using hk)⟩
  obtain ⟨w, hw0, hwv, hw⟩ := exists_vecMul_eq hn hM fun A hA => hA.2
  -- all the rows through `v` are fixed
  have hall : ∀ A ∈ M, ∀ u : n → F, u ⬝ᵥ v = 0 → u ᵥ* A.val = u := by
    intro A hA u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    obtain ⟨g, hg, hg'⟩ := exists_mul_eq hn hwv hu hw0 hu0
    have h3 : g * A * g⁻¹ ∈ M := by
      refine ⟨by simpa using h2 g hg _ hA.1, ?_⟩
      have h4 : (g⁻¹).val *ᵥ v = v := by
        conv_lhs => rw [← hg, mulVec_mulVec, ← coe_mul, inv_mul_cancel, coe_one, one_mulVec]
      rw [coe_mul, coe_mul, ← mulVec_mulVec, ← mulVec_mulVec, h4, hA.2, hg]
    have h4 := hw _ h3
    rw [← hg', vecMul_vecMul, ← coe_mul]
    conv_rhs => rw [← h4, vecMul_vecMul, ← coe_mul, inv_mul_cancel_right]
  intro x hx
  induction x using QuotientGroup.induction_on with
  | H B =>
    obtain ⟨A, hA, hAB, -⟩ := hlift B hx
    refine ⟨A, ?_, hAB⟩
    obtain ⟨x, hx⟩ := exists_dotProduct_eq_one hv
    rw [dotProduct_comm] at hx
    -- the rows of `A - 1`
    let w : n → F := x ᵥ* (A.val - 1)
    have h3 : ∀ u : n → F, u ᵥ* (A.val - 1) = (u ⬝ᵥ v) • w := fun u => by
      have h4 := hall A hA (u - (u ⬝ᵥ v) • x) (by
        rw [sub_dotProduct, smul_dotProduct, hx, smul_eq_mul, mul_one, sub_self])
      have h5 : (u - (u ⬝ᵥ v) • x) ᵥ* (A.val - 1) = 0 := by
        rw [vecMul_sub, h4, vecMul_one, sub_self]
      rwa [sub_vecMul, smul_vecMul, sub_eq_zero] at h5
    have h4 : A.val = 1 + vecMulVec v w := by
      rw [← sub_eq_iff_eq_add']
      ext i j
      have := congrFun (h3 (Pi.single i 1)) j
      simpa [vecMulVec_apply] using this
    refine ⟨w, ?_, Subtype.ext h4⟩
    have h5 := hA.2
    rw [h4, add_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul, add_eq_left] at h5
    exact (smul_eq_zero.1 h5).resolve_right hv

end PGroup

/-! ### The unipotent group of a subspace -/

/-- The matrices that fix each element of the subspace `W` and act trivially on the quotient. -/
def unipotentGroup (W : Submodule F (n → F)) : Subgroup SLₙ where
  carrier := {A | (∀ x ∈ W, A.val *ᵥ x = x) ∧ ∀ x, A.val *ᵥ x - x ∈ W}
  one_mem' := ⟨by simp, by simp⟩
  mul_mem' := fun {A B} hA hB => ⟨fun x hx => by
      rw [coe_mul, ← mulVec_mulVec, hB.1 x hx, hA.1 x hx], fun x => by
      rw [coe_mul, ← mulVec_mulVec, ← sub_add_sub_cancel _ (B.val *ᵥ x)]
      exact W.add_mem (hA.2 _) (hB.2 _)⟩
  inv_mem' := fun {A} hA => by
    have h : ∀ x, (A⁻¹).val *ᵥ (A.val *ᵥ x) = x := fun x => by
      rw [mulVec_mulVec, ← coe_mul, inv_mul_cancel, coe_one, one_mulVec]
    have h' : ∀ x, A.val *ᵥ ((A⁻¹).val *ᵥ x) = x := fun x => by
      rw [mulVec_mulVec, ← coe_mul, mul_inv_cancel, coe_one, one_mulVec]
    refine ⟨fun x hx => ?_, fun x => ?_⟩
    · conv_lhs => rw [← hA.1 x hx, h]
    · have := W.neg_mem (hA.2 ((A⁻¹).val *ᵥ x))
      rwa [h', neg_sub] at this

theorem mem_unipotentGroup {W : Submodule F (n → F)} {A : SLₙ} :
    A ∈ unipotentGroup W ↔ (∀ x ∈ W, A.val *ᵥ x = x) ∧ ∀ x, A.val *ᵥ x - x ∈ W := Iff.rfl

theorem rankOne_mem_unipotentGroup {W : Submodule F (n → F)} {v w : n → F} (h : w ⬝ᵥ v = 0)
    (hv : v ∈ W) (hw : ∀ x ∈ W, w ⬝ᵥ x = 0) : rankOne v w h ∈ unipotentGroup W :=
  ⟨fun x hx => by rw [rankOne_mulVec, hw x hx, zero_smul, add_zero], fun x => by
    rw [rankOne_mulVec, add_sub_cancel_left]; exact W.smul_mem _ hv⟩

theorem conj_mem_unipotentGroup {W : Submodule F (n → F)} {g A : SLₙ}
    (hA : A ∈ unipotentGroup W) (hg : ∀ x ∈ W, g.val *ᵥ x ∈ W)
    (hg' : ∀ x ∈ W, (g⁻¹).val *ᵥ x ∈ W) : g * A * g⁻¹ ∈ unipotentGroup W := by
  have h : ∀ x, g.val *ᵥ ((g⁻¹).val *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, ← coe_mul, mul_inv_cancel, coe_one, one_mulVec]
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · rw [coe_mul, coe_mul, ← mulVec_mulVec, ← mulVec_mulVec, hA.1 _ (hg' x hx), h]
  · have := hg _ (hA.2 ((g⁻¹).val *ᵥ x))
    rw [mulVec_sub, h] at this
    rwa [coe_mul, coe_mul, ← mulVec_mulVec, ← mulVec_mulVec]

section PGroup

variable {p : ℕ} [Fact p.Prime] [CharP F p]

theorem pow_eq_one_of_mem_unipotentGroup {W : Submodule F (n → F)} {A : SLₙ}
    (hA : A ∈ unipotentGroup W) : A ^ p = 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim _ _
  have h2 : (A.val - 1) ^ 2 = 0 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [sq, ← mulVec_mulVec, sub_mulVec, one_mulVec, hA.1 _ ?_, sub_self, zero_mulVec]
    rw [sub_mulVec, one_mulVec]
    exact hA.2 _
  have h3 : (A.val - 1) ^ p = 0 := by
    rw [← Nat.add_sub_cancel' (Fact.out : p.Prime).two_le, pow_add, h2, zero_mul]
  apply Subtype.ext
  rw [coe_pow, coe_one]
  have h4 := add_pow_char_of_commute (p := p) (Commute.one_right (A.val - 1))
  rwa [sub_add_cancel, h3, zero_add, one_pow] at h4

theorem isPGroup_map_unipotentGroup (W : Submodule F (n → F)) :
    IsPGroup p ((unipotentGroup W).map (QuotientGroup.mk' (Subgroup.center SLₙ))) := by
  rintro ⟨_, A, hA, rfl⟩
  exact ⟨1, Subtype.ext (by
    change (A : PSLₙ) ^ p ^ 1 = 1
    rw [← QuotientGroup.mk_pow, pow_one, pow_eq_one_of_mem_unipotentGroup hA]; rfl)⟩

theorem rankOne_pow {v w : n → F} (h : w ⬝ᵥ v = 0) : rankOne v w h ^ p = 1 :=
  pow_eq_one_of_mem_unipotentGroup (W := Submodule.span F {v})
    (rankOne_mem_unipotentGroup h (Submodule.mem_span_singleton_self v) fun x hx => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [dotProduct_smul, h, smul_zero])

/-- Two matrices of order `p` with the same class are equal. -/
theorem eq_of_mk_eq_mk [Nonempty n] {A B : SLₙ} (hA : A ^ p = 1) (hB : B ^ p = 1)
    (h : (A : PSLₙ) = B) : A = B := by
  obtain ⟨s, hs⟩ := mk_eq_mk_iff_exists_smul.1 h
  have h1 : B.val ^ p = s ^ p • A.val ^ p := by rw [hs, smul_pow]
  rw [← coe_pow, ← coe_pow, hA, hB, coe_one] at h1
  have h2 : s ^ p = 1 := by
    have := congrFun₂ h1 (Classical.arbitrary n) (Classical.arbitrary n)
    simpa using this.symm
  have h3 : s = 1 := frobenius_inj F p (by rw [frobenius_def, frobenius_def, h2, one_pow])
  exact Subtype.ext (by rw [hs, h3, one_smul])

end PGroup

/-- The transvections with centre `v`, in `PSL(n, F)`. -/
abbrev centreImage (v : n → F) : Subgroup PSLₙ := (centreGroup v).map (QuotientGroup.mk' _)

/-- The transvections with axis `w x = 0`, in `PSL(n, F)`. -/
abbrev axisImage (w : n → F) : Subgroup PSLₙ := (axisGroup w).map (QuotientGroup.mk' _)

/-- A subspace whose unipotent group has only transvections is a line or a hyperplane. -/
theorem unipotentGroup_eq {W : Submodule F (n → F)} (h0 : W ≠ ⊥) (h1 : W ≠ ⊤)
    (h : ∀ A ∈ unipotentGroup W, ∃ v w h, A = rankOne v w h) :
    ∃ u : n → F, u ≠ 0 ∧ (unipotentGroup W = centreGroup u ∨ unipotentGroup W = axisGroup u) := by
  classical
  obtain ⟨v₁, hv₁, hv₁0⟩ := W.ne_bot_iff.1 h0
  obtain ⟨x₁, hx₁⟩ : ∃ x, x ∉ W := by
    by_contra! hc; exact h1 (Submodule.eq_top_iff'.2 hc)
  obtain ⟨w₁, hw₁, hw₁x⟩ := exists_dotProduct_eq_zero_of_notMem hx₁
  have hw₁0 : w₁ ≠ 0 := by rintro rfl; exact hw₁x (zero_dotProduct _)
  by_cases hline : W ≤ Submodule.span F {v₁}
  · -- a line
    refine ⟨v₁, hv₁0, .inl (le_antisymm (fun A hA => ?_) ?_)⟩
    · obtain ⟨v, w, hvw, rfl⟩ := h A hA
      rcases eq_or_ne w 0 with rfl | hw
      · exact ⟨0, zero_dotProduct _, Subtype.ext (by simp)⟩
      obtain ⟨x, hx⟩ := exists_dotProduct_eq_one hw
      have := hA.2 x
      rw [rankOne_mulVec, hx, one_smul, add_sub_cancel_left] at this
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hline this)
      rcases eq_or_ne a 0 with rfl | ha
      · exact ⟨0, zero_dotProduct _, Subtype.ext (by simp)⟩
      · refine ⟨a • w, ?_, Subtype.ext ?_⟩
        · rw [dotProduct_smul, smul_eq_mul, mul_eq_zero] at hvw
          rw [smul_dotProduct, hvw.resolve_left ha, smul_zero]
        · rw [coe_rankOne, coe_rankOne, smul_vecMulVec, vecMulVec_smul]
    · rintro _ ⟨w, hw, rfl⟩
      exact rankOne_mem_unipotentGroup hw hv₁ fun x hx => by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hline hx)
        rw [dotProduct_smul, hw, smul_zero]
  by_cases hhyp : ∀ x, w₁ ⬝ᵥ x = 0 → x ∈ W
  · -- a hyperplane
    refine ⟨w₁, hw₁0, .inr (le_antisymm (fun A hA => ?_) ?_)⟩
    · obtain ⟨v, w, hvw, rfl⟩ := h A hA
      rcases eq_or_ne v 0 with rfl | hv
      · exact ⟨0, dotProduct_zero _, Subtype.ext (by simp)⟩
      obtain ⟨x₀, hx₀⟩ := exists_dotProduct_eq_one hw₁0
      have h2 : ∀ x, w₁ ⬝ᵥ x = 0 → w ⬝ᵥ x = 0 := fun x hx => by
        have := hA.1 x (hhyp x hx)
        rw [rankOne_mulVec, add_eq_left] at this
        exact (smul_eq_zero.1 this).resolve_right hv
      have h3 : w = (w ⬝ᵥ x₀) • w₁ := by
        refine dotProduct_eq _ _ fun x => ?_
        have := h2 (x - (w₁ ⬝ᵥ x) • x₀) (by
          rw [dotProduct_sub, dotProduct_smul, hx₀, smul_eq_mul, mul_one, sub_self])
        rw [dotProduct_sub, dotProduct_smul, sub_eq_zero] at this
        rw [this, smul_dotProduct, smul_eq_mul, smul_eq_mul, mul_comm]
      generalize w ⬝ᵥ x₀ = a at h3
      subst h3
      rcases eq_or_ne a 0 with rfl | ha
      · exact ⟨0, dotProduct_zero _, Subtype.ext (by simp)⟩
      · refine ⟨a • v, ?_, Subtype.ext ?_⟩
        · rw [smul_dotProduct, smul_eq_mul, mul_eq_zero] at hvw
          rw [dotProduct_smul, hvw.resolve_left ha, smul_zero]
        · rw [coe_rankOne, coe_rankOne, smul_vecMulVec, vecMulVec_smul]
    · rintro _ ⟨v, hv, rfl⟩
      exact rankOne_mem_unipotentGroup hv (hhyp v hv) hw₁
  -- otherwise an element of rank 2
  exfalso
  obtain ⟨v₂, hv₂, hv₂'⟩ := not_le_iff_exists_mem_notMem.1 hline
  push Not at hhyp
  obtain ⟨x₂, hx₂, hx₂'⟩ := hhyp
  obtain ⟨w₂, hw₂, hw₂x⟩ := exists_dotProduct_eq_zero_of_notMem hx₂'
  have hi : LinearIndependent F ![w₁, w₂] := by
    rw [LinearIndependent.pair_iff' hw₁0]
    rintro a rfl
    exact hw₂x (by rw [smul_dotProduct, hx₂, smul_zero])
  obtain ⟨v, w, hvw, hA⟩ := h _ ((unipotentGroup W).mul_mem
    (rankOne_mem_unipotentGroup (hw₁ v₁ hv₁) hv₁ hw₁)
    (rankOne_mem_unipotentGroup (hw₂ v₂ hv₂) hv₂ hw₂))
  have key : ∀ x, (w₁ ⬝ᵥ x) • v₁ + (w₂ ⬝ᵥ x) • v₂ = (w ⬝ᵥ x) • v := fun x => by
    have := congrArg (fun A : SLₙ => A.val *ᵥ x) hA
    simp only [coe_mul, ← mulVec_mulVec] at this
    rw [rankOne_mulVec, rankOne_mulVec, rankOne_mulVec, dotProduct_add, dotProduct_smul,
      hw₁ v₂ hv₂, smul_zero, add_zero, add_assoc, add_right_inj, add_comm] at this
    exact this
  obtain ⟨x, hx, hx'⟩ := exists_dotProduct_eq hi 1 0
  obtain ⟨y, hy, hy'⟩ := exists_dotProduct_eq hi 0 1
  have k1 := key x
  have k2 := key y
  rw [hx, hx', one_smul, zero_smul, add_zero] at k1
  rw [hy, hy', one_smul, zero_smul, zero_add] at k2
  have ha : w ⬝ᵥ x ≠ 0 := fun h => hv₁0 (by rw [k1, h, zero_smul])
  refine hv₂' (Submodule.mem_span_singleton.2 ⟨(w ⬝ᵥ y) * (w ⬝ᵥ x)⁻¹, ?_⟩)
  rw [k1, k2, smul_smul, mul_assoc, inv_mul_cancel₀ ha, mul_one]

end Matrix.ProjectiveSpecialLinearGroup
