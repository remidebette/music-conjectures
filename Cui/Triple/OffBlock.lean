module

public import Cui.Triple.GramCut
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.LinearCombination

/-! The off-diagonal part of a distinguished Fourier projection.
Its range is the mixed range, without choosing bases for the blocks. -/

@[expose] public section

namespace TriplePriority

open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {p : ℕ}

def labelCut (f : X → Fin p) (i : Fin p) := univ.filter fun x ↦ f x = i

def sameBlock (f : X → Fin p) (Q : Matrix X X ℂ) : Matrix X X ℂ :=
  Matrix.of fun x y ↦ if f x = f y then Q x y else 0

def offBlock (f : X → Fin p) (Q : Matrix X X ℂ) := Q - sameBlock f Q

omit [Fintype X] [DecidableEq X] in
theorem offBlock_apply (f : X → Fin p) (Q : Matrix X X ℂ) (x y : X) :
    offBlock f Q x y = if f x = f y then 0 else Q x y := by
  simp [offBlock,sameBlock]
  split <;> simp

omit [DecidableEq X] in
theorem labelCut_mem (f : X → Fin p) (i : Fin p) (x : X) :
    x ∈ labelCut f i ↔ f x = i := by simp [labelCut]

omit [Fintype X] [DecidableEq X] in
theorem sameBlock_hermitian (f : X → Fin p) (Q : Matrix X X ℂ)
    (hq : Qᴴ=Q) : (sameBlock f Q)ᴴ = sameBlock f Q := by
  ext x y
  have he : star (Q y x) = Q x y := congrArg (fun A : Matrix X X ℂ ↦ A x y) hq
  by_cases h : f x = f y
  · simp [sameBlock, h, he]
  · simp [sameBlock, h, Ne.symm h]

theorem cut_sameBlock (f : X → Fin p) (i : Fin p) (Q : Matrix X X ℂ) :
    cutP (labelCut f i) * sameBlock f Q = cutGram (labelCut f i) Q := by
  ext x y
  by_cases hx : f x = i
  · simp [cutGram_apply,labelCut_mem, sameBlock,hx,eq_comm]
  · simp [cutGram_apply,labelCut_mem,hx]

theorem offBlock_defect (f : X → Fin p) (i : Fin p) (Q : Matrix X X ℂ)
    (hq : Qᴴ=Q) (hi : Q*Q=Q) :
    let P := cutP (labelCut f i)
    let A := cutGram (labelCut f i) Q
    let Z := P * offBlock f Q
    Z * Zᴴ = A - A*A := by
  intro P A Z
  have hz : Z = P * Q * (1 - P) := by
    unfold Z P offBlock
    rw [Matrix.mul_sub,cut_sameBlock,Matrix.mul_sub, Matrix.mul_one]
    rfl
  have hp : Pᴴ=P := cutP_star _
  have hp2 : (1-P)*(1-P)=1-P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      show P*P=P from cutP_idem _,sub_self,sub_zero]
  rw [hz,conjTranspose_mul,conjTranspose_mul,hq,hp,conjTranspose_sub,conjTranspose_one,hp,
    ← Matrix.mul_assoc, Matrix.mul_assoc (P*Q), hp2]
  change P*Q*(1-P)*(Q*P) = P*Q*P - P*Q*P*(P*Q*P)
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc P Q (Q*P),
    ← Matrix.mul_assoc Q Q,hi]
  rw [← Matrix.mul_assoc P Q P, ← Matrix.mul_assoc (P*Q*P) (P*Q) P,
    ← Matrix.mul_assoc (P*Q*P) P Q,Matrix.mul_assoc (P*Q) P P,
    show P*P=P from cutP_idem _]
  simp only [Matrix.mul_assoc]

theorem sameBlock_offBlock (f : X → Fin p) (Q : Matrix X X ℂ)
    (hq : Qᴴ=Q) (hi : Q*Q=Q) (c : ℂ)
    (h : ∀ i, let A := cutGram (labelCut f i) Q
              (A-c • 1)*(A-A*A)=0) :
    sameBlock f Q * offBlock f Q = c • offBlock f Q := by
  have he (i) : cutP (labelCut f i) * (sameBlock f Q * offBlock f Q) =
      cutP (labelCut f i) * (c • offBlock f Q) := by
    have ht := h i
    dsimp only at ht
    have hd := offBlock_defect f i Q hq hi
    dsimp only at hd
    rw [← hd,Matrix.mul_self_mul_conjTranspose_eq_zero,Matrix.sub_mul,
      Matrix.smul_mul,Matrix.one_mul,sub_eq_zero] at ht
    rw [← Matrix.mul_assoc, cut_sameBlock, Matrix.mul_smul, ← ht]
    unfold cutGram
    conv_rhs => rw [← Matrix.mul_assoc, Matrix.mul_assoc (cutP _ * Q) (cutP _) (cutP _),cutP_idem]
  ext x y
  have hxy := congrArg (fun M : Matrix X X ℂ ↦ M x y) (he (f x))
  simpa only [cutP_mul,labelCut_mem,ite_true] using hxy

omit [DecidableEq X] in
theorem offBlock_support (D Z : Matrix X X ℂ) (c : ℂ)
    (hd : D*Z=c • Z) (he : Z*D=c • Z) (hi : (D+Z)*(D+Z)=D+Z) :
    D - D*D = Z*Z + (2*c-1) • Z := by
  rw [add_mul,mul_add,mul_add,hd,he] at hi
  rw [two_mul,sub_smul,add_smul,one_smul]
  calc
    _ = (D+Z)-D*D-Z := by abel
    _ = _ := by rw [← hi];abel

omit [DecidableEq X] in
theorem offBlock_cubic (D Z : Matrix X X ℂ) (c : ℂ)
    (hd : D*Z=c • Z) (he : Z*D=c • Z) (hi : (D+Z)*(D+Z)=D+Z) :
    Z*(Z*Z) = (1-2*c) • (Z*Z) + (c-c*c) • Z := by
  have h := congrArg (Z * ·) (offBlock_support D Z c hd he hi)
  simp only [Matrix.mul_sub,Matrix.mul_add, ← Matrix.mul_assoc Z D D,he,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul] at h
  rw [show 1-2*c = -(2*c-1) by ring,neg_smul,sub_smul c (c*c)]
  have h' := eq_sub_of_add_eq h.symm
  rw [h']
  abel

end
end TriplePriority
