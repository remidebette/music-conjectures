module

public import Cui.Triple.SpectralCuts
public import Cui.Triple.Cell

/-! Scalar action on a cut from a nonsingular minor. -/

@[expose] public section

namespace TriplePriority
open Matrix Finset
open scoped ComplexOrder
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem minor_action (S U : Finset X) (Q : Matrix X X ℂ) (c : ℂ)
    (hQ : Qᴴ = Q) (hid : Q*Q=Q)
    (hpoly : let A := cutGram S Q; (A-c • 1)*(A-A*A)=0)
    (φ : U → X) (hin : ∀x:U, x.val ∈ S) (hout : ∀y:U, φ y ∉ S)
    (hzero : ∀ z ∈ S, z ∉ U → ∀ y:U, Q z (φ y) = 0)
    (hdet : IsUnit (Matrix.of (fun x y : U ↦ Q x.val (φ y))).det) :
    ∀ x ∈ S, ∀ y ∈ U, Q x y = if x=y then c else 0 := by
  let P := cutP S
  let A := cutGram S Q
  let C := P * Q * (1-P)
  let T := A-c • 1
  have hp : Pᴴ=P := cutP_star _
  have hpp : P*P=P := cutP_idem _
  have hcp : C*P=0 := by
    unfold C
    rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,hpp,sub_self,Matrix.mul_zero]
  have hdef : C*Cᴴ=A-A*A := by
    have he : A*(Q*P)=A*A := by
      change P*Q*P*(Q*P)=P*Q*P*(P*Q*P)
      conv_rhs => rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (P*Q) P P, hpp]
      rw [Matrix.mul_assoc (P*Q*P) Q P]
    have hstar : Cᴴ=(1-P)*(Q*P) := by
      unfold C
      rw [conjTranspose_mul,conjTranspose_sub,conjTranspose_one,hp,
        conjTranspose_mul,hQ,hp]
    rw [hstar, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hcp,sub_zero,
      show C=P*Q-A from by unfold C; rw [Matrix.mul_sub,Matrix.mul_one];rfl,
      Matrix.sub_mul,he,← Matrix.mul_assoc, Matrix.mul_assoc P Q Q,hid]
    rfl
  have ht : T*C=0 := by
    apply (Matrix.mul_self_mul_conjTranspose_eq_zero C T).mp
    rw [hdef]
    exact hpoly
  let B : Matrix U U ℂ := Matrix.of fun x y ↦ Q x.val (φ y)
  let R : Matrix X U ℂ := Matrix.of fun x y ↦ T x y.val
  have hprod : R * B = 0 := by
    ext x y
    have hxy : (T*C) x (φ y)=0 := by rw [ht];rfl
    rw [Matrix.mul_apply] at hxy
    rw [Matrix.mul_apply, Matrix.zero_apply]
    simp only [R,B,Matrix.of_apply]
    rw [sum_coe_sort U (fun z ↦ T x z * Q z (φ y))]
    refine Eq.trans ?_ hxy
    rw [← Finset.sum_filter_of_ne (s:=univ) (p:=fun z ↦ z ∈ U)
      (f:=fun z ↦ T x z * C z (φ y)) ?_]
    · rw [filter_mem_eq_inter, univ_inter]
      refine sum_congr rfl fun z hz ↦ ?_
      have hzs := hin ⟨z,hz⟩
      simp [C,P,Matrix.mul_sub,hout y,show z ∈ S from hzs]
    · intro z _ hne
      by_contra hz
      apply hne
      by_cases hzs : z ∈ S
      · simp [C,P,Matrix.mul_sub,hout y,hzs,hzero z hzs hz y]
      · simp [C,P,Matrix.mul_sub,hout y,hzs]
  have hR : R=0 := by
    calc
      _ = R*(B*B⁻¹) := by rw [Matrix.mul_nonsing_inv B hdet,Matrix.mul_one]
      _ = 0 := by rw [← Matrix.mul_assoc,hprod,Matrix.zero_mul]
  intro x hx y hy
  have hy' : y∈S := hin ⟨y,hy⟩
  have hxy : T x y = 0 := by
    change R x ⟨y,hy⟩=0
    rw [hR];rfl
  simpa only [T,A,Matrix.sub_apply,cutGram_apply,hx,hy',and_self,ite_true,
    Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,sub_eq_zero] using hxy

end TriplePriority
