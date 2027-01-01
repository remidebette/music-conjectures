module

public import Cui.Triple.OddLift
public import Cui.Triple.GramDifference

/-! Lift an equality of reduced child sums using the cubic equation for
complex Gram differences. No detachment of the binary coordinate in ℂ. -/

@[expose] public section

namespace TriplePriority
open Matrix Finset ZMod

variable {N q a M L c : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem end_child_lift (hs : SpectralPair A B) (hm : Odd A.card)
    (hq : q.Prime) (ho : 2 < q) (hN : N = q^(a+1)*M) (hM : ¬q ∣ M)
    (hbin : N = 2^c*L) (hL : Odd L)
    (u : ℕ) {b : ℕ} (hb : b < q^a) (i j : Fin q)
    {K : Type*} [Field K] [CharP K 2] {w : K} (hw : IsPrimitiveRoot w L)
    (hz : ∀ x y : A, x.val.val % q = y.val.val % q →
      (∑ z ∈ prefixSet B (q^(a+1)) (b+i.val*q^a),w^(z*(x.val-y.val)).val) =
        ∑ z ∈ prefixSet B (q^(a+1)) (b+j.val*q^a),w^(z*(x.val-y.val)).val) :
    cutGram (rowFibre A q u) (childProj A B q a b i) =
      cutGram (rowFibre A q u) (childProj A B q a b j) := by
  let S := rowFibre A q u
  let C := fun l : Fin q ↦ prefixSet B (q^(a+1)) (b+l.val*q^a)
  let G := fun l : Fin q ↦ cutGram S (childProj A B q a b l)
  let X := G i - G j
  let P := fun x y : A ↦ x ∈ S ∧ y ∈ S
  have hn : (A.card : ℂ) ≠ 0 := by
    exact_mod_cast (show A.card ≠ 0 by intro h; rw [h] at hm; simp at hm)
  have he (x y : A) : ((A.card : ℂ) • X) x y =
      if P x y then mask (C i) (x.val-y.val) - mask (C j) (x.val-y.val) else 0 := by
    simp only [X, G, childProj, Matrix.smul_apply, Matrix.sub_apply, cutGram_apply,
      colProj_apply, P, C, smul_eq_mul]
    split
    · rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, ← mul_assoc,
        mul_inv_cancel₀ hn, one_mul]
    · rw [sub_self,mul_zero]
  have hzz (x y : A) (h : P x y) : (∑ z ∈ C i, w^(z*(x.val-y.val)).val) =
      ∑ z ∈ C j, w^(z*(x.val-y.val)).val :=
    hz x y (((mem_rowFibre _ _ _ _).mp h.1).trans ((mem_rowFibre _ _ _ _).mp h.2).symm)
  have hx : X^3 = X := child_cubic hs hq ho hN hM u hb i j
  have hpoly : ((A.card : ℂ) • X)^3 = ((A.card : ℂ)^2) • ((A.card : ℂ) • X) := by
    rw [smul_pow, hx, smul_smul, pow_succ (A.card : ℂ) 2]
  have hzero := odd_lift hbin hL hm hw _ (C i) (C j) (fun x y : A ↦ x.val-y.val) P
    he hzz hpoly
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left hn)

end TriplePriority
