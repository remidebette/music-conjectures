module

public import Cui.A11.Sync

/-! Centered characters and exact prefix restrictions. -/

@[expose] public section

namespace A11.Sync
open Prefix Cubic Classical

variable {I J K : Type*} [Field K] {p q h t u v r s : ℕ} {a b : K}
  {X : I → ℕ} {Y : J → ℕ} {x w : I} {y z : J}

def delta (X : I → ℕ) (w x : I) := (X w : ℤ) - X x

noncomputable def pure (X : I → ℕ) (Y : J → ℕ) (x : I) (y : J) (a : K) (w : I) (z : J) :=
  a ^ (delta X w x * delta Y z y)

noncomputable def kernel (X : I → ℕ) (Y : J → ℕ) (x : I) (y : J) (a b : K) (w : I) (z : J) :=
  pure X Y x y a w z * pure X Y x y b w z

theorem flip (X : I → ℕ) (Y : J → ℕ) (x : I) (y : J) (a b : K) (w : I) (z : J) :
    kernel X Y x y a b w z = kernel Y X y x a b z w := by
  simp [kernel, pure, mul_comm (delta X w x)]

theorem flat (hd : h + t = r) (ha : IsPrimitiveRoot a (p ^ r))
    (hw : w ∈ piece X p h x) (hz : z ∈ piece Y p t y) :
    pure X Y x y a w z = 1 := by
  have f : (↑(p ^ h : ℕ) : ℤ) ∣ delta X w x :=
    Nat.modEq_iff_dvd.mp (show X x ≡ X w [MOD p ^ h] from Eq.symm hw)
  have g : (↑(p ^ t : ℕ) : ℤ) ∣ delta Y z y :=
    Nat.modEq_iff_dvd.mp (show Y y ≡ Y z [MOD p ^ t] from Eq.symm hz)
  have fg := mul_dvd_mul f g
  rw [← Nat.cast_mul, ← pow_add, hd] at fg
  obtain ⟨k,e⟩ := fg
  rw [pure, e, zpow_mul, zpow_natCast, ha.pow_eq_one, one_zpow]

theorem ratio_one (ha : a ≠ 0) (w i : I) (j : J) :
    pure X Y x y a w j * (pure X Y x y a i j)⁻¹ =
      (a ^ (X w * Y j) * (a⁻¹) ^ (Y j * X i)) *
        a ^ (-(delta X w i * (Y y : ℤ))) := by
  unfold pure
  rw [inv_pow, ← zpow_natCast, ← zpow_natCast a (Y j * X i), ← zpow_neg, ← zpow_neg,
    ← zpow_add₀ ha, ← zpow_add₀ ha, ← zpow_add₀ ha]
  congr 1
  unfold delta
  push_cast
  ring

variable [Fintype J]

theorem centered (X : I → ℕ) (Y : J → ℕ) (x : I) (y : J)
    (ha : a ≠ 0) (hb : b ≠ 0) (w i : I) (V : Set J)
    (h0 : pairing (matrix X Y a b) (matrix Y X a⁻¹ b⁻¹) V w i = 0) :
    total V (fun j => kernel X Y x y a b w j * (kernel X Y x y a b i j)⁻¹) = 0 := by
  let c := -(delta X w i * (Y y : ℤ))
  have e : ∀ j, kernel X Y x y a b w j * (kernel X Y x y a b i j)⁻¹ =
      matrix X Y a b w j * matrix Y X a⁻¹ b⁻¹ j i * (a^c*b^c) := by
    intro j
    rw [kernel, kernel, mul_inv, mul_mul_mul_comm, ratio_one ha, ratio_one hb,
      matrix_apply, matrix_apply, wave, wave]
    unfold c
    ring
  simp_rw [e]
  rw [times]
  change pairing _ _ _ _ _ * _ = 0
  rw [h0,zero_mul]

omit [Fintype J] in
theorem unit (ha : a ≠ 0) (hb : b ≠ 0) (w : I) (z : J) :
    kernel X Y x y a b w z ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ ha) (zpow_ne_zero _ hb)

theorem normGram [DecidableEq I] (rows : Rows K X Y p r q s)
    (hp : p.Prime) (hq : q.Prime)
    (ha : IsPrimitiveRoot a (p^r)) (hb : IsPrimitiveRoot b (q^s))
    (x : I) (y : J) (w i : I) :
    (∑ j, kernel X Y x y a b w j * (kernel X Y x y a b i j)⁻¹) =
      if w = i then (Fintype.card J : K) else 0 := by
  have an := ha.ne_zero (pow_pos hp.pos r).ne'
  have bn := hb.ne_zero (pow_pos hq.pos s).ne'
  by_cases e : w = i
  · subst i
    simp [mul_inv_cancel₀ (unit an bn _ _)]
  rw [ite_eq_right e]
  have h := centered X Y x y an bn w i Set.univ (by simpa [pairing] using rows a b ha hb w i e)
  simpa [total] using h

end A11.Sync
