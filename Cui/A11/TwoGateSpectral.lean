module

public import Cui.A11.TwoGateExclusion
public import Cui.A11.Boundary

/-!
# Cubic identities for the actual two-axis matrix

No local orthogonality is postulated here. Data supplies the two families
of global character sums. Both crossings are restricted before any phase
is removed. The p and q centres may be unrelated.
-/

@[expose] public section

noncomputable section
namespace A11.TwoGate

open Matrix Classical A11.Cubic A11.Prefix A11.Sync

variable {K I J : Type*} [Field K] {X : I → ℕ} {Y : J → ℕ}
  {p r q s h t u v : ℕ} {a b : K} {x : I} {y : J}

def block (X : I → ℕ) (Y : J → ℕ) (x : I) (y : J) (q u v : ℕ) (a b : K) :=
  cut (piece X q u x) (piece Y q v y) (matrix X Y a b)

private theorem exchangeRoots (X : I → ℕ) (Y : J → ℕ) (a b : K) :
    matrix X Y b a = matrix X Y a b := by
  ext i j
  simp only [matrix_apply, wave, mul_comm]

variable [Fintype I] [Fintype J]

private theorem qCut (d : Data K X Y p r q s) (uv : u+v=s)
    (ha : IsPrimitiveRoot a (p^r)) (hb : IsPrimitiveRoot b (q^s)) (x : I) (y : J)
    (i : I) (hi : i ∈ piece X q u x) (k : I) (hk : k ∉ piece X q u x) :
    pairing (matrix X Y a b) (matrix Y X a⁻¹ b⁻¹) (piece Y q v y) i k = 0 := by
  have f : X i % q^u ≠ X k % q^u := fun e => hk (e.symm.trans hi)
  have z := d.rows.swap.single d.hq d.nq hb ha i k y f uv.le
  rw [exchangeRoots X Y a b, exchangeRoots Y X a⁻¹ b⁻¹] at z
  exact z

private theorem columns (d : Data K X Y p r q s)
    (ha : IsPrimitiveRoot a (p^r)) (hb : IsPrimitiveRoot b (q^s)) :
    matrix Y X a⁻¹ b⁻¹ * matrix X Y a b = (Fintype.card I : K) • (1 : Matrix J J K) := by
  simpa only [inv_inv] using d.cols.gram d.hp d.hq ha.inv hb.inv

theorem blockIdentity (d : Data K X Y p r q s) (uv : u+v=s)
    (ha : IsPrimitiveRoot a (p^r)) (hb : IsPrimitiveRoot b (q^s)) (x : I) (y : J) :
    block X Y x y q u v a b * block Y X y x q v u a⁻¹ b⁻¹ * block X Y x y q u v a b =
      (Fintype.card I : K) • block X Y x y q u v a b :=
  blockCubic (columns d ha hb) (qCut d uv ha hb x y)

/-- Twist a complementary p rectangle inside a complementary q block. -/
theorem blockTwist (d : Data K X Y p r q s) (ht : h+t=r) (uv : u+v=s)
    (ha : IsPrimitiveRoot a (p^r)) (hb : IsPrimitiveRoot b (q^s))
    (x i : I) (y j : J) :
    Reversible (block X Y x y q u v a b) (block Y X y x q v u a⁻¹ b⁻¹) (Fintype.card I : K)
      (piece X q u x ∩ piece X p h i) (piece Y q v y ∩ piece Y p t j) := by
  unfold Reversible block
  rw [twistCut, twistCut]
  have onP : ∀ l k, ¬ (l ∈ piece Y p t j ↔ k ∈ piece Y p t j) →
      pairing (matrix Y X a⁻¹ b⁻¹) (matrix X Y a b) (piece X p h i) l k = 0 := by
    intro l k hc
    have e : Y l % p^t ≠ Y k % p^t := by
      intro f
      apply hc
      simp [mem_piece,f]
    simpa only [inv_inv] using d.cols.single d.hp d.np ha.inv hb.inv l k i e
      (show t+h ≤ r by omega)
  have both : ∀ l ∈ piece X q u x, ∀ k ∉ piece X q u x,
      ¬ (l ∈ piece X p h i ↔ k ∈ piece X p h i) →
      pairing (matrix X Y a b) (matrix Y X a⁻¹ b⁻¹)
        (piece Y q v y ∩ piece Y p t j) l k = 0 := by
    intro l hl k hk hc
    have e : X l % p^h ≠ X k % p^h := by
      intro f
      apply hc
      simp [mem_piece,f]
    have f : X l % q^u ≠ X k % q^u := fun eq => hk (eq.symm.trans hl)
    rw [Set.inter_comm]
    exact d.rows.inter d.hp d.hq d.np d.nq ha hb l k j y e f ht.le uv.le
  have c := twistedCubic (z := (-1 : K)) (neg_ne_zero.mpr one_ne_zero)
    (columns d ha hb) (qCut d uv ha hb x y) onP both
  simpa only [inv_neg, inv_one] using c

end A11.TwoGate

