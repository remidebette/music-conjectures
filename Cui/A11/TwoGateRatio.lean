module

public import Cui.A11.TwoGateSpectral

/-!
# Binary first differences and actual four-entry ratios

All labels are arbitrary natural numbers, with no injectivity hypothesis.
At the two reflected digits the four-entry ratio is -1 exactly when both
labels split. The argument is independent of the chosen primitive root.
-/

@[expose] public section

noncomputable section
namespace A11.TwoGate

open Matrix Classical A11.Cubic A11.Prefix A11.Sync

variable {K I J : Type*} [Field K] {X : I → ℕ} {Y : J → ℕ}
  {q s h t u v r : ℕ} {a b : K} {x w : I} {y z : J}

def tag (X : I → ℕ) (h : ℕ) (i : I) : Bool := decide (X i / 2^h % 2 = 1)

theorem tag_eq (hw : w ∈ piece X 2 h x) :
    tag X h w = tag X h x ↔ w ∈ piece X 2 (h+1) x := by
  have he : X w % 2^h = X x % 2^h := hw
  rw [mem_piece, pow_succ, Nat.mod_mul, Nat.mod_mul (x := X x), he,
    Nat.add_left_cancel_iff, Nat.mul_right_inj (show 2^h ≠ 0 from (pow_pos (by decide) h).ne')]
  simp only [tag, decide_eq_decide]
  omega

theorem child_piece {i : I} {c : Bool}
    (hi : i ∈ piece X 2 h x) (tagi : tag X h i = c) :
    child (piece X q u x ∩ piece X 2 h x) (tag X h) c =
      piece X q u x ∩ piece X 2 (h+1) i := by
  ext k
  constructor
  · intro hk
    exact ⟨hk.1.1,(tag_eq (show k ∈ piece X 2 h i from
      Eq.trans hk.1.2 (Eq.symm hi))).mp (hk.2.trans tagi.symm)⟩
  · intro hk
    have low : k ∈ piece X 2 h i := by
      have hd := pow_dvd_pow 2 (Nat.le_succ h)
      rw [mem_piece, ← Nat.mod_mod_of_dvd (X k) hd, show X k % 2^(h+1) = X i % 2^(h+1) from hk.2,
        Nat.mod_mod_of_dvd _ hd]
    exact ⟨⟨hk.1,Eq.trans low hi⟩,((tag_eq low).mpr hk.2).trans tagi⟩

theorem pureRatio (ha : a ≠ 0) :
    pure X Y x y a w z = ratio (ratio a (X w) (X x)) (Y z) (Y y) := by
  have ne : ratio a (X w) (X x) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ (inv_ne_zero ha))
  have exp : a ^ delta X w x = ratio a (X w) (X x) := by
    rw [delta, zpow_sub₀ ha, zpow_natCast, zpow_natCast, div_eq_mul_inv, ratio, inv_pow]
  rw [A11.Sync.pure, _root_.zpow_mul, exp, delta, zpow_sub₀ ne, zpow_natCast, zpow_natCast,
    div_eq_mul_inv]
  simp only [ratio, inv_pow]

theorem binaryPure (ht : h+t+1=r) (ha : IsPrimitiveRoot a (2^r))
    (hw : w ∈ piece X 2 h x) (hz : z ∈ piece Y 2 t y) :
    pure X Y x y a w z =
      if tag X h w ≠ tag X h x ∧ tag Y t z ≠ tag Y t y then -1 else 1 := by
  by_cases wx : tag X h w = tag X h x
  · rw [ite_eq_right (fun h' => h'.1 wx)]
    exact flat (by omega : (h+1)+t=r) ha ((tag_eq hw).mp wx) hz
  by_cases zy : tag Y t z = tag Y t y
  · rw [ite_eq_right (fun h' => h'.2 zy)]
    exact flat (by omega : h+(t+1)=r) ha hw ((tag_eq hz).mp zy)
  rw [ite_eq_left ⟨wx,zy⟩, pureRatio (ha.ne_zero (pow_pos Nat.prime_two.pos r).ne')]
  have rx := ratio_first Nat.prime_two ha (show h < r by omega)
    (show X w % 2^h = X x % 2^h from hw) ((tag_eq hw).not.mp wx)
  have ry := ratio_first Nat.prime_two rx (show t < r-h by omega)
    (show Y z % 2^t = Y y % 2^t from hz) ((tag_eq hz).not.mp zy)
  rw [show r-h-t=1 by omega, pow_one] at ry
  exact ry.eq_neg_one_of_two_right

theorem crossRatio (ha : a ≠ 0) (hb : b ≠ 0) (i k : I) (j l : J) :
    matrix X Y a b i j * matrix Y X a⁻¹ b⁻¹ j k *
      (matrix X Y a b k l * matrix Y X a⁻¹ b⁻¹ l i) =
      kernel X Y k l a b i j := by
  have inverse (c : K) : ratio c (X k) (X i) = (ratio c (X i) (X k))⁻¹ := by
    simp [ratio, inv_pow]
  rw [matrix_pair, matrix_pair, inverse a, inverse b, mul_mul_mul_comm, kernel,
    pureRatio ha, pureRatio hb]
  rfl

theorem actualBox (ht : h+t+1=r) (uv : u+v=s)
    (ha : IsPrimitiveRoot a (2^r)) (hb : IsPrimitiveRoot b (q^s)) (hq : q.Prime)
    (x : I) (y : J) :
    BinaryBox (block X Y x y q u v a b) (block Y X y x q v u a⁻¹ b⁻¹)
      (piece X q u x ∩ piece X 2 h x) (piece Y q v y ∩ piece Y 2 t y) (tag X h) (tag Y t) := by
  intro i hi k hk j hj l hl
  have pi : i ∈ piece X 2 h k := Eq.trans hi.2 (Eq.symm hk.2)
  have pj : j ∈ piece Y 2 t l := Eq.trans hj.2 (Eq.symm hl.2)
  have qi : i ∈ piece X q u k := Eq.trans hi.1 (Eq.symm hk.1)
  have qj : j ∈ piece Y q v l := Eq.trans hj.1 (Eq.symm hl.1)
  simp only [block, cut, Matrix.of_apply, hi.1, hk.1, hj.1, hl.1, and_self, ite_true]
  change matrix X Y a b i j * matrix Y X a⁻¹ b⁻¹ j k *
    (matrix X Y a b k l * matrix Y X a⁻¹ b⁻¹ l i) = _
  rw [crossRatio (ha.ne_zero (pow_pos Nat.prime_two.pos r).ne')
    (hb.ne_zero (pow_pos hq.pos s).ne'), kernel, binaryPure ht ha pi pj,
    flat uv hb qi qj, mul_one]

end A11.TwoGate

