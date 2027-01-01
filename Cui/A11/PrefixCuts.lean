module

public import Cui.A11.PrefixShift

/-!
# One-axis and simultaneous two-axis restrictions

These results use only row orthogonality at all primitive substitutions,
so the same proofs apply after any transformation that preserves it.
No phase is removed at a crossing.
-/

@[expose] public section

namespace A11.Prefix
open Finset

variable {K I J : Type*} [Field K] [Fintype J] {X : I → ℕ} {Y : J → ℕ}
  {p r q s h t u v : ℕ} {a b : K}

theorem Rows.ratios (ortho : Rows K X Y p r q s)
    (ha : IsPrimitiveRoot a (p ^ r)) (hb : IsPrimitiveRoot b (q ^ s))
    (x z : I) (hx : x ≠ z) :
    (∑ j, ratio a (X x) (X z) ^ Y j * ratio b (X x) (X z) ^ Y j) = 0 := by
  simpa only [matrix_pair] using ortho a b ha hb x z hx

private theorem Rows.single_sum (ortho : Rows K X Y p r q s)
    (hp : p.Prime) (hn : (p : K) ≠ 0)
    (ha : IsPrimitiveRoot a (p ^ r)) (hb : IsPrimitiveRoot b (q ^ s))
    (x z : I) (y : J) (hx : X x % p^h ≠ X z % p^h) (ht : h + t ≤ r) :
    (∑ j, if Y j % p^t = Y y % p^t
      then ratio a (X x) (X z) ^ Y j * ratio b (X x) (X z) ^ Y j else 0) = 0 := by
  exact restrict_axis hp hn ha hx ht Y (fun j => ratio b (X x) (X z) ^ Y j) (Y y)
    fun _ ha' => ortho.ratios ha' hb x z (fun h => hx (by rw [h]))

/-- Cross an h-prefix on one side and restrict to one complementary
t-prefix on the other. With h+t≤r, this works even for non-maximal cuts. -/
theorem Rows.single (ortho : Rows K X Y p r q s)
    (hp : p.Prime) (hn : (p : K) ≠ 0)
    (ha : IsPrimitiveRoot a (p ^ r)) (hb : IsPrimitiveRoot b (q ^ s))
    (x z : I) (y : J) (hx : X x % p^h ≠ X z % p^h) (ht : h + t ≤ r) :
    Cubic.pairing (matrix X Y a b) (matrix Y X a⁻¹ b⁻¹) (piece Y p t y) x z = 0 := by
  classical
  simpa only [Cubic.pairing, mem_piece, matrix_pair] using ortho.single_sum hp hn ha hb x z y hx ht

/-- Each axis may be restricted independently when both crossings occur.
The two centres need not describe a nonempty joint class. -/
theorem Rows.inter (ortho : Rows K X Y p r q s)
    (hp : p.Prime) (hq : q.Prime) (hn : (p : K) ≠ 0) (hm : (q : K) ≠ 0)
    (ha : IsPrimitiveRoot a (p ^ r)) (hb : IsPrimitiveRoot b (q ^ s))
    (x z : I) (y w : J) (hx : X x % p^h ≠ X z % p^h)
    (hz : X x % q^u ≠ X z % q^u) (ht : h + t ≤ r) (hv : u + v ≤ s) :
    Cubic.pairing (matrix X Y a b) (matrix Y X a⁻¹ b⁻¹)
      (piece Y p t y ∩ piece Y q v w) x z = 0 := by
  classical
  let f := fun j => if Y j % q^v = Y w % q^v then ratio b (X x) (X z) ^ Y j else 0
  have hzero (a' : K) (ha' : IsPrimitiveRoot a' (p ^ r)) :
      (∑ j, ratio a' (X x) (X z) ^ Y j * f j) = 0 := by
    simpa only [f, mul_ite, mul_zero, mul_comm (ratio b _ _ ^ _)] using
      ortho.swap.single_sum hq hm hb ha' x z w hz hv
  have hres := restrict_axis hp hn ha hx ht Y f (Y y) hzero
  refine Eq.trans ?_ hres
  unfold Cubic.pairing
  apply sum_congr rfl
  intro j _
  by_cases hj : Y j % p^t = Y y % p^t <;> by_cases hk : Y j % q^v = Y w % q^v <;>
    simp [matrix_pair, mem_piece, f, hj, hk]

theorem Rows.double (ortho : Rows K X Y p r q s)
    (hp : p.Prime) (hq : q.Prime) (hn : (p : K) ≠ 0) (hm : (q : K) ≠ 0)
    (ha : IsPrimitiveRoot a (p ^ r)) (hb : IsPrimitiveRoot b (q ^ s))
    (x z : I) (y : J) (hx : X x % p^h ≠ X z % p^h)
    (hz : X x % q^u ≠ X z % q^u) (ht : h + t ≤ r) (hv : u + v ≤ s) :
    Cubic.pairing (matrix X Y a b) (matrix Y X a⁻¹ b⁻¹)
      (piece Y p t y ∩ piece Y q v y) x z = 0 :=
  ortho.inter hp hq hn hm ha hb x z y y hx hz ht hv

end A11.Prefix
