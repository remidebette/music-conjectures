module

public import Cui.A11.LocalCubic
public import Mathlib.Tactic.Ring

/-!
# Testing a child column projection against the mother

Let D be the complementary block, E its dual, and W a column child
inside V. Testing the cubic at an anchored row x with the x-th column of
D 1_W E retains the full phases. The two cross conditions let us replace
D E by D 1_V E for this particular test. There is no need to construct
an orthogonal projection or to assume that the mother block has full rank.
-/

@[expose] public section

namespace A11.TwoGate

open Matrix Classical A11.Cubic

variable {X Y K : Type*} [Field K]
  [Fintype X] [Fintype Y] {D : Matrix X Y K} {E : Matrix Y X K}
  {m : K} {U : Set X} {V W : Set Y} {x : X}

/-- Compressed cubic identity at one anchor. This works for an arbitrary
test child and for any field. The condition on outside rows uses only W,
whereas the condition on outside columns uses the whole row mother U. -/
theorem childTest (cube : D * E * D = m • D)
    (outsideRow : ∀ r ∉ U, pairing D E W r x = 0)
    (outsideCol : ∀ y ∉ V, ∀ s ∈ W, pairing E D U y s = 0) :
    (∑ r, pairing D E V x r * pairing D E W r x) = m * pairing D E W x x := by
  let L := cut Set.univ V D
  let T := cut Set.univ U E
  let F := cut W Set.univ E
  have left (r : X) : (L * E) x r = pairing D E V x r := by
    simp [L, cut, Matrix.mul_apply, pairing, ite_mul]
  have right (r : X) : (D * F) r x = pairing D E W r x := by
    simp [F, cut, Matrix.mul_apply, pairing, mul_ite]
  have inU (j : Y) : (E * (D * F)) j x = (T * (D * F)) j x := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r ∈ U
    · simp [T, cut, hr]
    rw [right, outsideRow r hr, mul_zero, mul_zero]
  have inV (j : Y) (hj : j ∉ V) : (E * (D * F)) j x = 0 := by
    rw [inU, ← Matrix.mul_assoc, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : s ∈ W
    · have z : (T * D) j s = pairing E D U j s := by
        simp [T, cut, Matrix.mul_apply, pairing, ite_mul]
      rw [z, outsideCol j hj s hs, zero_mul]
    simp [F, cut, hs]
  have restricted : (L * (E * (D * F))) x x = (D * (E * (D * F))) x x := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ V
    · simp [L, cut, hj]
    rw [inV j hj, mul_zero, mul_zero]
  have prod : (L * E * (D * F)) x x = (m • (D * F)) x x := by
    rw [Matrix.mul_assoc, restricted, ← Matrix.mul_assoc D E,
      ← Matrix.mul_assoc, cube, Matrix.smul_mul]
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at prod
  simp only [left, right] at prod
  exact prod

end A11.TwoGate

