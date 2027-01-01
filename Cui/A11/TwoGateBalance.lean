module

public import Cui.A11.TwoGate

/-!
# The binary gate, without spectral projections

Compare the two anchored child tests after cross multiplication. The
contribution of every row in the anchor child cancels. Every other actual
row contributes exactly twice the product of both column multiplicities
times their difference. The field of complex numbers is a special case.
-/

@[expose] public section

namespace A11.TwoGate

open Matrix Classical A11.Cubic

variable {X Y K : Type*} [Field K]

/-- Actual child of a mother set, allowing repeated digit labels. -/
def child (V : Set Y) (e : Y → Bool) (t : Bool) : Set Y := {y | y ∈ V ∧ e y = t}

/-- Number of actual points, interpreted in the coefficient field. -/
noncomputable def weight (K : Type*) [Field K] [Fintype Y] (V : Set Y) : K :=
  ∑ y, if y ∈ V then (1 : K) else 0

/-- The four-entry ratio law for a binary gate anchored at x.
The label d r is true when r lies in the opposite row child.
No individual row or column phase is fixed. -/
def BinaryRatio (D : Matrix X Y K) (E : Matrix Y X K)
    (U : Set X) (V : Set Y) (x : X) (d : X → Bool) (e : Y → Bool) : Prop :=
  ∀ r ∈ U, ∀ y ∈ V, ∀ s ∈ V,
    D x y * E y r * (D r s * E s x) =
      if d r = true ∧ e y ≠ e s then -1 else 1

variable [Fintype Y] {D : Matrix X Y K} {E : Matrix Y X K}
  {U : Set X} {V W : Set Y} {x : X} {d : X → Bool} {e : Y → Bool}

theorem pairSplit (e : Y → Bool) (r : X) :
    pairing D E V x r = pairing D E (child V e false) x r +
      pairing D E (child V e true) x r := by
  simp only [pairing, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  cases h : e y <;> simp [child, h]

/-- Any two summation classes on which the four-entry ratio is
constant contribute their weights times that ratio. -/
theorem ratioProduct {r : X} {c : K}
    (ratio : ∀ y ∈ V, ∀ s ∈ W, D x y * E y r * (D r s * E s x) = c) :
    pairing D E V x r * pairing D E W r x = weight K V * (weight K W * c) := by
  unfold pairing weight
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : y ∈ V
  · rw [ite_eq_left hy, ite_eq_left hy, one_mul, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : s ∈ W
    · rw [ite_eq_left hs, ite_eq_left hs, one_mul, ratio y hy s hs]
    simp [hs]
  simp [hy]

theorem BinaryRatio.product (law : BinaryRatio D E U V x d e)
    {r : X} (hr : r ∈ U) (t b : Bool) :
    pairing D E (child V e t) x r * pairing D E (child V e b) r x =
      weight K (child V e t) *
        (weight K (child V e b) * (if d r = true ∧ t ≠ b then -1 else 1)) := by
  apply ratioProduct
  intro y hy s hs
  rw [law r hr y hy.1 s hs.1, hy.2, hs.2]

private theorem BinaryRatio.difference (law : BinaryRatio D E U V x d e)
    {r : X} (hr : r ∈ U) :
    pairing D E V x r * pairing D E (child V e false) r x * weight K (child V e true) -
    pairing D E V x r * pairing D E (child V e true) r x * weight K (child V e false) =
    (if d r = true then (1 : K) else 0) *
      (2 * weight K (child V e false) * weight K (child V e true) *
        (weight K (child V e false) - weight K (child V e true))) := by
  rw [pairSplit e r, add_mul, add_mul _ _ (pairing D E (child V e true) r x),
    law.product hr false false, law.product hr true false,
    law.product hr false true, law.product hr true true]
  cases d r <;> simp <;> ring

theorem BinaryRatio.offDiagonal (law : BinaryRatio D E U V x d e)
    (nz : weight K (child V e false) ≠ 0)
    (bal : weight K (child V e false) = weight K (child V e true))
    {r : X} (hr : r ∈ U) (diff : d r = true) : pairing D E V x r = 0 := by
  have prod := law.product hr false false
  have h : pairing D E (child V e false) r x ≠ 0 := by
    intro z
    rw [z, mul_zero] at prod
    exact (mul_ne_zero nz nz) (by simpa using prod.symm)
  refine (mul_eq_zero.mp (show pairing D E V x r * pairing D E (child V e false) r x = 0 from ?_)).resolve_right h
  rw [pairSplit e r, add_mul, prod, law.product hr true false, ← bal]
  simp [diff]

variable [Fintype X] {m : K}

/-- Balance from localized orthogonality and child multiplicities.
The right hand side m of the complementary-block cubic need not be a unit. -/
theorem balance
    (cube : D * E * D = m • D)
    (outsideRow : ∀ t, ∀ r ∉ U, pairing D E (child V e t) r x = 0)
    (outsideCol : ∀ y ∉ V, ∀ s ∈ V, pairing E D U y s = 0)
    (diag : ∀ y ∈ V, D x y * E y x = 1)
    (law : BinaryRatio D E U V x d e)
    (two : (2 : K) ≠ 0)
    (opp : weight K (child U d true) ≠ 0)
    (both : ∀ t, weight K (child V e t) ≠ 0) :
    weight K (child V e false) = weight K (child V e true) := by
  have atAnchor (t : Bool) :
      pairing D E (child V e t) x x = weight K (child V e t) := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y ∈ child V e t
    · rw [ite_eq_left hy, ite_eq_left hy, diag y hy.1]
    simp [hy]
  have test (t : Bool) :
      (∑ r, pairing D E V x r * pairing D E (child V e t) r x) =
        m * weight K (child V e t) := by
    rw [childTest cube (outsideRow t) (fun y hy s hs => outsideCol y hy s hs.1), atAnchor]
  let a := weight K (child V e false)
  let b := weight K (child V e true)
  have eq : weight K (child U d true) * (2 * a * b * (a - b)) = 0 := by
    calc
      _ = (∑ r, pairing D E V x r * pairing D E (child V e false) r x) * b -
          (∑ r, pairing D E V x r * pairing D E (child V e true) r x) * a := by
        rw [weight, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro r _
        by_cases hr : r ∈ U
        · simpa [child, hr, a, b] using (law.difference hr).symm
        rw [outsideRow false r hr, outsideRow true r hr]
        simp [child, hr]
      _ = 0 := by rw [test, test]; unfold a b; ring
  have nonzero : 2 * a * b ≠ 0 := mul_ne_zero (mul_ne_zero two (both false)) (both true)
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left opp)).resolve_left nonzero)

end A11.TwoGate

