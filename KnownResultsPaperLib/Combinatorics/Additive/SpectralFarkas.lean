module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A checker of Farkas certificates with integer entries

A system of linear constraints `c_i · x ≥ b_i` or `c_i · x = b_i` on nonnegative reals `x_j` has no
solution if there are integer multipliers `y_i`, nonnegative on the inequalities, with
`∑ y_i c_{i,j} ≤ 0` for every `j` and `0 < ∑ y_i b_i` (Farkas). `Farkas.checkLeafDirect` checks this
on lists of integers, so the kernel can evaluate it (`decide +kernel`);
`Farkas.checkLeafDirect_sound` is its soundness.
-/

@[expose] public section

namespace TilingCanons

namespace Farkas

/-- A linear constraint `coeffs · x ≥ rhs` (if `isEq = false`) or `coeffs · x = rhs` (if
`isEq = true`), stored sparsely as `(varIndex, coeff)` pairs. -/
structure Row where
  isEq : Bool
  rhs : ℤ
  coeffs : List (ℕ × ℤ)
deriving Repr, DecidableEq

/-- Evaluate a sparse row on `x : ℕ → ℝ`. -/
def evalCoeffs (x : ℕ → ℝ) (cs : List (ℕ × ℤ)) : ℝ :=
  (cs.map fun p => (p.2 : ℝ) * x p.1).sum

/-- Meaning of a row over nonnegative variables `x : ℕ → ℝ`. -/
def Row.holds (x : ℕ → ℝ) (r : Row) : Prop :=
  if r.isEq then evalCoeffs x r.coeffs = (r.rhs : ℝ)
  else (r.rhs : ℝ) ≤ evalCoeffs x r.coeffs

/-- Fuel-based merge of two sparse `(varIndex, coeff)` lists sorted in strictly increasing order
of `varIndex`, dropping entries whose sum cancels to zero. Structurally recursive on `fuel` so
`decide +kernel` reduces it without well-founded recursion overhead. -/
def mergeSortedFuel : ℕ → List (ℕ × ℤ) → List (ℕ × ℤ) → List (ℕ × ℤ)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | n + 1, (i, a) :: xs, (j, b) :: ys =>
    if i < j then (i, a) :: mergeSortedFuel n xs ((j, b) :: ys)
    else if j < i then (j, b) :: mergeSortedFuel n ((i, a) :: xs) ys
    else if a + b = 0 then mergeSortedFuel n xs ys
    else (i, a + b) :: mergeSortedFuel n xs ys

def mergeSorted (xs ys : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  mergeSortedFuel (xs.length + ys.length) xs ys

/-- Check a leaf given directly as `(row, multiplier)` pairs:
the combination of the rows is computed by merging sorted lists. -/
def checkLeafDirect (pairs : List (Row × ℤ)) : Bool :=
  let rec go (ps : List (Row × ℤ)) (acc : List (ℕ × ℤ)) (rhs : ℤ) : Bool :=
    match ps with
    | [] => decide (0 < rhs) && acc.all fun p => decide (p.2 ≤ 0)
    | (r, y) :: rest =>
      if !r.isEq && y < 0 then false
      else go rest (mergeSorted acc (r.coeffs.map fun p => (p.1, y * p.2))) (rhs + y * r.rhs)
  go pairs [] 0

/-! ### Soundness -/

private lemma evalCoeffs_nonpos {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) {acc : List (ℕ × ℤ)}
    (hacc : acc.all (fun p => decide (p.2 ≤ 0)) = true) :
    evalCoeffs x acc ≤ 0 := by
  induction acc with
  | nil => simp [evalCoeffs]
  | cons p rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hacc
    simp only [evalCoeffs, List.map_cons, List.sum_cons]
    have h1 : (p.2 : ℝ) * x p.1 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hacc.1) (hx p.1)
    have h2 : evalCoeffs x rest ≤ 0 := ih hacc.2
    simp only [evalCoeffs] at h2
    linarith

private lemma evalCoeffs_mergeSortedFuel (x : ℕ → ℝ) (n : ℕ) (xs ys : List (ℕ × ℤ)) :
    evalCoeffs x (mergeSortedFuel n xs ys) = evalCoeffs x xs + evalCoeffs x ys := by
  induction n generalizing xs ys with
  | zero =>
    simp [mergeSortedFuel, evalCoeffs]
  | succ n ih =>
    cases xs with
    | nil => simp [mergeSortedFuel, evalCoeffs]
    | cons p xs' =>
      cases ys with
      | nil => simp [mergeSortedFuel, evalCoeffs]
      | cons q ys' =>
        rcases p with ⟨i, a⟩
        rcases q with ⟨j, b⟩
        simp only [mergeSortedFuel]
        split_ifs with hij hji hab
        · simp only [evalCoeffs, List.map_cons, List.sum_cons]
          have h := ih xs' ((j, b) :: ys')
          simp only [evalCoeffs, List.map_cons, List.sum_cons] at h
          linarith
        · simp only [evalCoeffs, List.map_cons, List.sum_cons]
          have h := ih ((i, a) :: xs') ys'
          simp only [evalCoeffs, List.map_cons, List.sum_cons] at h
          linarith
        · have hij_eq : i = j := by omega
          subst hij_eq
          have habR : (a : ℝ) + (b : ℝ) = 0 := by exact_mod_cast hab
          have hcancel : (a : ℝ) * x i + (b : ℝ) * x i = 0 := by rw [← add_mul, habR, zero_mul]
          have h := ih xs' ys'
          simp only [evalCoeffs, List.map_cons, List.sum_cons] at h ⊢
          linarith
        · have hij_eq : i = j := by omega
          subst hij_eq
          have h := ih xs' ys'
          simp only [evalCoeffs, List.map_cons, List.sum_cons, Int.cast_add] at h ⊢
          linarith

private lemma evalCoeffs_mergeSorted (x : ℕ → ℝ) (xs ys : List (ℕ × ℤ)) :
    evalCoeffs x (mergeSorted xs ys) = evalCoeffs x xs + evalCoeffs x ys :=
  evalCoeffs_mergeSortedFuel x _ xs ys

private lemma evalCoeffs_map_mul (x : ℕ → ℝ) (y : ℤ) (cs : List (ℕ × ℤ)) :
    evalCoeffs x (cs.map fun p => (p.1, y * p.2)) = (y : ℝ) * evalCoeffs x cs := by
  induction cs with
  | nil => simp [evalCoeffs]
  | cons p rest ih =>
    simp only [evalCoeffs, List.map_cons, List.sum_cons, Int.cast_mul] at ih ⊢
    linarith

private lemma checkLeafDirect_go_sound {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j)
    (ps : List (Row × ℤ)) (hps : ∀ p ∈ ps, p.1.holds x)
    (acc : List (ℕ × ℤ)) (rhs : ℤ)
    (hinv : (rhs : ℝ) ≤ evalCoeffs x acc)
    (hchk : checkLeafDirect.go ps acc rhs = true) : False := by
  induction ps generalizing acc rhs with
  | nil =>
    simp only [checkLeafDirect.go, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hrhs : (0 : ℝ) < (rhs : ℝ) := by exact_mod_cast hchk.1
    have hle : evalCoeffs x acc ≤ 0 := evalCoeffs_nonpos hx hchk.2
    linarith
  | cons p rest ih =>
    rcases p with ⟨r, y⟩
    simp only [checkLeafDirect.go] at hchk
    split_ifs at hchk with hneg
    have hr : r.holds x := hps (r, y) (by simp)
    have hstep : (y : ℝ) * (r.rhs : ℝ) ≤ (y : ℝ) * evalCoeffs x r.coeffs := by
      unfold Row.holds at hr
      split_ifs at hr with heq
      · rw [hr]
      · have hy0 : 0 ≤ y := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', heq] at hneg
          push Not at hneg
          linarith [show ¬ y < 0 from by simpa using hneg trivial]
        exact mul_le_mul_of_nonneg_left hr (by exact_mod_cast hy0)
    refine ih (fun q hq => hps q (by simp [hq]))
      (mergeSorted acc (r.coeffs.map fun q => (q.1, y * q.2)))
      (rhs + y * r.rhs) ?_ hchk
    rw [evalCoeffs_mergeSorted, evalCoeffs_map_mul]
    push_cast
    linarith

/-- Soundness of `checkLeafDirect`. -/
theorem checkLeafDirect_sound {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j)
    {pairs : List (Row × ℤ)} (hpairs : ∀ p ∈ pairs, p.1.holds x)
    (hchk : checkLeafDirect pairs = true) : False :=
  checkLeafDirect_go_sound hx pairs hpairs [] 0 (by simp [evalCoeffs]) hchk

end Farkas

end TilingCanons
