module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A verified exact integer Farkas checker for pair-count case trees

Given a system of linear constraints `c_i · x ≥ b_i` (or `c_i · x = b_i`) on nonnegative real
variables `x : Fin m → ℝ`, a finite case tree (`Cert`) proves `False` by:

* splitting on a known binary disjunction `P_k ∨ Q_k` (each branch adds a row), and
* closing each leaf with integer multipliers `y_i` (nonnegative on inequalities, arbitrary on
  equalities) such that `∑_i y_i c_{i,j} ≤ 0` for every variable `j` and `0 < ∑_i y_i b_i`.

All checks (`checkLeaf`, `checkCert`) are computable `Bool` functions over `List` and `Int`, so a
concrete certificate can be verified by `decide +kernel` without `native_decide` or per-leaf
`linarith` tactics. Soundness (`checkCert_sound`) uses only the standard axioms.
-/

@[expose] public section

namespace TilingCanons

namespace Farkas

/-- A linear constraint `coeffs · x ≥ rhs` (if `isEq = false`) or `coeffs · x = rhs` (if `isEq = true`),
stored sparsely as `(varIndex, coeff)` pairs. -/
structure Row where
  isEq : Bool
  rhs : ℤ
  coeffs : List (ℕ × ℤ)
deriving Repr, DecidableEq

/-- A proof certificate: either a leaf listing `(rowIndex, multiplier)` pairs, a binary split
introducing row `lRow` on the left branch and row `rRow` on the right branch, or a binary split
introducing lists of rows `lRows` / `rRows` on the two branches. -/
inductive Cert
  | leaf (mults : List (ℕ × ℤ))
  | split (lRow rRow : Row) (left right : Cert)
  | splitMany (lRows rRows : List Row) (left right : Cert)
deriving Repr, DecidableEq

/-- Evaluate a sparse row on `x : ℕ → ℝ`. -/
def evalCoeffs (x : ℕ → ℝ) (cs : List (ℕ × ℤ)) : ℝ :=
  (cs.map fun p => (p.2 : ℝ) * x p.1).sum

/-- Meaning of a row over nonnegative variables `x : ℕ → ℝ`. -/
def Row.holds (x : ℕ → ℝ) (r : Row) : Prop :=
  if r.isEq then evalCoeffs x r.coeffs = (r.rhs : ℝ)
  else (r.rhs : ℝ) ≤ evalCoeffs x r.coeffs

/-- Accumulate `scale * c` into a sparse coefficient list. -/
def addCoeff (acc : List (ℕ × ℤ)) (j : ℕ) (v : ℤ) : List (ℕ × ℤ) :=
  match acc with
  | [] => if v = 0 then [] else [(j, v)]
  | (k, w) :: rest =>
    if j = k then
      if w + v = 0 then rest else (k, w + v) :: rest
    else
      (k, w) :: addCoeff rest j v

/-- Accumulate all scaled coefficients of a row into `acc`. -/
def addScaledRow (acc : List (ℕ × ℤ)) (y : ℤ) (cs : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  cs.foldl (fun a p => addCoeff a p.1 (y * p.2)) acc

/-- Look up the integer row at index `i` (returning an always-true dummy row if out of bounds). -/
def getRow (rows : List Row) (i : ℕ) : Option Row :=
  rows[i]?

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

/-- Check a leaf given directly as `(row, multiplier)` pairs using sorted-list merging
(avoids `getRow` lookups and repeated linear scans over the accumulator). -/
def checkLeafDirect (pairs : List (Row × ℤ)) : Bool :=
  let rec go (ps : List (Row × ℤ)) (acc : List (ℕ × ℤ)) (rhs : ℤ) : Bool :=
    match ps with
    | [] => decide (0 < rhs) && acc.all fun p => decide (p.2 ≤ 0)
    | (r, y) :: rest =>
      if !r.isEq && y < 0 then false
      else go rest (mergeSorted acc (r.coeffs.map fun p => (p.1, y * p.2))) (rhs + y * r.rhs)
  go pairs [] 0

/-- Check a single leaf certificate against the active rows. -/
def checkLeaf (rows : List Row) (mults : List (ℕ × ℤ)) : Bool :=
  let rec go (ms : List (ℕ × ℤ)) (acc : List (ℕ × ℤ)) (rhs : ℤ) : Bool :=
    match ms with
    | [] => decide (0 < rhs) && acc.all fun p => decide (p.2 ≤ 0)
    | (idx, y) :: rest =>
      match getRow rows idx with
      | none => false
      | some r =>
        if !r.isEq && y < 0 then false
        else go rest (addScaledRow acc y r.coeffs) (rhs + y * r.rhs)
  go mults [] 0

/-- Check a full certificate tree against an oracle `splitValid` validating each binary split
against the current list of active rows. -/
def checkCert (splitValid : List Row → Row → Row → Bool) : List Row → Cert → Bool
  | rows, .leaf mults => checkLeaf rows mults
  | rows, .split lRow rRow left right =>
    splitValid rows lRow rRow &&
    checkCert splitValid (lRow :: rows) left &&
    checkCert splitValid (rRow :: rows) right
  | _, .splitMany _ _ _ _ => false

/-- Check a certificate tree allowing multi-row binary splits (`splitMany`). -/
def checkCertMany (splitValid : List Row → List Row → List Row → Bool) : List Row → Cert → Bool
  | rows, .leaf mults => checkLeaf rows mults
  | rows, .split lRow rRow left right =>
    splitValid rows [lRow] [rRow] &&
    checkCertMany splitValid (lRow :: rows) left &&
    checkCertMany splitValid (rRow :: rows) right
  | rows, .splitMany lRows rRows left right =>
    splitValid rows lRows rRows &&
    checkCertMany splitValid (lRows ++ rows) left &&
    checkCertMany splitValid (rRows ++ rows) right

/-! ### Soundness -/

private lemma evalCoeffs_addCoeff (x : ℕ → ℝ) (acc : List (ℕ × ℤ)) (j : ℕ) (v : ℤ) :
    evalCoeffs x (addCoeff acc j v) = evalCoeffs x acc + (v : ℝ) * x j := by
  induction acc with
  | nil =>
    simp only [addCoeff, evalCoeffs, List.map_nil, List.sum_nil, zero_add]
    split_ifs with hv
    · simp [hv]
    · simp
  | cons p rest ih =>
    rcases p with ⟨k, w⟩
    simp only [addCoeff, evalCoeffs, List.map_cons, List.sum_cons]
    split_ifs with hjk hwv
    · subst hjk
      have : (v : ℝ) = -(w : ℝ) := by
        have h1 : (w : ℝ) + (v : ℝ) = 0 := by exact_mod_cast hwv
        linarith
      rw [this]; ring
    · subst hjk
      simp only [List.map_cons, List.sum_cons, Int.cast_add]
      ring
    · simp only [List.map_cons, List.sum_cons]
      have ih' : evalCoeffs x (addCoeff rest j v) = evalCoeffs x rest + (v : ℝ) * x j := ih
      simp only [evalCoeffs] at ih'
      linarith

private lemma evalCoeffs_addScaledRow (x : ℕ → ℝ) (acc : List (ℕ × ℤ)) (y : ℤ)
    (cs : List (ℕ × ℤ)) :
    evalCoeffs x (addScaledRow acc y cs) = evalCoeffs x acc + (y : ℝ) * evalCoeffs x cs := by
  induction cs generalizing acc with
  | nil => simp [addScaledRow, evalCoeffs]
  | cons p rest ih =>
    simp only [addScaledRow, List.foldl_cons, evalCoeffs, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    have h := evalCoeffs_addCoeff x acc p.1 (y * p.2)
    simp only [evalCoeffs] at h
    rw [h]
    push_cast
    ring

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

private lemma checkLeaf_go_sound {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j)
    {rows : List Row} (hrows : ∀ r ∈ rows, r.holds x)
    (ms : List (ℕ × ℤ)) (acc : List (ℕ × ℤ)) (rhs : ℤ)
    (hinv : (rhs : ℝ) ≤ evalCoeffs x acc)
    (hchk : checkLeaf.go rows ms acc rhs = true) : False := by
  induction ms generalizing acc rhs with
  | nil =>
    simp only [checkLeaf.go, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hrhs : (0 : ℝ) < (rhs : ℝ) := by exact_mod_cast hchk.1
    have hle : evalCoeffs x acc ≤ 0 := evalCoeffs_nonpos hx hchk.2
    linarith
  | cons p rest ih =>
    rcases p with ⟨idx, y⟩
    simp only [checkLeaf.go] at hchk
    cases hget : getRow rows idx with
    | none => simp [hget] at hchk
    | some r =>
      simp only [hget] at hchk
      split_ifs at hchk with hneg
      have hrmem : r ∈ rows := by
        simp only [getRow] at hget
        exact List.mem_of_getElem? hget
      have hr : r.holds x := hrows r hrmem
      have hstep : (y : ℝ) * (r.rhs : ℝ) ≤ (y : ℝ) * evalCoeffs x r.coeffs := by
        unfold Row.holds at hr
        split_ifs at hr with heq
        · rw [hr]
        · have hy0 : 0 ≤ y := by
            simp only [Bool.and_eq_true, Bool.not_eq_true', heq] at hneg
            push Not at hneg
            linarith [show ¬ y < 0 from by simpa using hneg trivial]
          exact mul_le_mul_of_nonneg_left hr (by exact_mod_cast hy0)
      refine ih (addScaledRow acc y r.coeffs) (rhs + y * r.rhs) ?_ hchk
      rw [evalCoeffs_addScaledRow]
      push_cast
      linarith

/-- Soundness of a single leaf check. -/
theorem checkLeaf_sound {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j)
    {rows : List Row} (hrows : ∀ r ∈ rows, r.holds x)
    {mults : List (ℕ × ℤ)} (hchk : checkLeaf rows mults = true) : False :=
  checkLeaf_go_sound hx hrows mults [] 0 (by simp [evalCoeffs]) hchk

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

/-- Soundness of a full certificate tree. -/
theorem checkCert_sound {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j)
    {splitValid : List Row → Row → Row → Bool}
    (hsplit : ∀ rows lRow rRow, splitValid rows lRow rRow = true →
      (∀ r ∈ rows, r.holds x) → lRow.holds x ∨ rRow.holds x)
    {rows : List Row} {cert : Cert}
    (hchk : checkCert splitValid rows cert = true)
    (hrows : ∀ r ∈ rows, r.holds x) : False := by
  induction cert generalizing rows with
  | leaf mults =>
    exact checkLeaf_sound hx hrows hchk
  | split lRow rRow left right ihl ihr =>
    simp only [checkCert, Bool.and_eq_true] at hchk
    rcases hsplit rows lRow rRow hchk.1.1 hrows with hl | hr
    · exact ihl hchk.1.2 (fun r hr' => by
        rcases List.mem_cons.1 hr' with rfl | hmem
        · exact hl
        · exact hrows r hmem)
    · exact ihr hchk.2 (fun r hr' => by
        rcases List.mem_cons.1 hr' with rfl | hmem
        · exact hr
        · exact hrows r hmem)
  | splitMany _ _ _ _ _ _ => simp [checkCert] at hchk

/-- Soundness of a certificate tree with multi-row binary splits (`splitMany`). -/
theorem checkCertMany_sound {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j)
    {splitValid : List Row → List Row → List Row → Bool}
    (hsplit : ∀ rows lRows rRows, splitValid rows lRows rRows = true →
      (∀ r ∈ rows, r.holds x) → (∀ r ∈ lRows, r.holds x) ∨ (∀ r ∈ rRows, r.holds x))
    {rows : List Row} {cert : Cert}
    (hchk : checkCertMany splitValid rows cert = true)
    (hrows : ∀ r ∈ rows, r.holds x) : False := by
  induction cert generalizing rows with
  | leaf mults =>
    exact checkLeaf_sound hx hrows hchk
  | split lRow rRow left right ihl ihr =>
    simp only [checkCertMany, Bool.and_eq_true] at hchk
    rcases hsplit rows [lRow] [rRow] hchk.1.1 hrows with hl | hr
    · exact ihl hchk.1.2 (fun r hr' => by
        rcases List.mem_cons.1 hr' with rfl | hmem
        · exact hl r (by simp)
        · exact hrows r hmem)
    · exact ihr hchk.2 (fun r hr' => by
        rcases List.mem_cons.1 hr' with rfl | hmem
        · exact hr r (by simp)
        · exact hrows r hmem)
  | splitMany lRows rRows left right ihl ihr =>
    simp only [checkCertMany, Bool.and_eq_true] at hchk
    rcases hsplit rows lRows rRows hchk.1.1 hrows with hl | hr
    · exact ihl hchk.1.2 (fun r hr' => by
        rcases List.mem_append.1 hr' with hmem | hmem
        · exact hl r hmem
        · exact hrows r hmem)
    · exact ihr hchk.2 (fun r hr' => by
        rcases List.mem_append.1 hr' with hmem | hmem
        · exact hr r hmem
        · exact hrows r hmem)

end Farkas

end TilingCanons
