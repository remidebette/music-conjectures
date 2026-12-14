module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The transfer-matrix method: counts read off a matrix power follow a linear recurrence

**Theorem** (`Matrix.isSolution_dotProduct_pow_mulVec`). Let `M` be a square matrix over a
commutative ring, indexed by a finite type `ι`, and `a b : ι → R`. The sequence
`n ↦ a ⬝ᵥ (M ^ n *ᵥ b)` is a solution of the linear recurrence of order `card ι` read off the
characteristic polynomial of `M` (`Matrix.charpolyRecurrence`): if
`M.charpoly = X ^ d + c (d - 1) X ^ (d - 1) + ... + c 0`, then
`u (n + d) = - c (d - 1) u (n + d - 1) - ... - c 0 u n`. This is Cayley–Hamilton
(`Matrix.aeval_self_charpoly`) multiplied by `M ^ n`; its characteristic polynomial, in the sense
of Mathlib's `LinearRecurrence.charPoly`, is `M.charpoly` (`Matrix.charPoly_charpolyRecurrence`).

**Theorem** (`DFA.isSolution_card_accepts`). For a deterministic automaton `A` with finitely
many states over a finite alphabet, the number of words of length `n` it accepts is
`e_start ⬝ᵥ (T ^ n *ᵥ 1_accept)`, with `T s t` the number of letters that move `s` to `t`
(`DFA.transferMatrix`, `DFA.card_accepts_eq`); so it follows a linear recurrence, with integer
coefficients, of order the number of states.

Sources (the transfer-matrix method for counting structures on strips):
- R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §4.7 "The transfer-matrix method" (the general method; page numbers to be added).
- P. Raff, "Spanning trees in grid graphs", arXiv:0809.2551 (2008), Thm 6.1 and Cor 6.2, p. 10:
  counts given by a transfer matrix follow the linear recurrence of its characteristic
  polynomial.
- M. Golin, Y. C. Leung, Y. Wang, X. Yong, "Counting structures in grid graphs, cylinders and
  tori using transfer matrices", ANALCO 2005, Thm 1.1, p. 2.

Where the Lean differs: the sources state the recurrence for the entries or the trace of `T ^ n`;
here it is for any `a ⬝ᵥ (M ^ n *ᵥ b)`, over any commutative ring, and the automaton case is
stated with Mathlib's `DFA`, words of length `n` being `Fin n → α` read by `List.ofFn`.

Searched: Mathlib has `LinearRecurrence` (`Mathlib/Algebra/LinearRecurrence.lean`), Cayley–Hamilton
and `DFA`, but no link from matrix powers or automata to linear recurrences; Tau Ceti
(`TauCeti/Algebra/LinearRecurrence/`, `TauCeti/Computability/`) has closed forms of solutions and
automatic sequences, not this.
-/

@[expose] public section

open Polynomial Finset Matrix

namespace Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- The linear recurrence of order `card ι` given by the characteristic polynomial of `M`:
its coefficients are minus the lower coefficients of `M.charpoly`. -/
noncomputable def charpolyRecurrence (M : Matrix ι ι R) : LinearRecurrence R :=
  ⟨Fintype.card ι, fun i => -M.charpoly.coeff i⟩

@[simp]
theorem charpolyRecurrence_order (M : Matrix ι ι R) :
    M.charpolyRecurrence.order = Fintype.card ι := rfl

/-- Cayley–Hamilton written as a recurrence on the powers of `M`. -/
theorem pow_card_eq_sum (M : Matrix ι ι R) [Nontrivial R] :
    M ^ Fintype.card ι = ∑ i ∈ range (Fintype.card ι), (-M.charpoly.coeff i) • M ^ i := by
  have h := M.aeval_self_charpoly
  rw [aeval_eq_sum_range, charpoly_natDegree_eq_dim, sum_range_succ] at h
  have hc : M.charpoly.coeff (Fintype.card ι) = 1 := by
    have := M.charpoly_monic.coeff_natDegree
    rwa [charpoly_natDegree_eq_dim] at this
  rw [hc, one_smul] at h
  simp only [neg_smul, sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_right h

/-- **The transfer-matrix recurrence.** `n ↦ a ⬝ᵥ (M ^ n *ᵥ b)` follows the linear recurrence
of the characteristic polynomial of `M`. -/
theorem isSolution_dotProduct_pow_mulVec (M : Matrix ι ι R) (a b : ι → R) :
    M.charpolyRecurrence.IsSolution fun n => a ⬝ᵥ (M ^ n *ᵥ b) := by
  intro n
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  -- the linear form `N ↦ a ⬝ᵥ (M ^ n * N *ᵥ b)`
  let f : Matrix ι ι R →ₗ[R] R :=
    { toFun := fun N => a ⬝ᵥ ((M ^ n * N) *ᵥ b)
      map_add' := fun x y => by simp [Matrix.mul_add, Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c x => by simp [Matrix.smul_mulVec, dotProduct_smul] }
  have h := congrArg f M.pow_card_eq_sum
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  simp only [f, LinearMap.coe_mk, AddHom.coe_mk, ← pow_add] at h
  show a ⬝ᵥ (M ^ (n + Fintype.card ι) *ᵥ b) =
    ∑ i : Fin (Fintype.card ι), -M.charpoly.coeff i * (a ⬝ᵥ (M ^ (n + i) *ᵥ b))
  rw [h, Finset.sum_range]

/-- The characteristic polynomial of `M.charpolyRecurrence`, in the sense of Mathlib's
`LinearRecurrence.charPoly`, is `M.charpoly`. -/
theorem charPoly_charpolyRecurrence (M : Matrix ι ι R) [Nontrivial R] :
    M.charpolyRecurrence.charPoly = M.charpoly := by
  rw [M.charpoly_monic.as_sum, charpoly_natDegree_eq_dim, LinearRecurrence.charPoly,
    Finset.sum_range]
  simp only [charpolyRecurrence, ← C_mul_X_pow_eq_monomial, C_1, one_mul, C_neg, neg_mul,
    sum_neg_distrib, sub_neg_eq_add]
  rfl

end Matrix

namespace DFA

variable {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq σ] (A : DFA α σ)

/-- The transfer matrix of an automaton: `T s t` is the number of letters that move `s` to
`t`. -/
def transferMatrix : Matrix σ σ ℤ :=
  fun s t => ((univ.filter fun x => A.step s x = t).card : ℤ)

variable [DecidablePred (· ∈ A.accept)]

/-- The indicator of the accepting states. -/
def acceptVec : σ → ℤ := fun t => if t ∈ A.accept then 1 else 0

/-- The number of words of length `n` read from `s` into an accepting state. -/
def countFrom (n : ℕ) (s : σ) : ℕ :=
  (univ.filter fun w : Fin n → α => A.evalFrom s (List.ofFn w) ∈ A.accept).card

omit [Fintype σ] [DecidableEq σ] in
theorem countFrom_zero (s : σ) : (A.countFrom 0 s : ℤ) = A.acceptVec s := by
  by_cases hs : s ∈ A.accept <;> simp [countFrom, acceptVec, hs, filter_true_of_mem,
    filter_false_of_mem]

omit [Fintype σ] [DecidableEq σ] in
theorem countFrom_succ (n : ℕ) (s : σ) :
    A.countFrom (n + 1) s = ∑ x, A.countFrom n (A.step s x) := by
  simp only [countFrom, card_filter]
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun w _ => ?_
  simp [Fin.consEquiv, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, evalFrom_cons]

/-- One step of the count is one multiplication by the transfer matrix. -/
theorem countFrom_succ_eq_mulVec (n : ℕ) (s : σ) :
    (A.countFrom (n + 1) s : ℤ) = (A.transferMatrix *ᵥ fun t => (A.countFrom n t : ℤ)) s := by
  rw [countFrom_succ, Nat.cast_sum]
  simp only [Matrix.mulVec, dotProduct, transferMatrix]
  rw [← sum_fiberwise univ (A.step s) (fun x => (A.countFrom n (A.step s x) : ℤ))]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul]

theorem countFrom_eq (n : ℕ) (s : σ) :
    (A.countFrom n s : ℤ) = (A.transferMatrix ^ n *ᵥ A.acceptVec) s := by
  induction n generalizing s with
  | zero => simp [countFrom_zero]
  | succ n ih =>
    rw [countFrom_succ_eq_mulVec, pow_succ', ← Matrix.mulVec_mulVec]
    congr 1
    exact funext ih

/-- **The words of length `n` accepted by an automaton** number
`e_start ⬝ᵥ (T ^ n *ᵥ 1_accept)`. -/
theorem card_accepts_eq (n : ℕ) :
    ((univ.filter fun w : Fin n → α => A.eval (List.ofFn w) ∈ A.accept).card : ℤ) =
      Pi.single A.start 1 ⬝ᵥ (A.transferMatrix ^ n *ᵥ A.acceptVec) := by
  rw [single_dotProduct, one_mul, ← countFrom_eq]
  rfl

/-- **The count of accepted words follows a linear recurrence** of order the number of states,
that of the characteristic polynomial of the transfer matrix. -/
theorem isSolution_card_accepts :
    A.transferMatrix.charpolyRecurrence.IsSolution
      fun n => ((univ.filter fun w : Fin n → α => A.eval (List.ofFn w) ∈ A.accept).card : ℤ) := by
  simp only [card_accepts_eq]
  exact Matrix.isSolution_dotProduct_pow_mulVec _ _ _

end DFA
