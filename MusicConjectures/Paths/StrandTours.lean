module

public import MusicConjectures.Paths.Strands
public import Mathlib.Algebra.CharP.Two

/-!
# The tours of strands, told by functions

Strands that are cut and tied again (`Strands.lean`) give closed tours. `Tours π σ R` says what the
tours are: `R` is the set of the functions to `Bool` that take one value on each tour, and the two
ends of a strand are always on the same tour. So a small `R` means few tours, and there is one tour
when `R` has only constant functions.

* **`Tours.merge`**: an exchange between two tours joins them, and nothing else.
* `Tours.xor`: `R` is closed under differences.
* `tours_of_one`, `Tours.one`: one tour.
-/

@[expose] public section

namespace Strands

variable {A : Type*} {π : Equiv.Perm A} {σ : A × Bool → A × Bool} {a b : A} {R : Set (A → Bool)}

/-- `R` has the functions that take one value on each tour. -/
def Tours (π : Equiv.Perm A) (σ : A × Bool → A × Bool) (R : Set (A → Bool)) : Prop :=
  (∀ Z ∈ R, Inv π σ fun e => Z e.1) ∧ ∀ P, Inv π σ P → ∃ Z ∈ R, ∀ e, P e = Z e.1

theorem Tours.one (h : Tours π σ R) (c : ∀ Z ∈ R, ∀ x y, Z x = Z y) : One π σ := by
  intro P hP e e'
  obtain ⟨Z, hZ, h'⟩ := h.2 P hP
  rw [h', h']
  exact c Z hZ _ _

theorem tours_of_one [Nonempty A] (h : One π σ) : Tours π σ {Z | ∀ x y, Z x = Z y} := by
  obtain ⟨x⟩ := ‹Nonempty A›
  exact ⟨fun Z hZ => ⟨fun e => hZ _ _, fun e => hZ _ _⟩, fun P hP =>
    ⟨fun _ => P (x, false), fun _ _ => rfl, fun e => h P hP _ _⟩⟩

/-- The difference of two functions of `R` is in `R`. -/
theorem Tours.xor (h : Tours π σ R) {Z Z' : A → Bool} (hZ : Z ∈ R) (hZ' : Z' ∈ R) :
    (fun x => Z x ^^ Z' x) ∈ R := by
  have h1 := h.1 Z hZ
  have h2 := h.1 Z' hZ'
  obtain ⟨Y, hY, e⟩ := h.2 (fun e => Z e.1 ^^ Z' e.1)
    ⟨fun e => by have := h1.1 e; have := h2.1 e; simp_all,
      fun e => by have := h1.2 e; have := h2.2 e; simp_all⟩
  have : Y = fun x => Z x ^^ Z' x := funext fun x => (e (x, false)).symm
  exact this ▸ hY

variable [DecidableEq A]

/-- One of the two strands, when `Z` tells the two tours apart. -/
theorem flat_of_sep [Finite A] (hj : Joining σ) {Z : A → Bool} (hZ : Inv π σ fun e => Z e.1)
    (wa : Whole σ a) (wb : Whole σ b) (ne : Z a ≠ Z b) {P : A × Bool → Bool}
    (hP : Inv π (exch σ a b) P) : P (a, true) = P (a, false) := by
  have := Fintype.ofFinite A
  have hab : a ≠ b := fun h => ne (congrArg Z h)
  have hS : ∀ e ∈ ({a, b} : Finset A) ×ˢ (Finset.univ : Finset Bool),
      σ e ∈ ({a, b} : Finset A) ×ˢ (Finset.univ : Finset Bool) := by
    rintro ⟨x, β⟩ hx
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
      and_true] at hx ⊢
    rcases hx with rfl | rfl
    exacts [by simp [wa β], by simp [wb β]]
  have par := even_ends (tie_tie π) hj.inv
    (fun e => by rcases e with ⟨x, _ | _⟩ <;> simp [tie]) hj.ne _ hS
    (P := fun e => P e && (Z e.1 == Z a)) (fun e => by simp only [hP.1, hZ.1 e])
    (fun e he => by
      have he : e ∉ {e : A × Bool | e.1 = a ∨ e.1 = b} := by simpa using he
      simp only [hP.off he, hZ.2 e])
  rw [Finset.sum_product] at par
  simp only [Finset.sum_insert, Finset.mem_singleton, hab, not_false_eq_true, Finset.sum_singleton,
    Fintype.univ_bool, reduceCtorEq, beq_self_eq_true, Bool.and_true, beq_eq_false_iff_ne.2 ne.symm,
    Bool.and_false, Bool.false_eq_true, ite_false, add_zero] at par
  revert par
  generalize P (a, true) = x, P (a, false) = y
  revert x y
  decide

/-- **An exchange between two tours joins them.** -/
theorem Tours.merge [Finite A] (h : Tours π σ R) (hj : Joining σ) (wa : Whole σ a)
    (wb : Whole σ b) {Z : A → Bool} (hZ : Z ∈ R) (ne : Z a ≠ Z b) :
    Tours π (exch σ a b) {Y ∈ R | Y a = Y b} := by
  have hab : a ≠ b := fun h => ne (congrArg Z h)
  refine ⟨fun Y hY => ⟨(h.1 Y hY.1).1, ?_⟩, fun P hP => ?_⟩
  · rintro ⟨x, β⟩
    by_cases h1 : x = a
    · subst h1; rw [exch_left]; exact hY.2.symm
    by_cases h2 : x = b
    · subst h2; rw [exch_right hab]; exact hY.2
    rw [exch_of_ne (e := (x, β)) h1 h2]
    exact (h.1 Y hY.1).2 _
  · have f1 := flat_of_sep hj (h.1 Z hZ) wa wb ne hP
    have f2 := flat_of_sep hj (h.1 Z hZ) wb wa ne.symm (P := P) (by
      have e : exch σ b a = exch σ a b := by
        funext e
        by_cases h1 : e.1 = a
        · simp [exch, h1, hab]
        · simp [exch, h1]
      rwa [e])
    obtain ⟨Y, hY, e⟩ := h.2 P (hP.of_ends wa wb f1 f2)
    refine ⟨Y, ⟨hY, ?_⟩, e⟩
    have := hP.2 (a, false)
    rw [exch_left, e, e] at this
    exact this.symm

end Strands
