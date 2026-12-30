module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.Tactic.LinearCombination

/-!
# Averages over all Hamiltonian paths of a complete graph

Take all the Hamiltonian paths from `i` to `j` of the complete graph on `ℤ/q`, `q` odd. The edges
fall into the classes `{a, a ± s}`, one for each `s ≠ 0` up to sign.

**Theorem** (`sum_hamiltonian_walks_class`). Over the `(q - 2)!` Hamiltonian paths from `i` to `j`
(`card_hamiltonian_walks`), each class is used `2 (q - 2)!` times in all: exactly twice a path on
average, whatever the class and the two ends.

The proof counts orderings. Over all orderings of `m + 1` objects, a given pair of places holds each
ordered pair of different objects equally often (`sum_orderings_pair`), because permutations carry
any two places to any two others (Mathlib's `Equiv.Perm.isMultiplyPretransitive`). So the sum of the
weights of all orderings is a sum over pairs of objects (`sum_orderings`, `sum_blocks`), and for a
weight that is an even function `f` of the difference in a finite abelian group it depends only on
the sum of `f` (`sum_compl_sub`):

* `sum_through`: one pass from `i` to `j` through all the points weighs `∑ f` on average;
* `sum_throughTwice`: two passes, from `i₁` to `j₁` and from `i₂` to `j₂`, that share the
  other points in every way weigh `((q - 4) ∑ f + f (j₁ - i₁) + f (j₂ - i₂)) / (q - 3)` on average.
  With `f` the indicator of `± s`, `∑ f = 2`: the average use of a class is
  `(g + 2 q - 8) / (q - 3)`, `g` the number of passes whose two ends differ by `± s`.

Used for the fair traversals of the groups of order `p q` when the generators outside the normal
subgroup are all the classes of one line (`notes/problems/gillibert-fair-traversal.md`, "One line
outside N").

Ours (no source): the statements and the proofs.
-/

@[expose] public section

namespace PathAverage

open Finset

/-! ### The weight of a list -/

section PathSum

variable {V V' : Type*} (W : V → V → ℚ)

/-- The sum of `W` over the pairs of consecutive entries of a list. -/
def pathSum (l : List V) : ℚ := (List.zipWith W l l.tail).sum

@[simp] theorem pathSum_nil : pathSum W [] = 0 := rfl

@[simp] theorem pathSum_singleton (a : V) : pathSum W [a] = 0 := rfl

@[simp] theorem pathSum_cons_cons (a b : V) (l : List V) :
    pathSum W (a :: b :: l) = W a b + pathSum W (b :: l) := by simp [pathSum]

/-- Cutting a list at one of its entries. -/
theorem pathSum_append (l₁ l₂ : List V) (a : V) :
    pathSum W (l₁ ++ a :: l₂) = pathSum W (l₁ ++ [a]) + pathSum W (a :: l₂) := by
  induction l₁ with
  | nil => simp
  | cons b l₁ ih =>
    cases l₁ with
    | nil => simp
    | cons c l₁ => simp only [List.cons_append, pathSum_cons_cons] at ih ⊢; rw [ih, add_assoc]

theorem pathSum_map (g : V' → V) (l : List V') :
    pathSum W (l.map g) = pathSum (fun a b => W (g a) (g b)) l := by
  rw [pathSum, pathSum, ← List.map_tail, List.zipWith_map]

theorem pathSum_ofFn {m : ℕ} (f : Fin (m + 1) → V) :
    pathSum W (List.ofFn f) = ∑ k : Fin m, W (f k.castSucc) (f k.succ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := ih fun k => f k.succ
    rw [List.ofFn_succ] at this
    rw [List.ofFn_succ, List.ofFn_succ, pathSum_cons_cons, this, Fin.sum_univ_succ]
    rfl

end PathSum

/-! ### Sums over all orderings -/

section Orderings

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem card_orderings {n : ℕ} (hα : Fintype.card α = n) :
    Fintype.card (Fin n ≃ α) = n.factorial := by
  rw [Fintype.card_equiv (Fintype.equivFinOfCardEq hα).symm, Fintype.card_fin]

/-- Over all orderings of `m + 1` objects, each object is `m!` times at a given place. -/
theorem sum_orderings_apply {m : ℕ} (hα : Fintype.card α = m + 1) (g : α → ℚ) (k : Fin (m + 1)) :
    ∑ e : Fin (m + 1) ≃ α, g (e k) = m.factorial * ∑ a, g a := by
  have h1 : ∀ l, ∑ e : Fin (m + 1) ≃ α, g (e l) = ∑ e : Fin (m + 1) ≃ α, g (e k) := fun l =>
    Fintype.sum_equiv ((Equiv.swap k l).equivCongr (Equiv.refl α)) _ _ fun e => by simp
  have h2 : ∑ l, ∑ e : Fin (m + 1) ≃ α, g (e l) = (m + 1).factorial * ∑ a, g a := by
    rw [sum_comm]
    simp only [Equiv.sum_comp _ g, sum_const, card_univ, card_orderings hα, nsmul_eq_mul]
  simp only [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_succ] at h2
  have h3 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast at h2 h3
  exact mul_left_cancel₀ h3 (by rw [h2]; ring)

/-- Over all orderings of `m + 2` objects, each pair of different objects is `m!` times at two
given places. -/
theorem sum_orderings_pair {m : ℕ} (hα : Fintype.card α = m + 2) (W : α → α → ℚ)
    {k l : Fin (m + 2)} (hkl : k ≠ l) :
    ∑ e : Fin (m + 2) ≃ α, W (e k) (e l) =
      m.factorial * ∑ x ∈ (univ : Finset α).offDiag, W x.1 x.2 := by
  have h1 : ∀ x ∈ (univ : Finset (Fin (m + 2))).offDiag,
      ∑ e : Fin (m + 2) ≃ α, W (e x.1) (e x.2) = ∑ e : Fin (m + 2) ≃ α, W (e k) (e l) := by
    intro x hx
    obtain ⟨τ, h1, h2⟩ := MulAction.is_two_pretransitive_iff.1
      (Equiv.Perm.isMultiplyPretransitive (Fin (m + 2)) 2) (mem_offDiag.1 hx).2.2 hkl
    refine Fintype.sum_equiv (Equiv.equivCongr τ (Equiv.refl α)) _ _ fun e => ?_
    rw [Equiv.Perm.smul_def] at h1 h2
    simp [← h1, ← h2]
  have h2 : ∑ x ∈ (univ : Finset (Fin (m + 2))).offDiag, ∑ e : Fin (m + 2) ≃ α, W (e x.1) (e x.2) =
      (m + 2).factorial * ∑ x ∈ (univ : Finset α).offDiag, W x.1 x.2 := by
    rw [sum_comm]
    have : ∀ e : Fin (m + 2) ≃ α, ∑ x ∈ (univ : Finset (Fin (m + 2))).offDiag, W (e x.1) (e x.2) =
        ∑ x ∈ (univ : Finset α).offDiag, W x.1 x.2 := fun e =>
      sum_equiv (e.prodCongr e) (by simp [mem_offDiag]) (by simp)
    simp only [this, sum_const, card_univ, card_orderings hα, nsmul_eq_mul]
  rw [sum_congr rfl h1, sum_const, offDiag_card, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.factorial_succ, Nat.factorial_succ] at h2
  have h3 : (((m + 2) * (m + 2) - (m + 2) : ℕ) : ℚ) = (m + 2) * (m + 1) := by
    rw [show (m + 2) * (m + 2) - (m + 2) = (m + 2) * (m + 1) by
      rw [Nat.sub_eq_iff_eq_add (Nat.le_mul_self _)]; ring]
    push_cast; ring
  rw [h3] at h2
  have h4 : ((m + 2 : ℚ) * (m + 1)) ≠ 0 := by positivity
  push_cast at h2
  exact mul_left_cancel₀ h4 (by rw [h2]; ring)

/-- **The sum over all orderings.** Give an ordering of `m + 1` objects the weight `u` of its first
object, `v` of its last one and `W` of each pair of consecutive ones. The sum over all
`(m + 1)!` orderings is `m!` times the sum of `u`, of `v`, and of `W` over the ordered pairs. -/
theorem sum_orderings {m : ℕ} (hα : Fintype.card α = m + 1) (u v : α → ℚ) (W : α → α → ℚ) :
    ∑ e : Fin (m + 1) ≃ α, (u (e 0) + pathSum W (List.ofFn e) + v (e (Fin.last m))) =
      m.factorial * (∑ a, u a + ∑ a, v a + ∑ x ∈ (univ : Finset α).offDiag, W x.1 x.2) := by
  have h : ∑ e : Fin (m + 1) ≃ α, pathSum W (List.ofFn e) =
      m.factorial * ∑ x ∈ (univ : Finset α).offDiag, W x.1 x.2 := by
    simp only [pathSum_ofFn]
    rw [sum_comm]
    cases m with
    | zero =>
      have : (univ : Finset α).offDiag = ∅ := by
        rw [← card_eq_zero, offDiag_card, card_univ, hα]
      simp [this]
    | succ m =>
      rw [sum_congr rfl fun k _ => sum_orderings_pair hα W (Fin.castSucc_lt_succ).ne, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_succ]
      push_cast; ring
  rw [sum_add_distrib, sum_add_distrib, h, sum_orderings_apply hα, sum_orderings_apply hα]
  ring

/-- Lists made of blocks: `g b` is the block of the object `b`, read from `first b` to `last b`,
of weight `inner b`. -/
theorem pathSum_blocks {V B : Type*} (W : V → V → ℚ) (g : B → List V) (first last : B → V)
    (inner : B → ℚ) (hg : ∀ x b l, pathSum W (x :: (g b ++ l)) =
      W x (first b) + inner b + pathSum W (last b :: l)) (y : V) (l : List B) :
    ∀ (x : V) (b : B), pathSum W (x :: ((b :: l).flatMap g ++ [y])) =
      W x (first b) + pathSum (fun a b => W (last a) (first b)) (b :: l) +
        W (last ((b :: l).getLast (List.cons_ne_nil b l))) y + ((b :: l).map inner).sum := by
  induction l with
  | nil => intro x b; simp [hg]; ring
  | cons c l ih =>
    intro x b
    rw [List.flatMap_cons, List.append_assoc, hg, ih, pathSum_cons_cons,
      List.getLast_cons (List.cons_ne_nil c l), List.map_cons (l := c :: l), List.sum_cons]
    ring

/-- **The sum over all orderings of `m + 1` blocks** between a first point `x` and a last one `y`. -/
theorem sum_blocks {V : Type*} {m : ℕ} (hα : Fintype.card α = m + 1) (W : V → V → ℚ)
    (g : α → List V) (first last : α → V) (inner : α → ℚ)
    (hg : ∀ x b l, pathSum W (x :: (g b ++ l)) =
      W x (first b) + inner b + pathSum W (last b :: l)) (x y : V) :
    ∑ e : Fin (m + 1) ≃ α, pathSum W (x :: ((List.ofFn e).flatMap g ++ [y])) =
      m.factorial * (∑ a, W x (first a) + ∑ a, W (last a) y +
        ∑ z ∈ (univ : Finset α).offDiag, W (last z.1) (first z.2)) +
          (m + 1).factorial * ∑ a, inner a := by
  rw [← sum_orderings hα (fun a => W x (first a)) (fun a => W (last a) y)
    (fun a b => W (last a) (first b)), ← card_orderings hα, ← card_univ, ← nsmul_eq_mul, ← sum_const,
    ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have h := pathSum_blocks W g first last inner hg y (List.ofFn fun k => e (Fin.succ k)) x (e 0)
  have h1 : e 0 :: List.ofFn (fun k => e (Fin.succ k)) = List.ofFn e := (List.ofFn_succ (f := e)).symm
  simp only [h1, List.getLast_ofFn_succ] at h
  rw [h, List.map_ofFn, List.sum_ofFn, ← Equiv.sum_comp e inner]
  rfl

end Orderings

/-! ### Paths of the complete graph on a finite abelian group -/

section Group

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

omit [AddCommGroup A] in
theorem offDiag_univ_eq_filter : (univ : Finset A).offDiag = univ.filter fun z => z.1 ≠ z.2 := by
  ext; simp

/-- An even function `f` of the difference, summed over the ordered pairs of points off `E` and over
the pairs of a point of `E` and a point off it: each point off `E` meets every difference once. -/
theorem sum_compl_sub {f : A → ℚ} (hf : ∀ x, f (-x) = f x) (h0 : f 0 = 0) (E : Finset A) :
    ∑ e ∈ E, ∑ a : {a // a ∉ E}, f (a - e) +
      ∑ x ∈ (univ : Finset {a // a ∉ E}).offDiag, f ((x.2 : A) - x.1) =
        ((Fintype.card A - E.card : ℕ) : ℚ) * ∑ x, f x := by
  have h1 : ∑ x ∈ (univ : Finset {a // a ∉ E}).offDiag, f ((x.2 : A) - x.1) =
      ∑ a : {a // a ∉ E}, ∑ b : {a // a ∉ E}, f (b - a) := by
    rw [← Fintype.sum_prod_type' (fun a b : {a // a ∉ E} => f (b - a))]
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    have : x.1 = x.2 := by simpa [mem_offDiag] using hx
    rw [this, sub_self, h0]
  have h2 : ∀ a : {a // a ∉ E}, ∑ e ∈ E, f (a - e) + ∑ b : {a // a ∉ E}, f (b - a) = ∑ x, f x := by
    intro a
    rw [sum_congr rfl fun e _ => (by rw [← hf, neg_sub] : f (a - e) = f (e - a)),
      ← Finset.sum_subtype (p := (· ∉ E)) Eᶜ (fun _ => mem_compl) fun b => f (b - a),
      sum_add_sum_compl E fun b => f (b - a)]
    exact (Equiv.subRight (a : A)).sum_comp f
  rw [sum_comm, h1, ← sum_add_distrib, sum_congr rfl fun a _ => h2 a, sum_const, card_univ,
    nsmul_eq_mul, Fintype.card_subtype_compl, Fintype.card_coe]

/-- The list that goes from `i` through an ordering of the points off `E` to `j`. -/
def through {E : Finset A} {n : ℕ} (i j : A) (e : Fin n ≃ {a // a ∉ E}) : List A :=
  i :: ((List.ofFn e).flatMap (fun a : {a // a ∉ E} => [(a : A)]) ++ [j])

/-- **The average over all Hamiltonian paths from `i` to `j`** of the complete graph on a finite
abelian group with `m + 3` elements: for an even weight `f` of the difference along an edge, it is
the sum of `f` over the group. -/
theorem sum_through {m : ℕ} (hA : Fintype.card A = m + 3) {f : A → ℚ} (hf : ∀ x, f (-x) = f x)
    (h0 : f 0 = 0) {i j : A} (hij : i ≠ j) :
    ∑ e : Fin (m + 1) ≃ {a // a ∉ ({i, j} : Finset A)}, pathSum (fun a b => f (b - a))
      (through i j e) = (m + 1).factorial * ∑ x, f x := by
  have hc : Fintype.card {a // a ∉ ({i, j} : Finset A)} = m + 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, card_pair hij, hA]; rfl
  have h := sum_compl_sub hf h0 {i, j}
  rw [sum_pair hij, card_pair hij, hA] at h
  simp only [through]
  rw [sum_blocks hc _ _ (fun a => (a : A)) (fun a => (a : A)) (fun _ => 0) (by simp),
    Nat.factorial_succ]
  simp only [fun a : A => (by rw [← hf, neg_sub] : f (j - a) = f (a - j)), sum_const_zero]
  push_cast at h ⊢
  rw [h]; ring

/-- The list that goes from `i₁` to `j₁`, then from `i₂` to `j₂`, and shares the other points among
these two passes: an ordering of these points and of one mark, `none`, for the step from `j₁` to
`i₂`. -/
def throughTwice {E : Finset A} {n : ℕ} (i₁ j₁ i₂ j₂ : A) (e : Fin n ≃ Option {a // a ∉ E}) :
    List A :=
  i₁ :: ((List.ofFn e).flatMap (fun b : Option {a // a ∉ E} => b.elim [j₁, i₂] fun a => [(a : A)]) ++ [j₂])

/-- **The average over all ways to pass twice**, from `i₁` to `j₁` and from `i₂` to `j₂`, through
the points of a finite abelian group with `m + 4` elements: with `Y` the sum of the even weight `f`
over the group, it is `(m Y + f (j₁ - i₁) + f (j₂ - i₂)) / (m + 1)`, plus the step from `j₁` to
`i₂` that joins the two passes. -/
theorem sum_throughTwice {m : ℕ} (hA : Fintype.card A = m + 4) {f : A → ℚ}
    (hf : ∀ x, f (-x) = f x) (h0 : f 0 = 0) {i₁ j₁ i₂ j₂ : A}
    (hE : ({i₁, j₁, i₂, j₂} : Finset A).card = 4) :
    ∑ e : Fin (m + 1) ≃ Option {a // a ∉ ({i₁, j₁, i₂, j₂} : Finset A)},
      pathSum (fun a b => f (b - a)) (throughTwice i₁ j₁ i₂ j₂ e) =
        m.factorial * (m * ∑ x, f x + f (j₁ - i₁) + f (j₂ - i₂)) +
          (m + 1).factorial * f (i₂ - j₁) := by
  have hc : Fintype.card (Option {a // a ∉ ({i₁, j₁, i₂, j₂} : Finset A)}) = m + 1 := by
    rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe, hE, hA]; rfl
  have h := sum_compl_sub hf h0 {i₁, j₁, i₂, j₂}
  have hsum : ∀ g : A → ℚ, ∑ e ∈ ({i₁, j₁, i₂, j₂} : Finset A), g e = g i₁ + g j₁ + g i₂ + g j₂ := by
    intro g
    have h1 : i₁ ∉ ({j₁, i₂, j₂} : Finset A) := fun h1 => by
      rw [insert_eq_of_mem h1] at hE; have := card_le_three (a := j₁) (b := i₂) (c := j₂); omega
    rw [card_insert_of_notMem h1] at hE
    have h2 : j₁ ∉ ({i₂, j₂} : Finset A) := fun h2 => by
      rw [insert_eq_of_mem h2] at hE; have := card_le_two (a := i₂) (b := j₂); omega
    rw [card_insert_of_notMem h2] at hE
    have h3 : i₂ ≠ j₂ := by rintro rfl; simp at hE
    rw [sum_insert h1, sum_insert h2, sum_pair h3]; ring
  rw [hsum, hE, hA] at h
  simp only [throughTwice]
  rw [sum_blocks hc _ _ (fun b => b.elim j₁ (↑)) (fun b => b.elim i₂ (↑))
    (fun b => b.elim (f (i₂ - j₁)) fun _ => 0) (by rintro x (_ | b) l <;> simp [add_assoc])]
  have hoff : ∑ z ∈ (univ : Finset (Option {a // a ∉ ({i₁, j₁, i₂, j₂} : Finset A)})).offDiag,
      f (z.2.elim j₁ (↑) - z.1.elim i₂ (↑)) =
      ∑ z ∈ (univ : Finset {a // a ∉ ({i₁, j₁, i₂, j₂} : Finset A)}).offDiag, f ((z.2 : A) - z.1) +
        ∑ a : {a // a ∉ ({i₁, j₁, i₂, j₂} : Finset A)}, f (j₁ - a) +
        ∑ a : {a // a ∉ ({i₁, j₁, i₂, j₂} : Finset A)}, f (a - i₂) := by
    simp only [offDiag_univ_eq_filter, sum_filter, Fintype.sum_prod_type, Fintype.sum_option]
    simp [sum_add_distrib]
    ring
  rw [hoff]
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, sum_const_zero,
    fun a : A => (by rw [← hf, neg_sub] : f (j₁ - a) = f (a - j₁)),
    fun a : A => (by rw [← hf, neg_sub] : f (j₂ - a) = f (a - j₂))]
  rw [show ((m + 4 - 4 : ℕ) : ℚ) = m by simp] at h
  rw [← h]
  ring

end Group

/-! ### In terms of the Hamiltonian walks of the complete graph -/

section Walks

open SimpleGraph

theorem pathSum_support {V : Type*} {G : SimpleGraph V} (W : V → V → ℚ) {u v : V}
    (w : G.Walk u v) : pathSum W w.support = (w.darts.map fun d => W d.fst d.snd).sum := by
  induction w with
  | nil => simp
  | cons h p ih => cases p <;> simp_all

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] {i j : A}

omit [AddCommGroup A] [Fintype A] [DecidableEq A] in
theorem through_eq {E : Finset A} {n : ℕ} (e : Fin n ≃ {a // a ∉ E}) :
    through i j e = i :: ((List.ofFn e).map Subtype.val ++ [j]) := by
  rw [through]; congr 2; exact List.flatMap_pure_eq_map (fun a : {a // a ∉ E} => (a : A)) _

omit [AddCommGroup A] [Fintype A] in
theorem through_spec {n : ℕ} (hij : i ≠ j) (e : Fin n ≃ {a // a ∉ ({i, j} : Finset A)}) :
    (through i j e).Nodup ∧ ∀ a, a ∈ through i j e := by
  have h : ∀ a, a ∈ (List.ofFn e).map Subtype.val ↔ a ≠ i ∧ a ≠ j := by
    intro a
    simp only [List.mem_map, List.mem_ofFn]
    constructor
    · rintro ⟨b, -, rfl⟩; simpa using b.2
    · intro ha; exact ⟨⟨a, by simpa using ha⟩, ⟨e.symm _, e.apply_symm_apply _⟩, rfl⟩
  rw [through_eq]
  constructor
  · rw [List.nodup_cons, List.mem_append, List.mem_singleton, List.nodup_append]
    refine ⟨fun h1 => h1.elim (fun h1 => ((h i).1 h1).1 rfl) hij,
      (List.nodup_ofFn.2 e.injective).map Subtype.val_injective, List.nodup_singleton _, ?_⟩
    rintro a ha b hb rfl
    exact ((h a).1 ha).2 (List.mem_singleton.1 hb)
  · intro a
    rw [List.mem_cons, List.mem_append, h, List.mem_singleton]
    tauto

omit [AddCommGroup A] in
/-- The orderings of the points other than `i` and `j` are the Hamiltonian walks from `i` to `j`
of the complete graph. -/
theorem exists_bijective_walk {n : ℕ} (hA : Fintype.card A = n + 2) (hij : i ≠ j) :
    ∃ Φ : (Fin n ≃ {a // a ∉ ({i, j} : Finset A)}) →
      {w : (completeGraph A).Walk i j // w.IsHamiltonian},
      Φ.Bijective ∧ ∀ e, (Φ e).1.support = through i j e := by
  have hex : ∀ e : Fin n ≃ {a // a ∉ ({i, j} : Finset A)},
      ∃ w : (completeGraph A).Walk i j, w.support = through i j e := fun e => by
    have hch : (through i j e).IsChain (completeGraph A).Adj :=
      (through_spec hij e).1.isChain.imp fun _ _ h => h
    refine ⟨(Walk.ofSupport (through i j e) (by simp [through]) hch).copy (by simp [through])
      (by simp [through]), ?_⟩
    rw [Walk.support_copy, Walk.support_ofSupport]
  choose w hw using hex
  refine ⟨fun e => ⟨w e, fun a => ?_⟩, ⟨fun e e' h => ?_, fun x => ?_⟩, hw⟩
  · rw [hw]
    exact List.count_eq_one_of_mem (through_spec hij e).1 ((through_spec hij e).2 a)
  · have h1 := congrArg (fun x => x.1.support) h
    simp only [hw, through_eq, List.cons.injEq, true_and, List.append_cancel_right_eq] at h1
    exact Equiv.coe_fn_injective
      (List.ofFn_injective (List.map_injective_iff.2 Subtype.val_injective h1))
  · obtain ⟨x, hx⟩ := x
    -- the points between the two ends
    obtain ⟨l, hl⟩ : ∃ l, x.support = i :: (l ++ [j]) := by
      cases x with
      | nil => exact absurd rfl hij
      | cons h p =>
        have h1 := List.dropLast_append_getLast p.support_ne_nil
        rw [Walk.getLast_support] at h1
        exact ⟨p.support.dropLast, by rw [Walk.support_cons, h1]⟩
    have hnd : (i :: (l ++ [j])).Nodup := hl ▸ hx.isPath.support_nodup
    have hmem : ∀ a, a ∈ i :: (l ++ [j]) := fun a => hl ▸ hx.mem_support a
    have hlen : l.length = n := by
      have := hx.length_support
      rw [hl, hA] at this; simpa using this
    have hl' : ∀ a ∈ l, a ∉ ({i, j} : Finset A) := by
      intro a ha h
      rw [List.nodup_cons, List.nodup_append] at hnd
      rcases mem_insert.1 h with rfl | h
      · exact hnd.1 (List.mem_append_left _ ha)
      · exact hnd.2.2.2 a ha j (List.mem_singleton_self j) (mem_singleton.1 h)
    subst hlen
    let g : Fin l.length → {a // a ∉ ({i, j} : Finset A)} := fun k => ⟨l.get k, hl' _ (l.get_mem k)⟩
    have hg : g.Bijective := by
      constructor
      · intro a b hab
        exact (List.nodup_iff_injective_get.1 (List.nodup_append.1 (List.nodup_cons.1 hnd).2).1)
          (congrArg Subtype.val hab)
      · rintro ⟨a, ha⟩
        have h1 := hmem a
        simp only [mem_insert, mem_singleton, not_or] at ha
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, ha, false_or] at h1
        obtain ⟨k, hk⟩ := List.get_of_mem h1
        exact ⟨k, Subtype.ext hk⟩
    refine ⟨Equiv.ofBijective g hg, Subtype.ext (Walk.ext_support ?_)⟩
    rw [hw, through_eq, hl, List.map_ofFn]
    congr 2
    exact List.ofFn_get l

omit [AddCommGroup A] in
/-- The complete graph on `n + 2` points has `n!` Hamiltonian paths from `i` to `j ≠ i`. -/
theorem card_hamiltonian_walks {n : ℕ} (hA : Fintype.card A = n + 2) (hij : i ≠ j)
    [Fintype {w : (completeGraph A).Walk i j // w.IsHamiltonian}] :
    Fintype.card {w : (completeGraph A).Walk i j // w.IsHamiltonian} = n.factorial := by
  obtain ⟨Φ, hΦ, -⟩ := exists_bijective_walk hA hij
  rw [← Fintype.card_of_bijective hΦ, card_orderings]
  rw [Fintype.card_subtype_compl, Fintype.card_coe, card_pair hij, hA]; rfl

/-- **The classes of the complete graph on `ℤ/q` balance themselves.** Let `q ≥ 3` be odd,
`i ≠ j` and `s ≠ 0` in `ℤ/q`. Over all the `(q - 2)!` Hamiltonian paths from `i` to `j` of the
complete graph (`card_hamiltonian_walks`), the edges whose ends differ by `± s` are used
`2 (q - 2)!` times in all: twice a path on average, whatever `s` and the two ends. -/
theorem sum_hamiltonian_walks_class {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) {i j s : ZMod q}
    (hij : i ≠ j) (hs : s ≠ 0)
    [Fintype {w : (completeGraph (ZMod q)).Walk i j // w.IsHamiltonian}] :
    ∑ w : {w : (completeGraph (ZMod q)).Walk i j // w.IsHamiltonian},
      (w.1.darts.countP fun d => d.snd - d.fst = s ∨ d.snd - d.fst = -s) =
        2 * (q - 2).factorial := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 3 := ⟨q - 3, by omega⟩
  have hA : Fintype.card (ZMod (m + 3)) = m + 3 := ZMod.card _
  let f : ZMod (m + 3) → ℚ := fun x => if x = s ∨ x = -s then 1 else 0
  obtain ⟨Φ, hΦ, hsup⟩ := exists_bijective_walk (n := m + 1) hA hij
  have h := sum_through hA (f := f) (fun x => by simp only [f, neg_eq_iff_eq_neg, neg_neg, or_comm])
    (by simp [f, hs, eq_comm]) hij
  have hs2 : s ≠ -s := fun h1 => hs (by
    have h2 : (2 : ZMod (m + 3)) * s = 0 := by linear_combination h1
    have h3 : IsUnit (2 : ZMod (m + 3)) := (ZMod.isUnit_iff_coprime 2 _).2 (Nat.coprime_two_left.2 hq)
    exact (h3.mul_right_eq_zero).1 h2)
  have hf : ∑ x, f x = 2 := by
    simp only [f, ← sum_filter]
    rw [show (univ.filter fun x => x = s ∨ x = -s) = {s, -s} by ext; simp, sum_pair hs2]
    norm_num
  rw [hf] at h
  have h1 : ∀ w : (completeGraph (ZMod (m + 3))).Walk i j,
      ((w.darts.countP fun d => d.snd - d.fst = s ∨ d.snd - d.fst = -s : ℕ) : ℚ) =
        pathSum (fun a b => f (b - a)) w.support := by
    intro w
    rw [pathSum_support]
    induction w.darts with
    | nil => simp
    | cons d l ih =>
      rw [List.countP_cons, Nat.cast_add, ih, List.map_cons, List.sum_cons, add_comm]
      congr 1
      simp [f]
  rw [← hΦ.sum_comp]
  have : ((∑ e, ((Φ e).1.darts.countP fun d => d.snd - d.fst = s ∨ d.snd - d.fst = -s) : ℕ) : ℚ) =
      ((2 * (m + 1).factorial : ℕ) : ℚ) := by
    push_cast
    simp only [h1, hsup]
    rw [h]; ring
  exact_mod_cast this

end Walks

end PathAverage
