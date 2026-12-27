module

public import PaperLib.Combinatorics.SimpleGraph.HamiltonDecomposition.Basic
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Bitwise
public import KnownResultsPaperLib.Combinatorics.Graph.TurnBlocks
public import MusicConjectures.Paths.StepBlocks

/-!
# Six steps equal to their own opposite: colours that the kernel checks

In a group where `2 x = 0` for every `x`, choose `k` elements: a number below `2 ^ k` gives the
sum of those that its binary digits name, and the exclusive or of two numbers gives the sum of
the two elements.

* `isHamiltonDecomposableInto_of_steps`: three colours on the edges of six such steps, two edges
  of each colour at each element, each colour in one piece.
* `Piece.isHamiltonDecomposableInto`: the same from numbers that the kernel has checked.
-/

@[expose] public section

namespace SixOwn

open SimpleGraph

universe v

variable {A : Type v} [AddCommGroup A]

/-- The edges of the colour `c`. -/
def shade (a : Fin 6 → A) (col : A → Fin 6 → ℕ) (c : ℕ) : SimpleGraph A where
  Adj x y := x ≠ y ∧ ((∃ j, y = x + a j ∧ col x j = c) ∨ ∃ j, x = y + a j ∧ col y j = c)
  symm := ⟨fun _ _ ⟨h, k⟩ => ⟨h.symm, k.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Six steps equal to their own opposite, from colours.** -/
theorem isHamiltonDecomposableInto_of_steps [Finite A] {a : Fin 6 → A} (two : ∀ j, a j + a j = 0)
    (nz : ∀ j, a j ≠ 0) (inj : Function.Injective a) {col : A → Fin 6 → ℕ}
    (lt : ∀ x j, col x j < 3) (same : ∀ x j, col (x + a j) j = col x j)
    (deg : ∀ x, ∀ c < 3, (Finset.univ.filter fun j => col x j = c).card = 2)
    (con : ∀ c < 3, (shade a col c).Connected) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (Set.range a)) 3 := by
  have back : ∀ {x y j}, y = x + a j ↔ x = y + a j := fun {x y j} => by
    constructor <;> rintro rfl <;> rw [add_assoc, two, add_zero]
  have adj : ∀ {c x y}, (shade a col c).Adj x y ↔ ∃ j, y = x + a j ∧ col x j = c := by
    intro c x y
    constructor
    · rintro ⟨-, h | ⟨j, h1, h2⟩⟩
      · exact h
      · exact ⟨j, back.2 h1, by rw [h1, same]; exact h2⟩
    · rintro ⟨j, rfl, h⟩
      exact ⟨fun h => nz j (left_eq_add.1 h), Or.inl ⟨j, rfl, h⟩⟩
  have G : ∀ {x y}, (circulantGraph (Set.range a)).Adj x y ↔ ∃ j, y = x + a j := by
    intro x y
    simp only [circulantGraph, fromRel_adj, Set.mem_range]
    constructor
    · rintro ⟨-, ⟨j, h⟩ | ⟨j, h⟩⟩
      · exact ⟨j, back.1 (by rw [h]; abel)⟩
      · exact ⟨j, by rw [h]; abel⟩
    · rintro ⟨j, rfl⟩
      exact ⟨fun h => nz j (left_eq_add.1 h), Or.inr ⟨j, by abel⟩⟩
  refine PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.2 ⟨fun c => shade a col c.1,
    PaperLib.SimpleGraph.isHamiltonDecomposition_iff.2 ⟨fun c =>
      PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
        ⟨inferInstance, inferInstance, ⟨?_, ?_⟩, con c.1 c.2⟩, fun c c' hc => ?_, ?_⟩⟩
  · intro x y h
    obtain ⟨j, h, -⟩ := adj.1 h
    exact G.2 ⟨j, h⟩
  · intro x
    have : (shade a col c.1).neighborSet x = (fun j => x + a j) ''
        (Finset.univ.filter fun j => col x j = c.1 : Finset (Fin 6)) := by
      ext y
      rw [mem_neighborSet, adj]
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨m, h1, h2⟩ => ⟨m, h2, h1.symm⟩, fun ⟨m, h1, h2⟩ => ⟨m, h2.symm, h1⟩⟩
    have inj' : Function.Injective fun j => x + a j := fun i j h => inj (add_left_cancel h)
    rw [this, inj'.encard_image, Set.encard_coe_eq_coe_finsetCard,
      deg x c.1 c.2]
  · change Disjoint (shade a col c.1) (shade a col c'.1)
    rw [disjoint_left]
    intro x y h h'
    obtain ⟨j, h1, h2⟩ := adj.1 h
    obtain ⟨j', h1', h2'⟩ := adj.1 h'
    obtain rfl := inj (add_left_cancel (h1.symm.trans h1'))
    exact hc (Fin.ext (h2.symm.trans h2'))
  · ext x y
    rw [G]
    simp only [iSup_adj, adj]
    constructor
    · rintro ⟨c, j, h, -⟩
      exact ⟨j, h⟩
    · rintro ⟨j, h⟩
      exact ⟨⟨_, lt x j⟩, j, h, rfl⟩

/-! ### Sums named by binary digits -/

/-- The sum of the `v i`, `i < k`, that the binary digits of `n` name. -/
def sum (v : ℕ → A) (k n : ℕ) : A := ∑ i ∈ Finset.range k, if n.testBit i then v i else 0

variable {v : ℕ → A}

theorem sum_zero (k : ℕ) : sum v k 0 = 0 := by simp [sum]

theorem sum_xor (two : ∀ x : A, x + x = 0) (k m n : ℕ) :
    sum v k (m ^^^ n) = sum v k m + sum v k n := by
  rw [sum, sum, sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.testBit_xor]
  cases m.testBit i <;> cases n.testBit i <;> simp [two]

theorem sum_two_pow {k i : ℕ} (h : i < k) : sum v k (2 ^ i) = v i := by
  rw [sum, Finset.sum_eq_single i]
  · simp [Nat.testBit_two_pow_self]
  · intro j _ hj
    simp [Nat.testBit_two_pow_of_ne hj.symm]
  · intro h'
    exact absurd (Finset.mem_range.2 h) h'

/-! ### What the kernel checks -/

/-- Six steps as numbers; for each, its colours, a digit in base 4 for each place; for each
colour, a walk, as places in the list of steps. -/
structure Piece where
  /-- The steps. -/
  steps : List ℕ
  /-- The colours. -/
  colours : List ℕ
  /-- The walks. -/
  walks : List (List ℕ)

namespace Piece

variable (T : Piece)

/-- The step of number `j`. -/
def step (j : Fin 6) : ℕ := T.steps.getD j.1 0

/-- The colour of the edge of the step `j` at the place `p`. -/
def col (p : ℕ) (j : Fin 6) : ℕ := T.colours.getD j.1 0 / 4 ^ p % 4

/-- The places met from `p` along the colour `c`. -/
def met (c : ℕ) : List ℕ → ℕ → List ℕ
  | [], p => [p]
  | j :: l, p => p ::
    if T.col p (Fin.ofNat 6 j) = c then met c l (p ^^^ T.step (Fin.ofNat 6 j)) else []

/-- What the kernel checks. -/
def Ok (k : ℕ) : Prop :=
  ((∀ i j, T.step i = T.step j → i = j) ∧ ∀ j, T.step j ≠ 0) ∧ (∀ j, T.step j < 2 ^ k) ∧
  (∀ p < 2 ^ k, ∀ j, T.col p j < 3 ∧ T.col (p ^^^ T.step j) j = T.col p j) ∧
  (∀ p < 2 ^ k, ∀ c < 3, (Finset.univ.filter fun j => T.col p j = c).card = 2) ∧
  ∀ c < 3, ∀ p < 2 ^ k, p ∈ T.met c (T.walks.getD c []) 0

instance (k : ℕ) : Decidable (T.Ok k) := by unfold Ok; infer_instance

variable {T}

/-- **A piece that the kernel has checked** gives three Hamilton cycles in every group that its
numbers name. -/
theorem Ok.isHamiltonDecomposableInto [Finite A] {k : ℕ} (h : T.Ok k) (two : ∀ x : A, x + x = 0)
    (sur : ∀ x, ∃ n < 2 ^ k, sum v k n = x)
    (inj : ∀ m < 2 ^ k, ∀ n < 2 ^ k, sum v k m = sum v k n → m = n) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph (Set.range fun j => sum v k (T.step j))) 3 := by
  obtain ⟨⟨h4, h5⟩, lt, h1, h2, h3⟩ := h
  have bij : Function.Bijective fun n : Fin (2 ^ k) => sum v k n := by
    refine ⟨fun m n h => Fin.ext (inj _ m.2 _ n.2 h), fun x => ?_⟩
    obtain ⟨n, hn, h⟩ := sur x
    exact ⟨⟨n, hn⟩, h⟩
  have nz : ∀ j, sum v k (T.step j) ≠ 0 := fun j h =>
    h5 j (inj _ (lt j) 0 (by positivity) (h.trans (sum_zero k).symm))
  let E := Equiv.ofBijective _ bij
  have at_ := sur
  have inv : ∀ {n} (_ : n < 2 ^ k), (E.symm (sum v k n)).1 = n := fun {n} hn => by
    have : E.symm (sum v k n) = ⟨n, hn⟩ := E.symm_apply_eq.2 rfl
    rw [this]
  let col : A → Fin 6 → ℕ := fun x j => T.col (E.symm x).1 j
  have colAt : ∀ {n} (_ : n < 2 ^ k) j, col (sum v k n) j = T.col n j := fun hn j => by
    simp only [col, inv hn]
  have next : ∀ n j, sum v k n + sum v k (T.step j) = sum v k (n ^^^ T.step j) := fun n j =>
    (sum_xor two k _ _).symm
  have : Nonempty A := ⟨0⟩
  refine isHamiltonDecomposableInto_of_steps (col := col) (fun j => two _) nz
    (fun i j h => h4 i j (inj _ (lt i) _ (lt j) h))
    (fun x j => ?_) (fun x j => ?_) (fun x c hc => ?_) fun c hc => ?_
  · exact (h1 _ (E.symm x).2 j).1
  · obtain ⟨n, hn, rfl⟩ := at_ x
    rw [next, colAt (Nat.xor_lt_two_pow hn (lt j)), colAt hn]
    exact (h1 n hn j).2
  · exact h2 _ (E.symm x).2 c hc
  · have go : ∀ l n, n < 2 ^ k → ∀ p ∈ T.met c l n,
        (shade (fun j => sum v k (T.step j)) col c).Reachable (sum v k n) (sum v k p) := by
      intro l
      induction l with
      | nil =>
        intro n _ p hp
        rw [List.mem_singleton.1 hp]
      | cons j l ih =>
        intro n hn p hp
        rw [met, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Reachable.refl _
        split_ifs at hp with hc'
        · refine Reachable.trans (Adj.reachable ?_) (ih _ (Nat.xor_lt_two_pow hn (lt _)) p hp)
          refine ⟨fun e => nz (Fin.ofNat 6 j) ?_,
            Or.inl ⟨_, (next _ _).symm, (colAt hn _).trans hc'⟩⟩
          rw [← next] at e
          exact left_eq_add.1 e
        · simp at hp
    refine (connected_iff _).2 ⟨fun x y => ?_, this⟩
    obtain ⟨m, hm, rfl⟩ := at_ x
    obtain ⟨n, hn, rfl⟩ := at_ y
    exact (go _ 0 (by positivity) m (h3 c hc m hm)).symm.trans
      (go _ 0 (by positivity) n (h3 c hc n hn))

end Piece

end SixOwn
