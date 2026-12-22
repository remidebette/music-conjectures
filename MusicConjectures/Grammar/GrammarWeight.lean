module

public import MusicConjectures.Grammar.GrammarParse
public import PaperLibDropped.Computability.ContextFree.Weighted
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Data.ENat.Monoid
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Data.ENat.Monoid
import all PaperLibDropped.Computability.ContextFree.Weighted

/-!
# Weighted harmony trees: ranking readings by cost

A grammar overgenerates: a chord sequence has many trees, and the preference rules of Lerdahl and
Jackendoff (A Generative Theory of Tonal Music, MIT Press 1983; preface to the 1996 edition,
pp. xiii–xiv) are what choose among them. The probabilistic answer (Harasim, Rohrmeier and
O'Donnell, "A generalized parsing framework for generative models of harmonic syntax", ISMIR 2018,
§3.1, pp. 153–154) gives each rule a probability and a tree the product of the probabilities of its
rules; the most likely tree is the reading.

Here a rule has a **cost** in ℕ (think of `-log` of its probability, in some unit), and a tree the
sum of the costs of its rules (`PTree.cost`). This is exactly a weighted grammar in PaperLib's sense
(`ContextFreeGrammar.Weighted`, `PaperLib/Computability/ContextFree/Weighted.lean`, AI-written and
agent-reviewed) over the min-plus (tropical) semiring of Mathlib, `MinTropical ℕ∞`, where the
product is `+` and the sum is `min`: `weight_toParseTree` says the PaperLib weight of a tree is its
cost. Summing over trees in that semiring takes the cheapest one, which is what the parser of
`GrammarParse.lean` looks for when it ranks by cost (`parse … (key := PTree.cost c)`); ranking by
size is the cost that charges every node `1`.
-/

@[expose] public section

namespace GrammarTree

open MinTropical

variable {T S : Type} [DecidableEq T] [DecidableEq S]

namespace PTree

mutual
/-- The cost of a tree: the sum of the costs `c X o` of its steps `X → o`. -/
def cost (c : S → List (Symbol T S) → ℕ) : PTree T S → ℕ
  | term _ => 0
  | node X ts => c X (ts.map sym) + costAll c ts
/-- The cost of a list of trees. -/
def costAll (c : S → List (Symbol T S) → ℕ) : List (PTree T S) → ℕ
  | [] => 0
  | t :: ts => cost c t + costAll c ts
end

omit [DecidableEq T] [DecidableEq S] in
/-- Charging every step `1` and every surface chord `1` gives back the size of a tree. -/
theorem cost_one_add_leaves :
    (t : PTree T S) → t.cost (fun _ _ => 1) + t.yield.length = t.size
  | .term _ => by simp [PTree.cost, PTree.yield, PTree.size]
  | .node X ts => by
    have := costAll_one_add_leaves ts
    simp only [PTree.cost, PTree.yield, PTree.size]
    omega
where
  costAll_one_add_leaves :
      (ts : List (PTree T S)) → PTree.costAll (fun _ _ => 1) ts + (PTree.yieldAll ts).length =
        PTree.sizeAll ts
    | [] => by simp [PTree.costAll, PTree.yieldAll, PTree.sizeAll]
    | t :: ts => by
      have h1 := cost_one_add_leaves t
      have h2 := costAll_one_add_leaves ts
      simp only [PTree.costAll, PTree.yieldAll, PTree.sizeAll, List.length_append]
      omega

end PTree

variable [Fintype S] (rhs : S → List (List (Symbol T S))) (s₀ : S)

/-- The grammar of `rhs` weighted by the costs `c`, in the min-plus semiring. -/
noncomputable def weighted (c : S → List (Symbol T S) → ℕ) :
    ContextFreeGrammar.Weighted T (MinTropical ℕ∞) :=
  ⟨grammarOf rhs s₀, fun r => trop ((c r.input r.output : ℕ) : ℕ∞)⟩

mutual
/-- **The PaperLib weight of a tree is its cost**, in the min-plus semiring. -/
theorem weight_toParseTree (c : S → List (Symbol T S) → ℕ) :
    (t : PTree T S) → (h : t.valid rhs) →
      ContextFreeGrammar.ParseTree.weight (weighted rhs s₀ c) (PTree.toParseTree rhs s₀ t h) =
        trop ((t.cost c : ℕ) : ℕ∞)
  | .term a, _ => by
    show (1 : MinTropical ℕ∞) = _
    simp [PTree.cost, trop_zero]
  | .node X ts, h => by
    have h' := h
    simp only [PTree.valid, Bool.and_eq_true, decide_eq_true_eq] at h'
    show (weighted rhs s₀ c).weight ⟨X, ts.map PTree.sym⟩ *
      ContextFreeGrammar.Forest.weight (weighted rhs s₀ c) (PTree.toForest rhs s₀ ts h'.2) = _
    rw [weight_toForest c ts h'.2]
    simp [weighted, PTree.cost, ← trop_add]
    rfl
/-- The PaperLib weight of a forest is the sum of the costs of its trees. -/
theorem weight_toForest (c : S → List (Symbol T S) → ℕ) :
    (ts : List (PTree T S)) → (h : PTree.validAll rhs ts) →
      ContextFreeGrammar.Forest.weight (weighted rhs s₀ c) (PTree.toForest rhs s₀ ts h) =
        trop ((PTree.costAll c ts : ℕ) : ℕ∞)
  | [], _ => by
    show (1 : MinTropical ℕ∞) = _
    simp [PTree.costAll, trop_zero]
  | t :: ts, h => by
    have h' := h
    simp only [PTree.validAll, Bool.and_eq_true] at h'
    show ContextFreeGrammar.ParseTree.weight (weighted rhs s₀ c) (PTree.toParseTree rhs s₀ t h'.1) *
      ContextFreeGrammar.Forest.weight (weighted rhs s₀ c) (PTree.toForest rhs s₀ ts h'.2) = _
    rw [weight_toParseTree c t h'.1, weight_toForest c ts h'.2]
    simp [PTree.costAll, ← trop_add]
end

end GrammarTree
