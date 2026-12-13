module

public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Union
public import PaperLib.Computability.ContextFree.Basic

/-!
# Context-free grammars given by their right sides, and their derivation trees

A grammar of harmony is easiest to write as a function `rhs : S → List (List (Symbol T S))`, the
right sides of each symbol. When the symbols are finitely many this is a Mathlib
`ContextFreeGrammar` (`grammarOf`).

**Trees.** The derivation trees are PaperLib's parse trees (`ContextFreeGrammar.ParseTree`,
`PaperLib/Computability/ContextFree/Basic.lean`; PaperLib is AI-written and only agent-reviewed,
and the statements used here were read: `ParseTree.derives` and
`derives_singleton_iff_nonempty_parseTree`, a symbol derives a word if and only if it has a parse
tree for it). A PaperLib tree carries a proof at each node, so it cannot be computed with, printed
or compared. `PTree` is the same tree with the proofs taken out: a surface chord (`term`), or a
symbol over the list of its subtrees (`node`), written the way music theorists draw them, and
checked step by step (`PTree.valid`). The two are the same thing:

* a valid `PTree` gives a PaperLib parse tree (`PTree.toParseTree`), hence a derivation
  (`PTree.derives`, `PTree.mem_language`);
* every PaperLib parse tree is a valid `PTree` (`ofParseTree`, with `sym_ofParseTree`,
  `yield_ofParseTree`, `valid_ofParseTree`);
* so a word is in the language exactly when some valid `PTree` with the start symbol on top has it
  as its leaves (`mem_language_iff`): nothing is lost by working with `PTree`.

Used by `RohrmeierGrammar.lean` (2020), `Rohrmeier2011.lean` (2011) and `GrammarParse.lean`.
-/

@[expose] public section

namespace GrammarTree

variable {T S : Type} [DecidableEq T] [DecidableEq S]

/-- The grammar with right sides `rhs` and start symbol `s₀`, on finitely many symbols. -/
noncomputable def grammarOf [Fintype S] (rhs : S → List (List (Symbol T S))) (s₀ : S) :
    ContextFreeGrammar T where
  NT := S
  initial := s₀
  rules := Finset.univ.biUnion fun X => ((rhs X).map fun o => ⟨X, o⟩).toFinset

theorem mem_rules [Fintype S] (rhs : S → List (List (Symbol T S))) (s₀ : S)
    (r : ContextFreeRule T S) :
    r ∈ (grammarOf rhs s₀).rules ↔ r.output ∈ rhs r.input := by
  show r ∈ Finset.univ.biUnion (fun X => ((rhs X).map fun o => (⟨X, o⟩ : ContextFreeRule T S)).toFinset) ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨X, o, ho, rfl⟩; exact ho
  · intro h; exact ⟨r.input, r.output, h, rfl⟩

/-- A derivation tree with its proofs taken out: a surface symbol, or a symbol rewritten as the
tops of a list of subtrees. -/
inductive PTree (T S : Type)
  | term (c : T)
  | node (X : S) (ts : List (PTree T S))

namespace PTree

mutual
/-- Equality of trees is decidable. -/
def decEq : (a b : PTree T S) → Decidable (a = b)
  | term c, term d =>
    if h : c = d then isTrue (h ▸ rfl) else isFalse fun e => by cases e; exact h rfl
  | node X ts, node Y us =>
    if h : X = Y then
      match decEqList ts us with
      | isTrue h' => isTrue (by subst h; subst h'; rfl)
      | isFalse h' => isFalse fun e => by cases e; exact h' rfl
    else isFalse fun e => by cases e; exact h rfl
  | term _, node _ _ => isFalse fun e => by cases e
  | node _ _, term _ => isFalse fun e => by cases e
/-- Equality of lists of trees is decidable. -/
def decEqList : (as bs : List (PTree T S)) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    match decEq a b, decEqList as bs with
    | isTrue h, isTrue h' => isTrue (by subst h; subst h'; rfl)
    | isFalse h, _ => isFalse fun e => by cases e; exact h rfl
    | _, isFalse h' => isFalse fun e => by cases e; exact h' rfl
  | [], _ :: _ => isFalse fun e => by cases e
  | _ :: _, [] => isFalse fun e => by cases e
end

instance : DecidableEq (PTree T S) := decEq

/-- A symbol written as a surface symbol `c`. -/
def leaf (X : S) (c : T) : PTree T S := node X [term c]
/-- A symbol rewritten as one symbol. -/
def unary (X : S) (t : PTree T S) : PTree T S := node X [t]
/-- A symbol rewritten as two symbols. -/
def binary (X : S) (l r : PTree T S) : PTree T S := node X [l, r]
/-- A symbol rewritten as three symbols. -/
def ternary (X : S) (a b c : PTree T S) : PTree T S := node X [a, b, c]

/-- The symbol at the top of a tree. -/
def sym : PTree T S → Symbol T S
  | term c => .terminal c
  | node X _ => .nonterminal X

mutual
/-- The number of nodes of a tree. -/
def size : PTree T S → ℕ
  | term _ => 1
  | node _ ts => sizeAll ts + 1
/-- The number of nodes of a list of trees. -/
def sizeAll : List (PTree T S) → ℕ
  | [] => 0
  | t :: ts => size t + sizeAll ts
end

mutual
/-- The surface symbols of a tree, left to right. -/
def yield : PTree T S → List T
  | term c => [c]
  | node _ ts => yieldAll ts
/-- The surface symbols of a list of trees, left to right. -/
def yieldAll : List (PTree T S) → List T
  | [] => []
  | t :: ts => yield t ++ yieldAll ts
end

mutual
/-- Every step of the tree is a rule. -/
def valid (rhs : S → List (List (Symbol T S))) : PTree T S → Bool
  | term _ => true
  | node X ts => decide (ts.map sym ∈ rhs X) && validAll rhs ts
/-- Every step of each tree of the list is a rule. -/
def validAll (rhs : S → List (List (Symbol T S))) : List (PTree T S) → Bool
  | [] => true
  | t :: ts => valid rhs t && validAll rhs ts
end

variable [Fintype S] (rhs : S → List (List (Symbol T S))) (s₀ : S)

mutual
/-- **A valid tree is a PaperLib parse tree**, from its top symbol to its leaves. -/
noncomputable def toParseTree :
    (t : PTree T S) → t.valid rhs → (grammarOf rhs s₀).ParseTree t.sym t.yield
  | term c, _ => .leaf c
  | node X ts, h => by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .node ⟨X, ts.map sym⟩ ((mem_rules rhs s₀ _).2 h.1) (toForest ts h.2)
/-- A list of valid trees is a PaperLib parse forest. -/
noncomputable def toForest :
    (ts : List (PTree T S)) → validAll rhs ts →
      (grammarOf rhs s₀).Forest (ts.map sym) (yieldAll ts)
  | [], _ => .nil
  | t :: ts, h => by
    simp only [validAll, Bool.and_eq_true] at h
    exact .cons (toParseTree t h.1) (toForest ts h.2)
end

/-- **A valid tree is a derivation**, from its top symbol to its leaves. -/
theorem derives (t : PTree T S) (h : t.valid rhs) :
    (grammarOf rhs s₀).Derives [t.sym] (t.yield.map .terminal) :=
  (toParseTree rhs s₀ t h).derives

/-- The leaves of a valid tree topped by the start symbol are a word of the language. -/
theorem mem_language (t : PTree T S) (ht : t.sym = .nonterminal s₀) (hv : t.valid rhs) :
    t.yield ∈ (grammarOf rhs s₀).language := by
  rw [ContextFreeGrammar.mem_language_iff]
  have := derives rhs s₀ t hv
  rw [ht] at this
  exact this

end PTree

open PTree ContextFreeGrammar

variable [Fintype S] {rhs : S → List (List (Symbol T S))} {s₀ : S}

mutual
/-- A PaperLib parse tree with its proofs taken out. -/
def ofParseTree : {X : Symbol T S} → {w : List T} →
    (grammarOf rhs s₀).ParseTree X w → PTree T S
  | _, _, .leaf a => .term a
  | _, _, .node r _ f => .node r.input (ofForest f)
/-- A PaperLib parse forest with its proofs taken out. -/
def ofForest : {s : List (Symbol T S)} → {w : List T} →
    (grammarOf rhs s₀).Forest s w → List (PTree T S)
  | _, _, .nil => []
  | _, _, .cons t f => ofParseTree t :: ofForest f
end

mutual
theorem sym_ofParseTree : ∀ {X : Symbol T S} {w : List T}
    (t : (grammarOf rhs s₀).ParseTree X w), (ofParseTree t).sym = X
  | _, _, .leaf _ => rfl
  | _, _, .node _ _ _ => rfl
theorem map_sym_ofForest : ∀ {s : List (Symbol T S)} {w : List T}
    (f : (grammarOf rhs s₀).Forest s w), (ofForest f).map sym = s
  | _, _, .nil => rfl
  | _, _, .cons t f => by
    simp only [ofForest, List.map_cons, sym_ofParseTree t, map_sym_ofForest f]
    rfl
end

mutual
theorem yield_ofParseTree : ∀ {X : Symbol T S} {w : List T}
    (t : (grammarOf rhs s₀).ParseTree X w), (ofParseTree t).yield = w
  | _, _, .leaf _ => rfl
  | _, _, .node _ _ f => by simp only [ofParseTree, yield, yieldAll_ofForest f]
theorem yieldAll_ofForest : ∀ {s : List (Symbol T S)} {w : List T}
    (f : (grammarOf rhs s₀).Forest s w), yieldAll (ofForest f) = w
  | _, _, .nil => rfl
  | _, _, .cons t f => by
    simp only [ofForest, yieldAll, yield_ofParseTree t, yieldAll_ofForest f]
end

mutual
theorem valid_ofParseTree : ∀ {X : Symbol T S} {w : List T}
    (t : (grammarOf rhs s₀).ParseTree X w), (ofParseTree t).valid rhs = true
  | _, _, .leaf _ => rfl
  | _, _, .node r hr f => by
    simp only [ofParseTree, valid, Bool.and_eq_true, decide_eq_true_eq, map_sym_ofForest f]
    exact ⟨(mem_rules rhs s₀ r).1 hr, validAll_ofForest f⟩
theorem validAll_ofForest : ∀ {s : List (Symbol T S)} {w : List T}
    (f : (grammarOf rhs s₀).Forest s w), validAll rhs (ofForest f) = true
  | _, _, .nil => rfl
  | _, _, .cons t f => by
    simp only [ofForest, validAll, Bool.and_eq_true]
    exact ⟨valid_ofParseTree t, validAll_ofForest f⟩
end

/-- **The trees are complete**: a word is in the language exactly when it is the leaves of a
valid tree with the start symbol on top. -/
theorem mem_language_iff (w : List T) :
    w ∈ (grammarOf rhs s₀).language ↔
      ∃ t : PTree T S, t.sym = .nonterminal s₀ ∧ t.yield = w ∧ t.valid rhs = true := by
  constructor
  · intro h
    rw [ContextFreeGrammar.mem_language_iff, derives_singleton_iff_nonempty_parseTree] at h
    obtain ⟨t⟩ := h
    exact ⟨ofParseTree t, sym_ofParseTree t, yield_ofParseTree t, valid_ofParseTree t⟩
  · rintro ⟨t, hs, rfl, hv⟩
    exact PTree.mem_language rhs s₀ t hs hv

end GrammarTree
