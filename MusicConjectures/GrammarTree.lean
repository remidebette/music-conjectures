import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Union

/-!
# Context-free grammars given by their right sides, and their derivation trees

A grammar of harmony is easiest to write as a function `rhs : S → List (List (Symbol T S))`, the
right sides of each symbol. When the symbols are finitely many this is a Mathlib
`ContextFreeGrammar` (`grammarOf`). A derivation tree is written the way music theorists draw
them (`PTree`: a symbol over one, two or three subtrees, or over a surface chord), checked step
by step (`PTree.valid`); a valid tree is a derivation of the grammar (`PTree.derives`), so its
leaves are in the language (`PTree.mem_language`).

Used by `RohrmeierGrammar.lean` (2020) and `Rohrmeier2011.lean` (2011).
-/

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

/-- A derivation tree: a symbol written as a surface symbol, or rewritten as one, two or three
symbols, each the top of a subtree. -/
inductive PTree (T S : Type)
  | leaf (X : S) (c : T)
  | unary (X : S) (t : PTree T S)
  | binary (X : S) (l r : PTree T S)
  | ternary (X : S) (a b c : PTree T S)
  deriving DecidableEq

namespace PTree

/-- The number of steps of a tree. -/
def size : PTree T S → ℕ
  | leaf _ _ => 1
  | unary _ t => t.size + 1
  | binary _ l r => l.size + r.size + 1
  | ternary _ a b c => a.size + b.size + c.size + 1

/-- The symbol at the top of a tree. -/
def top : PTree T S → S
  | leaf X _ | unary X _ | binary X _ _ | ternary X _ _ _ => X

/-- The surface symbols of a tree, left to right. -/
def yield : PTree T S → List T
  | leaf _ c => [c]
  | unary _ t => t.yield
  | binary _ l r => l.yield ++ r.yield
  | ternary _ a b c => a.yield ++ b.yield ++ c.yield

/-- Every step of the tree is a rule. -/
def valid (rhs : S → List (List (Symbol T S))) : PTree T S → Bool
  | leaf X c => decide ([.terminal c] ∈ rhs X)
  | unary X t => decide ([.nonterminal t.top] ∈ rhs X) && t.valid rhs
  | binary X l r => decide ([.nonterminal l.top, .nonterminal r.top] ∈ rhs X) &&
      l.valid rhs && r.valid rhs
  | ternary X a b c =>
      decide ([.nonterminal a.top, .nonterminal b.top, .nonterminal c.top] ∈ rhs X) &&
      a.valid rhs && b.valid rhs && c.valid rhs

variable [Fintype S] (rhs : S → List (List (Symbol T S))) (s₀ : S)

theorem produces {X : S} {o : List (Symbol T S)} (h : o ∈ rhs X) :
    (grammarOf rhs s₀).Produces [.nonterminal X] o :=
  ⟨⟨X, o⟩, (mem_rules rhs s₀ _).2 h, ContextFreeRule.Rewrites.input_output⟩

/-- **A valid tree is a derivation**, from its top symbol to its leaves. -/
theorem derives : ∀ t : PTree T S, t.valid rhs →
    (grammarOf rhs s₀).Derives [.nonterminal t.top] (t.yield.map .terminal)
  | leaf X c, h => by
    simp only [valid, decide_eq_true_eq] at h
    exact (produces rhs s₀ h).single
  | unary X t, h => by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact (produces rhs s₀ h.1).trans_derives (derives t h.2)
  | binary X l r, h => by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    have hl := derives l h.1.2
    have hr := derives r h.2
    refine (produces rhs s₀ h.1.1).trans_derives ?_
    have e : ([.nonterminal l.top, .nonterminal r.top] : List (Symbol T S)) =
        [.nonterminal l.top] ++ [.nonterminal r.top] := rfl
    rw [e, yield, List.map_append]
    exact (hl.append_right _).trans (hr.append_left _)
  | ternary X a b c, h => by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    have ha := derives a h.1.1.2
    have hb := derives b h.1.2
    have hc := derives c h.2
    refine (produces rhs s₀ h.1.1.1).trans_derives ?_
    have e : ([.nonterminal a.top, .nonterminal b.top, .nonterminal c.top] : List (Symbol T S)) =
        [.nonterminal a.top] ++ [.nonterminal b.top] ++ [.nonterminal c.top] := rfl
    rw [e, yield, List.map_append, List.map_append]
    exact ((ha.append_right _).append_right _).trans
      (((hb.append_left _).append_right _).trans (hc.append_left _))

/-- The leaves of a valid tree topped by the start symbol are a word of the language. -/
theorem mem_language (t : PTree T S) (ht : t.top = s₀) (hv : t.valid rhs) :
    t.yield ∈ (grammarOf rhs s₀).language := by
  rw [ContextFreeGrammar.mem_language_iff]
  have := derives rhs s₀ t hv
  rw [ht] at this
  exact this

end PTree

end GrammarTree
