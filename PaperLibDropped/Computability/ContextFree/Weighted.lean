module

public import PaperLib.Computability.ContextFree.Basic

/-!
# Copied from PaperLib v4.36.0: `PaperLib/Computability/ContextFree/Weighted.lean`

A credited copy of the declarations this repository uses from PaperLib's `PaperLib/Computability/ContextFree/Weighted.lean`
(google-deepmind/formal-papers, tag `v4.36.0`, Apache-2.0; AI-written and agent-reviewed),
which PaperLib dropped at release v4.37.0. Only those declarations and what they depend on are
kept; their names, statements and proofs are unchanged. Delete this file once PaperLib, Tau Ceti
or Mathlib has them again (`PaperLibDropped/README.md`).
-/

public section

namespace ContextFreeGrammar

universe u v

variable {T : Type u}

section WeightedCFG
/-- A weighted context-free grammar over terminal alphabet `T` and weight type `R`, consisting of
an underlying context-free grammar together with a rule-weight assignment. -/
structure Weighted (T : Type u) (R : Type v) where
  /-- The underlying unweighted context-free grammar. -/
  grammar : ContextFreeGrammar T
  /-- Weight assigned to each production rule. -/
  weight : ContextFreeRule T grammar.NT → R

mutual
/-- Multiplicative weight of a parse tree under a weighted context-free grammar `W`. -/
def ParseTree.weight {R : Type v} [CommSemiring R] (W : Weighted T R) :
    ∀ {X : Symbol T W.grammar.NT} {w : List T}, W.grammar.ParseTree X w → R
  | _, _, .leaf _ => 1
  | _, _, .node r _ f => W.weight r * f.weight W

/-- Multiplicative weight of a parse forest under a weighted context-free grammar `W`. -/
def Forest.weight {R : Type v} [CommSemiring R] (W : Weighted T R) :
    ∀ {s : List (Symbol T W.grammar.NT)} {w : List T}, W.grammar.Forest s w → R
  | _, _, .nil => 1
  | _, _, .cons t f => t.weight W * f.weight W
end

end WeightedCFG
end ContextFreeGrammar
