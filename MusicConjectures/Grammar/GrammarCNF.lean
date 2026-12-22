module

public import MusicConjectures.Grammar.GrammarTree
public import CslibFrontier.Algorithms.Lean.CYK.Basic

/-!
# A complete recogniser: Chomsky normal form and the CYK algorithm

The parser of `GrammarParse.lean` looks for the smallest trees and is not complete. This file
gives a recogniser that is: for any chord sequence it says whether the grammar derives it, and it is
proved right both ways (`recognise_iff`).

It is cslib-frontier's `Cslib.Algorithms.Lean.CYK.cykRecognize`
(`CslibFrontier/Algorithms/Lean/CYK/Basic.lean`, with its correctness
`cykRecognize_eq_true_iff`) on the grammar given by its right sides (`GrammarTree.grammarOf`).
That recogniser takes any context-free grammar: it removes empty and one-for-one rules, puts the
grammar into Chomsky normal form (every rule `A → a` or `A → B C`) and runs the
Cocke–Younger–Kasami algorithm on it (T. Kasami, 1965; D. H. Younger, 1967; J. E. Hopcroft,
R. Motwani and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*,
3rd ed., Pearson, 2006: the normal form in §7.1.5, CYK in §7.4.4). So no list of all symbols is
needed, and empty right sides are allowed.
-/

@[expose] public section

namespace GrammarTree

variable {T S : Type} [DecidableEq T] [DecidableEq S] [Fintype S]

instance (rhs : S → List (List (Symbol T S))) (s₀ : S) : DecidableEq (grammarOf rhs s₀).NT :=
  inferInstanceAs (DecidableEq S)

/-- **The recogniser**: cslib-frontier's CYK test on the grammar of the right sides `rhs`, with
start symbol `s₀`. -/
def recognise (rhs : S → List (List (Symbol T S))) (s₀ : S) (w : List T) : Bool :=
  Cslib.Algorithms.Lean.CYK.cykRecognize (grammarOf rhs s₀) w

/-- **The recogniser is right**: it accepts exactly the words of the language. -/
theorem recognise_iff (rhs : S → List (List (Symbol T S))) (s₀ : S) (w : List T) :
    recognise rhs s₀ w = true ↔ w ∈ (grammarOf rhs s₀).language :=
  Cslib.Algorithms.Lean.CYK.cykRecognize_eq_true_iff _ w

end GrammarTree
