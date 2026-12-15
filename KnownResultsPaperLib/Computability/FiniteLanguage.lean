module

public import PaperLib.Computability.ContextFree.Closure
public import Mathlib.Data.Set.Finite.Basic

/-!
# A finite language is context-free

A language with finitely many words is a finite union of one-word languages, and context-free
languages are closed under union, so it is context-free (`Language.isContextFree_of_finite`). It
is used here for a grammar whose rules are not context-free but whose words have bounded length
(`MusicConjectures/Grammar/Steedman1984Finite.lean`).

**Sources.** Folklore. Closure under union is J. E. Hopcroft and J. D. Ullman, *Introduction to
Automata Theory, Languages, and Computation* (Addison-Wesley, 1979), Theorem 6.1, p. 131. The Lean
rests on PaperLib's `Language.isContextFree_singleton`, `Language.IsContextFree.zero` and
`Language.IsContextFree.add` (`PaperLib/Computability/ContextFree/Closure.lean`; PaperLib is
AI-written and only agent-reviewed, and these statements were read).
-/

@[expose] public section

namespace Language

variable {T : Type*}

/-- **A finite language is context-free.** -/
theorem isContextFree_of_finite {L : Language T} (h : (L : Set (List T)).Finite) :
    L.IsContextFree := by
  have key : ∀ s : Language T, (s : Set (List T)).Finite → s.IsContextFree := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty => exact IsContextFree.zero
    | @insert w s _ _ ih =>
      let s' : Language T := s
      have h2 : (({w} : Language T) + s').IsContextFree := (isContextFree_singleton w).add ih
      exact h2
  exact key L h

end Language
