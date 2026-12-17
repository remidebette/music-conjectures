module

public import MusicConjectures.Harmony.Progression
public import MusicConjectures.Harmony.Pile
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.ZMod.Defs

/-!
# Closing progressions form a deterministic context-free language

The pile of `Progression.lean` reads a progression from left to right: each chord settles the
waiting chords it can, from the top, then waits on top itself. A progression **closes** in a key
when only the tonic chord is left (`Closes`). This file shows that the progressions that close,
in any key, with or without the pop rules, form a **deterministic context-free language**: the
pile is exactly the stack of a deterministic pushdown automaton, which reads a chord, pops the
chords it settles one by one, then pushes it. The automaton and its proof do not depend on the
rules nor on the 12 notes: they are in `Pile.lean`, for any finite set of chords and any relation
of waiting; this file only says that the pile of `Progression.lean` is that pile (`pileOf_eq`).

**Statements.**
* `pileOf_eq`: `Progression.pileOf` is `Pile.pileOf` for the relation `dep`.
* `closes_isDeterministicContextFree`, `closes_isContextFree`.

`HarmonySyntax.lean` shows the other side for its own model of chains of dominants: that language
is not regular (Myhill–Nerode). For the rules here only the upper bound is proved.

The automata are PaperLib's (see `Pile.lean`).

## Sources

* J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and
  Computation*, Addison-Wesley, 1979, Ch. 10 (deterministic pushdown automata).
* M. Rohrmeier, "Towards a generative syntax of tonal harmony", J. Math. Music 5(1) (2011),
  35–53 (a context-free grammar of harmony).
-/

@[expose] public section

namespace Progression

variable (pop : Bool) (k : Key)

/-- The pile of `Progression.lean` is the pile of `Pile.lean` for the relation `dep`: by
definition, since `Progression.pileOf` is `ProgressionClock.pileOf`. -/
theorem pileOf_eq (prog : List Chord) : pileOf pop k prog = Pile.pileOf (waits pop k) prog := by
  rfl

theorem closes_eq : {prog : List Chord | Closes pop k prog} =
    {prog | Pile.pileOf (waits pop k) prog = [k.tonicChord]} := rfl

/-- **Closing progressions form a deterministic context-free language**, in every key, with or
without the pop rules. -/
theorem closes_isDeterministicContextFree :
    Language.IsDeterministicContextFree ({prog : List Chord | Closes pop k prog} : Language Chord) :=
  ProgressionClock.closes_isDeterministicContextFree _ pop k

/-- Hence context-free. -/
theorem closes_isContextFree :
    Language.IsContextFree ({prog : List Chord | Closes pop k prog} : Language Chord) :=
  (closes_isDeterministicContextFree pop k).isContextFree

end Progression
