import MusicConjectures.Progression
import MusicConjectures.Pile
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.ZMod.Defs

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

namespace Progression

instance : Fintype Quality :=
  ⟨⟨{.maj, .min, .dom7, .min7, .maj7, .dim, .hdim, .dim7, .sus4, .sus2, .six, .add9, .dom7sus4},
    by decide⟩, fun q => by cases q <;> decide⟩

instance : Fintype Chord :=
  Fintype.ofEquiv (ZMod 12 × Quality)
    ⟨fun p => ⟨p.1, p.2⟩, fun c => (c.root, c.q), fun _ => rfl, fun _ => rfl⟩

variable (pop : Bool) (k : Key)

/-- The relation of waiting of the pile: `y` may wait for `x` by some rule. -/
def waits (y x : Chord) : Bool := (dep pop k y x).isSome

theorem settle_eq (x : Chord) (st : List Chord) :
    settle pop k x st = Pile.settle (waits pop k) x st := by
  induction st with
  | nil => rfl
  | cons s st ih =>
    by_cases h : (dep pop k s x).isSome <;> simp [settle, Pile.settle, waits, ih, h]

/-- The pile of `Progression.lean` is the pile of `Pile.lean` for the relation `dep`. -/
theorem pileOf_eq (prog : List Chord) : pileOf pop k prog = Pile.pileOf (waits pop k) prog := by
  have : step pop k = Pile.step (waits pop k) := by
    funext st x; simp only [step, Pile.step, settle_eq]
  simp only [pileOf, Pile.pileOf, this]

theorem closes_eq : {prog : List Chord | Closes pop k prog} =
    {prog | Pile.pileOf (waits pop k) prog = [k.tonicChord]} := by
  ext prog; simp only [Closes, pileOf_eq, Set.mem_ofPred_eq]

/-- **Closing progressions form a deterministic context-free language**, in every key, with or
without the pop rules. -/
theorem closes_isDeterministicContextFree :
    Language.IsDeterministicContextFree ({prog : List Chord | Closes pop k prog} : Language Chord) := by
  rw [closes_eq]; exact Pile.closes_isDeterministicContextFree _ _

/-- Hence context-free. -/
theorem closes_isContextFree :
    Language.IsContextFree ({prog : List Chord | Closes pop k prog} : Language Chord) :=
  (closes_isDeterministicContextFree pop k).isContextFree

end Progression
