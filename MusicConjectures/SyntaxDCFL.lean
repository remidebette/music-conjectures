import MusicConjectures.Progression
import PaperLib.Computability.Automata.Pushdown
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.ZMod.Defs

/-!
# Closing progressions form a deterministic context-free language

The pile of `Progression.lean` reads a progression from left to right: each chord settles the
waiting chords it can, from the top, then waits on top itself. A progression **closes** in a key
when only the tonic chord is left (`Closes`). This file shows that the progressions that close,
in any key, with or without the pop rules, form a **deterministic context-free language**: the
pile is exactly the stack of a deterministic pushdown automaton (`machine`), which reads a
chord, pops the chords it settles one by one, then pushes it.

**Statements.**
* `machine_language`: the language of `machine pop k` is the set of progressions that close in
  `k`.
* `closes_isDeterministicContextFree`, `closes_isContextFree`.

`HarmonySyntax.lean` shows the other side for its own model of chains of dominants: that language
is not regular (Myhill–Nerode). For the rules here only the upper bound is proved.

The automata are PaperLib's (`PaperLib/Computability/Automata/Pushdown.lean`, AI-written and
agent-reviewed only; the definitions used were read: a deterministic pushdown automaton looks at
its state and the top of its stack and either moves without reading or reads one symbol, with
one stack operation; a word is accepted when some run reads all of it and stops in an accepting
state; `Language.IsDeterministicContextFree` asks for finitely many states and stack symbols).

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

/-- The states: waiting for a chord (with a flag: the pile is exactly the tonic chord), or holding
a chord `x` while it settles the pile. -/
inductive St
  | idle (closed : Bool)
  | pending (x : Chord)
  deriving DecidableEq, Fintype

open Computability

/-- The pile as a deterministic pushdown automaton. -/
def machine (pop : Bool) (k : Key) : DeterministicPushdownAutomaton Chord St Chord where
  start := .idle false
  accept
    | .idle b => b
    | .pending _ => false
  step
    | .idle _, _ => .inr fun x => (.pending x, .stay)
    | .pending x, none => .inl (.idle (decide (x = k.tonicChord)), .push x)
    | .pending x, some s =>
        if (dep pop k s x).isSome then .inl (.pending x, .pop) else .inl (.idle false, .push x)

variable (pop : Bool) (k : Key)

/-- Settling: from `pending x` over the pile `st`, the machine pops what `x` settles and pushes
`x`. -/
theorem steps_settle (x : Chord) (w : List Chord) (st : List Chord) :
    (machine pop k).Steps (.pending x, w, st)
      (.idle (decide (step pop k st x = [k.tonicChord])), w, step pop k st x) := by
  induction st with
  | nil =>
    apply Relation.ReflTransGen.single
    refine DeterministicPushdownAutomaton.Step.eps (op := .push x) ?_ rfl
    simp [machine, step, settle]
  | cons s st ih =>
    by_cases h : (dep pop k s x).isSome
    · refine Relation.ReflTransGen.head (b := (.pending x, w, st)) ?_ ?_
      · refine DeterministicPushdownAutomaton.Step.eps (op := .pop) ?_ rfl
        simp [machine, h]
      · have e : step pop k (s :: st) x = step pop k st x := by simp [step, settle, h]
        rw [e]; exact ih
    · apply Relation.ReflTransGen.single
      have e : step pop k (s :: st) x = x :: s :: st := by simp [step, settle, h]
      refine DeterministicPushdownAutomaton.Step.eps (op := .push x) ?_ (by rw [e]; rfl)
      simp [machine, h, e]

/-- Reading a whole progression from the pile `st`. -/
theorem steps_run (prog : List Chord) (w : List Chord) (st : List Chord) :
    (machine pop k).Steps (.idle (decide (st = [k.tonicChord])), prog ++ w, st)
      (.idle (decide (prog.foldl (step pop k) st = [k.tonicChord])), w,
        prog.foldl (step pop k) st) := by
  induction prog generalizing st with
  | nil => exact Relation.ReflTransGen.refl
  | cons x prog ih =>
    refine Relation.ReflTransGen.head (b := (.pending x, prog ++ w, st)) ?_ ?_
    · exact DeterministicPushdownAutomaton.Step.read (f := fun x => (St.pending x, StackOp.stay))
        (by simp [machine]) rfl
    · exact (steps_settle pop k x _ st).trans (ih _)

/-- A configuration waiting for a chord, with nothing left to read, cannot move. -/
theorem idle_stuck (b : Bool) (st : List Chord) (c : DeterministicPushdownAutomaton.Cfg Chord St Chord) :
    ¬ (machine pop k).Step (.idle b, [], st) c := by
  intro h
  cases h with
  | eps hstep => simp [machine] at hstep

/-- In a deterministic machine, a run that ends where no move is possible continues every other
run from the same start. -/
theorem steps_to_stuck {α Q Γ : Type*} (M : DeterministicPushdownAutomaton α Q Γ)
    {c c₁ c₂ : DeterministicPushdownAutomaton.Cfg α Q Γ}
    (h₁ : M.Steps c c₁) (h₂ : M.Steps c c₂) (hs : ∀ c', ¬ M.Step c₂ c') : M.Steps c₁ c₂ := by
  induction h₁ using Relation.ReflTransGen.head_induction_on generalizing c₂ with
  | refl => exact h₂
  | head hab _ ih =>
    rcases Relation.ReflTransGen.cases_head h₂ with rfl | ⟨c', h1, h2⟩
    · exact absurd hab (hs _)
    · rw [← M.step_deterministic hab h1] at h2
      exact ih h2 hs

/-- **The machine reads exactly the progressions that close.** -/
theorem machine_language :
    (machine pop k).language = {prog : List Chord | Closes pop k prog} := by
  ext prog
  rw [DeterministicPushdownAutomaton.mem_language_iff, DeterministicPushdownAutomaton.accepts_iff]
  change _ ↔ Closes pop k prog
  have run := steps_run pop k prog [] []
  simp only [List.append_nil] at run
  have hstart : (machine pop k).start = .idle (decide (([] : List Chord) = [k.tonicChord])) := by
    simp [machine]
  rw [hstart]
  constructor
  · rintro ⟨q, stk, hrun, hacc⟩
    cases q with
    | pending x => simp [machine] at hacc
    | idle b =>
      have h := steps_to_stuck _ hrun run (idle_stuck pop k _ _)
      rcases Relation.ReflTransGen.cases_head h with e | ⟨c', h1, _⟩
      · simp only [machine] at hacc
        simp only [Prod.mk.injEq, St.idle.injEq] at e
        unfold Closes pileOf
        simpa [hacc] using e.1.symm
      · exact absurd h1 (idle_stuck pop k _ _ _)
  · intro hc
    refine ⟨_, _, run, ?_⟩
    have : prog.foldl (step pop k) [] = [k.tonicChord] := hc
    simp [machine, this]

/-- **Closing progressions form a deterministic context-free language**, in every key, with or
without the pop rules. -/
theorem closes_isDeterministicContextFree :
    Language.IsDeterministicContextFree ({prog : List Chord | Closes pop k prog} : Language Chord) :=
  ⟨inferInstance, St, Chord, inferInstance, inferInstance, inferInstance, inferInstance,
    machine pop k, machine_language pop k⟩

/-- Hence context-free. -/
theorem closes_isContextFree :
    Language.IsContextFree ({prog : List Chord | Closes pop k prog} : Language Chord) :=
  (closes_isDeterministicContextFree pop k).isContextFree

end Progression
