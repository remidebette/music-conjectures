module

public import PaperLib.Computability.Automata.PushdownAutomata
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Set.Finite.Basic

/-!
# A pile of waiting chords, on any set of chords, is a deterministic pushdown reading

The pile of `Progression.lean` does not depend on what the chords are: only on which chord may wait
for which. This file states it once, for any type `α` of chords and any relation `waits y x`
("`y` may wait for, and be settled by, the later `x`"):

* `settle waits x st`: `x` settles the top of the pile `st` as long as the top may wait for it;
* `step`: then `x` waits on top; `pileOf`: the pile after a whole progression;
* `machine waits t`: a deterministic pushdown automaton whose stack is the pile, accepting when the
  pile is exactly `[t]` (`t`, the tonic chord: the progression closes).

**Statements.**
* `machine_accepts`: the machine accepts exactly the progressions whose pile ends as `[t]`.
* `closes_isDeterministicContextFree`, `closes_isContextFree`: on a finite set of chords, those
  progressions form a deterministic context-free language, for every relation.

So every model of harmony that reads a progression with such a pile, on any note clock and with any
rules, has a deterministic context-free language of closing progressions:
`SyntaxDCFL.lean` (12 notes), `ProgressionClock.lean` (any note clock and generator).

The automata are PaperLib's (`PaperLib/Computability/Automata/PushdownAutomata.lean`, release
v4.37.0, AI-written and agent-reviewed): a pushdown automaton looks at its state and the top of
its stack, pops it, and pushes a word, reading one symbol or none; a word is accepted when some
run reads all of it and stops in an accepting state. PaperLib proves that a language accepted by
one with finitely many states, stack symbols and moves is context-free
(`Language.IsPDARecognizable.isContextFree`). Determinism (`PushdownAutomaton.IsDeterministic`:
at most one move from each configuration) and deterministic context-free languages
(`Language.IsDeterministicContextFree`) are defined here, as Hopcroft and Ullman do.

## Sources

* J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and
  Computation*, Addison-Wesley, 1979, Ch. 10, §10.1, p. 234 (deterministic pushdown automata).
-/

@[expose] public section

/-! ## Deterministic pushdown automata -/

namespace Language.PushdownAutomaton

variable {β Q Γ : Type*}

/-- A pushdown automaton is **deterministic** when, in each state and with each top of stack, it
has at most one move for each input (or none read), and no move reading a symbol when it has a
move reading none (Hopcroft and Ullman, §10.1, p. 234). -/
def IsDeterministic (P : PushdownAutomaton β Q Γ) : Prop :=
  ∀ q g, (∀ a, (P.step q a g).Subsingleton) ∧
    ((P.step q none g).Nonempty → ∀ a, P.step q (some a) g = ∅)

variable {P : PushdownAutomaton β Q Γ}

/-- A deterministic automaton has at most one move from each configuration. -/
theorem IsDeterministic.step_unique (hP : P.IsDeterministic) {c c₁ c₂ : Q × List β × List Γ}
    (h₁ : P.Step c c₁) (h₂ : P.Step c c₂) : c₁ = c₂ := by
  cases h₁ with
  | eps h =>
    cases h₂ with
    | eps h' => cases (hP _ _).1 none h h'; rfl
    | read h' => simp [(hP _ _).2 ⟨_, h⟩] at h'
  | read h =>
    cases h₂ with
    | eps h' => simp [(hP _ _).2 ⟨_, h'⟩] at h
    | read h' => cases (hP _ _).1 _ h h'; rfl

/-- In a deterministic automaton, a run that ends where no move is possible continues every other
run from the same start. -/
theorem IsDeterministic.steps_of_stuck (hP : P.IsDeterministic) {c c₁ c₂ : Q × List β × List Γ}
    (h₁ : P.Steps c c₁) (h₂ : P.Steps c c₂) (hs : ∀ c', ¬ P.Step c₂ c') : P.Steps c₁ c₂ := by
  rw [PushdownAutomaton.steps_def] at *
  induction h₁ using Relation.ReflTransGen.head_induction_on generalizing c₂ with
  | refl => exact h₂
  | head hab _ ih =>
    rcases Relation.ReflTransGen.cases_head h₂ with rfl | ⟨c', h1, h2⟩
    · exact absurd hab (hs _)
    · rw [hP.step_unique hab h1] at ih
      exact ih h2 hs

end Language.PushdownAutomaton

/-- A language is **deterministic context-free** when a deterministic pushdown automaton with
finitely many states and stack symbols accepts it by final state. -/
def Language.IsDeterministicContextFree {β : Type*} (L : Language β) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (P : Language.PushdownAutomaton β Q Γ),
    P.IsDeterministic ∧ P.accepts = L

/-- Over a finite alphabet, a deterministic context-free language is context-free (through
PaperLib's `Language.IsPDARecognizable.isContextFree`). -/
theorem Language.IsDeterministicContextFree.isContextFree {β : Type*} [Finite β]
    {L : Language β} (hL : L.IsDeterministicContextFree) : L.IsContextFree := by
  obtain ⟨Q, Γ, _, _, P, hP, rfl⟩ := hL
  refine Language.IsPDARecognizable.isContextFree ?_
  rw [Language.isPDARecognizable_def]
  exact ⟨Q, Γ, inferInstance, inferInstance, P, fun q a g => Set.Subsingleton.finite ((hP q g).1 a), rfl⟩

namespace Pile

variable {α : Type} (waits : α → α → Bool)

/-- Settle the top of the pile (head of the list) by `x`, as long as the top may wait for `x`. -/
def settle (x : α) : List α → List α
  | [] => []
  | s :: st => if waits s x then settle x st else s :: st

/-- One chord read: settle what it can, then wait on top. -/
def step (st : List α) (x : α) : List α := x :: settle waits x st

/-- The pile after reading a whole progression, top first. -/
def pileOf (prog : List α) : List α := prog.foldl (step waits) []


/-! ## Renaming the chords -/

/-- If renaming the chords by `f` keeps the relation, it commutes with settling. -/
theorem settle_map {β : Type} (waits' : β → β → Bool) (f : α → β)
    (hf : ∀ y x, waits' (f y) (f x) = waits y x) (x : α) (st : List α) :
    settle waits' (f x) (st.map f) = (settle waits x st).map f := by
  induction st with
  | nil => rfl
  | cons s st ih =>
    simp only [List.map_cons, settle, hf]
    split <;> simp [ih]

/-- **Renaming the chords** by a map that keeps the relation renames the pile: transposing, or
reading the chords of one model as those of another. -/
theorem pileOf_map {β : Type} (waits' : β → β → Bool) (f : α → β)
    (hf : ∀ y x, waits' (f y) (f x) = waits y x) (prog : List α) :
    pileOf waits' (prog.map f) = (pileOf waits prog).map f := by
  suffices h : ∀ st : List α, (prog.map f).foldl (step waits') (st.map f) =
      (prog.foldl (step waits) st).map f from h []
  induction prog with
  | nil => intro st; rfl
  | cons x prog ih =>
    intro st
    simp only [List.map_cons, List.foldl_cons]
    rw [← ih]
    simp [step, settle_map waits waits' f hf]

/-- The states: waiting for a chord (with a flag: the pile is exactly `[t]`), or holding a chord
`x` while it settles the pile. -/
inductive St (α : Type)
  | idle (closed : Bool)
  | pending (x : α)
  deriving DecidableEq

instance [Fintype α] : Fintype (St α) :=
  Fintype.ofEquiv (Bool ⊕ α)
    ⟨fun | .inl b => .idle b | .inr x => .pending x,
     fun | .idle b => .inl b | .pending x => .inr x,
     fun | .inl _ => rfl | .inr _ => rfl,
     fun | .idle _ => rfl | .pending _ => rfl⟩

open Language

variable [DecidableEq α] (t : α)

/-- The pile as a pushdown automaton, accepting when the pile is `[t]`. Its stack is the pile
over a bottom marker `none`. -/
def machine : PushdownAutomaton α (St α) (Option α) where
  start := .idle false
  initStack := none
  accept := {.idle true}
  step
    | .idle _, some x, g => {(.pending x, [g])}
    | .idle _, none, _ => ∅
    | .pending _, some _, _ => ∅
    | .pending x, none, none => {(.idle (decide (x = t)), [some x, none])}
    | .pending x, none, some s =>
        if waits s x then {(.pending x, [])} else {(.idle false, [some x, some s])}

/-- The stack of the machine holding the pile `st`. -/
def enc (st : List α) : List (Option α) := st.map some ++ [none]

/-- The machine is deterministic. -/
theorem machine_isDeterministic : (machine waits t).IsDeterministic := by
  intro q g
  refine ⟨fun a => ?_, fun hε a => ?_⟩
  · rcases q with b | x <;> rcases a with _ | a <;> rcases g with _ | s <;>
      simp only [machine] <;> try split
    all_goals simp
  · rcases q with b | x <;> simp_all [machine]

/-- Settling: from `pending x` over the pile `st`, the machine pops what `x` settles and pushes
`x`. -/
theorem steps_settle (x : α) (w : List α) (st : List α) :
    (machine waits t).Steps (.pending x, w, enc st)
      (.idle (decide (step waits st x = [t])), w, enc (step waits st x)) := by
  rw [PushdownAutomaton.steps_def]
  induction st with
  | nil =>
    apply Relation.ReflTransGen.single
    have := PushdownAutomaton.Step.eps (P := machine waits t) (w := w) (s := [])
      (q := .pending x) (g := none) (q' := .idle (decide (x = t))) (γ := [some x, none])
      (by simp [machine])
    simpa [step, settle, enc] using this
  | cons s st ih =>
    by_cases h : waits s x
    · refine Relation.ReflTransGen.head (b := (St.pending x, w, enc st)) ?_ ?_
      · have := PushdownAutomaton.Step.eps (P := machine waits t) (w := w) (s := enc st)
          (q := .pending x) (g := some s) (q' := .pending x) (γ := []) (by simp [machine, h])
        simpa [enc] using this
      · have e : step waits (s :: st) x = step waits st x := by simp [step, settle, h]
        rw [e]; exact ih
    · apply Relation.ReflTransGen.single
      have := PushdownAutomaton.Step.eps (P := machine waits t) (w := w) (s := enc st)
        (q := .pending x) (g := some s) (q' := .idle false) (γ := [some x, some s])
        (by simp [machine, h])
      simpa [step, settle, h, enc] using this

/-- Reading one chord: the machine holds it, the stack unchanged. -/
theorem step_read (b : Bool) (x : α) (w : List α) (st : List α) :
    (machine waits t).Step (.idle b, x :: w, enc st) (.pending x, w, enc st) := by
  cases st with
  | nil =>
    simpa [enc] using PushdownAutomaton.Step.read (P := machine waits t) (w := w) (s := [])
      (q := .idle b) (a := x) (g := none) (q' := .pending x) (γ := [none]) (by simp [machine])
  | cons s st =>
    simpa [enc] using PushdownAutomaton.Step.read (P := machine waits t) (w := w)
      (s := enc st) (q := .idle b) (a := x) (g := some s) (q' := .pending x) (γ := [some s])
      (by simp [machine])

/-- Reading a whole progression from the pile `st`. -/
theorem steps_run (prog : List α) (w : List α) (st : List α) :
    (machine waits t).Steps (.idle (decide (st = [t])), prog ++ w, enc st)
      (.idle (decide (prog.foldl (step waits) st = [t])), w,
        enc (prog.foldl (step waits) st)) := by
  rw [PushdownAutomaton.steps_def]
  induction prog generalizing st with
  | nil => exact Relation.ReflTransGen.refl
  | cons x prog ih =>
    refine Relation.ReflTransGen.head (b := (St.pending x, prog ++ w, enc st)) ?_ ?_
    · exact step_read waits t _ x _ st
    · rw [← PushdownAutomaton.steps_def] at ih ⊢
      exact (steps_settle waits t x _ st).trans (ih _)

/-- A configuration waiting for a chord, with nothing left to read, cannot move. -/
theorem idle_stuck (b : Bool) (stk : List (Option α)) (c : St α × List α × List (Option α)) :
    ¬ (machine waits t).Step (.idle b, [], stk) c := by
  intro h
  cases h with
  | eps hstep => simp [machine] at hstep

/-- **The machine reads exactly the progressions whose pile ends as `[t]`.** -/
theorem machine_accepts :
    (machine waits t).accepts = {prog : List α | pileOf waits prog = [t]} := by
  ext prog
  rw [PushdownAutomaton.mem_accepts_iff]
  change _ ↔ pileOf waits prog = [t]
  have run := steps_run waits t prog [] []
  simp only [List.append_nil] at run
  have hstart : (machine waits t).start = .idle (decide (([] : List α) = [t])) := by
    simp [machine]
  have hinit : [(machine waits t).initStack] = enc [] := rfl
  rw [hstart, hinit]
  constructor
  · rintro ⟨q, hacc, stk, hrun⟩
    obtain rfl : q = .idle true := hacc
    have h := (machine_isDeterministic waits t).steps_of_stuck hrun run (idle_stuck waits t _ _)
    rw [PushdownAutomaton.steps_def] at h
    rcases Relation.ReflTransGen.cases_head h with e | ⟨c', h1, _⟩
    · simp only [Prod.mk.injEq, St.idle.injEq] at e
      unfold pileOf
      simpa using e.1.symm
    · exact absurd h1 (idle_stuck waits t _ _ _)
  · intro hc
    have : prog.foldl (step waits) [] = [t] := hc
    refine ⟨_, ?_, _, run⟩
    simp [machine, this]

/-- **Closing progressions form a deterministic context-free language**, on any finite set of
chords, for any relation of waiting. -/
theorem closes_isDeterministicContextFree [Fintype α] :
    Language.IsDeterministicContextFree
      ({prog : List α | pileOf waits prog = [t]} : Language α) :=
  ⟨St α, Option α, inferInstance, inferInstance, machine waits t,
    machine_isDeterministic waits t, machine_accepts waits t⟩

/-- Hence context-free. -/
theorem closes_isContextFree [Fintype α] :
    Language.IsContextFree ({prog : List α | pileOf waits prog = [t]} : Language α) :=
  (closes_isDeterministicContextFree waits t).isContextFree

end Pile
