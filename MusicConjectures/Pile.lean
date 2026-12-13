module

public import PaperLib.Computability.Automata.Pushdown
import all PaperLib.Computability.Automata.Pushdown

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
* `machine_language`: the machine accepts exactly the progressions whose pile ends as `[t]`.
* `closes_isDeterministicContextFree`, `closes_isContextFree`: on a finite set of chords, those
  progressions form a deterministic context-free language, for every relation.

So every model of harmony that reads a progression with such a pile, on any note clock and with any
rules, has a deterministic context-free language of closing progressions:
`SyntaxDCFL.lean` (12 notes), `ProgressionClock.lean` (any note clock and generator).

The automata are PaperLib's (`PaperLib/Computability/Automata/Pushdown.lean`, AI-written and
agent-reviewed only; the definitions used were read: a deterministic pushdown automaton looks at
its state and the top of its stack and either moves without reading or reads one symbol, with
one stack operation; a word is accepted when some run reads all of it and stops in an accepting
state; `Language.IsDeterministicContextFree` asks for finitely many states and stack symbols).

## Sources

* J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and
  Computation*, Addison-Wesley, 1979, Ch. 10 (deterministic pushdown automata).
-/

@[expose] public section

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

open Computability

variable [DecidableEq α] (t : α)

/-- The pile as a deterministic pushdown automaton, accepting when the pile is `[t]`. -/
def machine : DeterministicPushdownAutomaton α (St α) α where
  start := .idle false
  accept
    | .idle b => b
    | .pending _ => false
  step
    | .idle _, _ => .inr fun x => (.pending x, .stay)
    | .pending x, none => .inl (.idle (decide (x = t)), .push x)
    | .pending x, some s =>
        if waits s x then .inl (.pending x, .pop) else .inl (.idle false, .push x)

/-- Settling: from `pending x` over the pile `st`, the machine pops what `x` settles and pushes
`x`. -/
theorem steps_settle (x : α) (w : List α) (st : List α) :
    (machine waits t).Steps (.pending x, w, st)
      (.idle (decide (step waits st x = [t])), w, step waits st x) := by
  induction st with
  | nil =>
    apply Relation.ReflTransGen.single
    refine DeterministicPushdownAutomaton.Step.eps (op := .push x) ?_ rfl
    simp [machine, step, settle]
  | cons s st ih =>
    by_cases h : waits s x
    · refine Relation.ReflTransGen.head (b := (.pending x, w, st)) ?_ ?_
      · refine DeterministicPushdownAutomaton.Step.eps (op := .pop) ?_ rfl
        simp [machine, h]
      · have e : step waits (s :: st) x = step waits st x := by simp [step, settle, h]
        rw [e]; exact ih
    · apply Relation.ReflTransGen.single
      have e : step waits (s :: st) x = x :: s :: st := by simp [step, settle, h]
      refine DeterministicPushdownAutomaton.Step.eps (op := .push x) ?_ (by rw [e]; rfl)
      simp [machine, h, e]

/-- Reading a whole progression from the pile `st`. -/
theorem steps_run (prog : List α) (w : List α) (st : List α) :
    (machine waits t).Steps (.idle (decide (st = [t])), prog ++ w, st)
      (.idle (decide (prog.foldl (step waits) st = [t])), w, prog.foldl (step waits) st) := by
  induction prog generalizing st with
  | nil => exact Relation.ReflTransGen.refl
  | cons x prog ih =>
    refine Relation.ReflTransGen.head (b := (.pending x, prog ++ w, st)) ?_ ?_
    · exact DeterministicPushdownAutomaton.Step.read (f := fun x => (St.pending x, StackOp.stay))
        (by simp [machine]) rfl
    · exact (steps_settle waits t x _ st).trans (ih _)

/-- A configuration waiting for a chord, with nothing left to read, cannot move. -/
theorem idle_stuck (b : Bool) (st : List α) (c : DeterministicPushdownAutomaton.Cfg α (St α) α) :
    ¬ (machine waits t).Step (.idle b, [], st) c := by
  intro h
  cases h with
  | eps hstep => simp [machine] at hstep

/-- In a deterministic machine, a run that ends where no move is possible continues every other
run from the same start. -/
theorem steps_to_stuck {β Q Γ : Type*} (M : DeterministicPushdownAutomaton β Q Γ)
    {c c₁ c₂ : DeterministicPushdownAutomaton.Cfg β Q Γ}
    (h₁ : M.Steps c c₁) (h₂ : M.Steps c c₂) (hs : ∀ c', ¬ M.Step c₂ c') : M.Steps c₁ c₂ := by
  induction h₁ using Relation.ReflTransGen.head_induction_on generalizing c₂ with
  | refl => exact h₂
  | head hab _ ih =>
    rcases Relation.ReflTransGen.cases_head h₂ with rfl | ⟨c', h1, h2⟩
    · exact absurd hab (hs _)
    · rw [← M.step_deterministic hab h1] at h2
      exact ih h2 hs

/-- **The machine reads exactly the progressions whose pile ends as `[t]`.** -/
theorem machine_language :
    (machine waits t).language = {prog : List α | pileOf waits prog = [t]} := by
  ext prog
  rw [DeterministicPushdownAutomaton.mem_language_iff, DeterministicPushdownAutomaton.accepts_iff]
  change _ ↔ pileOf waits prog = [t]
  have run := steps_run waits t prog [] []
  simp only [List.append_nil] at run
  have hstart : (machine waits t).start = .idle (decide (([] : List α) = [t])) := by
    simp [machine]
  rw [hstart]
  constructor
  · rintro ⟨q, stk, hrun, hacc⟩
    cases q with
    | pending x => simp [machine] at hacc
    | idle b =>
      have h := steps_to_stuck _ hrun run (idle_stuck waits t _ _)
      rcases Relation.ReflTransGen.cases_head h with e | ⟨c', h1, _⟩
      · simp only [machine] at hacc
        simp only [Prod.mk.injEq, St.idle.injEq] at e
        unfold pileOf
        simpa [hacc] using e.1.symm
      · exact absurd h1 (idle_stuck waits t _ _ _)
  · intro hc
    refine ⟨_, _, run, ?_⟩
    have : prog.foldl (step waits) [] = [t] := hc
    simp [machine, this]

/-- **Closing progressions form a deterministic context-free language**, on any finite set of
chords, for any relation of waiting. -/
theorem closes_isDeterministicContextFree [Fintype α] :
    Language.IsDeterministicContextFree
      ({prog : List α | pileOf waits prog = [t]} : Language α) :=
  ⟨inferInstance, St α, α, inferInstance, inferInstance, inferInstance, inferInstance,
    machine waits t, machine_language waits t⟩

/-- Hence context-free. -/
theorem closes_isContextFree [Fintype α] :
    Language.IsContextFree ({prog : List α | pileOf waits prog = [t]} : Language α) :=
  (closes_isDeterministicContextFree waits t).isContextFree

end Pile
