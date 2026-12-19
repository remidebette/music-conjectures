module

public import MusicConjectures.Metre.FormReading
public import MusicConjectures.Harmony.LoopRotation
public import MusicConjectures.Grammar.GreedyParse
public import Mathlib.Algebra.Group.Action.Basic

/-!
# What a relation of waiting needs for the results about it

`ProgressionClock.lean` proves things about one rule set, `ProgressionClock.depRel`; other rule
sets read a progression with the same pile (`Pile.lean`), among them Hearsight's
(`WaitingClock.lean`). This file sorts those results by what they use of the rules, and states
each once, for every relation of waiting `dep k y x : Option R` (the rule by which the chord `y`
waits for the later chord `x` in the key `k`, if any) that has the property it needs.

**Nothing.** For every relation: the greedy pile parses exactly the head-final grammar of the
relation (`Pile.greedy_sound`, `Pile.greedy_complete`, `GreedyParse.lean`); closing progressions
form a deterministic context-free language on a finite set of chords
(`Pile.closes_isDeterministicContextFree`, `Pile.lean`); the number of steps of a loop that
settle the chord before them does not depend on where the loop starts (`resolutions_rotate`).

**Stated on intervals** (`OnIntervals`): transposing the key and both chords by the same interval
`t` changes no rule; an interval group `G` acts on keys and chords (`AddAction`, a transposition
`t +ᵥ c`). Then the pile commutes with transposition (`pileOf_vadd`), a progression closes in a
key exactly when its transposition closes in the transposed key (`closes_vadd`), and a loop has
as many resolutions in every key (`resolutions_vadd`).

**Each rule moves the root by its own interval** (`StepsBy`): on a note clock with generator `g`,
every rule `r` that applies places the root of `y` exactly `move r` generators above the root of
`x` (V → I: one generator; IV → V: minus two). Then every settling step whose rule moves by
`±1`, `±2` or `±5` places is a strong root move in the sense of 12tone (`strong_of_stepsBy`; the
strong moves are `ProgressionClock.strong`, `FormReading.lean`).

**Instances.** `ProgressionClock.depRel` is stated on intervals (`ProgressionClock.onIntervals`,
which is `dep_transpose`) and steps by `ProgressionClock.ruleMove` (`ProgressionClock.stepsBy`):
`ProgressionClock.settles_strong` follows (`ProgressionClock.settles_strong_of_steps`), and
`Progression.resolutions` is `resolutions` (`Progression.resolutions_eq`). Hearsight's rules are
the second instance, `WaitingClock.lean`.

**What is not structural.** Which progressions close (the authentic, plagal, modal endings) is a
fact about each rule set, not about these properties: `EndingsByOrder.lean` proves it for
`ProgressionClock`, `WaitingClock.endingsByOrder` for Hearsight's rules.
-/

@[expose] public section

namespace Pile

variable (G : Type*) {κ α R : Type} [AddGroup G] [AddAction G κ] [AddAction G α]

/-- A relation of waiting is **stated on intervals** when transposing the key and both chords by
the same interval changes no rule: it reads intervals, never notes. -/
def OnIntervals (dep : κ → α → α → Option R) : Prop :=
  ∀ (t : G) (k : κ) (y x : α), dep (t +ᵥ k) (t +ᵥ y) (t +ᵥ x) = dep k y x

variable {G}

/-- The Boolean relation the pile reads: `y` may wait for `x` in the key `k`. -/
def waitsOf (dep : κ → α → α → Option R) (k : κ) (y x : α) : Bool := (dep k y x).isSome

variable {dep : κ → α → α → Option R}

/-- **The pile commutes with transposition**, for every relation stated on intervals. -/
theorem pileOf_vadd (h : OnIntervals G dep) (t : G) (k : κ) (prog : List α) :
    pileOf (waitsOf dep (t +ᵥ k)) (prog.map (t +ᵥ ·)) =
      (pileOf (waitsOf dep k) prog).map (t +ᵥ ·) :=
  pileOf_map _ _ _ (fun y x => by simp [waitsOf, h t k y x]) prog

/-- **A progression closes exactly when its transposition closes in the transposed key**, for
every relation stated on intervals and every choice of tonic chord that moves with the key. -/
theorem closes_vadd (h : OnIntervals G dep) (tonic : κ → α)
    (ht : ∀ (t : G) k, tonic (t +ᵥ k) = t +ᵥ tonic k) (t : G) (k : κ) (prog : List α) :
    pileOf (waitsOf dep (t +ᵥ k)) (prog.map (t +ᵥ ·)) = [tonic (t +ᵥ k)] ↔
      pileOf (waitsOf dep k) prog = [tonic k] := by
  rw [pileOf_vadd h, ht, show [t +ᵥ tonic k] = [tonic k].map (t +ᵥ ·) from rfl]
  exact (List.map_injective_iff.2 (AddAction.injective t)).eq_iff

/-! ## Loops -/

/-- How many steps of a loop settle the chord before them, the last chord leading back to the
first (repeated chords left out): `Progression.resolutions` for any relation. -/
def resolutions [DecidableEq α] (dep : κ → α → α → Option R) (k : κ) (l : List α) : ℕ :=
  (l.zip (l.rotate 1)).countP fun p => p.1 ≠ p.2 ∧ (dep k p.1 p.2).isSome

/-- **A loop's resolutions do not depend on where it starts**, for every relation. -/
theorem resolutions_rotate [DecidableEq α] (dep : κ → α → α → Option R) (k : κ) (l : List α)
    (m : ℕ) : resolutions dep k (l.rotate m) = resolutions dep k l := by
  unfold resolutions
  rw [List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate,
    Progression.zip_rotate _ _ (by simp)]
  exact ((l.zip (l.rotate 1)).rotate_perm m).countP_eq _

/-- **A loop has as many resolutions in every key**: transposing the loop and the key keeps the
count, for every relation stated on intervals. -/
theorem resolutions_vadd [DecidableEq α] (h : OnIntervals G dep) (t : G) (k : κ) (l : List α) :
    resolutions dep (t +ᵥ k) (l.map (t +ᵥ ·)) = resolutions dep k l := by
  unfold resolutions
  rw [← List.map_rotate, List.zip_map, List.countP_map]
  congr 1
  funext p
  simp [h t k, (AddAction.injective t).eq_iff]

/-! ## Moves of the root -/

variable {n : ℕ}

/-- **Each rule moves the root by its own interval**: on a note clock with generator `g`, whenever
the rule `r` applies, the root of `y` is `move r` generators above the root of `x`. -/
def StepsBy (g : ZMod n) (root : α → ZMod n) (dep : κ → α → α → Option R) (move : R → ℤ) :
    Prop :=
  ∀ k y x r, dep k y x = some r → root y - root x = ProgressionClock.iv g (move r)

/-- The moves of the chain that are strong in the sense of 12tone: `±1`, `±2`, `±5` places. -/
def strongMoves : List ℤ := [1, -1, 2, -2, 5, -5]

/-- **Settling steps by rules of strong moves are strong**, for every relation whose rules each
move the root by their own interval. -/
theorem strong_of_stepsBy {g : ZMod n} {root : α → ZMod n} {move : R → ℤ}
    (hs : StepsBy g root dep move) {k : κ} {y x : α} {r : R} (h : dep k y x = some r)
    (hm : move r ∈ strongMoves) : ProgressionClock.strong g (root x) (root y) = true := by
  unfold ProgressionClock.strong
  rw [hs k y x r h, List.contains_iff_mem]
  exact List.mem_map_of_mem hm

end Pile

/-! ## The rules of `ProgressionClock` as an instance -/

namespace ProgressionClock

open Progression (Quality Mode Rule Family)

variable {n : ℕ} (g : ZMod n)

/-- Transposition as an action of the intervals on chords. -/
instance : AddAction (ZMod n) (Chord n) where
  vadd t c := ⟨t + c.root, c.q⟩
  zero_vadd c := by cases c; simp [HVAdd.hVAdd]
  add_vadd s t c := by cases c; simp [HVAdd.hVAdd, add_assoc]

/-- Transposition as an action of the intervals on keys. -/
instance : AddAction (ZMod n) (Key n) where
  vadd t k := ⟨t + k.tonic, k.mode⟩
  zero_vadd k := by cases k; simp [HVAdd.hVAdd]
  add_vadd s t k := by cases k; simp [HVAdd.hVAdd, add_assoc]

theorem vadd_chord (t : ZMod n) (c : Chord n) : t +ᵥ c = c.transpose t := by
  simp [HVAdd.hVAdd, VAdd.vadd, Chord.transpose, add_comm]

theorem vadd_key (t : ZMod n) (k : Key n) : t +ᵥ k = k.transpose t := by
  simp [HVAdd.hVAdd, VAdd.vadd, Key.transpose, add_comm]

/-- **The rules of `ProgressionClock` are stated on intervals** (`dep_transpose`). -/
theorem onIntervals (pop : Bool) : Pile.OnIntervals (ZMod n) fun k y x => dep g pop k y x :=
  fun t k y x => by simp only [vadd_chord, vadd_key, dep_transpose]

theorem waitsOf_eq (pop : Bool) (k : Key n) : Pile.waitsOf (fun k y x => dep g pop k y x) k =
    waits g pop k := rfl

/-- How many generators each rule moves the root: V → I, ii → V and the diatonic fifth one;
vii° → I five (the leading tone); the tritone substitute and ♭VI → V minus five; IV → V, ♭VII → I
and ♭VI → ♭VII minus two; IV → I and ♭VII → IV minus one; II → IV three; V → IV two; a
prolongation none. -/
def ruleMove : Rule → ℤ
  | .prolongation => 0
  | .appliedDominant | .diatonicFifth | .twoBeforeFive => 1
  | .leadingTone => 5
  | .tritoneSub | .flatSixFive | .phrygianTwo => -5
  | .fourFive | .subtonic | .flatSixFlatSeven => -2
  | .plagal | .flatSevenFour => -1
  | .lydianTwoFour => 3
  | .bluesFiveFour => 2

/-- Closes one branch of `stepsBy`: the condition gives `d`, or `rx` and `ry`. -/
local macro "move" c:ident : tactic => `(tactic| first
  | (obtain ⟨e, -⟩ := $c; rw [e]; rfl)
  | (obtain ⟨e1, -, e2, -⟩ := $c; rw [e1, e2, iv_sub]; rfl)
  | (obtain ⟨e1, e2, -⟩ := $c; rw [e1, e2, iv_sub]; rfl))

/-- **Each rule of `ProgressionClock` moves the root by `ruleMove`**, on every clock and for
every generator. -/
theorem stepsBy (pop : Bool) :
    Pile.StepsBy g Chord.root (fun k y x => dep g pop k y x) ruleMove := by
  rintro ⟨t, m⟩ ⟨ry, qy⟩ ⟨rx, qx⟩ r h
  simp only [dep] at h ⊢
  rw [show ry - rx = (ry - t) - (rx - t) by ring] at h ⊢
  generalize ry - t = a at h ⊢
  generalize rx - t = b at h ⊢
  unfold depRel at h
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; move c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; move c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; move c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; move c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; move c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; move c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; move c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; move c
  rcases Progression.ite_eq_some_cases h with ⟨-, h⟩ | ⟨-, h⟩
  swap
  · cases h
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; move c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; move c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; move c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; move c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; move c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; move c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; move c
  cases h

/-- `settles_strong` again, from the moves of the rules: every settling step other than a
prolongation (no move) and the pop II → IV (three places) is a strong root move. -/
theorem settles_strong_of_steps (pop : Bool) (k : Key n) (y x : Chord n) (r : Rule)
    (h : dep g pop k y x = some r) (h0 : r ≠ .prolongation) (h1 : r ≠ .lydianTwoFour) :
    strong g x.root y.root = true :=
  Pile.strong_of_stepsBy (stepsBy g pop) (dep := fun k y x => dep g pop k y x) h
    (by cases r <;> simp_all [ruleMove, Pile.strongMoves])

end ProgressionClock

namespace Progression

/-- The resolutions of `Progression.lean` are the general count for its relation. -/
theorem resolutions_eq (pop : Bool) (k : Key) (l : List Chord) :
    resolutions pop k l = Pile.resolutions (fun k y x => dep pop k y x) k l := rfl

end Progression
