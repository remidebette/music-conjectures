module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.LinearCombination
public import KnownResults.Combinatorics.Enumerative.TransferMatrix
public import MusicConjectures.Regions.Data.HexOneTwoData

/-!
# Hexagonal pads, steps 1 and 2: the count read by a machine, and its closed form

Hexagonal pads with steps 1 and 2: the note of the pad `(a, b)` is `a + 2b` on a note clock of
`m` notes, and a pad touches `(a ± 1, b)`, `(a, b ± 1)` and `±(1, 1)`. A *region* is a connected
set of pads with every note once; the question (MathOverflow 92966) counts them up to
translation. Source: MathOverflow question 92966 (D. Feldman, 2012),
https://mathoverflow.net/questions/92966; the count, the formula and the proof on paper are this
repository's own, in `notes/problems/mo-92966.md`, section "Hexagonal pads, steps 1 and 2: the
count follows a recurrence of order 13", computed by `scripts/hex12_automaton.py`.

This file is the finite half of that proof (the machine of step 3, and steps 4 and 5 of the
note), independent of regions.

* **The machine** (`St`, `step`, `accepting`, `machine`). Read a region along the values
  `a + 2b`, one letter a value: no cell, or a cell at one of three places counted from where it
  would touch the last cell (`Letter`). The machine keeps a window of the last three values,
  with the row of each cell counted from the last one and which cells are already joined
  (`pieces`), as `scripts/hex12_automaton.py` does; `none` is the dead state. It reaches 29
  states; `codes` numbers them and `code_qstep` checks, in the kernel, that the numbered
  machine `qDFA` moves as `machine` does.
* **The count** (`hexCount m`): the words of length `3 m` on the four letters that the machine
  accepts, whose first letter is a cell, and with exactly one cell among the values `r`,
  `m + r`, `2 m + r` for each `r < m` (every note once: the values of a region lie in
  `0, ..., 3 m - 1` once its lowest value is `0`).
* **The three stretches side by side** (`tri`, `hexCount_eq_tri`, `hexCount_succ`). The script
  reads the stretches `0 .. m - 1`, `m .. 2 m - 1`, `2 m .. 3 m - 1` side by side and guesses the
  states where the second and the third start. Here nothing is guessed: the state of `tri` is
  the state of the first stretch and, for the second and the third, the map that sends each
  state to where the machine goes from it on the part read (`TriSt`); the whole word is accepted
  when the third map, after the second, after the first state, accepts (`tri_accepts`). Words
  and three-stretch words correspond one to one (`toWord`). So `hexCount (n + 1)` is the number
  of words of length `n` that `tri` accepts from one state (`hexCount_succ`), an entry of a power
  of its transfer matrix (`hexCount_succ_eq_transfer`).
* **A certificate checked by the kernel** (`HexOneTwoData`, printed by
  `scripts/hex12_certificate.py`). From that state, 142 states of `tri` can be reached that are
  not dead for an evident reason (`Dead`: nothing reachable from the first stretch leads,
  through the two maps, to a state that can still accept; dead states stay dead and count
  nothing, `countFrom_dead`). `nxt_ok` checks their moves, `V_succ` the numbers `V n i` of words
  of length `n ≤ 14` they accept, and `V_rec` that `V 12` is a combination of `V 0, ..., V 11`.
  Then every one of them follows one recurrence of order 12 for every length (`countFrom_rec`).
* **The recurrence and the closed form.** `hexCount_isSolution`: `hexCount (n + 1)` follows
  `hexRec`, of order 12, whose characteristic polynomial is
  `(x⁵ - x⁴ - x³ - 2x² + 1)(x² - x - 1)(x - 1)(x² + x + 1)²`. The note's recurrence of order 13,
  `(x⁵ - x⁴ - x³ - 2x² + 1)(x² - x - 1)(x³ - 1)²`, is that one times `x - 1`, so it holds as
  well; order 12 is enough because the slopes of `c` below add up to zero over a period. `hexCount_eq`: for
  `m ≥ 4`, `hexCount m = A m - Lucas m + c m`, with `A` (10, 36, 69, 116, 247 for `m` = 4 to 8,
  then `A (m + 5) = A (m + 4) + A (m + 3) + 2 A (m + 2) - A m`, `hexA`), the Lucas numbers
  (`lucas`) and `c m` = `(2 m + 13) / 3`, `-4`, `-2 m / 3` as `m ≡ 1, 2, 0` mod 3 (`hexC`): the
  formula follows `hexRec` too (`formula_isSolution`) and both agree for `m` = 4 to 15
  (`LinearRecurrence.eq_iff_eqOn_range_order`). On 12 notes, 3320 (`hexCount_twelve`).

Sources (the transfer-matrix method, with the pieces of the part read kept in the state):
- R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  Thm 4.7.1 (walks counted by the powers of a matrix) and Thm 4.1.1 (linear recurrences);
- R. C. Read, "Contributions to the cell growth problem", Canad. J. Math. 14 (1962), Theorem 1
  (§2, pp. 3-5), and the labels that say which cells of the last column are joined (§4,
  pp. 7-8);
- D. Zeilberger, "Symbol-crunching with the transfer-matrix method in order to count skinny
  physical creatures", Integers 0 (2000), #A9, §7.1, pp. 13-15.
The machine on a cylinder three points round, joined in a helix, and the maps in place of
guessed states are this file's own.

Reused: Mathlib's `DFA` and `LinearRecurrence` (`IsSolution`, `solSpace`,
`eq_iff_eqOn_range_order`), `List.ofFn_mul`, `Fin.consEquiv`, `Finset.card_bij`; `DFA.countFrom`,
`DFA.countFrom_succ`, `DFA.countFrom_eq`, `DFA.transferMatrix`
(`KnownResults/Combinatorics/Enumerative/TransferMatrix.lean`). Neither Mathlib, PaperLib nor
Tau Ceti has the Lucas numbers (`lucas` is defined here) or `DFA.evalFrom_append` (here).

## Stage 2 (not started): words are regions

To count regions, `hexCount m` must be shown to be the number of connected domains of
`noteLattice m 1 2` for the hexagonal touching (`Regions.Periodic.hexGrid`) up to translation,
as `card_gDomClass` (`StepsOneTwoGrid`) does for square pads with `Hyp`.
1. A region, moved so that its lowest value `a + 2b` is `0`, has one cell for each of `m`
   values in `0, ..., 3 m - 1`, different mod `m`; its word lists, value by value, whether there
   is a cell and its row counted from the last cell.
2. The key lemma (step 2 of the note): two cells of a region whose values are 1, 2 or 3 apart
   are where touching cells would be, or one turn of `(2, -1)` away. The note proves it with
   the Jordan curve theorem, which Mathlib lacks in a usable form; here it is to be proved by
   induction along the word, on the machine that keeps exact rows: a word that leaves the 23
   states from which a region can still be completed never comes back to them
   (`scripts/hex12_automaton.py --invariant`, checked up to 8 turns apart; cells further apart
   need their own argument).
3. With it, the window of `machine` is exact: the word of a region is accepted, an accepted word
   gives back a region, and translates give one word. Then `Nat.card (GDomClass ...) = hexCount m`.
-/

@[expose] public section

namespace HexOneTwo

open Finset

/-! ### The machine that reads a region along one line -/

/-- A letter: no cell (`none`), or a cell at place `i - 1` (`some i`) from where it would touch
the last cell. -/
abbrev Letter := Option (Fin 3)

/-- A cell of the window: its row, counted from the row of the last cell, and its piece. -/
abbrev Cell := ℤ × ℕ

/-- A state of the machine: before the first cell, after the region is complete, or a window
of the last three values (each with a cell or not). -/
inductive St where
  | start
  | done
  | win (c₀ c₁ c₂ : Option Cell)
  deriving DecidableEq

/-- Rows between two touching cells whose values are `d` apart (`d` = 1, 2 or 3). -/
def rowsApart (d : ℕ) : ℤ := if d = 1 then 0 else 1

/-- The pieces of the cells of a window, in order. -/
def pieces (c₀ c₁ c₂ : Option Cell) : List ℕ := [c₀, c₁, c₂].filterMap (Option.map Prod.snd)

/-- A window put in normal form: rows counted from the last cell, pieces numbered in order of
appearance. -/
def norm (c₀ c₁ c₂ : Option Cell) : St :=
  let last : ℤ := (([c₀, c₁, c₂].filterMap id).getLast?.map Prod.fst).getD 0
  let names := (pieces c₀ c₁ c₂).eraseDups
  let f : Option Cell → Option Cell := Option.map fun c => (c.1 - last, names.idxOf c.2)
  .win (f c₀) (f c₁) (f c₂)

/-- The row of the last cell of a window, and how many values before the next one it is. -/
def lastRowGap (c₀ c₁ c₂ : Option Cell) : ℤ × ℕ :=
  match c₂, c₁, c₀ with
  | some c, _, _ => (c.1, 1)
  | none, some c, _ => (c.1, 2)
  | none, none, some c => (c.1, 3)
  | none, none, none => (0, 1)

/-- How many turns of `(2, -1)` a new cell in row `row` is from where a cell touching `c`
(`d` values before it) would be. -/
def turns (row : ℤ) (c : Cell) (d : ℕ) : ℤ := row - c.1 - rowsApart d

/-- A new cell at place `p - 1` after a window. -/
def stepWin (c₀ c₁ c₂ : Option Cell) (p : Fin 3) : Option St :=
  let rd := lastRowGap c₀ c₁ c₂
  let row := rd.1 + rowsApart rd.2 + ((p : ℤ) - 1)
  let w : List (Option Cell × ℕ) := [(c₀, 3), (c₁, 2), (c₂, 1)]
  let far := w.any fun cd => cd.1.any fun c => decide (1 < (turns row c cd.2).natAbs)
  let joined : ℕ → Bool := fun π =>
    w.any fun cd => cd.1.any fun c => c.2 == π && turns row c cd.2 == 0
  let ps := pieces c₀ c₁ c₂
  let fresh := ps.foldr max 0 + 1
  let relabel : ℕ → ℕ := fun π => if joined π then fresh else π
  let c₁' := c₁.map fun c => (c.1, relabel c.2)
  let c₂' := c₂.map fun c => (c.1, relabel c.2)
  let new : Option Cell := some (row, fresh)
  if far then none
  else if ps.all fun π => (pieces c₁' c₂' new).contains (relabel π) then some (norm c₁' c₂' new)
  else none

/-- One more value. `none` when no region can follow. -/
def step : St → Letter → Option St
  | .start, none => some .start
  | .start, some p => if p = 1 then some (.win none none (some (0, 0))) else none
  | .done, none => some .done
  | .done, some _ => none
  | .win c₀ c₁ c₂, none =>
    if pieces c₁ c₂ none = [] then
      if (pieces c₀ c₁ c₂).eraseDups.length = 1 then some .done else none
    else if (pieces c₀ c₁ c₂).all fun π => (pieces c₁ c₂ none).contains π then
      some (norm c₁ c₂ none)
    else none
  | .win c₀ c₁ c₂, some p => stepWin c₀ c₁ c₂ p

/-- The states where the word read is a region: done, or a window of one piece. -/
def accepting : St → Bool
  | .start => false
  | .done => true
  | .win c₀ c₁ c₂ => (pieces c₀ c₁ c₂).eraseDups.length == 1

/-- The machine, with `none` for the dead state. -/
def machine : DFA Letter (Option St) where
  step s x := s.bind (step · x)
  start := some .start
  accept := {s | s.any accepting}

instance : DecidablePred (· ∈ machine.accept) := fun s =>
  inferInstanceAs (Decidable (s.any accepting = true))

/-! ### The same machine on thirty numbered states -/

/-- The 29 states the machine reaches, and the dead state (number 29). -/
def codes : List (Option St) := [
  some .start,
  some (.win (some (-1, 0)) (some (-1, 0)) (some (0, 0))),
  some (.win (some (-1, 0)) (some (0, 0)) (some (0, 0))),
  some (.win (some (-1, 0)) (some (0, 0)) none),
  some (.win (some (-1, 0)) (some (0, 1)) none),
  some (.win (some (-1, 0)) none (some (0, 0))),
  some (.win (some (-2, 0)) (some (-1, 0)) (some (0, 1))),
  some (.win (some (-2, 0)) (some (-1, 1)) (some (0, 1))),
  some (.win (some (-2, 0)) (some (-1, 1)) (some (0, 2))),
  some (.win (some (-2, 0)) none (some (0, 1))),
  some (.win (some (0, 0)) (some (-1, 1)) (some (0, 0))),
  some (.win (some (0, 0)) (some (-1, 1)) (some (0, 1))),
  some (.win (some (0, 0)) (some (-1, 1)) (some (0, 2))),
  some (.win (some (0, 0)) (some (0, 0)) (some (0, 0))),
  some (.win (some (0, 0)) (some (0, 0)) none),
  some (.win (some (0, 0)) (some (1, 0)) (some (0, 1))),
  some (.win (some (0, 0)) (some (1, 1)) (some (0, 0))),
  some (.win (some (0, 0)) (some (1, 1)) (some (0, 2))),
  some (.win (some (0, 0)) none (some (0, 0))),
  some (.win (some (0, 0)) none (some (0, 1))),
  some (.win (some (0, 0)) none none),
  some (.win (some (1, 0)) (some (0, 1)) none),
  some (.win none (some (-1, 0)) (some (0, 0))),
  some (.win none (some (-1, 0)) (some (0, 1))),
  some (.win none (some (0, 0)) (some (0, 0))),
  some (.win none (some (0, 0)) none),
  some (.win none (some (1, 0)) (some (0, 1))),
  some (.win none none (some (0, 0))),
  some .done,
  none]

/-- The state numbered `i`. -/
def code (i : Fin 30) : Option St := codes.getD i none

/-- The moves of the numbered machine, for the letters none, place -1, place 0, place 1. -/
def moves : List (List ℕ) := [
  [0, 29, 27, 29], [3, 15, 2, 6], [14, 29, 13, 1], [20, 18, 5, 29], [29, 19, 29, 29],
  [25, 26, 24, 23], [4, 16, 2, 29], [29, 15, 29, 29], [29, 17, 29, 29], [29, 26, 29, 29],
  [4, 29, 2, 7], [29, 29, 29, 6], [29, 29, 29, 8], [14, 29, 13, 1], [20, 19, 5, 9],
  [21, 29, 29, 10], [21, 29, 29, 11], [29, 29, 29, 12], [25, 29, 24, 22], [29, 29, 29, 23],
  [28, 29, 27, 29], [29, 29, 29, 9], [3, 15, 2, 6], [4, 17, 2, 8], [14, 29, 13, 1],
  [20, 19, 5, 9], [21, 29, 29, 12], [25, 26, 24, 23], [28, 29, 29, 29], [29, 29, 29, 29]]

/-- The number of a letter in `moves`. -/
def letterIdx : Letter → ℕ
  | none => 0
  | some p => p + 1

/-- `moves`, packed five bits a move (the move of state `i` by letter `l` at `4 i + l`), so that
the kernel reads a move in a few steps. -/
def movesPacked : ℕ :=
  3881804887013202720465735134319728497099316812173077649860461160219859836591456026660961770315537594287236537930700416779152111841423459530956828703553658874253695816095849559027616

/-- One move of the numbered machine. -/
def qstep (i : Fin 30) (x : Letter) : Fin 30 :=
  Fin.ofNat 30 ((movesPacked >>> (5 * (4 * i + letterIdx x))) % 32)

theorem qstep_eq_moves : ∀ (i : Fin 30) (x : Letter),
    (qstep i x : ℕ) = (moves.getD i []).getD (letterIdx x) 29 := by
  decide +kernel

/-- The numbered machine moves as the machine. -/
theorem code_qstep : ∀ (i : Fin 30) (x : Letter),
    machine.step (code i) x = code (qstep i x) := by
  decide +kernel

/-- The numbered states that accept. -/
def acceptQ (i : Fin 30) : Bool := (code i).any accepting

/-- The numbered machine. -/
def qDFA : DFA Letter (Fin 30) where
  step := qstep
  start := 0
  accept := {i | acceptQ i}

theorem code_evalFrom (i : Fin 30) (l : List Letter) :
    machine.evalFrom (code i) l = code (qDFA.evalFrom i l) := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    rw [DFA.evalFrom_cons, DFA.evalFrom_cons, code_qstep]
    exact ih _

theorem code_zero : code 0 = some .start := rfl

theorem machine_accepts_iff (l : List Letter) :
    machine.eval l ∈ machine.accept ↔ qDFA.eval l ∈ qDFA.accept := by
  show machine.evalFrom (some .start) l ∈ _ ↔ _
  rw [← code_zero, code_evalFrom]
  rfl

/-! ### Which states reach which, which can still accept -/

/-- The states reachable from `i`, as a mask (each state reaches itself). Every window state
reaches every state but `start`; from the windows 8, 12, 17 (a piece two rows below, out of reach)
and 9, 21, 26 only a few states can be reached. -/
def reachMask (i : Fin 30) : ℕ :=
  if i.val = 0 then 1073741823  -- all
  else if i.val = 29 then 536870912  -- 29
  else if i.val = 28 then 805306368  -- 28, 29
  else if [8, 12, 17].contains i.val then 537006336  -- 8, 12, 17, 29
  else if [9, 21, 26].contains i.val then 606212864  -- 8, 9, 12, 17, 21, 26, 29
  else 1073741822  -- all but 0

/-- `reachQ i j`: the state `j` can be reached from `i`. -/
def reachQ (i j : Fin 30) : Bool := (reachMask i).testBit j

/-- The states from which some word is accepted: all but 8, 9, 12, 17, 21, 26 and 29. -/
def liveQ (i : Fin 30) : Bool := (467528959 : ℕ).testBit i

theorem reachQ_self : ∀ i, reachQ i i = true := by decide

theorem reachQ_of_qstep : ∀ i x j, reachQ (qstep i x) j = true → reachQ i j = true := by
  decide +kernel

theorem liveQ_of_qstep : ∀ i x, liveQ (qstep i x) = true → liveQ i = true := by decide

theorem liveQ_of_acceptQ : ∀ i, acceptQ i = true → liveQ i = true := by decide +kernel

/-! ### Three stretches read side by side -/

/-- What the stretch `j` reads when the note goes to stretch `x.1`, place `x.2`. -/
def trackLetter (j : Fin 3) (x : Fin 3 × Fin 3) : Letter := if x.1 = j then some x.2 else none

/-- A state of the three-stretch machine: the state of the first stretch, and for the second
and the third the map from the state where it starts to the state it has reached. -/
abbrev TriSt := Fin 30 × (Fin 30 → Fin 30) × (Fin 30 → Fin 30)

/-- The machine that reads the three stretches side by side, one note at a time. -/
def tri : DFA (Fin 3 × Fin 3) TriSt where
  step s x := (qstep s.1 (trackLetter 0 x), fun q => qstep (s.2.1 q) (trackLetter 1 x),
    fun q => qstep (s.2.2 q) (trackLetter 2 x))
  start := (0, id, id)
  accept := {s | acceptQ (s.2.2 (s.2.1 s.1))}

instance : DecidablePred (· ∈ tri.accept) := fun s =>
  inferInstanceAs (Decidable (acceptQ (s.2.2 (s.2.1 s.1)) = true))

/-- An evident dead state: no state reachable from the first stretch's leads, through the
second's and third's maps and what follows them, to a state that can still accept. -/
def Dead (s : TriSt) : Prop :=
  ∀ q r : Fin 30, reachQ s.1 q = true → reachQ (s.2.1 q) r = true → liveQ (s.2.2 r) = false

instance : DecidablePred Dead := fun s => by unfold Dead; infer_instance

/-- Encoded states, as in `HexOneTwoData`. -/
def dec (e : ℕ × List ℕ × List ℕ) : TriSt :=
  (Fin.ofNat 30 e.1, fun q => Fin.ofNat 30 (e.2.1.getD q 0),
    fun q => Fin.ofNat 30 (e.2.2.getD q 0))

def enc (s : TriSt) : ℕ × List ℕ × List ℕ :=
  (s.1, (List.finRange 30).map fun q => (s.2.1 q : ℕ), (List.finRange 30).map fun q => (s.2.2 q : ℕ))

/-- The state number `i` of `HexOneTwoData`. -/
def S (i : ℕ) : TriSt := dec (triStates.getD i (0, [], []))

/-- The move of state `i` by the letter `x`: a state number, or 142 when it is dead. -/
def nxt (i : ℕ) (x : Fin 3 × Fin 3) : ℕ := (triSucc.getD i []).getD (3 * x.1 + x.2) 142

/-- `Dead`, as a test (the loops in the order that is quicker for the kernel). -/
def deadB (s : TriSt) : Bool :=
  (List.finRange 30).all fun r => !liveQ (s.2.2 r) ||
    (List.finRange 30).all fun q => !reachQ s.1 q || !reachQ (s.2.1 q) r

theorem dead_of_deadB {s : TriSt} (h : deadB s = true) : Dead s := by
  intro q r hq hr
  simp only [deadB, List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
    forall_const] at h
  rcases h r with h | h
  · exact h
  · rcases h q with h | h
    · simp [hq] at h
    · simp [hr] at h

/-- The moves of `triSucc` are right: each state moves to the state named, or to a dead one. -/
theorem nxt_ok : ∀ i < 142, ∀ x : Fin 3 × Fin 3,
    if nxt i x < 142 then enc (tri.step (S i) x) = triStates.getD (nxt i x) (0, [], [])
    else deadB (tri.step (S i) x) = true := by
  decide +kernel

/-! ### The dead states count nothing -/

theorem Dead.step {s : TriSt} (h : Dead s) (x : Fin 3 × Fin 3) : Dead (tri.step s x) := by
  intro q r hq hr
  have h' := h q r (reachQ_of_qstep _ _ _ hq) (reachQ_of_qstep _ _ _ hr)
  cases hl : liveQ (qstep (s.2.2 r) (trackLetter 2 x)) with
  | false => exact hl
  | true => rw [liveQ_of_qstep _ _ hl] at h'; exact absurd h' (by decide)

theorem Dead.not_mem_accept {s : TriSt} (h : Dead s) : s ∉ tri.accept := by
  intro ha
  have h' := h s.1 (s.2.1 s.1) (reachQ_self _) (reachQ_self _)
  rw [liveQ_of_acceptQ _ ha] at h'
  exact absurd h' (by decide)

theorem countFrom_zero_eq (s : TriSt) :
    tri.countFrom 0 s = if s ∈ tri.accept then 1 else 0 := by
  have := tri.countFrom_zero s
  simp only [DFA.acceptVec] at this
  split_ifs at this ⊢ <;> exact_mod_cast this

theorem countFrom_dead {s : TriSt} (h : Dead s) (n : ℕ) : tri.countFrom n s = 0 := by
  induction n generalizing s with
  | zero => rw [countFrom_zero_eq, ite_eq_right h.not_mem_accept]
  | succ n ih =>
    rw [DFA.countFrom_succ]
    exact Finset.sum_eq_zero fun x _ => ih (h.step x)

/-! ### The states of `HexOneTwoData` -/

theorem dec_enc (s : TriSt) : dec (enc s) = s := by
  obtain ⟨a, f, g⟩ := s
  simp only [dec, enc, Fin.ofNat_val_eq_self, Prod.mk.injEq, true_and]
  constructor <;> funext q <;> simp [List.getD_eq_getElem?_getD]

theorem step_S {i : ℕ} (hi : i < 142) (x : Fin 3 × Fin 3) (h : nxt i x < 142) :
    tri.step (S i) x = S (nxt i x) := by
  have he := nxt_ok i hi x
  rw [ite_eq_left h] at he
  rw [show S (nxt i x) = dec (triStates.getD (nxt i x) (0, [], [])) from rfl, ← he, dec_enc]

theorem step_S_dead {i : ℕ} (hi : i < 142) (x : Fin 3 × Fin 3) (h : ¬nxt i x < 142) :
    Dead (tri.step (S i) x) := by
  have he := nxt_ok i hi x
  rw [ite_eq_right h] at he
  exact dead_of_deadB he

/-- `V n i`: the words of length `n` accepted from state `i`, as `HexOneTwoData` lists them
(0 for `i` = 142, the dead states). -/
def V (n i : ℕ) : ℕ := (triVec.getD n []).getD i 0

theorem V_zero : ∀ i < 142, V 0 i = if S i ∈ tri.accept then 1 else 0 := by decide +kernel

theorem V_succ : ∀ n < 14, ∀ i < 142,
    V (n + 1) i = ∑ x : Fin 3 × Fin 3, if nxt i x < 142 then V n (nxt i x) else 0 := by
  decide +kernel

/-- The words of length `n` (up to 14) accepted from the states of `HexOneTwoData`. -/
theorem countFrom_S {n : ℕ} (hn : n ≤ 14) {i : ℕ} (hi : i < 142) :
    tri.countFrom n (S i) = V n i := by
  induction n generalizing i with
  | zero => rw [countFrom_zero_eq, V_zero i hi]
  | succ n ih =>
    rw [DFA.countFrom_succ, V_succ n (by omega) i hi]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : nxt i x < 142
    · rw [ite_eq_left h, step_S hi x h, ih (by omega) h]
    · rw [ite_eq_right h, countFrom_dead (step_S_dead hi x h)]

/-! ### A recurrence of order 12 for every length -/

/-- The recurrence of order 12, `u (n + 12) = u (n + 11) + 2 u (n + 10) + 4 u (n + 9)
- 3 u (n + 8) - 8 u (n + 7) - 8 u (n + 6) + u (n + 5) + 8 u (n + 4) + 6 u (n + 3) + u (n + 2)
- 2 u (n + 1) - u n`. Its characteristic polynomial is
`(x⁵ - x⁴ - x³ - 2x² + 1)(x² - x - 1)(x - 1)(x² + x + 1)²`. -/
def hexRec : LinearRecurrence ℤ := ⟨12, ![-1, -2, 1, 6, 8, 1, -8, -8, -3, 4, 2, 1]⟩

theorem V_rec : ∀ i < 142, (V 12 i : ℤ) = ∑ k : Fin 12, hexRec.coeffs k * V k i := by
  decide +kernel

/-- From every state of `HexOneTwoData`, and from every dead state, the numbers of accepted
words follow `hexRec`. -/
theorem countFrom_rec (n : ℕ) : ∀ s : TriSt, ((∃ i < 142, s = S i) ∨ Dead s) →
    (tri.countFrom (n + 12) s : ℤ) = ∑ k : Fin 12, hexRec.coeffs k * tri.countFrom (n + k) s := by
  induction n with
  | zero =>
    rintro s (⟨i, hi, rfl⟩ | h)
    · rw [zero_add, countFrom_S (by norm_num) hi, V_rec i hi]
      refine sum_congr rfl fun k _ => ?_
      rw [zero_add, countFrom_S (by omega) hi]
    · simp [countFrom_dead h]
  | succ n ih =>
    rintro s (⟨i, hi, rfl⟩ | h)
    · have hs : ∀ x, (∃ j < 142, tri.step (S i) x = S j) ∨ Dead (tri.step (S i) x) := fun x => by
        by_cases h : nxt i x < 142
        · exact Or.inl ⟨_, h, step_S hi x h⟩
        · exact Or.inr (step_S_dead hi x h)
      rw [show n + 1 + 12 = n + 12 + 1 by omega, DFA.countFrom_succ, Nat.cast_sum,
        sum_congr rfl fun x _ => ih _ (hs x), sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_sum, show n + 1 + (k : ℕ) = n + k + 1 by omega, DFA.countFrom_succ, Nat.cast_sum]
    · simp [countFrom_dead h]

/-! ### Regions as words, and the three stretches side by side -/

/-- The position of the `r`-th value of the stretch `k`: the value `k m + r`. -/
def pos {m : ℕ} (k : Fin 3) (r : Fin m) : Fin (3 * m) :=
  ⟨k * m + r, by
    have hk := k.isLt
    have hr := r.isLt
    calc (k : ℕ) * m + r < k * m + m := by omega
      _ = (k + 1) * m := by ring
      _ ≤ 3 * m := Nat.mul_le_mul_right m hk⟩

/-- **The count.** The words of length `3 m` on the four letters (no cell, or a cell at one of
three places after the last one) that the machine accepts, whose first letter is a cell, and
with exactly one cell among the values `r`, `m + r`, `2 m + r` for each `r < m`. -/
def hexCount (m : ℕ) : ℕ :=
  (univ.filter fun w : Fin (3 * m) → Letter =>
    (∀ h : 0 < 3 * m, (w ⟨0, h⟩).isSome) ∧
    (∀ r : Fin m, (univ.filter fun k : Fin 3 => (w (pos k r)).isSome).card = 1) ∧
    machine.eval (List.ofFn w) ∈ machine.accept).card

/-- The word of a three-stretch word: the value `k m + r` reads the letter of `v r` for the
stretch `k`. -/
def toWord {m : ℕ} (v : Fin m → Fin 3 × Fin 3) (i : Fin (3 * m)) : Letter :=
  have hm : 0 < m := by have := i.isLt; omega
  trackLetter ⟨i / m, Nat.div_lt_of_lt_mul (by have := i.isLt; omega)⟩
    (v ⟨i % m, Nat.mod_lt _ hm⟩)

theorem toWord_pos {m : ℕ} (v : Fin m → Fin 3 × Fin 3) (k : Fin 3) (r : Fin m) :
    toWord v (pos k r) = trackLetter k (v r) := by
  have hm : 0 < m := by have := r.isLt; omega
  have h1 : ((k : ℕ) * m + r) / m = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt r.isLt, zero_add]
  have h2 : ((k : ℕ) * m + r) % m = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  simp only [toWord, pos, h1, h2]

theorem pos_surj {m : ℕ} (i : Fin (3 * m)) : ∃ k r, i = pos (m := m) k r := by
  have hm : 0 < m := by have := i.isLt; omega
  refine ⟨⟨i / m, Nat.div_lt_of_lt_mul (by have := i.isLt; omega)⟩,
    ⟨i % m, Nat.mod_lt _ hm⟩, Fin.ext ?_⟩
  simp only [pos]
  exact (Nat.div_add_mod' i m).symm

theorem _root_.DFA.evalFrom_append {α σ : Type*} (A : DFA α σ) (s : σ) (x y : List α) :
    A.evalFrom s (x ++ y) = A.evalFrom (A.evalFrom s x) y := by
  simp [DFA.evalFrom, List.foldl_append]

theorem tri_evalFrom (a : Fin 30) (f g : Fin 30 → Fin 30) (l : List (Fin 3 × Fin 3)) :
    tri.evalFrom (a, f, g) l = (qDFA.evalFrom a (l.map (trackLetter 0)),
      fun q => qDFA.evalFrom (f q) (l.map (trackLetter 1)),
      fun q => qDFA.evalFrom (g q) (l.map (trackLetter 2))) := by
  induction l generalizing a f g with
  | nil => rfl
  | cons x l ih =>
    simp only [DFA.evalFrom_cons, List.map_cons]
    exact ih _ _ _

theorem tri_accepts (l : List (Fin 3 × Fin 3)) :
    tri.eval l ∈ tri.accept ↔ qDFA.eval
      (l.map (trackLetter 0) ++ l.map (trackLetter 1) ++ l.map (trackLetter 2)) ∈ qDFA.accept := by
  show tri.evalFrom (0, id, id) l ∈ _ ↔ _
  rw [tri_evalFrom, DFA.eval, DFA.evalFrom_append, DFA.evalFrom_append]
  rfl

theorem ofFn_toWord {m : ℕ} (v : Fin m → Fin 3 × Fin 3) :
    List.ofFn (toWord v) = (List.ofFn v).map (trackLetter 0) ++
      (List.ofFn v).map (trackLetter 1) ++ (List.ofFn v).map (trackLetter 2) := by
  rw [List.ofFn_mul]
  have h : ∀ (k : Fin 3) (r : Fin m), toWord v ⟨k * m + r, (pos k r).isLt⟩ = trackLetter k (v r) :=
    fun k r => toWord_pos v k r
  simp only [h, List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.map_ofFn, List.append_assoc]
  rfl

theorem toWord_accepts {m : ℕ} (v : Fin m → Fin 3 × Fin 3) :
    machine.eval (List.ofFn (toWord v)) ∈ machine.accept ↔ tri.eval (List.ofFn v) ∈ tri.accept := by
  rw [machine_accepts_iff, ofFn_toWord, tri_accepts]

/-- **The words are the three-stretch words** whose first letter puts a cell in the first
stretch and that the three-stretch machine accepts. -/
theorem hexCount_eq_tri (m : ℕ) : hexCount m = (univ.filter fun v : Fin m → Fin 3 × Fin 3 =>
    (∀ h : 0 < m, (v ⟨0, h⟩).1 = 0) ∧ tri.eval (List.ofFn v) ∈ tri.accept).card := by
  unfold hexCount
  symm
  refine Finset.card_bij (fun v _ => toWord v) ?_ ?_ ?_
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    refine ⟨fun h => ?_, fun r => ?_, (toWord_accepts v).mpr hv.2⟩
    · have hm : 0 < m := by omega
      have h0 : (⟨0, h⟩ : Fin (3 * m)) = pos 0 ⟨0, hm⟩ := Fin.ext (by simp [pos])
      rw [h0, toWord_pos]
      simp [trackLetter, hv.1 hm]
    · simp only [toWord_pos]
      rw [Finset.card_eq_one]
      refine ⟨(v r).1, ?_⟩
      ext k
      simp only [Finset.mem_singleton, trackLetter]
      by_cases h : (v r).1 = k
      · subst h; simp
      · simp [h, Ne.symm h]
  · intro v _ v' _ h
    funext r
    have := congrFun h (pos (v r).1 r)
    rw [toWord_pos, toWord_pos] at this
    unfold trackLetter at this
    rw [ite_eq_left rfl] at this
    by_cases h' : (v' r).1 = (v r).1
    · rw [ite_eq_left h'] at this
      exact Prod.ext h'.symm (Option.some.inj this)
    · rw [ite_eq_right h'] at this
      exact absurd this (by simp)
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    have key : ∀ r : Fin m, ∃ x : Fin 3 × Fin 3, ∀ k, w (pos k r) = trackLetter k x := by
      intro r
      obtain ⟨k0, hk0⟩ := Finset.card_eq_one.mp (hw.2.1 r)
      have hmem : ∀ k, (w (pos k r)).isSome ↔ k = k0 := fun k => by
        have := congrArg (k ∈ ·) hk0
        simpa using this
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((hmem k0).mpr rfl)
      refine ⟨(k0, p), fun k => ?_⟩
      by_cases hk : k = k0
      · subst hk
        simp [trackLetter, hp]
      · have : (w (pos k r)).isSome = false := by
          rw [Bool.eq_false_iff]
          exact fun h => hk ((hmem k).mp h)
        rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
        rw [this, trackLetter, ite_eq_right (Ne.symm hk)]
    choose v hv using key
    have hwv : toWord v = w := by
      funext i
      obtain ⟨k, r, rfl⟩ := pos_surj i
      rw [toWord_pos, hv]
    refine ⟨v, ?_, hwv⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun hm => ?_, (toWord_accepts v).mp (hwv ▸ hw.2.2)⟩
    have h0 : (⟨0, by omega⟩ : Fin (3 * m)) = pos 0 ⟨0, hm⟩ := Fin.ext (by simp [pos])
    have := hw.1 (by omega)
    rw [h0, hv] at this
    simpa [trackLetter] using this

/-- The first letter split off: it must put a cell in the first stretch. -/
theorem card_first (n : ℕ) : (univ.filter fun v : Fin (n + 1) → Fin 3 × Fin 3 =>
    (∀ h : 0 < n + 1, (v ⟨0, h⟩).1 = 0) ∧ tri.eval (List.ofFn v) ∈ tri.accept).card =
    ∑ p : Fin 3, tri.countFrom n (tri.step tri.start (0, p)) := by
  simp only [DFA.countFrom, card_filter]
  rw [← (Fin.consEquiv fun _ => Fin 3 × Fin 3).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fin.sum_univ_three]
  simp [Fin.consEquiv, List.ofFn_succ, DFA.eval, DFA.evalFrom_cons]

theorem start_dead_zero : Dead (tri.step tri.start (0, 0)) := dead_of_deadB (by decide +kernel)

theorem start_dead_two : Dead (tri.step tri.start (0, 2)) := dead_of_deadB (by decide +kernel)

theorem start_one : tri.step tri.start (0, 1) = S 0 := by
  rw [S, ← (by decide +kernel : enc (tri.step tri.start (0, 1)) = triStates.getD 0 (0, [], [])),
    dec_enc]

/-- **The count of `m + 1` notes is a count of words read by the three-stretch machine** from
its state after the first letter. -/
theorem hexCount_succ (n : ℕ) : hexCount (n + 1) = tri.countFrom n (S 0) := by
  rw [hexCount_eq_tri, card_first, Fin.sum_univ_three, countFrom_dead start_dead_zero,
    countFrom_dead start_dead_two, start_one]
  simp

open Matrix in
/-- The count is an entry of a power of a fixed matrix: the transfer matrix of the
three-stretch machine (`DFA.transferMatrix`, `KnownResults.Combinatorics.Enumerative.
TransferMatrix`). -/
theorem hexCount_succ_eq_transfer (n : ℕ) :
    (hexCount (n + 1) : ℤ) = (tri.transferMatrix ^ n *ᵥ tri.acceptVec) (S 0) := by
  rw [hexCount_succ, DFA.countFrom_eq]

/-- **The count follows the recurrence of order 12** for every number of notes. -/
theorem hexCount_isSolution : hexRec.IsSolution fun n => (hexCount (n + 1) : ℤ) := fun n => by
  simp only [hexCount_succ]
  exact countFrom_rec n (S 0) (Or.inl ⟨0, by norm_num, rfl⟩)

theorem hexCount_succ_eq_V {n : ℕ} (hn : n ≤ 14) : hexCount (n + 1) = V n 0 := by
  rw [hexCount_succ, countFrom_S hn (by norm_num)]

/-- The first counts: 1, 2, 4, 10, 21, 47, 96, 196, 409, 822, 1647, 3320, ... -/
theorem hexCount_one : hexCount 1 = 1 := by rw [hexCount_succ_eq_V (by norm_num)]; decide
theorem hexCount_two : hexCount 2 = 2 := by rw [hexCount_succ_eq_V (by norm_num)]; decide
theorem hexCount_three : hexCount 3 = 4 := by rw [hexCount_succ_eq_V (by norm_num)]; decide
theorem hexCount_four : hexCount 4 = 10 := by rw [hexCount_succ_eq_V (by norm_num)]; decide
theorem hexCount_five : hexCount 5 = 21 := by rw [hexCount_succ_eq_V (by norm_num)]; decide

/-- **On a note clock of 12 notes, 3320 regions.** -/
theorem hexCount_twelve : hexCount 12 = 3320 := by
  rw [hexCount_succ_eq_V (by norm_num)]; decide

/-! ### The closed form -/

/-- `A`: 10, 36, 69, 116, 247 for 4 to 8 notes, then `A (m + 5) = A (m + 4) + A (m + 3)
+ 2 A (m + 2) - A m` (the values below 4 are not used). -/
def hexA : ℕ → ℤ
  | 4 => 10
  | 5 => 36
  | 6 => 69
  | 7 => 116
  | 8 => 247
  | m + 9 => hexA (m + 8) + hexA (m + 7) + 2 * hexA (m + 6) - hexA (m + 4)
  | _ => 0

/-- The Lucas numbers 2, 1, 3, 4, 7, 11, 18, ... -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

/-- `c`: `(2 m + 13) / 3` when `m ≡ 1`, `-4` when `m ≡ 2`, `-2 m / 3` when `m ≡ 0` (mod 3). -/
def hexC (m : ℕ) : ℤ :=
  if m % 3 = 1 then (2 * m + 13) / 3 else if m % 3 = 2 then -4 else -(2 * m) / 3

theorem hexRec_isSolution_iff (u : ℕ → ℤ) : hexRec.IsSolution u ↔ ∀ n, u (n + 12) =
    -u n - 2 * u (n + 1) + u (n + 2) + 6 * u (n + 3) + 8 * u (n + 4) + u (n + 5) - 8 * u (n + 6)
      - 8 * u (n + 7) - 3 * u (n + 8) + 4 * u (n + 9) + 2 * u (n + 10) + u (n + 11) := by
  refine forall_congr' fun n => ?_
  change u (n + 12) = ∑ i : Fin 12,
    (![-1, -2, 1, 6, 8, 1, -8, -8, -3, 4, 2, 1] : Fin 12 → ℤ) i * u (n + i) ↔ _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  constructor <;> intro h <;> simp at h ⊢ <;> linarith

theorem isSolution_of_rec_A (u : ℕ → ℤ)
    (h : ∀ n, u (n + 5) = u (n + 4) + u (n + 3) + 2 * u (n + 2) - u n) : hexRec.IsSolution u := by
  rw [hexRec_isSolution_iff]
  intro n
  have a0 := h (n + 0)
  have a1 := h (n + 1)
  have a2 := h (n + 2)
  have a3 := h (n + 3)
  have a4 := h (n + 4)
  have a5 := h (n + 5)
  have a6 := h (n + 6)
  have a7 := h (n + 7)
  simp only [Nat.add_assoc, Nat.reduceAdd] at a0 a1 a2 a3 a4 a5 a6 a7
  linear_combination a0 + 2 * a1 + a2 - a3 - 3 * a4 - a5 + a7

theorem isSolution_of_rec_lucas (u : ℕ → ℤ) (h : ∀ n, u (n + 2) = u (n + 1) + u n) :
    hexRec.IsSolution u := by
  rw [hexRec_isSolution_iff]
  intro n
  have l0 := h (n + 0)
  have l1 := h (n + 1)
  have l2 := h (n + 2)
  have l3 := h (n + 3)
  have l4 := h (n + 4)
  have l5 := h (n + 5)
  have l6 := h (n + 6)
  have l7 := h (n + 7)
  have l8 := h (n + 8)
  have l9 := h (n + 9)
  have l10 := h (n + 10)
  simp only [Nat.add_assoc, Nat.reduceAdd] at l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10
  linear_combination -l0 - l1 + l2 + 4 * l3 + 5 * l4 - 3 * l6 - 5 * l7 - l8 + l10

theorem isSolution_of_rec_c (u : ℕ → ℤ)
    (h : ∀ n, u (n + 5) + u (n + 4) + u (n + 3) = u (n + 2) + u (n + 1) + u n) :
    hexRec.IsSolution u := by
  rw [hexRec_isSolution_iff]
  intro n
  have c0 := h (n + 0)
  have c1 := h (n + 1)
  have c2 := h (n + 2)
  have c3 := h (n + 3)
  have c4 := h (n + 4)
  have c5 := h (n + 5)
  have c6 := h (n + 6)
  have c7 := h (n + 7)
  simp only [Nat.add_assoc, Nat.reduceAdd] at c0 c1 c2 c3 c4 c5 c6 c7
  linear_combination -c0 - c1 + 3 * c2 + 3 * c3 - c5 - 2 * c6 + c7

theorem hexC_eq (k : ℕ) :
    hexC (3 * k) = -2 * k ∧ hexC (3 * k + 1) = 2 * k + 5 ∧ hexC (3 * k + 2) = -4 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold hexC <;> split_ifs <;> push_cast <;> omega

theorem hexC_rec (n : ℕ) :
    hexC (n + 5) + hexC (n + 4) + hexC (n + 3) = hexC (n + 2) + hexC (n + 1) + hexC n := by
  obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 :=
    ⟨n / 3, by omega⟩
  · rw [show 3 * k + 5 = 3 * (k + 1) + 2 by ring, show 3 * k + 4 = 3 * (k + 1) + 1 by ring,
      show 3 * k + 3 = 3 * (k + 1) by ring, (hexC_eq k).1, (hexC_eq k).2.1, (hexC_eq k).2.2,
      (hexC_eq (k + 1)).1, (hexC_eq (k + 1)).2.1, (hexC_eq (k + 1)).2.2]
    push_cast; ring
  · rw [show 3 * k + 1 + 5 = 3 * (k + 2) by ring, show 3 * k + 1 + 4 = 3 * (k + 1) + 2 by ring,
      show 3 * k + 1 + 3 = 3 * (k + 1) + 1 by ring, show 3 * k + 1 + 2 = 3 * (k + 1) by ring,
      show 3 * k + 1 + 1 = 3 * k + 2 by ring, (hexC_eq k).2.1, (hexC_eq k).2.2,
      (hexC_eq (k + 1)).1, (hexC_eq (k + 1)).2.1, (hexC_eq (k + 1)).2.2, (hexC_eq (k + 2)).1]
    push_cast; ring
  · rw [show 3 * k + 2 + 5 = 3 * (k + 2) + 1 by ring, show 3 * k + 2 + 4 = 3 * (k + 2) by ring,
      show 3 * k + 2 + 3 = 3 * (k + 1) + 2 by ring, show 3 * k + 2 + 2 = 3 * (k + 1) + 1 by ring,
      show 3 * k + 2 + 1 = 3 * (k + 1) by ring, (hexC_eq k).2.2,
      (hexC_eq (k + 1)).1, (hexC_eq (k + 1)).2.1, (hexC_eq (k + 1)).2.2, (hexC_eq (k + 2)).1,
      (hexC_eq (k + 2)).2.1]
    push_cast; ring

/-- The formula, from 4 notes on, follows `hexRec`. -/
theorem formula_isSolution :
    hexRec.IsSolution fun n => hexA (n + 4) - lucas (n + 4) + hexC (n + 4) := by
  have hA := isSolution_of_rec_A (fun n => hexA (n + 4)) fun n => rfl
  have hL := isSolution_of_rec_lucas (fun n => (lucas (n + 4) : ℤ)) fun n => by
    simp only [Nat.add_assoc, Nat.reduceAdd]
    rw [lucas]
    push_cast
    ring_nf
  have hC := isSolution_of_rec_c (fun n => hexC (n + 4)) fun n => by
    simpa only [Nat.add_assoc, Nat.reduceAdd] using hexC_rec (n + 4)
  rw [LinearRecurrence.is_sol_iff_mem_solSpace] at hA hL hC ⊢
  exact add_mem (sub_mem hA hL) hC

theorem first_terms : ∀ n < 12, (V (n + 3) 0 : ℤ) = hexA (n + 4) - lucas (n + 4) + hexC (n + 4) := by
  decide +kernel

/-- **The closed form.** For `m ≥ 4` notes, the count is `A m - Lucas m + c m`. -/
theorem hexCount_eq {m : ℕ} (hm : 4 ≤ m) : (hexCount m : ℤ) = hexA m - lucas m + hexC m := by
  have hu : hexRec.IsSolution fun n => (hexCount (n + 4) : ℤ) := by
    rw [hexRec_isSolution_iff]
    intro n
    have := (hexRec_isSolution_iff _).mp hexCount_isSolution (n + 3)
    simpa only [Nat.add_assoc, Nat.reduceAdd] using this
  have h := (hexRec.eq_iff_eqOn_range_order _ _ hu formula_isSolution).mpr fun n hn => by
    have hn : n < 12 := by simpa [hexRec] using hn
    show (hexCount (n + 4) : ℤ) = _
    rw [show n + 4 = n + 3 + 1 by omega, hexCount_succ_eq_V (by omega)]
    exact first_terms n hn
  have := congrFun h (m - 4)
  simpa [Nat.sub_add_cancel hm] using this

end HexOneTwo
