module

public import MusicConjectures.Harmony.HarmonyBase
public import MusicConjectures.Harmony.Pile
public import Mathlib.Data.ZMod.Basic

/-!
# Progressions on any note clock

`Progression.lean` writes its rules in half steps of the 12-note clock ("the root falls 7"). Here
the same rules are written on the **chain of a generator**: an interval is a number of generator
steps `p` (the fifth up is `1`, the major third `4`, the minor third `-3`, the half step of a
leading tone `5`, the minor seventh `-2`), and on a clock of `n` notes with generator `g` it is
`p · g` (`iv`). So "V → I" is "the root falls one generator", on every clock.

On 12 notes with the fifth of 7 steps this is exactly the model of `Progression.lean`:
`depRel_twelve` (the rules agree), `pileOf_twelve` (the piles agree). On the clocks of 19 and
31 notes (fifths of 11 and 18 steps), the authentic, plagal, Mixolydian, Aeolian and Lydian
endings close and the half and deceptive cadences stay open, as on 12 (`endingsByOrder`, in
`EndingsByOrder.lean`, for every clock). The closing progressions form a deterministic context-free language on every
clock (`closes_isDeterministicContextFree`, from `Pile.lean`), and the rules commute with
transposition (`dep_transpose`, `pileOf_transpose`).

**Spelling.** The chain keeps apart what the 12-note clock merges: the ♭VI of the rules is four
generators down (`-4`), not eight up. On 12 notes the two are the same note; on 19 and 31 they are
not, and the rules mean the flat one, as written. A chord is still a root and a quality; the
qualities' notes are given on the chain (`Quality.chain`), so a "major third" on 19 notes is the
third of four fifths, 6 steps (meantone), not the step nearest to 5/4.

**Which clocks.** Nothing here asks the generator to be a fifth: any `g` gives a model, and the
rules only see places on its chain. So the model does not tell tunings apart as long as the places
it compares stay apart: evaluated on every clock up to 39 notes and every generator, the endings
above hold exactly when the generator goes round the clock in at least 4 steps (its additive
order; on 12 notes all but `4`, `6` and `8`). `EndingsByOrder` states it for every clock; it is
proved in `EndingsByOrder.lean`. The model is about the chain of fifths, not about the 12.
-/

@[expose] public section

namespace ProgressionClock

open Progression (Quality Mode Rule Family)

variable {n : ℕ}

/-- The interval of `p` generators up, on a clock of `n` notes with generator `g`. -/
def iv (g : ZMod n) (p : ℤ) : ZMod n := (p : ZMod n) * g

theorem iv_zero (g : ZMod n) : iv g 0 = 0 := by simp [iv]

theorem iv_sub (g : ZMod n) (a b : ℤ) : iv g a - iv g b = iv g (a - b) := by simp [iv, sub_mul]

theorem iv_add (g : ZMod n) (a b : ℤ) : iv g a + iv g b = iv g (a + b) := by simp [iv, add_mul]

theorem neg_iv (g : ZMod n) (a : ℤ) : -iv g a = iv g (-a) := by simp [iv]

/-- The notes of a quality, from its root, as places on the chain of fifths. -/
def Quality.chain : Quality → List ℤ
  | .maj => [0, 4, 1] | .min => [0, -3, 1] | .dom7 => [0, 4, 1, -2] | .min7 => [0, -3, 1, -2]
  | .maj7 => [0, 4, 1, 5] | .dim => [0, -3, -6] | .hdim => [0, -3, -6, -2]
  | .dim7 => [0, -3, -6, -9] | .sus4 => [0, -1, 1] | .sus2 => [0, 2, 1] | .six => [0, 4, 1, 3]
  | .add9 => [0, 4, 1, 2] | .dom7sus4 => [0, -1, 1, -2]

/-- The scale steps of a mode, from its tonic, as places on the chain of fifths (a window of seven
fifths). -/
def Mode.chain : Mode → List ℤ
  | .major => [0, 2, 4, -1, 1, 3, 5]
  | .minor => [0, 2, -3, -1, 1, -4, -2]
  | .mixolydian => [0, 2, 4, -1, 1, 3, -2]
  | .dorian => [0, 2, -3, -1, 1, 3, -2]
  | .lydian => [0, 2, 4, 6, 1, 3, 5]
  | .phrygian => [0, -5, -3, -1, 1, -4, -2]

/-- A chord on a clock of `n` notes. -/
structure Chord (n : ℕ) where
  root : ZMod n
  q : Quality
  deriving DecidableEq, Repr

/-- A key on a clock of `n` notes. -/
structure Key (n : ℕ) where
  tonic : ZMod n
  mode : Mode
  deriving DecidableEq, Repr

def Chord.transpose (t : ZMod n) (c : Chord n) : Chord n := ⟨c.root + t, c.q⟩
def Key.transpose (t : ZMod n) (k : Key n) : Key n := ⟨k.tonic + t, k.mode⟩

/-- The tonic triad of a key. -/
def Key.tonicChord (k : Key n) : Chord n :=
  ⟨k.tonic, if k.mode.tonicFamily = .minor then .min else .maj⟩

/-- A chord and the note in its bass. -/
structure SlashChord (n : ℕ) where
  chord : Chord n
  bass : ZMod n
  deriving DecidableEq, Repr

/-- A chord in root position. -/
def Chord.root' (c : Chord n) : SlashChord n := ⟨c, c.root⟩

variable (g : ZMod n)

/-- A chord whose root is `a` above the tonic lies in the scale of the mode. -/
def inScale (m : Mode) (a : ZMod n) (q : Quality) : Bool :=
  ((Quality.chain q).map (iv g)).all fun i => ((Mode.chain m).map (iv g)).contains (a + i)

/-- **The rules**, written once for every clock: `d` is the root of `y` above the root of `x`,
`ry` and `rx` the roots of `y` and `x` above the tonic, all compared with places on the chain of
the generator `g` (`iv g 1` a fifth up, `iv g (-1)` a fourth, …). The first rule that applies is
returned. `Progression.depRel` is this rule set on 12 notes with the fifth of 7 half steps; the
sources of the rules are cited in `Progression.lean`. -/
def depRel (pop : Bool) (m : Mode) (d ry rx : ZMod n) (qy qx : Quality) : Option Rule :=
  if d = iv g 0 ∧ (qy.family = qx.family ∨ qy.family = .sus ∨ qx.family = .sus) then
    some .prolongation
  else if d = iv g 1 ∧ qy.family = .major ∧ qy ≠ .maj7 then some .appliedDominant
  else if d = iv g 1 ∧ inScale g m ry qy ∧ inScale g m rx qx then some .diatonicFifth
  else if d = iv g 5 ∧ qy.family = .dim then some .leadingTone
  else if d = iv g 1 ∧ qy.family = .minor then some .twoBeforeFive
  else if d = iv g (-5) ∧ qy = .dom7 ∧ qx ≠ .dom7 then some .tritoneSub
  else if rx = iv g 1 ∧ qx.family = .major ∧ ry = iv g (-1) ∧
      (qy.family = .major ∨ (pop ∧ qy.family = .minor)) then some .fourFive
  else if rx = iv g 1 ∧ qx.family = .major ∧ ry = iv g (-4) ∧
      (qy.family = .major ∨ (pop ∧ qy.family = .minor)) then some .flatSixFive
  else if pop then
    if rx = iv g 0 ∧ qx.family = m.tonicFamily ∧ ry = iv g (-1) ∧ qy.family ≠ .dim then
      some .plagal
    else if rx = iv g 0 ∧ qx.family = m.tonicFamily ∧ ry = iv g (-2) ∧ qy.family = .major then
      some .subtonic
    else if rx = iv g (-2) ∧ qx.family = .major ∧ ry = iv g (-4) ∧ qy.family = .major then
      some .flatSixFlatSeven
    else if rx = iv g (-1) ∧ ry = iv g 2 ∧ qy.family = .major then some .lydianTwoFour
    else if rx = iv g (-1) ∧ ry = iv g (-2) ∧ qy.family = .major ∧ qx.family = .major then
      some .flatSevenFour
    else if rx = iv g 0 ∧ qx.family = m.tonicFamily ∧ ry = iv g (-5) ∧ qy.family = .major then
      some .phrygianTwo
    else if rx = iv g (-1) ∧ ry = iv g 1 ∧ qy.family = .major ∧ qx.family = .major then
      some .bluesFiveFour
    else none
  else none

/-- The rule, if any, by which `y` waits for the later chord `x` in key `k`. -/
def dep (pop : Bool) (k : Key n) (y x : Chord n) : Option Rule :=
  depRel g pop k.mode (y.root - x.root) (y.root - k.tonic) (x.root - k.tonic) y.q x.q

/-- The relation of waiting of the pile. -/
def waits (pop : Bool) (k : Key n) (y x : Chord n) : Bool := (dep g pop k y x).isSome

/-- The pile after a whole progression (`Pile.lean`). -/
def pileOf (pop : Bool) (k : Key n) (prog : List (Chord n)) : List (Chord n) :=
  Pile.pileOf (waits g pop k) prog

/-- A progression closes when only the tonic chord is left. -/
def Closes (pop : Bool) (k : Key n) (prog : List (Chord n)) : Prop :=
  pileOf g pop k prog = [k.tonicChord]

instance (pop : Bool) (k : Key n) (prog : List (Chord n)) : Decidable (Closes g pop k prog) :=
  inferInstanceAs (Decidable (_ = _))

/-- The chords left waiting at the end, the tonic chord left out. -/
def leftOpen (pop : Bool) (k : Key n) (prog : List (Chord n)) : List (Chord n) :=
  (pileOf g pop k prog).filter (· ≠ k.tonicChord)

/-! ## On every clock -/

/-- **The rules commute with transposition**, on every clock. -/
theorem dep_transpose (pop : Bool) (k : Key n) (t : ZMod n) (y x : Chord n) :
    dep g pop (k.transpose t) (y.transpose t) (x.transpose t) = dep g pop k y x := by
  simp [dep, Key.transpose, Chord.transpose, add_sub_add_right_eq_sub]

/-- **The pile commutes with transposition**, on every clock. -/
theorem pileOf_transpose (pop : Bool) (k : Key n) (t : ZMod n) (prog : List (Chord n)) :
    pileOf g pop (k.transpose t) (prog.map (Chord.transpose t)) =
      (pileOf g pop k prog).map (Chord.transpose t) :=
  Pile.pileOf_map _ _ _ (fun y x => by simp [waits, dep_transpose]) prog

instance [NeZero n] : Fintype (Chord n) :=
  Fintype.ofEquiv (ZMod n × Quality)
    ⟨fun p => ⟨p.1, p.2⟩, fun c => (c.root, c.q), fun _ => rfl, fun _ => rfl⟩

/-- **Closing progressions form a deterministic context-free language**, on every clock, for every
generator, in every key, with or without the pop rules. -/
theorem closes_isDeterministicContextFree [NeZero n] (pop : Bool) (k : Key n) :
    Language.IsDeterministicContextFree
      ({prog : List (Chord n) | Closes g pop k prog} : Language (Chord n)) :=
  Pile.closes_isDeterministicContextFree _ _

/-! ## Examples on 19 and 31 notes -/

section Examples

/-- The chords of the examples, in C, on any clock: the root `p` generators up from C. -/
def ch (p : ℤ) (q : Quality) : Chord n := ⟨iv g p, q⟩

/-- The endings of `Progression.endings_close` and `endings_open` on a clock: authentic, plagal,
Mixolydian (♭VII–I), Aeolian (♭VI–♭VII–I) and Lydian (II–IV–I) close in C major; the half and
the deceptive cadences leave chords waiting. -/
def endingsHold (g : ZMod n) : Prop :=
  let k : Key n := ⟨0, .major⟩
  let C := ch g 0 .maj; let Dm7 := ch g 2 .min7; let G7 := ch g 1 .dom7; let F := ch g (-1) .maj
  let Bb := ch g (-2) .maj; let Ab := ch g (-4) .maj; let D := ch g 2 .maj
  let G := ch g 1 .maj; let Am := ch g 3 .min
  Closes g false k [C, Dm7, G7, C] ∧ Closes g true k [C, F, C] ∧ Closes g true k [C, F, Bb, C] ∧
    Closes g true k [C, Ab, Bb, C] ∧ Closes g true k [C, D, F, C] ∧
    leftOpen g true k [C, F, G] = [G] ∧ leftOpen g true k [C, G7, Am] = [Am, G7] ∧
    ¬ Closes g false k [C, F, C]

instance (g : ZMod n) : Decidable (endingsHold g) := by unfold endingsHold; infer_instance

/-- The endings hold exactly when the generator has additive order at least 4 (proved in
`EndingsByOrder.lean`, `endingsByOrder`). -/
def EndingsByOrder : Prop :=
  ∀ (n : ℕ) [NeZero n] (g : ZMod n), endingsHold g ↔ 4 ≤ addOrderOf g

end Examples

end ProgressionClock
