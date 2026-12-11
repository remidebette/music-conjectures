import Mathlib.Data.ZMod.Defs
import Mathlib.Data.List.Rotate
import Mathlib.Algebra.Group.Basic

/-!
# Progressions and loops: chords, keys, tension rules and the pile of waiting chords

Scaffolding for the progression and loop sketchpads of the page "Tension, resolution, and
waiting chords". The words:

* A **chord** is a root on the note clock (`ZMod 12`) and a quality.
* A **key** is a tonic and a mode (major, minor and four more modes, since the pop endings and
  loops of Open Music Theory need Mixolydian, Dorian, Lydian and Phrygian).
* `dep pop k y x` says that the chord `y` may wait for, and be settled by, the later chord `x` in
  the key `k`, and names the rule. With `pop := false` these are the rules of the head-final
  grammar (`HarmonySyntax.lean`); with `pop := true` the cadential approaches of pop music are
  added: plagal IV → I, ♭VII → I, ♭VI → ♭VII, II → IV, ♭VII → IV, ♭II → i (Phrygian) and the
  blues V → IV. A sus chord prolongs any chord on its root (its fourth or second stands for the
  third).
* `pileOf` reads a progression from left to right and keeps the **pile** of chords still
  waiting: each new chord settles every chord at the top of the pile that may wait for it, then
  goes on top. This is a pushdown reading (a finite table plus a stack). `Closes` says that only
  the tonic chord is left.
* A **loop** is read cyclically: its last chord leads to its first. `homeScore` is the heuristic
  of the page for the chord a loop points to as home; it is ours, not a theorem.

Every rule is stated on intervals (the root of `y` from the root of `x` and from the tonic), so
everything here commutes with transposition: `dep_transpose`, `pileOf_transpose`.

## Open questions, stated as `Prop`s

* `GreedySound`, `GreedyComplete`: the greedy pile closes exactly on the progressions that the
  grammar `Derives` generates from the tonic (now proved, for any relation of waiting, in
  `GreedyParse.lean`).
* `ResolutionsRotationInvariant`: the count of resolutions in a loop does not depend on where
  the loop is started (now proved in `LoopRotation.lean`).

## Sources

* M. Rohrmeier, "The syntax of jazz harmony: diatonic tonality, phrase structure, and form",
  Music Theory and Analysis 7(1) (2020), pp. 1–63: the head-final rules (pp. 16–19).
* M. Gotham et al., *Open Music Theory*, version 2: cadences and the default resolution of V7,
  pp. 386–387; applied chords, pp. 440–444; tritone substitutes, p. 558; pop schemas, p. 605;
  four-chord loops, pp. 612–617; lament and circle of fifths, pp. 619–620; modal schemas,
  pp. 626–631; fragile, emergent and absent tonics, pp. 639–643 (after M. Spicer, Music Theory
  Online 23(2), 2017).
-/

namespace Progression

/-- Chord qualities used by the sketchpads. -/
inductive Quality
  | maj | min | dom7 | min7 | maj7 | dim | hdim | dim7
  | sus4 | sus2 | six | add9 | dom7sus4
  deriving DecidableEq, Repr

/-- The three families a rule looks at: major-like, minor-like, diminished. -/
inductive Family
  | major | minor | dim | sus
  deriving DecidableEq, Repr

/-- The family of a quality. -/
def Quality.family : Quality → Family
  | .maj | .dom7 | .maj7 | .six | .add9 | .dom7sus4 => .major
  | .sus4 | .sus2 => .sus
  | .min | .min7 => .minor
  | .dim | .hdim | .dim7 => .dim

/-- The notes of a quality, from its root. -/
def Quality.intervals : Quality → List (ZMod 12)
  | .maj => [0, 4, 7] | .min => [0, 3, 7] | .dom7 => [0, 4, 7, 10] | .min7 => [0, 3, 7, 10]
  | .maj7 => [0, 4, 7, 11] | .dim => [0, 3, 6] | .hdim => [0, 3, 6, 10] | .dim7 => [0, 3, 6, 9]
  | .sus4 => [0, 5, 7] | .sus2 => [0, 2, 7] | .six => [0, 4, 7, 9] | .add9 => [0, 4, 7, 2]
  | .dom7sus4 => [0, 5, 7, 10]

/-- A chord: a root on the note clock and a quality. -/
structure Chord where
  root : ZMod 12
  q : Quality
  deriving DecidableEq, Repr

/-- Moving a chord by `t` half steps. -/
def Chord.transpose (t : ZMod 12) (c : Chord) : Chord := ⟨c.root + t, c.q⟩

/-- Modes of a key. -/
inductive Mode
  | major | minor | mixolydian | dorian | lydian | phrygian
  deriving DecidableEq, Repr

/-- The scale steps of a mode, from its tonic. -/
def Mode.steps : Mode → List (ZMod 12)
  | .major => [0, 2, 4, 5, 7, 9, 11]
  | .minor => [0, 2, 3, 5, 7, 8, 10]
  | .mixolydian => [0, 2, 4, 5, 7, 9, 10]
  | .dorian => [0, 2, 3, 5, 7, 9, 10]
  | .lydian => [0, 2, 4, 6, 7, 9, 11]
  | .phrygian => [0, 1, 3, 5, 7, 8, 10]

/-- The family of the tonic chord of a mode. -/
def Mode.tonicFamily : Mode → Family
  | .minor | .dorian | .phrygian => .minor
  | _ => .major

/-- A key: a tonic and a mode. -/
structure Key where
  tonic : ZMod 12
  mode : Mode
  deriving DecidableEq, Repr

/-- The tonic triad of a key. -/
def Key.tonicChord (k : Key) : Chord :=
  ⟨k.tonic, if k.mode.tonicFamily = .minor then .min else .maj⟩

/-- Moving a key by `t` half steps. -/
def Key.transpose (t : ZMod 12) (k : Key) : Key := ⟨k.tonic + t, k.mode⟩

/-- The rules, named. -/
inductive Rule
  | prolongation | appliedDominant | diatonicFifth | leadingTone | twoBeforeFive | tritoneSub
  | fourFive | flatSixFive | plagal | subtonic | flatSixFlatSeven | lydianTwoFour
  | flatSevenFour | phrygianTwo | bluesFiveFour
  deriving DecidableEq, Repr

/-- A chord whose root is `a` above the tonic lies in the scale of the mode. -/
def inScale (m : Mode) (a : ZMod 12) (q : Quality) : Bool :=
  q.intervals.all fun i => m.steps.contains (a + i)

/-- The rules on intervals only: `d` is the root of `y` above the root of `x`, `ry` and `rx` the
roots of `y` and `x` above the tonic. The first rule that applies is returned. -/
def depRel (pop : Bool) (m : Mode) (d ry rx : ZMod 12) (qy qx : Quality) : Option Rule :=
  if d = 0 ∧ (qy.family = qx.family ∨ qy.family = .sus ∨ qx.family = .sus) then
    some .prolongation
  else if d = 7 ∧ qy.family = .major ∧ qy ≠ .maj7 then some .appliedDominant
  else if d = 7 ∧ inScale m ry qy ∧ inScale m rx qx then some .diatonicFifth
  else if d = 11 ∧ qy.family = .dim then some .leadingTone
  else if d = 7 ∧ qy.family = .minor then some .twoBeforeFive
  else if d = 1 ∧ qy = .dom7 ∧ qx ≠ .dom7 then some .tritoneSub
  else if rx = 7 ∧ qx.family = .major ∧ ry = 5 ∧
      (qy.family = .major ∨ (pop ∧ qy.family = .minor)) then some .fourFive
  else if rx = 7 ∧ qx.family = .major ∧ ry = 8 ∧
      (qy.family = .major ∨ (pop ∧ qy.family = .minor)) then some .flatSixFive
  else if pop then
    if rx = 0 ∧ qx.family = m.tonicFamily ∧ ry = 5 ∧ qy.family ≠ .dim then some .plagal
    else if rx = 0 ∧ qx.family = m.tonicFamily ∧ ry = 10 ∧ qy.family = .major then
      some .subtonic
    else if rx = 10 ∧ qx.family = .major ∧ ry = 8 ∧ qy.family = .major then
      some .flatSixFlatSeven
    else if rx = 5 ∧ ry = 2 ∧ qy.family = .major then some .lydianTwoFour
    else if rx = 5 ∧ ry = 10 ∧ qy.family = .major ∧ qx.family = .major then
      some .flatSevenFour
    else if rx = 0 ∧ qx.family = m.tonicFamily ∧ ry = 1 ∧ qy.family = .major then
      some .phrygianTwo
    else if rx = 5 ∧ ry = 7 ∧ qy.family = .major ∧ qx.family = .major then
      some .bluesFiveFour
    else none
  else none

/-- `dep pop k y x`: the rule, if any, by which `y` waits for the later chord `x` in key `k`. -/
def dep (pop : Bool) (k : Key) (y x : Chord) : Option Rule :=
  depRel pop k.mode (y.root - x.root) (y.root - k.tonic) (x.root - k.tonic) y.q x.q

/-- **The rules commute with transposition.** -/
theorem dep_transpose (pop : Bool) (k : Key) (t : ZMod 12) (y x : Chord) :
    dep pop (k.transpose t) (y.transpose t) (x.transpose t) = dep pop k y x := by
  simp [dep, Key.transpose, Chord.transpose, add_sub_add_right_eq_sub]

/-! ## The pile -/

/-- Settle the top of the pile (head of the list) by `x`, as long as the top may wait for `x`. -/
def settle (pop : Bool) (k : Key) (x : Chord) : List Chord → List Chord
  | [] => []
  | s :: st => if (dep pop k s x).isSome then settle pop k x st else s :: st

/-- One chord read: settle what it can, then wait on top. -/
def step (pop : Bool) (k : Key) (st : List Chord) (x : Chord) : List Chord :=
  x :: settle pop k x st

/-- The pile after reading a whole progression, top first. -/
def pileOf (pop : Bool) (k : Key) (prog : List Chord) : List Chord :=
  prog.foldl (step pop k) []

/-- The chords left waiting at the end, the tonic chord left out. -/
def leftOpen (pop : Bool) (k : Key) (prog : List Chord) : List Chord :=
  (pileOf pop k prog).filter (· ≠ k.tonicChord)

/-- A progression closes when only the tonic chord is left. -/
def Closes (pop : Bool) (k : Key) (prog : List Chord) : Prop :=
  pileOf pop k prog = [k.tonicChord]

instance (pop : Bool) (k : Key) (prog : List Chord) : Decidable (Closes pop k prog) :=
  inferInstanceAs (Decidable (_ = _))

theorem settle_transpose (pop : Bool) (k : Key) (t : ZMod 12) (x : Chord) (st : List Chord) :
    settle pop (k.transpose t) (x.transpose t) (st.map (Chord.transpose t)) =
      (settle pop k x st).map (Chord.transpose t) := by
  induction st with
  | nil => rfl
  | cons s st ih =>
    simp only [List.map_cons, settle, dep_transpose]
    split <;> simp [ih]

theorem foldl_step_transpose (pop : Bool) (k : Key) (t : ZMod 12) (prog st : List Chord) :
    (prog.map (Chord.transpose t)).foldl (step pop (k.transpose t)) (st.map (Chord.transpose t)) =
      (prog.foldl (step pop k) st).map (Chord.transpose t) := by
  induction prog generalizing st with
  | nil => rfl
  | cons x prog ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [← ih]
    simp [step, settle_transpose]

/-- **The pile commutes with transposition**: a progression and its pile move together. -/
theorem pileOf_transpose (pop : Bool) (k : Key) (t : ZMod 12) (prog : List Chord) :
    pileOf pop (k.transpose t) (prog.map (Chord.transpose t)) =
      (pileOf pop k prog).map (Chord.transpose t) := by
  exact foldl_step_transpose pop k t prog []

/-! ## The grammar the pile is meant to parse -/

/-- Head-final derivations: a chord derives itself, and a chord `y` that may wait for the head
`h` can be expanded in front of it. -/
inductive Derives (pop : Bool) (k : Key) : Chord → List Chord → Prop
  | single (h : Chord) : Derives pop k h [h]
  | prepare {y h : Chord} {u v : List Chord} :
      (dep pop k y h).isSome → Derives pop k y u → Derives pop k h v → Derives pop k h (u ++ v)

/-- Whatever the greedy pile closes is derived from the tonic chord (proved for every relation of
waiting in `GreedyParse.lean`, `greedySound`). -/
def GreedySound (pop : Bool) (k : Key) : Prop :=
  ∀ prog, Closes pop k prog → Derives pop k k.tonicChord prog

/-- Whatever is derived from the tonic chord, the greedy pile closes (proved for every relation
of waiting in `GreedyParse.lean`, `greedyComplete`). -/
def GreedyComplete (pop : Bool) (k : Key) : Prop :=
  ∀ prog, Derives pop k k.tonicChord prog → Closes pop k prog

/-! ## Loops -/

/-- The pairs of consecutive chords of a loop, the last one leading back to the first. -/
def cyclicPairs (l : List Chord) : List (Chord × Chord) := l.zip (l.rotate 1)

/-- How many steps of a loop settle the chord before them (repeated chords left out). -/
def resolutions (pop : Bool) (k : Key) (l : List Chord) : ℕ :=
  (cyclicPairs l).countP fun p => p.1 ≠ p.2 ∧ (dep pop k p.1 p.2).isSome

/-- The count does not depend on where the loop starts (proved in `LoopRotation.lean`). -/
def ResolutionsRotationInvariant : Prop :=
  ∀ pop k (l : List Chord) n, resolutions pop k (l.rotate n) = resolutions pop k l

/-- The rules that make a strong cadence into the tonic: a dominant, a leading-tone chord or a
tritone substitute. The pop approaches (plagal, ♭VII → I, …) and ii → V count as ordinary steps:
weighing them as cadences let a ii–V–I loop in C score higher in D Dorian (Cmaj7 → Dm9 read as
♭VII → i) or G Mixolydian (Dm → G read as a cadence). -/
def Rule.isCadential : Rule → Bool
  | .appliedDominant | .leadingTone | .tritoneSub => true
  | _ => false

/-- The part of the home score that ignores where the loop starts and ends, doubled to stay in
integers: a strong cadence into the tonic chord 6, any other settling step 2 (the step from the
last chord back to the first is one of the cyclic pairs); each chord in the scale 1, out of it
−2; each tonic chord 1; and −1 for a mode other than major or minor, which the chords alone
rarely establish. -/
def homeScoreCore (k : Key) (l : List Chord) : ℤ :=
  ((cyclicPairs l).map fun p =>
      match dep true k p.1 p.2 with
      | some r => if p.1 = p.2 then 0
          else if p.2.root = k.tonic ∧ p.2.q.family = k.mode.tonicFamily ∧ r.isCadential then 6
          else 2
      | none => (0 : ℤ)).sum +
    (l.map fun c =>
      (if inScale k.mode (c.root - k.tonic) c.q then 1 else -2) +
        (if c = k.tonicChord then 1 else (0 : ℤ))).sum +
    (if k.mode = .major ∨ k.mode = .minor then 0 else -1)

/-- The heuristic of the page for how much a loop, given as chords only, points to the tonic of
`k` as home: `homeScoreCore`, plus 2 when the last chord is not the tonic and may wait for it
(a loop written out usually ends where it turns back home). `Form.lean` replaces that last term
by the metre when the durations are known. -/
def homeScore (k : Key) (l : List Chord) : ℤ :=
  homeScoreCore k l +
    (match l.getLast? with
      | some c => if c ≠ k.tonicChord ∧ (dep true k c k.tonicChord).isSome then 2 else 0
      | none => 0)

/-! ## Examples in C (checked by evaluation) -/

section Examples

/-- C major, A minor and C minor. -/
def cMajor : Key := ⟨0, .major⟩
def cMinor : Key := ⟨0, .minor⟩
def aMinor : Key := ⟨9, .minor⟩
def cMixolydian : Key := ⟨0, .mixolydian⟩

def C : Chord := ⟨0, .maj⟩
def Cm : Chord := ⟨0, .min⟩
def Dm : Chord := ⟨2, .min⟩
def Dm7 : Chord := ⟨2, .min7⟩
def D : Chord := ⟨2, .maj⟩
def F : Chord := ⟨5, .maj⟩
def Fm : Chord := ⟨5, .min⟩
def G : Chord := ⟨7, .maj⟩
def G7 : Chord := ⟨7, .dom7⟩
def Am : Chord := ⟨9, .min⟩
def Ab : Chord := ⟨8, .maj⟩
def Bb : Chord := ⟨10, .maj⟩
def Eb : Chord := ⟨3, .maj⟩

/-- Authentic, plagal, Mixolydian, Aeolian and Lydian endings close. -/
theorem endings_close :
    Closes false cMajor [C, Dm7, G7, C] ∧ Closes true cMajor [C, F, C] ∧
      Closes true cMajor [C, F, Bb, C] ∧ Closes true cMajor [C, Ab, Bb, C] ∧
      Closes true cMajor [C, D, F, C] := by
  decide

/-- The half cadence and the deceptive cadence leave chords waiting; the plagal ending needs the
pop rules. -/
theorem endings_open :
    leftOpen true cMajor [C, F, G] = [G] ∧ leftOpen true cMajor [C, G7, Am] = [Am, G7] ∧
      ¬ Closes false cMajor [C, F, C] := by
  decide

/-- The singer/songwriter loop (vi–IV–I–V) scores the same for C major and A minor, and the
doo-wop loop (I–vi–IV–V) scores higher for C major. -/
theorem homeScore_examples :
    homeScore cMajor [Am, F, C, G] = homeScore aMinor [Am, F, C, G] ∧
      homeScore aMinor [C, Am, F, G] < homeScore cMajor [C, Am, F, G] := by
  decide

/-- A documented miss: on the double plagal loop (♭VII–IV–I) and the subtonic shuttle (I–♭VII),
which Open Music Theory hears in C Mixolydian, F major scores higher than C Mixolydian. -/
theorem homeScore_mixolydian_miss :
    homeScore cMixolydian [Bb, F, C] < homeScore ⟨5, .major⟩ [Bb, F, C] ∧
      homeScore cMixolydian [C, Bb] < homeScore ⟨5, .major⟩ [C, Bb] := by
  decide

/-- A ii–V–I loop with extended chords (Dm9 G13 Cmaj9 Dm9 G7 Cmaj7, written with their
sevenths): C major outscores D Dorian and G Mixolydian, which read the wrap Cmaj7 → Dm9 as
♭VII → i and Dm → G as v → I. -/
theorem homeScore_twoFiveOne :
    homeScore ⟨2, .dorian⟩ [Dm7, G7, ⟨0, .maj7⟩, Dm7, G7, ⟨0, .maj7⟩] <
        homeScore cMajor [Dm7, G7, ⟨0, .maj7⟩, Dm7, G7, ⟨0, .maj7⟩] ∧
      homeScore ⟨7, .mixolydian⟩ [Dm7, G7, ⟨0, .maj7⟩, Dm7, G7, ⟨0, .maj7⟩] <
        homeScore cMajor [Dm7, G7, ⟨0, .maj7⟩, Dm7, G7, ⟨0, .maj7⟩] := by
  decide

end Examples

end Progression
