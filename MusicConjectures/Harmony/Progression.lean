module

public import MusicConjectures.Harmony.ClockReading
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.List.Rotate
public import Mathlib.Algebra.Group.Basic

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

@[expose] public section

namespace Progression

/-- The notes of a quality, from its root. -/
def Quality.intervals : Quality → List (ZMod 12)
  | .maj => [0, 4, 7] | .min => [0, 3, 7] | .dom7 => [0, 4, 7, 10] | .min7 => [0, 3, 7, 10]
  | .maj7 => [0, 4, 7, 11] | .dim => [0, 3, 6] | .hdim => [0, 3, 6, 10] | .dim7 => [0, 3, 6, 9]
  | .sus4 => [0, 5, 7] | .sus2 => [0, 2, 7] | .six => [0, 4, 7, 9] | .add9 => [0, 4, 7, 2]
  | .dom7sus4 => [0, 5, 7, 10]

/-- A chord: a root on the 12-note clock and a quality. -/
abbrev Chord := ProgressionClock.Chord 12

/-- The scale steps of a mode, from its tonic. -/
def Mode.steps : Mode → List (ZMod 12)
  | .major => [0, 2, 4, 5, 7, 9, 11]
  | .minor => [0, 2, 3, 5, 7, 8, 10]
  | .mixolydian => [0, 2, 4, 5, 7, 9, 10]
  | .dorian => [0, 2, 3, 5, 7, 9, 10]
  | .lydian => [0, 2, 4, 6, 7, 9, 11]
  | .phrygian => [0, 1, 3, 5, 7, 8, 10]

/-- A key: a tonic and a mode on the 12-note clock. -/
abbrev Key := ProgressionClock.Key 12

/-- A chord whose root is `a` above the tonic lies in the scale of the mode: the rule of
`ProgressionClock.inScale` on 12 notes with the fifth. -/
def inScale (m : Mode) (a : ZMod 12) (q : Quality) : Bool :=
  ProgressionClock.inScale (7 : ZMod 12) m a q

/-- The rules on intervals only: `d` is the root of `y` above the root of `x`, `ry` and `rx` the
roots of `y` and `x` above the tonic. The first rule that applies is returned. They are written
once, on the chain of fifths, in `ProgressionClock.depRel`; this is that rule set on 12 notes with
the fifth of 7 half steps. -/
def depRel (pop : Bool) (m : Mode) (d ry rx : ZMod 12) (qy qx : Quality) : Option Rule :=
  ProgressionClock.depRel (7 : ZMod 12) pop m d ry rx qy qx

/-- `dep pop k y x`: the rule, if any, by which `y` waits for the later chord `x` in key `k`
(`ProgressionClock.dep` with the fifth of 7 half steps). -/
def dep (pop : Bool) (k : Key) (y x : Chord) : Option Rule := ProgressionClock.dep (7 : ZMod 12) pop k y x

/-- **The rules commute with transposition.** -/
theorem dep_transpose (pop : Bool) (k : Key) (t : ZMod 12) (y x : Chord) :
    dep pop (k.transpose t) (y.transpose t) (x.transpose t) = dep pop k y x :=
  ProgressionClock.dep_transpose _ pop k t y x

/-! ## The pile -/

/-- The relation of waiting of the pile: `y` may wait for `x` by some rule. -/
def waits (pop : Bool) (k : Key) (y x : Chord) : Bool := (dep pop k y x).isSome

/-- The pile after reading a whole progression, top first: each chord settles the top of the pile
as long as the top may wait for it, then waits on top (`Pile.pileOf`). -/
def pileOf (pop : Bool) (k : Key) (prog : List Chord) : List Chord :=
  ProgressionClock.pileOf (7 : ZMod 12) pop k prog

/-- The chords left waiting at the end, the tonic chord left out. -/
def leftOpen (pop : Bool) (k : Key) (prog : List Chord) : List Chord :=
  ProgressionClock.leftOpen (7 : ZMod 12) pop k prog

/-- A progression closes when only the tonic chord is left. -/
def Closes (pop : Bool) (k : Key) (prog : List Chord) : Prop :=
  ProgressionClock.Closes (7 : ZMod 12) pop k prog

instance (pop : Bool) (k : Key) (prog : List Chord) : Decidable (Closes pop k prog) :=
  inferInstanceAs (Decidable (ProgressionClock.Closes _ _ _ _))

/-- **The pile commutes with transposition**: a progression and its pile move together. -/
theorem pileOf_transpose (pop : Bool) (k : Key) (t : ZMod 12) (prog : List Chord) :
    pileOf pop (k.transpose t) (prog.map (ProgressionClock.Chord.transpose t)) =
      (pileOf pop k prog).map (ProgressionClock.Chord.transpose t) :=
  ProgressionClock.pileOf_transpose _ pop k t prog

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
abbrev cyclicPairs (l : List Chord) : List (Chord × Chord) := ProgressionClock.cyclicPairs l

/-- How many steps of a loop settle the chord before them (repeated chords left out). -/
def resolutions (pop : Bool) (k : Key) (l : List Chord) : ℕ :=
  (cyclicPairs l).countP fun p => p.1 ≠ p.2 ∧ (dep pop k p.1 p.2).isSome

/-- The count does not depend on where the loop starts (proved in `LoopRotation.lean`). -/
def ResolutionsRotationInvariant : Prop :=
  ∀ pop k (l : List Chord) n, resolutions pop k (l.rotate n) = resolutions pop k l

/-- The part of the home score that ignores where the loop starts and ends
(`ProgressionClock.homeScoreCore`; strong cadences are `Rule.isCadential`). -/
def homeScoreCore (k : Key) (l : List Chord) : ℤ := ProgressionClock.homeScoreCore (7 : ZMod 12) k l

/-- The heuristic of the page for how much a loop, given as chords only, points to the tonic of
`k` as home (`ProgressionClock.homeScore`). `Form.lean` replaces its last term by the metre when
the durations are known. -/
def homeScore (k : Key) (l : List Chord) : ℤ := ProgressionClock.homeScore (7 : ZMod 12) k l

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
