module

public import MusicConjectures.Harmony.ProgressionTwelve
public import MusicConjectures.Harmony.Loops

/-!
# Home, loop shapes and the metre on any note clock

`ProgressionClock.lean` moved the rules and the pile onto the chain of a generator, and
`ClockReading.lean` and `FormReading.lean` write once, for every note clock, what is built on them;
the 12-note files take those definitions with the fifth of 7. This file proves things about them:

* `homeScoreCore`, `homeScore`: on 12 notes with the fifth of 7 they are those of `Progression.lean`
  by definition (`homeScoreCore_twelve`, `homeScore_twelve`);
* `strong`, the strong root move of the loop shapes (in the sense of 12tone, see `Loops.lean`): a
  half or whole step, a fourth or a fifth, so the places `±1`, `±2`, `±5` of the chain; on 12
  notes it is the table of `Loops.lean` (`strong_twelve`), and **every settling step other than a
  prolongation and the pop II → IV is strong, on every clock and for every generator**
  (`settles_strong`, proved in `FormReading.lean`, where `Loops.settles_strong` takes it on 12);
* `metreHome` (`Form.lean`): the key a loop with durations points to, searched among the `6 n` keys
  of the clock; on 19 and 31 notes it finds the same homes as on 12 for the shuttle, the double
  plagal, the ii–V–I, the doo-wop loop, the singer/songwriter loop and the lament
  (`metreHome_nineteen`, `metreHome_thirtyOne`);
* the colour chords of `Colour.lean` (the 12-bar blues, sus chords, added sixths and ninths) and the
  characteristic cadence of each mode (`Modes.cadence_closes`) behave on 19 and 31 notes as on 12
  (`colour_nineteen`, `colour_thirtyOne`).

The rest (modes, bass, sections, phrase endings, loop readings) is in `FormClock.lean`.
-/

@[expose] public section

namespace ProgressionClock

open Progression (Quality Mode Rule Family)

variable {n : ℕ} (g : ZMod n)

/-! ## On 12 notes -/

theorem tonicChord_twelve (k : Progression.Key) :
    Key.tonicChord k = k.tonicChord := rfl

theorem dep_twelve (pop : Bool) (k : Progression.Key) (y x : Progression.Chord) :
    dep (7 : ZMod 12) pop k y x = Progression.dep pop k y x := rfl

/-- **On 12 notes with the fifth of 7, the home score is that of `Progression.lean`**: by
definition, since `Progression.homeScoreCore` is this score. -/
theorem homeScoreCore_twelve (k : Progression.Key) (l : List Progression.Chord) :
    homeScoreCore (7 : ZMod 12) k l = Progression.homeScoreCore k l := rfl

theorem homeScore_twelve (k : Progression.Key) (l : List Progression.Chord) :
    homeScore (7 : ZMod 12) k l = Progression.homeScore k l := rfl

theorem strong_twelve : ∀ a b : ZMod 12, strong (7 : ZMod 12) a b = Progression.strong a b := by
  decide

/-! ## The metre-weighted home -/

/-- The examples of `Form.metreHome_examples` on a clock: the shuttle I–♭VII and the double plagal
♭VII–IV–I in C Mixolydian, the ii–V–I and the doo-wop loop in C major, vi–IV–I–V in A minor, the
lament i–♭VII–♭VI–V in C minor. -/
def metreHomesHold (g : ZMod n) : Prop :=
  let C := ch g 0 .maj; let Bb := ch g (-2) .maj; let F := ch g (-1) .maj
  let Dm7 := ch g 2 .min7; let G7 := ch g 1 .dom7; let Cmaj7 := ch g 0 .maj7
  let Am := ch g 3 .min; let G := ch g 1 .maj; let Cm := ch g 0 .min; let Ab := ch g (-4) .maj
  metreHome g 3 [(C, 4), (Bb, 4)] = some ⟨0, .mixolydian⟩ ∧
    metreHome g 4 [(Bb, 4), (F, 4), (C, 8)] = some ⟨0, .mixolydian⟩ ∧
    metreHome g 3 [(Dm7, 2), (G7, 2), (Cmaj7, 4)] = some ⟨0, .major⟩ ∧
    metreHome g 4 [(C, 4), (Am, 4), (F, 4), (G, 4)] = some ⟨0, .major⟩ ∧
    metreHome g 4 [(Am, 4), (F, 4), (C, 4), (G, 4)] = some ⟨iv g 3, .minor⟩ ∧
    metreHome g 4 [(Cm, 4), (Bb, 4), (Ab, 4), (G, 4)] = some ⟨0, .minor⟩

instance (g : ZMod n) : Decidable (metreHomesHold g) := by unfold metreHomesHold; infer_instance

theorem metreHome_twelve : metreHomesHold (7 : ZMod 12) := by decide +kernel

theorem metreHome_nineteen : metreHomesHold (11 : ZMod 19) := by decide +kernel

theorem metreHome_thirtyOne : metreHomesHold (18 : ZMod 31) := by decide +kernel

/-! ## Colour chords and the modal cadences on a clock -/

/-- `Colour.lean` and `Modes.cadence_closes` on a clock: the 12-bar blues ends on I7 with the
pop rules and leaves V7 waiting without them; sus chords prolong; an added sixth or ninth on the
last tonic closes; the characteristic cadence of each mode (V–I, ♭VI–♭VII–i, ♭VII–I, IV–i in
Dorian, II–IV–I, ♭II–i) closes. -/
def colourHolds (g : ZMod n) : Prop :=
  let C := ch g 0 .maj; let Cm := ch g 0 .min; let C7 := ch g 0 .dom7; let F7 := ch g (-1) .dom7
  let G7 := ch g 1 .dom7; let Dm7 := ch g 2 .min7; let F := ch g (-1) .maj
  let Gsus4 := ch g 1 .sus4; let Csus4 := ch g 0 .sus4
  let G := ch g 1 .maj; let Ab := ch g (-4) .maj; let Bb := ch g (-2) .maj
  let D := ch g 2 .maj; let Db := ch g (-5) .maj
  let blues := [C7, F7, C7, C7, F7, F7, C7, C7, G7, F7, C7, C7]
  let k : Key n := ⟨0, .major⟩
  pileOf g true k blues = [C7] ∧ pileOf g false k blues ≠ [C7] ∧
    Closes g false k [C, Dm7, Gsus4, G7, C] ∧ Closes g false k [C, F, G7, Csus4, C] ∧
    pileOf g false k [C, Dm7, G7, ch g 0 .six] = [ch g 0 .six] ∧
    pileOf g false k [C, Dm7, G7, ch g 0 .add9] = [ch g 0 .add9] ∧
    Closes g true ⟨0, .major⟩ [C, G, C] ∧ Closes g true ⟨0, .minor⟩ [Cm, Ab, Bb, Cm] ∧
    Closes g true ⟨0, .mixolydian⟩ [C, Bb, C] ∧ Closes g true ⟨0, .dorian⟩ [Cm, F, Cm] ∧
    Closes g true ⟨0, .lydian⟩ [C, D, F, C] ∧ Closes g true ⟨0, .phrygian⟩ [Cm, Db, Cm]

instance (g : ZMod n) : Decidable (colourHolds g) := by unfold colourHolds; infer_instance

theorem colour_twelve : colourHolds (7 : ZMod 12) := by decide +kernel

theorem colour_nineteen : colourHolds (11 : ZMod 19) := by decide +kernel

theorem colour_thirtyOne : colourHolds (18 : ZMod 31) := by decide +kernel

end ProgressionClock
