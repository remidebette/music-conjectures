module

public import MusicConjectures.Harmony.HarmonyClock

/-!
# Modes, bass, sections, phrase endings and loop readings on any note clock

The definitions of the rest of the harmony files are written once on the chain of a generator,
in `ClockReading.lean` (modes, bass, sections) and `FormReading.lean` (phrase endings, loop
readings); the 12-note files take them with the fifth of 7. This file checks the examples of those
files on other clocks:

* **Modes** (`Modes.lean`). On the chain the triads of a mode need no tuning: the third of a degree
  is `4` places (major) or `-3` (minor), its fifth `1` or `-6` (diminished), in `ℤ`
  (`triadFamily`). Two neighbour modes differ in exactly one degree, moved by `7` places, a
  chromatic half step: the colour note (`colourNotes`), on every clock at once.
* **Bass** (`Bass.lean`): slash chords, inversions, the cadential six-four, pedals, the weight of a
  tonic by its inversion.
* **Sections** (`Modulation.lean`): the triads of a key, the pivots between two keys, a piece in
  sections, the implied home.
* **Phrase endings** (`Form.lean`): the timed home, the cadence types, the period.
* **Loop readings** (`Loops.lean`): where a loop rests, Hearsight's ordered home test.

`formHolds g` gathers the examples of those files on a clock; they hold on 12, 19 and 31 notes
(`form_twelve`, `form_nineteen`, `form_thirtyOne`), and on every clock whose generator goes
round in at least 9 moves (`FormByOrder.lean`).
-/

@[expose] public section

namespace ProgressionClock

open Progression (Quality Mode Rule Family)

variable {n : ℕ} (g : ZMod n)

/-! ## Modes -/

/-- On 12 notes, the triads of every mode are those of `Modes.lean`: by definition, since
`Progression.triadFamily` is `triadFamily` (`ClockReading.lean`). -/
theorem triadFamily_twelve :
    ∀ m : Mode, ∀ i : Fin 7, triadFamily m i = Progression.triadFamily m i := fun _ _ => rfl

/-- The degrees at which two modes differ, with the places of the first and the second. -/
def differences (m p : Mode) : List (ℕ × ℤ × ℤ) :=
  ((List.range 7).zip ((Mode.chain m).zip (Mode.chain p))).filterMap fun ⟨i, a, b⟩ =>
    if a = b then none else some (i, a, b)

/-- **The colour notes, on every clock.** Mixolydian is major with its seventh 7 places down,
Lydian major with its fourth 7 places up, Dorian minor with its sixth 7 places up, Phrygian minor
with its second 7 places down: one degree each, moved by a chromatic half step. -/
theorem colourNotes :
    differences .mixolydian .major = [(6, -2, 5)] ∧ differences .lydian .major = [(3, 6, -1)] ∧
      differences .dorian .minor = [(5, 3, -4)] ∧ differences .phrygian .minor = [(1, -5, 2)] := by
  decide

/-! The bass (inversions, the cadential six-four, pedals) and the sections (the triads of a key,
pivots, the implied home) are in `ClockReading.lean`, where the 12-note files take them. -/

/-! ## Phrase endings -/

/-- On 12 notes, the endings are those of `Form.lean`. -/
theorem cadenceOf_twelve (k : Progression.Key) (l : List Progression.Chord) :
    cadenceOf (7 : ZMod 12) k l = Progression.cadenceOf k l := rfl

/-! ## The examples on a clock -/

/-- The examples of `Bass.lean`, `Modulation.lean`, `Form.lean` and `Loops.lean`, in C, on a
clock. -/
def formHolds (g : ZMod n) : Prop :=
  let C := ch g 0 .maj; let F := ch g (-1) .maj; let G := ch g 1 .maj; let G7 := ch g 1 .dom7
  let Am := ch g 3 .min; let Em := ch g 4 .min; let Dm := ch g 2 .min; let Dm7 := ch g 2 .min7
  let Bb := ch g (-2) .maj; let Am7 := ch g 3 .min7; let D7 := ch g 2 .dom7
  let cM : Key n := ⟨0, .major⟩; let gM : Key n := ⟨iv g 1, .major⟩
  let aM : Key n := ⟨iv g 3, .minor⟩
  -- Bass
  reading g [C.root', F.root', ⟨C, iv g 1⟩, G7.root', C.root'] = [C, F, G7, G7, C] ∧
    Closes g false cM (reading g [C.root', F.root', ⟨C, iv g 1⟩, G7.root', C.root']) ∧
    Closes g false cM (overPedal 0 C [C.root', ⟨F, 0⟩, ⟨G, 0⟩, C.root']) ∧
    tonicWeight g cM C.root' = 2 ∧ tonicWeight g cM ⟨C, iv g 4⟩ = 1 ∧
    tonicWeight g cM ⟨C, iv g 1⟩ = 0 ∧
  -- Sections
    ((List.range 4).map fun t => (pivots g cM ⟨iv g t, .major⟩).length) = [7, 4, 2, 0] ∧
    (pivots g cM aM).length = 7 ∧ pivots g cM gM = [C, Em, G, Am] ∧
    closesBySections g false [(cM, [C, Am, Dm7, G7, C, Em]), (gM, [Em, Am7, D7, G])] = true ∧
    impliedHome g [Am, F, G, Am] = some aM ∧
  -- Phrase endings
    timedHome g 4 [(C, 4), (Bb, 4)] = some ⟨0, .mixolydian⟩ ∧
    timedHome g 4 [(Bb, 4), (F, 4), (C, 8)] = some ⟨0, .mixolydian⟩ ∧
    cadenceOf g cM [C, F, G7, C] = .authentic ∧ cadenceOf g cM [C, F, C] = .plagal ∧
    cadenceOf g cM [C, F, G] = .half ∧ cadenceOf g cM [C, F, G7, Am] = .deceptive ∧
    G7 ∈ leftOpen g false cM [C, F, G7, Am] ∧
    IsPeriod g cM [C, F, G] [C, F, G7, C] ∧ ¬ IsPeriod g cM [C, F, G7, C] [C, F, G] ∧
  -- Loop readings
    restsOn g [C, Am, F, G] = [C] ∧ orderedHome g [(C, 4), (Am, 4), (F, 4), (G, 4)] = some cM ∧
    restsOn g [F, Dm, Am, G] = [F] ∧
    orderedHome g [(F, 4), (Dm, 4), (Am, 4), (G, 4)] = some ⟨iv g (-1), .lydian⟩ ∧
    orderedHome g [(Bb, 4), (F, 4), (C, 8)] = some ⟨iv g (-2), .lydian⟩

instance (g : ZMod n) : Decidable (formHolds g) := by unfold formHolds; infer_instance

theorem form_twelve : formHolds (7 : ZMod 12) := by decide +kernel

theorem form_nineteen : formHolds (11 : ZMod 19) := by decide +kernel

theorem form_thirtyOne : formHolds (18 : ZMod 31) := by decide +kernel

end ProgressionClock
