module

public import MusicConjectures.Harmony.Progression

/-!
# Modes: rotations of the major scale, colour notes, chords, and cadences

The six modes of `Progression.Mode` (major or Ionian, natural minor or Aeolian, Mixolydian,
Dorian, Lydian, Phrygian) are what the sketchpads light on the Tonnetz and the pads. This file
checks what the page shows about them:

* `steps_eq_rotation`: each mode is the major scale started on another degree (the white notes
  from C, D, E, F, G or A).
* `colourNote_*`: each mode differs from major or from natural minor in exactly one note, its
  **colour note**: Mixolydian ♭7 (te), Lydian ♯4 (fi), Dorian ♮6 (la), Phrygian ♭2 (ra).
* `triads_*`: the triad families on the seven degrees of each mode.
* `cadence_*`: the characteristic cadence of each mode closes the pile in that mode (pop rules):
  V → I, ♭VI → ♭VII → i, ♭VII → I, IV → i, II → IV → I, ♭II → i.

## Sources

* M. Gotham et al., *Open Music Theory*, version 2: "Diatonic modes", pp. 673–675 (modes as
  rotations of the major scale; colour notes); "Modal schemas", pp. 626–633 (modes grouped by a
  major or minor tonic, colour notes, and the modal cadences and shuttles), after N. Biamonte,
  Music Theory Spectrum 32(2) (2010) and P. Tagg, *Everyday Tonality* (2011).
-/

@[expose] public section

namespace Progression

/-- The degree of the major scale a mode starts on. -/
def Mode.degree : Mode → ℕ
  | .major => 0 | .dorian => 1 | .phrygian => 2 | .lydian => 3 | .mixolydian => 4 | .minor => 5

/-- The major scale rotated to start on degree `d`, measured from its new first note. -/
def rotation (d : ℕ) : List (ZMod 12) :=
  ((Mode.major.steps.rotate d).map fun x => x - Mode.major.steps.getD d 0)

/-- **Every mode is a rotation of the major scale.** -/
theorem steps_eq_rotation : ∀ m : Mode, m.steps = rotation m.degree := by
  intro m; cases m <;> decide

/-- The notes of `m` that differ from the same degree of `p`. -/
def differences (m p : Mode) : List (ℕ × ZMod 12) :=
  ((List.range 7).zip (m.steps.zip p.steps)).filterMap fun ⟨i, a, b⟩ =>
    if a = b then none else some (i, a)

/-- Mixolydian is major with a flat seventh (te, 10 half steps above the tonic). -/
theorem colourNote_mixolydian : differences .mixolydian .major = [(6, 10)] := by decide

/-- Lydian is major with a raised fourth (fi, 6 half steps). -/
theorem colourNote_lydian : differences .lydian .major = [(3, 6)] := by decide

/-- Dorian is natural minor with a natural sixth (la, 9 half steps). -/
theorem colourNote_dorian : differences .dorian .minor = [(5, 9)] := by decide

/-- Phrygian is natural minor with a flat second (ra, 1 half step). -/
theorem colourNote_phrygian : differences .phrygian .minor = [(1, 1)] := by decide

/-- The family of the triad on degree `i` of a mode, built from scale thirds: `none` if it is
not a major, minor or diminished triad. -/
def triadFamily (m : Mode) (i : ℕ) : Option Family :=
  let s := m.steps
  let r := s.getD (i % 7) 0
  let third := s.getD ((i + 2) % 7) 0 - r
  let fifth := s.getD ((i + 4) % 7) 0 - r
  if third = 4 ∧ fifth = 7 then some .major
  else if third = 3 ∧ fifth = 7 then some .minor
  else if third = 3 ∧ fifth = 6 then some .dim
  else none

/-- The seven triads of a mode, degree by degree. -/
def triads (m : Mode) : List (Option Family) := (List.range 7).map (triadFamily m)

/-- Major: I ii iii IV V vi vii°. -/
theorem triads_major : triads .major =
    [some .major, some .minor, some .minor, some .major, some .major, some .minor, some .dim] := by
  decide

/-- Mixolydian: I ii iii° IV v vi ♭VII (the colour note turns V minor and adds ♭VII). -/
theorem triads_mixolydian : triads .mixolydian =
    [some .major, some .minor, some .dim, some .major, some .minor, some .minor, some .major] := by
  decide

/-- Lydian: I II iii ♯iv° V vi vii (the colour note gives the major II). -/
theorem triads_lydian : triads .lydian =
    [some .major, some .major, some .minor, some .dim, some .major, some .minor, some .minor] := by
  decide

/-- Dorian: i ii ♭III IV v vi° ♭VII (the colour note gives the major IV). -/
theorem triads_dorian : triads .dorian =
    [some .minor, some .minor, some .major, some .major, some .minor, some .dim, some .major] := by
  decide

/-- Phrygian: i ♭II ♭III iv v° ♭VI ♭vii (the colour note gives the major ♭II). -/
theorem triads_phrygian : triads .phrygian =
    [some .minor, some .major, some .major, some .minor, some .dim, some .major, some .minor] := by
  decide

/-- Natural minor: i ii° ♭III iv v ♭VI ♭VII. -/
theorem triads_minor : triads .minor =
    [some .minor, some .dim, some .major, some .minor, some .minor, some .major, some .major] := by
  decide

/-- **The characteristic cadence of each mode closes**, on C, with the pop rules. -/
theorem cadence_closes :
    Closes true ⟨0, .major⟩ [⟨0, .maj⟩, ⟨7, .maj⟩, ⟨0, .maj⟩] ∧
    Closes true ⟨0, .minor⟩ [⟨0, .min⟩, ⟨8, .maj⟩, ⟨10, .maj⟩, ⟨0, .min⟩] ∧
    Closes true ⟨0, .mixolydian⟩ [⟨0, .maj⟩, ⟨10, .maj⟩, ⟨0, .maj⟩] ∧
    Closes true ⟨0, .dorian⟩ [⟨0, .min⟩, ⟨5, .maj⟩, ⟨0, .min⟩] ∧
    Closes true ⟨0, .lydian⟩ [⟨0, .maj⟩, ⟨2, .maj⟩, ⟨5, .maj⟩, ⟨0, .maj⟩] ∧
    Closes true ⟨0, .phrygian⟩ [⟨0, .min⟩, ⟨1, .maj⟩, ⟨0, .min⟩] := by
  decide

/-- Each of those cadences uses a chord holding the colour note: ♭VII holds te, IV in Dorian holds
la, II holds fi, ♭II holds ra (as members of the chord, from the tonic 0). -/
theorem cadence_holds_colourNote :
    (10 : ZMod 12) ∈ Quality.maj.intervals.map (· + 10) ∧
    (9 : ZMod 12) ∈ Quality.maj.intervals.map (· + 5) ∧
    (6 : ZMod 12) ∈ Quality.maj.intervals.map (· + 2) ∧
    (1 : ZMod 12) ∈ Quality.maj.intervals.map (· + 1) := by
  decide

end Progression
