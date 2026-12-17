module

public import Mathlib.Data.Fintype.Defs
public import Mathlib.Tactic.DeriveFintype

/-!
# The names the harmony files share

Chord qualities and their families, modes, and the names of the rules: what `Progression.lean`
(12 notes) and `ProgressionClock.lean` (any note clock) both read. The rules themselves are
written once, in `ProgressionClock.depRel`.
-/

@[expose] public section

namespace Progression

/-- Chord qualities used by the sketchpads. -/
inductive Quality
  | maj | min | dom7 | min7 | maj7 | dim | hdim | dim7
  | sus4 | sus2 | six | add9 | dom7sus4
  deriving DecidableEq, Repr

/-- All the qualities, in the order of `Quality`. -/
def allQualities : List Quality :=
  [.maj, .min, .dom7, .min7, .maj7, .dim, .hdim, .dim7, .sus4, .sus2, .six, .add9, .dom7sus4]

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

/-- Modes of a key. -/
inductive Mode
  | major | minor | mixolydian | dorian | lydian | phrygian
  deriving DecidableEq, Repr

/-- The family of the tonic chord of a mode. -/
def Mode.tonicFamily : Mode → Family
  | .minor | .dorian | .phrygian => .minor
  | _ => .major

/-- The rules, named. -/
inductive Rule
  | prolongation | appliedDominant | diatonicFifth | leadingTone | twoBeforeFive | tritoneSub
  | fourFive | flatSixFive | plagal | subtonic | flatSixFlatSeven | lydianTwoFour
  | flatSevenFour | phrygianTwo | bluesFiveFour
  deriving DecidableEq, Repr

instance : Fintype Quality :=
  ⟨⟨{.maj, .min, .dom7, .min7, .maj7, .dim, .hdim, .dim7, .sus4, .sus2, .six, .add9, .dom7sus4},
    by decide⟩, fun q => by cases q <;> decide⟩

end Progression
