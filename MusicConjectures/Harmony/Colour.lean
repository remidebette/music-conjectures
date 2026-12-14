module

public import MusicConjectures.Harmony.Progression

/-!
# Colour chords: notes added for colour, not tension

Some chords carry a note that, in the common-practice reading, would ask to resolve, but that a
style hears as colour.

* **Blues sevenths.** In the 12-bar blues every chord may be a dominant seventh (I7, IV7, V7).
  I7 is still home, and V7 may move to IV7 before I7. The family of `dom7` is major, so a tonic
  seventh counts as the tonic in the pile, and the pop rule `bluesFiveFour` lets V wait for IV.
* **Sus chords.** A sus chord replaces the third by the fourth (sus4) or the second (sus2). It
  often, but not always, moves to the chord with the third on the same root. In the pile a sus
  chord *prolongs* any chord on its root, so Gsus4 G7 C and Csus4 C both close.
* **Added sixth and ninth.** C6 and Cadd9 keep the major family: they close a progression as the
  tonic does.

**Statements.**
* `twelveBar_closes`: the 12-bar blues with sevenths on every chord closes with the pop rules,
  and does not close without them (V7 → IV7 is not a classical resolution).
* `sus_closes`: Gsus4 → G7 → C and Csus4 → C close.
* `colourTonic_closes`: a progression ending on C6 or Cadd9 closes.
* `tonicSeventh_isTonic`: a tonic seventh (C7 in C) is read as the tonic chord's family.

## Sources

* M. Gotham et al., *Open Music Theory*, version 2: "Pop schemas", p. 605 (the 12-bar blues,
  with dominant sevenths in every chord as a common variation); "Blues-based schemas",
  pp. 607–608 (plagal motion, the flat seventh); "Chord symbols", pp. 534–535 (added notes,
  added sixth, sus chords and their usual resolution to the same root).
-/

@[expose] public section

namespace Progression

def C7 : Chord := ⟨0, .dom7⟩
def F7 : Chord := ⟨5, .dom7⟩
def Gsus4 : Chord := ⟨7, .sus4⟩
def Csus4 : Chord := ⟨0, .sus4⟩
def C6 : Chord := ⟨0, .six⟩
def Cadd9 : Chord := ⟨0, .add9⟩

/-- The 12-bar blues in C, one chord a bar, sevenths everywhere. -/
def twelveBar : List Chord := [C7, F7, C7, C7, F7, F7, C7, C7, G7, F7, C7, C7]

/-- The pile of the 12-bar blues ends on the tonic family with the pop rules (V7 waits for IV7,
IV7 for I7), but leaves V7 waiting without them. -/
theorem twelveBar_closes :
    pileOf true cMajor twelveBar = [C7] ∧ pileOf false cMajor twelveBar ≠ [C7] := by
  decide

/-- Sus chords prolong the chord on their root. -/
theorem sus_closes :
    Closes false cMajor [C, Dm7, Gsus4, G7, C] ∧ Closes false cMajor [C, F, G7, Csus4, C] := by
  decide

/-- An added sixth or ninth on the last tonic still closes: the pile ends on one chord of the
tonic family. -/
theorem colourTonic_closes :
    pileOf false cMajor [C, Dm7, G7, C6] = [C6] ∧ pileOf false cMajor [C, Dm7, G7, Cadd9] = [Cadd9] := by
  decide

/-- A tonic seventh is of the tonic family. -/
theorem tonicSeventh_isTonic : C7.q.family = cMajor.tonicChord.q.family := by
  decide

end Progression
