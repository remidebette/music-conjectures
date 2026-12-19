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
* For every note clock (`ProgressionClock.colourByOrder`, `ClockByOrder.lean`): the 12-bar blues
  with sevenths on every chord closes with the pop rules and not without them (V7 → IV7 is not a
  classical resolution); Gsus4 → G7 → C and Csus4 → C close; a progression ending on C6 or Cadd9
  closes. These are `ProgressionClock.colourHolds g`, which holds exactly when the generator `g`
  goes round in at least 3 moves, so on 12 notes with the fifth of 7.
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

/-- A tonic seventh is of the tonic family. -/
theorem tonicSeventh_isTonic : C7.q.family = cMajor.tonicChord.q.family := by
  decide

end Progression
