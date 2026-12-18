module

public import MusicConjectures.Harmony.Modes

/-!
# Modulation: pivot chords, keys that share chords, emergent tonics

A **modulation** moves the home from one key to another. The common way in is a **pivot
chord**: a chord that belongs to both keys, heard first in the old key and then in the new one
(Em is iii in C and vi in G). An **emergent tonic** is a home that the music withholds and only
reveals later, for example in the chorus.

**Statements.**
* `sharedTriads_major`: how many triads C major shares with each major key, key by key around
  the note clock: all 7 with itself, 4 with the keys a fifth away (G, F), 2 with the keys two
  fifths away (D, B♭), and none further out.
* On every note clock whose generator goes round in at least 9 moves (`ProgressionClock.formHolds`,
  `ProgressionClock.form_of_order` in `FormByOrder.lean`): C major and A minor share all seven
  triads (same notes, another home); the pivots from C to G are C, Em, G and Am; a progression
  read section by section, each in its own key, closes in G when it modulates through the pivot
  Em.
* `emergentTonic`: a verse whose home score points to A minor, then a chorus that closes in
  C major.

## Sources

* M. Gotham et al., *Open Music Theory*, version 2: "Modulation" (pivot chords: a chord diatonic
  in both keys, heard in both); "Fragile, absent, and emergent tonics", pp. 639–642 (an emergent
  tonic is withheld until a later section).
-/

@[expose] public section

namespace Progression

/-- The seven triads of a key (`ProgressionClock.Key.triads`). -/
def Key.triads (k : Key) : List Chord := ProgressionClock.Key.triads (7 : ZMod 12) k

/-- The triads two keys share: the pivot chords between them. -/
def pivots (k₁ k₂ : Key) : List Chord := ProgressionClock.pivots (7 : ZMod 12) k₁ k₂

/-- C major against each major key on 0, 1, …, 11. -/
theorem sharedTriads_major :
    (List.range 12).map (fun t => (pivots ⟨0, .major⟩ ⟨(t : ZMod 12), .major⟩).length) =
      [7, 0, 2, 0, 0, 4, 0, 4, 0, 0, 2, 0] := by
  decide

/-- A piece in sections, each read in its own key. -/
abbrev Sections := List (Key × List Chord)

/-- Each section closes in its key, except that a section may end open when the next one starts
with a chord that settles its last waiting chord in the next key (here, simply: the last section
closes and every section's waiting chords are pivots into the next key). -/
def closesBySections (pop : Bool) (l : Sections) : Bool :=
  ProgressionClock.closesBySections (7 : ZMod 12) pop l

/-- All 72 keys: 12 tonics, 6 modes. -/
def allKeys : List Key := ProgressionClock.allKeys 12

/-- The key a loop points to: the first key with the highest home score. -/
def impliedHome (l : List Chord) : Option Key := ProgressionClock.impliedHome (7 : ZMod 12) l

/-- **An emergent tonic.** The verse loop Am F G Am points to A minor; the chorus F G C closes in
C major, which the verse never confirmed. -/
theorem emergentTonic :
    impliedHome [Am, F, G, Am] = some ⟨9, .minor⟩ ∧ Closes true ⟨0, .major⟩ [C, F, G, C] := by
  decide

end Progression
