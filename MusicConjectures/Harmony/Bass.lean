module

public import MusicConjectures.Harmony.Progression

/-!
# The bass: inversions, the cadential six-four, pedal points, fragile tonics

`Progression.lean` reads chords by their roots. What the bass plays changes how a chord is
heard, and this file adds three cases.

* **Inversions.** A *slash chord* `C/E` is a chord with another of its notes in the bass:
  first inversion (third in the bass), second inversion (fifth), third inversion (seventh).
* **The cadential six-four.** A tonic triad in second inversion (`C/G`) right before the
  dominant on the same bass embellishes that dominant: it is heard as part of V, not as I.
  `reading` rewrites it as the dominant it belongs to.
* **Pedal points.** Chords over a held bass note lean on the chord of that note: `overPedal`
  reads each chord above the pedal as a prolongation of the pedal chord.
* **Fragile tonics.** A tonic played inverted sounds weaker than one in root position;
  `tonicWeight` grades that.

**Statements.**
* `cadentialSixFour_closes`: C F C/G G7 C closes when C/G is read with the dominant. Read
  naively as a tonic, the C/G settles the F early and the G7 has to start again.
* `reading_rootPosition`: progressions in root position are read as they are.
* `pedal_closes`: a tonic pedal under F and G closes on C.

## Sources

* M. Gotham et al., *Open Music Theory*, version 2: "Embellishing tones", p. 398 (pedal tones:
  static notes in the bass under changing chords); "Strengthening endings with cadential 6/4",
  p. 401 (the six-four embellishes the dominant and resolves with it); "Fragile, absent, and
  emergent tonics", p. 640 (a fragile tonic weakened by inversion).
-/

@[expose] public section

namespace Progression

/-- A chord and the note in its bass, on the 12-note clock. -/
abbrev SlashChord := ProgressionClock.SlashChord 12

/-- Which chord note is in the bass: 0 root, 1 third, 2 fifth, 3 seventh; `none` if the bass is
not a chord note (a pedal). -/
def SlashChord.inversion (s : SlashChord) : Option ℕ :=
  ProgressionClock.SlashChord.inversion (7 : ZMod 12) s

/-- `s` is a cadential six-four before `x`: a major triad in second inversion whose bass is the
root of the major (dominant) chord `x`, a fifth above the triad's root. -/
def isCadentialSixFour (s : SlashChord) (x : Chord) : Bool :=
  ProgressionClock.isCadentialSixFour (7 : ZMod 12) s x

/-- The chords as heard: a cadential six-four is heard as the dominant that follows it. -/
def reading (l : List SlashChord) : List Chord := ProgressionClock.reading (7 : ZMod 12) l

/-- Read over a pedal: each chord whose bass is the pedal note `p` is heard as a prolongation of
`pc` (the chord of the pedal). -/
def overPedal (p : ZMod 12) (pc : Chord) (prog : List SlashChord) : List Chord :=
  ProgressionClock.overPedal p pc prog

/-- How firmly a tonic chord is stated: 2 in root position, 1 in first inversion, 0 otherwise. -/
def tonicWeight (k : Key) (s : SlashChord) : ℕ := ProgressionClock.tonicWeight (7 : ZMod 12) k s

section Examples

open Progression

/-- C F C/G G7 C: read with the cadential six-four it closes; read naively it also closes, but
with the C/G heard as a return home and the G7 as a fresh tension (the pile is emptied one chord
too early). -/
theorem cadentialSixFour_closes :
    reading [C.root', F.root', ⟨C, 7⟩, G7.root', C.root'] = [C, F, G7, G7, C] ∧
      Closes false cMajor (reading [C.root', F.root', ⟨C, 7⟩, G7.root', C.root']) ∧
      pileOf false cMajor [C, F, C] ≠ pileOf false cMajor [C, F, G7] := by
  decide

/-- A chord in root position has its root in the bass. -/
theorem inversion_root' (c : Chord) : SlashChord.inversion c.root' = some 0 :=
  ProgressionClock.inversion_root' _ c

/-- In root position nothing is reinterpreted. -/
theorem reading_rootPosition (l : List Chord) : reading (l.map ProgressionClock.Chord.root') = l :=
  ProgressionClock.reading_rootPosition _ l

/-- A tonic pedal (C in the bass) under F and G: read over the pedal, the passage prolongs C and
closes. -/
theorem pedal_closes :
    Closes false cMajor (overPedal 0 C [C.root', ⟨F, 0⟩, ⟨G, 0⟩, C.root']) := by
  decide

/-- The tonic in root position weighs 2, in first inversion (C/E, a fragile tonic) 1. -/
theorem tonicWeight_examples :
    tonicWeight cMajor C.root' = 2 ∧ tonicWeight cMajor ⟨C, 4⟩ = 1 ∧
      tonicWeight cMajor ⟨C, 7⟩ = 0 := by
  decide

end Examples

end Progression
