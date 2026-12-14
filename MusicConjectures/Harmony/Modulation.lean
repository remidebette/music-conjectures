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
* `sharedTriads_relative`: C major and A minor share all seven triads (same notes, another home).
* `pivot_C_G`: the pivots from C to G are C, Em, G and Am.
* `sections_close`: a progression read section by section, each in its own key, closes in G
  when it modulates through the pivot Em.
* `emergentTonic`: a verse whose home score points to A minor, then a chorus that closes in
  C major.

## Sources

* M. Gotham et al., *Open Music Theory*, version 2: "Modulation" (pivot chords: a chord diatonic
  in both keys, heard in both); "Fragile, absent, and emergent tonics", pp. 639–642 (an emergent
  tonic is withheld until a later section).
-/

@[expose] public section

namespace Progression

/-- The quality of a triad family. -/
def Family.triad : Family → Quality
  | .major => .maj | .minor => .min | .dim => .dim | .sus => .sus4

/-- The seven triads of a key. -/
def Key.triads (k : Key) : List Chord :=
  ((List.range 7).filterMap fun i =>
    (triadFamily k.mode i).map fun f => (⟨k.tonic + k.mode.steps.getD i 0, f.triad⟩ : Chord))

/-- The triads two keys share: the pivot chords between them. -/
def pivots (k₁ k₂ : Key) : List Chord := k₁.triads.filter (· ∈ k₂.triads)

/-- C major against each major key on 0, 1, …, 11. -/
theorem sharedTriads_major :
    (List.range 12).map (fun t => (pivots ⟨0, .major⟩ ⟨(t : ZMod 12), .major⟩).length) =
      [7, 0, 2, 0, 0, 4, 0, 4, 0, 0, 2, 0] := by
  decide

/-- C major and its relative minor share every triad. -/
theorem sharedTriads_relative : (pivots ⟨0, .major⟩ ⟨9, .minor⟩).length = 7 := by
  decide

/-- The pivots from C to G. -/
theorem pivot_C_G : pivots ⟨0, .major⟩ ⟨7, .major⟩ = [C, ⟨4, .min⟩, G, Am] := by
  decide

/-- A piece in sections, each read in its own key. -/
abbrev Sections := List (Key × List Chord)

/-- Each section closes in its key, except that a section may end open when the next one starts
with a chord that settles its last waiting chord in the next key (here, simply: the last section
closes and every section's waiting chords are pivots into the next key). -/
def closesBySections (pop : Bool) : Sections → Bool
  | [] => false
  | [(k, l)] => decide (Closes pop k l)
  | (k, l) :: (k', l') :: rest =>
      (leftOpen pop k l).all (· ∈ pivots k k') && closesBySections pop ((k', l') :: rest)

/-- C Am Dm7 G7 C, then the pivot Em leaving C open, then Em Am7 D7 G closing in G. -/
theorem sections_close :
    closesBySections false
      [(⟨0, .major⟩, [C, Am, Dm7, G7, C, ⟨4, .min⟩]),
       (⟨7, .major⟩, [⟨4, .min⟩, ⟨9, .min7⟩, ⟨2, .dom7⟩, G])] = true := by
  decide

/-- All 72 keys: 12 tonics, 6 modes. -/
def allKeys : List Key :=
  (List.range 12).flatMap fun t =>
    [Mode.major, .minor, .mixolydian, .dorian, .lydian, .phrygian].map fun m => ⟨(t : ZMod 12), m⟩

/-- The key a loop points to: the first key with the highest home score. -/
def impliedHome (l : List Chord) : Option Key :=
  allKeys.foldl (fun best k => match best with
    | none => some k
    | some b => if homeScore b l < homeScore k l then some k else some b) none

/-- **An emergent tonic.** The verse loop Am F G Am points to A minor; the chorus F G C closes in
C major, which the verse never confirmed. -/
theorem emergentTonic :
    impliedHome [Am, F, G, Am] = some ⟨9, .minor⟩ ∧ Closes true ⟨0, .major⟩ [C, F, G, C] := by
  decide

end Progression
