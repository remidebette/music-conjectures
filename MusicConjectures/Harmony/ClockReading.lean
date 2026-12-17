module

public import MusicConjectures.Harmony.ProgressionClock

/-!
# What a key hears, written once for every note clock

The readings built on the rules of `ProgressionClock.lean` that the 12-note files
(`Progression.lean`, `Modes.lean`, `Modulation.lean`, `Bass.lean`) and the clock files
(`HarmonyClock.lean`, `FormClock.lean`) both use. Each is written here once, on the chain of a
generator `g` of a note clock of `n` notes (a note clock: the notes of an equal division of the
octave, numbered round a circle, `ZMod n`); the 12-note files take them with the fifth of 7
half steps, `(7 : ZMod 12)`, so the examples there are still checked by evaluation.

* **Home** (`Progression.lean`): the pairs of a loop, the home score of a key.
* **Triads of a key** (`Modes.lean`, `Modulation.lean`): the family of the triad on each degree of
  a mode, read from its scale thirds on the chain; the triads of a key; the pivots between two
  keys; a piece in sections; the `6 n` keys of a clock and the key a loop points to.
* **Bass** (`Bass.lean`): inversions, the cadential six-four, pedals, the weight of a tonic by its
  inversion.

## Sources

* M. Gotham et al., *Open Music Theory*, version 2: "Diatonic modes", pp. 673–675 (the triads of
  each mode); "Modulation" (pivot chords: a chord diatonic in both keys); "Fragile, absent, and
  emergent tonics", pp. 639–642 (an emergent tonic; a fragile tonic weakened by inversion,
  p. 640); "Embellishing tones", p. 398 (pedal tones); "Strengthening endings with cadential
  6/4", p. 401 (the six-four embellishes the dominant).
-/

@[expose] public section

namespace Progression

/-- The rules that make a strong cadence into the tonic: a dominant, a leading-tone chord or a
tritone substitute. The pop approaches (plagal, ♭VII → I, …) and ii → V count as ordinary steps:
weighing them as cadences let a ii–V–I loop in C score higher in D Dorian (Cmaj7 → Dm9 read as
♭VII → i) or G Mixolydian (Dm → G read as a cadence). -/
def Rule.isCadential : Rule → Bool
  | .appliedDominant | .leadingTone | .tritoneSub => true
  | _ => false

/-- The quality of a triad family. -/
def Family.triad : Family → Quality
  | .major => .maj | .minor => .min | .dim => .dim | .sus => .sus4

end Progression

namespace ProgressionClock

open Progression (Quality Mode Rule Family)

variable {n : ℕ} (g : ZMod n)

/-! ## Home -/

/-- The pairs of consecutive chords of a loop, the last one leading back to the first. -/
def cyclicPairs {α : Type} (l : List α) : List (α × α) := l.zip (l.rotate 1)

/-- The part of the home score that ignores where the loop starts and ends, doubled to stay in
integers: a strong cadence into the tonic chord 6, any other settling step 2 (the step from the
last chord back to the first is one of the cyclic pairs); each chord in the scale 1, out of it
−2; each tonic chord 1; and −1 for a mode other than major or minor, which the chords alone
rarely establish. -/
def homeScoreCore (k : Key n) (l : List (Chord n)) : ℤ :=
  ((cyclicPairs l).map fun p =>
      match dep g true k p.1 p.2 with
      | some r => if p.1 = p.2 then 0
          else if p.2.root = k.tonic ∧ p.2.q.family = k.mode.tonicFamily ∧ r.isCadential then 6
          else 2
      | none => (0 : ℤ)).sum +
    (l.map fun c =>
      (if inScale g k.mode (c.root - k.tonic) c.q then 1 else -2) +
        (if c = k.tonicChord then 1 else (0 : ℤ))).sum +
    (if k.mode = .major ∨ k.mode = .minor then 0 else -1)

/-- How much a loop, given as chords only, points to the tonic of `k` as home: `homeScoreCore`,
plus 2 when the last chord is not the tonic and may wait for it (a loop written out usually ends
where it turns back home). `Form.lean` replaces that last term by the metre when the durations
are known. -/
def homeScore (k : Key n) (l : List (Chord n)) : ℤ :=
  homeScoreCore g k l +
    (match l.getLast? with
      | some c => if c ≠ k.tonicChord ∧ (dep g true k c k.tonicChord).isSome then 2 else 0
      | none => 0)

/-- A chord stands for the tonic of `k` when it has its root and its family (Cmaj7 and C6 stand
for C). -/
def Key.isTonicLike (k : Key n) (c : Chord n) : Bool :=
  c.root = k.tonic && c.q.family = k.mode.tonicFamily

/-- The `6 n` keys of the clock, tonic by tonic. -/
def allKeys (n : ℕ) : List (Key n) :=
  (List.range n).flatMap fun t =>
    [Mode.major, .minor, .mixolydian, .dorian, .lydian, .phrygian].map fun m => ⟨(t : ZMod n), m⟩

/-- Every key of the note clock is among `allKeys n`. -/
theorem mem_allKeys [NeZero n] (k : Key n) : k ∈ allKeys n := by
  obtain ⟨t, m⟩ := k
  simp only [allKeys, List.mem_flatMap]
  refine ⟨t, ?_, by cases m <;> simp⟩
  simpa using ⟨t.val, ZMod.val_lt t, (ZMod.natCast_zmod_val t).symm⟩

/-! ## The triads of a key -/

/-- The family of the triad on degree `i` of a mode, from its scale thirds on the chain: the third
is `4` places (major) or `-3` (minor), the fifth `1` or `-6` (diminished); `none` if it is not a
major, minor or diminished triad. No tuning is needed. -/
def triadFamily (m : Mode) (i : ℕ) : Option Family :=
  let s := Mode.chain m
  let r := s.getD (i % 7) 0
  let third := s.getD ((i + 2) % 7) 0 - r
  let fifth := s.getD ((i + 4) % 7) 0 - r
  if third = 4 ∧ fifth = 1 then some .major
  else if third = -3 ∧ fifth = 1 then some .minor
  else if third = -3 ∧ fifth = -6 then some .dim
  else none

/-- The seven triads of a key. -/
def Key.triads (k : Key n) : List (Chord n) :=
  (List.range 7).filterMap fun i =>
    (triadFamily k.mode i).map fun f =>
      (⟨k.tonic + iv g ((Mode.chain k.mode).getD i 0), Family.triad f⟩ : Chord n)

/-- The triads two keys share: the pivot chords between them. -/
def pivots (k₁ k₂ : Key n) : List (Chord n) := (Key.triads g k₁).filter (· ∈ Key.triads g k₂)

/-- Each section closes in its key, except that a section may end open when the next one starts
with a chord that settles its last waiting chord in the next key (here, simply: the last section
closes and every section's waiting chords are pivots into the next key). -/
def closesBySections (pop : Bool) : List (Key n × List (Chord n)) → Bool
  | [] => false
  | [(k, l)] => decide (Closes g pop k l)
  | (k, l) :: (k', l') :: rest =>
      (leftOpen g pop k l).all (· ∈ pivots g k k') && closesBySections pop ((k', l') :: rest)

/-- The key a loop points to: the first key with the highest home score. -/
def impliedHome (l : List (Chord n)) : Option (Key n) :=
  (allKeys n).foldl (fun best k => match best with
    | none => some k
    | some b => if homeScore g b l < homeScore g k l then some k else some b) none

/-! ## Bass -/

/-- Which chord note is in the bass: 0 root, 1 third, 2 fifth, 3 seventh; `none` if the bass is
not a chord note (a pedal). -/
def SlashChord.inversion (s : SlashChord n) : Option ℕ :=
  ((Quality.chain s.chord.q).map fun p => s.chord.root + iv g p).idxOf? s.bass

/-- A chord in root position has its root in the bass, on every clock. -/
theorem inversion_root' (c : Chord n) : SlashChord.inversion g c.root' = some 0 := by
  obtain ⟨r, q⟩ := c
  cases q <;> simp [SlashChord.inversion, Chord.root', Quality.chain, iv, List.idxOf?,
    List.findIdx?_cons]

/-- `s` is a cadential six-four before `x`: a major triad in second inversion whose bass is the
root of the major (dominant) chord `x`, one generator above the triad's root. -/
def isCadentialSixFour (s : SlashChord n) (x : Chord n) : Bool :=
  s.chord.q = .maj && s.inversion g = some 2 && x.q.family = .major && x.root = s.bass &&
    x.root = s.chord.root + iv g 1

/-- The chords as heard: a cadential six-four is heard as the dominant that follows it; a chord
over a bass note that is not one of its notes (a pedal) keeps its own name here (see
`overPedal`). -/
def reading : List (SlashChord n) → List (Chord n)
  | [] => []
  | [s] => [s.chord]
  | s :: t :: rest =>
      (if isCadentialSixFour g s t.chord then t.chord else s.chord) :: reading (t :: rest)

/-- In root position nothing is reinterpreted, on every clock. -/
theorem reading_rootPosition (l : List (Chord n)) : reading g (l.map Chord.root') = l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases l with
    | nil => rfl
    | cons d l =>
      simp only [List.map_cons] at ih ⊢
      rw [reading, ih]
      have h := inversion_root' g c
      simp only [Chord.root'] at h
      simp [isCadentialSixFour, h, Chord.root']

/-- Read over a pedal: each chord whose bass is the pedal note `p` is heard as a prolongation of
`pc` (the chord of the pedal). -/
def overPedal (p : ZMod n) (pc : Chord n) (prog : List (SlashChord n)) : List (Chord n) :=
  prog.map fun s => if s.bass = p then pc else s.chord

/-- How firmly a tonic chord is stated: 2 in root position, 1 in first inversion, 0 otherwise. -/
def tonicWeight (k : Key n) (s : SlashChord n) : ℕ :=
  if s.chord ≠ k.tonicChord then 0
  else match s.inversion g with
    | some 0 => 2
    | some 1 => 1
    | _ => 0

end ProgressionClock
