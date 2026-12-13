module

public import MusicConjectures.Harmony.HarmonyClock

/-!
# Modes, bass, sections, phrase endings and loop readings on any note clock

The rest of the harmony files moved onto the chain of a generator (`ProgressionClock.lean`,
`HarmonyClock.lean`):

* **Modes** (`Modes.lean`). On the chain the triads of a mode need no tuning: the third of a degree
  is `4` places (major) or `-3` (minor), its fifth `1` or `-6` (diminished), in `ℤ`
  (`triadFamily`); on 12 notes this is the old table (`triadFamily_twelve`). Two neighbour modes
  differ in exactly one degree, moved by `7` places, a chromatic half step: the colour note
  (`colourNotes`), on every clock at once.
* **Bass** (`Bass.lean`): slash chords, inversions, the cadential six-four, pedals, the weight of a
  tonic by its inversion.
* **Sections** (`Modulation.lean`): the triads of a key, the pivots between two keys, a piece in
  sections, the implied home.
* **Phrase endings** (`Form.lean`): the timed home, the cadence types, the period, songs in
  sections; on 12 notes `cadenceOf` is the old one (`cadenceOf_twelve`).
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

/-- The family of the triad on degree `i` of a mode, from its scale thirds on the chain: no
tuning needed. -/
def triadFamily (m : Mode) (i : ℕ) : Option Family :=
  let s := Mode.chain m
  let r := s.getD (i % 7) 0
  let third := s.getD ((i + 2) % 7) 0 - r
  let fifth := s.getD ((i + 4) % 7) 0 - r
  if third = 4 ∧ fifth = 1 then some .major
  else if third = -3 ∧ fifth = 1 then some .minor
  else if third = -3 ∧ fifth = -6 then some .dim
  else none

/-- On 12 notes, the triads of every mode are those of `Modes.lean`. -/
theorem triadFamily_twelve :
    ∀ m : Mode, ∀ i : Fin 7, triadFamily m i = Progression.triadFamily m i := by
  intro m; cases m <;> decide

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

/-! ## Bass -/

/-- A chord and the note in its bass. -/
structure SlashChord (n : ℕ) where
  chord : Chord n
  bass : ZMod n
  deriving DecidableEq

def Chord.root' (c : Chord n) : SlashChord n := ⟨c, c.root⟩

/-- Which chord note is in the bass (0 root, 1 third, 2 fifth, 3 seventh), or `none`. -/
def SlashChord.inversion (s : SlashChord n) : Option ℕ :=
  ((Quality.chain s.chord.q).map fun p => s.chord.root + iv g p).idxOf? s.bass

/-- A cadential six-four before `x`: a major triad over its fifth, the root of the major chord
`x`, one generator above the triad's root. -/
def isCadentialSixFour (s : SlashChord n) (x : Chord n) : Bool :=
  s.chord.q = .maj && s.inversion g = some 2 && x.q.family = .major && x.root = s.bass &&
    x.root = s.chord.root + iv g 1

/-- The chords as heard: a cadential six-four is heard as the dominant after it. -/
def reading : List (SlashChord n) → List (Chord n)
  | [] => []
  | [s] => [s.chord]
  | s :: t :: rest =>
      (if isCadentialSixFour g s t.chord then t.chord else s.chord) :: reading (t :: rest)

/-- Read over a pedal `p`, under the chord `pc`. -/
def overPedal (p : ZMod n) (pc : Chord n) (prog : List (SlashChord n)) : List (Chord n) :=
  prog.map fun s => if s.bass = p then pc else s.chord

/-- How firmly a tonic chord is stated: 2 in root position, 1 in first inversion, 0 otherwise. -/
def tonicWeight (k : Key n) (s : SlashChord n) : ℕ :=
  if s.chord ≠ k.tonicChord then 0
  else match s.inversion g with
    | some 0 => 2
    | some 1 => 1
    | _ => 0

/-! ## Sections -/

def Family.triad : Family → Quality
  | .major => .maj | .minor => .min | .dim => .dim | .sus => .sus4

/-- The seven triads of a key. -/
def Key.triads (k : Key n) : List (Chord n) :=
  (List.range 7).filterMap fun i =>
    (triadFamily k.mode i).map fun f =>
      (⟨k.tonic + iv g ((Mode.chain k.mode).getD i 0), Family.triad f⟩ : Chord n)

/-- The pivot chords between two keys. -/
def pivots (k₁ k₂ : Key n) : List (Chord n) := (Key.triads g k₁).filter (· ∈ Key.triads g k₂)

/-- Each section closes in its key, or ends open on pivots into the next key. -/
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

/-! ## Phrase endings -/

/-- The home score with durations (`Form.timedHomeScore`). -/
def timedHomeScore (b : ℕ) (k : Key n) (l : List (Chord n × ℕ)) : ℤ :=
  homeScoreCore g k (l.map Prod.fst) +
    (l.map fun p => if p.1 = k.tonicChord then ((2 * p.2 / b : ℕ) : ℤ) else 0).sum +
    (match l.head? with | some p => if p.1 = k.tonicChord then 2 else 0 | none => 0)

def timedHome (b : ℕ) (l : List (Chord n × ℕ)) : Option (Key n) :=
  (allKeys n).foldl (fun best k => match best with
    | none => some k
    | some bk => if timedHomeScore g b bk l < timedHomeScore g b k l then some k else some bk) none

/-- The ending of a phrase (`Form.cadenceOf`), on the chain. -/
def cadenceOf (k : Key n) (l : List (Chord n)) : Progression.Cadence :=
  match l.reverse with
  | x :: y :: _ =>
    if k.isTonicLike x ∧ y.root - k.tonic = iv g 1 ∧ y.q.family = .major then .authentic
    else if k.isTonicLike x ∧ y.root - k.tonic = iv g (-1) then .plagal
    else if y.root - k.tonic = iv g 1 ∧ y.q.family = .major ∧
        (x.root - k.tonic = iv g 3 ∨ x.root - k.tonic = iv g (-4)) then .deceptive
    else if x.root - k.tonic = iv g 1 ∧ x.q.family = .major then .half
    else .other
  | [x] => if x.root - k.tonic = iv g 1 ∧ x.q.family = .major then .half else .other
  | [] => .other

/-- On 12 notes, the endings are those of `Form.lean`. -/
theorem cadenceOf_twelve (k : Progression.Key) (l : List Progression.Chord) :
    cadenceOf (7 : ZMod 12) ⟨k.tonic, k.mode⟩ (l.map ofTwelve) = Progression.cadenceOf k l := by
  have h1 : iv (7 : ZMod 12) 1 = 7 := by decide
  have hm1 : iv (7 : ZMod 12) (-1) = 5 := by decide
  have h3 : iv (7 : ZMod 12) 3 = 9 := by decide
  have hm4 : iv (7 : ZMod 12) (-4) = 8 := by decide
  unfold cadenceOf Progression.cadenceOf
  rw [← List.map_reverse]
  rcases l.reverse with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;>
    simp [h1, hm1, h3, hm4, ofTwelve, Key.isTonicLike, Progression.Key.isTonicLike]

/-- A period: a half cadence, then an authentic cadence that closes. -/
def IsPeriod (k : Key n) (a c : List (Chord n)) : Prop :=
  cadenceOf g k a = .half ∧ cadenceOf g k c = .authentic ∧ Closes g false k c

instance (k : Key n) (a c : List (Chord n)) : Decidable (IsPeriod g k a c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-! ## Loop readings -/

/-- The chords a loop rests on (in the sense of 12tone): entered by a strong move, left by a
weak one. -/
def restsOn (l : List (Chord n)) : List (Chord n) :=
  let m := l.length
  (List.range m).filterMap fun i =>
    let prev := l.getD ((i + m - 1) % m) ⟨0, .maj⟩
    let c := l.getD i ⟨0, .maj⟩
    let next := l.getD ((i + 1) % m) ⟨0, .maj⟩
    if strong g prev.root c.root ∧ !strong g c.root next.root then some c else none

/-- Hearsight's ordered home test (`Loops.orderedScore`): opens, lasts, arrivals from IV or V,
then the home score. -/
def orderedScore (k : Key n) (l : List (Chord n × ℕ)) : ℤ :=
  let t := k.tonicChord
  let opens : ℤ := match l.head? with | some p => if p.1 = t then 1 else 0 | none => 0
  let lasts : ℤ := ((l.filter (·.1 = t)).map (·.2)).sum
  let arrivals : ℤ := ((cyclicPairs (l.map Prod.fst)).filter fun p =>
      p.2 = t ∧ (p.1.root - p.2.root = iv g (-1) ∨
        (p.1.root - p.2.root = iv g 1 ∧ p.1.q.family = .major))).length
  opens * 1000000000 + lasts * 1000000 + arrivals * 1000 + homeScoreCore g k (l.map Prod.fst)

def orderedHome (l : List (Chord n × ℕ)) : Option (Key n) :=
  (allKeys n).foldl (fun best k => match best with
    | none => some k
    | some bk => if orderedScore g bk l < orderedScore g k l then some k else some bk) none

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
