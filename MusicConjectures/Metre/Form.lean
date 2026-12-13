module

public import MusicConjectures.Harmony.Modulation
public import MusicConjectures.Metre.Metre

/-!
# Song form: loop sections and goal-directed phrases, and the home heard through the metre

A song is a list of **sections**. A section is either a **loop** (read cyclically: it circles
round a home and never has to close) or a **phrase** (read from left to right: it ends with a
cadence that closes the pile, or stays open on purpose). Each chord has a duration in beats, so
the metre can weigh in.

**The metre and the home.** The chords alone rarely decide a modal home: the score of
`Progression.lean` misses the Mixolydian loops (`homeScore_mixolydian_miss`). What a listener
also hears is time: the chord that lasts longest and the chord on the strongest beat of the
cycle. `timedHomeScore` adds both to `homeScoreCore` (in place of the guess about where a
written loop ends), for each tonic chord: 2 per bar it lasts, and 2 more if it starts the
cycle.

**The metric mass.** `metreHomeScore` goes further: each beat on which the tonic sounds counts
its metrical weight (`Metre.weight`), so a tonic held over the start of the cycle weighs most.
Hearsight measured it on the McGill Billboard labels: alone it finds 77–78 % of homes, against
71–74 % for the time a chord lasts.

**Phrase endings.** `cadenceOf` names how a phrase ends (authentic, plagal, half, deceptive),
and the pile agrees: the first two close, the last two leave the dominant waiting. A **period**
is an antecedent ending with a half cadence and a consequent closing with an authentic one.

**Statements.**
* `timedHome_subtonicShuttle`, `timedHome_doublePlagal`, `timedHome_twoFiveOne`: the first,
  simpler metre score.
* `metreHome_examples`: with the metric mass, the subtonic shuttle and the double plagal are in C
  Mixolydian, ii–V–I, doo-wop in C major, vi–IV–I–V in A minor, the lament in C minor.
* `metreHome_misses`: a home never played, or played last in a loop that opens elsewhere, is
  missed (F instead of C).
* `cadences`, `period_example`, `cadence_weights`.
* `song_example`: a song whose verse loop points to A minor and whose chorus phrase closes in C
  major (an emergent tonic).

## Sources

* M. Gotham et al., *Open Music Theory*, version 2: "Pop schemas", p. 605, and "Puff schemas",
  p. 622 (some schemas loop, others build goal-oriented phrases); "Modal schemas", pp. 629–631
  (the subtonic shuttle and the double plagal heard in Mixolydian); "Fragile, absent, and
  emergent tonics", pp. 640–642; "Other rhythmic essentials", pp. 96–97 (hypermeter);
  "Introduction to cadences", pp. 377–383 (authentic and half cadences); "Archetype 2: the
  period", p. 315 (antecedent with a weaker cadence, most often a half cadence; consequent with
  a stronger one, most often a perfect authentic cadence); deceptive motion, p. 429.
* J. A. Burgoyne, J. Wild and I. Fujinaga, "An Expert Ground-Truth Set for Audio Chord
  Recognition and Music Analysis", ISMIR 2011, pp. 633–638 (the McGill Billboard labels).
-/

@[expose] public section

namespace Progression

/-- A section of a song. -/
inductive Section
  | loop (k : Key) (chords : List (Chord × ℕ))
  | phrase (k : Key) (chords : List (Chord × ℕ))

/-- The home score with the metre: `homeScoreCore` on the chords, plus, for each tonic chord, 2 per
bar of `b` beats that it lasts, and 2 more if it starts the cycle. -/
def timedHomeScore (b : ℕ) (k : Key) (l : List (Chord × ℕ)) : ℤ :=
  homeScoreCore k (l.map Prod.fst) +
    (l.map fun p => if p.1 = k.tonicChord then ((2 * p.2 / b : ℕ) : ℤ) else 0).sum +
    (match l.head? with | some p => if p.1 = k.tonicChord then 2 else 0 | none => 0)

/-- The key a timed loop points to. -/
def timedHome (b : ℕ) (l : List (Chord × ℕ)) : Option Key :=
  allKeys.foldl (fun best k => match best with
    | none => some k
    | some bk => if timedHomeScore b bk l < timedHomeScore b k l then some k else some bk) none

/-- The subtonic shuttle C | B♭ in 4/4. -/
theorem timedHome_subtonicShuttle :
    homeScore cMixolydian [C, Bb] < homeScore ⟨5, .major⟩ [C, Bb] ∧
      timedHome 4 [(C, 4), (Bb, 4)] = some cMixolydian := by
  decide

/-- The double plagal B♭ | F | C | C, the C held for the last two bars. -/
theorem timedHome_doublePlagal : timedHome 4 [(Bb, 4), (F, 4), (C, 8)] = some cMixolydian := by
  decide

/-- The ii–V–I loop, two beats each, the tonic held a bar. -/
theorem timedHome_twoFiveOne :
    timedHome 4 [(Dm7, 2), (G7, 2), (⟨0, .maj7⟩, 4)] = some cMajor := by
  decide

/-! ## The metre-weighted home -/

/-- A chord stands for the tonic of `k` when it has its root and its family (Cmaj7 and C6 stand
for C). -/
def Key.isTonicLike (k : Key) (c : Chord) : Bool :=
  c.root = k.tonic && c.q.family = k.mode.tonicFamily

/-- The **metric mass** of the tonic of `k` in a loop with durations: the sum, over the beats on
which a tonic-like chord sounds, of their metrical weight in a pulse cycle of `2 ^ n` beats
(`Metre.weight`). It rewards both how long the tonic lasts and where it sounds: a chord held over
the start of the cycle weighs most. -/
def metricMass (n : ℕ) (k : Key) (l : List (Chord × ℕ)) : ℕ :=
  ((l.zip (Metre.onsets 0 (l.map Prod.snd))).filter (fun p => k.isTonicLike p.1.1)).map
    (fun p => ((List.range p.1.2).map fun j => Metre.weight n (p.2 + j)).sum) |>.sum

/-- The home with the metre: first the metric mass of the tonic, then `homeScoreCore` to choose
among keys with the same tonic (the mode). On the McGill Billboard labels (Hearsight's study of
805 stretches, see `Loops.lean`), the metric mass alone finds the home in 77–78 % of stretches,
against 71–74 % for the time a chord lasts alone; inside the ordered test after "opens the
section" both give 83–84 %. -/
def metreHomeScore (n : ℕ) (k : Key) (l : List (Chord × ℕ)) : ℤ :=
  (metricMass n k l : ℤ) * 1000 + homeScoreCore k (l.map Prod.fst)

/-- The key the metre-weighted score picks. -/
def metreHome (n : ℕ) (l : List (Chord × ℕ)) : Option Key :=
  allKeys.foldl (fun best k => match best with
    | none => some k
    | some bk => if metreHomeScore n bk l < metreHomeScore n k l then some k else some bk) none

/-- With the metre: the subtonic shuttle and the double plagal are heard in C Mixolydian, the
ii–V–I loop in C major, the doo-wop loop in C, the singer/songwriter loop vi–IV–I–V in A minor
(it opens on Am: Open Music Theory calls it ambiguous between I and vi), the lament in C minor. -/
theorem metreHome_examples :
    metreHome 3 [(C, 4), (Bb, 4)] = some cMixolydian ∧
      metreHome 4 [(Bb, 4), (F, 4), (C, 8)] = some cMixolydian ∧
      metreHome 3 [(Dm7, 2), (G7, 2), (⟨0, .maj7⟩, 4)] = some cMajor ∧
      metreHome 4 [(C, 4), (Am, 4), (F, 4), (G, 4)] = some cMajor ∧
      metreHome 4 [(Am, 4), (F, 4), (C, 4), (G, 4)] = some aMinor ∧
      metreHome 4 [(Cm, 4), (Bb, 4), (Ab, 4), (G, 4)] = some cMinor := by
  decide

/-- **What the metre cannot do.** When the home is never played (the absent tonic IV–ii–vi–V)
or comes last in a loop that opens elsewhere (the hopscotch IV–V–vi–I), the metric mass goes to
the chord on the strongest beat, F, where Open Music Theory hears C. -/
theorem metreHome_misses :
    metreHome 4 [(F, 4), (Dm, 4), (Am, 4), (G, 4)] = some ⟨5, .lydian⟩ ∧
      metreHome 4 [(F, 4), (G, 4), (Am, 4), (C, 4)] = some ⟨5, .lydian⟩ := by
  decide

/-! ## Phrase endings and the period -/

/-- How a phrase ends. -/
inductive Cadence | authentic | half | plagal | deceptive | other
  deriving DecidableEq, Repr

/-- The ending of a phrase in key `k`, from its last two chords: the tonic reached from a major
chord on the dominant (authentic), the tonic reached from IV (plagal), the submediant (vi in
major, ♭VI in minor) reached from the dominant (deceptive), or a stop on the dominant (half). -/
def cadenceOf (k : Key) (l : List Chord) : Cadence :=
  match l.reverse with
  | x :: y :: _ =>
    if k.isTonicLike x ∧ y.root - k.tonic = 7 ∧ y.q.family = .major then .authentic
    else if k.isTonicLike x ∧ y.root - k.tonic = 5 then .plagal
    else if y.root - k.tonic = 7 ∧ y.q.family = .major ∧
        (x.root - k.tonic = 9 ∨ x.root - k.tonic = 8) then .deceptive
    else if x.root - k.tonic = 7 ∧ x.q.family = .major then .half
    else .other
  | [x] => if x.root - k.tonic = 7 ∧ x.q.family = .major then .half else .other
  | [] => .other

/-- A **period**: an antecedent phrase ending with a half cadence, then a consequent ending with
an authentic cadence that closes the pile. It is **parallel** when both start alike. -/
def IsPeriod (k : Key) (a c : List Chord) : Prop :=
  cadenceOf k a = .half ∧ cadenceOf k c = .authentic ∧ Closes false k c

instance (k : Key) (a c : List Chord) : Decidable (IsPeriod k a c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The four endings, and what the pile makes of them: the authentic and the plagal cadence
close; the half cadence and the deceptive cadence leave the dominant waiting. -/
theorem cadences :
    cadenceOf cMajor [C, F, G7, C] = .authentic ∧ Closes false cMajor [C, F, G7, C] ∧
      cadenceOf cMajor [C, F, C] = .plagal ∧ Closes true cMajor [C, F, C] ∧
      cadenceOf cMajor [C, F, G] = .half ∧ G ∈ leftOpen false cMajor [C, F, G] ∧
      cadenceOf cMajor [C, F, G7, Am] = .deceptive ∧ G7 ∈ leftOpen false cMajor [C, F, G7, Am] := by
  decide

/-- A parallel period: C F G (half cadence), then C F G7 C (authentic, closed). Swapping the two
phrases is not a period. -/
theorem period_example :
    IsPeriod cMajor [C, F, G] [C, F, G7, C] ∧ ¬ IsPeriod cMajor [C, F, G7, C] [C, F, G] := by
  decide

/-- The cadence of a four-bar phrase in 4/4 arrives on the downbeat of bar 4: weight 3 in a
cycle of 16 beats, against 5 for bar 1 and 4 for bar 3. Two four-bar phrases make an eight-bar
period whose final cadence (bar 8) weighs as much as the half cadence (bar 4): the strength of
an ending is in its harmony, not in its place in the cycle. -/
theorem cadence_weights :
    Metre.onsets 0 [4, 4, 4, 4] = [0, 4, 8, 12] ∧
      (Metre.weight 4 0, Metre.weight 4 8, Metre.weight 4 12) = (5, 4, 3) ∧
      Metre.weight 5 12 = Metre.weight 5 28 := by
  decide

/-- The home a section is heard in: a loop's timed home; a phrase's own key. -/
def Section.home : Section → Option Key
  | .loop _ l => metreHome 4 l
  | .phrase k _ => some k

/-- A song: a verse loop Am | F | G | Am pointing to A minor, then a chorus phrase F G C closing
in C major. -/
def exampleSong : List Section :=
  [.loop ⟨9, .minor⟩ [(Am, 4), (F, 4), (G, 4), (Am, 4)],
   .phrase ⟨0, .major⟩ [(C, 4), (F, 4), (G, 4), (C, 4)]]

theorem song_example :
    exampleSong.map Section.home = [some ⟨9, .minor⟩, some cMajor] ∧
      Closes true cMajor [C, F, G, C] ∧ (pivots ⟨9, .minor⟩ cMajor).length = 7 := by
  decide

end Progression
