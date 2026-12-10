import MusicConjectures.ProgressionClock
import MusicConjectures.Loops

/-!
# Home, loop shapes and the metre on any note clock

`ProgressionClock.lean` moved the rules and the pile onto the chain of a generator. This file
moves what is built on them:

* `homeScoreCore`, `homeScore` (`Progression.lean`): on 12 notes with the fifth of 7 they are the
  old ones (`homeScoreCore_twelve`, `homeScore_twelve`);
* `strong`, the strong root move of the loop shapes (in the sense of 12tone, see `Loops.lean`): a
  half or whole step, a fourth or a fifth, so the places `±1`, `±2`, `±5` of the chain; on 12
  notes it is the old one (`strong_twelve`), and **every settling step other than a
  prolongation and the pop II → IV is strong, on every clock and for every generator**
  (`settles_strong`);
* `metricMass`, `metreHomeScore`, `metreHome` (`Form.lean`): the key a loop with durations points
  to, searched among the `6 n` keys of the clock; on 19 and 31 notes it finds the same homes as
  on 12 for the shuttle, the double plagal, the ii–V–I, the doo-wop loop, the singer/songwriter
  loop and the lament (`metreHome_nineteen`, `metreHome_thirtyOne`);
* the colour chords of `Colour.lean` (the 12-bar blues, sus chords, added sixths and ninths) and the
  characteristic cadence of each mode (`Modes.cadence_closes`) behave on 19 and 31 notes as on 12
  (`colour_nineteen`, `colour_thirtyOne`).

Still on 12 notes only: the slash chords and pedals of `Bass.lean`, the sections of
`Modulation.lean` and `Form.lean` (cadence types, periods, songs), the ordered home test and
`restsOn` of `Loops.lean`. Their definitions only combine the ones moved here.
-/

namespace ProgressionClock

open Progression (Quality Mode Rule Family)

variable {n : ℕ} (g : ZMod n)

/-- The pairs of consecutive chords of a loop, the last one leading back to the first. -/
def cyclicPairs {α : Type} (l : List α) : List (α × α) := l.zip (l.rotate 1)

/-- `Progression.homeScoreCore`, on a clock. -/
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

/-- `Progression.homeScore`, on a clock. -/
def homeScore (k : Key n) (l : List (Chord n)) : ℤ :=
  homeScoreCore g k l +
    (match l.getLast? with
      | some c => if c ≠ k.tonicChord ∧ (dep g true k c k.tonicChord).isSome then 2 else 0
      | none => 0)

/-- A root move from `a` to `b` is strong (in the sense of 12tone) when it is a half or whole
step, a fourth or a fifth: the places `±5`, `±2`, `±1` of the chain. -/
def strong (a b : ZMod n) : Bool := ([1, -1, 2, -2, 5, -5].map (iv g)).contains (b - a)

/-! ## On 12 notes -/

theorem ofTwelve_inj {a b : Progression.Chord} : ofTwelve a = ofTwelve b ↔ a = b := by
  obtain ⟨ra, qa⟩ := a; obtain ⟨rb, qb⟩ := b
  simp [ofTwelve]

theorem tonicChord_twelve (k : Progression.Key) :
    Key.tonicChord (⟨k.tonic, k.mode⟩ : Key 12) = ofTwelve k.tonicChord := by
  simp only [Key.tonicChord, Progression.Key.tonicChord, ofTwelve]

theorem dep_twelve (pop : Bool) (k : Progression.Key) (y x : Progression.Chord) :
    dep (7 : ZMod 12) pop ⟨k.tonic, k.mode⟩ (ofTwelve y) (ofTwelve x) = Progression.dep pop k y x := by
  simp [dep, Progression.dep, ofTwelve, depRel_twelve]

theorem cyclicPairs_map {α β : Type} (f : α → β) (l : List α) :
    cyclicPairs (l.map f) = (cyclicPairs l).map (Prod.map f f) := by
  simp only [cyclicPairs]
  rw [← List.map_rotate, List.zip_map]

/-- **On 12 notes with the fifth of 7, the home score is that of `Progression.lean`.** -/
theorem homeScoreCore_twelve (k : Progression.Key) (l : List Progression.Chord) :
    homeScoreCore (7 : ZMod 12) ⟨k.tonic, k.mode⟩ (l.map ofTwelve) =
      Progression.homeScoreCore k l := by
  unfold homeScoreCore Progression.homeScoreCore
  rw [cyclicPairs_map, tonicChord_twelve, inScale_twelve]
  simp only [List.map_map]
  congr 2
  · congr 2
    funext p
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, dep_twelve, ofTwelve_inj]
    rfl
  · congr 1
    apply List.map_congr_left
    intro c _
    simp only [Function.comp_apply, ofTwelve_inj]
    rfl

theorem homeScore_twelve (k : Progression.Key) (l : List Progression.Chord) :
    homeScore (7 : ZMod 12) ⟨k.tonic, k.mode⟩ (l.map ofTwelve) = Progression.homeScore k l := by
  unfold homeScore Progression.homeScore
  rw [homeScoreCore_twelve, List.getLast?_map, tonicChord_twelve]
  cases l.getLast? with
  | none => rfl
  | some c => simp [dep_twelve, ofTwelve_inj]

theorem strong_twelve : ∀ a b : ZMod 12, strong (7 : ZMod 12) a b = Progression.strong a b := by
  decide

/-! ## Settling steps are strong, on every clock -/

theorem iv_sub (p q : ℤ) : iv g p - iv g q = iv g (p - q) := by
  simp [iv, sub_mul]

/-- Closes one branch of `settles_strong`. -/
local macro "close" c:ident : tactic => `(tactic| first
  | exact absurd rfl ‹_ ≠ Rule.prolongation›
  | exact absurd rfl ‹_ ≠ Rule.lydianTwoFour›
  | (obtain ⟨e, -⟩ := $c; rw [e]; simp; done)
  | (obtain ⟨e1, -, e2, -⟩ := $c; rw [e1, e2, iv_sub]; norm_num; done)
  | (obtain ⟨e1, e2, -⟩ := $c; rw [e1, e2, iv_sub]; norm_num; done))

/-- **Settling steps are strong root moves**, on every clock and for every generator (in the
sense of 12tone), except a prolongation and the pop II → IV. -/
theorem settles_strong (pop : Bool) (k : Key n) (y x : Chord n) (r : Rule)
    (h : dep g pop k y x = some r) (h0 : r ≠ .prolongation) (h1 : r ≠ .lydianTwoFour) :
    strong g x.root y.root = true := by
  obtain ⟨t, m⟩ := k
  obtain ⟨ry, qy⟩ := y
  obtain ⟨rx, qx⟩ := x
  simp only [dep] at h
  have e : ry - rx = (ry - t) - (rx - t) := by ring
  rw [e] at h
  simp only [strong]
  rw [show ry - rx = (ry - t) - (rx - t) by ring]
  generalize ry - t = a at h ⊢
  generalize rx - t = b at h ⊢
  unfold depRel at h
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; close c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; close c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; close c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; close c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; close c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; close c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; close c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; close c
  rcases Progression.ite_eq_some_cases h with ⟨-, h⟩ | ⟨-, h⟩
  swap
  · cases h
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; close c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; close c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; close c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; close c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; close c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; close c
  rcases Progression.ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
  · cases h; close c
  cases h

/-! ## The metre-weighted home -/

/-- A chord stands for the tonic of `k` when it has its root and its family. -/
def Key.isTonicLike (k : Key n) (c : Chord n) : Bool :=
  c.root = k.tonic && c.q.family = k.mode.tonicFamily

/-- `Form.metricMass`, on a clock. -/
def metricMass (b : ℕ) (k : Key n) (l : List (Chord n × ℕ)) : ℕ :=
  ((l.zip (Metre.onsets 0 (l.map Prod.snd))).filter (fun p => k.isTonicLike p.1.1)).map
    (fun p => ((List.range p.1.2).map fun j => Metre.weight b (p.2 + j)).sum) |>.sum

/-- `Form.metreHomeScore`, on a clock. -/
def metreHomeScore (b : ℕ) (k : Key n) (l : List (Chord n × ℕ)) : ℤ :=
  (metricMass b k l : ℤ) * 1000 + homeScoreCore g k (l.map Prod.fst)

/-- The `6 n` keys of the clock, tonic by tonic. -/
def allKeys (n : ℕ) : List (Key n) :=
  (List.range n).flatMap fun t =>
    [Mode.major, .minor, .mixolydian, .dorian, .lydian, .phrygian].map fun m => ⟨(t : ZMod n), m⟩

/-- The key the metre-weighted score picks. -/
def metreHome (b : ℕ) (l : List (Chord n × ℕ)) : Option (Key n) :=
  (allKeys n).foldl (fun best k => match best with
    | none => some k
    | some bk => if metreHomeScore g b bk l < metreHomeScore g b k l then some k else some bk) none

/-- The examples of `Form.metreHome_examples` on a clock: the shuttle I–♭VII and the double plagal
♭VII–IV–I in C Mixolydian, the ii–V–I and the doo-wop loop in C major, vi–IV–I–V in A minor, the
lament i–♭VII–♭VI–V in C minor. -/
def metreHomesHold (g : ZMod n) : Prop :=
  let C := ch g 0 .maj; let Bb := ch g (-2) .maj; let F := ch g (-1) .maj
  let Dm7 := ch g 2 .min7; let G7 := ch g 1 .dom7; let Cmaj7 := ch g 0 .maj7
  let Am := ch g 3 .min; let G := ch g 1 .maj; let Cm := ch g 0 .min; let Ab := ch g (-4) .maj
  metreHome g 3 [(C, 4), (Bb, 4)] = some ⟨0, .mixolydian⟩ ∧
    metreHome g 4 [(Bb, 4), (F, 4), (C, 8)] = some ⟨0, .mixolydian⟩ ∧
    metreHome g 3 [(Dm7, 2), (G7, 2), (Cmaj7, 4)] = some ⟨0, .major⟩ ∧
    metreHome g 4 [(C, 4), (Am, 4), (F, 4), (G, 4)] = some ⟨0, .major⟩ ∧
    metreHome g 4 [(Am, 4), (F, 4), (C, 4), (G, 4)] = some ⟨iv g 3, .minor⟩ ∧
    metreHome g 4 [(Cm, 4), (Bb, 4), (Ab, 4), (G, 4)] = some ⟨0, .minor⟩

instance (g : ZMod n) : Decidable (metreHomesHold g) := by unfold metreHomesHold; infer_instance

theorem metreHome_twelve : metreHomesHold (7 : ZMod 12) := by decide +kernel

theorem metreHome_nineteen : metreHomesHold (11 : ZMod 19) := by decide +kernel

theorem metreHome_thirtyOne : metreHomesHold (18 : ZMod 31) := by decide +kernel

/-! ## Colour chords and the modal cadences on a clock -/

/-- `Colour.lean` and `Modes.cadence_closes` on a clock: the 12-bar blues ends on I7 with the
pop rules and leaves V7 waiting without them; sus chords prolong; an added sixth or ninth on the
last tonic closes; the characteristic cadence of each mode (V–I, ♭VI–♭VII–i, ♭VII–I, IV–i in
Dorian, II–IV–I, ♭II–i) closes. -/
def colourHolds (g : ZMod n) : Prop :=
  let C := ch g 0 .maj; let Cm := ch g 0 .min; let C7 := ch g 0 .dom7; let F7 := ch g (-1) .dom7
  let G7 := ch g 1 .dom7; let Dm7 := ch g 2 .min7; let F := ch g (-1) .maj
  let Gsus4 := ch g 1 .sus4; let Csus4 := ch g 0 .sus4
  let G := ch g 1 .maj; let Ab := ch g (-4) .maj; let Bb := ch g (-2) .maj
  let D := ch g 2 .maj; let Db := ch g (-5) .maj
  let blues := [C7, F7, C7, C7, F7, F7, C7, C7, G7, F7, C7, C7]
  let k : Key n := ⟨0, .major⟩
  pileOf g true k blues = [C7] ∧ pileOf g false k blues ≠ [C7] ∧
    Closes g false k [C, Dm7, Gsus4, G7, C] ∧ Closes g false k [C, F, G7, Csus4, C] ∧
    pileOf g false k [C, Dm7, G7, ch g 0 .six] = [ch g 0 .six] ∧
    pileOf g false k [C, Dm7, G7, ch g 0 .add9] = [ch g 0 .add9] ∧
    Closes g true ⟨0, .major⟩ [C, G, C] ∧ Closes g true ⟨0, .minor⟩ [Cm, Ab, Bb, Cm] ∧
    Closes g true ⟨0, .mixolydian⟩ [C, Bb, C] ∧ Closes g true ⟨0, .dorian⟩ [Cm, F, Cm] ∧
    Closes g true ⟨0, .lydian⟩ [C, D, F, C] ∧ Closes g true ⟨0, .phrygian⟩ [Cm, Db, Cm]

instance (g : ZMod n) : Decidable (colourHolds g) := by unfold colourHolds; infer_instance

theorem colour_twelve : colourHolds (7 : ZMod 12) := by decide +kernel

theorem colour_nineteen : colourHolds (11 : ZMod 19) := by decide +kernel

theorem colour_thirtyOne : colourHolds (18 : ZMod 31) := by decide +kernel

end ProgressionClock
