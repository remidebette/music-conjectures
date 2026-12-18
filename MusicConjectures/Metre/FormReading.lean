module

public import MusicConjectures.Harmony.ClockReading
public import MusicConjectures.Metre.Metre

/-!
# The home heard through durations, phrase endings and loop readings, on every note clock

The readings of `Form.lean` and `Loops.lean` that need the durations of the chords or the strong
moves of a loop, written once on the chain of a generator `g` of a note clock of `n` notes, as in
`ClockReading.lean`. `Form.lean` and `Loops.lean` take them with the fifth of 7 half steps on 12
notes; `HarmonyClock.lean` and `FormClock.lean` check their examples on 19 and 31 notes.

* `timedHomeScore`, `timedHome`: the home score with the time a tonic chord lasts and whether it
  starts the pulse cycle (a pulse cycle: the repeating pattern of beats of the metre).
* `metricMass`, `metreHomeScore`, `metreHome`: each beat on which the tonic sounds counts its
  metrical weight (`Metre.weight`).
* `cadenceOf`, `IsPeriod`: how a phrase ends, and the period.
* `strong`, `restsOn`, `orderedScore`, `orderedHome`: the strong root moves of 12tone, the chords a
  loop rests on, Hearsight's ordered home test; `settles_strong`: every settling step other than
  a prolongation and the pop II → IV is a strong move, on every clock (`Loops.settles_strong` is
  its case on 12 notes).

The sources are cited where these are used: `Form.lean` (Open Music Theory, the McGill Billboard
labels) and `Loops.lean` (12tone, Hearsight's study).
-/

@[expose] public section

namespace Progression

theorem ite_eq_some_cases {c : Prop} [Decidable c] {e₁ e₂ : Option Rule} {r : Rule}
    (h : (if c then e₁ else e₂) = some r) : (c ∧ e₁ = some r) ∨ (¬c ∧ e₂ = some r) := by
  by_cases hc : c
  · exact .inl ⟨hc, by simpa [hc] using h⟩
  · exact .inr ⟨hc, by simpa [hc] using h⟩

/-- How a phrase ends. -/
inductive Cadence | authentic | half | plagal | deceptive | other
  deriving DecidableEq, Repr

end Progression

namespace ProgressionClock

open Progression (Quality Mode Rule Family)

variable {n : ℕ} (g : ZMod n)

/-! ## The home through durations -/

/-- The home score with the metre: `homeScoreCore` on the chords, plus, for each tonic chord, 2 per
bar of `b` beats that it lasts, and 2 more if it starts the cycle. -/
def timedHomeScore (b : ℕ) (k : Key n) (l : List (Chord n × ℕ)) : ℤ :=
  homeScoreCore g k (l.map Prod.fst) +
    (l.map fun p => if p.1 = k.tonicChord then ((2 * p.2 / b : ℕ) : ℤ) else 0).sum +
    (match l.head? with | some p => if p.1 = k.tonicChord then 2 else 0 | none => 0)

/-- The key a timed loop points to. -/
def timedHome (b : ℕ) (l : List (Chord n × ℕ)) : Option (Key n) :=
  (allKeys n).foldl (fun best k => match best with
    | none => some k
    | some bk => if timedHomeScore g b bk l < timedHomeScore g b k l then some k else some bk) none

/-- The **metric mass** of the tonic of `k` in a loop with durations: the sum, over the beats on
which a tonic-like chord sounds, of their metrical weight in a pulse cycle of `2 ^ b` beats
(`Metre.weight`). It rewards both how long the tonic lasts and where it sounds: a chord held over
the start of the cycle weighs most. -/
def metricMass (b : ℕ) (k : Key n) (l : List (Chord n × ℕ)) : ℕ :=
  ((l.zip (Metre.onsets 0 (l.map Prod.snd))).filter (fun p => k.isTonicLike p.1.1)).map
    (fun p => ((List.range p.1.2).map fun j => Metre.weight b (p.2 + j)).sum) |>.sum

/-- The home with the metre: first the metric mass of the tonic, then `homeScoreCore` to choose
among keys with the same tonic (the mode). -/
def metreHomeScore (b : ℕ) (k : Key n) (l : List (Chord n × ℕ)) : ℤ :=
  (metricMass b k l : ℤ) * 1000 + homeScoreCore g k (l.map Prod.fst)

/-- The key the metre-weighted score picks. -/
def metreHome (b : ℕ) (l : List (Chord n × ℕ)) : Option (Key n) :=
  (allKeys n).foldl (fun best k => match best with
    | none => some k
    | some bk => if metreHomeScore g b bk l < metreHomeScore g b k l then some k else some bk) none

/-! ## Phrase endings -/

/-- The ending of a phrase in key `k`, from its last two chords: the tonic reached from a major
chord one generator up (authentic), the tonic reached from one generator down (plagal), the
submediant (three generators up, or four down) reached from the dominant (deceptive), or a stop on
the dominant (half). -/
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

/-- A **period**: an antecedent phrase ending with a half cadence, then a consequent ending with
an authentic cadence that closes the pile. -/
def IsPeriod (k : Key n) (a c : List (Chord n)) : Prop :=
  cadenceOf g k a = .half ∧ cadenceOf g k c = .authentic ∧ Closes g false k c

instance (k : Key n) (a c : List (Chord n)) : Decidable (IsPeriod g k a c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-! ## Loop readings -/

/-- A root move from `a` to `b` is strong (in the sense of 12tone) when it is a half or whole
step, a fourth or a fifth: the places `±5`, `±2`, `±1` of the chain. -/
def strong (a b : ZMod n) : Bool := ([1, -1, 2, -2, 5, -5].map (iv g)).contains (b - a)

/-- A strong move back is strong: the moves come in pairs `p`, `-p`. -/
theorem strong_comm (a b : ZMod n) : strong g a b = strong g b a := by
  have key : ∀ x : ZMod n, (([1, -1, 2, -2, 5, -5] : List ℤ).map (iv g)).contains x = true →
      (([1, -1, 2, -2, 5, -5] : List ℤ).map (iv g)).contains (-x) = true := by
    intro x hx
    simp only [List.map_cons, List.map_nil, List.contains_cons, List.contains_nil, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq, iv] at hx ⊢
    push_cast at hx ⊢
    rcases hx with h | h | h | h | h | h <;> subst h <;> simp
  have hn : a - b = -(b - a) := (neg_sub b a).symm
  unfold strong
  rw [hn]
  exact Bool.eq_iff_iff.2 ⟨key _, fun h => by simpa using key _ h⟩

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

/-- The chords a loop rests on (in the sense of 12tone): entered by a strong move, left by a
weak one. -/
def restsOn (l : List (Chord n)) : List (Chord n) :=
  let m := l.length
  (List.range m).filterMap fun i =>
    let prev := l.getD ((i + m - 1) % m) ⟨0, .maj⟩
    let c := l.getD i ⟨0, .maj⟩
    let next := l.getD ((i + 1) % m) ⟨0, .maj⟩
    if strong g prev.root c.root ∧ !strong g c.root next.root then some c else none

/-- Hearsight's home rule as an ordered test, on one loop with durations: first the tonic chord
that opens the loop, then the one that lasts longest, then the one most often reached from its V
or its IV (any chord one generator below, or a major chord one generator above), and last
`homeScoreCore` to choose the mode. Encoded as one integer, each cue far above the next. -/
def orderedScore (k : Key n) (l : List (Chord n × ℕ)) : ℤ :=
  let t := k.tonicChord
  let opens : ℤ := match l.head? with | some p => if p.1 = t then 1 else 0 | none => 0
  let lasts : ℤ := ((l.filter (·.1 = t)).map (·.2)).sum
  let arrivals : ℤ := ((cyclicPairs (l.map Prod.fst)).filter fun p =>
      p.2 = t ∧ (p.1.root - p.2.root = iv g (-1) ∨
        (p.1.root - p.2.root = iv g 1 ∧ p.1.q.family = .major))).length
  opens * 1000000000 + lasts * 1000000 + arrivals * 1000 + homeScoreCore g k (l.map Prod.fst)

/-- The key the ordered test picks. -/
def orderedHome (l : List (Chord n × ℕ)) : Option (Key n) :=
  (allKeys n).foldl (fun best k => match best with
    | none => some k
    | some bk => if orderedScore g bk l < orderedScore g k l then some k else some bk) none

end ProgressionClock
