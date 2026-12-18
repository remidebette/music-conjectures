module

public import MusicConjectures.Harmony.WaitingRules

/-!
# Hearsight's rules of waiting, on any note clock

A copy of Hearsight's `MusicSpec/Waiting.lean` (its `dep`, the relation behind the sketchpad's
panel "What waits"), with places read as notes of `ZMod n`: Hearsight puts a root at a place `p`
of the chain of fifths (an integer) and compares places on a clock of `n` notes with a fifth of
`g` steps by `sameNote` (`(a − b)·g` a whole number of octaves); here the root is the note
`iv g p` itself and two places are compared as notes (`iv_natCast_eq_iff` is the bridge between
the two readings). Hearsight's bridge (`spec/bridge`) is to prove that its `dep`, read so, is
this one (README, "Used by Hearsight").

**The rules** (`dep`), tried in this order: the same root and family (prolongation); a fifth
above, major-like and not a major seventh (V/X); a fifth above, both chords in the mode (a
diatonic fifth); a leading tone below, diminished (vii°/X); a fifth above, minor (ii before V); a
♭II above, a dominant seventh, the later chord no seventh (tritone substitute); IV or ♭VI of the
key, of any family, before a major-like V. With `pop`, five steps of pop and rock harmony: IV → I,
♭VII → I, ♭VI → ♭VII, II → IV, ♭VII → IV. They are smaller than `ProgressionClock.depRel`: three
families (no sus chords), sevenths apart from the family, IV and ♭VI before V of any family
without the pop flag, and no Phrygian ♭II → i or blues V → IV.

**What holds for them**, from the general statements of `WaitingRules.lean`:
* they are stated on intervals (`onIntervals`), so the pile commutes with transposition
  (`pileOf_transpose`), a progression closes in every key alike (`closes_transpose`) and a loop
  has as many resolutions in every key (`resolutions_transpose`);
* each rule moves the root by its own interval (`stepsBy`, `ruleMove`), so every settling step
  other than a prolongation and the pop II → IV is a strong root move in the sense of 12tone
  (`settles_strong`), as for `ProgressionClock`;
* closing progressions form a deterministic context-free language on every clock
  (`closes_isDeterministicContextFree`), the pile parses exactly the head-final grammar of the
  rules (`greedy_sound`, `greedy_complete`), and a loop's resolutions do not depend on where it
  starts (`resolutions_rotate`): these need nothing of the rules.

**The endings** are a fact about these rules, not about the properties above: the authentic,
plagal, Mixolydian, Aeolian and Lydian endings close and the half and deceptive cadences stay open
(`endingsHold`) on Hearsight's clocks of 12, 19 and 31 notes (`endings_clocks`), and on every clock
exactly when the generator goes round it in at least 4 steps but not 5
(`WaitingClockEndings.lean`, `endingsByOrder`).

## Sources

* M. Rohrmeier, "The syntax of jazz harmony: diatonic tonality, phrase structure, and form",
  Music Theory and Analysis 7(1) (2020), pp. 1–63: rules (1)–(13), pp. 16–19.
* *Open Music Theory*, version 2, "Modal Schemas" (after Spicer 2017), pp. 605–643: the pop
  steps.
-/

@[expose] public section

namespace WaitingClock

open ProgressionClock (iv iv_sub iv_add iv_zero neg_iv)

/-- The three families: major, minor, diminished. -/
inductive Family | maj | min | dim
  deriving DecidableEq, Repr

/-- The seventh added to a triad, if any. -/
inductive Seventh | none | dom | maj7 | m7 | half | dim7
  deriving DecidableEq, Repr

/-- A family's notes as places from its root: root, third, fifth. -/
def Family.places : Family → List ℤ
  | .maj => [0, 4, 1]
  | .min => [0, -3, 1]
  | .dim => [0, -3, -6]

/-- A chord on a clock of `n` notes: its root, its family, its seventh. -/
structure Chord (n : ℕ) where
  root : ZMod n
  family : Family
  seventh : Seventh := .none
  deriving DecidableEq, Repr

variable {n : ℕ}

def Chord.majorLike (c : Chord n) : Bool := c.family == .maj
def Chord.dominant (c : Chord n) : Bool := c.family == .maj && c.seventh == .dom

/-- The six modes, from the brightest. -/
inductive Mode | lydian | major | mixolydian | dorian | minor | phrygian
  deriving DecidableEq, Repr

/-- The lowest of the mode's seven places on the chain, from its tonic. -/
def Mode.low : Mode → ℤ
  | .lydian => 0 | .major => -1 | .mixolydian => -2 | .dorian => -3 | .minor => -4
  | .phrygian => -5

def Mode.tonicFamily : Mode → Family
  | .lydian | .major | .mixolydian => .maj
  | .dorian | .minor | .phrygian => .min

/-- A key on a clock of `n` notes: its tonic, its mode. -/
structure Key (n : ℕ) where
  tonic : ZMod n
  mode : Mode
  deriving DecidableEq, Repr

def Key.tonicChord (k : Key n) : Chord n := ⟨k.tonic, k.mode.tonicFamily, .none⟩

/-- The rules, named. -/
inductive Rule
  | prolongs | applied | diatonicFifth | leadingTone | iiV | tritoneSub | ivV | flatSixV
  | plagal | flatSevenI | flatSixFlatSeven | twoFour | flatSevenFour
  deriving DecidableEq, Repr

/-- The pop steps: from where, to where (places from the tonic), and the rule. -/
def popSteps : List (ℤ × ℤ × Rule) :=
  [(-1, 0, .plagal), (-2, 0, .flatSevenI), (-4, -2, .flatSixFlatSeven), (2, -1, .twoFour),
    (-2, -1, .flatSevenFour)]

variable (g : ZMod n)

/-- The interval `a` is `p` places of the chain (Hearsight's `sameNote`, read as notes). -/
def isAt (a : ZMod n) (p : ℤ) : Bool := decide (a = iv g p)

/-- Every note of the chord's triad is in the key's mode. -/
def inMode (c : Chord n) (k : Key n) : Bool :=
  c.family.places.all fun p =>
    (List.range 7).any fun q => decide (c.root - k.tonic + iv g p = iv g (k.mode.low + q))

/-- **The rule** by which `y` waits for, and is settled by, the later chord `x` in the key `k`
(Hearsight's `Waiting.dep`). -/
def dep (pop : Bool) (k : Key n) (y x : Chord n) : Option Rule :=
  let d := y.root - x.root
  let ry := y.root - k.tonic
  let rx := x.root - k.tonic
  if isAt g d 0 && y.family == x.family then some .prolongs
  else if isAt g d 1 && y.majorLike && y.seventh != .maj7 then some .applied
  else if isAt g d 1 && inMode g y k && inMode g x k then some .diatonicFifth
  else if isAt g d 5 && y.family == .dim then some .leadingTone
  else if isAt g d 1 && y.family == .min then some .iiV
  else if isAt g d (-5) && y.dominant && x.seventh == .none then some .tritoneSub
  else if isAt g rx 1 && x.majorLike && isAt g ry (-1) then some .ivV
  else if isAt g rx 1 && x.majorLike && isAt g ry (-4) then some .flatSixV
  else if pop then
    (popSteps.find? fun (a, b, _) => isAt g ry a && isAt g rx b).map (·.2.2)
  else none

/-- The relation of waiting of the pile. -/
def waits (pop : Bool) (k : Key n) (y x : Chord n) : Bool := (dep g pop k y x).isSome

/-- The pile after a whole progression (`Pile.lean`; Hearsight's `push`, folded). -/
def pileOf (pop : Bool) (k : Key n) (prog : List (Chord n)) : List (Chord n) :=
  Pile.pileOf (waits g pop k) prog

/-- A progression closes when only the tonic chord is left. -/
def Closes (pop : Bool) (k : Key n) (prog : List (Chord n)) : Prop :=
  pileOf g pop k prog = [k.tonicChord]

instance (pop : Bool) (k : Key n) (prog : List (Chord n)) : Decidable (Closes g pop k prog) :=
  inferInstanceAs (Decidable (_ = _))

/-- The chords left waiting at the end, the tonic chord left out. -/
def leftOpen (pop : Bool) (k : Key n) (prog : List (Chord n)) : List (Chord n) :=
  (pileOf g pop k prog).filter (· ≠ k.tonicChord)

/-! ## Reading Hearsight's places -/

/-- Hearsight compares places `a` and `b` by `(a − b)·g % n = 0`; on `ZMod n` that is the
equality of the notes `iv g a` and `iv g b`, on every clock (also `n = 0`, the chain without
end). -/
theorem iv_natCast_eq_iff (n g : ℕ) (a b : ℤ) :
    iv (g : ZMod n) a = iv (g : ZMod n) b ↔ (a - b) * g % n = 0 := by
  rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← sub_eq_zero, iv_sub,
    iv]
  push_cast
  rfl

/-! ## Transposition -/

instance : AddAction (ZMod n) (Chord n) where
  vadd t c := { c with root := t + c.root }
  zero_vadd c := by cases c; simp [HVAdd.hVAdd]
  add_vadd s t c := by cases c; simp [HVAdd.hVAdd, add_assoc]

instance : AddAction (ZMod n) (Key n) where
  vadd t k := { k with tonic := t + k.tonic }
  zero_vadd k := by cases k; simp [HVAdd.hVAdd]
  add_vadd s t k := by cases k; simp [HVAdd.hVAdd, add_assoc]

/-- **The rules are stated on intervals**, on every clock and for every generator
(Hearsight's `dep_shift`). -/
theorem onIntervals (pop : Bool) : Pile.OnIntervals (ZMod n) fun k y x => dep g pop k y x := by
  rintro t ⟨tk, m⟩ ⟨ry, fy, sy⟩ ⟨rx, fx, sx⟩
  simp only [HVAdd.hVAdd, VAdd.vadd, dep, inMode, Chord.majorLike, Chord.dominant,
    add_sub_add_left_eq_sub]

theorem waitsOf_eq (pop : Bool) (k : Key n) :
    Pile.waitsOf (fun k y x => dep g pop k y x) k = waits g pop k := rfl

theorem tonicChord_vadd (t : ZMod n) (k : Key n) : (t +ᵥ k).tonicChord = t +ᵥ k.tonicChord := rfl

/-- **The pile commutes with transposition**, on every clock. -/
theorem pileOf_transpose (pop : Bool) (t : ZMod n) (k : Key n) (prog : List (Chord n)) :
    pileOf g pop (t +ᵥ k) (prog.map (t +ᵥ ·)) = (pileOf g pop k prog).map (t +ᵥ ·) :=
  Pile.pileOf_vadd (onIntervals g pop) t k prog

/-- **A progression closes in every key alike**, on every clock. -/
theorem closes_transpose (pop : Bool) (t : ZMod n) (k : Key n) (prog : List (Chord n)) :
    Closes g pop (t +ᵥ k) (prog.map (t +ᵥ ·)) ↔ Closes g pop k prog :=
  Pile.closes_vadd (onIntervals g pop) Key.tonicChord tonicChord_vadd t k prog

/-! ## Loops -/

/-- How many steps of a loop settle the chord before them (Hearsight's `ring`, counted). -/
def resolutions (pop : Bool) (k : Key n) (l : List (Chord n)) : ℕ :=
  Pile.resolutions (fun k y x => dep g pop k y x) k l

/-- **A loop's resolutions do not depend on where it starts.** -/
theorem resolutions_rotate (pop : Bool) (k : Key n) (l : List (Chord n)) (m : ℕ) :
    resolutions g pop k (l.rotate m) = resolutions g pop k l :=
  Pile.resolutions_rotate _ k l m

/-- **A loop has as many resolutions in every key.** -/
theorem resolutions_transpose (pop : Bool) (t : ZMod n) (k : Key n) (l : List (Chord n)) :
    resolutions g pop (t +ᵥ k) (l.map (t +ᵥ ·)) = resolutions g pop k l :=
  Pile.resolutions_vadd (onIntervals g pop) t k l

/-! ## Grammar -/

instance : Fintype Family := ⟨⟨{.maj, .min, .dim}, by decide⟩, fun f => by cases f <;> decide⟩

instance : Fintype Seventh :=
  ⟨⟨{.none, .dom, .maj7, .m7, .half, .dim7}, by decide⟩, fun s => by cases s <;> decide⟩

instance [NeZero n] : Fintype (Chord n) :=
  Fintype.ofEquiv (ZMod n × Family × Seventh)
    ⟨fun p => ⟨p.1, p.2.1, p.2.2⟩, fun c => (c.root, c.family, c.seventh), fun _ => rfl,
      fun _ => rfl⟩

/-- **Closing progressions form a deterministic context-free language**, on every clock, for
every generator, in every key, with or without the pop steps. -/
theorem closes_isDeterministicContextFree [NeZero n] (pop : Bool) (k : Key n) :
    Language.IsDeterministicContextFree
      ({prog : List (Chord n) | Closes g pop k prog} : Language (Chord n)) :=
  Pile.closes_isDeterministicContextFree _ _

/-- **Sound**: what the pile closes on, the head-final grammar of the rules derives. -/
theorem greedy_sound (pop : Bool) (k : Key n) {t : Chord n} {prog : List (Chord n)}
    (h : pileOf g pop k prog = [t]) : Pile.Derives (waits g pop k) t prog :=
  Pile.greedy_sound _ h

/-- **Complete**: what the grammar derives from `t`, the pile closes on `t`. -/
theorem greedy_complete (pop : Bool) (k : Key n) {t : Chord n} {prog : List (Chord n)}
    (d : Pile.Derives (waits g pop k) t prog) : pileOf g pop k prog = [t] :=
  Pile.greedy_complete _ d

/-! ## Moves of the root -/

/-- How many generators each rule moves the root: V/X, the diatonic fifth and ii → V one; vii°/X
five; the tritone substitute and ♭VI → V minus five; IV → V, ♭VII → I and ♭VI → ♭VII minus two;
IV → I and ♭VII → IV minus one; II → IV three; a prolongation none. -/
def ruleMove : Rule → ℤ
  | .prolongs => 0
  | .applied | .diatonicFifth | .iiV => 1
  | .leadingTone => 5
  | .tritoneSub | .flatSixV => -5
  | .ivV | .flatSevenI | .flatSixFlatSeven => -2
  | .plagal | .flatSevenFour => -1
  | .twoFour => 3

theorem ite_eq_some_cases {α : Type} {c : Prop} [Decidable c] {e₁ e₂ : Option α} {r : α}
    (h : (if c then e₁ else e₂) = some r) : (c ∧ e₁ = some r) ∨ (¬c ∧ e₂ = some r) := by
  by_cases hc : c
  · exact .inl ⟨hc, by simpa [hc] using h⟩
  · exact .inr ⟨hc, by simpa [hc] using h⟩

/-- Closes one branch of `stepsBy`: the condition gives `d`, or `rx` and `ry`. -/
local macro "move" c:ident : tactic => `(tactic| first
  | (obtain ⟨e, -⟩ := $c; rw [e]; rfl)
  | (obtain ⟨e1, -, e2⟩ := $c; rw [e1, e2, iv_sub]; rfl))

/-- **Each rule moves the root by `ruleMove`**, on every clock and for every generator. -/
theorem stepsBy (pop : Bool) :
    Pile.StepsBy g Chord.root (fun k y x => dep g pop k y x) ruleMove := by
  rintro ⟨t, m⟩ ⟨ry, fy, sy⟩ ⟨rx, fx, sx⟩ r h
  simp only [dep] at h ⊢
  rw [show ry - rx = (ry - t) - (rx - t) by ring] at h ⊢
  generalize ry - t = a at h ⊢
  generalize rx - t = b at h ⊢
  iterate 8
    rcases ite_eq_some_cases h with ⟨c, h⟩ | ⟨-, h⟩
    · cases h
      simp only [isAt, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at c
      move c
  rcases ite_eq_some_cases h with ⟨-, h⟩ | ⟨-, h⟩
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    have hp := List.find?_some hx
    have hm := List.mem_of_find?_eq_some hx
    simp only [popSteps, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;>
      simp only [isAt, Bool.and_eq_true, decide_eq_true_eq] at hp <;>
      (rw [hp.1, hp.2, iv_sub]; rfl)
  · cases h

/-- **Settling steps are strong root moves**, on every clock and for every generator (in the
sense of 12tone), except a prolongation and the pop II → IV: Hearsight's rules, like
`ProgressionClock`'s (`ProgressionClock.settles_strong`). -/
theorem settles_strong (pop : Bool) (k : Key n) (y x : Chord n) (r : Rule)
    (h : dep g pop k y x = some r) (h0 : r ≠ .prolongs) (h1 : r ≠ .twoFour) :
    ProgressionClock.strong g x.root y.root = true :=
  Pile.strong_of_stepsBy (stepsBy g pop) (dep := fun k y x => dep g pop k y x) h
    (by cases r <;> simp_all [ruleMove, Pile.strongMoves])

/-! ## Endings -/

/-- The chords of the examples, in C, on any clock: the root `p` generators up from C. -/
def ch (p : ℤ) (f : Family) (s : Seventh := .none) : Chord n := ⟨iv g p, f, s⟩

/-- The endings of `ProgressionClock.endingsHold` with Hearsight's rules: authentic, plagal,
Mixolydian (♭VII–I), Aeolian (♭VI–♭VII–I) and Lydian (II–IV–I) close in C major; the half and the
deceptive cadences leave chords waiting; IV–I needs the pop steps. -/
def endingsHold (g : ZMod n) : Prop :=
  let k : Key n := ⟨0, .major⟩
  let C := ch g 0 .maj; let Dm7 := ch g 2 .min .m7; let G7 := ch g 1 .maj .dom
  let F := ch g (-1) .maj; let Bb := ch g (-2) .maj; let Ab := ch g (-4) .maj
  let D := ch g 2 .maj; let G := ch g 1 .maj; let Am := ch g 3 .min
  Closes g false k [C, Dm7, G7, C] ∧ Closes g true k [C, F, C] ∧ Closes g true k [C, F, Bb, C] ∧
    Closes g true k [C, Ab, Bb, C] ∧ Closes g true k [C, D, F, C] ∧
    leftOpen g true k [C, F, G] = [G] ∧ leftOpen g true k [C, G7, Am] = [Am, G7] ∧
    ¬ Closes g false k [C, F, C]

instance (g : ZMod n) : Decidable (endingsHold g) := by unfold endingsHold; infer_instance

/-- On Hearsight's three clocks: 12, 19 and 31 notes, fifths of 7, 11 and 18 steps. -/
theorem endings_clocks :
    endingsHold (7 : ZMod 12) ∧ endingsHold (11 : ZMod 19) ∧ endingsHold (18 : ZMod 31) := by
  decide +kernel

end WaitingClock
