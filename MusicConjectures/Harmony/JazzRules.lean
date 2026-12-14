module

public import MusicConjectures.Harmony.JazzClock

/-!
# Three jazz moves added to the rules of the pile, on any note clock

The pile of waiting chords (`Pile.lean`) with the rules of `ProgressionClock.depRel` closes the
rhythm-changes forms but leaves chords waiting in three jazz forms (`jazzFormsHold`). Each leftover
is one move the rules lack. This file adds them, as places on the chain of a generator `g`, after
the rules already there (which are tried first):

* **Passing diminished.** A diminished seventh chord waits for the major-family chord a tritone
  (6 places) below its root: ♯iv°⁷ → I (Levine, *The Jazz Theory Book*, ch. 10, the jazz blues,
  bar 6; Rohrmeier 2020 treats diminished chords as passing or as dominant substitutes).
* **Half-step dominants.** A dominant seventh waits for the dominant seventh a half step below,
  either half step: 5 places (B♭⁷ → A⁷, A♭⁷ → G⁷) or 7 places (A⁷ → A♭⁷). These are the dominants
  of the descending ("bird") blues, whose ii⁷ chords are already read as waiting for their V⁷
  (Levine, ch. 10, Fig. 10-9, p. 228; Tymoczko, *A Geometry of Music*, §10.6, pp. 374–377, on
  sidestepping by half step).
* **Keys by major thirds.** A major seventh chord waits for the major seventh chord a major third
  (4 places) below: the key centres of Coltrane's changes, C → A♭ → E → C (D. Demsey,
  "Chromatic third relations in the music of John Coltrane", *Annual Review of Jazz Studies* 5,
  1991).

**What the pile then reads** (`jazzRulesHold`): the jazz blues and the bird blues close on 12, 19
and 31 notes, and rhythm changes still closes. Coltrane's changes close on 12 notes only. On 19
and 31 notes the middle step, A♭ → E, is not a major third: on the chain it is 8 places (a
diminished fourth), the same key as a major third only where the order of the fifth divides 12
(`coltrane_three`). So A♭maj⁷ stays waiting there. The rules commute with transposition on every
clock (`jazzDep_transpose`).

Sources: M. Levine, *The Jazz Theory Book*, Sher Music 1995, ch. 10, pp. 219–236 (Fig. 10-9,
p. 228); D. Tymoczko, *A Geometry of Music*, Oxford UP 2011, §10.6, pp. 374–377; D. Demsey,
"Chromatic third relations in the music of John Coltrane", *Annual Review of Jazz Studies* 5
(1991); M. Rohrmeier, "The syntax of jazz harmony: diatonic tonality, phrase structure, and
form", *Music Theory and Analysis* 7(1) (2020) 1–62.
-/

@[expose] public section

namespace ProgressionClock

open Progression (Quality Mode Rule)

variable {n : ℕ} (g : ZMod n)

/-- A rule of the jazz set: one of the rules of `depRel`, or one of the three jazz moves. -/
inductive JazzRule
  | base (r : Rule)
  | passingDiminished
  | halfStepDominant
  | majorThirdKeys
  deriving DecidableEq, Repr

/-- **The jazz rules**: those of `depRel` (with the pop rules) first, then the three jazz moves.
`d` is the root of `y` above the root of `x`, `ry` and `rx` the roots above the tonic. -/
def jazzRel (m : Mode) (d ry rx : ZMod n) (qy qx : Quality) : Option JazzRule :=
  match depRel g true m d ry rx qy qx with
  | some r => some (.base r)
  | none =>
    if qy = .dim7 ∧ d = iv g 6 ∧ qx.family = .major then some .passingDiminished
    else if qy = .dom7 ∧ qx = .dom7 ∧ (d = iv g (-5) ∨ d = iv g 7) then some .halfStepDominant
    else if qy = .maj7 ∧ qx = .maj7 ∧ d = iv g 4 then some .majorThirdKeys
    else none

/-- The jazz rule, if any, by which `y` waits for the later `x` in key `k`. -/
def jazzDep (k : Key n) (y x : Chord n) : Option JazzRule :=
  jazzRel g k.mode (y.root - x.root) (y.root - k.tonic) (x.root - k.tonic) y.q x.q

/-- The pile with the jazz rules. -/
def jazzPile (k : Key n) (prog : List (Chord n)) : List (Chord n) :=
  Pile.pileOf (fun y x => (jazzDep g k y x).isSome) prog

/-- **The jazz rules commute with transposition**, on every clock: they read only differences of
roots. -/
theorem jazzDep_transpose (k : Key n) (t : ZMod n) (y x : Chord n) :
    jazzDep g (k.transpose t) (y.transpose t) (x.transpose t) = jazzDep g k y x := by
  simp only [jazzDep, Key.transpose, Chord.transpose]
  congr 1 <;> ring

/-- The forms of `jazzFormsHold`, read with the jazz rules: the jazz blues, the bird blues and
rhythm changes close (the pile ends with the tonic alone), and Coltrane's changes leave `coltrane`. -/
def jazzRulesHold (g : ZMod n) (coltrane : List (Chord n)) : Prop :=
  let c := fun (p : ℤ) (q : Quality) => ch g p q
  let cM : Key n := ⟨0, .major⟩
  jazzPile g cM [c 0 .maj, c 3 .min7, c 2 .min7, c 1 .dom7, c 0 .maj, c 3 .min7, c 2 .min7,
      c 1 .dom7, c 0 .maj, c 0 .dom7, c (-1) .maj, c (-1) .min, c 0 .maj, c 1 .dom7, c 0 .maj] =
      [c 0 .maj] ∧
    jazzPile g cM [c 0 .dom7, c (-1) .dom7, c 0 .dom7, c 1 .min7, c 0 .dom7, c (-1) .dom7,
      c 6 .dim7, c 0 .dom7, c 3 .dom7, c 2 .min7, c 1 .dom7, c 0 .maj] = [c 0 .maj] ∧
    jazzPile g cM [c 0 .maj7, c 5 .hdim, c 4 .dom7, c 3 .min7, c 2 .dom7, c 1 .min7, c 0 .dom7,
      c (-1) .dom7, c (-1) .min7, c (-2) .dom7, c 4 .min7, c 3 .dom7, c (-3) .min7, c (-4) .dom7,
      c 2 .min7, c 1 .dom7, c 0 .maj] = [c 0 .maj] ∧
    jazzPile g cM [c 0 .maj7, c (-3) .dom7, c (-4) .maj7, c 5 .dom7, c 4 .maj7, c 1 .dom7,
      c 0 .maj7] = coltrane

instance (g : ZMod n) (l : List (Chord n)) : Decidable (jazzRulesHold g l) := by
  unfold jazzRulesHold; infer_instance

/-- **On 12 notes all four forms close**, Coltrane's changes with them. -/
theorem jazzRules_twelve : jazzRulesHold (7 : ZMod 12) [ch 7 0 .maj7] := by decide +kernel

/-- **On 19 notes** Coltrane's A♭maj⁷ stays waiting: A♭ → E is not a major third there. -/
theorem jazzRules_nineteen :
    jazzRulesHold (11 : ZMod 19) [ch 11 0 .maj7, ch 11 (-4) .maj7] := by decide +kernel

/-- **On 31 notes**, the same as on 19. -/
theorem jazzRules_thirtyOne :
    jazzRulesHold (18 : ZMod 31) [ch 18 0 .maj7, ch 18 (-4) .maj7] := by decide +kernel

end ProgressionClock
