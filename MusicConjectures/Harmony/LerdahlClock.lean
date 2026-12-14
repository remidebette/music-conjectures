module

public import MusicConjectures.Harmony.ProgressionClock

/-!
# Lerdahl's chord distance on the chain of a generator

Lerdahl measures how far a chord is from another, in its own region (key) or in a nearby one,
with three counts added together:

* `i`, the steps between the two regions on the circle of fifths (how many sharps or flats
  change);
* `j`, the steps between the two roots on the circle of fifths *inside* the region (the "chord
  circle": the seven roots of the region in order of fifths, a circle of 7);
* `k`, the notes of the second chord's *basic space* that are new: the basic space of a chord in a
  region stacks five levels, the root, the root and fifth, the triad, the seven notes of the
  region, all notes; `k` counts, level by level, the notes of the second space missing from the
  first.

F. Lerdahl, "Tonal pitch space", *Music Perception* 5(3) (1988) 315–349: the basic space,
Fig. 4–5, pp. 320–321; the chord-circle rule and `d = j + k` within a region, pp. 323–325,
Fig. 7–10; the region-circle rule, `d = i + j + k`, the minor region read in its relative major's
notes with the raised seventh under V and vii°, pp. 327–329; the examples of Fig. 16, p. 330.

**On the chain.** Every count above reads places on the chain of fifths, never a number of half
steps: a region is a window of 7 consecutive places, the chord circle is that window, a triad is
its root, the place 4 above (major third) or 3 below (minor third) and the place 1 above (fifth),
or 6 below (diminished fifth). So the definition below works on the chain of any generator `g`,
notes compared on the clock through `iv g`. On 12 notes with the fifth it gives Lerdahl's values
(Fig. 10 and Fig. 16, `lerdahl_twelve`); on 19 and 31 notes with their meantone fifths it gives
the same numbers (`lerdahl_nineteen`, `lerdahl_thirtyOne`), and on 53 notes with its near-just
fifth too (`lerdahl_fiftyThree`): the model is about the chain.

Left out here: chords with sevenths (Fig. 16i), borrowed chords (Fig. 16l–m), and the regional
space beyond the circle of fifths (pp. 331–333; `LerdahlRegions.lean`).
-/

@[expose] public section

namespace LerdahlClock

open ProgressionClock (iv)

/-- A triad's quality, as places on the chain: third and fifth above the root. -/
inductive Q | maj | min | dim
  deriving DecidableEq, Repr

def Q.third : Q → ℤ | .maj => 4 | .min => -3 | .dim => -3
def Q.fifth : Q → ℤ | .maj => 1 | .min => 1 | .dim => -6

/-- A chord: its root as a place on the chain, and its quality. -/
structure Ch where
  root : ℤ
  q : Q
  deriving DecidableEq, Repr

/-- A region: its tonic as a place on the chain, major or minor. -/
structure Region where
  tonic : ℤ
  minor : Bool
  deriving DecidableEq, Repr

/-- The lowest place of the region's seven notes: a major region on `t` holds `t - 1 … t + 5`;
a minor region reads the notes of its relative major, `t - 4 … t + 2`. -/
def Region.low (R : Region) : ℤ := if R.minor then R.tonic - 4 else R.tonic - 1

/-- The seven places of the region; in a minor region the raised seventh (place `t + 5`, the
leading note) replaces the lowered one (`t - 2`) under V and vii° (p. 329). -/
def Region.places (R : Region) (y : Ch) : List ℤ :=
  let w := (List.range 7).map fun i => R.low + i
  if R.minor && (y.root == R.tonic + 1 || y.root == R.tonic + 5) then
    w.map fun p => if p = R.tonic - 2 then R.tonic + 5 else p
  else w

/-- Steps on the chord circle of a region between two roots (a circle of 7 in order of fifths);
`none` if a root is not one of the region's. -/
def chordSteps (R : Region) (a b : ℤ) : Option ℕ :=
  let x := a - R.low
  let y := b - R.low
  if 0 ≤ x ∧ x < 7 ∧ 0 ≤ y ∧ y < 7 then
    let d := (x - y).natAbs
    some (min d (7 - d))
  else none

variable {n : ℕ} (g : ZMod n)

/-- The levels of the basic space of `y` in region `R`, on the clock: root; root and fifth;
triad; the region's notes. (The chromatic level is the whole clock for every chord, and adds
nothing to `k`.) -/
def levels (R : Region) (y : Ch) : List (List (ZMod n)) :=
  [[iv g y.root], [iv g y.root, iv g (y.root + y.q.fifth)],
   [iv g y.root, iv g (y.root + y.q.third), iv g (y.root + y.q.fifth)],
   (R.places y).map (iv g)]

/-- `k`: the notes of `y`'s basic space missing from `x`'s, counted at every level. -/
def newNotes (Rx : Region) (x : Ch) (Ry : Region) (y : Ch) : ℕ :=
  ((levels g Ry y).zip (levels g Rx x)).foldl
    (fun s p => s + (p.1.dedup.filter (· ∉ p.2)).length) 0

/-- **Lerdahl's distance** `i + j + k` from `x` in `Rx` to `y` in `Ry`: `i` the steps between the
two regions' notes on the chain, `j` the chord-circle steps from `x` to the tonic of `Ry` (in
`Rx`), then from that tonic to `y` (in `Ry`). `none` when `Ry`'s tonic is not a root of `Rx`:
Lerdahl's formula is for nearby regions (p. 331). -/
def dist (Rx : Region) (x : Ch) (Ry : Region) (y : Ch) : Option ℕ := do
  let j₁ ← chordSteps Rx x.root Ry.tonic
  let j₂ ← chordSteps Ry Ry.tonic y.root
  return (Rx.low - Ry.low).natAbs + (j₁ + j₂) + newNotes g Rx x Ry y

/-- The tables, in C major (`I/I`), as printed: within the region, Fig. 10 (p. 325); across
regions, Fig. 16 a–h, j, k (p. 330), with their `i`, `j`, `k` split as printed. -/
def lerdahlHolds (g : ZMod n) : Prop :=
  let C : Region := ⟨0, false⟩
  let I : Ch := ⟨0, .maj⟩
  let d := fun (y : Ch) => dist g C I C y
  -- Fig. 10: I ii iii IV V vi vii°
  ([⟨0, .maj⟩, ⟨2, .min⟩, ⟨4, .min⟩, ⟨-1, .maj⟩, ⟨1, .maj⟩, ⟨3, .min⟩, ⟨5, .dim⟩].map d) =
      [some 0, some 8, some 7, some 5, some 5, some 7, some 8] ∧
  -- Fig. 16
    dist g C I C ⟨1, .maj⟩ = some 5 ∧                       -- (a) V/I = 0 + 1 + 4
    dist g C I ⟨1, false⟩ ⟨1, .maj⟩ = some 7 ∧              -- (b) I/V = 1 + 1 + 5
    dist g C I ⟨2, true⟩ ⟨3, .maj⟩ = some 11 ∧              -- (c) V/ii = 1 + (2 + 1) + 7
    dist g C I ⟨3, false⟩ ⟨3, .maj⟩ = some 14 ∧             -- (d) I/VI = 3 + 3 + 8
    dist g C I ⟨2, true⟩ ⟨2, .min⟩ = some 10 ∧              -- (e) i/ii = 1 + 2 + 7
    dist g C I ⟨4, true⟩ ⟨4, .min⟩ = some 9 ∧               -- (f) i/iii = 1 + 3 + 5
    dist g C I ⟨4, true⟩ ⟨5, .maj⟩ = some 13 ∧              -- (g) V/iii = 1 + (3 + 1) + 8
    dist g C I ⟨-1, false⟩ ⟨-1, .maj⟩ = some 7 ∧            -- (h) I/IV = 1 + 1 + 5
    dist g C I ⟨3, true⟩ ⟨3, .min⟩ = some 7 ∧               -- (j) i/vi = 0 + 3 + 4
    dist g C I ⟨0, true⟩ ⟨0, .min⟩ = some 7                 -- (k) i/i = 3 + 0 + 4

instance (g : ZMod n) : Decidable (lerdahlHolds g) := by unfold lerdahlHolds; infer_instance

/-- On 12 notes with the fifth: Lerdahl's numbers. -/
theorem lerdahl_twelve : lerdahlHolds (7 : ZMod 12) := by decide +kernel

/-- On 19 notes with the meantone fifth (11 steps): the same numbers. -/
theorem lerdahl_nineteen : lerdahlHolds (11 : ZMod 19) := by decide +kernel

/-- On 31 notes with the meantone fifth (18 steps): the same numbers. -/
theorem lerdahl_thirtyOne : lerdahlHolds (18 : ZMod 31) := by decide +kernel

/-- On 53 notes with the near-just fifth (31 steps): the same numbers. -/
theorem lerdahl_fiftyThree : lerdahlHolds (31 : ZMod 53) := by decide +kernel

end LerdahlClock
