module

public import KnownResults.Combinatorics.VoiceLeading.Transposition
public import Mathlib.Order.Monotone.Defs

/-!
# On the note clock, the k rotations suffice (stated; checked for triads on 12 notes)

**In music.** List two chords of `k` notes upward from their lowest note (residues `0` to
`n - 1` of a note clock of `n` notes). A *rotation* by `r` sends note `i` of the first chord to
note `i + r` of the second (indices mod `k`), each voice the shorter way round: the `k`
voice leadings without crossings, which D. Tymoczko calls scalar and interscalar transpositions.
The claim: among all `k!` one-to-one voice leadings, a smallest one in L1 (the sum of the
voices' shortest distances) is one of the `k` rotations. So, to connect two chords as smoothly as
possible, try only the `k` rotations of the voices (3 for triads, 4 for seventh chords).

**What is here.**
* `RotationsSuffice n k`: the claim, for every pair of chords of `k` notes on `n` notes.
  Stated, not proved. On the line of pitches the corresponding statement is proved in
  `SortedMatching.lean` (`sum_abs_sub_le_sum_abs_sub_perm`); passing to the note clock needs a
  choice of octave for each voice, which is not written yet.
* `rotationsSufficeTriads`: the same comparison on a list model of the 220 three-note chords of
  12 notes (chords as sorted triples of naturals below `n`, the six orders listed as in
  Hearsight's `orders3`, `MusicSpec/Augmented.lean`), checked by the kernel on all 48 400 pairs
  (`rotationsSufficeTriads_twelve`). The bridge from this model to `RotationsSuffice 12 3` is
  not written. `scripts/voice_leading.py rotations` checks 3, 4 and 5 notes on 12 notes and 3
  notes on 24 (in L1 and in L∞).

## Sources

* D. Tymoczko, *A Geometry of Music*, Oxford University Press (2011), §4.9, pp. 145–146:
  removing crossings and moving voices by octaves never enlarges a voice leading, so there is
  always a smallest voice leading between two chords that is a scalar or interscalar
  transposition (strongly crossing free); Figure 4.9.4 p. 146 gives examples.
* D. Tymoczko, *The geometry of musical chords*, Science 313 (2006), supporting online material,
  §4, Theorem 1, p. 4, which the paper says extends to chords of pitch classes (p. 5), and §8,
  pp. 13–14 (the dynamic programme that fixes a first pair and tries each cyclic shift).
-/

@[expose] public section

namespace VoiceLeading

open Finset

/-- **The rotations suffice** (Tymoczko 2011, §4.9, pp. 145–146, in L1): stated, not proved.
For chords `a`, `b` of `k` notes listed upward and every matching `σ`, some rotation `i ↦ i + r`
moves the voices no more in all. -/
def RotationsSuffice (n k : ℕ) : Prop :=
  ∀ a b : Fin k → ZMod n, StrictMono (fun i => (a i).val) → StrictMono (fun i => (b i).val) →
    ∀ σ : Equiv.Perm (Fin k), ∃ r : Fin k,
      ∑ i, shortestDistance (a i) (b (i + r)) ≤ ∑ i, shortestDistance (a i) (b (σ i))

/-! ### A list model, for the kernel -/

/-- The shortest distance on `n` notes, on naturals below `n`. -/
def natDistance (n x y : ℕ) : ℕ := min ((y + n - x) % n) ((x + n - y) % n)

/-- The three-note chords of `n` notes, as sorted triples. -/
def triads (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun x => (List.range n).flatMap fun y => (List.range n).filterMap
    fun z => if x < y ∧ y < z then some (x, y, z) else none

/-- The L1 size of the voice leading `a₀ → b₀, a₁ → b₁, a₂ → b₂`. -/
def size3 (n : ℕ) (a b : ℕ × ℕ × ℕ) : ℕ :=
  natDistance n a.1 b.1 + natDistance n a.2.1 b.2.1 + natDistance n a.2.2 b.2.2

/-- The least L1 size over the three rotations of `b`. -/
def bestRotation (n : ℕ) (a b : ℕ × ℕ × ℕ) : ℕ :=
  min (size3 n a b) (min (size3 n a (b.2.1, b.2.2, b.1)) (size3 n a (b.2.2, b.1, b.2.1)))

/-- The other three orders of `b` (the matchings with crossings). -/
def crossedOrders (b : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) :=
  [(b.1, b.2.2, b.2.1), (b.2.1, b.1, b.2.2), (b.2.2, b.2.1, b.1)]

/-- For every first chord in `as` and every second chord: no crossed order beats the best
rotation. -/
def rotationsSufficeFrom (n : ℕ) (as : List (ℕ × ℕ × ℕ)) : Bool :=
  as.all fun a => (triads n).all fun b =>
    (crossedOrders b).all fun c => bestRotation n a b ≤ size3 n a c

/-- Every pair of three-note chords: no crossed order beats the best rotation. -/
def rotationsSufficeTriads (n : ℕ) : Bool := rotationsSufficeFrom n (triads n)

theorem rotationsSufficeFrom_append (n : ℕ) (l l' : List (ℕ × ℕ × ℕ)) :
    rotationsSufficeFrom n (l ++ l') =
      (rotationsSufficeFrom n l && rotationsSufficeFrom n l') := by
  simp [rotationsSufficeFrom, List.all_append]

theorem triads_twelve_length : (triads 12).length = 220 := by decide +kernel

/-! The kernel check runs in four parts of 55 first chords each: in one piece it needs about
9.6 GB of memory, in four about 3.3 GB. -/

theorem rotationsSufficeFrom_twelve_part₁ :
    rotationsSufficeFrom 12 ((triads 12).take 55) = true := by decide +kernel

theorem rotationsSufficeFrom_twelve_part₂ :
    rotationsSufficeFrom 12 (((triads 12).drop 55).take 55) = true := by decide +kernel

theorem rotationsSufficeFrom_twelve_part₃ :
    rotationsSufficeFrom 12 ((((triads 12).drop 55).drop 55).take 55) = true := by
  decide +kernel

theorem rotationsSufficeFrom_twelve_part₄ :
    rotationsSufficeFrom 12 ((((triads 12).drop 55).drop 55).drop 55) = true := by
  decide +kernel

/-- Checked by the kernel: on 12 notes, for all 48 400 pairs of three-note chords, the best of
the three rotations is a smallest voice leading in L1. -/
theorem rotationsSufficeTriads_twelve : rotationsSufficeTriads 12 = true := by
  rw [rotationsSufficeTriads, ← List.take_append_drop 55 (triads 12),
    ← List.take_append_drop 55 ((triads 12).drop 55),
    ← List.take_append_drop 55 (((triads 12).drop 55).drop 55)]
  simp only [rotationsSufficeFrom_append, rotationsSufficeFrom_twelve_part₁,
    rotationsSufficeFrom_twelve_part₂, rotationsSufficeFrom_twelve_part₃,
    rotationsSufficeFrom_twelve_part₄, Bool.and_self]

end VoiceLeading
