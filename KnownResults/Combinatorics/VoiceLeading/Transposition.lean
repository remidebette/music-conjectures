module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Tactic.Ring

/-!
# Even chords move least to their transpositions (L1)

**In music.** On a note clock of `n` notes (`ZMod n`: 12 for the usual one, 24 for quarter
tones), the *shortest distance* between two notes is the number of steps from one to the other
the shorter way round (`shortestDistance`; C to G is 5, the fourth down). A voice leading from a
chord `a` of `k` notes to its transposition by `x` steps sends note `a i` to note `a (σ i) + x`
for some one-to-one `σ`, each voice the shorter way; its size in L1 is the sum of the voices'
shortest distances. Moving a chord to a transposition of itself is what a sequence, or a
progression of chords of one kind, asks of the voices.

**The theorem** (L1 case of Tymoczko's Theorem 2 and its corollary below): whatever the chord
and the matching, the voices move at least the shortest distance from `0` to `k x` in all
(`shortestDistance_nsmul_le_sum`): the moves add up to `k x` round the note clock, and a sum of
steps is at least as long as its total. *Maximally even* chords (the notes spread as evenly as
the note clock allows; Clough and Douthett) reach this bound for every `x`: for them, the voice
leading to every transposition is as small as it can be for a chord of `k` notes. That half is
stated here (`MaximallyEvenReachesBound`), checked by the kernel for the diatonic scale,
the pentatonic scale and the diminished seventh chord on 12 notes; `scripts/voice_leading.py
transpositions` checks it for every maximally even chord on every note clock up to 24 notes,
and `EvenTransposition.lean` proves it for every maximally even chord on every note clock
(`IsMaximallyEven.reachesBound`), with all voices moving one way.

## Sources

* D. Tymoczko, *The geometry of musical chords*, Science 313 (2006) 72–74, supporting online
  material, §7, Theorem 2, p. 11 (an evenly divided chord has the smallest least voice leading to
  each of its transpositions, for every method obeying the distribution constraint) and its
  Corollary, pp. 11–12 (on `k` equally spaced notes, the maximally even chords play this role).
  The proof there bounds the sum of the displacements below by the distance of `k x` from `0`,
  as here.
* D. Tymoczko, *A Geometry of Music* (2011), Appendix A, p. 400 (reasonable sizes agree that
  more even chords have smaller voice leadings to their transpositions).
* J. Clough, J. Douthett, *Maximally even sets*, J. Music Theory 35 (1991) 93–173,
  https://doi.org/10.2307/843811, Def. 1.7 p. 96, J-function Def. 1.8 p. 100 (in this
  repository: `KnownResults/Combinatorics/MaximallyEven/`).

## Lean: what exists

Mathlib's `ZMod.valMinAbs` (the representative in `(-n/2, n/2]`) and
`ZMod.natAbs_valMinAbs_add_le` (the triangle inequality on the note clock), with
`Finset.le_sum_of_subadditive`, give the bound in a few lines. Hearsight's spec has the same
distance on 12 notes as `shortestDistance` (`MusicSpec/Pitch.lean`, written there as
`min (y - x).val (x - y).val`; Mathlib's `ZMod.valMinAbs_natAbs_eq_min` relates the two forms);
the name is kept.
-/

@[expose] public section

namespace VoiceLeading

open Finset

/-- The steps from `x` to `y` the shorter way round a note clock of `n` notes (the name of
Hearsight's `MusicSpec/Pitch.lean`, for any `n`). -/
def shortestDistance {n : ℕ} (x y : ZMod n) : ℕ := (y - x).valMinAbs.natAbs

/-- The triangle inequality round the note clock, for a sum of steps. -/
theorem natAbs_valMinAbs_sum_le {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → ZMod n) :
    (∑ i ∈ s, g i).valMinAbs.natAbs ≤ ∑ i ∈ s, (g i).valMinAbs.natAbs :=
  Finset.le_sum_of_subadditive (fun z : ZMod n => z.valMinAbs.natAbs)
    (by simp [ZMod.valMinAbs_zero])
    (fun x y => (ZMod.natAbs_valMinAbs_add_le x y).trans (Int.natAbs_add_le _ _)) s g

/-- **No voice leading to a transposition is smaller than `|k x|`** (L1 case of Tymoczko 2006,
SOM Theorem 2 and Corollary, pp. 11–12): from a chord `a` of `k` notes to its transposition by
`x`, whatever the matching `σ`, the voices move at least the shortest distance from `0` to
`k x`. -/
theorem shortestDistance_nsmul_le_sum {n k : ℕ} (a : Fin k → ZMod n) (σ : Equiv.Perm (Fin k))
    (x : ZMod n) :
    shortestDistance 0 ((k : ZMod n) * x) ≤ ∑ i, shortestDistance (a i) (a (σ i) + x) := by
  have hs : ∑ i, (a (σ i) + x - a i) = (k : ZMod n) * x := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ a, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  unfold shortestDistance
  rw [sub_zero, ← hs]
  exact natAbs_valMinAbs_sum_le _ _

/-- The size in L1 of the rotation by `r` from chord `a` to its transposition by `x`: note `i`
goes to note `i + r` moved up by `x`. -/
def rotationSize {n k : ℕ} (a : Fin k → ZMod n) (x : ZMod n) (r : Fin k) : ℕ :=
  ((List.finRange k).map fun i => shortestDistance (a i) (a (i + r) + x)).sum

/-- **Maximally even chords reach the bound** (L1 case of Tymoczko 2006, SOM Corollary,
pp. 11–12): a property of a chord `a` listed upward, proved for every maximally even chord
in `EvenTransposition.lean` (`IsMaximallyEven.reachesBound`). For every
transposition `x`, some rotation reaches `|k x|`. -/
def MaximallyEvenReachesBound {n k : ℕ} (a : Fin k → ZMod n) : Prop :=
  ∀ x : ZMod n, ∃ r : Fin k, rotationSize a x r = shortestDistance 0 ((k : ZMod n) * x)

/-- The rotation's size is the sum over the voices (to use `shortestDistance_nsmul_le_sum`). -/
theorem rotationSize_eq_sum {n k : ℕ} (a : Fin k → ZMod n) (x : ZMod n) (r : Fin k) :
    rotationSize a x r = ∑ i, shortestDistance (a i) (a (i + r) + x) := by
  unfold rotationSize
  exact (Fin.sum_univ_def _).symm

/-- The diatonic scale C D E F G A B. -/
def diatonic : Fin 7 → ZMod 12 := ![0, 2, 4, 5, 7, 9, 11]

/-- The pentatonic scale C D E G A. -/
def pentatonic : Fin 5 → ZMod 12 := ![0, 2, 4, 7, 9]

/-- The diminished seventh chord C E♭ G♭ A. -/
def diminishedSeventh : Fin 4 → ZMod 12 := ![0, 3, 6, 9]

theorem diatonic_reachesBound : MaximallyEvenReachesBound diatonic := by
  unfold MaximallyEvenReachesBound; decide +kernel

theorem pentatonic_reachesBound : MaximallyEvenReachesBound pentatonic := by
  unfold MaximallyEvenReachesBound; decide +kernel

theorem diminishedSeventh_reachesBound : MaximallyEvenReachesBound diminishedSeventh := by
  unfold MaximallyEvenReachesBound; decide +kernel

/-- An uneven chord does not reach it: the major triad C E G, moved up a half step, needs
three steps in all (each voice a half step), while `|3 · 1| = 3`; moved up a whole step it needs
six, against `|3 · 2| = 6`; but moved up by 4 (to E G♯ B) it needs 2 (C to B, G to G♯) against
`|3 · 4| = 0`: the augmented triad, which is perfectly even, needs 0. -/
theorem majorTriad_not_reachesBound :
    ¬ MaximallyEvenReachesBound (![0, 4, 7] : Fin 3 → ZMod 12) := by
  unfold MaximallyEvenReachesBound; decide +kernel

end VoiceLeading
