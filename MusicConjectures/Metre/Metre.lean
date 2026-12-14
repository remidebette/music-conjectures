module

public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Metre and harmonic rhythm: where the chords change

The pile of `Progression.lean` knows the order of the chords, not when they sound. This file
adds the time.

**Words.**
* A **pulse cycle** of `2 ^ n` beats is a stretch of music measured in beats (for example 16
  beats: four bars of 4/4).
* A beat's **metrical weight** counts the levels it belongs to: every beat, every second beat,
  every fourth, …, up to the start of the cycle. In 4/4 the downbeat of each bar has weight 3 or
  more, beat 3 has weight 2, and beats 2 and 4 have weight 1. This is the dot grid the page
  draws.
* The **harmonic rhythm** is the list of chord durations. It **speeds up** towards a cadence when
  the durations shrink.

**Statements.**
* `weight_zero`: the start of the cycle is the strongest beat.
* `weight_add_cycle`: the weights repeat with the cycle.
* `count_weight_gt`: on 16 beats, `2 ^ (4 - j)` beats have weight more than `j`.
* `weight_eq_multiplicity`: off the start, the weight of beat `i` is one more than the number
  of times 2 divides `i` (its 2-adic valuation, Mathlib's `multiplicity`), capped by the cycle.
* `weightIn`: the same for any metre given by its groupings; `weightIn_waltz` for 3/4.
* The page's examples: a cadence lands on a downbeat, the same progression shifted by one beat
  does not, and an accelerating harmonic rhythm still lands on the downbeat.

## Sources

* M. Gotham et al., *Open Music Theory*, version 2: "Simple meter and time signatures",
  pp. 76–79 (beats grouped by accents; the downbeat); "Other rhythmic essentials", pp. 96–97
  (hypermeter: accents among bars); "The phrase, archetypes, and unique forms", p. 313
  (increased harmonic rhythm in continuations, which drive toward a cadence, p. 314);
  "Introduction to harmony, cadences, and phrase endings", p. 379 (a cadence is stronger when
  its arrival is long and stands apart).
-/

@[expose] public section

namespace Metre

/-- The metrical weight of beat `i` in a pulse cycle of `2 ^ n` beats: the number of levels
`2 ^ j`, `j ≤ n`, that divide `i`. -/
def weight (n i : ℕ) : ℕ := ((List.range (n + 1)).filter fun j => i % 2 ^ j = 0).length

/-- The start of the cycle belongs to every level. -/
theorem weight_zero (n : ℕ) : weight n 0 = n + 1 := by
  simp only [weight, Nat.zero_mod, decide_true]
  rw [List.filter_eq_self.mpr (by simp), List.length_range]

/-- The weights repeat with the cycle. -/
theorem weight_add_cycle (n i : ℕ) : weight n (i + 2 ^ n) = weight n i := by
  unfold weight
  congr 1
  apply List.filter_congr
  intro j hj
  have hj : j ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
  have hd : 2 ^ j ∣ 2 ^ n := Nat.pow_dvd_pow 2 hj
  simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]

/-- On 16 beats (four bars of 4/4), `2 ^ (4 - j)` beats have weight more than `j`: 16 beats,
8 halves, 4 downbeats, 2 strong bars, 1 start. -/
theorem count_weight_gt :
    ((List.range 5).map fun j => ((List.range 16).filter fun i => j < weight 4 i).length) =
      [16, 8, 4, 2, 1] := by
  decide

/-- The onsets of chords of the given durations, from beat `s`. -/
def onsets (s : ℕ) : List ℕ → List ℕ
  | [] => []
  | d :: ds => s :: onsets (s + d) ds

/-- The last chord arrives on a downbeat of a bar of `b` beats. -/
def arrivesOnDownbeat (b s : ℕ) (durations : List ℕ) : Bool :=
  match (onsets s durations).getLast? with
  | some t => t % b = 0
  | none => false

/-- The harmonic rhythm never slows down before the last chord. -/
def speedsUp : List ℕ → Bool
  | a :: b :: rest => b ≤ a && speedsUp (b :: rest)
  | _ => true

/-- The page's examples in 4/4: one chord a bar (C F G C) arrives on the downbeat of bar 4;
shifted by one beat it arrives on beat 2; the accelerating version (C F Dm G C, durations
4 4 2 2 4) still arrives on the downbeat, its harmonic rhythm speeds up before the cadence, and
the arrival has weight 3 in the 16-beat cycle while the G before it has weight 2. -/
theorem examples :
    arrivesOnDownbeat 4 0 [4, 4, 4, 4] = true ∧ arrivesOnDownbeat 4 1 [4, 4, 4, 4] = false ∧
      arrivesOnDownbeat 4 0 [4, 4, 2, 2, 4] = true ∧ speedsUp [4, 4, 2, 2] = true ∧
      onsets 0 [4, 4, 2, 2, 4] = [0, 4, 8, 10, 12] ∧ weight 4 12 = 3 ∧ weight 4 10 = 2 := by
  decide

/-! ## The weight is the 2-adic valuation, and other metres -/

/-- Counting the `j < m` with `j ≤ v`. -/
theorem length_filter_le (m v : ℕ) :
    ((List.range m).filter fun j => decide (j ≤ v)).length = min m (v + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : m ≤ v <;> simp [h] <;> omega

/-- **The metrical weight is the 2-adic valuation**, capped by the cycle: off the start of the
cycle, beat `i` belongs to the levels `2 ^ j` for `j` up to the number of times 2 divides `i`
(the ruler sequence). -/
theorem weight_eq_multiplicity (n i : ℕ) (hi : i ≠ 0) :
    weight n i = min (n + 1) (multiplicity 2 i + 1) := by
  have key : ∀ j, decide (i % 2 ^ j = 0) = decide (j ≤ multiplicity 2 i) := by
    intro j
    exact decide_eq_decide.mpr (by rw [← Nat.dvd_iff_mod_eq_zero, Nat.pow_dvd_iff_le_multiplicity (by decide) hi])
  unfold weight
  simp_rw [key]
  exact length_filter_le _ _

/-- The weight in a metre built from groupings `fs` (innermost first: `[2, 2, 2, 2]` for four
bars of 4/4, `[3, 2, 2]` for four bars of 3/4): one, plus the number of levels whose length
divides `i`. -/
def weightIn (fs : List ℕ) (i : ℕ) : ℕ :=
  ((List.range (fs.length + 1)).filter fun j => i % (fs.take j).prod = 0).length

/-- Four bars of 4/4 is the cycle of 16 beats. -/
theorem weightIn_four_four : (List.range 16).map (weightIn [2, 2, 2, 2]) = (List.range 16).map (weight 4) := by
  decide

/-- Four bars of 3/4 (a waltz): the downbeats of bars 1 and 3 weigh more than those of bars 2
and 4, the second and third beats of each bar are weak alike. -/
theorem weightIn_waltz :
    (List.range 12).map (weightIn [3, 2, 2]) = [4, 1, 1, 2, 1, 1, 3, 1, 1, 2, 1, 1] := by
  decide

end Metre
