module

public import KnownResultsPaperLib.Combinatorics.Words.RotationSturmian
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The chain of pure fifths, folded into one octave, is a Sturmian word

Measure pitch in octaves, so that a note and the note an octave above differ by `1`, and fold
every pitch into one octave by keeping its fractional part. A pure fifth (frequency ratio `3/2`)
is `θ = log₂ (3/2)`, about `0.585` of an octave. Stack pure fifths without end from a note `x`:
within the folded octave, each new fifth is either a step up a fifth or, when it would leave the
octave, a step down a fourth. Write `true` for "down a fourth" (`fifthsFold x n`).

* `irrational_logb_two_three_halves`: `θ` is irrational, because a power of `3` is never a power
  of `2` (it is odd).
* `fifthsFold_isLowerRotationCoding`: the word codes the rotation by `θ` started at `x`.
* `isSturmianOneSided_fifthsFold`: so it is Sturmian, from every starting note
  (`InfiniteWord.isSturmianOneSided_iff_exists_rotation_coding`): it has exactly `n + 1`
  different stretches of each length `n`, is balanced (two stretches of the same length hold
  numbers of "down a fourth" steps that differ by at most one), and never settles into a cycle,
  since no number of pure fifths closes up to a whole number of octaves.

Tempered tunings replace `θ` by a fraction, such as `7/12` in twelve-note equal temperament;
the word is then periodic, and the corresponding finite words are the step patterns of maximally
even scales (`KnownResults/Combinatorics/MaximallyEven/Mechanical.lean`).

Source of the general theorem: J. Berstel, P. Séébold, *Sturmian words*, ch. 2 of M. Lothaire,
*Algebraic Combinatorics on Words*, https://doi.org/10.1017/CBO9781107326019.003, §2.1.2 and
Thm 2.1.13.
-/

@[expose] public section

namespace FifthsSturmian

open InfiniteWord

/-- A pure fifth, in octaves: `log₂ (3/2)`. -/
noncomputable def fifth : ℝ := Real.logb 2 (3 / 2)

theorem fifth_pos : 0 < fifth := Real.logb_pos (by norm_num) (by norm_num)

theorem fifth_lt_one : fifth < 1 := by
  rw [fifth, Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num), Real.rpow_one]
  norm_num

/-- **A pure fifth is irrational in octaves**: no number of pure fifths makes a whole number of
octaves. -/
theorem irrational_logb_two_three_halves : Irrational fifth := by
  rw [irrational_iff_ne_rational]
  intro p q hq0 h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hθ := fifth_pos
  have hθ1 := fifth_lt_one
  -- reduce to a positive denominator
  wlog hq : 0 < q generalizing p q
  · have hq' : q < 0 := lt_of_le_of_ne (not_lt.1 hq) hq0
    exact this (-p) (-q) (by omega) (by rw [h]; push_cast; rw [neg_div_neg_eq]) (by omega)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hp : 0 < p := by
    have : (0 : ℝ) < p := by
      have := div_pos_iff.1 (h ▸ hθ)
      rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · linarith
    exact_mod_cast this
  -- `q log (3/2) = p log 2`, so `3 ^ q = 2 ^ (p + q)`
  have hkey : (q : ℝ) * Real.log (3 / 2) = p * Real.log 2 := by
    have : Real.log (3 / 2) / Real.log 2 = p / q := by rw [← h, fifth, Real.logb]
    field_simp at this
    linarith
  lift p to ℕ using hp.le
  lift q to ℕ using hq.le
  push_cast at hkey
  have hpow : ((3 : ℝ) / 2) ^ q = 2 ^ p := by
    have := congrArg Real.exp hkey
    rwa [← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity),
      Real.exp_log (by positivity)] at this
  have hnat : (3 : ℕ) ^ q = 2 ^ (p + q) := by
    have : ((3 : ℝ)) ^ q = 2 ^ (p + q) := by
      rw [div_pow] at hpow
      rw [pow_add, ← hpow]
      field_simp
    exact_mod_cast this
  have hq0 : 0 < q := by exact_mod_cast hq
  have hodd : Odd (3 ^ q) := Odd.pow (by decide)
  rw [hnat] at hodd
  exact (Nat.not_even_iff_odd.2 hodd) ((Nat.even_pow' (by omega)).2 even_two)

/-- The folded chain of fifths from the note `x` (in octaves): `true` when the next fifth,
folded into the octave, is a step down a fourth, that is, when the folded pitch goes down. -/
noncomputable def fifthsFold (x : ℝ) (n : ℕ) : Bool :=
  decide (Int.fract (x + ((n + 1 : ℕ) : ℝ) * fifth) < Int.fract (x + (n : ℝ) * fifth))

/-- Folding goes down exactly when the note is in the top `θ` of the octave. -/
theorem fract_add_lt_iff {y θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Int.fract (y + θ) < Int.fract y ↔ 1 - θ ≤ Int.fract y := by
  have h0 := Int.fract_nonneg y
  have h1 := Int.fract_lt_one y
  have e : Int.fract (y + θ) = Int.fract (Int.fract y + θ) := by
    rw [← Int.fract_add_floor y, add_right_comm, Int.fract_add_intCast, Int.fract_add_floor]
  rw [e]
  constructor
  · intro h
    by_contra hlt
    rw [Int.fract_eq_self.2 ⟨by linarith, by linarith⟩] at h
    linarith
  · intro h
    have : Int.fract (Int.fract y + θ) = Int.fract y + θ - 1 := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, 1, by ring⟩
    rw [this]
    linarith

/-- The folded chain of fifths codes the rotation by a pure fifth. -/
theorem fifthsFold_isLowerRotationCoding (x : ℝ) :
    IsLowerRotationCoding (fifthsFold x) false true x fifth := by
  rw [isLowerRotationCoding_iff]
  refine ⟨Bool.false_ne_true, fun n => ?_⟩
  have e : x + ((n + 1 : ℕ) : ℝ) * fifth = (x + (n : ℝ) * fifth) + fifth := by push_cast; ring
  have key := fract_add_lt_iff (y := x + (n : ℝ) * fifth) fifth_pos fifth_lt_one
  rw [← e] at key
  constructor
  · rw [fifthsFold, decide_eq_false_iff_not, key, not_le]
  · rw [fifthsFold, decide_eq_true_iff, key]

/-- **The folded chain of pure fifths is Sturmian**, from every starting note. -/
theorem isSturmianOneSided_fifthsFold (x : ℝ) : IsSturmianOneSided (fifthsFold x) :=
  isSturmianOneSided_of_rotation_coding fifth_pos fifth_lt_one irrational_logb_two_three_halves
    (Or.inl (fifthsFold_isLowerRotationCoding x))

end FifthsSturmian
