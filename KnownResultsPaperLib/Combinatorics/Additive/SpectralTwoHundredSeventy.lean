module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPairCounts
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralOneHundredEighty

/-!
# Fuglede's conjecture on 270 pulses

A nonempty rhythm of the cycle of `270 = 2 · 3³ · 5` pulses tiles it if and only if it is spectral
(`TilingCanons.fugledeOnClock_twoHundredSeventy`).

**Sources.** 270 has the form `p ^ n q r`: T. Zhang, *A group ring approach to Fuglede's conjecture
in cyclic groups*, Combinatorica 44 (2024) 393-416, Theorem 1.2, p. 2 of arXiv:2210.15174v2; also
A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*, preprint,
doi:10.5281/zenodo.25109611, Theorem A p. 1. The proof here is another one.

**The proof.** The general steps of the files `Spectral*.lean` settle every size but 15 (45 is in
`SpectralOddSize.lean`). For 15 onsets (`exists_isTiling_of_card_eq_fifteen`), let `x d` be the
number of ordered pairs of onsets of `A` with a difference of order `d`, and `y d` the same for a
spectrum `B`. `SpectralPairCounts.lean` gives what these numbers satisfy
(`TwoHundredSeventy.Counts`):

* the sums `P d` of `|A(ζ)|²` over the roots of unity `ζ` of order `d` are combinations of the `x
  d`; they are nonnegative (Delsarte's inequalities), and zero when `Φ_d` divides the mask of `A`;
* if `Φ_d` does not divide the mask of `A`, then `y d = 0`, and the same with `A` and `B`
  exchanged;
* `Φ_2` does not divide the mask, and at most one of `Φ_3`, `Φ_9`, `Φ_27` does; so a class modulo
  135, 10 or 54 holds at most 1, 3 or 5 onsets;
* if, for every `d > 1` dividing `s`, a divisor of 54, `Φ_d` or `Φ_{5d}` divides the mask, then the
  classes modulo `s` hold a multiple of 5 onsets, and many pairs agree modulo `s`.

If `A` does not tile, then for each two of the three levels of 3 some pair of onsets prevents the
standard complement of 18 pulses on these levels. `TwoHundredSeventy.Counts.false` shows that no
numbers satisfy all this: it splits on which `Φ_d` divide the two masks, into 82 cases, and each
case is a linear contradiction. The cases, and the facts that each one uses, were found by a linear
programming solver and are checked by `linarith`.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

namespace TwoHundredSeventy

/-- What the numbers of pairs of a spectral rhythm of 15 onsets on 270 pulses satisfy: `x d` ordered
pairs have a difference of order `d`, `P d` is the sum of `|A(ζ)|²` over the roots of unity of order
`d`, `a d` says that `Φ_d` divides the mask of the rhythm, and `b d` that of its spectrum. -/
structure Counts (x P : ℕ → ℝ) (a b : ℕ → Prop) : Prop where
  nonneg : ∀ d, 0 ≤ x d
  power_nonneg : ∀ d, 0 ≤ P d
  power_eq_zero : ∀ d, a d → P d = 0
  eq_zero : ∀ d, d ∣ 270 → d ≠ 1 → ¬ b d → x d = 0
  not_two : ¬ a 2
  level : ∀ i ∈ Finset.Icc 1 3, ∀ j ∈ Finset.Icc 1 3, i ≠ j → a (3 ^ i) → ¬ a (3 ^ j)
  e1 : P 1 = 15 + x 2 + x 3 + x 5 + x 6 + x 9 + x 10 + x 15 + x 18 + x 27 + x 30 + x 45 + x 54 + x
    90 + x 135 + x 270
  e2 : P 1 + P 2 = 2 * (15 + x 3 + x 5 + x 9 + x 15 + x 27 + x 45 + x 135)
  e3 : P 1 + P 3 = 3 * (15 + x 2 + x 3 + x 5 + x 6 + x 9 + x 10 + x 15 + x 18 + x 30 + x 45 + x
    90)
  e5 : P 1 + P 5 = 5 * (15 + x 2 + x 3 + x 6 + x 9 + x 18 + x 27 + x 54)
  e6 : P 1 + P 2 + P 3 + P 6 = 6 * (15 + x 3 + x 5 + x 9 + x 15 + x 45)
  e9 : P 1 + P 3 + P 9 = 9 * (15 + x 2 + x 3 + x 5 + x 6 + x 10 + x 15 + x 30)
  e10 : P 1 + P 2 + P 5 + P 10 = 10 * (15 + x 3 + x 9 + x 27)
  e15 : P 1 + P 3 + P 5 + P 15 = 15 * (15 + x 2 + x 3 + x 6 + x 9 + x 18)
  e18 : P 1 + P 2 + P 3 + P 6 + P 9 + P 18 = 18 * (15 + x 3 + x 5 + x 15)
  e27 : P 1 + P 3 + P 9 + P 27 = 27 * (15 + x 2 + x 5 + x 10)
  e30 : P 1 + P 2 + P 3 + P 5 + P 6 + P 10 + P 15 + P 30 = 30 * (15 + x 3 + x 9)
  e45 : P 1 + P 3 + P 5 + P 9 + P 15 + P 45 = 45 * (15 + x 2 + x 3 + x 6)
  e54 : P 1 + P 2 + P 3 + P 6 + P 9 + P 18 + P 27 + P 54 = 54 * (15 + x 5)
  e90 : P 1 + P 2 + P 3 + P 5 + P 6 + P 9 + P 10 + P 15 + P 18 + P 30 + P 45 + P 90 = 90 * (15 + x
    3)
  e135 : P 1 + P 3 + P 5 + P 9 + P 15 + P 27 + P 45 + P 135 = 135 * (15 + x 2)
  e270 : P 1 + P 2 + P 3 + P 5 + P 6 + P 9 + P 10 + P 15 + P 18 + P 27 + P 30 + P 45 + P 54 + P 90
    + P 135 + P 270 = 270 * 15
  class_two : 15 + x 2 ≤ 15
  class_three : 15 + x 3 + x 9 + x 27 ≤ 45
  class_five : 15 + x 5 ≤ 75
  five_2 : a 2 ∨ a 10 → 125 ≤ 15 + x 3 + x 5 + x 9 + x 15 + x 27 + x 45 + x 135
  five_3 : a 3 ∨ a 15 → 75 ≤ 15 + x 2 + x 3 + x 5 + x 6 + x 9 + x 10 + x 15 + x 18 + x 30 + x 45 +
    x 90
  five_6 : a 2 ∨ a 10 → a 3 ∨ a 15 → a 6 ∨ a 30 → 75 ≤ 15 + x 3 + x 5 + x 9 + x 15 + x 45
  five_9 : a 3 ∨ a 15 → a 9 ∨ a 45 → 75 ≤ 15 + x 2 + x 3 + x 5 + x 6 + x 10 + x 15 + x 30
  five_18 : a 2 ∨ a 10 → a 3 ∨ a 15 → a 6 ∨ a 30 → a 9 ∨ a 45 → a 18 ∨ a 90 → 75 ≤ 15 + x 3 + x 5
    + x 15
  five_27 : a 3 ∨ a 15 → a 9 ∨ a 45 → a 27 ∨ a 135 → 75 ≤ 15 + x 2 + x 5 + x 10
  five_54 : a 2 ∨ a 10 → a 3 ∨ a 15 → a 6 ∨ a 30 → a 9 ∨ a 45 → a 18 ∨ a 90 → a 27 ∨ a 135 → a 54
    ∨ a 270 → 75 ≤ 15 + x 5

theorem Counts.total {x P : ℕ → ℝ} {a b : ℕ → Prop} (h : Counts x P a b) (h1 : P 1 = 225) :
    x 2 + x 3 + x 5 + x 6 + x 9 + x 10 + x 15 + x 18 + x 27 + x 30 + x 45 +
      x 54 + x 90 + x 135 + x 270 = 210 := by
  linarith only [h.e1, h1]

variable {x P y Q : ℕ → ℝ} {a b : ℕ → Prop}

/-- The sums `P d` in the numbers of pairs: Delsarte's inequalities. -/
theorem Counts.forms (h : Counts x P a b) :
    (P 2 = 15 - x 2 + x 3 + x 5 - x 6 + x 9 - x 10 + x 15 - x 18 + x 27 - x 30 + x 45 - x 54 - x
      90 + x 135 - x 270) ∧
    (P 3 = 30 + 2 * x 2 + 2 * x 3 + 2 * x 5 + 2 * x 6 + 2 * x 9 + 2 * x 10 + 2 * x 15 + 2 * x 18 -
      x 27 + 2 * x 30 + 2 * x 45 - x 54 + 2 * x 90 - x 135 - x 270) ∧
    (P 5 = 60 + 4 * x 2 + 4 * x 3 - x 5 + 4 * x 6 + 4 * x 9 - x 10 - x 15 + 4 * x 18 + 4 * x 27 -
      x 30 - x 45 + 4 * x 54 - x 90 - x 135 - x 270) ∧
    (P 6 = 30 - 2 * x 2 + 2 * x 3 + 2 * x 5 - 2 * x 6 + 2 * x 9 - 2 * x 10 + 2 * x 15 - 2 * x 18 -
      x 27 - 2 * x 30 + 2 * x 45 + x 54 - 2 * x 90 - x 135 + x 270) ∧
    (P 9 = 90 + 6 * x 2 + 6 * x 3 + 6 * x 5 + 6 * x 6 - 3 * x 9 + 6 * x 10 + 6 * x 15 - 3 * x 18 +
      6 * x 30 - 3 * x 45 - 3 * x 90) ∧
    (P 10 = 60 - 4 * x 2 + 4 * x 3 - x 5 - 4 * x 6 + 4 * x 9 + x 10 - x 15 - 4 * x 18 + 4 * x 27 +
      x 30 - x 45 - 4 * x 54 + x 90 - x 135 + x 270) ∧
    (P 15 = 120 + 8 * x 2 + 8 * x 3 - 2 * x 5 + 8 * x 6 + 8 * x 9 - 2 * x 10 - 2 * x 15 + 8 * x 18
      - 4 * x 27 - 2 * x 30 - 2 * x 45 - 4 * x 54 - 2 * x 90 + x 135 + x 270) ∧
    (P 18 = 90 - 6 * x 2 + 6 * x 3 + 6 * x 5 - 6 * x 6 - 3 * x 9 - 6 * x 10 + 6 * x 15 + 3 * x 18
      - 6 * x 30 - 3 * x 45 + 3 * x 90) ∧
    (P 27 = 270 + 18 * x 2 - 9 * x 3 + 18 * x 5 - 9 * x 6 + 18 * x 10 - 9 * x 15 - 9 * x 30) ∧
    (P 30 = 120 - 8 * x 2 + 8 * x 3 - 2 * x 5 - 8 * x 6 + 8 * x 9 + 2 * x 10 - 2 * x 15 - 8 * x 18
      - 4 * x 27 + 2 * x 30 - 2 * x 45 + 4 * x 54 + 2 * x 90 + x 135 - x 270) ∧
    (P 45 = 360 + 24 * x 2 + 24 * x 3 - 6 * x 5 + 24 * x 6 - 12 * x 9 - 6 * x 10 - 6 * x 15 - 12 *
      x 18 - 6 * x 30 + 3 * x 45 + 3 * x 90) ∧
    (P 54 = 270 - 18 * x 2 - 9 * x 3 + 18 * x 5 + 9 * x 6 - 18 * x 10 - 9 * x 15 + 9 * x 30) ∧
    (P 90 = 360 - 24 * x 2 + 24 * x 3 - 6 * x 5 - 24 * x 6 - 12 * x 9 + 6 * x 10 - 6 * x 15 + 12 *
      x 18 + 6 * x 30 + 3 * x 45 - 3 * x 90) ∧
    (P 135 = 1080 + 72 * x 2 - 36 * x 3 - 18 * x 5 - 36 * x 6 - 18 * x 10 + 9 * x 15 + 9 * x 30) ∧
    (P 270 = 1080 - 72 * x 2 - 36 * x 3 - 18 * x 5 + 36 * x 6 + 18 * x 10 + 9 * x 15 - 9 * x 30)
      := by
  obtain ⟨-, -, -, -, -, -, e1, e2, e3, e5, e6, e9, e10, e15, e18, e27, e30, e45, e54, e90, e135,
    e270, -⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (-1) * e1 + e2
  · linear_combination (-1) * e1 + e3
  · linear_combination (-1) * e1 + e5
  · linear_combination e1 - e2 - e3 + e6
  · linear_combination (-1) * e3 + e9
  · linear_combination e1 - e2 - e5 + e10
  · linear_combination e1 - e3 - e5 + e15
  · linear_combination e3 - e6 - e9 + e18
  · linear_combination (-1) * e9 + e27
  · linear_combination (-1) * e1 + e2 + e3 + e5 - e6 - e10 - e15 + e30
  · linear_combination e3 - e9 - e15 + e45
  · linear_combination e9 - e18 - e27 + e54
  · linear_combination (-1) * e3 + e6 + e9 + e15 - e18 - e30 - e45 + e90
  · linear_combination e9 - e27 - e45 + e135
  · linear_combination (-1) * e9 + e18 + e27 + e45 - e54 - e90 - e135 + e270

/-- No numbers satisfy these conditions for a rhythm with no standard complement of 18 pulses. -/
theorem Counts.false (hA : Counts x P a b) (hB : Counts y Q b a) (hP : P 1 = 225) (hQ : Q 1 = 225)
    (hC0 : 1 ≤ x 3 + x 9 + x 2 + x 6 + x 18) (hC1 : 1 ≤ x 3 + x 27 + x 2 + x 6 + x 54)
    (hC2 : 1 ≤ x 9 + x 27 + x 2 + x 18 + x 54) : False := by
  obtain ⟨gA2, gA3, gA5, gA6, gA9, gA10, gA15, gA18, gA27, gA30, gA45, gA54, gA90, gA135, gA270⟩
    := hA.forms
  obtain ⟨gB2, gB3, gB5, gB6, gB9, gB10, gB15, gB18, gB27, gB30, gB45, gB54, gB90, gB135, gB270⟩
    := hB.forms
  have pA2 := (gA2 ▸ hA.power_nonneg 2 :)
  have nA2 := hA.nonneg 2
  have qA3 := fun k => gA3.symm.trans (hA.power_eq_zero 3 k)
  have zA3 := hA.eq_zero 3 (by norm_num) (by norm_num)
  have nA3 := hA.nonneg 3
  have pA5 := (gA5 ▸ hA.power_nonneg 5 :)
  have qA5 := fun k => gA5.symm.trans (hA.power_eq_zero 5 k)
  have zA5 := hA.eq_zero 5 (by norm_num) (by norm_num)
  have nA5 := hA.nonneg 5
  have pA6 := (gA6 ▸ hA.power_nonneg 6 :)
  have qA6 := fun k => gA6.symm.trans (hA.power_eq_zero 6 k)
  have nA6 := hA.nonneg 6
  have qA9 := fun k => gA9.symm.trans (hA.power_eq_zero 9 k)
  have zA9 := hA.eq_zero 9 (by norm_num) (by norm_num)
  have nA9 := hA.nonneg 9
  have pA10 := (gA10 ▸ hA.power_nonneg 10 :)
  have qA10 := fun k => gA10.symm.trans (hA.power_eq_zero 10 k)
  have nA10 := hA.nonneg 10
  have pA15 := (gA15 ▸ hA.power_nonneg 15 :)
  have qA15 := fun k => gA15.symm.trans (hA.power_eq_zero 15 k)
  have zA15 := hA.eq_zero 15 (by norm_num) (by norm_num)
  have nA15 := hA.nonneg 15
  have pA18 := (gA18 ▸ hA.power_nonneg 18 :)
  have qA18 := fun k => gA18.symm.trans (hA.power_eq_zero 18 k)
  have nA18 := hA.nonneg 18
  have qA27 := fun k => gA27.symm.trans (hA.power_eq_zero 27 k)
  have zA27 := hA.eq_zero 27 (by norm_num) (by norm_num)
  have nA27 := hA.nonneg 27
  have pA30 := (gA30 ▸ hA.power_nonneg 30 :)
  have qA30 := fun k => gA30.symm.trans (hA.power_eq_zero 30 k)
  have zA30 := hA.eq_zero 30 (by norm_num) (by norm_num)
  have nA30 := hA.nonneg 30
  have pA45 := (gA45 ▸ hA.power_nonneg 45 :)
  have qA45 := fun k => gA45.symm.trans (hA.power_eq_zero 45 k)
  have zA45 := hA.eq_zero 45 (by norm_num) (by norm_num)
  have nA45 := hA.nonneg 45
  have pA54 := (gA54 ▸ hA.power_nonneg 54 :)
  have qA54 := fun k => gA54.symm.trans (hA.power_eq_zero 54 k)
  have nA54 := hA.nonneg 54
  have pA90 := (gA90 ▸ hA.power_nonneg 90 :)
  have qA90 := fun k => gA90.symm.trans (hA.power_eq_zero 90 k)
  have zA90 := hA.eq_zero 90 (by norm_num) (by norm_num)
  have nA90 := hA.nonneg 90
  have pA135 := (gA135 ▸ hA.power_nonneg 135 :)
  have qA135 := fun k => gA135.symm.trans (hA.power_eq_zero 135 k)
  have zA135 := hA.eq_zero 135 (by norm_num) (by norm_num)
  have nA135 := hA.nonneg 135
  have pA270 := (gA270 ▸ hA.power_nonneg 270 :)
  have qA270 := fun k => gA270.symm.trans (hA.power_eq_zero 270 k)
  have zA270 := hA.eq_zero 270 (by norm_num) (by norm_num)
  have nA270 := hA.nonneg 270
  have hTA := hA.total hP
  have fA2 := hA.class_two
  have fA3 := hA.class_three
  have rA2 := hA.five_2
  have rA6 := hA.five_6
  have rA9 := hA.five_9
  have rA27 := hA.five_27
  have pB2 := (gB2 ▸ hB.power_nonneg 2 :)
  have nB2 := hB.nonneg 2
  have pB3 := (gB3 ▸ hB.power_nonneg 3 :)
  have qB3 := fun k => gB3.symm.trans (hB.power_eq_zero 3 k)
  have zB3 := hB.eq_zero 3 (by norm_num) (by norm_num)
  have nB3 := hB.nonneg 3
  have pB5 := (gB5 ▸ hB.power_nonneg 5 :)
  have qB5 := fun k => gB5.symm.trans (hB.power_eq_zero 5 k)
  have zB5 := hB.eq_zero 5 (by norm_num) (by norm_num)
  have nB5 := hB.nonneg 5
  have pB6 := (gB6 ▸ hB.power_nonneg 6 :)
  have zB6 := hB.eq_zero 6 (by norm_num) (by norm_num)
  have nB6 := hB.nonneg 6
  have pB9 := (gB9 ▸ hB.power_nonneg 9 :)
  have qB9 := fun k => gB9.symm.trans (hB.power_eq_zero 9 k)
  have zB9 := hB.eq_zero 9 (by norm_num) (by norm_num)
  have nB9 := hB.nonneg 9
  have pB10 := (gB10 ▸ hB.power_nonneg 10 :)
  have qB10 := fun k => gB10.symm.trans (hB.power_eq_zero 10 k)
  have zB10 := hB.eq_zero 10 (by norm_num) (by norm_num)
  have nB10 := hB.nonneg 10
  have pB15 := (gB15 ▸ hB.power_nonneg 15 :)
  have qB15 := fun k => gB15.symm.trans (hB.power_eq_zero 15 k)
  have zB15 := hB.eq_zero 15 (by norm_num) (by norm_num)
  have nB15 := hB.nonneg 15
  have pB18 := (gB18 ▸ hB.power_nonneg 18 :)
  have zB18 := hB.eq_zero 18 (by norm_num) (by norm_num)
  have nB18 := hB.nonneg 18
  have pB27 := (gB27 ▸ hB.power_nonneg 27 :)
  have zB27 := hB.eq_zero 27 (by norm_num) (by norm_num)
  have nB27 := hB.nonneg 27
  have pB30 := (gB30 ▸ hB.power_nonneg 30 :)
  have qB30 := fun k => gB30.symm.trans (hB.power_eq_zero 30 k)
  have zB30 := hB.eq_zero 30 (by norm_num) (by norm_num)
  have nB30 := hB.nonneg 30
  have pB45 := (gB45 ▸ hB.power_nonneg 45 :)
  have qB45 := fun k => gB45.symm.trans (hB.power_eq_zero 45 k)
  have zB45 := hB.eq_zero 45 (by norm_num) (by norm_num)
  have nB45 := hB.nonneg 45
  have pB54 := (gB54 ▸ hB.power_nonneg 54 :)
  have zB54 := hB.eq_zero 54 (by norm_num) (by norm_num)
  have nB54 := hB.nonneg 54
  have pB90 := (gB90 ▸ hB.power_nonneg 90 :)
  have qB90 := fun k => gB90.symm.trans (hB.power_eq_zero 90 k)
  have zB90 := hB.eq_zero 90 (by norm_num) (by norm_num)
  have nB90 := hB.nonneg 90
  have qB135 := fun k => gB135.symm.trans (hB.power_eq_zero 135 k)
  have zB135 := hB.eq_zero 135 (by norm_num) (by norm_num)
  have nB135 := hB.nonneg 135
  have pB270 := (gB270 ▸ hB.power_nonneg 270 :)
  have qB270 := fun k => gB270.symm.trans (hB.power_eq_zero 270 k)
  have zB270 := hB.eq_zero 270 (by norm_num) (by norm_num)
  have nB270 := hB.nonneg 270
  have hTB := hB.total hQ
  have fB2 := hB.class_two
  have fB3 := hB.class_three
  have fB5 := hB.class_five
  have rB2 := hB.five_2
  have rB3 := hB.five_3
  have rB9 := hB.five_9
  rcases em (a 3) with a3 | na3
  · have na9 : ¬ a 9 := hA.level 1 (by decide) 2 (by decide) (by decide) a3
    have na27 : ¬ a 27 := hA.level 1 (by decide) 3 (by decide) (by decide) a3
    rcases em (b 135) with b135 | nb135
    · rcases em (a 45) with a45 | na45
      · linarith only [hTA, qA3 a3, qA45 a45, rA9 (.inl a3) (.inr a45), hC0, nA45, nA90]
      · rcases em (b 9) with b9 | nb9
        · linarith only [pB2, pB6, qB9 b9, zB9 na9, zB45 na45, qB135 b135, nB2, nB5, nB6, nB10,
            nB15, nB30]
        · rcases em (a 5) with a5 | na5
          · rcases em (a 15) with a15 | na15
            · linarith only [hTA, qA3 a3, qA5 a5, qA15 a15, hC0]
            · rcases em (a 135) with a135 | na135
              · rcases em (a 270) with a270 | na270
                · rcases em (a 18) with a18 | na18
                  · linarith only [hTA, qA3 a3, qA18 a18, qA135 a135, qA270 a270, nA5, nA9, nA15,
                      nA18, nA45, nA90]
                  · rcases em (b 30) with b30 | nb30
                    · linarith only [hTB, pB2, pB3, pB5, zB9 na9, pB10, zB15 na15, pB18,
                        zB18 na18, zB27 na27, qB30 b30, zB45 na45, qB135 b135, fB2, nB10, nB90]
                    · rcases em (a 54) with a54 | na54
                      · linarith only [hTA, qA5 a5, qA54 a54, qA270 a270, fA2, hC2, nA6]
                      · rcases em (b 15) with b15 | nb15
                        · linarith only [hTB, pB2, pB5, pB6, zB9 na9, qB15 b15, zB15 na15,
                            zB27 na27, zB45 na45, zB54 na54, qB135 b135, pB270, fB5]
                        · rcases em (b 45) with b45 | nb45
                          · linarith only [hTB, pB2, pB5, pB6, zB9 na9, zB15 na15, pB18,
                              zB18 na18, zB27 na27, qB45 b45, zB54 na54, qB135 b135, pB270, fB5,
                              nB90]
                          · rcases em (b 10) with b10 | nb10
                            · linarith only [hTB, pB3, pB5, pB6, zB9 na9, qB10 b10, zB15 na15,
                                zB18 na18, zB27 na27, zB45 na45, zB54 na54, qB135 b135, fB2,
                                rB2 (.inr b10), nB10, nB90]
                            · rcases em (b 90) with b90 | nb90
                              · linarith only [hTB, pB2, pB3, pB5, pB6, zB9 na9, zB15 na15, pB18,
                                  zB18 na18, zB27 na27, zB45 na45, zB54 na54, qB90 b90,
                                  qB135 b135, fB2, nB10]
                              · rcases em (a 90) with a90 | na90
                                · linarith only [hTA, qA3 a3, zA9 nb9, qA90 a90, qA270 a270, fA2,
                                    hC0, nA10, nA15, nA18, nA30, nA45, nA90]
                                · rcases em (a 30) with a30 | na30
                                  · rcases em (b 3) with b3 | nb3
                                    · have nb27 : ¬ b 27 := hB.level 1 (by decide) 3 (by decide)
                                        (by decide) b3
                                      linarith only [hTA, pA2, qA3 a3, qA5 a5, zA27 nb27,
                                        qA30 a30, qA135 a135, qA270 a270, nA9, nA10, nA15, nA30,
                                        nA45, nA54, nA90]
                                    · linarith only [hTA, qA3 a3, zA3 nb3, zA9 nb9, pA10,
                                        qA30 a30, qA135 a135, qA270 a270, hC0, nA15, nA45]
                                  · linarith only [hTB, pB3, pB5, zB9 na9, zB15 na15, zB18 na18,
                                      zB27 na27, zB30 na30, zB45 na45, zB54 na54, zB90 na90,
                                      qB135 b135, fB2]
                · linarith only [hTB, pB2, pB6, zB9 na9, pB10, zB15 na15, zB27 na27, zB45 na45,
                    qB135 b135, pB270, zB270 na270, nB2, nB6, nB18]
              · linarith only [hTB, pB2, zB9 na9, zB15 na15, zB27 na27, zB45 na45, qB135 b135,
                  zB135 na135, pB270, fB5]
          · rcases em (a 135) with a135 | na135
            · rcases em (b 45) with b45 | nb45
              · linarith only [pB2, zB5 na5, pB6, zB9 na9, pB10, pB27, pB30, qB45 b45, zB45 na45,
                  pB54, qB135 b135, nB2, nB6, nB90]
              · rcases em (b 15) with b15 | nb15
                · linarith only [hTB, pB2, zB5 na5, pB6, pB10, qB15 b15, pB27, zB27 na27,
                    zB45 na45, pB54, qB135 b135, nB2, nB6, nB18, nB270]
                · rcases em (a 270) with a270 | na270
                  · rcases em (a 90) with a90 | na90
                    · linarith only [hTA, qA3 a3, zA9 nb9, qA90 a90, qA270 a270, fA2, hC0, nA10,
                        nA15, nA18, nA30, nA45, nA90]
                    · rcases em (a 18) with a18 | na18
                      · linarith only [hTA, qA3 a3, qA18 a18, qA135 a135, qA270 a270, nA5, nA9,
                          nA15, nA18, nA45, nA90]
                      · rcases em (a 10) with a10 | na10
                        · rcases em (a 30) with a30 | na30
                          · linarith only [hTA, qA3 a3, qA10 a10, qA30 a30,
                              rA6 (.inr a10) (.inl a3) (.inr a30), hC0, nA10, nA30, nA90]
                          · rcases em (a 6) with a6 | na6
                            · linarith only [hTA, qA3 a3, zA9 nb9, zA15 nb15, zA45 nb45,
                                qA135 a135, qA270 a270, rA6 (.inr a10) (.inl a3) (.inl a6), hC0,
                                nA10, nA30, nA90]
                            · linarith only [hTB, pB3, zB5 na5, zB6 na6, zB9 na9, zB18 na18, pB27,
                                zB30 na30, zB45 na45, pB54, zB90 na90]
                        · linarith only [hTB, pB3, zB5 na5, zB9 na9, zB10 na10, zB18 na18, pB27,
                            zB45 na45, zB90 na90, fB2]
                  · linarith only [hTB, pB2, zB5 na5, pB6, zB9 na9, pB10, pB27, zB45 na45, pB54,
                      zB270 na270, fB3, nB2, nB6, nB18]
            · linarith only [hTB, pB2, zB5 na5, zB9 na9, pB27, zB27 na27, zB45 na45, pB54,
                zB135 na135]
    · linarith only [hTA, pA2, qA3 a3, pA15, pA30, zA135 nb135, fA3, nA2, nA6, nA10, nA18, nA30,
        nA90]
  · rcases em (a 5) with a5 | na5
    · rcases em (a 6) with a6 | na6
      · rcases em (a 9) with a9 | na9
        · have na27 : ¬ a 27 := hA.level 2 (by decide) 3 (by decide) (by decide) a9
          rcases em (a 45) with a45 | na45
          · linarith only [hTA, qA5 a5, qA9 a9, qA45 a45, hC1, nA2, nA3, nA6]
          · rcases em (a 135) with a135 | na135
            · rcases em (b 45) with b45 | nb45
              · rcases em (a 270) with a270 | na270
                · rcases em (b 3) with b3 | nb3
                  · linarith only [hTB, pB2, qB3 b3, zB3 na3, pB5, pB10, zB27 na27,
                      rB9 (.inl b3) (.inr b45), nB18, nB45, nB90]
                  · linarith only [hTA, zA3 nb3, qA5 a5, qA9 a9, pA15, qA135 a135, qA270 a270,
                      fA2, hC1, nA10, nA15, nA30]
                · linarith only [hTB, pB2, zB3 na3, pB6, pB10, zB27 na27, qB45 b45, zB45 na45,
                    pB90, zB270 na270, nB2, nB6, nB18]
              · linarith only [hTA, pA2, qA5 a5, qA6 a6, qA9 a9, zA45 nb45, pA90, qA135 a135, fA3,
                  nA2, nA6, nA10, nA15, nA27, nA30, nA54]
            · linarith only [hTB, pB2, zB3 na3, pB15, zB27 na27, pB30, pB45, zB45 na45, pB90,
                zB135 na135]
        · rcases em (a 27) with a27 | na27
          · rcases em (a 135) with a135 | na135
            · linarith only [hTA, qA5 a5, qA27 a27, qA135 a135, hC2, nA2]
            · linarith only [hTB, pB2, zB3 na3, pB5, zB9 na9, pB10, pB15, pB30, zB135 na135]
          · linarith only [hTB, pB2, zB3 na3, pB5, zB9 na9, pB10, zB27 na27]
      · rcases em (a 9) with a9 | na9
        · have na27 : ¬ a 27 := hA.level 2 (by decide) 3 (by decide) (by decide) a9
          rcases em (a 45) with a45 | na45
          · linarith only [hTA, qA5 a5, qA9 a9, qA45 a45, hC1, nA2, nA3, nA6]
          · rcases em (a 135) with a135 | na135
            · rcases em (b 45) with b45 | nb45
              · rcases em (a 270) with a270 | na270
                · rcases em (b 3) with b3 | nb3
                  · linarith only [hTB, pB2, qB3 b3, zB3 na3, pB5, pB10, zB27 na27,
                      rB9 (.inl b3) (.inr b45), nB18, nB45, nB90]
                  · linarith only [hTA, zA3 nb3, qA5 a5, qA9 a9, pA15, qA135 a135, qA270 a270,
                      fA2, hC1, nA10, nA15, nA30]
                · linarith only [hTB, pB2, zB3 na3, pB6, pB10, zB27 na27, qB45 b45, zB45 na45,
                    pB90, zB270 na270, nB2, nB6, nB18]
              · linarith only [hTA, pA2, qA5 a5, pA6, qA9 a9, zA45 nb45, pA90, qA135 a135, fA3,
                  nA2, nA6, nA10, nA15, nA27, nA30, nA54]
            · linarith only [hTB, pB2, zB3 na3, pB15, zB27 na27, pB30, pB45, zB45 na45, pB90,
                zB135 na135]
        · rcases em (a 135) with a135 | na135
          · rcases em (a 27) with a27 | na27
            · linarith only [hTA, qA5 a5, qA27 a27, qA135 a135, hC2, nA2]
            · linarith only [hTB, pB2, zB3 na3, pB5, zB9 na9, pB10, zB27 na27]
          · linarith only [hTB, pB2, zB3 na3, pB5, zB9 na9, pB10, pB15, pB30, zB135 na135]
    · rcases em (b 270) with b270 | nb270
      · linarith only [pB2, zB3 na3, zB5 na5, pB6, pB18, qB270 b270, fB2, nB6, nB10]
      · rcases em (b 135) with b135 | nb135
        · linarith only [pB2, zB3 na3, zB5 na5, pB6, pB10, pB18, pB30, pB54, pB90, qB135 b135,
            nB2, nB30]
        · rcases em (b 27) with b27 | nb27
          · have nb3 : ¬ b 3 := hB.level 3 (by decide) 1 (by decide) (by decide) b27
            have nb9 : ¬ b 9 := hB.level 3 (by decide) 2 (by decide) (by decide) b27
            linarith only [hTA, pA2, zA3 nb3, pA5, zA9 nb9, pA10, pA15, pA30, zA135 nb135]
          · rcases em (a 6) with a6 | na6
            · rcases em (a 10) with a10 | na10
              · linarith only [hTA, qA6 a6, zA27 nb27, zA135 nb135, rA2 (.inr a10), nA54, nA270]
              · rcases em (a 9) with a9 | na9
                · have na27 : ¬ a 27 := hA.level 2 (by decide) 3 (by decide) (by decide) a9
                  rcases em (b 90) with b90 | nb90
                  · rcases em (b 45) with b45 | nb45
                    · rcases em (b 3) with b3 | nb3
                      · linarith only [zB5 na5, zB10 na10, pB27, fB2, rB9 (.inl b3) (.inr b45)]
                      · rcases em (b 15) with b15 | nb15
                        · linarith only [zB5 na5, zB10 na10, pB27, fB2, rB9 (.inr b15) (.inr b45)]
                        · rcases em (b 5) with b5 | nb5
                          · rcases em (b 30) with b30 | nb30
                            · linarith only [hTB, pB2, qB5 b5, zB5 na5, zB10 na10, pB27,
                                zB27 na27, qB30 b30, qB45 b45, qB90 b90, fB2, nB3, nB30, nB54,
                                nB90, nB135]
                            · linarith only [hTA, pA2, qA6 a6, qA9 a9, zA15 nb15, zA27 nb27,
                                zA30 nb30, pA135, zA135 nb135, fA2, hC1, nA270]
                          · linarith only [hTA, pA2, zA3 nb3, zA5 nb5, qA9 a9, zA15 nb15, pA18,
                              zA27 nb27, zA135 nb135]
                    · linarith only [hTA, pA2, qA6 a6, qA9 a9, pA45, zA45 nb45, pA90, zA135 nb135,
                        fA3, nA2, nA6, nA10, nA27, nA30]
                  · linarith only [hTA, qA6 a6, qA9 a9, pA10, pA18, pA30, zA90 nb90, zA135 nb135,
                      zA270 nb270, fA3, nA2, nA6, nA54]
                · rcases em (a 135) with a135 | na135
                  · rcases em (a 27) with a27 | na27
                    · rcases em (b 3) with b3 | nb3
                      · have nb9 : ¬ b 9 := hB.level 1 (by decide) 2 (by decide) (by decide) b3
                        rcases em (b 45) with b45 | nb45
                        · linarith only [zB5 na5, zB10 na10, pB27, fB2, rB9 (.inl b3) (.inr b45)]
                        · rcases em (b 5) with b5 | nb5
                          · rcases em (b 15) with b15 | nb15
                            · rcases em (b 90) with b90 | nb90
                              · linarith only [hTB, qB3 b3, qB5 b5, zB5 na5, qB15 b15, pB27, pB54,
                                  qB90 b90, nB3, nB9, nB10, nB18, nB30, nB45]
                              · linarith only [hTA, pA2, qA6 a6, qA27 a27, zA27 nb27, pA45,
                                  zA45 nb45, zA90 nb90, qA135 a135, zA135 nb135, fA2, hC2, nA270]
                            · linarith only [hTA, pA2, qA6 a6, zA9 nb9, zA15 nb15, pA18, qA27 a27,
                                zA27 nb27, zA45 nb45, qA135 a135, zA135 nb135, pA270, nA2, nA10]
                          · linarith only [hTA, pA2, zA5 nb5, zA9 nb9, qA27 a27, zA27 nb27,
                              zA45 nb45, pA54, zA135 nb135]
                      · linarith only [pA2, zA3 nb3, qA6 a6, pA10, pA18, qA27 a27, pA30, pA90,
                          qA135 a135, nA2]
                    · linarith only [hTB, pB2, zB3 na3, pB5, zB9 na9, pB10, zB27 na27]
                  · linarith only [hTB, pB2, zB3 na3, pB5, zB9 na9, pB10, pB15, pB30, zB135 na135]
            · rcases em (a 9) with a9 | na9
              · have na27 : ¬ a 27 := hA.level 2 (by decide) 3 (by decide) (by decide) a9
                rcases em (b 45) with b45 | nb45
                · rcases em (b 3) with b3 | nb3
                  · linarith only [hTB, pB2, qB3 b3, zB3 na3, pB5, pB10, zB27 na27,
                      rB9 (.inl b3) (.inr b45), nB18, nB45, nB90]
                  · rcases em (b 9) with b9 | nb9
                    · rcases em (a 270) with a270 | na270
                      · linarith only [hTA, zA3 nb3, qA9 a9, pA10, zA27 nb27, pA90, qA270 a270,
                          fA2, hC1, nA6, nA10, nA15, nA135, nA270]
                      · rcases em (a 15) with a15 | na15
                        · rcases em (a 45) with a45 | na45
                          · linarith only [hTA, qA9 a9, qA15 a15, qA45 a45,
                              rA9 (.inr a15) (.inl a9), hC1, nA135, nA270]
                          · linarith only [hTB, pB2, zB3 na3, pB6, qB9 b9, pB10, qB45 b45,
                              zB45 na45, pB90, zB270 na270, fB3, nB2, nB6]
                        · linarith only [hTB, pB2, zB5 na5, pB6, qB9 b9, pB10, zB15 na15, pB18,
                            qB45 b45, zB270 na270, fB3, nB2, nB6, nB27]
                    · linarith only [hTA, zA3 nb3, pA5, pA6, zA9 nb9, pA10, pA15, pA30,
                        zA135 nb135, zA270 nb270]
                · linarith only [hTA, pA2, pA6, qA9 a9, pA45, zA45 nb45, pA90, zA135 nb135, fA3,
                    nA2, nA6, nA10, nA27, nA30]
              · rcases em (a 27) with a27 | na27
                · rcases em (a 135) with a135 | na135
                  · rcases em (b 3) with b3 | nb3
                    · have nb9 : ¬ b 9 := hB.level 1 (by decide) 2 (by decide) (by decide) b3
                      rcases em (b 90) with b90 | nb90
                      · linarith only [hTB, qB3 b3, zB5 na5, zB6 na6, zB9 na9, pB54, qB90 b90,
                          fB2, nB3, nB10, nB18, nB30, nB45]
                      · rcases em (b 5) with b5 | nb5
                        · rcases em (b 15) with b15 | nb15
                          · rcases em (a 90) with a90 | na90
                            · linarith only [zA9 nb9, pA10, zA27 nb27, qA90 a90, zA90 nb90,
                                zA270 nb270, fA2, hC2, nA18, nA45, nA135]
                            · rcases em (a 15) with a15 | na15
                              · rcases em (a 45) with a45 | na45
                                · linarith only [hTA, qA15 a15, qA27 a27, qA45 a45, qA135 a135,
                                    rA27 (.inr a15) (.inr a45) (.inl a27), hC2, nA45, nA90, nA135,
                                    nA270]
                                · rcases em (a 30) with a30 | na30
                                  · linarith only [hTA, pA10, qA15 a15, qA27 a27, zA27 nb27,
                                      qA30 a30, qA135 a135, hC2, nA2, nA135]
                                  · linarith only [qB5 b5, zB5 na5, qB15 b15, pB27, zB30 na30,
                                      zB45 na45, pB54, zB90 na90, rB3 (.inl b3), nB2, nB3, nB9,
                                      nB18]
                              · linarith only [qB5 b5, zB5 na5, pB9, qB15 b15, zB15 na15, pB18,
                                  zB90 na90, rB3 (.inl b3), nB2, nB6, nB9, nB18]
                          · linarith only [hTA, pA6, pA10, zA15 nb15, pA18, qA27 a27, pA30,
                              zA90 nb90, qA135 a135, zA135 nb135, pA270, zA270 nb270, fA3, nA2]
                        · linarith only [hTA, pA2, zA5 nb5, pA10, pA18, qA27 a27, pA30, pA54,
                            zA90 nb90, zA135 nb135, zA270 nb270, fA3, nA2, nA6]
                    · linarith only [pA2, zA3 nb3, pA6, pA10, pA18, qA27 a27, pA30, pA90,
                        qA135 a135, nA2]
                  · linarith only [hTB, pB2, zB3 na3, pB5, zB9 na9, pB10, pB15, pB30, zB135 na135]
                · linarith only [hTB, pB2, zB3 na3, pB5, zB9 na9, pB10, zB27 na27]

theorem divisors_eq : Nat.divisors 270 =
    {1, 2, 3, 5, 6, 9, 10, 15, 18, 27, 30, 45, 54, 90, 135, 270} := by decide +kernel

/-- The number of ordered pairs with a difference of order `d`. -/
def pairs (A : Finset (ZMod 270)) (d : ℕ) : ℝ := pairsGcd A (270 / d)

theorem pairs_one (A : Finset (ZMod 270)) (hA : A.card = 15) : pairs A 1 = 15 := by
  rw [pairs, Nat.div_one, pairsGcd_self, hA]
  norm_num

/-- The pairs that agree modulo `e` are those with a difference of an order dividing `270 / e`. -/
theorem pairsDvd_eq (A : Finset (ZMod 270)) {e : ℕ} (he : e ∣ 270) :
    (pairsDvd A e : ℝ) = ∑ d ∈ (270 / e).divisors, pairs A d := by
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  rw [pairsDvd_eq_sum he, Nat.cast_sum]
  refine Finset.sum_bij' (fun g _ => 270 / g) (fun d _ => 270 / d) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    obtain ⟨hg, heg⟩ := Finset.mem_filter.1 hg
    have := Nat.dvd_of_mem_divisors hg
    exact Nat.mem_divisors.2 ⟨Nat.div_dvd_div_left this heg, (Nat.div_pos
      (Nat.le_of_dvd (by norm_num) he) (Nat.pos_of_ne_zero he0)).ne'⟩
  · intro d hd
    have hd1 := Nat.dvd_of_mem_divisors hd
    have hd2 := hd1.trans (Nat.div_dvd_of_dvd he)
    refine Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd hd2, by norm_num⟩, ?_⟩
    exact (Nat.dvd_div_iff_mul_dvd hd2).2 ((Nat.dvd_div_iff_mul_dvd he).1 hd1 |>.trans
      dvd_rfl |> (mul_comm e d ▸ ·))
  · intro g hg
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors (Finset.mem_filter.1 hg).1) (by norm_num)
  · intro d hd
    exact Nat.div_div_self ((Nat.dvd_of_mem_divisors hd).trans (Nat.div_dvd_of_dvd he))
      (by norm_num)
  · intro g hg
    rw [pairs, Nat.div_div_self (Nat.dvd_of_mem_divisors (Finset.mem_filter.1 hg).1) (by norm_num)]

theorem parseval (A : Finset (ZMod 270)) {e f : ℕ} (hef : e * f = 270) :
    ∑ d ∈ e.divisors, power A d = e * ∑ d ∈ f.divisors, pairs A d := by
  have he : e ∣ 270 := Dvd.intro _ hef
  have he0 : 0 < e := Nat.pos_of_dvd_of_pos he (by norm_num)
  rw [sum_power he, pairsDvd_eq A he, Nat.div_eq_of_eq_mul_right he0 hef.symm]

theorem sum_1 (g : ℕ → ℝ) : ∑ d ∈ Nat.divisors 1, g d = g 1 := by
  simp

theorem sum_2 (g : ℕ → ℝ) : ∑ d ∈ Nat.divisors 2, g d = g 1 + g 2 := by
  rw [show Nat.divisors 2 = {1, 2} by decide +kernel]
  simp

theorem sum_3 (g : ℕ → ℝ) : ∑ d ∈ Nat.divisors 3, g d = g 1 + g 3 := by
  rw [show Nat.divisors 3 = {1, 3} by decide +kernel]
  simp

theorem sum_5 (g : ℕ → ℝ) : ∑ d ∈ Nat.divisors 5, g d = g 1 + g 5 := by
  rw [show Nat.divisors 5 = {1, 5} by decide +kernel]
  simp

theorem sum_6 (g : ℕ → ℝ) : ∑ d ∈ Nat.divisors 6, g d = g 1 + g 2 + g 3 + g 6 := by
  rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide +kernel]
  simp [add_assoc]

theorem sum_9 (g : ℕ → ℝ) : ∑ d ∈ Nat.divisors 9, g d = g 1 + g 3 + g 9 := by
  rw [show Nat.divisors 9 = {1, 3, 9} by decide +kernel]
  simp [add_assoc]

theorem sum_10 (g : ℕ → ℝ) : ∑ d ∈ Nat.divisors 10, g d = g 1 + g 2 + g 5 + g 10 := by
  rw [show Nat.divisors 10 = {1, 2, 5, 10} by decide +kernel]
  simp [add_assoc]

theorem sum_15 (g : ℕ → ℝ) : ∑ d ∈ Nat.divisors 15, g d = g 1 + g 3 + g 5 + g 15 := by
  rw [show Nat.divisors 15 = {1, 3, 5, 15} by decide +kernel]
  simp [add_assoc]

theorem sum_18 (g : ℕ → ℝ) : ∑ d ∈ Nat.divisors 18, g d = g 1 + g 2 + g 3 + g 6 + g 9 + g 18 := by
  rw [show Nat.divisors 18 = {1, 2, 3, 6, 9, 18} by decide +kernel]
  simp [add_assoc]

theorem sum_27 (g : ℕ → ℝ) : ∑ d ∈ Nat.divisors 27, g d = g 1 + g 3 + g 9 + g 27 := by
  rw [show Nat.divisors 27 = {1, 3, 9, 27} by decide +kernel]
  simp [add_assoc]

theorem sum_30 (g : ℕ → ℝ) : ∑ d ∈ Nat.divisors 30, g d = g 1 + g 2 + g 3 + g 5 + g 6 + g 10 + g
    15 + g 30 := by
  rw [show Nat.divisors 30 = {1, 2, 3, 5, 6, 10, 15, 30} by decide +kernel]
  simp [add_assoc]

theorem sum_45 (g : ℕ → ℝ) : ∑ d ∈ Nat.divisors 45, g d = g 1 + g 3 + g 5 + g 9 + g 15 + g 45 :=
    by
  rw [show Nat.divisors 45 = {1, 3, 5, 9, 15, 45} by decide +kernel]
  simp [add_assoc]

theorem sum_54 (g : ℕ → ℝ) : ∑ d ∈ Nat.divisors 54, g d = g 1 + g 2 + g 3 + g 6 + g 9 + g 18 + g
    27 + g 54 := by
  rw [show Nat.divisors 54 = {1, 2, 3, 6, 9, 18, 27, 54} by decide +kernel]
  simp [add_assoc]

theorem sum_90 (g : ℕ → ℝ) : ∑ d ∈ Nat.divisors 90, g d = g 1 + g 2 + g 3 + g 5 + g 6 + g 9 + g 10
    + g 15 + g 18 + g 30 + g 45 + g 90 := by
  rw [show Nat.divisors 90 = {1, 2, 3, 5, 6, 9, 10, 15, 18, 30, 45, 90} by decide +kernel]
  simp [add_assoc]

theorem sum_135 (g : ℕ → ℝ) : ∑ d ∈ Nat.divisors 135, g d = g 1 + g 3 + g 5 + g 9 + g 15 + g 27 +
    g 45 + g 135 := by
  rw [show Nat.divisors 135 = {1, 3, 5, 9, 15, 27, 45, 135} by decide +kernel]
  simp [add_assoc]

theorem sum_270 (g : ℕ → ℝ) : ∑ d ∈ Nat.divisors 270, g d = g 1 + g 2 + g 3 + g 5 + g 6 + g 9 + g
    10 + g 15 + g 18 + g 27 + g 30 + g 45 + g 54 + g 90 + g 135 + g 270 := by
  rw [show Nat.divisors 270 = {1, 2, 3, 5, 6, 9, 10, 15, 18, 27, 30, 45, 54, 90, 135, 270} by
    decide +kernel]
  simp [add_assoc]

/-- The numbers of pairs of a spectral rhythm of 15 onsets satisfy the conditions. -/
theorem counts {A B : Finset (ZMod 270)} (h : ZMod.IsSpectralPair A B) (hA : A.card = 15) :
    Counts (pairs A) (power A) (fun d => cyclotomic d ℤ ∣ setMaskPoly A)
      (fun d => cyclotomic d ℤ ∣ setMaskPoly B) := by
  have h1 := pairs_one A hA
  have hlev : ∀ {p k : ℕ}, p.Prime → p ^ k ∣ 270 → ∀ T : Finset ℕ, T ⊆ levels p k A →
      p ^ T.card ∣ 15 := fun hp hk T hT =>
    hA ▸ (pow_dvd_pow _ (Finset.card_le_card hT)).trans (pow_card_levels_dvd hp hk A)
  have hfive : ∀ {s : ℕ} (α : ℕ), ¬ 5 ∣ s → s ∣ 270 → 5 ∣ α →
      (∀ d ∈ s.divisors.erase 1, cyclotomic d ℤ ∣ setMaskPoly A ∨
        cyclotomic (5 * d) ℤ ∣ setMaskPoly A) →
      ((2 * α + 5) * 15 : ℝ) ≤ (∑ d ∈ (270 / s).divisors, pairs A d) + s * (α * (α + 5)) := by
    intro s α h5 hs hα hd
    have := le_pairsDvd_add Nat.prime_five h5 hs (A := A) (by rw [hA]; norm_num)
      (fun d hd' => (hd d hd').elim (fun h2 => ⟨0, by simpa using h2⟩)
        fun h2 => ⟨1, by simpa using h2⟩) hα
    rw [hA] at this
    rw [← pairsDvd_eq A hs]
    exact_mod_cast this
  constructor
  · exact fun d => Nat.cast_nonneg _
  · exact power_nonneg A
  · exact fun d => power_eq_zero
  · intro d hd hd1 hb
    have hd2 : 270 / (270 / d) = d := Nat.div_div_self hd (by norm_num)
    have h2 : 270 / d ≠ 270 := fun h3 => hd1 (by rw [← hd2, h3])
    rw [pairs, pairsGcd_eq_zero h.symm h2 (by rwa [hd2])]
    exact Nat.cast_zero
  · intro h2
    have := hlev (k := 1) Nat.prime_two (by norm_num) {1}
      (Finset.singleton_subset_iff.2 (mem_levels.2 ⟨by norm_num, by simpa using h2⟩))
    norm_num at this
  · intro i hi j hj hij h2 h3
    have := hlev (k := 3) Nat.prime_three (by norm_num) {i, j} (Finset.insert_subset_iff.2
      ⟨mem_levels.2 ⟨Finset.mem_Icc.1 hi, h2⟩,
        Finset.singleton_subset_iff.2 (mem_levels.2 ⟨Finset.mem_Icc.1 hj, h3⟩)⟩)
    rw [Finset.card_pair hij] at this
    norm_num at this
  · have h2 := parseval A (e := 1) (f := 270) (by norm_num)
    rw [sum_1, sum_270] at h2
    push_cast at h2
    linarith only [h1, h2]
  · have h2 := parseval A (e := 2) (f := 135) (by norm_num)
    rw [sum_2, sum_135] at h2
    push_cast at h2
    linarith only [h1, h2]
  · have h2 := parseval A (e := 3) (f := 90) (by norm_num)
    rw [sum_3, sum_90] at h2
    push_cast at h2
    linarith only [h1, h2]
  · have h2 := parseval A (e := 5) (f := 54) (by norm_num)
    rw [sum_5, sum_54] at h2
    push_cast at h2
    linarith only [h1, h2]
  · have h2 := parseval A (e := 6) (f := 45) (by norm_num)
    rw [sum_6, sum_45] at h2
    push_cast at h2
    linarith only [h1, h2]
  · have h2 := parseval A (e := 9) (f := 30) (by norm_num)
    rw [sum_9, sum_30] at h2
    push_cast at h2
    linarith only [h1, h2]
  · have h2 := parseval A (e := 10) (f := 27) (by norm_num)
    rw [sum_10, sum_27] at h2
    push_cast at h2
    linarith only [h1, h2]
  · have h2 := parseval A (e := 15) (f := 18) (by norm_num)
    rw [sum_15, sum_18] at h2
    push_cast at h2
    linarith only [h1, h2]
  · have h2 := parseval A (e := 18) (f := 15) (by norm_num)
    rw [sum_18, sum_15] at h2
    push_cast at h2
    linarith only [h1, h2]
  · have h2 := parseval A (e := 27) (f := 10) (by norm_num)
    rw [sum_27, sum_10] at h2
    push_cast at h2
    linarith only [h1, h2]
  · have h2 := parseval A (e := 30) (f := 9) (by norm_num)
    rw [sum_30, sum_9] at h2
    push_cast at h2
    linarith only [h1, h2]
  · have h2 := parseval A (e := 45) (f := 6) (by norm_num)
    rw [sum_45, sum_6] at h2
    push_cast at h2
    linarith only [h1, h2]
  · have h2 := parseval A (e := 54) (f := 5) (by norm_num)
    rw [sum_54, sum_5] at h2
    push_cast at h2
    linarith only [h1, h2]
  · have h2 := parseval A (e := 90) (f := 3) (by norm_num)
    rw [sum_90, sum_3] at h2
    push_cast at h2
    linarith only [h1, h2]
  · have h2 := parseval A (e := 135) (f := 2) (by norm_num)
    rw [sum_135, sum_2] at h2
    push_cast at h2
    linarith only [h1, h2]
  · have h2 := parseval A (e := 270) (f := 1) (by norm_num)
    rw [sum_270, sum_1] at h2
    push_cast at h2
    linarith only [h1, h2]
  · have : NeZero (2 ^ 1 * 135) := ⟨by norm_num⟩
    have h2 : pairsDvd A 135 ≤ 2 ^ 0 * B.card := pairsDvd_le (p := 2) (k := 1) (r := 135)
      Nat.prime_two
      (by norm_num) (by norm_num) h.symm (by rw [← h.card_eq, hA]; norm_num)
    rw [← h.card_eq, hA] at h2
    have h3 : (pairsDvd A 135 : ℝ) ≤ 15 := by exact_mod_cast h2
    rw [pairsDvd_eq A (by norm_num), show 270 / 135 = 2 by norm_num, sum_2] at h3
    linarith only [h1, h3]
  · have : NeZero (3 ^ 3 * 10) := ⟨by norm_num⟩
    have h2 : pairsDvd A 10 ≤ 3 ^ 1 * B.card := pairsDvd_le (p := 3) (k := 3) (r := 10)
      Nat.prime_three
      (by norm_num) (by norm_num) h.symm (by rw [← h.card_eq, hA]; norm_num)
    rw [← h.card_eq, hA] at h2
    have h3 : (pairsDvd A 10 : ℝ) ≤ 45 := by exact_mod_cast h2
    rw [pairsDvd_eq A (by norm_num), show 270 / 10 = 27 by norm_num, sum_27] at h3
    linarith only [h1, h3]
  · have : NeZero (5 ^ 1 * 54) := ⟨by norm_num⟩
    have h2 : pairsDvd A 54 ≤ 5 ^ 1 * B.card := pairsDvd_le (p := 5) (k := 1) (r := 54)
      Nat.prime_five
      (by norm_num) (by norm_num) h.symm (by rw [← h.card_eq, hA]; norm_num)
    rw [← h.card_eq, hA] at h2
    have h3 : (pairsDvd A 54 : ℝ) ≤ 75 := by exact_mod_cast h2
    rw [pairsDvd_eq A (by norm_num), show 270 / 54 = 5 by norm_num, sum_5] at h3
    linarith only [h1, h3]
  · intro k2
    have h2 := hfive (s := 2) 5 (by norm_num) (by norm_num) (by norm_num) (by
      rw [show (Nat.divisors 2).erase 1 = {2} by decide +kernel]
      simp only [Finset.mem_singleton, forall_eq]
      exact k2)
    rw [show 270 / 2 = 135 by norm_num, sum_135] at h2
    push_cast at h2
    linarith only [h1, h2]
  · intro k3
    have h2 := hfive (s := 3) 0 (by norm_num) (by norm_num) (by norm_num) (by
      rw [show (Nat.divisors 3).erase 1 = {3} by decide +kernel]
      simp only [Finset.mem_singleton, forall_eq]
      exact k3)
    rw [show 270 / 3 = 90 by norm_num, sum_90] at h2
    push_cast at h2
    linarith only [h1, h2]
  · intro k2 k3 k6
    have h2 := hfive (s := 6) 0 (by norm_num) (by norm_num) (by norm_num) (by
      rw [show (Nat.divisors 6).erase 1 = {2, 3, 6} by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨k2, k3, k6⟩)
    rw [show 270 / 6 = 45 by norm_num, sum_45] at h2
    push_cast at h2
    linarith only [h1, h2]
  · intro k3 k9
    have h2 := hfive (s := 9) 0 (by norm_num) (by norm_num) (by norm_num) (by
      rw [show (Nat.divisors 9).erase 1 = {3, 9} by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨k3, k9⟩)
    rw [show 270 / 9 = 30 by norm_num, sum_30] at h2
    push_cast at h2
    linarith only [h1, h2]
  · intro k2 k3 k6 k9 k18
    have h2 := hfive (s := 18) 0 (by norm_num) (by norm_num) (by norm_num) (by
      rw [show (Nat.divisors 18).erase 1 = {2, 3, 6, 9, 18} by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨k2, k3, k6, k9, k18⟩)
    rw [show 270 / 18 = 15 by norm_num, sum_15] at h2
    push_cast at h2
    linarith only [h1, h2]
  · intro k3 k9 k27
    have h2 := hfive (s := 27) 0 (by norm_num) (by norm_num) (by norm_num) (by
      rw [show (Nat.divisors 27).erase 1 = {3, 9, 27} by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨k3, k9, k27⟩)
    rw [show 270 / 27 = 10 by norm_num, sum_10] at h2
    push_cast at h2
    linarith only [h1, h2]
  · intro k2 k3 k6 k9 k18 k27 k54
    have h2 := hfive (s := 54) 0 (by norm_num) (by norm_num) (by norm_num) (by
      rw [show (Nat.divisors 54).erase 1 = {2, 3, 6, 9, 18, 27, 54} by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨k2, k3, k6, k9, k18, k27, k54⟩)
    rw [show 270 / 54 = 5 by norm_num, sum_5] at h2
    push_cast at h2
    linarith only [h1, h2]

end TwoHundredSeventy

theorem primeFactors_twoHundredSeventy : Nat.primeFactors 270 = {2, 3, 5} := by decide +kernel

open TwoHundredSeventy in
/-- **15 onsets on 270 pulses.** A spectral rhythm of 15 onsets on `270 = 2 · 3³ · 5` pulses
tiles. -/
theorem exists_isTiling_of_card_eq_fifteen {A B : Finset (ZMod 270)} (h : ZMod.IsSpectralPair A B)
    (hA : A.card = 15) : ∃ C, IsTiling A C := by
  by_contra hno
  have hne : A.Nonempty := Finset.card_pos.1 (by rw [hA]; norm_num)
  have hone : ∀ C : Finset (ZMod 270), C.card = 15 → power C 1 = 225 := by
    intro C hC
    have h2 := sum_power (one_dvd 270) C
    rw [sum_1, pairsDvd_one, hC] at h2
    norm_num at h2
    exact h2
  -- two levels of 3 (and the one of 2) with no pair of onsets give a complement; the digit of index
  -- `4 - i` carries the differences of order `3 ^ i`
  have hcl : ∀ i j : ℕ, i ∈ Finset.Icc 1 3 → j ∈ Finset.Icc 1 3 → i < j →
      ∃ d ∈ ({3 ^ i, 3 ^ j, 2, 2 * 3 ^ i, 2 * 3 ^ j} : Finset ℕ), 1 ≤ pairs A d := by
    intro i j hi hj hij
    by_contra h0
    push Not at h0
    refine hno (exists_isTiling_of_pairsGcd_eq_zero hne
      (S := {2, 3 ^ (4 - i), 3 ^ (4 - j)}) ?_ ?_ ?_)
    · intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      have hi1 := Finset.mem_Icc.1 hi
      have hj1 := Finset.mem_Icc.1 hj
      have h3 : ∀ k, 1 ≤ k ∧ k ≤ 3 → 3 ^ k ∈ (Nat.divisors 270).filter IsPrimePow := fun k hk =>
        Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨(pow_dvd_pow 3 hk.2).trans (by norm_num),
          by norm_num⟩, Nat.prime_three.isPrimePow.pow (by lia)⟩
      rcases hs with rfl | rfl | rfl
      · exact Finset.mem_filter.2 ⟨by simp, Nat.prime_two.isPrimePow⟩
      · exact h3 _ (by lia)
      · exact h3 _ (by lia)
    · have hi1 := Finset.mem_Icc.1 hi
      have hj1 := Finset.mem_Icc.1 hj
      have h2 : ∀ k, 1 ≤ k → (2 : ℕ) ≠ 3 ^ k := fun k _ h3 => by
        have h4 : Odd (3 ^ k) := Odd.pow (by decide)
        rw [← h3] at h4
        exact absurd h4 (by decide)
      rw [hA, Finset.prod_insert (by simp [h2 (4 - i) (by lia), h2 (4 - j) (by lia)]),
        Finset.prod_pair fun h3 => by
          have := Nat.pow_right_injective (show 2 ≤ 3 by norm_num) h3
          lia, Nat.prime_two.minFac_eq,
        Nat.prime_three.pow_minFac (by lia), Nat.prime_three.pow_minFac (by lia)]
      norm_num
    · intro g hg hall
      have hdec : ∀ i ∈ Finset.Icc 1 3, ∀ j ∈ Finset.Icc 1 3, i < j →
          ∀ g ∈ (Nat.divisors 270).erase 270, (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∀ v ∈ Finset.range 4,
            p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 270 →
              p ^ (v + 1) ∈ ({2, 3 ^ (4 - i), 3 ^ (4 - j)} : Finset ℕ)) →
          270 / g ∈ ({3 ^ i, 3 ^ j, 2, 2 * 3 ^ i, 2 * 3 ^ j} : Finset ℕ) := by decide +kernel
      have hg' := hdec i hi j hj hij g hg fun p hp v _ =>
        hall p (by rwa [primeFactors_twoHundredSeventy]) v
      have h2 := h0 _ hg'
      rw [pairs, Nat.div_div_self (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hg))
        (by norm_num)] at h2
      exact Nat.lt_one_iff.1 (by exact_mod_cast h2)
  have hA' := counts h hA
  have key : ∀ i j : ℕ, i ∈ Finset.Icc 1 3 → j ∈ Finset.Icc 1 3 → i < j →
      1 ≤ pairs A (3 ^ i) + pairs A (3 ^ j) + pairs A 2 + pairs A (2 * 3 ^ i) +
        pairs A (2 * 3 ^ j) := by
    intro i j hi hj hij
    obtain ⟨d, hd, h2⟩ := hcl i j hi hj hij
    have h3 := hA'.nonneg
    have := h3 (3 ^ i)
    have := h3 (3 ^ j)
    have := h3 2
    have := h3 (2 * 3 ^ i)
    have := h3 (2 * 3 ^ j)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> linarith
  have k0 := key 1 2 (by decide) (by decide) (by norm_num)
  have k1 := key 1 3 (by decide) (by decide) (by norm_num)
  have k2 := key 2 3 (by decide) (by decide) (by norm_num)
  norm_num at k0 k1 k2
  exact hA'.false (counts h.symm (h.card_eq ▸ hA)) (hone A hA) (hone B (h.card_eq ▸ hA)) k0 k1 k2

/-- **Fuglede's conjecture on 270 pulses.** -/
theorem fugledeOnClock_twoHundredSeventy : FugledeOnClock 270 := by
  intro A hA
  constructor
  · rintro ⟨B, hB⟩
    exact (isSpectral_of_isTiling_of_card_sq_primeFactors_le_two
      (by rw [primeFactors_twoHundredSeventy]; decide) hB).1
  · intro hs
    obtain ⟨B, h⟩ := ZMod.isSpectral_iff.1 ((isSpectral_iff_zmod_isSpectral A).1 hs)
    have hk : A.card ≤ 270 := (Finset.card_le_univ _).trans (by rw [ZMod.card])
    by_cases h3 : 3 ∣ A.card
    swap
    · have : NeZero (2 * 5) := ⟨by norm_num⟩
      exact exists_isTiling_of_not_dvd_card_pow (p := 3) (e := 3) (b := 2 * 5) (by norm_num)
        Nat.prime_three (by norm_num) (by norm_num) (fugledeOnClock_of_card_primeFactors_le_two
          (by decide +kernel)) hA h h3
    by_cases h5 : 5 ∣ A.card
    swap
    · have : NeZero (2 * 3 ^ 3) := ⟨by norm_num⟩
      exact exists_isTiling_of_not_dvd_card_pow (p := 5) (e := 1) (b := 2 * 3 ^ 3) (by norm_num)
        Nat.prime_five (by norm_num) (by norm_num) (fugledeOnClock_of_card_primeFactors_le_two
          (by decide +kernel)) hA h h5
    by_cases h2 : 2 ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := 3) (k := 3) (r := 10) (by norm_num)
        Nat.prime_three (by norm_num) (by norm_num) hA h (by lia)
    have h135 := card_le_of_not_dvd (p := 2) (k := 1) (r := 135) (by norm_num) Nat.prime_two
      (by norm_num) (by norm_num) h h2
    rw [← h.card_eq] at h135
    by_cases h9 : 9 ∣ A.card
    · by_cases h27 : 27 ∣ A.card
      · exact exists_isTiling_of_dvd_card_of_eq (p := 2) (k := 1) (r := 135) (by norm_num)
          Nat.prime_two (by norm_num) (by norm_num) hA h (by lia)
      · exact exists_isTiling_of_card_eq_fortyFive h (by lia)
    · -- a class modulo 10 holds at most 3 onsets
      have : NeZero (3 ^ 3 * 10) := ⟨by norm_num⟩
      have h30 : A.card ≤ 30 := by
        have h4 := card_eq_sum_class_of_dvd (show 10 ∣ 270 by norm_num) B
        have h6 : ∀ y ∈ Finset.range 10, (B.filter fun b => b.val % 10 = y).card ≤ 3 := by
          intro y _
          refine (card_class_le (p := 3) (k := 3) (r := 10) Nat.prime_three (by norm_num)
            (by norm_num) h y).trans ?_
          have h7 := pow_card_levels_dvd (n := 270) (k := 3) Nat.prime_three (by norm_num) A
          by_contra h8
          have h10 : 2 ≤ (levels 3 3 A).card := by
            by_contra h11
            exact h8 ((Nat.pow_le_pow_right (by norm_num) (by lia : _ ≤ 1)).trans (by norm_num))
          exact h9 ((pow_dvd_pow 3 h10).trans h7)
        rw [h.card_eq, h4]
        exact (Finset.sum_le_sum h6).trans (by simp)
      exact exists_isTiling_of_card_eq_fifteen h (by have := hA.card_pos; lia)

end TilingCanons
