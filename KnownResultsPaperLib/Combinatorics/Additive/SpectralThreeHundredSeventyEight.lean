module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPairCounts
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralOneHundredEighty

/-!
# Fuglede's conjecture on 378 pulses

A nonempty rhythm of the cycle of `378 = 2 · 3³ · 7` pulses tiles it if and only if it is spectral
(`TilingCanons.fugledeOnClock_threeHundredSeventyEight`).

**Sources.** 378 has the form `p ^ n q r`: T. Zhang, *A group ring approach to Fuglede's conjecture
in cyclic groups*, Combinatorica 44 (2024) 393-416, Theorem 1.2, p. 2 of arXiv:2210.15174v2; also
A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*, preprint,
doi:10.5281/zenodo.25109611, Theorem A p. 1. The proof here is another one.

**The proof.** The general steps of the files `Spectral*.lean` settle every size but 21 (63 is in
`SpectralOddSize.lean`). For 21 onsets (`exists_isTiling_of_card_eq_twentyOne`), `ThreeHundredSeventyEight.Counts`
collects the pair-count inequalities from `SpectralPairCounts.lean` (including `power_ge_totient`),
and `ThreeHundredSeventyEight.Counts.false` closes the remaining cases in 72 leaves checked by `linarith`.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

namespace ThreeHundredSeventyEight

variable {x P y Q : ℕ → ℝ} {a b : ℕ → Prop}

structure Counts (x P : ℕ → ℝ) (a b : ℕ → Prop) : Prop where
  nonneg : ∀ d, 0 ≤ x d
  zero_or_two : ∀ d, d ∣ 378 → d ≠ 1 → x d = 0 ∨ 2 ≤ x d
  power_nonneg : ∀ d, 0 ≤ P d
  power_eq_zero : ∀ d, a d → P d = 0
  power_ge_totient : ∀ d, d ∣ 378 → ¬ a d → (d.totient : ℝ) ≤ P d
  eq_zero : ∀ d, d ∣ 378 → d ≠ 1 → ¬ b d → x d = 0
  not_two : ¬ a 2
  level : ∀ i ∈ Finset.Icc 1 3, ∀ j ∈ Finset.Icc 1 3, i ≠ j → a (3 ^ i) → ¬ a (3 ^ j)
  e1 : P 1 = 21 + x 2 + x 3 + x 6 + x 7 + x 9 + x 14 + x 18 + x 21 + x 27 + x 42 + x 54 + x 63 + x 126 + x 189 + x 378
  e2 : P 1 + P 2 = 2 * (21 + x 3 + x 7 + x 9 + x 21 + x 27 + x 63 + x 189)
  e3 : P 1 + P 3 = 3 * (21 + x 2 + x 3 + x 6 + x 7 + x 9 + x 14 + x 18 + x 21 + x 42 + x 63 + x 126)
  e6 : P 1 + P 2 + P 3 + P 6 = 6 * (21 + x 3 + x 7 + x 9 + x 21 + x 63)
  e7 : P 1 + P 7 = 7 * (21 + x 2 + x 3 + x 6 + x 9 + x 18 + x 27 + x 54)
  e9 : P 1 + P 3 + P 9 = 9 * (21 + x 2 + x 3 + x 6 + x 7 + x 14 + x 21 + x 42)
  e14 : P 1 + P 2 + P 7 + P 14 = 14 * (21 + x 3 + x 9 + x 27)
  e18 : P 1 + P 2 + P 3 + P 6 + P 9 + P 18 = 18 * (21 + x 3 + x 7 + x 21)
  e21 : P 1 + P 3 + P 7 + P 21 = 21 * (21 + x 2 + x 3 + x 6 + x 9 + x 18)
  e27 : P 1 + P 3 + P 9 + P 27 = 27 * (21 + x 2 + x 7 + x 14)
  e42 : P 1 + P 2 + P 3 + P 6 + P 7 + P 14 + P 21 + P 42 = 42 * (21 + x 3 + x 9)
  e54 : P 1 + P 2 + P 3 + P 6 + P 9 + P 18 + P 27 + P 54 = 54 * (21 + x 7)
  e63 : P 1 + P 3 + P 7 + P 9 + P 21 + P 63 = 63 * (21 + x 2 + x 3 + x 6)
  e126 : P 1 + P 2 + P 3 + P 6 + P 7 + P 9 + P 14 + P 18 + P 21 + P 42 + P 63 + P 126 = 126 * (21 + x 3)
  e189 : P 1 + P 3 + P 7 + P 9 + P 21 + P 27 + P 63 + P 189 = 189 * (21 + x 2)
  e378 : P 1 + P 2 + P 3 + P 6 + P 7 + P 9 + P 14 + P 18 + P 21 + P 27 + P 42 + P 54 + P 63 + P 126 + P 189 + P 378 = 378 * (21)
  class_two : 21 + x 2 ≤ 21
  class_three : 21 + x 3 + x 9 + x 27 ≤ 63
  class_seven : 21 + x 7 ≤ 147
  seven_2 : (a 2 ∨ a 14) → 245 ≤ 21 + x 3 + x 7 + x 9 + x 21 + x 27 + x 63 + x 189
  seven_3 : (a 3 ∨ a 21) → 147 ≤ 21 + x 2 + x 3 + x 6 + x 7 + x 9 + x 14 + x 18 + x 21 + x 42 + x 63 + x 126
  seven_6 : (a 2 ∨ a 14) → (a 3 ∨ a 21) → (a 6 ∨ a 42) → 147 ≤ 21 + x 3 + x 7 + x 9 + x 21 + x 63
  seven_9 : (a 3 ∨ a 21) → (a 9 ∨ a 63) → 147 ≤ 21 + x 2 + x 3 + x 6 + x 7 + x 14 + x 21 + x 42
  seven_18 : (a 2 ∨ a 14) → (a 3 ∨ a 21) → (a 6 ∨ a 42) → (a 9 ∨ a 63) → (a 18 ∨ a 126) → 147 ≤ 21 + x 3 + x 7 + x 21
  seven_27 : (a 3 ∨ a 21) → (a 9 ∨ a 63) → (a 27 ∨ a 189) → 147 ≤ 21 + x 2 + x 7 + x 14
  seven_54 : (a 2 ∨ a 14) → (a 3 ∨ a 21) → (a 6 ∨ a 42) → (a 9 ∨ a 63) → (a 18 ∨ a 126) → (a 27 ∨ a 189) → (a 54 ∨ a 378) → 147 ≤ 21 + x 7

theorem Counts.total (h : Counts x P a b) (hP : P 1 = 441) :
    x 2 + x 3 + x 6 + x 7 + x 9 + x 14 + x 18 + x 21 + x 27 + x 42 + x 54 + x 63 + x 126 + x 189 + x 378 = 420 := by
  have e1 := h.e1; linarith only [e1, hP]

theorem Counts.forms (h : Counts x P a b) :
    (P 2 = 21 - x 2 + x 3 - x 6 + x 7 + x 9 - x 14 - x 18 + x 21 + x 27 - x 42 - x 54 + x 63 - x 126 + x 189 - x 378) ∧
    (P 3 = 42 + 2 * x 2 + 2 * x 3 + 2 * x 6 + 2 * x 7 + 2 * x 9 + 2 * x 14 + 2 * x 18 + 2 * x 21 - x 27 + 2 * x 42 - x 54 + 2 * x 63 + 2 * x 126 - x 189 - x 378) ∧
    (P 6 = 42 - 2 * x 2 + 2 * x 3 - 2 * x 6 + 2 * x 7 + 2 * x 9 - 2 * x 14 - 2 * x 18 + 2 * x 21 - x 27 - 2 * x 42 + x 54 + 2 * x 63 - 2 * x 126 - x 189 + x 378) ∧
    (P 7 = 126 + 6 * x 2 + 6 * x 3 + 6 * x 6 - x 7 + 6 * x 9 - x 14 + 6 * x 18 - x 21 + 6 * x 27 - x 42 + 6 * x 54 - x 63 - x 126 - x 189 - x 378) ∧
    (P 9 = 126 + 6 * x 2 + 6 * x 3 + 6 * x 6 + 6 * x 7 - 3 * x 9 + 6 * x 14 - 3 * x 18 + 6 * x 21 + 6 * x 42 - 3 * x 63 - 3 * x 126) ∧
    (P 14 = 126 - 6 * x 2 + 6 * x 3 - 6 * x 6 - x 7 + 6 * x 9 + x 14 - 6 * x 18 - x 21 + 6 * x 27 + x 42 - 6 * x 54 - x 63 + x 126 - x 189 + x 378) ∧
    (P 18 = 126 - 6 * x 2 + 6 * x 3 - 6 * x 6 + 6 * x 7 - 3 * x 9 - 6 * x 14 + 3 * x 18 + 6 * x 21 - 6 * x 42 - 3 * x 63 + 3 * x 126) ∧
    (P 21 = 252 + 12 * x 2 + 12 * x 3 + 12 * x 6 - 2 * x 7 + 12 * x 9 - 2 * x 14 + 12 * x 18 - 2 * x 21 - 6 * x 27 - 2 * x 42 - 6 * x 54 - 2 * x 63 - 2 * x 126 + x 189 + x 378) ∧
    (P 27 = 378 + 18 * x 2 - 9 * x 3 - 9 * x 6 + 18 * x 7 + 18 * x 14 - 9 * x 21 - 9 * x 42) ∧
    (P 42 = 252 - 12 * x 2 + 12 * x 3 - 12 * x 6 - 2 * x 7 + 12 * x 9 + 2 * x 14 - 12 * x 18 - 2 * x 21 - 6 * x 27 + 2 * x 42 + 6 * x 54 - 2 * x 63 + 2 * x 126 + x 189 - x 378) ∧
    (P 54 = 378 - 18 * x 2 - 9 * x 3 + 9 * x 6 + 18 * x 7 - 18 * x 14 - 9 * x 21 + 9 * x 42) ∧
    (P 63 = 756 + 36 * x 2 + 36 * x 3 + 36 * x 6 - 6 * x 7 - 18 * x 9 - 6 * x 14 - 18 * x 18 - 6 * x 21 - 6 * x 42 + 3 * x 63 + 3 * x 126) ∧
    (P 126 = 756 - 36 * x 2 + 36 * x 3 - 36 * x 6 - 6 * x 7 - 18 * x 9 + 6 * x 14 + 18 * x 18 - 6 * x 21 + 6 * x 42 + 3 * x 63 - 3 * x 126) ∧
    (P 189 = 2268 + 108 * x 2 - 54 * x 3 - 54 * x 6 - 18 * x 7 - 18 * x 14 + 9 * x 21 + 9 * x 42) ∧
    (P 378 = 2268 - 108 * x 2 - 54 * x 3 + 54 * x 6 - 18 * x 7 + 18 * x 14 + 9 * x 21 - 9 * x 42) := by
  obtain ⟨-, -, -, -, -, -, -, -, e1, e2, e3, e6, e7, e9, e14, e18, e21, e27, e42, e54, e63, e126, e189, e378, -⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -e1 + e2
  · linear_combination -e1 + e3
  · linear_combination e1 - e2 - e3 + e6
  · linear_combination -e1 + e7
  · linear_combination -e3 + e9
  · linear_combination e1 - e2 - e7 + e14
  · linear_combination e3 - e6 - e9 + e18
  · linear_combination e1 - e3 - e7 + e21
  · linear_combination -e9 + e27
  · linear_combination -e1 + e2 + e3 - e6 + e7 - e14 - e21 + e42
  · linear_combination e9 - e18 - e27 + e54
  · linear_combination e3 - e9 - e21 + e63
  · linear_combination -e3 + e6 + e9 - e18 + e21 - e42 - e63 + e126
  · linear_combination e9 - e27 - e63 + e189
  · linear_combination -e9 + e18 + e27 - e54 + e63 - e126 - e189 + e378

set_option maxHeartbeats 600000 in
theorem Counts.false (hA : Counts x P a b) (hB : Counts y Q b a) (hP : P 1 = 441) (hQ : Q 1 = 441)
    (hC0 : 1 ≤ x 3 + x 9 + x 2 + x 6 + x 18) (hC1 : 1 ≤ x 3 + x 27 + x 2 + x 6 + x 54) (hC2 : 1 ≤ x 9 + x 27 + x 2 + x 18 + x 54) : False := by
  obtain ⟨gA2, gA3, gA6, gA7, gA9, gA14, gA18, gA21, gA27, gA42, gA54, gA63, gA126, gA189, gA378⟩ := hA.forms
  obtain ⟨gB2, gB3, gB6, gB7, gB9, gB14, gB18, gB21, gB27, gB42, gB54, gB63, gB126, gB189, gB378⟩ := hB.forms
  have hTA := hA.total hP
  have fA2 := hA.class_two
  have fA3 := hA.class_three
  have fA7 := hA.class_seven
  have rA2_fn := hA.seven_2
  have rA3_fn := hA.seven_3
  have rA6_fn := hA.seven_6
  have rA9_fn := hA.seven_9
  have rA18_fn := hA.seven_18
  have rA27_fn := hA.seven_27
  have rA54_fn := hA.seven_54
  have nA2 := hA.nonneg 2
  have pA2 := (gA2 ▸ hA.power_nonneg 2 :)
  have qA2_fn := fun k => gA2.symm.trans (hA.power_eq_zero 2 k)
  have mA2_fn := fun k => by
    have h1 := hA.power_ge_totient 2 (by norm_num) k
    rw [gA2, show Nat.totient 2 = 1 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zA2_fn := hA.eq_zero 2 (by norm_num) (by norm_num)
  have nA3 := hA.nonneg 3
  have pA3 := (gA3 ▸ hA.power_nonneg 3 :)
  have qA3_fn := fun k => gA3.symm.trans (hA.power_eq_zero 3 k)
  have mA3_fn := fun k => by
    have h1 := hA.power_ge_totient 3 (by norm_num) k
    rw [gA3, show Nat.totient 3 = 2 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zA3_fn := hA.eq_zero 3 (by norm_num) (by norm_num)
  have nA6 := hA.nonneg 6
  have pA6 := (gA6 ▸ hA.power_nonneg 6 :)
  have qA6_fn := fun k => gA6.symm.trans (hA.power_eq_zero 6 k)
  have mA6_fn := fun k => by
    have h1 := hA.power_ge_totient 6 (by norm_num) k
    rw [gA6, show Nat.totient 6 = 2 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zA6_fn := hA.eq_zero 6 (by norm_num) (by norm_num)
  have nA7 := hA.nonneg 7
  have pA7 := (gA7 ▸ hA.power_nonneg 7 :)
  have qA7_fn := fun k => gA7.symm.trans (hA.power_eq_zero 7 k)
  have mA7_fn := fun k => by
    have h1 := hA.power_ge_totient 7 (by norm_num) k
    rw [gA7, show Nat.totient 7 = 6 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zA7_fn := hA.eq_zero 7 (by norm_num) (by norm_num)
  have nA9 := hA.nonneg 9
  have pA9 := (gA9 ▸ hA.power_nonneg 9 :)
  have qA9_fn := fun k => gA9.symm.trans (hA.power_eq_zero 9 k)
  have mA9_fn := fun k => by
    have h1 := hA.power_ge_totient 9 (by norm_num) k
    rw [gA9, show Nat.totient 9 = 6 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zA9_fn := hA.eq_zero 9 (by norm_num) (by norm_num)
  have nA14 := hA.nonneg 14
  have pA14 := (gA14 ▸ hA.power_nonneg 14 :)
  have qA14_fn := fun k => gA14.symm.trans (hA.power_eq_zero 14 k)
  have mA14_fn := fun k => by
    have h1 := hA.power_ge_totient 14 (by norm_num) k
    rw [gA14, show Nat.totient 14 = 6 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zA14_fn := hA.eq_zero 14 (by norm_num) (by norm_num)
  have nA18 := hA.nonneg 18
  have pA18 := (gA18 ▸ hA.power_nonneg 18 :)
  have qA18_fn := fun k => gA18.symm.trans (hA.power_eq_zero 18 k)
  have mA18_fn := fun k => by
    have h1 := hA.power_ge_totient 18 (by norm_num) k
    rw [gA18, show Nat.totient 18 = 6 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zA18_fn := hA.eq_zero 18 (by norm_num) (by norm_num)
  have nA21 := hA.nonneg 21
  have pA21 := (gA21 ▸ hA.power_nonneg 21 :)
  have qA21_fn := fun k => gA21.symm.trans (hA.power_eq_zero 21 k)
  have mA21_fn := fun k => by
    have h1 := hA.power_ge_totient 21 (by norm_num) k
    rw [gA21, show Nat.totient 21 = 12 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zA21_fn := hA.eq_zero 21 (by norm_num) (by norm_num)
  have nA27 := hA.nonneg 27
  have pA27 := (gA27 ▸ hA.power_nonneg 27 :)
  have qA27_fn := fun k => gA27.symm.trans (hA.power_eq_zero 27 k)
  have mA27_fn := fun k => by
    have h1 := hA.power_ge_totient 27 (by norm_num) k
    rw [gA27, show Nat.totient 27 = 18 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zA27_fn := hA.eq_zero 27 (by norm_num) (by norm_num)
  have nA42 := hA.nonneg 42
  have pA42 := (gA42 ▸ hA.power_nonneg 42 :)
  have qA42_fn := fun k => gA42.symm.trans (hA.power_eq_zero 42 k)
  have mA42_fn := fun k => by
    have h1 := hA.power_ge_totient 42 (by norm_num) k
    rw [gA42, show Nat.totient 42 = 12 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zA42_fn := hA.eq_zero 42 (by norm_num) (by norm_num)
  have nA54 := hA.nonneg 54
  have pA54 := (gA54 ▸ hA.power_nonneg 54 :)
  have qA54_fn := fun k => gA54.symm.trans (hA.power_eq_zero 54 k)
  have mA54_fn := fun k => by
    have h1 := hA.power_ge_totient 54 (by norm_num) k
    rw [gA54, show Nat.totient 54 = 18 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zA54_fn := hA.eq_zero 54 (by norm_num) (by norm_num)
  have nA63 := hA.nonneg 63
  have pA63 := (gA63 ▸ hA.power_nonneg 63 :)
  have qA63_fn := fun k => gA63.symm.trans (hA.power_eq_zero 63 k)
  have mA63_fn := fun k => by
    have h1 := hA.power_ge_totient 63 (by norm_num) k
    rw [gA63, show Nat.totient 63 = 36 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zA63_fn := hA.eq_zero 63 (by norm_num) (by norm_num)
  have nA126 := hA.nonneg 126
  have pA126 := (gA126 ▸ hA.power_nonneg 126 :)
  have qA126_fn := fun k => gA126.symm.trans (hA.power_eq_zero 126 k)
  have mA126_fn := fun k => by
    have h1 := hA.power_ge_totient 126 (by norm_num) k
    rw [gA126, show Nat.totient 126 = 36 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zA126_fn := hA.eq_zero 126 (by norm_num) (by norm_num)
  have nA189 := hA.nonneg 189
  have pA189 := (gA189 ▸ hA.power_nonneg 189 :)
  have qA189_fn := fun k => gA189.symm.trans (hA.power_eq_zero 189 k)
  have mA189_fn := fun k => by
    have h1 := hA.power_ge_totient 189 (by norm_num) k
    rw [gA189, show Nat.totient 189 = 108 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zA189_fn := hA.eq_zero 189 (by norm_num) (by norm_num)
  have nA378 := hA.nonneg 378
  have pA378 := (gA378 ▸ hA.power_nonneg 378 :)
  have qA378_fn := fun k => gA378.symm.trans (hA.power_eq_zero 378 k)
  have mA378_fn := fun k => by
    have h1 := hA.power_ge_totient 378 (by norm_num) k
    rw [gA378, show Nat.totient 378 = 108 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zA378_fn := hA.eq_zero 378 (by norm_num) (by norm_num)
  have hTB := hB.total hQ
  have fB2 := hB.class_two
  have fB3 := hB.class_three
  have fB7 := hB.class_seven
  have rB2_fn := hB.seven_2
  have rB3_fn := hB.seven_3
  have rB6_fn := hB.seven_6
  have rB9_fn := hB.seven_9
  have rB18_fn := hB.seven_18
  have rB27_fn := hB.seven_27
  have rB54_fn := hB.seven_54
  have nB2 := hB.nonneg 2
  have pB2 := (gB2 ▸ hB.power_nonneg 2 :)
  have qB2_fn := fun k => gB2.symm.trans (hB.power_eq_zero 2 k)
  have mB2_fn := fun k => by
    have h1 := hB.power_ge_totient 2 (by norm_num) k
    rw [gB2, show Nat.totient 2 = 1 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zB2_fn := hB.eq_zero 2 (by norm_num) (by norm_num)
  have nB3 := hB.nonneg 3
  have pB3 := (gB3 ▸ hB.power_nonneg 3 :)
  have qB3_fn := fun k => gB3.symm.trans (hB.power_eq_zero 3 k)
  have mB3_fn := fun k => by
    have h1 := hB.power_ge_totient 3 (by norm_num) k
    rw [gB3, show Nat.totient 3 = 2 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zB3_fn := hB.eq_zero 3 (by norm_num) (by norm_num)
  have nB6 := hB.nonneg 6
  have pB6 := (gB6 ▸ hB.power_nonneg 6 :)
  have qB6_fn := fun k => gB6.symm.trans (hB.power_eq_zero 6 k)
  have mB6_fn := fun k => by
    have h1 := hB.power_ge_totient 6 (by norm_num) k
    rw [gB6, show Nat.totient 6 = 2 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zB6_fn := hB.eq_zero 6 (by norm_num) (by norm_num)
  have nB7 := hB.nonneg 7
  have pB7 := (gB7 ▸ hB.power_nonneg 7 :)
  have qB7_fn := fun k => gB7.symm.trans (hB.power_eq_zero 7 k)
  have mB7_fn := fun k => by
    have h1 := hB.power_ge_totient 7 (by norm_num) k
    rw [gB7, show Nat.totient 7 = 6 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zB7_fn := hB.eq_zero 7 (by norm_num) (by norm_num)
  have nB9 := hB.nonneg 9
  have pB9 := (gB9 ▸ hB.power_nonneg 9 :)
  have qB9_fn := fun k => gB9.symm.trans (hB.power_eq_zero 9 k)
  have mB9_fn := fun k => by
    have h1 := hB.power_ge_totient 9 (by norm_num) k
    rw [gB9, show Nat.totient 9 = 6 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zB9_fn := hB.eq_zero 9 (by norm_num) (by norm_num)
  have nB14 := hB.nonneg 14
  have pB14 := (gB14 ▸ hB.power_nonneg 14 :)
  have qB14_fn := fun k => gB14.symm.trans (hB.power_eq_zero 14 k)
  have mB14_fn := fun k => by
    have h1 := hB.power_ge_totient 14 (by norm_num) k
    rw [gB14, show Nat.totient 14 = 6 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zB14_fn := hB.eq_zero 14 (by norm_num) (by norm_num)
  have nB18 := hB.nonneg 18
  have pB18 := (gB18 ▸ hB.power_nonneg 18 :)
  have qB18_fn := fun k => gB18.symm.trans (hB.power_eq_zero 18 k)
  have mB18_fn := fun k => by
    have h1 := hB.power_ge_totient 18 (by norm_num) k
    rw [gB18, show Nat.totient 18 = 6 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zB18_fn := hB.eq_zero 18 (by norm_num) (by norm_num)
  have nB21 := hB.nonneg 21
  have pB21 := (gB21 ▸ hB.power_nonneg 21 :)
  have qB21_fn := fun k => gB21.symm.trans (hB.power_eq_zero 21 k)
  have mB21_fn := fun k => by
    have h1 := hB.power_ge_totient 21 (by norm_num) k
    rw [gB21, show Nat.totient 21 = 12 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zB21_fn := hB.eq_zero 21 (by norm_num) (by norm_num)
  have nB27 := hB.nonneg 27
  have pB27 := (gB27 ▸ hB.power_nonneg 27 :)
  have qB27_fn := fun k => gB27.symm.trans (hB.power_eq_zero 27 k)
  have mB27_fn := fun k => by
    have h1 := hB.power_ge_totient 27 (by norm_num) k
    rw [gB27, show Nat.totient 27 = 18 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zB27_fn := hB.eq_zero 27 (by norm_num) (by norm_num)
  have nB42 := hB.nonneg 42
  have pB42 := (gB42 ▸ hB.power_nonneg 42 :)
  have qB42_fn := fun k => gB42.symm.trans (hB.power_eq_zero 42 k)
  have mB42_fn := fun k => by
    have h1 := hB.power_ge_totient 42 (by norm_num) k
    rw [gB42, show Nat.totient 42 = 12 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zB42_fn := hB.eq_zero 42 (by norm_num) (by norm_num)
  have nB54 := hB.nonneg 54
  have pB54 := (gB54 ▸ hB.power_nonneg 54 :)
  have qB54_fn := fun k => gB54.symm.trans (hB.power_eq_zero 54 k)
  have mB54_fn := fun k => by
    have h1 := hB.power_ge_totient 54 (by norm_num) k
    rw [gB54, show Nat.totient 54 = 18 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zB54_fn := hB.eq_zero 54 (by norm_num) (by norm_num)
  have nB63 := hB.nonneg 63
  have pB63 := (gB63 ▸ hB.power_nonneg 63 :)
  have qB63_fn := fun k => gB63.symm.trans (hB.power_eq_zero 63 k)
  have mB63_fn := fun k => by
    have h1 := hB.power_ge_totient 63 (by norm_num) k
    rw [gB63, show Nat.totient 63 = 36 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zB63_fn := hB.eq_zero 63 (by norm_num) (by norm_num)
  have nB126 := hB.nonneg 126
  have pB126 := (gB126 ▸ hB.power_nonneg 126 :)
  have qB126_fn := fun k => gB126.symm.trans (hB.power_eq_zero 126 k)
  have mB126_fn := fun k => by
    have h1 := hB.power_ge_totient 126 (by norm_num) k
    rw [gB126, show Nat.totient 126 = 36 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zB126_fn := hB.eq_zero 126 (by norm_num) (by norm_num)
  have nB189 := hB.nonneg 189
  have pB189 := (gB189 ▸ hB.power_nonneg 189 :)
  have qB189_fn := fun k => gB189.symm.trans (hB.power_eq_zero 189 k)
  have mB189_fn := fun k => by
    have h1 := hB.power_ge_totient 189 (by norm_num) k
    rw [gB189, show Nat.totient 189 = 108 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zB189_fn := hB.eq_zero 189 (by norm_num) (by norm_num)
  have nB378 := hB.nonneg 378
  have pB378 := (gB378 ▸ hB.power_nonneg 378 :)
  have qB378_fn := fun k => gB378.symm.trans (hB.power_eq_zero 378 k)
  have mB378_fn := fun k => by
    have h1 := hB.power_ge_totient 378 (by norm_num) k
    rw [gB378, show Nat.totient 378 = 108 by decide +kernel] at h1
    push_cast at h1
    exact h1
  have zB378_fn := hB.eq_zero 378 (by norm_num) (by norm_num)
  have mA2 := mA2_fn hA.not_two
  have mB2 := mB2_fn hB.not_two
  have zB2 := zB2_fn hA.not_two
  have zA2 := zA2_fn hB.not_two
  by_cases cA3 : a 3
  · have qA3 := qA3_fn cA3
    have hnot_A9 := hA.level 1 (by decide) 2 (by decide) (by decide) cA3
    have mA9 := mA9_fn hnot_A9
    have zB9 := zB9_fn hnot_A9
    have hnot_A27 := hA.level 1 (by decide) 3 (by decide) (by decide) cA3
    have mA27 := mA27_fn hnot_A27
    have zB27 := zB27_fn hnot_A27
    by_cases cB189 : b 189
    · have qB189 := qB189_fn cB189
      rcases hA.zero_or_two 189 (by norm_num) (by norm_num) with zA189 | uA189
      ·
        linarith only [hTA, mA2, qA3, pA21, pA42, zA189, fA3, nA2, nA6, nA14, nA18, nA42, nA126]
      · have oB189 : b 189 := by
          by_contra hc
          have hz := zA189_fn hc
          linarith only [uA189, hz]
        have qB189 := qB189_fn oB189
        rcases hB.zero_or_two 3 (by norm_num) (by norm_num) with zB3 | uB3
        ·
          linarith only [hTB, mB2, zB3, pB7, zB9, pB14, zB27]
        · have oA3 : a 3 := by
            by_contra hc
            have hz := zB3_fn hc
            linarith only [uB3, hz]
          have qA3 := qA3_fn oA3
          have hnot_A9 := hA.level 1 (by decide) 2 (by decide) (by decide) oA3
          have mA9 := mA9_fn hnot_A9
          have zB9 := zB9_fn hnot_A9
          have hnot_A27 := hA.level 1 (by decide) 3 (by decide) (by decide) oA3
          have mA27 := mA27_fn hnot_A27
          have zB27 := zB27_fn hnot_A27
          rcases hB.zero_or_two 63 (by norm_num) (by norm_num) with zB63 | uB63
          ·
            by_cases cB9 : b 9
            · have qB9 := qB9_fn cB9
              have hnot_B3 := hB.level 2 (by decide) 1 (by decide) (by decide) cB9
              have mB3 := mB3_fn hnot_B3
              have zA3 := zA3_fn hnot_B3
              have hnot_B27 := hB.level 2 (by decide) 3 (by decide) (by decide) cB9
              have mB27 := mB27_fn hnot_B27
              have zA27 := zA27_fn hnot_B27
              linarith only [mB2, pB6, qB9, zB9, zB63, qB189, nB2, nB6, nB7, nB14, nB21, nB42]
            · have mB9 := mB9_fn cB9
              have zA9 := zA9_fn cB9
              by_cases cA7 : a 7
              · have qA7 := qA7_fn cA7
                rcases hB.zero_or_two 7 (by norm_num) (by norm_num) with zB7 | uB7
                ·
                  linarith only [hTB, mB2, pB3, pB6, zB7, zB9, pB27, pB54, zB63]
                · have oA7 : a 7 := by
                    by_contra hc
                    have hz := zB7_fn hc
                    linarith only [uB7, hz]
                  have qA7 := qA7_fn oA7
                  rcases hB.zero_or_two 21 (by norm_num) (by norm_num) with zB21 | uB21
                  ·
                    by_cases cA189 : a 189
                    · have qA189 := qA189_fn cA189
                      rcases hB.zero_or_two 189 (by norm_num) (by norm_num) with zB189 | uB189
                      ·
                        linarith only [hTB, mB2, zB9, zB21, zB27, zB63, qB189, zB189, pB378, fB7]
                      · have oA189 : a 189 := by
                          by_contra hc
                          have hz := zB189_fn hc
                          linarith only [uB189, hz]
                        have qA189 := qA189_fn oA189
                        by_cases cA378 : a 378
                        · have qA378 := qA378_fn cA378
                          rcases hB.zero_or_two 378 (by norm_num) (by norm_num) with zB378 | uB378
                          ·
                            linarith only [hTB, pB6, pB7, zB9, pB14, pB21, zB21, zB27, zB63, qB189, pB378, zB378, nB2, nB6, nB18]
                          · have oA378 : a 378 := by
                              by_contra hc
                              have hz := zB378_fn hc
                              linarith only [uB378, hz]
                            have qA378 := qA378_fn oA378
                            by_cases cB54 : b 54
                            · have qB54 := qB54_fn cB54
                              linarith only [hTB, mB2, zB2, pB3, pB6, pB7, zB9, pB14, zB21, zB27, qB54, zB63, qB189, nB6]
                            · have mB54 := mB54_fn cB54
                              have zA54 := zA54_fn cB54
                              by_cases cB126 : b 126
                              · have qB126 := qB126_fn cB126
                                linarith only [hTB, mB2, zB2, pB3, pB6, pB7, zB9, pB14, zB21, zB27, zB63, qB126, qB189, nB14, nB18, nB42]
                              · have mB126 := mB126_fn cB126
                                have zA126 := zA126_fn cB126
                                rcases hB.zero_or_two 54 (by norm_num) (by norm_num) with zB54 | uB54
                                ·
                                  by_cases cB21 : b 21
                                  · have qB21 := qB21_fn cB21
                                    linarith only [hTB, mB2, pB6, pB7, zB9, qB21, zB21, zB27, zB54, zB63, qB189, pB378, fB7]
                                  · have mB21 := mB21_fn cB21
                                    have zA21 := zA21_fn cB21
                                    by_cases cA54 : a 54
                                    · have qA54 := qA54_fn cA54
                                      linarith only [hTA, zA2, qA7, qA54, qA378, hC2, nA6]
                                    · have mA54 := mA54_fn cA54
                                      have zB54 := zB54_fn cA54
                                      by_cases cA126 : a 126
                                      · have qA126 := qA126_fn cA126
                                        linarith only [hTA, zA2, qA3, zA9, qA126, qA189, qA378, hC0, nA14, nA21, nA42, nA63, nA126]
                                      · have mA126 := mA126_fn cA126
                                        have zB126 := zB126_fn cA126
                                        by_cases cA63 : a 63
                                        · have qA63 := qA63_fn cA63
                                          linarith only [hTA, qA3, qA63, mA126, qA189, qA378, nA2, nA6, nA9, nA21, nA42, nA63, nA126]
                                        · have mA63 := mA63_fn cA63
                                          have zB63 := zB63_fn cA63
                                          by_cases cA21 : a 21
                                          · have qA21 := qA21_fn cA21
                                            linarith only [hTA, qA3, qA7, qA21, mA63, qA189, nA2, nA9, nA18, nA21, nA42]
                                          · have mA21 := mA21_fn cA21
                                            have zB21 := zB21_fn cA21
                                            by_cases cB3 : b 3
                                            · have qB3 := qB3_fn cB3
                                              have hnot_B9 := hB.level 1 (by decide) 2 (by decide) (by decide) cB3
                                              have mB9 := mB9_fn hnot_B9
                                              have zA9 := zA9_fn hnot_B9
                                              have hnot_B27 := hB.level 1 (by decide) 3 (by decide) (by decide) cB3
                                              have mB27 := mB27_fn hnot_B27
                                              have zA27 := zA27_fn hnot_B27
                                              rcases hA.zero_or_two 18 (by norm_num) (by norm_num) with zA18 | uA18
                                              ·
                                                linarith only [zA2, zA9, zA18, zA27, zA54, hC2]
                                              · have oB18 : b 18 := by
                                                  by_contra hc
                                                  have hz := zA18_fn hc
                                                  linarith only [uA18, hz]
                                                have qB18 := qB18_fn oB18
                                                linarith only [mB2, pB6, zB9, qB18, zB63, nB18, nB126]
                                            · have mB3 := mB3_fn cB3
                                              have zA3 := zA3_fn cB3
                                              linarith only [hTA, zA2, qA3, zA3, mA63, qA189, qA378, nA9, nA14, nA18, nA21, nA42]
                                · have oA54 : a 54 := by
                                    by_contra hc
                                    have hz := zB54_fn hc
                                    linarith only [uB54, hz]
                                  have qA54 := qA54_fn oA54
                                  linarith only [hTA, zA2, qA7, qA54, qA378, hC2, nA6]
                        · have mA378 := mA378_fn cA378
                          have zB378 := zB378_fn cA378
                          linarith only [hTB, pB6, pB7, zB9, pB14, pB21, zB21, zB27, zB63, qB189, pB378, zB378, nB2, nB6, nB18]
                    · have mA189 := mA189_fn cA189
                      have zB189 := zB189_fn cA189
                      linarith only [hTB, mB2, zB9, zB21, zB27, zB63, qB189, zB189, pB378, fB7]
                  · have oA21 : a 21 := by
                      by_contra hc
                      have hz := zB21_fn hc
                      linarith only [uB21, hz]
                    have qA21 := qA21_fn oA21
                    linarith only [hTA, qA3, qA7, qA21, hC0]
              · have mA7 := mA7_fn cA7
                have zB7 := zB7_fn cA7
                linarith only [hTB, mB2, pB3, pB6, zB7, zB9, pB27, pB54, zB63]
          · have oA63 : a 63 := by
              by_contra hc
              have hz := zB63_fn hc
              linarith only [uB63, hz]
            have qA63 := qA63_fn oA63
            have rA9 := rA9_fn (Or.inl oA3) (Or.inr oA63)
            linarith only [hTA, qA3, qA63, rA9, hC0, nA63, nA126]
    · have mB189 := mB189_fn cB189
      have zA189 := zA189_fn cB189
      linarith only [hTA, mA2, qA3, pA21, pA42, zA189, fA3, nA2, nA6, nA14, nA18, nA42, nA126]
  · have mA3 := mA3_fn cA3
    have zB3 := zB3_fn cA3
    by_cases cA6 : a 6
    · have qA6 := qA6_fn cA6
      by_cases cA7 : a 7
      · have qA7 := qA7_fn cA7
        by_cases cB189 : b 189
        · have qB189 := qB189_fn cB189
          rcases hA.zero_or_two 27 (by norm_num) (by norm_num) with zA27 | uA27
          ·
            by_cases cB27 : b 27
            · have qB27 := qB27_fn cB27
              have hnot_B3 := hB.level 3 (by decide) 1 (by decide) (by decide) cB27
              have mB3 := mB3_fn hnot_B3
              have zA3 := zA3_fn hnot_B3
              have hnot_B9 := hB.level 3 (by decide) 2 (by decide) (by decide) cB27
              have mB9 := mB9_fn hnot_B9
              have zA9 := zA9_fn hnot_B9
              linarith only [hTA, mA2, zA3, qA7, zA9, pA14, zA27]
            · have mB27 := mB27_fn cB27
              have zA27 := zA27_fn cB27
              rcases hB.zero_or_two 7 (by norm_num) (by norm_num) with zB7 | uB7
              ·
                linarith only [mB2, zB3, pB6, zB7, pB14, pB18, pB42, pB54, pB126, qB189, nB2, nB42]
              · have oA7 : a 7 := by
                  by_contra hc
                  have hz := zB7_fn hc
                  linarith only [uB7, hz]
                have qA7 := qA7_fn oA7
                rcases hA.zero_or_two 189 (by norm_num) (by norm_num) with zA189 | uA189
                ·
                  linarith only [mA2, qA6, zA27, zA189, nA54, nA378]
                · have oB189 : b 189 := by
                    by_contra hc
                    have hz := zA189_fn hc
                    linarith only [uA189, hz]
                  have qB189 := qB189_fn oB189
                  rcases hB.zero_or_two 42 (by norm_num) (by norm_num) with zB42 | uB42
                  ·
                    by_cases cA42 : a 42
                    · have qA42 := qA42_fn cA42
                      linarith only [mA2, qA6, pA14, zA27, qA42, nA54]
                    · have mA42 := mA42_fn cA42
                      have zB42 := zB42_fn cA42
                      by_cases cA9 : a 9
                      · have qA9 := qA9_fn cA9
                        have hnot_A3 := hA.level 2 (by decide) 1 (by decide) (by decide) cA9
                        have mA3 := mA3_fn hnot_A3
                        have zB3 := zB3_fn hnot_A3
                        have hnot_A27 := hA.level 2 (by decide) 3 (by decide) (by decide) cA9
                        have mA27 := mA27_fn hnot_A27
                        have zB27 := zB27_fn hnot_A27
                        rcases hB.zero_or_two 9 (by norm_num) (by norm_num) with zB9 | uB9
                        ·
                          linarith only [hTB, mB2, zB3, pB7, zB9, pB14, zB27]
                        · have oA9 : a 9 := by
                            by_contra hc
                            have hz := zB9_fn hc
                            linarith only [uB9, hz]
                          have qA9 := qA9_fn oA9
                          have hnot_A3 := hA.level 2 (by decide) 1 (by decide) (by decide) oA9
                          have mA3 := mA3_fn hnot_A3
                          have zB3 := zB3_fn hnot_A3
                          have hnot_A27 := hA.level 2 (by decide) 3 (by decide) (by decide) oA9
                          have mA27 := mA27_fn hnot_A27
                          have zB27 := zB27_fn hnot_A27
                          rcases hB.zero_or_two 63 (by norm_num) (by norm_num) with zB63 | uB63
                          ·
                            by_cases cB9 : b 9
                            · have qB9 := qB9_fn cB9
                              have hnot_B3 := hB.level 2 (by decide) 1 (by decide) (by decide) cB9
                              have mB3 := mB3_fn hnot_B3
                              have zA3 := zA3_fn hnot_B3
                              have hnot_B27 := hB.level 2 (by decide) 3 (by decide) (by decide) cB9
                              have mB27 := mB27_fn hnot_B27
                              have zA27 := zA27_fn hnot_B27
                              linarith only [mB2, pB6, qB9, zB63, qB189, fB3, nB2, nB14, nB21, nB27, nB42]
                            · have mB9 := mB9_fn cB9
                              have zA9 := zA9_fn cB9
                              by_cases cB63 : b 63
                              · have qB63 := qB63_fn cB63
                                rcases hA.zero_or_two 3 (by norm_num) (by norm_num) with zA3 | uA3
                                ·
                                  linarith only [hTA, mA2, zA3, qA7, zA9, pA14, zA27]
                                · have oB3 : b 3 := by
                                    by_contra hc
                                    have hz := zA3_fn hc
                                    linarith only [uA3, hz]
                                  have qB3 := qB3_fn oB3
                                  have hnot_B9 := hB.level 1 (by decide) 2 (by decide) (by decide) oB3
                                  have mB9 := mB9_fn hnot_B9
                                  have zA9 := zA9_fn hnot_B9
                                  have hnot_B27 := hB.level 1 (by decide) 3 (by decide) (by decide) oB3
                                  have mB27 := mB27_fn hnot_B27
                                  have zA27 := zA27_fn hnot_B27
                                  linarith only [hTB, mB2, qB3, zB3, pB7, pB14, zB27, qB63, qB189, nB2, nB18, nB21, nB42, nB63, nB126]
                              · have mB63 := mB63_fn cB63
                                have zA63 := zA63_fn cB63
                                linarith only [hTA, mA2, mA3, qA6, qA9, zA9, zA63, nA2, nA6, nA14, nA42]
                          · have oA63 : a 63 := by
                              by_contra hc
                              have hz := zB63_fn hc
                              linarith only [uB63, hz]
                            have qA63 := qA63_fn oA63
                            linarith only [hTA, qA7, qA9, qA63, hC1, nA2, nA3, nA6]
                      · have mA9 := mA9_fn cA9
                        have zB9 := zB9_fn cA9
                        by_cases cA27 : a 27
                        · have qA27 := qA27_fn cA27
                          have hnot_A3 := hA.level 3 (by decide) 1 (by decide) (by decide) cA27
                          have mA3 := mA3_fn hnot_A3
                          have zB3 := zB3_fn hnot_A3
                          have hnot_A9 := hA.level 3 (by decide) 2 (by decide) (by decide) cA27
                          have mA9 := mA9_fn hnot_A9
                          have zB9 := zB9_fn hnot_A9
                          by_cases cA189 : a 189
                          · have qA189 := qA189_fn cA189
                            linarith only [hTA, qA7, qA27, qA189, hC2, nA2]
                          · have mA189 := mA189_fn cA189
                            have zB189 := zB189_fn cA189
                            linarith only [hTB, mB2, zB3, zB9, pB21, pB42, zB189, nB27]
                        · have mA27 := mA27_fn cA27
                          have zB27 := zB27_fn cA27
                          linarith only [hTB, mB2, zB3, pB7, zB9, pB14, zB27]
                  · have oA42 : a 42 := by
                      by_contra hc
                      have hz := zB42_fn hc
                      linarith only [uB42, hz]
                    have qA42 := qA42_fn oA42
                    linarith only [mA2, qA6, pA14, zA27, qA42, nA54]
          · have oB27 : b 27 := by
              by_contra hc
              have hz := zA27_fn hc
              linarith only [uA27, hz]
            have qB27 := qB27_fn oB27
            have hnot_B3 := hB.level 3 (by decide) 1 (by decide) (by decide) oB27
            have mB3 := mB3_fn hnot_B3
            have zA3 := zA3_fn hnot_B3
            have hnot_B9 := hB.level 3 (by decide) 2 (by decide) (by decide) oB27
            have mB9 := mB9_fn hnot_B9
            have zA9 := zA9_fn hnot_B9
            linarith only [mB2, zB3, pB6, pB14, pB18, qB27, pB42, pB126, qB189, nB2]
        · have mB189 := mB189_fn cB189
          have zA189 := zA189_fn cB189
          linarith only [mA2, qA6, qA7, pA21, zA189, nA54, nA378]
      · have mA7 := mA7_fn cA7
        have zB7 := zB7_fn cA7
        by_cases cB378 : b 378
        · have qB378 := qB378_fn cB378
          linarith only [mB2, zB2, zB3, pB6, zB7, pB18, qB378, nB6, nB14]
        · have mB378 := mB378_fn cB378
          have zA378 := zA378_fn cB378
          rcases hA.zero_or_two 189 (by norm_num) (by norm_num) with zA189 | uA189
          ·
            by_cases cB27 : b 27
            · have qB27 := qB27_fn cB27
              have hnot_B3 := hB.level 3 (by decide) 1 (by decide) (by decide) cB27
              have mB3 := mB3_fn hnot_B3
              have zA3 := zA3_fn hnot_B3
              have hnot_B9 := hB.level 3 (by decide) 2 (by decide) (by decide) cB27
              have mB9 := mB9_fn hnot_B9
              have zA9 := zA9_fn hnot_B9
              linarith only [hTA, zA3, qA6, mA7, zA9, pA14, pA21, pA42, zA189, zA378]
            · have mB27 := mB27_fn cB27
              have zA27 := zA27_fn cB27
              linarith only [mA2, qA6, zA27, zA189, nA54, nA378]
          · have oB189 : b 189 := by
              by_contra hc
              have hz := zA189_fn hc
              linarith only [uA189, hz]
            have qB189 := qB189_fn oB189
            linarith only [mB2, zB3, pB6, zB7, pB14, pB18, pB42, pB54, pB126, qB189, nB2, nB42]
    · have mA6 := mA6_fn cA6
      have zB6 := zB6_fn cA6
      by_cases cA7 : a 7
      · have qA7 := qA7_fn cA7
        by_cases cA9 : a 9
        · have qA9 := qA9_fn cA9
          have hnot_A3 := hA.level 2 (by decide) 1 (by decide) (by decide) cA9
          have mA3 := mA3_fn hnot_A3
          have zB3 := zB3_fn hnot_A3
          have hnot_A27 := hA.level 2 (by decide) 3 (by decide) (by decide) cA9
          have mA27 := mA27_fn hnot_A27
          have zB27 := zB27_fn hnot_A27
          rcases hB.zero_or_two 9 (by norm_num) (by norm_num) with zB9 | uB9
          ·
            linarith only [hTB, mB2, zB3, pB7, zB9, pB14, zB27]
          · have oA9 : a 9 := by
              by_contra hc
              have hz := zB9_fn hc
              linarith only [uB9, hz]
            have qA9 := qA9_fn oA9
            have hnot_A3 := hA.level 2 (by decide) 1 (by decide) (by decide) oA9
            have mA3 := mA3_fn hnot_A3
            have zB3 := zB3_fn hnot_A3
            have hnot_A27 := hA.level 2 (by decide) 3 (by decide) (by decide) oA9
            have mA27 := mA27_fn hnot_A27
            have zB27 := zB27_fn hnot_A27
            by_cases cA63 : a 63
            · have qA63 := qA63_fn cA63
              linarith only [hTA, qA7, qA9, qA63, hC1, nA2, nA3, nA6]
            · have mA63 := mA63_fn cA63
              have zB63 := zB63_fn cA63
              by_cases cA189 : a 189
              · have qA189 := qA189_fn cA189
                by_cases cB63 : b 63
                · have qB63 := qB63_fn cB63
                  rcases hA.zero_or_two 63 (by norm_num) (by norm_num) with zA63 | uA63
                  ·
                    linarith only [hTA, mA2, mA6, qA7, qA9, zA63, qA189, nA2, nA6, nA14, nA18, nA21, nA27, nA42, nA54]
                  · have oB63 : b 63 := by
                      by_contra hc
                      have hz := zA63_fn hc
                      linarith only [uA63, hz]
                    have qB63 := qB63_fn oB63
                    rcases hB.zero_or_two 189 (by norm_num) (by norm_num) with zB189 | uB189
                    ·
                      linarith only [hTB, mB2, zB2, zB3, zB6, pB7, pB21, zB27, qB63, zB63, pB126, zB189, nB14, nB42]
                    · have oA189 : a 189 := by
                        by_contra hc
                        have hz := zB189_fn hc
                        linarith only [uB189, hz]
                      have qA189 := qA189_fn oA189
                      by_cases cA378 : a 378
                      · have qA378 := qA378_fn cA378
                        by_cases cB3 : b 3
                        · have qB3 := qB3_fn cB3
                          have hnot_B9 := hB.level 1 (by decide) 2 (by decide) (by decide) cB3
                          have mB9 := mB9_fn hnot_B9
                          have zA9 := zA9_fn hnot_B9
                          have hnot_B27 := hB.level 1 (by decide) 3 (by decide) (by decide) cB3
                          have mB27 := mB27_fn hnot_B27
                          have zA27 := zA27_fn hnot_B27
                          have rB9 := rB9_fn (Or.inl cB3) (Or.inr oB63)
                          linarith only [hTB, mB2, zB2, qB3, zB3, zB6, pB7, pB14, zB27, qB63, rB9, nB18]
                        · have mB3 := mB3_fn cB3
                          have zA3 := zA3_fn cB3
                          linarith only [hTA, zA3, qA7, qA9, mA63, qA189, qA378, nA14, nA21, nA42, nA189, nA378]
                      · have mA378 := mA378_fn cA378
                        have zB378 := zB378_fn cA378
                        linarith only [hTB, zB3, pB6, pB7, pB14, pB21, zB27, qB63, zB63, pB126, zB378, nB2, nB6, nB18]
                · have mB63 := mB63_fn cB63
                  have zA63 := zA63_fn cB63
                  linarith only [hTA, mA2, mA6, qA7, qA9, zA63, qA189, nA2, nA6, nA14, nA18, nA21, nA27, nA42, nA54]
              · have mA189 := mA189_fn cA189
                have zB189 := zB189_fn cA189
                linarith only [hTB, mB2, zB3, pB21, zB27, pB42, pB63, zB63, pB126, zB189]
        · have mA9 := mA9_fn cA9
          have zB9 := zB9_fn cA9
          by_cases cA27 : a 27
          · have qA27 := qA27_fn cA27
            have hnot_A3 := hA.level 3 (by decide) 1 (by decide) (by decide) cA27
            have mA3 := mA3_fn hnot_A3
            have zB3 := zB3_fn hnot_A3
            have hnot_A9 := hA.level 3 (by decide) 2 (by decide) (by decide) cA27
            have mA9 := mA9_fn hnot_A9
            have zB9 := zB9_fn hnot_A9
            by_cases cA189 : a 189
            · have qA189 := qA189_fn cA189
              linarith only [hTA, qA7, qA27, qA189, hC2, nA2]
            · have mA189 := mA189_fn cA189
              have zB189 := zB189_fn cA189
              linarith only [hTB, mB2, zB3, zB9, pB21, pB42, zB189, nB27]
          · have mA27 := mA27_fn cA27
            have zB27 := zB27_fn cA27
            linarith only [hTB, mB2, zB3, pB7, zB9, pB14, zB27]
      · have mA7 := mA7_fn cA7
        have zB7 := zB7_fn cA7
        by_cases cB378 : b 378
        · have qB378 := qB378_fn cB378
          linarith only [mB2, zB2, zB3, pB6, zB7, pB18, qB378, nB6, nB14]
        · have mB378 := mB378_fn cB378
          have zA378 := zA378_fn cB378
          by_cases cB189 : b 189
          · have qB189 := qB189_fn cB189
            linarith only [mB2, zB3, pB6, zB6, zB7, pB18, pB54, qB189, nB2, nB42]
          · have mB189 := mB189_fn cB189
            have zA189 := zA189_fn cB189
            by_cases cB27 : b 27
            · have qB27 := qB27_fn cB27
              have hnot_B3 := hB.level 3 (by decide) 1 (by decide) (by decide) cB27
              have mB3 := mB3_fn hnot_B3
              have zA3 := zA3_fn hnot_B3
              have hnot_B9 := hB.level 3 (by decide) 2 (by decide) (by decide) cB27
              have mB9 := mB9_fn hnot_B9
              have zA9 := zA9_fn hnot_B9
              linarith only [hTA, zA3, mA6, mA7, zA9, pA14, pA21, pA42, zA189, zA378]
            · have mB27 := mB27_fn cB27
              have zA27 := zA27_fn cB27
              by_cases cA21 : a 21
              · have qA21 := qA21_fn cA21
                by_cases cB7 : b 7
                · have qB7 := qB7_fn cB7
                  rcases hB.zero_or_two 21 (by norm_num) (by norm_num) with zB21 | uB21
                  ·
                    linarith only [hTB, mB2, pB3, zB3, pB6, zB7, pB9, pB18, zB21]
                  · have oA21 : a 21 := by
                      by_contra hc
                      have hz := zB21_fn hc
                      linarith only [uB21, hz]
                    have qA21 := qA21_fn oA21
                    rcases hA.zero_or_two 7 (by norm_num) (by norm_num) with zA7 | uA7
                    ·
                      linarith only [hTA, mA2, zA7, pA9, pA18, pA27, zA27, pA54, zA189]
                    · have oB7 : b 7 := by
                        by_contra hc
                        have hz := zA7_fn hc
                        linarith only [uA7, hz]
                      have qB7 := qB7_fn oB7
                      by_cases cA189 : a 189
                      · have qA189 := qA189_fn cA189
                        rcases hB.zero_or_two 189 (by norm_num) (by norm_num) with zB189 | uB189
                        ·
                          linarith only [hTB, mB2, qB7, zB7, pB9, pB18, pB21, mB27, pB42, pB54, zB189, nB2, nB6, nB18, nB54]
                        · have oA189 : a 189 := by
                            by_contra hc
                            have hz := zB189_fn hc
                            linarith only [uB189, hz]
                          have qA189 := qA189_fn oA189
                          by_cases cB54 : b 54
                          · have qB54 := qB54_fn cB54
                            by_cases cA14 : a 14
                            · have qA14 := qA14_fn cA14
                              by_cases cA42 : a 42
                              · have qA42 := qA42_fn cA42
                                linarith only [mA7, qA14, qA21, zA27, qA42, nA189]
                              · have mA42 := mA42_fn cA42
                                have zB42 := zB42_fn cA42
                                rcases hB.zero_or_two 14 (by norm_num) (by norm_num) with zB14 | uB14
                                ·
                                  linarith only [zB2, zB14, mB27, qB54, nB6, nB42]
                                · have oA14 : a 14 := by
                                    by_contra hc
                                    have hz := zB14_fn hc
                                    linarith only [uB14, hz]
                                  have qA14 := qA14_fn oA14
                                  rcases hA.zero_or_two 54 (by norm_num) (by norm_num) with zA54 | uA54
                                  ·
                                    linarith only [qA14, mA42, zA54, zA189, nA27, nA378]
                                  · have oB54 : b 54 := by
                                      by_contra hc
                                      have hz := zA54_fn hc
                                      linarith only [uA54, hz]
                                    have qB54 := qB54_fn oB54
                                    rcases hB.zero_or_two 9 (by norm_num) (by norm_num) with zB9 | uB9
                                    ·
                                      by_cases cA63 : a 63
                                      · have qA63 := qA63_fn cA63
                                        have rA27 := rA27_fn (Or.inr oA21) (Or.inr cA63) (Or.inr oA189)
                                        linarith only [zA2, qA21, uA54, qA63, qA189, zA189, zA378, rA27, nA27]
                                      · have mA63 := mA63_fn cA63
                                        have zB63 := zB63_fn cA63
                                        linarith only [hTB, mB2, pB3, pB6, zB6, zB7, zB9, zB42, qB54, zB63, nB2, nB14]
                                    · have oA9 : a 9 := by
                                        by_contra hc
                                        have hz := zB9_fn hc
                                        linarith only [uB9, hz]
                                      have qA9 := qA9_fn oA9
                                      have hnot_A3 := hA.level 2 (by decide) 1 (by decide) (by decide) oA9
                                      have mA3 := mA3_fn hnot_A3
                                      have zB3 := zB3_fn hnot_A3
                                      have hnot_A27 := hA.level 2 (by decide) 3 (by decide) (by decide) oA9
                                      have mA27 := mA27_fn hnot_A27
                                      have zB27 := zB27_fn hnot_A27
                                      have rA27 := rA27_fn (Or.inr oA21) (Or.inl oA9) (Or.inr oA189)
                                      linarith only [hTA, qA9, uA54, qA189, rA27, nA2, nA21, nA27, nA42, nA189, nA378]
                            · have mA14 := mA14_fn cA14
                              have zB14 := zB14_fn cA14
                              linarith only [zB2, zB14, mB27, qB54, nB6, nB42]
                          · have mB54 := mB54_fn cB54
                            have zA54 := zA54_fn cB54
                            linarith only [mA7, qA21, zA27, zA54, nA189, nA378]
                      · have mA189 := mA189_fn cA189
                        have zB189 := zB189_fn cA189
                        linarith only [hTB, mB2, qB7, zB7, pB9, pB18, pB21, mB27, pB42, pB54, zB189, nB2, nB6, nB18, nB54]
                · have mB7 := mB7_fn cB7
                  have zA7 := zA7_fn cB7
                  linarith only [hTA, mA2, zA7, pA9, pA18, pA27, zA27, pA54, zA189]
              · have mA21 := mA21_fn cA21
                have zB21 := zB21_fn cA21
                linarith only [hTB, mB2, pB3, zB3, pB6, zB7, pB9, pB18, zB21]

end ThreeHundredSeventyEight

theorem primeFactors_threeHundredSeventyEight : Nat.primeFactors 378 = {2, 3, 7} := by decide +kernel

private lemma pairsDvd_eq_378 (A : Finset (ZMod 378)) {e : ℕ} (he : e ∣ 378) :
    (pairsDvd A e : ℝ) = ∑ g ∈ Nat.divisors 378 with e ∣ g, (pairsGcd A g : ℝ) := by
  exact_mod_cast pairsDvd_eq_sum he A

open ThreeHundredSeventyEight in
private theorem counts_378 {A B : Finset (ZMod 378)} (h : ZMod.IsSpectralPair A B)
    (hA : A.card = 21) :
    Counts (fun d => (pairsGcd A (378 / d) : ℝ)) (power A)
      (fun d => cyclotomic d ℤ ∣ setMaskPoly A)
      (fun d => cyclotomic d ℤ ∣ setMaskPoly B) := by
  classical
  have hzero : ∀ d, d ∣ 378 → d ≠ 1 → ¬ cyclotomic d ℤ ∣ setMaskPoly B →
      (pairsGcd A (378 / d) : ℝ) = 0 := by
    intro d hd h1 hc
    have hdiv : 378 / (378 / d) = d := Nat.div_div_self hd (by norm_num)
    have hne : 378 / d ≠ 378 := by
      intro heq
      rw [heq, Nat.div_self (by norm_num)] at hdiv
      exact h1 hdiv.symm
    exact_mod_cast pairsGcd_eq_zero h.symm hne (by rwa [hdiv])
  have hpow : ∀ e, e ∣ 378 → ∑ d ∈ e.divisors, power A d = e * pairsDvd A e := fun e he => sum_power he A
  have hpdvd : ∀ e, e ∣ 378 → (pairsDvd A e : ℝ) = ∑ g ∈ Nat.divisors 378 with e ∣ g, (pairsGcd A g : ℝ) :=
    fun e he => pairsDvd_eq_378 A he
  have hself : (pairsGcd A (378 / 1) : ℝ) = 21 := by
    rw [Nat.div_one]; exact_mod_cast (pairsGcd_self A).trans hA
  have h7 : ∀ {s α : ℕ}, 7 ∣ α → s ∣ 54 →
      (∀ d ∈ s.divisors.erase 1, ∃ i, cyclotomic (7 ^ i * d) ℤ ∣ setMaskPoly A) →
      ((2 * α + 7) * 21 : ℝ) ≤ pairsDvd A s + s * (α * (α + 7)) := by
    intro s α hα hs hd
    have h2 := le_pairsDvd_add (n := 378) (p := 7) (s := s) (by decide)
      (fun h7s => absurd (h7s.trans hs) (by norm_num)) (hs.trans (by norm_num))
      (by rw [hA]; norm_num) hd hα
    rw [hA] at h2
    exact_mod_cast h2
  have hseven : ∀ {s α : ℕ}, 7 ∣ α → s ∣ 54 →
      (∀ d ∈ s.divisors.erase 1, cyclotomic d ℤ ∣ setMaskPoly A ∨ cyclotomic (7 * d) ℤ ∣ setMaskPoly A) →
      ((2 * α + 7) * 21 : ℝ) ≤ pairsDvd A s + s * (α * (α + 7)) := by
    intro s α hα hs hd
    refine h7 hα hs fun d hd' => ?_
    rcases hd d hd' with h1 | h1
    · exact ⟨0, by simpa using h1⟩
    · exact ⟨1, by simpa using h1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d; exact Nat.cast_nonneg _
  · intro d hd h1
    have hswap : ∀ x y : ZMod 378, Nat.gcd (x - y).val 378 = Nat.gcd (y - x).val 378 := by
      intro x y
      have hneg : y - x = -(x - y) := by ring
      rw [hneg, ZMod.neg_val]
      split_ifs with h0
      · simp [h0]
      · have hsub : ∀ v w : ℕ, Nat.gcd v (v + w) = Nat.gcd w (v + w) := fun v w => by
          rw [Nat.gcd_add_self_right, add_comm v w, Nat.gcd_add_self_right, Nat.gcd_comm]
        have hv : (x - y).val + (378 - (x - y).val) = 378 := Nat.add_sub_cancel' (ZMod.val_lt _).le
        have h := hsub (x - y).val (378 - (x - y).val)
        rwa [hv] at h
    have hne_g : 378 / d ≠ 378 := by
      intro heq
      have hdiv : 378 / (378 / d) = d := Nat.div_div_self hd (by norm_num)
      rw [heq, Nat.div_self (by norm_num)] at hdiv
      exact h1 hdiv.symm
    set S := (A ×ˢ A).filter fun p => Nat.gcd (p.1 - p.2).val 378 = 378 / d
    by_cases hS : S.card = 0
    · left; exact_mod_cast hS
    · right
      obtain ⟨⟨x, y⟩, hxy⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hS)
      have hxym := Finset.mem_filter.1 hxy
      have hxy_ne : x ≠ y := by
        intro heq; subst heq
        have := hxym.2; simp at this; exact hne_g this.symm
      have hyx : (y, x) ∈ S := Finset.mem_filter.2
        ⟨Finset.mk_mem_product (Finset.mem_product.1 hxym.1).2 (Finset.mem_product.1 hxym.1).1,
          (hswap y x).trans hxym.2⟩
      have h2 : 2 ≤ S.card := Finset.one_lt_card.2 ⟨(x, y), hxy, (y, x), hyx, fun he => hxy_ne (congrArg Prod.fst he)⟩
      exact_mod_cast h2
  · intro d; exact power_nonneg A d
  · intro d hd; exact power_eq_zero hd
  · intro d hd hnd; exact power_ge_totient hd hnd
  · exact hzero
  · intro h2
    have h1 : 1 ∈ levels 2 1 A := by simpa [levels] using h2
    have h3 : 2 ^ (levels 2 1 A).card ∣ A.card := pow_card_levels_dvd Nat.prime_two (by norm_num) A
    have h4 : 2 ∣ A.card := (pow_dvd_pow 2 (Finset.card_pos.2 ⟨1, h1⟩)).trans h3
    rw [hA] at h4; norm_num at h4
  · intro i hi j hj hij h1 h2
    have h3 : 3 ^ (levels 3 3 A).card ∣ A.card := pow_card_levels_dvd Nat.prime_three (by norm_num) A
    have hmem : ∀ k ∈ Finset.Icc 1 3, cyclotomic (3 ^ k) ℤ ∣ setMaskPoly A → k ∈ levels 3 3 A :=
      fun k hk hc => Finset.mem_filter.2 ⟨Finset.mem_Icc.2 (Finset.mem_Icc.1 hk), hc⟩
    have hcard : 2 ≤ (levels 3 3 A).card := Finset.one_lt_card.2 ⟨i, hmem i hi h1, j, hmem j hj h2, hij⟩
    have h9 : 9 ∣ 21 := by rw [← hA]; exact (pow_dvd_pow 3 hcard).trans h3
    norm_num at h9
  · have hp := hpow 1 (by norm_num)
    have hdiv : Nat.divisors 1 = ({1} : Finset ℕ) := by decide +kernel
    rw [hdiv] at hp
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
    have hd := hpdvd 1 (by norm_num)
    have hf : (Nat.divisors 378).filter (1 ∣ ·) = ({378, 189, 126, 63, 54, 42, 27, 21, 18, 14, 9, 7, 6, 3, 2, 1} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : pairsGcd A 378 = 21 := (pairsGcd_self A).trans hA
    have hselfR : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast hself'
    have hdR : (pairsDvd A 1 : ℝ) = (21 + (pairsGcd A 189 : ℝ) + (pairsGcd A 126 : ℝ) + (pairsGcd A 63 : ℝ) + (pairsGcd A 54 : ℝ) + (pairsGcd A 42 : ℝ) + (pairsGcd A 27 : ℝ) + (pairsGcd A 21 : ℝ) + (pairsGcd A 18 : ℝ) + (pairsGcd A 14 : ℝ) + (pairsGcd A 9 : ℝ) + (pairsGcd A 7 : ℝ) + (pairsGcd A 6 : ℝ) + (pairsGcd A 3 : ℝ) + (pairsGcd A 2 : ℝ) + (pairsGcd A 1 : ℝ)) := by
      push_cast [hself', hselfR] at hd; linarith only [hd]
    norm_num at hp hdR ⊢; linarith only [hp, hdR]
  · have hp := hpow 2 (by norm_num)
    have hdiv : Nat.divisors 2 = ({1, 2} : Finset ℕ) := by decide +kernel
    rw [hdiv] at hp
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
    have hd := hpdvd 2 (by norm_num)
    have hf : (Nat.divisors 378).filter (2 ∣ ·) = ({378, 126, 54, 42, 18, 14, 6, 2} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : pairsGcd A 378 = 21 := (pairsGcd_self A).trans hA
    have hselfR : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast hself'
    have hdR : (pairsDvd A 2 : ℝ) = (21 + (pairsGcd A 126 : ℝ) + (pairsGcd A 54 : ℝ) + (pairsGcd A 42 : ℝ) + (pairsGcd A 18 : ℝ) + (pairsGcd A 14 : ℝ) + (pairsGcd A 6 : ℝ) + (pairsGcd A 2 : ℝ)) := by
      push_cast [hself', hselfR] at hd; linarith only [hd]
    norm_num at hp hdR ⊢; linarith only [hp, hdR]
  · have hp := hpow 3 (by norm_num)
    have hdiv : Nat.divisors 3 = ({1, 3} : Finset ℕ) := by decide +kernel
    rw [hdiv] at hp
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
    have hd := hpdvd 3 (by norm_num)
    have hf : (Nat.divisors 378).filter (3 ∣ ·) = ({378, 189, 126, 63, 54, 42, 27, 21, 18, 9, 6, 3} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : pairsGcd A 378 = 21 := (pairsGcd_self A).trans hA
    have hselfR : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast hself'
    have hdR : (pairsDvd A 3 : ℝ) = (21 + (pairsGcd A 189 : ℝ) + (pairsGcd A 126 : ℝ) + (pairsGcd A 63 : ℝ) + (pairsGcd A 54 : ℝ) + (pairsGcd A 42 : ℝ) + (pairsGcd A 27 : ℝ) + (pairsGcd A 21 : ℝ) + (pairsGcd A 18 : ℝ) + (pairsGcd A 9 : ℝ) + (pairsGcd A 6 : ℝ) + (pairsGcd A 3 : ℝ)) := by
      push_cast [hself', hselfR] at hd; linarith only [hd]
    norm_num at hp hdR ⊢; linarith only [hp, hdR]
  · have hp := hpow 6 (by norm_num)
    have hdiv : Nat.divisors 6 = ({1, 2, 3, 6} : Finset ℕ) := by decide +kernel
    rw [hdiv] at hp
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
    have hd := hpdvd 6 (by norm_num)
    have hf : (Nat.divisors 378).filter (6 ∣ ·) = ({378, 126, 54, 42, 18, 6} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : pairsGcd A 378 = 21 := (pairsGcd_self A).trans hA
    have hselfR : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast hself'
    have hdR : (pairsDvd A 6 : ℝ) = (21 + (pairsGcd A 126 : ℝ) + (pairsGcd A 54 : ℝ) + (pairsGcd A 42 : ℝ) + (pairsGcd A 18 : ℝ) + (pairsGcd A 6 : ℝ)) := by
      push_cast [hself', hselfR] at hd; linarith only [hd]
    norm_num at hp hdR ⊢; linarith only [hp, hdR]
  · have hp := hpow 7 (by norm_num)
    have hdiv : Nat.divisors 7 = ({1, 7} : Finset ℕ) := by decide +kernel
    rw [hdiv] at hp
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
    have hd := hpdvd 7 (by norm_num)
    have hf : (Nat.divisors 378).filter (7 ∣ ·) = ({378, 189, 126, 63, 42, 21, 14, 7} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : pairsGcd A 378 = 21 := (pairsGcd_self A).trans hA
    have hselfR : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast hself'
    have hdR : (pairsDvd A 7 : ℝ) = (21 + (pairsGcd A 189 : ℝ) + (pairsGcd A 126 : ℝ) + (pairsGcd A 63 : ℝ) + (pairsGcd A 42 : ℝ) + (pairsGcd A 21 : ℝ) + (pairsGcd A 14 : ℝ) + (pairsGcd A 7 : ℝ)) := by
      push_cast [hself', hselfR] at hd; linarith only [hd]
    norm_num at hp hdR ⊢; linarith only [hp, hdR]
  · have hp := hpow 9 (by norm_num)
    have hdiv : Nat.divisors 9 = ({1, 3, 9} : Finset ℕ) := by decide +kernel
    rw [hdiv] at hp
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
    have hd := hpdvd 9 (by norm_num)
    have hf : (Nat.divisors 378).filter (9 ∣ ·) = ({378, 189, 126, 63, 54, 27, 18, 9} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : pairsGcd A 378 = 21 := (pairsGcd_self A).trans hA
    have hselfR : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast hself'
    have hdR : (pairsDvd A 9 : ℝ) = (21 + (pairsGcd A 189 : ℝ) + (pairsGcd A 126 : ℝ) + (pairsGcd A 63 : ℝ) + (pairsGcd A 54 : ℝ) + (pairsGcd A 27 : ℝ) + (pairsGcd A 18 : ℝ) + (pairsGcd A 9 : ℝ)) := by
      push_cast [hself', hselfR] at hd; linarith only [hd]
    norm_num at hp hdR ⊢; linarith only [hp, hdR]
  · have hp := hpow 14 (by norm_num)
    have hdiv : Nat.divisors 14 = ({1, 2, 7, 14} : Finset ℕ) := by decide +kernel
    rw [hdiv] at hp
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
    have hd := hpdvd 14 (by norm_num)
    have hf : (Nat.divisors 378).filter (14 ∣ ·) = ({378, 126, 42, 14} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : pairsGcd A 378 = 21 := (pairsGcd_self A).trans hA
    have hselfR : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast hself'
    have hdR : (pairsDvd A 14 : ℝ) = (21 + (pairsGcd A 126 : ℝ) + (pairsGcd A 42 : ℝ) + (pairsGcd A 14 : ℝ)) := by
      push_cast [hself', hselfR] at hd; linarith only [hd]
    norm_num at hp hdR ⊢; linarith only [hp, hdR]
  · have hp := hpow 18 (by norm_num)
    have hdiv : Nat.divisors 18 = ({1, 2, 3, 6, 9, 18} : Finset ℕ) := by decide +kernel
    rw [hdiv] at hp
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
    have hd := hpdvd 18 (by norm_num)
    have hf : (Nat.divisors 378).filter (18 ∣ ·) = ({378, 126, 54, 18} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : pairsGcd A 378 = 21 := (pairsGcd_self A).trans hA
    have hselfR : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast hself'
    have hdR : (pairsDvd A 18 : ℝ) = (21 + (pairsGcd A 126 : ℝ) + (pairsGcd A 54 : ℝ) + (pairsGcd A 18 : ℝ)) := by
      push_cast [hself', hselfR] at hd; linarith only [hd]
    norm_num at hp hdR ⊢; linarith only [hp, hdR]
  · have hp := hpow 21 (by norm_num)
    have hdiv : Nat.divisors 21 = ({1, 3, 7, 21} : Finset ℕ) := by decide +kernel
    rw [hdiv] at hp
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
    have hd := hpdvd 21 (by norm_num)
    have hf : (Nat.divisors 378).filter (21 ∣ ·) = ({378, 189, 126, 63, 42, 21} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : pairsGcd A 378 = 21 := (pairsGcd_self A).trans hA
    have hselfR : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast hself'
    have hdR : (pairsDvd A 21 : ℝ) = (21 + (pairsGcd A 189 : ℝ) + (pairsGcd A 126 : ℝ) + (pairsGcd A 63 : ℝ) + (pairsGcd A 42 : ℝ) + (pairsGcd A 21 : ℝ)) := by
      push_cast [hself', hselfR] at hd; linarith only [hd]
    norm_num at hp hdR ⊢; linarith only [hp, hdR]
  · have hp := hpow 27 (by norm_num)
    have hdiv : Nat.divisors 27 = ({1, 3, 9, 27} : Finset ℕ) := by decide +kernel
    rw [hdiv] at hp
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
    have hd := hpdvd 27 (by norm_num)
    have hf : (Nat.divisors 378).filter (27 ∣ ·) = ({378, 189, 54, 27} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : pairsGcd A 378 = 21 := (pairsGcd_self A).trans hA
    have hselfR : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast hself'
    have hdR : (pairsDvd A 27 : ℝ) = (21 + (pairsGcd A 189 : ℝ) + (pairsGcd A 54 : ℝ) + (pairsGcd A 27 : ℝ)) := by
      push_cast [hself', hselfR] at hd; linarith only [hd]
    norm_num at hp hdR ⊢; linarith only [hp, hdR]
  · have hp := hpow 42 (by norm_num)
    have hdiv : Nat.divisors 42 = ({1, 2, 3, 6, 7, 14, 21, 42} : Finset ℕ) := by decide +kernel
    rw [hdiv] at hp
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
    have hd := hpdvd 42 (by norm_num)
    have hf : (Nat.divisors 378).filter (42 ∣ ·) = ({378, 126, 42} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : pairsGcd A 378 = 21 := (pairsGcd_self A).trans hA
    have hselfR : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast hself'
    have hdR : (pairsDvd A 42 : ℝ) = (21 + (pairsGcd A 126 : ℝ) + (pairsGcd A 42 : ℝ)) := by
      push_cast [hself', hselfR] at hd; linarith only [hd]
    norm_num at hp hdR ⊢; linarith only [hp, hdR]
  · have hp := hpow 54 (by norm_num)
    have hdiv : Nat.divisors 54 = ({1, 2, 3, 6, 9, 18, 27, 54} : Finset ℕ) := by decide +kernel
    rw [hdiv] at hp
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
    have hd := hpdvd 54 (by norm_num)
    have hf : (Nat.divisors 378).filter (54 ∣ ·) = ({378, 54} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : pairsGcd A 378 = 21 := (pairsGcd_self A).trans hA
    have hselfR : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast hself'
    have hdR : (pairsDvd A 54 : ℝ) = (21 + (pairsGcd A 54 : ℝ)) := by
      push_cast [hself', hselfR] at hd; linarith only [hd]
    norm_num at hp hdR ⊢; linarith only [hp, hdR]
  · have hp := hpow 63 (by norm_num)
    have hdiv : Nat.divisors 63 = ({1, 3, 7, 9, 21, 63} : Finset ℕ) := by decide +kernel
    rw [hdiv] at hp
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
    have hd := hpdvd 63 (by norm_num)
    have hf : (Nat.divisors 378).filter (63 ∣ ·) = ({378, 189, 126, 63} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : pairsGcd A 378 = 21 := (pairsGcd_self A).trans hA
    have hselfR : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast hself'
    have hdR : (pairsDvd A 63 : ℝ) = (21 + (pairsGcd A 189 : ℝ) + (pairsGcd A 126 : ℝ) + (pairsGcd A 63 : ℝ)) := by
      push_cast [hself', hselfR] at hd; linarith only [hd]
    norm_num at hp hdR ⊢; linarith only [hp, hdR]
  · have hp := hpow 126 (by norm_num)
    have hdiv : Nat.divisors 126 = ({1, 2, 3, 6, 7, 9, 14, 18, 21, 42, 63, 126} : Finset ℕ) := by decide +kernel
    rw [hdiv] at hp
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
    have hd := hpdvd 126 (by norm_num)
    have hf : (Nat.divisors 378).filter (126 ∣ ·) = ({378, 126} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : pairsGcd A 378 = 21 := (pairsGcd_self A).trans hA
    have hselfR : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast hself'
    have hdR : (pairsDvd A 126 : ℝ) = (21 + (pairsGcd A 126 : ℝ)) := by
      push_cast [hself', hselfR] at hd; linarith only [hd]
    norm_num at hp hdR ⊢; linarith only [hp, hdR]
  · have hp := hpow 189 (by norm_num)
    have hdiv : Nat.divisors 189 = ({1, 3, 7, 9, 21, 27, 63, 189} : Finset ℕ) := by decide +kernel
    rw [hdiv] at hp
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
    have hd := hpdvd 189 (by norm_num)
    have hf : (Nat.divisors 378).filter (189 ∣ ·) = ({378, 189} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : pairsGcd A 378 = 21 := (pairsGcd_self A).trans hA
    have hselfR : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast hself'
    have hdR : (pairsDvd A 189 : ℝ) = (21 + (pairsGcd A 189 : ℝ)) := by
      push_cast [hself', hselfR] at hd; linarith only [hd]
    norm_num at hp hdR ⊢; linarith only [hp, hdR]
  · have hp := hpow 378 (by norm_num)
    have hdiv : Nat.divisors 378 = ({1, 2, 3, 6, 7, 9, 14, 18, 21, 27, 42, 54, 63, 126, 189, 378} : Finset ℕ) := by decide +kernel
    rw [hdiv] at hp
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hp
    have hd := hpdvd 378 (by norm_num)
    have hf : (Nat.divisors 378).filter (378 ∣ ·) = ({378} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : pairsGcd A 378 = 21 := (pairsGcd_self A).trans hA
    have hselfR : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast hself'
    have hdR : (pairsDvd A 378 : ℝ) = (21) := by
      rw [hself'] at hd; exact_mod_cast hd
    norm_num at hp hdR ⊢; linarith only [hp, hdR]
  · have : NeZero (2 ^ 1 * 189) := ⟨by norm_num⟩
    have hcl := pairsDvd_le (p := 2) (k := 1) (r := 189) (by decide) (by norm_num) (by norm_num) h.symm (v := 0) (by rw [← h.card_eq, hA]; norm_num)
    rw [← h.card_eq, hA] at hcl
    have hd := hpdvd 189 (by norm_num)
    have hf : (Nat.divisors 378).filter (189 ∣ ·) = ({378, 189} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast (pairsGcd_self A).trans hA
    rw [hself'] at hd
    have hcl' : (pairsDvd A 189 : ℝ) ≤ 21 := by exact_mod_cast hcl
    linarith only [hd, hcl']
  · have : NeZero (3 ^ 3 * 14) := ⟨by norm_num⟩
    have hcl := pairsDvd_le (p := 3) (k := 3) (r := 14) (by decide) (by norm_num) (by norm_num) h.symm (v := 1) (by rw [← h.card_eq, hA]; norm_num)
    rw [← h.card_eq, hA] at hcl
    have hd := hpdvd 14 (by norm_num)
    have hf : (Nat.divisors 378).filter (14 ∣ ·) = ({378, 126, 42, 14} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast (pairsGcd_self A).trans hA
    rw [hself'] at hd
    have hcl' : (pairsDvd A 14 : ℝ) ≤ 63 := by exact_mod_cast hcl
    linarith only [hd, hcl']
  · have : NeZero (7 ^ 1 * 54) := ⟨by norm_num⟩
    have hcl := pairsDvd_le (p := 7) (k := 1) (r := 54) (by decide) (by norm_num) (by norm_num) h.symm (v := 1) (by rw [← h.card_eq, hA]; norm_num)
    rw [← h.card_eq, hA] at hcl
    have hd := hpdvd 54 (by norm_num)
    have hf : (Nat.divisors 378).filter (54 ∣ ·) = ({378, 54} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast (pairsGcd_self A).trans hA
    rw [hself'] at hd
    have hcl' : (pairsDvd A 54 : ℝ) ≤ 147 := by exact_mod_cast hcl
    linarith only [hd, hcl']
  · intro k2
    have h1 := hseven (s := 2) (α := 7) (by norm_num) (by norm_num) (by
      rw [show (Nat.divisors 2).erase 1 = ({2} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_singleton, forall_eq]; exact k2)
    have hd := hpdvd 2 (by norm_num)
    have hf : (Nat.divisors 378).filter (2 ∣ ·) = ({378, 126, 54, 42, 18, 14, 6, 2} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast (pairsGcd_self A).trans hA
    rw [hself'] at hd
    push_cast at h1
    linarith only [hd, h1]
  · intro k3
    have h1 := hseven (s := 3) (α := 0) (by norm_num) (by norm_num) (by
      rw [show (Nat.divisors 3).erase 1 = ({3} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_singleton, forall_eq]; exact k3)
    have hd := hpdvd 3 (by norm_num)
    have hf : (Nat.divisors 378).filter (3 ∣ ·) = ({378, 189, 126, 63, 54, 42, 27, 21, 18, 9, 6, 3} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast (pairsGcd_self A).trans hA
    rw [hself'] at hd
    push_cast at h1
    linarith only [hd, h1]
  · intro k2 k3 k6
    have h1 := hseven (s := 6) (α := 0) (by norm_num) (by norm_num) (by
      rw [show (Nat.divisors 6).erase 1 = ({2, 3, 6} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨k2, k3, k6⟩)
    have hd := hpdvd 6 (by norm_num)
    have hf : (Nat.divisors 378).filter (6 ∣ ·) = ({378, 126, 54, 42, 18, 6} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast (pairsGcd_self A).trans hA
    rw [hself'] at hd
    push_cast at h1
    linarith only [hd, h1]
  · intro k3 k9
    have h1 := hseven (s := 9) (α := 0) (by norm_num) (by norm_num) (by
      rw [show (Nat.divisors 9).erase 1 = ({3, 9} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨k3, k9⟩)
    have hd := hpdvd 9 (by norm_num)
    have hf : (Nat.divisors 378).filter (9 ∣ ·) = ({378, 189, 126, 63, 54, 27, 18, 9} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast (pairsGcd_self A).trans hA
    rw [hself'] at hd
    push_cast at h1
    linarith only [hd, h1]
  · intro k2 k3 k6 k9 k18
    have h1 := hseven (s := 18) (α := 0) (by norm_num) (by norm_num) (by
      rw [show (Nat.divisors 18).erase 1 = ({2, 3, 6, 9, 18} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨k2, k3, k6, k9, k18⟩)
    have hd := hpdvd 18 (by norm_num)
    have hf : (Nat.divisors 378).filter (18 ∣ ·) = ({378, 126, 54, 18} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast (pairsGcd_self A).trans hA
    rw [hself'] at hd
    push_cast at h1
    linarith only [hd, h1]
  · intro k3 k9 k27
    have h1 := hseven (s := 27) (α := 0) (by norm_num) (by norm_num) (by
      rw [show (Nat.divisors 27).erase 1 = ({3, 9, 27} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨k3, k9, k27⟩)
    have hd := hpdvd 27 (by norm_num)
    have hf : (Nat.divisors 378).filter (27 ∣ ·) = ({378, 189, 54, 27} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast (pairsGcd_self A).trans hA
    rw [hself'] at hd
    push_cast at h1
    linarith only [hd, h1]
  · intro k2 k3 k6 k9 k18 k27 k54
    have h1 := hseven (s := 54) (α := 0) (by norm_num) (by norm_num) (by
      rw [show (Nat.divisors 54).erase 1 = ({2, 3, 6, 9, 18, 27, 54} : Finset ℕ) by decide +kernel]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨k2, k3, k6, k9, k18, k27, k54⟩)
    have hd := hpdvd 54 (by norm_num)
    have hf : (Nat.divisors 378).filter (54 ∣ ·) = ({378, 54} : Finset ℕ) := by decide +kernel
    rw [hf] at hd
    norm_num [Finset.sum_insert, Finset.sum_singleton] at hd
    have hself' : (pairsGcd A 378 : ℝ) = 21 := by exact_mod_cast (pairsGcd_self A).trans hA
    rw [hself'] at hd
    push_cast at h1
    linarith only [hd, h1]

open ThreeHundredSeventyEight in
/-- **21 onsets on 378 pulses.** A spectral rhythm of 21 onsets on `378 = 2 · 3³ · 7` pulses tiles. -/
theorem exists_isTiling_of_card_eq_twentyOne {A B : Finset (ZMod 378)} (h : ZMod.IsSpectralPair A B)
    (hA : A.card = 21) : ∃ C, IsTiling A C := by
  by_contra hno
  have hne : A.Nonempty := Finset.card_pos.1 (by rw [hA]; norm_num)
  have hone : ∀ C : Finset (ZMod 378), C.card = 21 → power C 1 = 441 := by
    intro C hC
    have h2 := sum_power (one_dvd 378) C
    rw [Nat.divisors_one, Finset.sum_singleton, pairsDvd_one, hC] at h2
    norm_num at h2
    exact h2
  have hcl : ∀ i j : ℕ, i ∈ Finset.Icc 1 3 → j ∈ Finset.Icc 1 3 → i < j →
      ∃ d ∈ ({3 ^ i, 3 ^ j, 2, 2 * 3 ^ i, 2 * 3 ^ j} : Finset ℕ), 1 ≤ pairsGcd A (378 / d) := by
    intro i j hi hj hij
    by_contra h0
    push Not at h0
    refine hno (exists_isTiling_of_pairsGcd_eq_zero hne (S := {2, 3 ^ (4 - i), 3 ^ (4 - j)}) ?_ ?_ ?_)
    · intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      have hi1 := Finset.mem_Icc.1 hi
      have hj1 := Finset.mem_Icc.1 hj
      have h3 : ∀ k, 1 ≤ k ∧ k ≤ 3 → 3 ^ k ∈ (Nat.divisors 378).filter IsPrimePow := fun k hk =>
        Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨(pow_dvd_pow 3 hk.2).trans (by norm_num), by norm_num⟩,
          Nat.prime_three.isPrimePow.pow (by lia)⟩
      rcases hs with rfl | rfl | rfl
      · exact Finset.mem_filter.2 ⟨by simp, Nat.prime_two.isPrimePow⟩
      · exact h3 _ (by lia)
      · exact h3 _ (by lia)
    · have hi1 := Finset.mem_Icc.1 hi
      have hj1 := Finset.mem_Icc.1 hj
      have h2 : ∀ k, 1 ≤ k → (2 : ℕ) ≠ 3 ^ k := fun k _ h3 => by
        have h4 : Odd (3 ^ k) := Odd.pow (by decide)
        rw [← h3] at h4; exact absurd h4 (by decide)
      rw [hA, Finset.prod_insert (by simp [h2 (4 - i) (by lia), h2 (4 - j) (by lia)]),
        Finset.prod_pair fun h3 => by
          have := Nat.pow_right_injective (show 2 ≤ 3 by norm_num) h3; lia,
        Nat.prime_two.minFac_eq, Nat.prime_three.pow_minFac (by lia), Nat.prime_three.pow_minFac (by lia)]
      norm_num
    · intro g hg hall
      have hdec : ∀ i ∈ Finset.Icc 1 3, ∀ j ∈ Finset.Icc 1 3, i < j →
          ∀ g ∈ (Nat.divisors 378).erase 378, (∀ p ∈ ({2, 3, 7} : Finset ℕ), ∀ v ∈ Finset.range 4,
            p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ 378 →
              p ^ (v + 1) ∈ ({2, 3 ^ (4 - i), 3 ^ (4 - j)} : Finset ℕ)) →
          378 / g ∈ ({3 ^ i, 3 ^ j, 2, 2 * 3 ^ i, 2 * 3 ^ j} : Finset ℕ) := by decide +kernel
      have hg' := hdec i hi j hj hij g hg fun p hp v _ =>
        hall p (by rwa [primeFactors_threeHundredSeventyEight]) v
      have h2 := h0 _ hg'
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hg)) (by norm_num)] at h2
      exact Nat.lt_one_iff.1 (by exact_mod_cast h2)
  have key : ∀ i j : ℕ, i ∈ Finset.Icc 1 3 → j ∈ Finset.Icc 1 3 → i < j →
      (1 : ℝ) ≤ (pairsGcd A (378 / 3 ^ i) : ℝ) + (pairsGcd A (378 / 3 ^ j) : ℝ) +
        (pairsGcd A (378 / 2) : ℝ) + (pairsGcd A (378 / (2 * 3 ^ i)) : ℝ) +
        (pairsGcd A (378 / (2 * 3 ^ j)) : ℝ) := by
    intro i j hi hj hij
    obtain ⟨d, hd, h2⟩ := hcl i j hi hj hij
    have h2' : (1 : ℝ) ≤ (pairsGcd A (378 / d) : ℝ) := by exact_mod_cast h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> linarith [
      Nat.cast_nonneg (α := ℝ) (pairsGcd A (378 / 3 ^ i)),
      Nat.cast_nonneg (α := ℝ) (pairsGcd A (378 / 3 ^ j)),
      Nat.cast_nonneg (α := ℝ) (pairsGcd A (378 / 2)),
      Nat.cast_nonneg (α := ℝ) (pairsGcd A (378 / (2 * 3 ^ i))),
      Nat.cast_nonneg (α := ℝ) (pairsGcd A (378 / (2 * 3 ^ j)))]
  have k0 := key 1 2 (by decide) (by decide) (by norm_num)
  have k1 := key 1 3 (by decide) (by decide) (by norm_num)
  have k2 := key 2 3 (by decide) (by decide) (by norm_num)
  norm_num at k0 k1 k2
  exact (counts_378 h hA).false (counts_378 h.symm (h.card_eq ▸ hA))
    (hone A hA) (hone B (h.card_eq ▸ hA))
    (by simpa [show 378 / 3 = 126 by norm_num, show 378 / 9 = 42 by norm_num, show 378 / 2 = 189 by norm_num, show 378 / 6 = 63 by norm_num, show 378 / 18 = 21 by norm_num] using k0)
    (by simpa [show 378 / 3 = 126 by norm_num, show 378 / 27 = 14 by norm_num, show 378 / 2 = 189 by norm_num, show 378 / 6 = 63 by norm_num, show 378 / 54 = 7 by norm_num] using k1)
    (by simpa [show 378 / 9 = 42 by norm_num, show 378 / 27 = 14 by norm_num, show 378 / 2 = 189 by norm_num, show 378 / 18 = 21 by norm_num, show 378 / 54 = 7 by norm_num] using k2)

/-- **Fuglede's conjecture on 378 pulses.** -/
theorem fugledeOnClock_threeHundredSeventyEight : FugledeOnClock 378 := by
  intro A hA
  constructor
  · rintro ⟨B, hB⟩
    exact (isSpectral_of_isTiling_of_card_sq_primeFactors_le_two
      (by rw [primeFactors_threeHundredSeventyEight]; decide) hB).1
  · intro hs
    obtain ⟨B, h⟩ := ZMod.isSpectral_iff.1 ((isSpectral_iff_zmod_isSpectral A).1 hs)
    have hk : A.card ≤ 378 := (Finset.card_le_univ _).trans (by rw [ZMod.card])
    by_cases h3 : 3 ∣ A.card
    swap
    · have : NeZero (2 * 7) := ⟨by norm_num⟩
      exact exists_isTiling_of_not_dvd_card_pow (p := 3) (e := 3) (b := 2 * 7) (by norm_num)
        Nat.prime_three (by norm_num) (by norm_num) (fugledeOnClock_of_card_primeFactors_le_two
          (by decide +kernel)) hA h h3
    by_cases h7 : 7 ∣ A.card
    swap
    · have : NeZero (2 * 3 ^ 3) := ⟨by norm_num⟩
      exact exists_isTiling_of_not_dvd_card_pow (p := 7) (e := 1) (b := 2 * 3 ^ 3) (by norm_num)
        (by decide) (by norm_num) (by norm_num) (fugledeOnClock_of_card_primeFactors_le_two
          (by decide +kernel)) hA h h7
    by_cases h2 : 2 ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := 3) (k := 3) (r := 14) (by norm_num)
        Nat.prime_three (by norm_num) (by norm_num) hA h (by lia)
    have h189 := card_le_of_not_dvd (p := 2) (k := 1) (r := 189) (by norm_num) Nat.prime_two
      (by norm_num) (by norm_num) h h2
    rw [← h.card_eq] at h189
    by_cases h9 : 9 ∣ A.card
    · by_cases h27 : 27 ∣ A.card
      · exact exists_isTiling_of_dvd_card_of_eq (p := 2) (k := 1) (r := 189) (by norm_num)
          Nat.prime_two (by norm_num) (by norm_num) hA h (by lia)
      · exact exists_isTiling_of_card_eq_pow_mul (e := 1) (p := 3) (n := 2) (q := 7)
          Nat.prime_three (by decide) (by norm_num) (by norm_num) h (by lia)
    · have : NeZero (3 ^ 3 * 14) := ⟨by norm_num⟩
      have h42 : A.card ≤ 42 := by
        have h4 := card_eq_sum_class_of_dvd (show 14 ∣ 378 by norm_num) B
        have h6 : ∀ y ∈ Finset.range 14, (B.filter fun b => b.val % 14 = y).card ≤ 3 := by
          intro y _
          refine (card_class_le (p := 3) (k := 3) (r := 14) Nat.prime_three (by norm_num)
            (by norm_num) h y).trans ?_
          have h7 := pow_card_levels_dvd (n := 378) (k := 3) Nat.prime_three (by norm_num) A
          by_contra h8
          have h10 : 2 ≤ (levels 3 3 A).card := by
            by_contra h11
            exact h8 ((Nat.pow_le_pow_right (by norm_num) (by lia : _ ≤ 1)).trans (by norm_num))
          exact h9 ((pow_dvd_pow 3 h10).trans h7)
        rw [h.card_eq, h4]
        exact (Finset.sum_le_sum h6).trans (by simp)
      exact exists_isTiling_of_card_eq_twentyOne h (by have := hA.card_pos; lia)

end TilingCanons
