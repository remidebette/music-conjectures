module

public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum.Prime

/-!
# Flat-interval chords: difference sets

A chord `D` on a note clock `ZMod n` (or in any finite additive group `G`) is a **difference set**
with parameter `λ` when every nonzero interval occurs the same number `λ` of times among its
ordered pairs of notes: its interval content is flat. This is PaperLib's
`Finset.IsDifferenceSet v k λ D` (`v = |G|`, `k = |D|`), and PaperLib proves the counting identity
`k (k - 1) = λ (v - 1)` (`Finset.IsDifferenceSet.mul_sub_one_eq`). What this file adds:

* `Finset.IsDifferenceSet.trivial_of_prime_pred`: when `v - 1` is prime, only the trivial sizes
  `0`, `1`, `v - 1`, `v` can occur;
* neither the note clock of 12 notes (where `11` is prime) nor that of 24 notes (where `23` is
  prime) has a nontrivial flat chord (`ZMod.no_nontrivial_isDifferenceSet_twelve`,
  `ZMod.no_nontrivial_isDifferenceSet_twentyFour`), whereas the 7-note diatonic note clock has `{0, 1, 3}`
  with `λ = 1` (`ZMod.isDifferenceSet_seven`).

## Sources

* T. Beth, D. Jungnickel, H. Lenz, *Design Theory*, 2nd ed., Cambridge Univ. Press (1999),
  Ch. VI, Def. 1.2 p. 298 (difference sets) and Lemma 1.4 p. 299 (`k(k - 1) = λ(v - 1)`).
* [MathOverflow 182266](https://mathoverflow.net/questions/182266) (B. Xia; its definition) and
  Left to Solve [`mo-182266`](https://lefttosolve.com/p/mo-182266)
  (`lefttosolve2/open-math-agents` PR `#132810`); notes in `notes/problems/mo-182266.md`.

## Lean: what exists

* Mathlib provides `Finset.addConvolution` without difference sets; Tau Ceti has none.
* PaperLib (Google DeepMind's `formal-papers` v4.36.0, AI-written and agent-reviewed) defines
  `Finset.IsDifferenceSet` and proves `Finset.IsDifferenceSet.mul_sub_one_eq` in
  [`PaperLib/Combinatorics/BlockDesign/DifferenceSet.lean`](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Combinatorics/BlockDesign/DifferenceSet.lean)
  (the multiplicative form, `Finset.IsMulDifferenceSet.mul_sub_one_eq`, is in
  `PaperLib/Combinatorics/DifferenceSet/Defs.lean`). This file builds on them and has no
  definition of its own; it moves to `KnownResults` once PaperLib's difference sets are in Tau
  Ceti or Mathlib.
-/

@[expose] public section

namespace Finset

variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

/-- **No nontrivial difference set when `v - 1` is prime.** If `v - 1` is prime, a
`(v, k, λ)`-difference set has `k = 0`, `1`, `v - 1` or `v`. -/
theorem IsDifferenceSet.trivial_of_prime_pred {v k l : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet v k l) (hp : (v - 1).Prime) :
    k = 0 ∨ k = 1 ∨ k = v - 1 ∨ k = v := by
  set p := v - 1
  have hkv : k ≤ v := by
    rw [← hD.card, ← hD.card_group]
    exact card_le_univ D
  have hp2 : 2 ≤ p := hp.two_le
  have hdvd : p ∣ k * (k - 1) := ⟨l, by rw [hD.mul_sub_one_eq, mul_comm]⟩
  rcases hp.dvd_mul.mp hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq0 : q = 0 ∨ q = 1 := by
      have : p * q ≤ p + 1 := by omega
      have : q < 2 := by nlinarith
      omega
    rcases hq0 with rfl | rfl
    · left; omega
    · right; right; left; omega
  · rcases Nat.eq_zero_or_pos k with h0 | hpos
    · left; exact h0
    · have hq0 : q = 0 ∨ q = 1 := by
        have : p * q ≤ p := by omega
        have : q < 2 := by nlinarith
        omega
      rcases hq0 with rfl | rfl
      · right; left; omega
      · right; right; right; omega

end Finset

namespace ZMod

/-- On the 7-step diatonic note clock, `{0, 1, 3}` is a planar difference set (`λ = 1`). -/
theorem isDifferenceSet_seven : ({0, 1, 3} : Finset (ZMod 7)).IsDifferenceSet 7 3 1 := by
  refine ⟨ZMod.card 7, by decide, fun d hd => ?_⟩
  fin_cases d <;> first | exact absurd rfl hd | decide

/-- On 12 notes (`11` is prime), there is no nontrivial flat-interval chord (difference set). -/
theorem no_nontrivial_isDifferenceSet_twelve {D : Finset (ZMod 12)} {v k l : ℕ}
    (hD : D.IsDifferenceSet v k l) : k = 0 ∨ k = 1 ∨ k = 11 ∨ k = 12 := by
  have hv : v = 12 := hD.card_group.symm.trans (ZMod.card 12)
  subst hv
  exact hD.trivial_of_prime_pred (by norm_num)

/-- On 24 notes (`23` is prime), there is no nontrivial flat-interval chord (difference set). -/
theorem no_nontrivial_isDifferenceSet_twentyFour {D : Finset (ZMod 24)} {v k l : ℕ}
    (hD : D.IsDifferenceSet v k l) : k = 0 ∨ k = 1 ∨ k = 23 ∨ k = 24 := by
  have hv : v = 24 := hD.card_group.symm.trans (ZMod.card 24)
  subst hv
  exact hD.trivial_of_prime_pred (by norm_num)

end ZMod
