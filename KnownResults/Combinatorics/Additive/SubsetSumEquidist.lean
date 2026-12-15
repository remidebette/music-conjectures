module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Equidistribution of chord pitch-class sums when `gcd(k, n) = 1`

When the chord size `k` is coprime to the note clock size `n`, transposing a `k`-note chord by `t`
adds `k * t` to the sum of its notes modulo `n` (`ZMod.sum_vadd_eq_add_card_mul`), and `k` is
invertible modulo `n`. Hence:

* every transposition orbit contains a **unique** chord with any prescribed pitch-class sum `r`
  (`ZMod.existsUnique_translate_sum_eq`, a canonical normal form with sum `0`);
* the `n.choose k` chords of size `k` split equally among the `n` possible sums mod `n`
  (`ZMod.card_powersetCard_sum_eq_of_coprime`, `ZMod.card_powersetCard_sum_eq_mul`).

In 12-tone music, `gcd(k, 12) = 1` holds for pentatonic (`k = 5`) and diatonic/heptatonic
(`k = 7`) collections: all `792 / 12 = 66` pentatonic or heptatonic chords appear for each sum
mod 12 (`ZMod.card_pentatonic_sum_eq_twelve`, `ZMod.card_heptatonic_sum_eq_twelve`).

## Sources

* R. Dougherty-Bliss and S. Elizalde, "Necklaces, subset sums, and cyclic permutations",
  [arXiv:2603.15830](https://arxiv.org/abs/2603.15830) (v2), Prop. 4.3 pp. 13–14 (with
  Lemma 4.1 p. 12; their `[n]` of Def. 3 p. 4 is `ZMod n` here), and Prop. 4.5 p. 14 (the affine
  bijection, the idea of `ZMod.existsUnique_translate_sum_eq`); and Left to Solve
  [`arxiv-2603.15830`](https://lefttosolve.com/p/arxiv-2603.15830) (`@marcusbuffett`,
  `lefttosolve2/open-math-agents` PR `#56303`, 2026-11-29); notes in
  `notes/problems/arxiv-2603.15830.md`.

## Lean: what exists

* Mathlib, Tau Ceti, and PaperLib (v4.36.0) do not contain a direct `k`-subset-sum
  equidistribution theorem on `ZMod n` for `Nat.Coprime k n`. PaperLib (AI-written and
  agent-reviewed) has the normal form with sum `0` in any finite abelian group,
  `Finset.existsUnique_translate_sum_eq_zero`
  (`PaperLib/Combinatorics/BlockDesign/DifferenceSet.lean`), but not the prescribed sum `r` nor
  the equidistribution, which is why this file stays on Mathlib.

Ours: the standalone Mathlib-only `ZMod` formulation and proofs, with the 12-note pentatonic and
heptatonic corollaries.
-/

@[expose] public section

open scoped Pointwise

namespace ZMod

/-- Transposing a chord `s` by `t` adds `|s| * t` to the sum of its pitch classes mod `n`. -/
theorem sum_vadd_eq_add_card_mul {n : ℕ} (t : ZMod n) (s : Finset (ZMod n)) :
    ∑ x ∈ t +ᵥ s, x = ∑ x ∈ s, x + (s.card : ZMod n) * t := by
  rw [Finset.vadd_finset_def, Finset.sum_image (fun _ _ _ _ h => vadd_left_cancel t h)]
  simp only [vadd_eq_add]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Equidistribution by residue.** When `k` is coprime to `n`, equally many `k`-note chords on
`ZMod n` have pitch-class sum `r₁` as have sum `r₂`. -/
theorem card_powersetCard_sum_eq_of_coprime {n k : ℕ} [NeZero n] (h : Nat.Coprime k n)
    (r₁ r₂ : ZMod n) :
    ((Finset.univ : Finset (ZMod n)).powersetCard k |>.filter fun s => ∑ x ∈ s, x = r₁).card =
      ((Finset.univ : Finset (ZMod n)).powersetCard k |>.filter
        fun s => ∑ x ∈ s, x = r₂).card := by
  let ku : (ZMod n)ˣ := unitOfCoprime k h
  let d : ZMod n := (r₂ - r₁) * (ku⁻¹ : (ZMod n)ˣ)
  have hkd : (k : ZMod n) * d = r₂ - r₁ := by
    have hku : (ku : ZMod n) = (k : ZMod n) := coe_unitOfCoprime k h
    have hinv : (ku : ZMod n) * ((ku⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    dsimp [d]
    rw [← hku]
    linear_combination (r₂ - r₁) * hinv
  refine Finset.card_nbij' (fun s => d +ᵥ s) (fun s => (-d) +ᵥ s) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and] at hs ⊢
    refine ⟨by simpa using hs.1, ?_⟩
    rw [sum_vadd_eq_add_card_mul, hs.1, hs.2, hkd]
    ring
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and] at hs ⊢
    refine ⟨by simpa using hs.1, ?_⟩
    rw [sum_vadd_eq_add_card_mul, hs.1, hs.2, mul_neg, hkd]
    ring
  · intro s _
    simp [vadd_vadd]
  · intro s _
    simp [vadd_vadd]

/-- **Divisibility count.** When `k` is coprime to `n`, `n` times the number of `k`-note chords of
pitch-class sum `r` equals `n.choose k`. -/
theorem card_powersetCard_sum_eq_mul {n k : ℕ} [NeZero n] (h : Nat.Coprime k n) (r : ZMod n) :
    n * ((Finset.univ : Finset (ZMod n)).powersetCard k |>.filter fun s => ∑ x ∈ s, x = r).card =
      n.choose k := by
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun s : Finset (ZMod n) => ∑ x ∈ s, x)
    (s := (Finset.univ : Finset (ZMod n)).powersetCard k)
    (t := (Finset.univ : Finset (ZMod n))) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_powersetCard, Finset.card_univ, ZMod.card] at hpart
  have hconst : ∑ r' : ZMod n,
      ((Finset.univ : Finset (ZMod n)).powersetCard k |>.filter fun s => ∑ x ∈ s, x = r').card =
      n * ((Finset.univ : Finset (ZMod n)).powersetCard k |>.filter
        fun s => ∑ x ∈ s, x = r).card := by
    rw [Finset.sum_congr rfl fun r' _ => card_powersetCard_sum_eq_of_coprime h r' r,
      Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  omega

/-- **Canonical transposition normal form.** When `k` is coprime to `n`, every `k`-note chord `s`
has a unique transposition with pitch-class sum `r` (in particular sum `0`). -/
theorem existsUnique_translate_sum_eq {n k : ℕ} [NeZero n] (h : Nat.Coprime k n)
    (s : Finset (ZMod n)) (hs : s.card = k) (r : ZMod n) :
    ∃! t : ZMod n, ∑ x ∈ t +ᵥ s, x = r := by
  let ku : (ZMod n)ˣ := unitOfCoprime k h
  have hku : (ku : ZMod n) = (k : ZMod n) := coe_unitOfCoprime k h
  have hinv : (ku : ZMod n) * ((ku⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  refine ⟨(r - ∑ x ∈ s, x) * (ku⁻¹ : (ZMod n)ˣ), ?_, ?_⟩
  · dsimp only
    rw [sum_vadd_eq_add_card_mul, hs]
    linear_combination (r - ∑ x ∈ s, x) * hinv - (r - ∑ x ∈ s, x) * ((ku⁻¹ : (ZMod n)ˣ) : ZMod n) * hku
  · intro t ht
    rw [sum_vadd_eq_add_card_mul, hs] at ht
    have hkt : (k : ZMod n) * t = r - ∑ x ∈ s, x := eq_sub_of_add_eq' ht
    linear_combination -t * hinv + ((ku⁻¹ : (ZMod n)ˣ) : ZMod n) * (t * hku + hkt)

/-- On 12 notes, exactly 66 five-note (pentatonic-size) chords have each pitch-class sum mod 12. -/
theorem card_pentatonic_sum_eq_twelve (r : ZMod 12) :
    ((Finset.univ : Finset (ZMod 12)).powersetCard 5 |>.filter fun s => ∑ x ∈ s, x = r).card =
      66 := by
  have h := card_powersetCard_sum_eq_mul (n := 12) (k := 5) (by decide) r
  rw [show Nat.choose 12 5 = 792 by decide] at h
  omega

/-- On 12 notes, exactly 66 seven-note (diatonic-size) chords have each pitch-class sum mod 12. -/
theorem card_heptatonic_sum_eq_twelve (r : ZMod 12) :
    ((Finset.univ : Finset (ZMod 12)).powersetCard 7 |>.filter fun s => ∑ x ∈ s, x = r).card =
      66 := by
  have h := card_powersetCard_sum_eq_mul (n := 12) (k := 7) (by decide) r
  rw [show Nat.choose 12 7 = 792 by decide] at h
  omega

end ZMod
