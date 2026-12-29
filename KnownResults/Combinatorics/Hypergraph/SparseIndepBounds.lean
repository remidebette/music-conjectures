module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Three bounds for the independent sets of a sparse hypergraph

The theorem of Ajtai, Komlós, Pintz, Spencer and Szemerédi on the independent sets of sparse
hypergraphs has a short proof by Verstraëte and Wilson, which averages over the independent sets
`I` with weights `exp (-Z I)`. This file holds the three steps of that proof that are about
real numbers and finite sums only, with no hypergraph.

* `Finset.sum_exp_neg_mul_le`: the average of `Z` for the weights `exp (-Z)` is at most the
  logarithm of the number of terms, minus the logarithm of the sum of the weights. (The entropy
  of a distribution on `N` points is at most `log N`.)
* `Finset.card_le_exp_mul_div_pow`: a family of subsets of an `n`-set, each of at most `m`
  elements, has at most `(e n / m) ^ m` members.
* `Real.log_div_le_of_odds`: the end of the proof. A quantity `y` that is at least `p A` and at
  least `p A + (1 - p) / C * log ((1 - p) / p)`, for some `p > 0`, is at least
  `log A / (8 C)`: either `p` is large and the first term is, or `p` is small and the logarithm
  of the odds is large.

## Sources

* J. Verstraëte, C. Wilson, *Independent sets in hypergraphs*, arXiv:2409.19908: section 3,
  Claim 2, p. 5 (the average of the exponent, there by a tail estimate, and the count of
  independent sets), and the end of the proof of Claim 5, p. 8 (the choice of `p`).
* `notes/problems/green31-hypergraph-theorem.md`, points 2, 3 and 12 (the proof followed here,
  with its constants).
-/

@[expose] public section

namespace Finset

/-- **The average of the exponent.** For weights `exp (-Z i)` with sum `W` over a nonempty
finite set `s`, `∑ exp (-Z i) * Z i ≤ W * (log |s| - log W)`. -/
theorem sum_exp_neg_mul_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (Z : ι → ℝ) :
    ∑ i ∈ s, Real.exp (-Z i) * Z i ≤
      (∑ i ∈ s, Real.exp (-Z i)) * (Real.log #s - Real.log (∑ i ∈ s, Real.exp (-Z i))) := by
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ∑ i ∈ s, Real.exp (-Z i) := ⟨_, rfl⟩
  rw [← hW]
  have hWpos : 0 < W := by
    rw [hW]
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) hs
  have hN : 0 < (#s : ℝ) := by exact_mod_cast hs.card_pos
  have hN' : (#s : ℝ) ≠ 0 := hN.ne'
  have key : ∀ i ∈ s, Real.exp (-Z i) * (Z i + Real.log W - Real.log #s) ≤
      W / #s - Real.exp (-Z i) := by
    intro i _
    have hx : 0 < W * Real.exp (Z i) / #s := div_pos (mul_pos hWpos (Real.exp_pos _)) hN
    have h1 := Real.log_le_sub_one_of_pos hx
    rw [Real.log_div (mul_pos hWpos (Real.exp_pos _)).ne' hN.ne',
      Real.log_mul hWpos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-Z i)).le
    have h3 : Real.exp (-Z i) * Real.exp (Z i) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h4 : Real.exp (-Z i) * (W * Real.exp (Z i) / #s - 1) = W / #s - Real.exp (-Z i) := by
      calc Real.exp (-Z i) * (W * Real.exp (Z i) / #s - 1)
          = W * (Real.exp (-Z i) * Real.exp (Z i)) / #s - Real.exp (-Z i) := by ring
        _ = W / #s - Real.exp (-Z i) := by rw [h3, mul_one]
    rw [h4] at h2
    have h5 : Real.exp (-Z i) * (Z i + Real.log W - Real.log #s) =
        Real.exp (-Z i) * (Real.log W + Z i - Real.log #s) := by ring
    rw [h5]
    exact h2
  have hsum := Finset.sum_le_sum key
  have hL : ∑ i ∈ s, Real.exp (-Z i) * (Z i + Real.log W - Real.log #s) =
      ∑ i ∈ s, Real.exp (-Z i) * Z i + W * (Real.log W - Real.log #s) := by
    have h6 : W * (Real.log W - Real.log #s) =
        ∑ i ∈ s, Real.exp (-Z i) * (Real.log W - Real.log #s) := by
      rw [hW, Finset.sum_mul]
    rw [h6, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hR : ∑ i ∈ s, (W / #s - Real.exp (-Z i)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hW]
    have h7 : (#s : ℝ) * (W / #s) = W := by field_simp
    rw [h7, sub_self]
  rw [hL, hR] at hsum
  linarith

/-- **Few small sets.** A family of subsets of a set of `n` elements, each with at most `m`
elements, `1 ≤ m ≤ n`, has at most `(e n / m) ^ m` members. -/
theorem card_le_exp_mul_div_pow {V : Type*} [Fintype V]
    (F : Finset (Finset V)) {m : ℕ} (hm : 0 < m) (hmn : m ≤ Fintype.card V)
    (hF : ∀ I ∈ F, #I ≤ m) :
    (#F : ℝ) ≤ (Real.exp 1 * Fintype.card V / m) ^ m := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Fintype.card V := ⟨_, rfl⟩
  rw [← hn]
  rw [← hn] at hmn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hm.trans_le hmn
  have hm0' : (m : ℝ) ≠ 0 := hm0.ne'
  have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = m / n := ⟨_, rfl⟩
  have hx0 : 0 < x := by
    rw [hx]
    exact div_pos hm0 hn0
  have hx1 : x ≤ 1 := by
    rw [hx]
    exact (div_le_one hn0).mpr (by exact_mod_cast hmn)
  have hpow : ∀ k : ℕ, x ^ k ≤ 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      linarith [mul_nonneg (sub_nonneg.mpr ih) hx0.le]
  have h1 : (#F : ℝ) * x ^ m ≤ ∑ I ∈ F, x ^ #I := by
    calc (#F : ℝ) * x ^ m = ∑ _I ∈ F, x ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ I ∈ F, x ^ #I := Finset.sum_le_sum fun I hI => by
          have h : x ^ m = x ^ #I * x ^ (m - #I) := by
            rw [← pow_add, Nat.add_sub_cancel' (hF I hI)]
          rw [h]
          calc x ^ #I * x ^ (m - #I) ≤ x ^ #I * 1 :=
                mul_le_mul_of_nonneg_left (hpow _) (pow_nonneg hx0.le _)
            _ = x ^ #I := mul_one _
  have h2 : ∑ I ∈ F, x ^ #I ≤ ∑ I : Finset V, x ^ #I :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun I _ _ => pow_nonneg hx0.le _
  have h3 : ∑ I : Finset V, x ^ #I = (1 + x) ^ n := by
    have h := Finset.prod_one_add (f := fun _ : V => x) (univ : Finset V)
    rw [Finset.prod_const, Finset.card_univ, ← hn, Finset.powerset_univ] at h
    rw [h]
    exact Finset.sum_congr rfl fun t _ => (Finset.prod_const x).symm
  have h4 : (1 + x) ^ n ≤ Real.exp m := by
    have h : (1 + x) ^ n ≤ Real.exp x ^ n :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) n
    have e : Real.exp x ^ n = Real.exp m := by
      have hxn : x * n = m := by
        rw [hx]
        field_simp
      rw [← Real.rpow_natCast, ← Real.exp_mul, hxn]
    rw [e] at h
    exact h
  have hxm : 0 < x ^ m := pow_pos hx0 m
  have h5 : (#F : ℝ) * x ^ m ≤ Real.exp m := h1.trans (h2.trans (h3.le.trans h4))
  have e2 : (Real.exp 1 * n / m) ^ m * x ^ m = Real.exp m := by
    have h : Real.exp 1 * n / m * x = Real.exp 1 := by
      rw [hx]
      field_simp
    rw [← mul_pow, h, ← Real.rpow_natCast, Real.exp_one_rpow]
  rw [← e2] at h5
  exact le_of_mul_le_mul_right h5 hxm

end Finset

namespace Real

/-- **Whatever the odds.** Let `0 < p`, `A ≥ 16` and `C ≥ 1`. A real `y` with `p A ≤ y` and
`p A + (1 - p) / C * log ((1 - p) / p) ≤ y` satisfies `log A / (8 C) ≤ y`. -/
theorem log_div_le_of_odds {p A C y : ℝ} (hp0 : 0 < p) (hA : 16 ≤ A) (hC : 1 ≤ C)
    (h1 : p * A ≤ y) (h2 : p * A + (1 - p) / C * Real.log ((1 - p) / p) ≤ y) :
    Real.log A / (8 * C) ≤ y := by
  have hA0 : 0 < A := by linarith
  have hC0 : 0 < C := by linarith
  have hs : 0 < √A := Real.sqrt_pos.mpr hA0
  have hs4 : 4 ≤ √A := by
    have h : √(4 ^ 2 : ℝ) = 4 := Real.sqrt_sq (by norm_num)
    have h' : (4 ^ 2 : ℝ) ≤ A := by linarith
    rw [← h]
    exact Real.sqrt_le_sqrt h'
  have hss : √A * √A = A := Real.mul_self_sqrt hA0.le
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  have hlog2 : Real.log 2 ≤ Real.log A / 4 := by
    have h16 : Real.log ((2 : ℝ) ^ 4) = 4 * Real.log 2 := by
      rw [Real.log_pow]
      norm_num
    have h : Real.log ((2 : ℝ) ^ 4) ≤ Real.log A :=
      (Real.log_le_log_iff (by norm_num) hA0).mpr (by linarith)
    linarith
  by_cases h : 1 ≤ p * √A
  · -- `p` is large: the first term
    have h3 : √A ≤ p * A := by
      calc √A = 1 * √A := (one_mul _).symm
        _ ≤ p * √A * √A := mul_le_mul_of_nonneg_right h hs.le
        _ = p * A := by rw [mul_assoc, hss]
    have h4 : Real.log A / 2 ≤ √A := by
      have h5 := Real.log_le_sub_one_of_pos hs
      rw [Real.log_sqrt hA0.le] at h5
      linarith
    have hinv : 1 / C ≤ 1 := (div_le_one hC0).mpr hC
    have h6 : Real.log A / (8 * C) = Real.log A / 8 * (1 / C) := by ring
    have h7 : Real.log A / 8 * (1 / C) ≤ Real.log A / 8 * 1 :=
      mul_le_mul_of_nonneg_left hinv (div_nonneg hlogA (by norm_num))
    linarith
  · -- `p` is small: the odds
    rw [not_le] at h
    have hp4 : p * 4 ≤ p * √A := mul_le_mul_of_nonneg_left hs4 hp0.le
    have hq : 1 / 2 ≤ 1 - p := by linarith
    have hratio : √A / 2 ≤ (1 - p) / p := by
      rw [le_div_iff₀ hp0]
      linarith
    have hlog : Real.log A / 4 ≤ Real.log ((1 - p) / p) := by
      have h5 : Real.log (√A / 2) ≤ Real.log ((1 - p) / p) :=
        (Real.log_le_log_iff (div_pos hs (by norm_num)) (div_pos (by linarith) hp0)).mpr hratio
      rw [Real.log_div hs.ne' (by norm_num), Real.log_sqrt hA0.le] at h5
      linarith
    have hpA : 0 ≤ p * A := mul_nonneg hp0.le hA0.le
    have h6 : (1 - p) / C * (Real.log A / 4) ≤ (1 - p) / C * Real.log ((1 - p) / p) :=
      mul_le_mul_of_nonneg_left hlog (div_nonneg (by linarith) hC0.le)
    have h7 : 1 / 2 / C * (Real.log A / 4) ≤ (1 - p) / C * (Real.log A / 4) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq hC0.le) (by linarith)
    have h8 : Real.log A / (8 * C) = 1 / 2 / C * (Real.log A / 4) := by ring
    linarith

end Real
