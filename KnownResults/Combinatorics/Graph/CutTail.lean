module

public import KnownResults.Combinatorics.Graph.CoprimeCount
public import KnownResults.Combinatorics.Graph.TotientSum
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Enough cuts for every modulus from `1200²` on

* **`CyclicCut.enough_of_large`**: for `m ≥ 1440000` and any `a`, one of `a`, `a + 1`, `a + 2` has enough
  cuts. The discrepancies are bounded by numbers of divisors, whose sum up to `n` is at most
  `n (1 + log n)`, and the sum of `φ` by `CyclicCut.le_totientSum`.

**Source.** J. Chen, J. Ou, Y.-L. Qin, B. Xia and K. Yuan, "Hamilton cycles in generalized dihedral
Cayley graphs and digraphs", preprint, [arXiv:1810.13311](https://arxiv.org/abs/1810.13311) (v3),
proof of Proposition 3.2, pp. 10–11, with other constants.
-/

@[expose] public section

namespace CyclicCut

theorem sum_card_divisors_le {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.Ico 1 n, (k.divisors.card : ℝ) ≤ n * (1 + Real.log n) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := ArithmeticFunction.sum_Ioc_zeta_pow_le_mul_one_add_log_pow 2 h1
  rw [Nat.floor_natCast] at h
  calc ∑ k ∈ Finset.Ico 1 n, (k.divisors.card : ℝ)
      ≤ ∑ k ∈ Finset.Ioc 0 n, (k.divisors.card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => by have := Finset.mem_Ico.1 hk; exact Finset.mem_Ioc.2 (by omega))
          fun _ _ _ => by positivity
    _ ≤ _ := by
        refine le_trans (Finset.sum_le_sum fun k hk => ?_) (h.trans_eq (by norm_num))
        have hk0 : k ≠ 0 := by have := Finset.mem_Ioc.1 hk; omega
        have := ArithmeticFunction.card_divisors_pow_le_zeta_pow 1 hk0
        simpa using (by exact_mod_cast this :
          ((k.divisors.card ^ 1 : ℕ) : ℝ) ≤ ((ArithmeticFunction.zeta ^ 2 ^ 1) k : ℕ))

theorem log_le_of_pow {x : ℝ} (hx : 0 < x) : Real.log x ≤ 6.6247 + x / 2048 := by
  have h1 : Real.log (x / 2048) ≤ x / 2048 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log 2048 = 11 * Real.log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]; norm_num
  rw [Real.log_div hx.ne' (by norm_num), h2] at h1
  have := Real.log_two_lt_d9
  linarith

/-- **Enough cuts for every modulus from `1200²` on.** -/
theorem enough_of_large {m : ℕ} (hm : 1440000 ≤ m) (a : ℕ) :
    ∃ k < 3, Enough m ((a + k) % m) := by
  obtain ⟨r, h1, h2⟩ : ∃ r, r * r ≤ m ∧ m < (r + 1) * (r + 1) :=
    ⟨m.sqrt, Nat.sqrt_le m, Nat.lt_succ_sqrt m⟩
  have hr : 1200 ≤ r := by
    by_contra! h
    have : (r + 1) * (r + 1) ≤ 1200 * 1200 := Nat.mul_le_mul h h
    omega
  refine enough_of_ratio (c := 0.265) (fun k => (k.divisors.card : ℚ)) (by omega) h1 h2
    (by norm_num) (fun n h0 hn => ?_)
    (fun k hk _ => (isTwoSided_card_divisors k hk).hasDiscrepancy) (fun _ => by positivity) ?_ a
  · rcases Nat.lt_or_ge n 200 with h | h
    · have key : ∀ n < 200, 265 * (n * (n + 1)) ≤ 1000 * totientSum n := by decide +kernel
      have : (265 * (n * (n + 1)) : ℚ) ≤ 1000 * totientSum n := by exact_mod_cast key n h
      linarith
    · have h3 := le_totientSum n
      have h4 : (200 : ℚ) ≤ n := by exact_mod_cast h
      nlinarith
  · have h3 := sum_card_divisors_le (n := 2 * r) (by omega)
    have hr' : (1200 : ℝ) ≤ r := by exact_mod_cast hr
    have h4 := log_le_of_pow (x := ((2 * r : ℕ) : ℝ)) (by push_cast; linarith)
    have h5 : ∑ k ∈ Finset.Ico 1 (2 * r), (k.divisors.card : ℝ) ≤
        (2 * r) * (7.6247 + r / 1024) := by
      refine h3.trans ?_
      push_cast at h4 ⊢
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 : (r * r + 2 : ℝ) <
        4 * (1 + 0.265 * (r * r) - ∑ k ∈ Finset.Ico 1 (2 * r), (k.divisors.card : ℝ)) := by
      nlinarith
    exact_mod_cast (by push_cast; norm_num at h6 ⊢; linarith :
      (((r * r + 2 : ℚ)) : ℝ) <
        ((4 * (1 + 0.265 * (r * r) - ∑ k ∈ Finset.Ico 1 (2 * r), (k.divisors.card : ℚ)) : ℚ) : ℝ))

end CyclicCut
