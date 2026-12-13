module

public import MusicConjectures.Regions.StepsOneTwo
public import PaperLib.Data.Nat.Tribonacci
public import PaperLib.Algebra.LinearRecurrence.NBonacci

/-!
# Steps 1 and 2: the count in terms of the tribonacci numbers, and its growth

`MusicConjectures.StepsOneTwo` counts the runs of `n` notes by `runCount` (`1, 1, 1, 3, 5, 9,
17, 31, ...`), a solution of the tribonacci recurrence with its own initial values. Here it is
written with the tribonacci numbers `T` of PaperLib (`Nat.trib`: `0, 1, 1, 2, 4, 7, 13, ...`):

* `runCount_add_trib`: `runCount n + T (n + 2) = T n + 2 T (n + 1)`;
* `runCount_succ_add_trib`: `runCount (n + 1) + T n = T (n + 2)`, so the number of runs of
  `n + 1` notes is `T (n + 2) - T n`;
* `tendsto_runCount_succ_div`: the ratio `runCount (n + 1) / runCount n` tends to the tribonacci
  constant `β ≈ 1.839`, the real root of `x³ = x² + x + 1` (PaperLib's
  `LinearRecurrence.nBonacciConstant 3`);
* `tendsto_runCount_div_pow`: more precisely, `runCount n / β ^ n` tends to a nonzero limit.

PaperLib (google-deepmind/formal-papers, release v4.36.0) is AI-written and only agent-reviewed;
the statements used here were read before use:

* `Nat.trib`, `Nat.trib_add_three` (`PaperLib/Data/Nat/Tribonacci.lean`);
* `LinearRecurrence.nBonacci`, `nBonacci_add`, `nBonacci_lt`, `nBonacci_pred`, `nBonacci_self`,
  `nBonacciConstant`, `nBonacciConstant_mem_Ioo`, `hasUniqueSimpleDominantRoot_nBonacci`
  (`PaperLib/Algebra/LinearRecurrence/NBonacci.lean`);
* `LinearRecurrence.tendsto_div_pow_dominantCoeff`, `LinearRecurrence.dominantCoeff_ne_zero`
  (`PaperLib/Algebra/LinearRecurrence/DominantRoot.lean`): a rational sequence with a unique
  simple dominant root `α` is asymptotic to `c α ^ n` with `c ≠ 0`.
-/

@[expose] public section

namespace MusicConjectures.StepsOneTwo

open Filter Topology LinearRecurrence

/-! ### `runCount` and `Nat.trib` -/

/-- `runCount n + T (n + 2) = T n + 2 T (n + 1)`, with `T` the tribonacci numbers. -/
theorem runCount_add_trib (n : ℕ) :
    runCount n + Nat.trib (n + 2) = Nat.trib n + 2 * Nat.trib (n + 1) := by
  have key : ∀ n, (runCount n + Nat.trib (n + 2) = Nat.trib n + 2 * Nat.trib (n + 1)) ∧
      (runCount (n + 1) + Nat.trib (n + 3) = Nat.trib (n + 1) + 2 * Nat.trib (n + 2)) ∧
      (runCount (n + 2) + Nat.trib (n + 4) = Nat.trib (n + 2) + 2 * Nat.trib (n + 3)) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      have h1 := runCount_add_three n
      have h2 := Nat.trib_add_three (n + 2)
      have h3 := Nat.trib_add_three (n + 1)
      have h4 := Nat.trib_add_three n
      simp only [show n + 1 + 2 = n + 3 by omega, show n + 1 + 4 = n + 5 by omega,
        show n + 1 + 3 = n + 4 by omega, show n + 1 + 1 = n + 2 by omega] at *
      omega
  exact (key n).1

/-- **The runs of `n + 1` notes number `T (n + 2) - T n`**: `runCount (n + 1) + T n = T (n + 2)`. -/
theorem runCount_succ_add_trib (n : ℕ) : runCount (n + 1) + Nat.trib n = Nat.trib (n + 2) := by
  have h1 := runCount_add_trib (n + 1)
  have h2 := Nat.trib_add_three n
  simp only [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega] at h1
  omega

/-! ### PaperLib's `nBonacci 3` is `Nat.trib` shifted by one -/

theorem nBonacci_three_add_three (m : ℕ) :
    nBonacci 3 (m + 3) = nBonacci 3 m + nBonacci 3 (m + 1) + nBonacci 3 (m + 2) := by
  simpa [Finset.sum_range_succ, add_assoc] using nBonacci_add (n := 3) (by omega) m

/-- `nBonacci 3 (k + 1) = T k`: PaperLib's two tribonacci sequences, `0, 0, 1, 1, 2, ...` and
`0, 1, 1, 2, ...`, differ by a shift. -/
theorem nBonacci_three_succ (k : ℕ) : nBonacci 3 (k + 1) = Nat.trib k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => exact nBonacci_lt (by omega)
    | 1, _ => exact nBonacci_pred (by omega)
    | 2, _ => exact nBonacci_self (by omega)
    | k + 3, ih =>
      rw [show k + 3 + 1 = (k + 1) + 3 by omega, nBonacci_three_add_three, Nat.trib_add_three,
        ih k (by omega), ih (k + 1) (by omega), ih (k + 2) (by omega)]
      ring

/-- `runCount n + N n = T (n + 1)` with `N = nBonacci 3`. -/
theorem runCount_add_nBonacci (n : ℕ) : runCount n + nBonacci 3 n = Nat.trib (n + 1) := by
  cases n with
  | zero => rw [nBonacci_lt (by omega)]; rfl
  | succ n => rw [nBonacci_three_succ]; exact runCount_succ_add_trib n

/-- `runCount n = N (n + 2) - N n` with `N = nBonacci 3`, as real numbers. -/
theorem runCount_eq_nBonacci (n : ℕ) :
    (runCount n : ℝ) = (nBonacci 3 (n + 2) : ℝ) - nBonacci 3 n := by
  rw [show n + 2 = (n + 1) + 1 by omega, nBonacci_three_succ (n + 1), eq_sub_iff_add_eq]
  exact_mod_cast runCount_add_nBonacci n

/-! ### Growth -/

/-- If `f n / r ^ n` has a nonzero limit, then `f (n + 1) / f n` tends to `r`. -/
theorem tendsto_succ_div_of_tendsto_div_pow {f : ℕ → ℝ} {r L : ℝ} (hr : r ≠ 0) (hL : L ≠ 0)
    (h : Tendsto (fun n => f n / r ^ n) atTop (𝓝 L)) :
    Tendsto (fun n => f (n + 1) / f n) atTop (𝓝 r) := by
  have h1 := h.comp (tendsto_add_atTop_nat 1)
  have h2 := (tendsto_const_nhds (x := r)).mul (h1.div h hL)
  rw [div_self hL, mul_one] at h2
  refine h2.congr fun n => ?_
  simp only [Pi.div_apply, Function.comp_apply]
  by_cases hf : f n = 0
  · simp [hf]
  · rw [pow_succ]
    field_simp

/-- The tribonacci constant `β ≈ 1.839`, the real root of `x ^ 3 = x ^ 2 + x + 1`. -/
noncomputable abbrev tribConstant : ℝ := nBonacciConstant 3

theorem one_lt_tribConstant : 1 < tribConstant := (nBonacciConstant_mem_Ioo (by omega)).1

/-- **`runCount n` grows like `C β ^ n`** with `C ≠ 0`, `β` the tribonacci constant. -/
theorem tendsto_runCount_div_pow :
    ∃ C : ℝ, C ≠ 0 ∧
      Tendsto (fun n => (runCount n : ℝ) / tribConstant ^ n) atTop (𝓝 C) := by
  set r := tribConstant
  have hr : 1 < r := one_lt_tribConstant
  have hr0 : r ≠ 0 := by positivity
  have hu := hasUniqueSimpleDominantRoot_nBonacci (n := 3) (by omega)
  set A := dominantCoeff (fun k => (nBonacci 3 k : ℚ)) r
  have hA : A ≠ 0 := dominantCoeff_ne_zero hu hr0
  have hlim : Tendsto (fun k => (nBonacci 3 k : ℝ) / r ^ k) atTop (𝓝 A) := by
    simpa using tendsto_div_pow_dominantCoeff hu hr0
  have hlim2 : Tendsto (fun k => r ^ 2 * ((nBonacci 3 (k + 2) : ℝ) / r ^ (k + 2))) atTop
      (𝓝 (r ^ 2 * A)) :=
    tendsto_const_nhds.mul (hlim.comp (tendsto_add_atTop_nat 2))
  refine ⟨r ^ 2 * A - A, ?_, (hlim2.sub hlim).congr fun n => ?_⟩
  · rw [← sub_one_mul]
    refine mul_ne_zero ?_ hA
    nlinarith
  · rw [runCount_eq_nBonacci, pow_add]
    field_simp

/-- **The ratio of consecutive counts tends to the tribonacci constant** `β ≈ 1.839`. -/
theorem tendsto_runCount_succ_div :
    Tendsto (fun n => (runCount (n + 1) : ℝ) / runCount n) atTop (𝓝 tribConstant) := by
  obtain ⟨C, hC, h⟩ := tendsto_runCount_div_pow
  exact tendsto_succ_div_of_tendsto_div_pow (by have := one_lt_tribConstant; positivity) hC h

end MusicConjectures.StepsOneTwo
