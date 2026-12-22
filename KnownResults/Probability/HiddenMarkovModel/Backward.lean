module

public import TauCeti.Probability.HiddenMarkovModel.Forward

/-!
# The backward variable and the smoothing probabilities of a hidden Markov model

For Tau Ceti's hidden Markov models `M : TauCeti.HMM S Y` and an observation sequence `y`, the
**backward variable** `M.backward y n t s` is defined by the backward recursion
```
backward y n n s = 1,
backward y n t s = ∑' s', trans s s' * dens s' (y (t + 1)) * backward y n (t + 1) s'   (t < n).
```
It completes Tau Ceti's forward variable `M.forward`:

* `TauCeti.HMM.likelihood_eq_tsum_forward_mul_backward`: at every time `t ≤ n` the likelihood
  of the observations up to `n` is `∑' s, forward y t s * backward y n t s`;
* `TauCeti.HMM.forward_mul_backward_eq_tsum`: `forward y t s * backward y n t s` is the sum of
  the joint density over the state paths of length `n + 1` that are at `s` at time `t`;
* `TauCeti.HMM.tsum_smoothing`: so the **smoothing probabilities**
  `smoothing y n t s = forward y t s * backward y n t s / likelihood y n` sum to `1` over the
  states, when the likelihood is nonzero and finite.

That the smoothing probabilities are the conditional law of the state at time `t` given the
observations up to `n` is `HiddenMarkovModel/Posterior.lean`.

The proof goes through a forward variable with a weight `g u s` at each time and state
(`weightedForward`, `weightedForward_eq_tsum`), and the invariance of
`∑' s, weightedForward g y u s * backward y n u s` in `u` once the weights are `1`.

## Source

L. R. Rabiner, *A tutorial on hidden Markov models and selected applications in speech
recognition*, Proc. IEEE 77 (1989), https://doi.org/10.1109/5.18626: the backward variable,
eqs. (23)–(25) p. 263, and the probability `γ_t(i)` of the state at time `t` given the
observations: definition (26), formula (27) and sum to one (28), p. 263. The name "smoothing"
and the condition that the likelihood be nonzero and finite are ours. The proofs are ours.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Classical

namespace TauCeti.HMM

variable {S Y : Type*} [MeasurableSpace Y] (M : HMM S Y)

/-- The backward variable over `k` remaining steps from time `t`. -/
def backwardSteps (y : ℕ → Y) : ℕ → ℕ → S → ℝ≥0∞
  | 0, _, _ => 1
  | k + 1, t, s => ∑' s', M.trans s s' * M.dens s' (y (t + 1)) * backwardSteps y k (t + 1) s'

/-- The **backward variable** of `M` along `y` with horizon `n`: at time `t` and state `s`, the
sum over the continuations of the path from `s` at time `t` to time `n` of their transition
probabilities and emission densities. -/
def backward (y : ℕ → Y) (n t : ℕ) (s : S) : ℝ≥0∞ :=
  M.backwardSteps y (n - t) t s

@[simp]
theorem backward_self (y : ℕ → Y) (n : ℕ) (s : S) : M.backward y n n s = 1 := by
  simp [backward, backwardSteps]

/-- The backward recursion. -/
theorem backward_of_lt (y : ℕ → Y) {n t : ℕ} (h : t < n) (s : S) :
    M.backward y n t s =
      ∑' s', M.trans s s' * M.dens s' (y (t + 1)) * M.backward y n (t + 1) s' := by
  rw [backward, show n - t = (n - (t + 1)) + 1 by omega]
  rfl

/-- The forward variable with a weight `g u s` at each time `u` and state `s`. -/
def weightedForward (g : ℕ → S → ℝ≥0∞) (y : ℕ → Y) : ℕ → S → ℝ≥0∞
  | 0, s => M.init s * M.dens s (y 0) * g 0 s
  | t + 1, s' =>
    (∑' s, weightedForward g y t s * M.trans s s') * M.dens s' (y (t + 1)) * g (t + 1) s'

/-- With weights `1`, the weighted forward variable is the forward variable. -/
theorem weightedForward_one (y : ℕ → Y) :
    M.weightedForward (fun _ _ ↦ 1) y = M.forward y := by
  funext t
  induction t with
  | zero => funext s; simp [weightedForward]
  | succ t ih => funext s; simp [weightedForward, ih]

/-- The weighted forward variable is the sum, over the state paths that are at `s` at time `t`,
of their joint density times the product of the weights along the path. -/
theorem weightedForward_eq_tsum (g : ℕ → S → ℝ≥0∞) (y : ℕ → Y) (t : ℕ) (s : S) :
    M.weightedForward g y t s = ∑' x : Fin t → S,
      M.jointDensity (fun i ↦ (Fin.snoc x s : Fin (t + 1) → S) (Fin.clamp i t)) y t *
        ∏ i : Fin (t + 1), g i ((Fin.snoc x s : Fin (t + 1) → S) i) := by
  induction t generalizing s with
  | zero =>
    rw [tsum_eq_single (Fin.elim0 : Fin 0 → S) fun x hx ↦ (hx (Subsingleton.elim _ _)).elim]
    simp [weightedForward, Fin.clamp_eq_last, Fin.snoc_zero]
  | succ t ih =>
    conv_rhs => rw [← (Fin.snocEquiv fun _ ↦ S).tsum_eq, tsum_prod']
    simp only [Fin.snocEquiv_apply, M.jointDensity_snoc_clamp, Fin.snoc_last,
      Fin.prod_univ_castSucc (n := t + 1), Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_last]
    rw [weightedForward, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
    congr 1
    funext s''
    rw [ih, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
    congr 1
    funext x
    ring

/-- Once the weights are `1` from time `t₀ + 1` on, `∑' s, weightedForward g y u s *
backward y n u s` does not depend on `u` in `[t₀, n]`. -/
theorem tsum_weightedForward_mul_backward (g : ℕ → S → ℝ≥0∞) (y : ℕ → Y) {t₀ n : ℕ}
    (hg : ∀ u, t₀ < u → ∀ s, g u s = 1) {u : ℕ} (hu : t₀ ≤ u) (hun : u ≤ n) :
    ∑' s, M.weightedForward g y u s * M.backward y n u s = ∑' s, M.weightedForward g y n s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hun
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [show u + (k + 1) = u + 1 + k by omega, ← ih (u := u + 1) (by omega) (by omega)]
    simp_rw [M.backward_of_lt y (show u < u + 1 + k by omega), ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    congr 1
    funext s'
    rw [weightedForward, hg (u + 1) (by omega), mul_one, ← ENNReal.tsum_mul_right,
      ← ENNReal.tsum_mul_right]
    congr 1
    funext s
    ring

/-- **The likelihood split at any time** (Rabiner (27)): for `t ≤ n` the likelihood of the
observations up to time `n` is `∑' s, forward y t s * backward y n t s`. -/
theorem likelihood_eq_tsum_forward_mul_backward (y : ℕ → Y) {n t : ℕ} (h : t ≤ n) :
    M.likelihood y n = ∑' s, M.forward y t s * M.backward y n t s := by
  have := M.tsum_weightedForward_mul_backward (fun _ _ ↦ 1) y (t₀ := 0) (fun _ _ _ ↦ rfl)
    (Nat.zero_le t) h
  rw [weightedForward_one] at this
  rw [this, likelihood_def]

/-- The weights that keep only the paths at `s₀` at time `t`. -/
def pinWeight (t : ℕ) (s₀ : S) (u : ℕ) (s : S) : ℝ≥0∞ :=
  if u = t then (if s = s₀ then 1 else 0) else 1

theorem weightedForward_pinWeight_of_lt (y : ℕ → Y) {t u : ℕ} (h : u < t) (s₀ : S) :
    M.weightedForward (pinWeight t s₀) y u = M.forward y u := by
  induction u with
  | zero => funext s; simp [weightedForward, pinWeight, h.ne]
  | succ u ih =>
    funext s
    simp [weightedForward, pinWeight, h.ne, ih (by omega)]

theorem weightedForward_pinWeight_self (y : ℕ → Y) (t : ℕ) (s₀ s : S) :
    M.weightedForward (pinWeight t s₀) y t s = M.forward y t s * if s = s₀ then 1 else 0 := by
  cases t with
  | zero => simp [weightedForward, pinWeight]
  | succ t =>
    simp only [weightedForward, M.weightedForward_pinWeight_of_lt y (Nat.lt_succ_self t),
      forward_succ]
    simp [pinWeight]

/-- **Forward times backward** (Rabiner (26)–(27)): `forward y t s * backward y n t s` is the sum
of the joint density over the state paths `x : Fin (n + 1) → S` with `x t = s`. -/
theorem forward_mul_backward_eq_tsum (y : ℕ → Y) {n t : ℕ} (h : t ≤ n) (s : S) :
    M.forward y t s * M.backward y n t s = ∑' x : Fin (n + 1) → S,
      if x ⟨t, Nat.lt_succ_of_le h⟩ = s then M.jointDensity (fun i ↦ x (Fin.clamp i n)) y n
      else 0 := by
  have key := M.tsum_weightedForward_mul_backward (pinWeight t s) y (t₀ := t)
    (fun u hu _ ↦ by simp [pinWeight, hu.ne']) le_rfl h
  simp_rw [weightedForward_pinWeight_self, mul_assoc, mul_comm (ite _ _ _), ← mul_assoc] at key
  rw [tsum_eq_single s fun s' hs' ↦ by simp [hs']] at key
  simp only [↓reduceIte, mul_one] at key
  rw [key]
  conv_rhs => rw [← (Fin.snocEquiv fun _ ↦ S).tsum_eq, tsum_prod']
  congr 1
  funext s'
  rw [weightedForward_eq_tsum]
  congr 1
  funext x
  simp only [Fin.snocEquiv_apply]
  rw [Finset.prod_eq_single (⟨t, Nat.lt_succ_of_le h⟩ : Fin (n + 1))
    (fun i _ hi ↦ by
      have : (i : ℕ) ≠ t := fun hit ↦ hi (Fin.ext hit)
      simp [pinWeight, this])
    (by simp)]
  simp only [pinWeight, ↓reduceIte]
  split_ifs <;> simp_all

/-- The **smoothing probability** of the state `s` at time `t` given the observations up to
time `n`: `forward y t s * backward y n t s / likelihood y n` (Rabiner's `γ_t(s)`, eq. (27)). Its
probabilistic meaning is `HiddenMarkovModel/Posterior.lean`. -/
def smoothing (y : ℕ → Y) (n t : ℕ) (s : S) : ℝ≥0∞ :=
  M.forward y t s * M.backward y n t s / M.likelihood y n

/-- When the likelihood is nonzero and finite, the smoothing probabilities at a time `t ≤ n` sum
to `1`. -/
theorem tsum_smoothing (y : ℕ → Y) {n t : ℕ} (h : t ≤ n) (h0 : M.likelihood y n ≠ 0)
    (htop : M.likelihood y n ≠ ∞) : ∑' s, M.smoothing y n t s = 1 := by
  simp only [smoothing, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ← M.likelihood_eq_tsum_forward_mul_backward y h,
    ENNReal.mul_inv_cancel h0 htop]

end TauCeti.HMM
