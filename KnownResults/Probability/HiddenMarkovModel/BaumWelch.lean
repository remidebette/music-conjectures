module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import KnownResults.Probability.HiddenMarkovModel.Backward
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Baum–Welch re-estimation does not decrease the likelihood

A hidden Markov model with finitely many states `S` and finitely many observation values `V` is
given by an initial law `a`, a transition matrix `A` and an emission matrix `B`. For observations
`y 0, …, y n`, `pathWeight y n a A B x` is the probability of the state path `x` together with the
observations, and its sum over the paths is the likelihood.

One step of Baum–Welch replaces the parameters by the expected counts of initial states,
transitions and emissions under the old model, each row divided by its total (`reestInit`,
`reestTrans`, `reestEmit`). Where a state has expected count zero (the old model gives no weight to
the paths through it), the row cannot be normalized, and the old row is kept.

## Main results

* `sum_mul_log_le_sum_mul_log_div`: Gibbs' inequality for one row.
* `sum_pathWeight_le_of_reestimate`: if the old likelihood is positive and the new parameters take
  the normalized counts on every row whose count is positive (anything nonnegative elsewhere), the
  likelihood does not decrease.
* `sum_pathWeight_le_reestimate`: the same for the Baum–Welch step itself, which keeps the old row
  where the count is zero; `sum_reestTrans`, `sum_reestEmit`, `sum_reestInit`: it gives stochastic
  rows again.
* On Tau Ceti's hidden Markov models (`TauCeti.HMM.ofPMF`, finite states and observation values):
  `TauCeti.HMM.likelihood_ofPMF` (the likelihood is the real one, as an extended real),
  `TauCeti.HMM.baumWelch` (the step, again a `TauCeti.HMM`) and
  `TauCeti.HMM.likelihood_le_likelihood_baumWelch`: the re-estimated model gives the observations
  at least the old likelihood.
* The expected counts are forward–backward products (`HiddenMarkovModel/Backward.lean`):
  `ofReal_initCount`, `ofReal_emitCount`, and `baumWelch_init`: the re-estimated initial law is the
  smoothing law at time `0`. The transition counts would need the pair probabilities `ξₜ`
  (Rabiner's (36)–(38)), not defined here.

## Proof

Write `Q(λ, λ') = ∑ₓ P(x, y | λ) log P(x, y | λ')`. The sum is taken only over the paths of positive
old weight; on those the new weight is positive too, since every count it uses is at least the
path's old weight, so no logarithm of `0` appears (Lean's `log 0 = 0` would give a wrong value).
`Q(λ, ·)` splits into one sum per row of the parameters, counts times logarithms, and Gibbs'
inequality for each row gives `Q(λ, λ) ≤ Q(λ, λ')`; no maximum is needed. Concavity of the
logarithm, `log u ≤ u - 1` with `u = P(x, y | λ') / P(x, y | λ)`, then gives
`P(y | λ') - P(y | λ) ≥ Q(λ, λ') - Q(λ, λ) ≥ 0`.

The proof works with real parameters; `TauCeti.HMM.jointDensity_ofPMF` identifies `pathWeight`
with Tau Ceti's joint density of the model `ofPMF`, read in the reals. Gibbs'
inequality is in Mathlib for measures (`InformationTheory.KullbackLeibler`); the finite form for
one row of counts against a subprobability row is proved here directly.

## Source

L. R. Rabiner, *A tutorial on hidden Markov models and selected applications in speech
recognition*, Proc. IEEE 77 (1989), https://doi.org/10.1109/5.18626: the re-estimation formulas
(40a)–(40c), the auxiliary function (41) and the inequality (42), p. 265, stated there without
proof; Rabiner credits the result to Baum and his colleagues. L. E. Baum, T. Petrie, G. Soules,
N. Weiss, *A maximization technique occurring in the statistical analysis of probabilistic
functions of Markov chains*, Ann. Math. Statist. 41(1) (1970) 164–171,
https://doi.org/10.1214/aoms/1177697196: Theorem 2.1, p. 165, with its proof (if their auxiliary
function `Q(λ, λ̄)` is at least `Q(λ, λ)`, then `P(λ̄) ≥ P(λ)`), and pp. 170–171 for the explicit
re-estimation formulas in the discrete case. Ours differs from theirs in three ways: their `Q` is
not normalised (it is the likelihood times Rabiner's (41)); they assume positive densities, while
the argument here works on the support and allows zeros; and their chain starts at an unobserved
state `x₀`, while in Rabiner's model, used here, the first state already emits. The argument
through the auxiliary function is sketched in F. Yang, S. Balakrishnan, M. J. Wainwright,
*Statistical and computational guarantees for the Baum–Welch algorithm*,
https://arxiv.org/abs/1512.08269v1, §2.2 p. 6, the lower bound (9) and the M-step (10). The proofs
here are ours. Neither the strict increase away from fixed points nor the convergence of the
iteration is stated here.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace HiddenMarkovModel.BaumWelch

/-- **Gibbs' inequality**, in the form used here: for nonnegative counts `c` and a
subprobability `θ` that is positive wherever `c` is, `∑ c log θ ≤ ∑ c log (c / ∑ c)`. -/
theorem sum_mul_log_le_sum_mul_log_div {ι : Type*} [Fintype ι] (c θ : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hθ : ∀ i, 0 ≤ θ i) (hθ1 : ∑ i, θ i ≤ 1)
    (hpos : ∀ i, 0 < c i → 0 < θ i) :
    ∑ i, c i * log (θ i) ≤ ∑ i, c i * log (c i / ∑ j, c j) := by
  set C := ∑ j, c j
  have hC : 0 ≤ C := sum_nonneg fun i _ ↦ hc i
  have key : ∀ i, c i * log (θ i) - c i * log (c i / C) ≤ θ i * C - c i := fun i ↦ by
    rcases (hc i).eq_or_lt with h0 | hpi
    · rw [← h0]; simp only [zero_mul, sub_zero]; exact mul_nonneg (hθ i) hC
    · have hCpos : 0 < C := lt_of_lt_of_le hpi (single_le_sum (fun j _ ↦ hc j) (mem_univ i))
      have hθi := hpos i hpi
      have hq : 0 < θ i / (c i / C) := div_pos hθi (div_pos hpi hCpos)
      have := log_le_sub_one_of_pos hq
      rw [log_div hθi.ne' (div_pos hpi hCpos).ne'] at this
      have h2 : c i * (θ i / (c i / C) - 1) = θ i * C - c i := by
        field_simp
      nlinarith [mul_le_mul_of_nonneg_left this hpi.le]
  have hsum := sum_le_sum fun i (_ : i ∈ univ) ↦ key i
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul] at hsum
  nlinarith [mul_le_mul_of_nonneg_right hθ1 hC]

variable {S V : Type*} [Fintype S] [Fintype V] [DecidableEq S] [DecidableEq V]
  (y : ℕ → V) (n : ℕ)

/-- The probability of the state path `x` with the observations `y` up to time `n`, for the
initial law `a`, the transition matrix `A` and the emission matrix `B`. -/
def pathWeight (a : S → ℝ) (A : S → S → ℝ) (B : S → V → ℝ) (x : Fin (n + 1) → S) : ℝ :=
  a (x 0) * (∏ t : Fin (n + 1), B (x t) (y t)) * ∏ t : Fin n, A (x t.castSucc) (x t.succ)

/-- The weight of the paths starting at `s`. -/
def initCount (p : (Fin (n + 1) → S) → ℝ) (s : S) : ℝ :=
  ∑ x : Fin (n + 1) → S, if x 0 = s then p x else 0

/-- The weighted number of transitions from `s` to `s'`. -/
def transCount (p : (Fin (n + 1) → S) → ℝ) (s s' : S) : ℝ :=
  ∑ x : Fin (n + 1) → S, ∑ t : Fin n, p x * if x t.castSucc = s ∧ x t.succ = s' then 1 else 0

/-- The weighted number of times `v` is emitted in state `s`. -/
def emitCount (p : (Fin (n + 1) → S) → ℝ) (s : S) (v : V) : ℝ :=
  ∑ x : Fin (n + 1) → S, ∑ t : Fin (n + 1), p x * if x t = s ∧ y t = v then 1 else 0

theorem sum_initCount_mul_log (p : (Fin (n + 1) → S) → ℝ) (a : S → ℝ) :
    ∑ s, initCount n p s * log (a s) = ∑ x, p x * log (a (x 0)) := by
  simp only [initCount, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem sum_comm₄ {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d := by
        refine sum_congr rfl fun a _ ↦ ?_
        rw [sum_comm]
        exact sum_congr rfl fun c _ ↦ sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := sum_congr rfl fun c _ ↦ sum_comm

theorem sum_sum_ite_and_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (a : α) (b : β) (f : α → β → ℝ) :
    ∑ s, ∑ s', (if a = s ∧ b = s' then (1 : ℝ) else 0) * f s s' = f a b := by
  simp [ite_and]

theorem sum_transCount_mul_log (p : (Fin (n + 1) → S) → ℝ) (A : S → S → ℝ) :
    ∑ s, ∑ s', transCount n p s s' * log (A s s') =
      ∑ x, p x * ∑ t : Fin n, log (A (x t.castSucc) (x t.succ)) := by
  simp only [transCount, sum_mul]
  rw [sum_comm₄]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [← sum_sum_ite_and_mul (x t.castSucc) (x t.succ) fun s s' ↦ log (A s s'), mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun s' _ ↦ ?_
  ring

theorem sum_emitCount_mul_log (p : (Fin (n + 1) → S) → ℝ) (B : S → V → ℝ) :
    ∑ s, ∑ v, emitCount y n p s v * log (B s v) =
      ∑ x, p x * ∑ t : Fin (n + 1), log (B (x t) (y t)) := by
  simp only [emitCount, sum_mul]
  rw [sum_comm₄]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [← sum_sum_ite_and_mul (x t) (y t) fun s v ↦ log (B s v), mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  ring

variable {y n} {a a' : S → ℝ} {A A' : S → S → ℝ} {B B' : S → V → ℝ}

omit [Fintype S] [Fintype V] [DecidableEq S] [DecidableEq V] in
theorem pathWeight_nonneg (ha : ∀ s, 0 ≤ a s) (hA : ∀ s s', 0 ≤ A s s') (hB : ∀ s v, 0 ≤ B s v)
    (x : Fin (n + 1) → S) : 0 ≤ pathWeight y n a A B x :=
  mul_nonneg (mul_nonneg (ha _) (prod_nonneg fun _ _ ↦ hB _ _)) (prod_nonneg fun _ _ ↦ hA _ _)

omit [Fintype S] [Fintype V] [DecidableEq S] [DecidableEq V] in
theorem pathWeight_pos {x : Fin (n + 1) → S} (ha : 0 < a (x 0)) (hB : ∀ t, 0 < B (x t) (y t))
    (hA : ∀ t : Fin n, 0 < A (x t.castSucc) (x t.succ)) : 0 < pathWeight y n a A B x :=
  mul_pos (mul_pos ha (prod_pos fun t _ ↦ hB t)) (prod_pos fun t _ ↦ hA t)

omit [Fintype S] [Fintype V] [DecidableEq S] [DecidableEq V] in
theorem log_pathWeight {x : Fin (n + 1) → S} (h : pathWeight y n a A B x ≠ 0) :
    log (pathWeight y n a A B x) = log (a (x 0)) + ∑ t, log (B (x t) (y t)) +
      ∑ t : Fin n, log (A (x t.castSucc) (x t.succ)) := by
  have h' := h
  simp only [pathWeight, mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, forall_true_left] at h'
  obtain ⟨⟨h1, h2⟩, h3⟩ := h'
  rw [pathWeight, log_mul (mul_ne_zero h1 (prod_ne_zero_iff.2 fun t _ ↦ h2 t))
    (prod_ne_zero_iff.2 fun t _ ↦ h3 t), log_mul h1 (prod_ne_zero_iff.2 fun t _ ↦ h2 t),
    log_prod fun t _ ↦ h2 t, log_prod fun t _ ↦ h3 t]

/-- The weighted sum of the log path probabilities splits into the counts times the logs of the
parameters. -/
theorem sum_mul_log_pathWeight (p : (Fin (n + 1) → S) → ℝ)
    (h : ∀ x, p x ≠ 0 → pathWeight y n a A B x ≠ 0) :
    ∑ x, p x * log (pathWeight y n a A B x) =
      ∑ s, initCount n p s * log (a s) + ∑ s, ∑ v, emitCount y n p s v * log (B s v) +
        ∑ s, ∑ s', transCount n p s s' * log (A s s') := by
  rw [sum_initCount_mul_log, sum_emitCount_mul_log, sum_transCount_mul_log, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hp : p x = 0
  · simp [hp]
  · rw [log_pathWeight (h x hp)]
    ring

/-- **Baum–Welch, the inequality on real parameters.** Let `p` be the path probabilities of a
model `(a, A, B)` (subprobability rows) and observations `y`, with positive total `∑ p`. If the new
model `(a', A', B')` takes the normalized counts of `p` (initial states, transitions and
emissions) on every row whose count is positive, and anything nonnegative on the other rows, then
the total path probability does not decrease. -/
theorem sum_pathWeight_le_of_reestimate
    (ha : ∀ s, 0 ≤ a s) (ha1 : ∑ s, a s ≤ 1) (hA : ∀ s s', 0 ≤ A s s')
    (hA1 : ∀ s, ∑ s', A s s' ≤ 1) (hB : ∀ s v, 0 ≤ B s v) (hB1 : ∀ s, ∑ v, B s v ≤ 1)
    (hL : 0 < ∑ x, pathWeight y n a A B x)
    (ha' : ∀ s, a' s = initCount n (pathWeight y n a A B) s /
      ∑ s', initCount n (pathWeight y n a A B) s')
    (hA'0 : ∀ s s', 0 ≤ A' s s')
    (hA' : ∀ s, ∑ s', transCount n (pathWeight y n a A B) s s' ≠ 0 → ∀ s', A' s s' =
      transCount n (pathWeight y n a A B) s s' / ∑ s'', transCount n (pathWeight y n a A B) s s'')
    (hB'0 : ∀ s v, 0 ≤ B' s v)
    (hB' : ∀ s, ∑ v, emitCount y n (pathWeight y n a A B) s v ≠ 0 → ∀ v, B' s v =
      emitCount y n (pathWeight y n a A B) s v / ∑ w, emitCount y n (pathWeight y n a A B) s w) :
    ∑ x, pathWeight y n a A B x ≤ ∑ x, pathWeight y n a' A' B' x := by
  set p := pathWeight y n a A B with hpdef
  have hp0 : ∀ x, 0 ≤ p x := pathWeight_nonneg ha hA hB
  have cI0 : ∀ s, 0 ≤ initCount n p s := fun s ↦
    sum_nonneg fun x _ ↦ by split_ifs <;> simp [hp0 x]
  have cT0 : ∀ s s', 0 ≤ transCount n p s s' := fun s s' ↦
    sum_nonneg fun x _ ↦ sum_nonneg fun t _ ↦ mul_nonneg (hp0 x) (by split_ifs <;> simp)
  have cE0 : ∀ s v, 0 ≤ emitCount y n p s v := fun s v ↦
    sum_nonneg fun x _ ↦ sum_nonneg fun t _ ↦ mul_nonneg (hp0 x) (by split_ifs <;> simp)
  have hI : ∀ x, p x ≤ initCount n p (x 0) := fun x ↦ by
    have := single_le_sum (f := fun x' : Fin (n + 1) → S ↦ if x' 0 = x 0 then p x' else 0)
      (fun x' _ ↦ by split_ifs <;> simp [hp0 x']) (mem_univ x)
    simpa [initCount] using this
  have hT : ∀ x (t : Fin n), p x ≤ transCount n p (x t.castSucc) (x t.succ) := fun x t ↦ by
    calc p x = p x * if x t.castSucc = x t.castSucc ∧ x t.succ = x t.succ then 1 else 0 := by
          simp
      _ ≤ ∑ t' : Fin n, p x * if x t'.castSucc = x t.castSucc ∧ x t'.succ = x t.succ
          then 1 else 0 :=
          single_le_sum (f := fun t' : Fin n ↦ p x * if x t'.castSucc = x t.castSucc ∧
            x t'.succ = x t.succ then 1 else 0)
            (fun t' _ ↦ mul_nonneg (hp0 x) (by split_ifs <;> simp)) (mem_univ t)
      _ ≤ _ := single_le_sum (f := fun x' : Fin (n + 1) → S ↦ ∑ t' : Fin n, p x' *
            if x' t'.castSucc = x t.castSucc ∧ x' t'.succ = x t.succ then 1 else 0)
            (fun x' _ ↦ sum_nonneg fun t' _ ↦ mul_nonneg (hp0 x') (by split_ifs <;> simp))
            (mem_univ x)
  have hE : ∀ x (t : Fin (n + 1)), p x ≤ emitCount y n p (x t) (y t) := fun x t ↦ by
    calc p x = p x * if x t = x t ∧ y t = y t then 1 else 0 := by simp
      _ ≤ ∑ t' : Fin (n + 1), p x * if x t' = x t ∧ y t' = y t then 1 else 0 :=
          single_le_sum (f := fun t' : Fin (n + 1) ↦ p x * if x t' = x t ∧ y t' = y t
            then 1 else 0) (fun t' _ ↦ mul_nonneg (hp0 x) (by split_ifs <;> simp)) (mem_univ t)
      _ ≤ _ := single_le_sum (f := fun x' : Fin (n + 1) → S ↦ ∑ t' : Fin (n + 1), p x' *
            if x' t' = x t ∧ y t' = y t then 1 else 0)
            (fun x' _ ↦ sum_nonneg fun t' _ ↦ mul_nonneg (hp0 x') (by split_ifs <;> simp))
            (mem_univ x)
  have hIsum : 0 < ∑ s, initCount n p s := by
    by_contra hneg
    have h0 : ∀ s, initCount n p s = 0 := fun s ↦
      (sum_eq_zero_iff_of_nonneg fun s _ ↦ cI0 s).1
        (le_antisymm (not_lt.1 hneg) (sum_nonneg fun s _ ↦ cI0 s)) s (mem_univ s)
    have : ∑ x, p x ≤ 0 := sum_nonpos fun x _ ↦ (hI x).trans (h0 _).le
    linarith
  have hnew : ∀ x, p x ≠ 0 → 0 < pathWeight y n a' A' B' x := by
    intro x hx
    have hxp : 0 < p x := lt_of_le_of_ne (hp0 x) (Ne.symm hx)
    refine pathWeight_pos ?_ (fun t ↦ ?_) (fun t ↦ ?_)
    · rw [ha']
      exact div_pos (hxp.trans_le (hI x)) hIsum
    · have hc := hxp.trans_le (hE x t)
      have hrow : 0 < ∑ v, emitCount y n p (x t) v :=
        hc.trans_le (single_le_sum (fun v _ ↦ cE0 _ v) (mem_univ (y t)))
      rw [hB' _ hrow.ne']
      exact div_pos hc hrow
    · have hc := hxp.trans_le (hT x t)
      have hrow : 0 < ∑ s', transCount n p (x t.castSucc) s' :=
        hc.trans_le (single_le_sum (fun s' _ ↦ cT0 _ s') (mem_univ (x t.succ)))
      rw [hA' _ hrow.ne']
      exact div_pos hc hrow
  -- a parameter that is zero has zero count
  have hIpos : ∀ s, 0 < initCount n p s → 0 < a s := by
    intro s hc
    refine lt_of_le_of_ne (ha s) fun h ↦ ?_
    have : initCount n p s = 0 := sum_eq_zero fun x _ ↦ by
      split_ifs with hx
      · simp [hpdef, pathWeight, hx, ← h]
      · rfl
    linarith
  have hTpos : ∀ s s', 0 < transCount n p s s' → 0 < A s s' := by
    intro s s' hc
    refine lt_of_le_of_ne (hA s s') fun h ↦ ?_
    have : transCount n p s s' = 0 := sum_eq_zero fun x _ ↦ sum_eq_zero fun t _ ↦ by
      split_ifs with hx
      · have : p x = 0 := by
          simp only [hpdef, pathWeight]
          refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ t) ?_)
          rw [hx.1, hx.2, ← h]
        simp [this]
      · simp
    linarith
  have hEpos : ∀ s v, 0 < emitCount y n p s v → 0 < B s v := by
    intro s v hc
    refine lt_of_le_of_ne (hB s v) fun h ↦ ?_
    have : emitCount y n p s v = 0 := sum_eq_zero fun x _ ↦ sum_eq_zero fun t _ ↦ by
      split_ifs with hx
      · have : p x = 0 := by
          simp only [hpdef, pathWeight]
          refine mul_eq_zero_of_left (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ t) ?_)) _
          rw [hx.1, hx.2, ← h]
        simp [this]
      · simp
    linarith
  -- the auxiliary function does not decrease, row by row (Gibbs)
  have hQ : ∑ x, p x * log (p x) ≤ ∑ x, p x * log (pathWeight y n a' A' B' x) := by
    rw [sum_mul_log_pathWeight p (fun x hx ↦ hx),
      sum_mul_log_pathWeight p (fun x hx ↦ (hnew x hx).ne')]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · have := sum_mul_log_le_sum_mul_log_div (initCount n p) a cI0 ha ha1 hIpos
      simpa only [ha'] using this
    · refine sum_le_sum fun s _ ↦ ?_
      by_cases hrow : ∑ v, emitCount y n p s v = 0
      · have h0 := (sum_eq_zero_iff_of_nonneg fun v _ ↦ cE0 s v).1 hrow
        simp [h0 _ (mem_univ _)]
      · have := sum_mul_log_le_sum_mul_log_div (emitCount y n p s) (B s) (cE0 s) (hB s) (hB1 s)
          (hEpos s)
        simpa only [hB' s hrow] using this
    · refine sum_le_sum fun s _ ↦ ?_
      by_cases hrow : ∑ s', transCount n p s s' = 0
      · have h0 := (sum_eq_zero_iff_of_nonneg fun s' _ ↦ cT0 s s').1 hrow
        simp [h0 _ (mem_univ _)]
      · have := sum_mul_log_le_sum_mul_log_div (transCount n p s) (A s) (cT0 s) (hA s) (hA1 s)
          (hTpos s)
        simpa only [hA' s hrow] using this
  -- concavity of the logarithm
  have hnew0 : ∀ x, 0 ≤ pathWeight y n a' A' B' x := pathWeight_nonneg
    (fun s ↦ by rw [ha']; exact div_nonneg (cI0 s) hIsum.le) hA'0 hB'0
  have key : ∑ x, p x * (log (pathWeight y n a' A' B' x) - log (p x)) ≤
      ∑ x, (pathWeight y n a' A' B' x - p x) := sum_le_sum fun x _ ↦ by
    by_cases hx : p x = 0
    · simp [hx, hnew0 x]
    · have hxp : 0 < p x := lt_of_le_of_ne (hp0 x) (Ne.symm hx)
      have hx' := hnew x hx
      have hl := log_le_sub_one_of_pos (div_pos hx' hxp)
      rw [log_div hx'.ne' hxp.ne'] at hl
      have h2 : p x * (pathWeight y n a' A' B' x / p x - 1) = pathWeight y n a' A' B' x - p x := by
        field_simp
      nlinarith [mul_le_mul_of_nonneg_left hl hxp.le]
  simp only [mul_sub, sum_sub_distrib] at key
  linarith

/-! ### The Baum–Welch step -/

variable (y n)

/-- The re-estimated initial law: the expected number of paths starting at each state, divided by
the likelihood (Rabiner's (40a)). -/
def reestInit (a : S → ℝ) (A : S → S → ℝ) (B : S → V → ℝ) (s : S) : ℝ :=
  initCount n (pathWeight y n a A B) s / ∑ s', initCount n (pathWeight y n a A B) s'

/-- The re-estimated transition matrix: expected transitions from `s` to `s'` divided by the
expected transitions out of `s` (Rabiner's (40b)); the old row where that total is zero. -/
def reestTrans (a : S → ℝ) (A : S → S → ℝ) (B : S → V → ℝ) (s s' : S) : ℝ :=
  if ∑ s'', transCount n (pathWeight y n a A B) s s'' = 0 then A s s' else
    transCount n (pathWeight y n a A B) s s' / ∑ s'', transCount n (pathWeight y n a A B) s s''

/-- The re-estimated emission matrix: expected emissions of `v` in `s` divided by the expected
time spent in `s` (Rabiner's (40c)); the old row where that total is zero. -/
def reestEmit (a : S → ℝ) (A : S → S → ℝ) (B : S → V → ℝ) (s : S) (v : V) : ℝ :=
  if ∑ w, emitCount y n (pathWeight y n a A B) s w = 0 then B s v else
    emitCount y n (pathWeight y n a A B) s v / ∑ w, emitCount y n (pathWeight y n a A B) s w

variable {y n}

theorem transCount_nonneg {p : (Fin (n + 1) → S) → ℝ} (hp : ∀ x, 0 ≤ p x) (s s' : S) :
    0 ≤ transCount n p s s' :=
  sum_nonneg fun x _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (hp x) (by split_ifs <;> simp)

omit [Fintype V] in
theorem emitCount_nonneg {p : (Fin (n + 1) → S) → ℝ} (hp : ∀ x, 0 ≤ p x) (s : S) (v : V) :
    0 ≤ emitCount y n p s v :=
  sum_nonneg fun x _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (hp x) (by split_ifs <;> simp)

omit [Fintype V] [DecidableEq V] in
theorem sum_reestInit (hL : ∑ s, initCount n (pathWeight y n a A B) s ≠ 0) :
    ∑ s, reestInit y n a A B s = 1 := by
  simp only [reestInit]
  rw [← sum_div, div_self hL]

omit [Fintype V] [DecidableEq V] in
theorem sum_reestTrans (hA1 : ∀ s, ∑ s', A s s' = 1) (s : S) :
    ∑ s', reestTrans y n a A B s s' = 1 := by
  unfold reestTrans
  split_ifs with h
  · exact hA1 s
  · rw [← sum_div, div_self h]

theorem sum_reestEmit (hB1 : ∀ s, ∑ v, B s v = 1) (s : S) :
    ∑ v, reestEmit y n a A B s v = 1 := by
  unfold reestEmit
  split_ifs with h
  · exact hB1 s
  · rw [← sum_div, div_self h]

/-- **Baum–Welch does not decrease the likelihood** (Rabiner's (42)): for stochastic parameters
and observations of positive likelihood, the re-estimated model gives the observations at least
the same likelihood. -/
theorem sum_pathWeight_le_reestimate
    (ha : ∀ s, 0 ≤ a s) (ha1 : ∑ s, a s = 1) (hA : ∀ s s', 0 ≤ A s s')
    (hA1 : ∀ s, ∑ s', A s s' = 1) (hB : ∀ s v, 0 ≤ B s v) (hB1 : ∀ s, ∑ v, B s v = 1)
    (hL : 0 < ∑ x, pathWeight y n a A B x) :
    ∑ x, pathWeight y n a A B x ≤
      ∑ x, pathWeight y n (reestInit y n a A B) (reestTrans y n a A B) (reestEmit y n a A B) x := by
  have hp0 := pathWeight_nonneg (y := y) (n := n) ha hA hB
  refine sum_pathWeight_le_of_reestimate ha ha1.le hA (fun s ↦ (hA1 s).le) hB (fun s ↦ (hB1 s).le)
    hL (fun s ↦ rfl) (fun s s' ↦ ?_) (fun s h s' ↦ ?_) (fun s v ↦ ?_) (fun s h v ↦ ?_)
  · unfold reestTrans
    split_ifs
    · exact hA s s'
    · exact div_nonneg (transCount_nonneg hp0 s s') (sum_nonneg fun _ _ ↦ transCount_nonneg hp0 _ _)
  · simp [reestTrans, h]
  · unfold reestEmit
    split_ifs
    · exact hB s v
    · exact div_nonneg (emitCount_nonneg hp0 s v) (sum_nonneg fun _ _ ↦ emitCount_nonneg hp0 _ _)
  · simp [reestEmit, h]

end HiddenMarkovModel.BaumWelch

/-! ### Tau Ceti's hidden Markov models -/

namespace TauCeti.HMM

open HiddenMarkovModel.BaumWelch ENNReal

variable {S V : Type*} [Fintype S] [Fintype V] [DecidableEq S] [DecidableEq V]
  [MeasurableSpace V] [DiscreteMeasurableSpace V]
  (init : PMF S) (trans : S → PMF S) (emit : S → PMF V) (y : ℕ → V) (n : ℕ)

/-- The real path weight of the model `ofPMF init trans emit`: its parameters read in the
reals. -/
abbrev realPathWeight (x : Fin (n + 1) → S) : ℝ :=
  pathWeight y n (fun s ↦ (init s).toReal) (fun s s' ↦ (trans s s').toReal)
    (fun s v ↦ (emit s v).toReal) x

omit [Fintype S] [Fintype V] [DecidableEq S] [DecidableEq V] [MeasurableSpace V]
  [DiscreteMeasurableSpace V] in
theorem realPathWeight_nonneg (x : Fin (n + 1) → S) : 0 ≤ realPathWeight init trans emit y n x :=
  pathWeight_nonneg (fun _ ↦ toReal_nonneg) (fun _ _ ↦ toReal_nonneg) (fun _ _ ↦ toReal_nonneg) x

omit [Fintype S] [Fintype V] [DecidableEq S] [DecidableEq V] in
theorem jointDensity_ofPMF (x : Fin (n + 1) → S) :
    (ofPMF init trans emit).jointDensity (fun i ↦ x (Fin.clamp i n)) y n =
      ENNReal.ofReal (realPathWeight init trans emit y n x) := by
  have hc : ∀ t : Fin (n + 1), Fin.clamp (t : ℕ) n = t := fun t ↦
    Fin.ext (by simp [Fin.clamp, Nat.min_eq_left (Nat.le_of_lt_succ t.2)])
  have hc0 : Fin.clamp 0 n = 0 := Fin.ext (by simp [Fin.clamp])
  have hcs : ∀ t : Fin n, Fin.clamp ((t : ℕ) + 1) n = t.succ := fun t ↦
    Fin.ext (by simp [Fin.clamp])
  have hcc : ∀ t : Fin n, Fin.clamp (t : ℕ) n = t.castSucc := fun t ↦
    Fin.ext (by simp [Fin.clamp])
  have h0 : ∀ i : Fin (n + 1), (0 : ℝ) ≤ (emit (x i) (y i)).toReal := fun _ ↦ toReal_nonneg
  have h1 : ∀ i : Fin n, (0 : ℝ) ≤ (trans (x i.castSucc) (x i.succ)).toReal := fun _ ↦
    toReal_nonneg
  rw [realPathWeight, pathWeight, ofReal_mul (by positivity), ofReal_mul (by positivity),
    ofReal_prod_of_nonneg fun i _ ↦ h0 i, ofReal_prod_of_nonneg fun i _ ↦ h1 i,
    jointDensity_def, ← Fin.prod_univ_eq_prod_range]
  simp only [ofReal_toReal (PMF.apply_ne_top _ _), Fin.prod_univ_succ (n := n), prod_mul_distrib,
    coe_ofPMF_dens, ofPMF_init, ofPMF_trans, hc0, hcs, hcc, Fin.val_succ, Fin.val_zero]
  ring

omit [Fintype V] [DecidableEq S] [DecidableEq V] in
theorem likelihood_ofPMF :
    (ofPMF init trans emit).likelihood y n =
      ENNReal.ofReal (∑ x, realPathWeight init trans emit y n x) := by
  rw [likelihood_eq_tsum, tsum_fintype, ofReal_sum_of_nonneg fun x _ ↦
    realPathWeight_nonneg init trans emit y n x]
  exact sum_congr rfl fun x _ ↦ jointDensity_ofPMF init trans emit y n x

omit [DecidableEq S] [Fintype V] [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
theorem sum_toReal_PMF (q : PMF S) : ∑ s, (q s).toReal = 1 := by
  rw [← toReal_sum fun s _ ↦ PMF.apply_ne_top q s, ← tsum_fintype (L := .unconditional S),
    PMF.tsum_coe, toReal_one]

/-- The row `c` divided by its total as a mass function, when `c` is nonnegative with a nonzero
total; the old row `old` otherwise. -/
def rowPMF {ι : Type*} [Fintype ι] (old : PMF ι) (c : ι → ℝ) : PMF ι :=
  if h : (∀ i, 0 ≤ c i) ∧ ∑ i, c i ≠ 0 then
    PMF.ofFintype (fun i ↦ ENNReal.ofReal (c i / ∑ j, c j)) (by
      rw [← ofReal_sum_of_nonneg fun i _ ↦ div_nonneg (h.1 i) (sum_nonneg fun j _ ↦ h.1 j),
        ← Finset.sum_div, div_self h.2, ofReal_one])
  else old

theorem rowPMF_apply_of_ne {ι : Type*} [Fintype ι] (old : PMF ι) {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) (h : ∑ i, c i ≠ 0) (i : ι) :
    rowPMF old c i = ENNReal.ofReal (c i / ∑ j, c j) := by
  simp [rowPMF, hc, h]

theorem rowPMF_apply_of_eq {ι : Type*} [Fintype ι] (old : PMF ι) {c : ι → ℝ}
    (h : ∑ i, c i = 0) : rowPMF old c = old := by
  simp [rowPMF, h]

/-- **One Baum–Welch step** on a hidden Markov model with finitely many states and observation
values: initial law, transitions and emissions are the expected counts under the model, each row
divided by its total, with the old row where the total is zero (Rabiner's (40a)–(40c)). -/
def baumWelch : HMM S V :=
  ofPMF (rowPMF init (initCount n (realPathWeight init trans emit y n)))
    (fun s ↦ rowPMF (trans s) (transCount n (realPathWeight init trans emit y n) s))
    (fun s ↦ rowPMF (emit s) (emitCount y n (realPathWeight init trans emit y n) s))

/-- **Baum–Welch does not decrease the likelihood** (Rabiner's (42), p. 265), for a hidden Markov
model of Tau Ceti with finitely many states and observation values, when the observations have
nonzero likelihood. -/
theorem likelihood_le_likelihood_baumWelch (hL : (ofPMF init trans emit).likelihood y n ≠ 0) :
    (ofPMF init trans emit).likelihood y n ≤ (baumWelch init trans emit y n).likelihood y n := by
  set p := realPathWeight init trans emit y n with hp
  have hp0 : ∀ x, 0 ≤ p x := realPathWeight_nonneg init trans emit y n
  have hpos : 0 < ∑ x, p x := by
    rw [likelihood_ofPMF] at hL
    exact ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hL)
  have hI0 : ∀ s, 0 ≤ initCount n p s := fun s ↦
    sum_nonneg fun x _ ↦ by split_ifs <;> simp [hp0 x]
  have hIsum : ∑ s, initCount n p s = ∑ x, p x := by
    simp only [initCount]
    rw [sum_comm]
    simp
  rw [baumWelch, likelihood_ofPMF, likelihood_ofPMF]
  refine ofReal_le_ofReal (sum_pathWeight_le_of_reestimate (fun _ ↦ toReal_nonneg)
    (sum_toReal_PMF init).le (fun _ _ ↦ toReal_nonneg) (fun s ↦ (sum_toReal_PMF (trans s)).le)
    (fun _ _ ↦ toReal_nonneg) (fun s ↦ (sum_toReal_PMF (emit s)).le) hpos (fun s ↦ ?_)
    (fun _ _ ↦ toReal_nonneg) (fun s h s' ↦ ?_) (fun _ _ ↦ toReal_nonneg) (fun s h v ↦ ?_))
  · rw [rowPMF_apply_of_ne _ hI0 (hIsum ▸ hpos.ne'), toReal_ofReal
      (div_nonneg (hI0 s) (sum_nonneg fun s _ ↦ hI0 s))]
  · rw [rowPMF_apply_of_ne _ (transCount_nonneg hp0 s) h, toReal_ofReal
      (div_nonneg (transCount_nonneg hp0 s s') (sum_nonneg fun _ _ ↦ transCount_nonneg hp0 s _))]
  · rw [rowPMF_apply_of_ne _ (emitCount_nonneg hp0 s) h, toReal_ofReal
      (div_nonneg (emitCount_nonneg hp0 s v) (sum_nonneg fun _ _ ↦ emitCount_nonneg hp0 s _))]

/-! ### The expected counts are forward–backward products -/

omit [Fintype V] [DecidableEq V] in
/-- The weight of the paths through `s` at time `t` is `αₜ(s) βₜ(s)` (Rabiner's (27), before
dividing by the likelihood). -/
theorem ofReal_sum_ite_realPathWeight (t : Fin (n + 1)) (s : S) :
    ENNReal.ofReal (∑ x : Fin (n + 1) → S, if x t = s then realPathWeight init trans emit y n x
      else 0) =
      (ofPMF init trans emit).forward y t s * (ofPMF init trans emit).backward y n t s := by
  rw [forward_mul_backward_eq_tsum _ y (Nat.le_of_lt_succ t.2), tsum_fintype,
    ofReal_sum_of_nonneg fun x _ ↦ by split_ifs <;> simp [realPathWeight_nonneg]]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [Fin.eta]
  split_ifs
  · exact (jointDensity_ofPMF init trans emit y n x).symm
  · exact ofReal_zero

omit [Fintype V] [DecidableEq V] in
/-- The expected number of paths starting at `s` is `α₀(s) β₀(s)`. -/
theorem ofReal_initCount (s : S) :
    ENNReal.ofReal (initCount n (realPathWeight init trans emit y n) s) =
      (ofPMF init trans emit).forward y 0 s * (ofPMF init trans emit).backward y n 0 s :=
  ofReal_sum_ite_realPathWeight init trans emit y n 0 s

omit [Fintype V] in
/-- The expected number of emissions of `v` in `s` is the sum of `αₜ(s) βₜ(s)` over the times
`t ≤ n` with `y t = v`. -/
theorem ofReal_emitCount (s : S) (v : V) :
    ENNReal.ofReal (emitCount y n (realPathWeight init trans emit y n) s v) =
      ∑ t : Fin (n + 1), if y t = v then
        (ofPMF init trans emit).forward y t s * (ofPMF init trans emit).backward y n t s
      else 0 := by
  have hp0 := realPathWeight_nonneg init trans emit y n
  have : emitCount y n (realPathWeight init trans emit y n) s v = ∑ t : Fin (n + 1),
      if y t = v then ∑ x : Fin (n + 1) → S, (if x t = s then realPathWeight init trans emit y n x
        else 0) else 0 := by
    rw [emitCount, sum_comm]
    refine sum_congr rfl fun t _ ↦ ?_
    split_ifs with hv
    · exact sum_congr rfl fun x _ ↦ by split_ifs <;> simp_all
    · exact sum_eq_zero fun x _ ↦ by simp [hv]
  rw [this, ofReal_sum_of_nonneg fun t _ ↦ by
    split_ifs
    · exact sum_nonneg fun x _ ↦ by split_ifs <;> simp [hp0 x]
    · exact le_rfl]
  refine sum_congr rfl fun t _ ↦ ?_
  split_ifs
  · exact ofReal_sum_ite_realPathWeight init trans emit y n t s
  · exact ofReal_zero

/-- **The re-estimated initial law is the smoothing law at time `0`** (Rabiner's (40a)). -/
theorem baumWelch_init (hL : (ofPMF init trans emit).likelihood y n ≠ 0) (s : S) :
    (baumWelch init trans emit y n).init s = (ofPMF init trans emit).smoothing y n 0 s := by
  set p := realPathWeight init trans emit y n
  have hp0 : ∀ x, 0 ≤ p x := realPathWeight_nonneg init trans emit y n
  have hI0 : ∀ s, 0 ≤ initCount n p s := fun s ↦
    sum_nonneg fun x _ ↦ by split_ifs <;> simp [hp0 x]
  have hIsum : ∑ s, initCount n p s = ∑ x, p x := by
    simp only [initCount]
    rw [sum_comm]
    simp
  have hpos : 0 < ∑ x, p x := by
    rw [likelihood_ofPMF] at hL
    exact ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hL)
  rw [baumWelch, ofPMF_init, rowPMF_apply_of_ne _ hI0 (hIsum ▸ hpos.ne'), smoothing,
    ofReal_div_of_pos (hIsum ▸ hpos), ofReal_initCount, hIsum, likelihood_ofPMF]

end TauCeti.HMM
