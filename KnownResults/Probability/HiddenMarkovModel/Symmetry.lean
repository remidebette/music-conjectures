module

public import KnownResults.Probability.HiddenMarkovModel.Backward
public import KnownResults.Probability.HiddenMarkovModel.Viterbi

/-!
# Symmetries of a hidden Markov model

A **symmetry** of `M : TauCeti.HMM S Y` (`IsSymmetry`) is a permutation `σ` of the states and a
map `τ` of the observations that preserve the initial law, the transition probabilities and the
emission densities: `init (σ s) = init s`, `trans (σ s) (σ s') = trans s s'` and
`dens (σ s) (τ y) = dens s y`. Moving the observations by `τ` then moves every quantity of the
inference along with `σ`:

* the joint density, the forward, backward and Viterbi variables, and the likelihood
  (`jointDensity_symm`, `forward_symm`, `backward_symm`, `viterbi_symm`, `likelihood_symm`);
* the smoothing probabilities, hence the posterior law of the state at each time
  (`smoothing_symm`, with `HiddenMarkovModel/Posterior.lean`);
* the set of most probable paths (`isMostProbablePath_symm`): the most probable paths for the
  moved observations are exactly the moved most probable paths. When several paths tie, a choice
  of one of them (as `viterbiPath` makes) need not be moved along, so the statement is about the
  set.

The proofs are ours; the statement is the general form of the equivariance used for key finding in
`MusicConjectures/Harmony/KeyFindingTransposition.lean`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace TauCeti.HMM

variable {S Y : Type*} [MeasurableSpace Y] (M : HMM S Y)

/-- A symmetry of `M`: a permutation `σ` of the states and a map `τ` of the observations that
preserve the initial law, the transition probabilities and the emission densities. -/
structure IsSymmetry (σ : S ≃ S) (τ : Y → Y) : Prop where
  init : ∀ s, M.init (σ s) = M.init s
  trans : ∀ s s', M.trans (σ s) (σ s') = M.trans s s'
  dens : ∀ s y, M.dens (σ s) (τ y) = M.dens s y

variable {M} {σ : S ≃ S} {τ : Y → Y}

theorem IsSymmetry.jointDensity_symm (h : M.IsSymmetry σ τ) (x : ℕ → S) (y : ℕ → Y) (n : ℕ) :
    M.jointDensity (fun i ↦ σ (x i)) (fun i ↦ τ (y i)) n = M.jointDensity x y n := by
  induction n with
  | zero => simp [h.init, h.dens]
  | succ n ih => rw [jointDensity_succ, jointDensity_succ, ih, h.trans, h.dens]

theorem IsSymmetry.forward_symm (h : M.IsSymmetry σ τ) (y : ℕ → Y) (t : ℕ) (s : S) :
    M.forward (fun i ↦ τ (y i)) t (σ s) = M.forward y t s := by
  induction t generalizing s with
  | zero => simp [h.init, h.dens]
  | succ t ih =>
    rw [forward_succ, forward_succ, h.dens, ← σ.tsum_eq]
    simp_rw [ih, h.trans]

theorem IsSymmetry.likelihood_symm (h : M.IsSymmetry σ τ) (y : ℕ → Y) (n : ℕ) :
    M.likelihood (fun i ↦ τ (y i)) n = M.likelihood y n := by
  rw [likelihood_def, likelihood_def, ← σ.tsum_eq]
  simp_rw [h.forward_symm]

theorem IsSymmetry.backwardSteps_symm (h : M.IsSymmetry σ τ) (y : ℕ → Y) (k t : ℕ) (s : S) :
    M.backwardSteps (fun i ↦ τ (y i)) k t (σ s) = M.backwardSteps y k t s := by
  induction k generalizing t s with
  | zero => rfl
  | succ k ih =>
    simp only [backwardSteps]
    rw [← σ.tsum_eq]
    simp_rw [ih, h.trans, h.dens]

theorem IsSymmetry.backward_symm (h : M.IsSymmetry σ τ) (y : ℕ → Y) (n t : ℕ) (s : S) :
    M.backward (fun i ↦ τ (y i)) n t (σ s) = M.backward y n t s :=
  h.backwardSteps_symm y _ t s

/-- The smoothing probabilities, hence the posterior law of the state at each time, move with the
symmetry. -/
theorem IsSymmetry.smoothing_symm (h : M.IsSymmetry σ τ) (y : ℕ → Y) (n t : ℕ) (s : S) :
    M.smoothing (fun i ↦ τ (y i)) n t (σ s) = M.smoothing y n t s := by
  rw [smoothing, smoothing, h.forward_symm, h.backward_symm, h.likelihood_symm]

theorem IsSymmetry.viterbi_symm (h : M.IsSymmetry σ τ) (y : ℕ → Y) (t : ℕ) (s : S) :
    M.viterbi (fun i ↦ τ (y i)) t (σ s) = M.viterbi y t s := by
  induction t generalizing s with
  | zero => simp [h.init, h.dens]
  | succ t ih =>
    rw [viterbi_succ, viterbi_succ, h.dens, ← σ.iSup_comp]
    simp_rw [ih, h.trans]

/-- **The most probable paths move with the symmetry**: for the moved observations, the most
probable paths are exactly the moved most probable paths. -/
theorem IsSymmetry.isMostProbablePath_symm (h : M.IsSymmetry σ τ) (y : ℕ → Y) (n : ℕ)
    (x : Fin (n + 1) → S) :
    M.IsMostProbablePath (fun i ↦ τ (y i)) n (fun i ↦ σ (x i)) ↔ M.IsMostProbablePath y n x := by
  have key : ∀ x' : Fin (n + 1) → S,
      M.jointDensity (fun i ↦ σ (x' (Fin.clamp i n))) (fun i ↦ τ (y i)) n =
        M.jointDensity (fun i ↦ x' (Fin.clamp i n)) y n :=
    fun x' ↦ h.jointDensity_symm _ y n
  constructor
  · intro hx x'
    simpa only [key] using hx (fun i ↦ σ (x' i))
  · intro hx x'
    have h1 := key (fun i ↦ σ.symm (x' i))
    simp only [Equiv.apply_symm_apply] at h1
    show _ ≤ M.jointDensity (fun i ↦ σ (x (Fin.clamp i n))) _ n
    rw [h1, key x]
    exact hx (fun i ↦ σ.symm (x' i))

end TauCeti.HMM
