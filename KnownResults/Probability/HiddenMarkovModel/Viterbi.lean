module

public import TauCeti.Probability.HiddenMarkovModel.Forward

/-!
# The Viterbi recursion of a hidden Markov model

For Tau Ceti's hidden Markov models `M : TauCeti.HMM S Y` and an observation sequence `y`, the
**Viterbi variable** is the forward recursion with the sum replaced by a supremum:
```
viterbi y 0 s = init s * dens s (y 0),
viterbi y (t + 1) s' = (⨆ s, viterbi y t s * trans s s') * dens s' (y (t + 1)).
```

* `TauCeti.HMM.viterbi_eq_iSup`: `viterbi y t s` is the largest joint density of a state path
  that is at `s` at time `t`, and `iSup_viterbi` the largest joint density of any state path.
* `TauCeti.HMM.isMostProbablePath_viterbiPath`: on a finite state space, following the pointers
  back from a state of largest Viterbi variable at time `n` (`viterbiPath`) gives a state path of
  largest joint density, a **most probable path** (`IsMostProbablePath`).

Several paths may tie; `viterbiPath` is one of them, and statements meant to be independent of
that choice are about the set `IsMostProbablePath`. That the most probable paths are those of
largest conditional probability given the observations is `HiddenMarkovModel/Posterior.lean`.

A most probable path is a different object from the sequence of states of largest smoothing
probability at each time (`HiddenMarkovModel/Backward.lean`): the first maximizes over whole
paths, the second over the state at one time with the others summed out. Rabiner notes that the
second may not be a valid path at all when a transition has probability zero; that the two can
differ in general is our remark.

## Source

L. R. Rabiner, *A tutorial on hidden Markov models and selected applications in speech
recognition*, Proc. IEEE 77 (1989), https://doi.org/10.1109/5.18626: the Viterbi algorithm,
eqs. (30)–(35) p. 264. The states individually most likely are eq. (29) p. 263; Rabiner
remarks (p. 264, first paragraph) that their sequence may not even be a valid path when some
transition has probability zero. The proofs are ours. cslib-frontier's `Viterbi.lean` decodes a trellis of given costs;
this is the max-product recursion on a probabilistic model.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace TauCeti.HMM

variable {S Y : Type*} [MeasurableSpace Y] (M : HMM S Y)

/-- The **Viterbi variable** of `M` along `y`: the forward recursion with the sum over the
previous state replaced by a supremum. -/
def viterbi (y : ℕ → Y) : ℕ → S → ℝ≥0∞
  | 0, s => M.init s * M.dens s (y 0)
  | t + 1, s' => (⨆ s, viterbi y t s * M.trans s s') * M.dens s' (y (t + 1))

@[simp]
theorem viterbi_zero (y : ℕ → Y) (s : S) : M.viterbi y 0 s = M.init s * M.dens s (y 0) :=
  rfl

theorem viterbi_succ (y : ℕ → Y) (t : ℕ) (s' : S) :
    M.viterbi y (t + 1) s' = (⨆ s, M.viterbi y t s * M.trans s s') * M.dens s' (y (t + 1)) :=
  rfl

/-- `viterbi y t s` is the largest joint density up to time `t` of a state path at `s` at
time `t`. -/
theorem viterbi_eq_iSup (y : ℕ → Y) (t : ℕ) (s : S) :
    M.viterbi y t s = ⨆ x : Fin t → S,
      M.jointDensity (fun i ↦ (Fin.snoc x s : Fin (t + 1) → S) (Fin.clamp i t)) y t := by
  induction t generalizing s with
  | zero =>
    rw [iSup_unique]
    simp [Fin.clamp_eq_last, Fin.snoc_zero]
  | succ t ih =>
    rw [← (Fin.snocEquiv fun _ ↦ S).iSup_comp, iSup_prod]
    simp only [Fin.snocEquiv_apply, M.jointDensity_snoc_clamp, Fin.snoc_last, viterbi_succ, ih,
      ENNReal.iSup_mul]

/-- The largest Viterbi variable at time `n` is the largest joint density up to time `n` of any
state path. -/
theorem iSup_viterbi (y : ℕ → Y) (n : ℕ) :
    ⨆ s, M.viterbi y n s =
      ⨆ x : Fin (n + 1) → S, M.jointDensity (fun i ↦ x (Fin.clamp i n)) y n := by
  rw [← (Fin.snocEquiv fun _ ↦ S).iSup_comp, iSup_prod]
  simp [M.viterbi_eq_iSup]

/-- A **most probable path** for the observations up to time `n`: a state record of largest
joint density. -/
def IsMostProbablePath (y : ℕ → Y) (n : ℕ) (x : Fin (n + 1) → S) : Prop :=
  ∀ x' : Fin (n + 1) → S, M.jointDensity (fun i ↦ x' (Fin.clamp i n)) y n ≤
    M.jointDensity (fun i ↦ x (Fin.clamp i n)) y n

section Backtrack

variable [Finite S] [Nonempty S]

/-- A best previous state for `s'` at time `t + 1`: it attains the supremum in `viterbi_succ`. -/
def viterbiPointer (y : ℕ → Y) (t : ℕ) (s' : S) : S :=
  (Finite.exists_max fun s ↦ M.viterbi y t s * M.trans s s').choose

theorem viterbi_succ_eq_pointer (y : ℕ → Y) (t : ℕ) (s' : S) :
    M.viterbi y (t + 1) s' = M.viterbi y t (M.viterbiPointer y t s') *
      M.trans (M.viterbiPointer y t s') s' * M.dens s' (y (t + 1)) := by
  rw [viterbi_succ]
  congr 1
  exact le_antisymm
    (iSup_le (Finite.exists_max fun s ↦ M.viterbi y t s * M.trans s s').choose_spec)
    (le_iSup (fun s ↦ M.viterbi y t s * M.trans s s') _)

/-- The path ending at `s` at time `m` obtained by following the pointers back. -/
def viterbiBacktrack (y : ℕ → Y) : (m : ℕ) → S → Fin (m + 1) → S
  | 0, s => fun _ ↦ s
  | m + 1, s' => Fin.snoc (viterbiBacktrack y m (M.viterbiPointer y m s')) s'

theorem viterbiBacktrack_last (y : ℕ → Y) (m : ℕ) (s : S) :
    M.viterbiBacktrack y m s (Fin.last m) = s := by
  cases m with
  | zero => rfl
  | succ m => simp [viterbiBacktrack]

/-- The backtracked path has joint density the Viterbi variable of its end state. -/
theorem jointDensity_viterbiBacktrack (y : ℕ → Y) (m : ℕ) (s : S) :
    M.jointDensity (fun i ↦ M.viterbiBacktrack y m s (Fin.clamp i m)) y m = M.viterbi y m s := by
  induction m generalizing s with
  | zero => simp [viterbiBacktrack]
  | succ m ih =>
    simp only [viterbiBacktrack]
    rw [M.jointDensity_snoc_clamp, ih, viterbiBacktrack_last, viterbi_succ_eq_pointer]

/-- A state of largest Viterbi variable at time `n`. -/
def viterbiEnd (y : ℕ → Y) (n : ℕ) : S :=
  (Finite.exists_max fun s ↦ M.viterbi y n s).choose

/-- The **Viterbi path**: backtracked from a state of largest Viterbi variable at time `n`. -/
def viterbiPath (y : ℕ → Y) (n : ℕ) : Fin (n + 1) → S :=
  M.viterbiBacktrack y n (M.viterbiEnd y n)

/-- **The Viterbi path is a most probable path** (Rabiner (32)–(35)). -/
theorem isMostProbablePath_viterbiPath (y : ℕ → Y) (n : ℕ) :
    M.IsMostProbablePath y n (M.viterbiPath y n) := by
  intro x'
  rw [viterbiPath, jointDensity_viterbiBacktrack]
  calc M.jointDensity (fun i ↦ x' (Fin.clamp i n)) y n
      ≤ ⨆ x : Fin (n + 1) → S, M.jointDensity (fun i ↦ x (Fin.clamp i n)) y n :=
        le_iSup (fun x : Fin (n + 1) → S ↦ M.jointDensity (fun i ↦ x (Fin.clamp i n)) y n) x'
    _ = ⨆ s, M.viterbi y n s := (M.iSup_viterbi y n).symm
    _ ≤ M.viterbi y n (M.viterbiEnd y n) :=
        iSup_le (Finite.exists_max fun s ↦ M.viterbi y n s).choose_spec

end Backtrack

end TauCeti.HMM
