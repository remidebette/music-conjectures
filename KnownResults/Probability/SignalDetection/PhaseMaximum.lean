module

public import KnownResults.Probability.SignalDetection.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The likelihood ratio maximized over an unknown phase

Target 4.2 of the Tau Ceti roadmap 3425 (`notes/known/roadmap-3425/`). The signal of amplitude
`a` and phase `θ` along two orthonormal directions `u`, `v` is `s_θ = a (cos θ u + sin θ v)`
(`SignalDetection.quadratureSignal`); in white noise `N(0, 1)` its likelihood ratio is
`exp (⟪s_θ, x⟫ - a² / 2)` (target 1.1 with `S = 1`). With the envelope
`r = √(⟪u, x⟫² + ⟪v, x⟫²)` of the observation `x`:

* **`SignalDetection.isGreatest_phase_likelihoodRatio`**: the largest ratio over the phase is
  `exp (|a| r - a² / 2)`.

`⟪s_θ, x⟫ = a r cos (θ - φ)` with `φ` the argument of `⟪u, x⟫ + i ⟪v, x⟫`
(`SignalDetection.inner_quadratureSignal_eq`), the Cauchy–Schwarz inequality in the plane, attained at
`θ = φ` or `θ = φ + π`.

## Source

The roadmap's target 4.2 (Brett Koonce, Apache-2.0); it gives no page for it. The proofs are ours.
-/

@[expose] public section

noncomputable section

open Real
open scoped RealInnerProductSpace

namespace SignalDetection

variable {ι : Type*} [Fintype ι]

/-- `X cos θ + Y sin θ = r cos (θ - φ)` with `r e^{iφ} = X + i Y`. -/
theorem mul_cos_add_mul_sin_eq (X Y θ : ℝ) :
    X * cos θ + Y * sin θ = √(X ^ 2 + Y ^ 2) * cos (θ - Complex.arg ⟨X, Y⟩) := by
  have hr : √(X ^ 2 + Y ^ 2) = ‖(⟨X, Y⟩ : ℂ)‖ := by
    rw [Complex.norm_def, Complex.normSq_mk]; congr 1; ring
  have hc := Complex.norm_mul_cos_arg ⟨X, Y⟩
  have hs := Complex.norm_mul_sin_arg ⟨X, Y⟩
  simp only at hc hs
  rw [hr, cos_sub]
  linear_combination (-cos θ) * hc - sin θ * hs

theorem inner_quadratureSignal (a : ℝ) (u v x : EuclideanSpace ℝ ι) (θ : ℝ) :
    ⟪quadratureSignal u v a θ, x⟫ = a * (⟪u, x⟫ * cos θ + ⟪v, x⟫ * sin θ) := by
  simp only [quadratureSignal, inner_smul_left, inner_add_left, RCLike.conj_to_real]
  ring

/-- `⟪s_θ, x⟫ = a r cos (θ - φ)`. -/
theorem inner_quadratureSignal_eq (a : ℝ) (u v x : EuclideanSpace ℝ ι) (θ : ℝ) :
    ⟪quadratureSignal u v a θ, x⟫ =
      a * envelope u v x * cos (θ - Complex.arg ⟨⟪u, x⟫, ⟪v, x⟫ ⟩) := by
  rw [inner_quadratureSignal, mul_cos_add_mul_sin_eq, envelope, mul_assoc]

/-- The energy of the signal is `a²` for orthonormal `u`, `v`. -/
theorem inner_quadratureSignal_self {u v : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (a θ : ℝ) : ⟪quadratureSignal u v a θ, quadratureSignal u v a θ⟫ = a ^ 2 := by
  rw [inner_quadratureSignal]
  simp only [quadratureSignal, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hu, hv,
    huv, real_inner_comm u v]
  nlinarith [sin_sq_add_cos_sq θ]

/-- Over the unknown phase, the largest of `exp (⟪s_θ, x⟫ - a² / 2)` is
`exp (|a| r - a² / 2)`, `r` the envelope of `x`. -/
theorem isGreatest_exp_inner_quadratureSignal (a : ℝ) (u v x : EuclideanSpace ℝ ι) :
    IsGreatest (Set.range fun θ => exp (⟪quadratureSignal u v a θ, x⟫ - a ^ 2 / 2))
      (exp (|a| * envelope u v x - a ^ 2 / 2)) := by
  set φ := Complex.arg ⟨⟪u, x⟫, ⟪v, x⟫ ⟩
  set r := envelope u v x
  have hr : 0 ≤ r := sqrt_nonneg _
  refine ⟨?_, ?_⟩
  · rcases le_or_gt 0 a with ha | ha
    · refine ⟨φ, ?_⟩
      simp only
      rw [inner_quadratureSignal_eq, sub_self, cos_zero, mul_one, abs_of_nonneg ha]
    · refine ⟨φ + π, ?_⟩
      simp only
      rw [inner_quadratureSignal_eq, add_sub_cancel_left, cos_pi, abs_of_neg ha]
      ring_nf
      rfl
  · rintro _ ⟨θ, rfl⟩
    refine exp_le_exp.2 (sub_le_sub_right ?_ _)
    rw [inner_quadratureSignal_eq, mul_assoc]
    calc a * (r * cos (θ - φ)) ≤ |a * (r * cos (θ - φ))| := le_abs_self _
      _ = |a| * (r * |cos (θ - φ)|) := by rw [abs_mul, abs_mul, abs_of_nonneg hr]
      _ ≤ |a| * (r * 1) := by gcongr; exact abs_cos_le_one _
      _ = |a| * r := by ring

/-- The energy of the signal is `a²` for an orthonormal quadrature pair. -/
theorem norm_quadratureSignal_sq {u v : EuclideanSpace ℝ ι} (huv : Orthonormal ℝ ![u, v])
    (a θ : ℝ) : ‖quadratureSignal u v a θ‖ ^ 2 = a ^ 2 := by
  have hu : ‖u‖ = 1 := by simpa using huv.1 0
  have hv : ‖v‖ = 1 := by simpa using huv.1 1
  have h01 : ⟪u, v⟫ = 0 := by simpa using huv.2 (show (0 : Fin 2) ≠ 1 by decide)
  rw [← real_inner_self_eq_norm_sq, inner_quadratureSignal_self hu hv h01]

/-- **Target 4.2 of roadmap 3425.** Maximized over the phase, the likelihood ratio of the signal
against white noise is `exp (|a| r - a²/2)`, attained at some phase. -/
theorem isGreatest_phase_likelihoodRatio {u v : EuclideanSpace ℝ ι}
    (huv : Orthonormal ℝ ![u, v]) (a : ℝ) (x : EuclideanSpace ℝ ι) :
    IsGreatest
      (Set.range fun θ ↦ exp (⟪quadratureSignal u v a θ, x⟫ - ‖quadratureSignal u v a θ‖ ^ 2 / 2))
      (exp (|a| * envelope u v x - a ^ 2 / 2)) := by
  simp only [norm_quadratureSignal_sq huv]
  exact isGreatest_exp_inner_quadratureSignal a u v x

end SignalDetection
