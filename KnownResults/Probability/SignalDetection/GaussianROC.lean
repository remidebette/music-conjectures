module

public import KnownResults.Probability.SignalDetection.Defs
public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import Mathlib.Analysis.Convex.Deriv

/-!
# The slope and the shape of the Gaussian ROC curve

Target 3.1 of the Tau Ceti roadmap 3425 (`notes/known/roadmap-3425/`), for the ROC curve
`α ↦ Φ (d - Φ⁻¹ (1 - α))` of a Gaussian shift with deflection `d`:

* **`SignalDetection.hasDerivAt_gaussianROC`**: its slope at `α` is the likelihood ratio
  `exp (d z - d² / 2)` at the threshold `z = Φ⁻¹ (1 - α)`;
* **`SignalDetection.strictConcaveOn_gaussianROC`**: for `d > 0` it is strictly concave on
  `(0, 1)` and lies strictly above the diagonal there.

The slope is the chain rule through Tau Ceti's derivatives of `Φ` and of its quantile
(`TauCeti.Probability.hasDerivAt_cdf_gaussianReal`,
`TauCeti.Probability.hasDerivAt_quantile_gaussianReal`): `φ (d - z) / φ z = exp (d z - d² / 2)`.
It decreases in `α` since the quantile increases, hence the concavity; and
`α = Φ (-z) < Φ (d - z)`.

## Source

T. Fawcett, *An introduction to ROC analysis*, Pattern Recognition Letters 27 (2006),
https://doi.org/10.1016/j.patrec.2005.10.010, §5 p. 867 (as the roadmap cites it). The statements
are the roadmap's (Brett Koonce, Apache-2.0); the proofs are ours.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability

namespace SignalDetection

/-- The standard Gaussian quantile increases on `(0, 1)`. -/
theorem strictMonoOn_quantile_gaussianReal :
    StrictMonoOn (gaussianReal 0 1).quantile (Ioo 0 1) := by
  intro u hu v hv huv
  by_contra h
  have := (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone (not_lt.1 h)
  rw [cdf_quantile_gaussianReal 0 one_ne_zero hu, cdf_quantile_gaussianReal 0 one_ne_zero hv] at this
  linarith

/-- **Target 3.1 of roadmap 3425 (slope).** The slope of the Gaussian ROC at `α` is the
likelihood ratio `exp (d z - d² / 2)` at the threshold `z = Φ⁻¹ (1 - α)`. -/
theorem hasDerivAt_gaussianROC (d : ℝ) {α : ℝ} (hα : α ∈ Ioo 0 1) :
    HasDerivAt (gaussianROC d)
      (exp (d * (gaussianReal 0 1).quantile (1 - α) - d ^ 2 / 2)) α := by
  set z := (gaussianReal 0 1).quantile (1 - α)
  have hu : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hQ := (hasDerivAt_quantile_gaussianReal (m := 0) 1 hu).comp α
    ((hasDerivAt_const α (1 : ℝ)).sub (hasDerivAt_id α))
  have h := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (d - z)).comp α
    ((hasDerivAt_const α d).sub hQ)
  refine h.congr_deriv ?_
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hc : (√(2 * π))⁻¹ ≠ 0 := by positivity
  rw [show ∀ a b : ℝ, (√(2 * π))⁻¹ * rexp a * (0 - ((√(2 * π))⁻¹ * rexp b)⁻¹ * (0 - 1)) =
      (√(2 * π))⁻¹ * ((√(2 * π))⁻¹)⁻¹ * (rexp a * (rexp b)⁻¹) from fun a b => by
    rw [mul_inv]; ring]
  rw [mul_inv_cancel₀ hc, one_mul, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  ring

/-- **Target 3.1 of roadmap 3425 (shape).** For `d > 0` the Gaussian ROC is strictly concave on
`(0, 1)` and lies strictly above the diagonal there. -/
theorem strictConcaveOn_gaussianROC {d : ℝ} (hd : 0 < d) :
    StrictConcaveOn ℝ (Ioo 0 1) (gaussianROC d) ∧ ∀ α ∈ Ioo (0 : ℝ) 1, α < gaussianROC d α := by
  have hu : ∀ α ∈ Ioo (0 : ℝ) 1, 1 - α ∈ Ioo (0 : ℝ) 1 := fun α hα =>
    ⟨by linarith [hα.2], by linarith [hα.1]⟩
  refine ⟨StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioo 0 1)
    (fun α hα => (hasDerivAt_gaussianROC d hα).continuousAt.continuousWithinAt) ?_, ?_⟩
  · rw [interior_Ioo]
    intro α hα β hβ hαβ
    rw [(hasDerivAt_gaussianROC d hα).deriv, (hasDerivAt_gaussianROC d hβ).deriv]
    have := strictMonoOn_quantile_gaussianReal (hu β hβ) (hu α hα) (by linarith)
    exact Real.exp_lt_exp.2 (by nlinarith)
  · intro α hα
    have h1 : cdf (gaussianReal 0 1) (-(gaussianReal 0 1).quantile (1 - α)) = α := by
      rw [cdf_gaussianReal_zero_one_neg, cdf_quantile_gaussianReal 0 one_ne_zero (hu α hα)]
      ring
    calc α = cdf (gaussianReal 0 1) (-(gaussianReal 0 1).quantile (1 - α)) := h1.symm
      _ < gaussianROC d α := strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith)

end SignalDetection
