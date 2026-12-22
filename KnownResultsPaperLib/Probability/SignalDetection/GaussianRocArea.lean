module

public import KnownResults.Probability.SignalDetection.Defs
public import PaperLib.Statistics.Classification.BinormalRoc
public import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# The area under the Gaussian ROC curve

Target 3.2 of the Tau Ceti roadmap 3425 (`notes/known/roadmap-3425/`):

* **`SignalDetection.integral_gaussianROC`**: the area under `α ↦ Φ(d − Φ⁻¹(1 − α))` is
  `Φ(d / √2)`.

This is PaperLib's (AI-written, agent-reviewed) `ProbabilityTheory.setIntegral_binormalRocCurve_Icc`
with `ProbabilityTheory.distributionalAuc_gaussianReal_binormal`, for its curve
`binormalRocCurve d α = Φ(d + Φ⁻¹(α))`; the two curves agree on `(0, 1)` since
`Φ⁻¹(1 − α) = −Φ⁻¹(α)` (Tau Ceti's `TauCeti.Probability.quantile_gaussianReal_one_sub`). Only the
bridge is ours.

## Source

T. Fawcett, *An introduction to ROC analysis*, Pattern Recognition Letters 27 (2006),
https://doi.org/10.1016/j.patrec.2005.10.010, §7 p. 868 (as the roadmap cites it). The statement
is the roadmap's (Brett Koonce, Apache-2.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace SignalDetection

/-- **Target 3.2 of roadmap 3425.** The area under the Gaussian ROC is `Φ (d / √2)`. -/
theorem integral_gaussianROC (d : ℝ) :
    (∫ α in (0 : ℝ)..1, gaussianROC d α) = cdf (gaussianReal 0 1) (d / √2) := by
  rw [← distributionalAuc_gaussianReal_binormal, ← setIntegral_binormalRocCurve_Icc,
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [compl_mem_ae_iff.2 (Real.volume_singleton (a := (1 : ℝ)))] with α h1 hα
  have hα' : α ∈ Ioo (0 : ℝ) 1 := ⟨hα.1, lt_of_le_of_ne hα.2 h1⟩
  rw [binormalRocCurve_of_mem_Ioo d hα', gaussianROC, quantile_gaussianReal_one_sub 0 1 hα']
  congr 1
  ring

end SignalDetection
