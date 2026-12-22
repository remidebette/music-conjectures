module

public import KnownResults.Probability.SignalDetection.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density
public import Mathlib.Analysis.Matrix.Hermitian

/-!
# The likelihood ratio of a known signal in Gaussian noise

**`SignalDetection.rnDeriv_multivariateGaussian_shift`** (target 1.1 of the Tau Ceti roadmap 3425,
`notes/known/roadmap-3425/`). For a positive definite covariance `S`, the law `N(s, S)` of a known
signal `s` in Gaussian noise is absolutely continuous with respect to the law `N(0, S)` of the
noise alone, with density (likelihood ratio) `exp (⟪S⁻¹ s, x⟫ - ⟪s, S⁻¹ s⟫ / 2)`: the
exponential of the matched filter minus half the squared deflection.

Both laws have Gaussian densities against Lebesgue measure (Tau Ceti's
`TauCeti.Probability.multivariateGaussian_eq_withDensity`); the density of `N(s, S)` is that of
`N(0, S)` times the ratio, since `⟪x - s, S⁻¹ (x - s)⟫ = ⟪x, S⁻¹ x⟫ - 2 ⟪S⁻¹ s, x⟫ + ⟪s, S⁻¹ s⟫`
for the symmetric `S⁻¹`.

## Source

R. Nowak, *ECE 830 Statistical Signal Processing*, University of Wisconsin–Madison, Fall 2011,
Lecture 6, https://nowak.ece.wisc.edu/ece830/ece830_fall11_lecture6.pdf: the likelihood ratio, §1.1
pp. 3–4. The statement is the roadmap's (Brett Koonce, Apache-2.0); the proof is ours.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace

namespace SignalDetection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Target 1.1 of roadmap 3425.** The likelihood ratio of `N(s, S)` against `N(0, S)` is
`exp (⟪S⁻¹ s, x⟫ - ⟪s, S⁻¹ s⟫ / 2)`. -/
theorem rnDeriv_multivariateGaussian_shift {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (s : EuclideanSpace ℝ ι) :
    multivariateGaussian s S ≪ multivariateGaussian 0 S ∧
      (multivariateGaussian s S).rnDeriv (multivariateGaussian 0 S) =ᵐ[multivariateGaussian 0 S]
        fun x ↦ ENNReal.ofReal (exp (matchedFilter S s x - ⟪s, S⁻¹.toEuclideanLin s⟫ / 2)) := by
  set f : EuclideanSpace ℝ ι → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (exp (matchedFilter S s x - ⟪s, S⁻¹.toEuclideanLin s⟫ / 2))
  have hf : Measurable f := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    exact (continuous_const.inner continuous_id).measurable.sub_const _
  have hsymm : ∀ x y, ⟪x, S⁻¹.toEuclideanLin y⟫ = ⟪S⁻¹.toEuclideanLin x, y⟫ := fun x y =>
    ((Matrix.isSymmetric_toEuclideanLin_iff).2 hS.inv.isHermitian x y).symm
  have key : multivariateGaussian s S = (multivariateGaussian 0 S).withDensity f := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS,
      ← withDensity_mul _ (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S) hf]
    refine withDensity_congr_ae (.of_forall fun x => ?_)
    have hreal : TauCeti.Probability.multivariateGaussianPDFReal s S x =
        TauCeti.Probability.multivariateGaussianPDFReal 0 S x *
          exp (matchedFilter S s x - ⟪s, S⁻¹.toEuclideanLin s⟫ / 2) := by
      simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, matchedFilter]
      rw [mul_assoc _ (exp _), ← Real.exp_add]
      congr 2
      simp only [sub_zero, map_sub, inner_sub_left, inner_sub_right, hsymm s x,
        real_inner_comm x (S⁻¹.toEuclideanLin s)]
      ring
    simp only [Pi.mul_apply, f, TauCeti.Probability.multivariateGaussianPDF_def]
    rw [hreal, ENNReal.ofReal_mul
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S x)]
  refine ⟨key ▸ withDensity_absolutelyContinuous _ _, ?_⟩
  rw [key]
  exact Measure.rnDeriv_withDensity _ hf

end SignalDetection
