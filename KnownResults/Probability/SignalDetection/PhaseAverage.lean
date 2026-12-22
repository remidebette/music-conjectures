module

public import KnownResults.Probability.SignalDetection.PhaseMaximum
public import KnownResults.Probability.SignalDetection.LikelihoodRatio
public import TauCeti.Analysis.SpecialFunctions.Bessel.I
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The likelihood ratio averaged over a uniform phase

Target 4.1 of the Tau Ceti roadmap 3425 (`notes/known/roadmap-3425/`). For the signal
`s_θ = a (cos θ u + sin θ v)` of `SignalDetection.quadratureSignal` in white noise, with the phase
uniform on `(-π, π]` (`SignalDetection.randomPhaseLaw`):

* **`SignalDetection.rnDeriv_randomPhaseLaw`**: the law of the observation has density
  `exp (-a² / 2) I₀ (a r)` against noise alone, a function of the envelope `r` only, with `I₀`
  the modified Bessel function.

Each `N(s_θ, 1)` has density `exp (⟪s_θ, x⟫ - a² / 2)` against `N(0, 1)` (target 1.1 with
`S = 1`), so the mixture has the average of these densities (Tonelli). By
`SignalDetection.inner_quadratureSignal_eq`, `⟪s_θ, x⟫ = a r cos (θ - φ)`; shifting `θ` by `φ`
over a whole period leaves the integral unchanged, and Tau Ceti's
`Real.integral_exp_mul_cos_mul_cos` at `n = 0` gives `∫ exp (κ cos θ) dθ = 2π I₀(κ)`
(`SignalDetection.average_exp_inner_quadratureSignal`).

## Source

P. Schniter, *ECE 806*, handout "noncoherentAM4",
https://phil-schniter.web.app/ee806/handouts/noncoherentAM4.pdf, slide 10: the likelihood ratio
averaged over a uniform phase is an exponential times `I₀`; with `a = b` and
`r = √(y_c² + y_s²)/(σ² b)` in its notation it is `exp(−a²/2) I₀(a r)`. Also *EE 527*, Iowa State
University, Spring 2008, handout 5c,
https://home.engineering.iastate.edu/~namrata/EE527_Spring08/l5c.pdf, pp. 3–8, the ratio with
`I₀` on p. 7. The statement is the roadmap's target 4.1 (Brett Koonce, Apache-2.0); the proofs are
ours.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

namespace SignalDetection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Averaged over the phase, `exp (⟪s_θ, x⟫ - a² / 2)` is `exp (-a² / 2) I₀ (a r)`. -/
theorem average_exp_inner_quadratureSignal (a : ℝ) (u v x : EuclideanSpace ℝ ι) :
    (2 * π)⁻¹ * ∫ θ in -π..π, exp (⟪quadratureSignal u v a θ, x⟫ - a ^ 2 / 2) =
      exp (-(a ^ 2 / 2)) * besselI 0 (a * envelope u v x) := by
  set φ := Complex.arg ⟨⟪u, x⟫, ⟪v, x⟫ ⟩
  set κ := a * envelope u v x
  have hf : ∀ θ, exp (⟪quadratureSignal u v a θ, x⟫ - a ^ 2 / 2) =
      exp (-(a ^ 2 / 2)) * exp (κ * cos (θ - φ)) := fun θ => by
    rw [inner_quadratureSignal_eq, ← exp_add]; congr 1; simp only [κ, φ]; ring
  simp only [hf]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun θ => exp (κ * cos θ)) φ]
  have hper : Function.Periodic (fun θ => exp (κ * cos θ)) (2 * π) := fun θ => by
    simp [cos_add_two_pi]
  have h := hper.intervalIntegral_add_eq (-π - φ) (-π)
  rw [show -π - φ + 2 * π = π - φ by ring, show -π + 2 * π = π by ring] at h
  rw [h]
  have hb := integral_exp_mul_cos_mul_cos κ 0
  simp only [Nat.cast_zero, zero_mul, cos_zero, mul_one] at hb
  rw [hb]
  field_simp [pi_ne_zero]

/-- **Target 4.1 of roadmap 3425.** Averaged over the phase, the likelihood ratio of the signal
against white noise is `exp (-a²/2) I₀(a r)`, a function of the envelope `r`. -/
theorem rnDeriv_randomPhaseLaw {u v : EuclideanSpace ℝ ι} (huv : Orthonormal ℝ ![u, v])
    (a : ℝ) :
    randomPhaseLaw u v a ≪ multivariateGaussian 0 1 ∧
      (randomPhaseLaw u v a).rnDeriv (multivariateGaussian 0 1) =ᵐ[multivariateGaussian 0 1]
        fun x ↦ ENNReal.ofReal (exp (-a ^ 2 / 2) * besselI 0 (a * envelope u v x)) := by
  set N₀ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 1
  set U := TauCeti.Probability.uniformMeasure (-π) π
  have : IsProbabilityMeasure U :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith [pi_pos])
  set g : ℝ → EuclideanSpace ℝ ι → ℝ := fun θ x => exp (⟪quadratureSignal u v a θ, x⟫ - a ^ 2 / 2)
  set L : ℝ → EuclideanSpace ℝ ι → ℝ≥0∞ := fun θ x => ENNReal.ofReal (g θ x)
  have hgc : Continuous fun q : ℝ × EuclideanSpace ℝ ι => g q.1 q.2 := by
    simp only [g, inner_quadratureSignal]
    fun_prop
  have hL : Measurable (Function.uncurry L) :=
    ENNReal.measurable_ofReal.comp hgc.measurable
  -- each component of the mixture has density `L θ`
  have h1 : ∀ θ, multivariateGaussian (quadratureSignal u v a θ) 1 = N₀.withDensity (L θ) := by
    intro θ
    obtain ⟨hac, hrn⟩ := rnDeriv_multivariateGaussian_shift Matrix.PosDef.one
      (quadratureSignal u v a θ)
    have : (multivariateGaussian (quadratureSignal u v a θ) 1).HaveLebesgueDecomposition N₀ :=
      Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
    rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
    refine withDensity_congr_ae (hrn.trans (.of_forall fun x => ?_))
    simp only [L, g, matchedFilter, inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply, real_inner_self_eq_norm_sq, norm_quadratureSignal_sq huv]
  -- the mixture has the averaged density
  set F : EuclideanSpace ℝ ι → ℝ≥0∞ := fun x => ∫⁻ θ, L θ x ∂U
  have hF : Measurable F :=
    (hL.comp measurable_swap).lintegral_prod_right' (ν := U)
  have hK : Measurable fun θ => multivariateGaussian (quadratureSignal u v a θ) 1 := by
    simp only [h1]
    exact measurable_withDensity hL
  have h2 : randomPhaseLaw u v a = N₀.withDensity F := by
    ext A hA
    rw [randomPhaseLaw, Measure.bind_apply hA hK.aemeasurable, withDensity_apply _ hA]
    simp only [h1, withDensity_apply _ hA, F]
    exact lintegral_lintegral_swap (hL.comp (measurable_fst.prodMk measurable_snd)).aemeasurable
  -- the averaged density is `exp (-a²/2) I₀(a r)`
  have h3 : ∀ x, F x = ENNReal.ofReal (exp (-a ^ 2 / 2) * besselI 0 (a * envelope u v x)) := by
    intro x
    have hgi : Integrable (fun θ => g θ x) U :=
      TauCeti.Probability.integrable_uniformMeasure
        ((hgc.comp (continuous_id.prodMk continuous_const)).integrableOn_Ioc)
    simp only [F, L]
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (.of_forall fun θ => (exp_pos _).le),
      TauCeti.Probability.integral_uniformMeasure (by linarith [pi_pos]), smul_eq_mul,
      show π - -π = 2 * π by ring, average_exp_inner_quadratureSignal, neg_div]
  refine ⟨h2 ▸ withDensity_absolutelyContinuous _ _, ?_⟩
  rw [h2]
  exact (Measure.rnDeriv_withDensity _ hF).trans (.of_forall h3)

end SignalDetection
