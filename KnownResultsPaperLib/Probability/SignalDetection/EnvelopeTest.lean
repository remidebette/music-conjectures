module

public import KnownResults.Probability.SignalDetection.PhaseAverage
public import PaperLib.Probability.Distributions.MarcumQ
public import TauCeti.Statistics.Testing.NeymanPearson
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import Mathlib.Probability.Distributions.Exponential

/-!
# The envelope test

Target 4.3 of the Tau Ceti roadmap 3425 (`notes/known/roadmap-3425/`, statement from its
`Suggested.lean`, Brett Koonce, Apache-2.0; the proofs are ours). A partial of unknown phase,
`s_θ = a (cos θ u + sin θ v)` with `u`, `v` orthonormal, is sought in white noise; the envelope
`r = √(⟪u, x⟫² + ⟪v, x⟫²)` of the two quadrature matched filters does not need the phase.

* **`SignalDetection.envelopeTest_mostPowerful`**: the test `1_{r > τ}`, `τ ≥ 0`, has
  false-alarm probability `exp (-τ²/2)` and detection probability
  `∫_τ^∞ x exp (-(x² + a²)/2) I₀(a x) dx`, Marcum's `Q₁(a, τ)`, and no test of no larger
  false-alarm probability detects the random-phase signal more often.

## Proof

The matrix with rows `u`, `v` carries `N(m, I)` to `N((⟪u, m⟫, ⟪v, m⟫), I₂)`
(`hasLaw_quadratureMatrix`, from Tau Ceti's `map_affine_multivariateGaussian`), and the envelope
is the length of that pair (`norm_quadratureMatrix`). PaperLib's
`measureReal_norm_gt_multivariateGaussian_eq_marcumQ` then gives the tail at each phase as
`Q₁(|a|, τ)` (`measureReal_envelope_gt`, `envelope_quadratureSignal`), the same for every phase,
hence for the mixture (`measureReal_randomPhaseLaw_envelope_gt`). Under noise alone this is
`Q₁(0, τ) = exp (-τ²/2)`, since the χ² law with two degrees of freedom is exponential of rate
`1/2` (Tau Ceti's `chiSquaredMeasure_two`); for `a ≠ 0` PaperLib's
`marcumQ_eq_integral_besselI` gives the integral (`marcumQ_one_abs_eq_integral`). For optimality,
the density of the random-phase law against noise, `exp (-a²/2) I₀(a r)` (target 4.1,
`rnDeriv_randomPhaseLaw`), grows with `r` because the power series of `I₀` has the terms
`(x²/4)ʲ/(j!)²` (`besselI_zero_le_of_sq_le`); so the envelope test rejects where the ratio is
above `exp (-a²/2) I₀(a τ)` and accepts where it is below, and Tau Ceti's Neyman–Pearson lemma
(`TauCeti.integral_le_of_neyman_pearson`) applies.

## Source

P. Schniter, *Non-coherent detection of an AM signal* (ECE 806), handout "noncoherentAM4",
https://phil-schniter.web.app/ee806/handouts/noncoherentAM4.pdf: slide 4 (the averaged likelihood
ratio increases with `r`, so the test thresholds the envelope), slide 9 (the false-alarm
probability `exp (-γ²/2)` in polar coordinates), slides 10–11 (the detection probability is
Marcum's `Q(b, γ)`). Their envelope is scaled by the noise power and the signal energy; with
orthonormal `u`, `v` and unit noise it is ours.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

namespace SignalDetection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `I₀` grows with `|x|`: its power series has the terms `(x² / 4)ʲ / (j!)²`. -/
theorem besselI_zero_le_of_sq_le {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) : besselI 0 x ≤ besselI 0 y := by
  have hx := hasSum_besselI_natCast 0 x
  have hy := hasSum_besselI_natCast 0 y
  simp only [Nat.cast_zero, add_zero, pow_mul] at hx hy
  have h2 : (x / 2) ^ 2 ≤ (y / 2) ^ 2 := by rw [div_pow, div_pow]; gcongr
  exact hasSum_le (fun j ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) h2 j)
    (by positivity)) hx hy

/-- The two quadrature matched filters as one matrix, with rows `u` and `v`. -/
def quadratureMatrix (u v : EuclideanSpace ℝ ι) : Matrix (Fin 2) ι ℝ :=
  Matrix.of ![u.ofLp, v.ofLp]

omit [DecidableEq ι] in
theorem inner_eq_sum (x y : EuclideanSpace ℝ ι) : ⟪x, y⟫ = ∑ k, x k * y k := by
  simp [PiLp.inner_apply, mul_comm]

theorem quadratureMatrix_apply_zero (u v x : EuclideanSpace ℝ ι) :
    (quadratureMatrix u v).toEuclideanLin x 0 = ⟪u, x⟫ := by
  simp [quadratureMatrix, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, inner_eq_sum]

theorem quadratureMatrix_apply_one (u v x : EuclideanSpace ℝ ι) :
    (quadratureMatrix u v).toEuclideanLin x 1 = ⟪v, x⟫ := by
  simp [quadratureMatrix, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, inner_eq_sum]

/-- The envelope is the length of the pair of matched-filter outputs. -/
theorem norm_quadratureMatrix (u v x : EuclideanSpace ℝ ι) :
    ‖(quadratureMatrix u v).toEuclideanLin x‖ = envelope u v x := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, quadratureMatrix_apply_zero,
    quadratureMatrix_apply_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, envelope]

/-- For orthonormal `u`, `v` the two filters see white noise as white noise. -/
theorem quadratureMatrix_mul_transpose {u v : EuclideanSpace ℝ ι}
    (huv : Orthonormal ℝ ![u, v]) :
    quadratureMatrix u v * (1 : Matrix ι ι ℝ) * (quadratureMatrix u v).transpose = 1 := by
  have hu : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖u‖ = 1 by simpa using huv.1 0, one_pow]
  have hv : ⟪v, v⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖v‖ = 1 by simpa using huv.1 1, one_pow]
  have huv' : ⟪u, v⟫ = 0 := by simpa using huv.2 (show (0 : Fin 2) ≠ 1 by decide)
  rw [inner_eq_sum] at hu hv huv'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadratureMatrix, Matrix.mul_apply, hu, hv, huv', mul_comm]

/-- Under `N(m, I)`, the pair of filter outputs is `N(Q m, I₂)`. -/
theorem hasLaw_quadratureMatrix {u v : EuclideanSpace ℝ ι} (huv : Orthonormal ℝ ![u, v])
    (m : EuclideanSpace ℝ ι) :
    HasLaw (quadratureMatrix u v).toEuclideanLin
      (multivariateGaussian ((quadratureMatrix u v).toEuclideanLin m) 1)
      (multivariateGaussian m 1) where
  aemeasurable := (LinearMap.continuous_of_finiteDimensional _).measurable.aemeasurable
  map_eq := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian m Matrix.PosSemidef.one (quadratureMatrix u v) 0
    simp only [add_zero, quadratureMatrix_mul_transpose huv] at h
    exact h

omit [DecidableEq ι] in
theorem measurable_envelope (u v : EuclideanSpace ℝ ι) : Measurable (envelope u v) := by
  unfold envelope; fun_prop

/-- Under `N(m, I)` the envelope exceeds `τ ≥ 0` with probability `Q₁(r, τ)`, where `r` is the
envelope of the mean. -/
theorem measureReal_envelope_gt {u v : EuclideanSpace ℝ ι} (huv : Orthonormal ℝ ![u, v])
    (m : EuclideanSpace ℝ ι) {τ : ℝ} (hτ : 0 ≤ τ) :
    (multivariateGaussian m 1).real {x | τ < envelope u v x} = marcumQ 1 (envelope u v m) τ := by
  have h := measureReal_norm_gt_multivariateGaussian_eq_marcumQ (hasLaw_quadratureMatrix huv m) hτ
  simpa [norm_quadratureMatrix] using h

omit [DecidableEq ι] in
/-- The envelope of the signal of amplitude `a` is `|a|`, whatever its phase. -/
theorem envelope_quadratureSignal {u v : EuclideanSpace ℝ ι} (huv : Orthonormal ℝ ![u, v])
    (a θ : ℝ) : envelope u v (quadratureSignal u v a θ) = |a| := by
  have hu : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖u‖ = 1 by simpa using huv.1 0, one_pow]
  have hv : ⟪v, v⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖v‖ = 1 by simpa using huv.1 1, one_pow]
  have huv' : ⟪u, v⟫ = 0 := by simpa using huv.2 (show (0 : Fin 2) ≠ 1 by decide)
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv'
  rw [envelope, ← Real.sqrt_sq_eq_abs]
  congr 1
  simp only [quadratureSignal, inner_smul_right, inner_add_right, hu, hv, huv', hvu]
  nlinarith [sin_sq_add_cos_sq θ]

/-- `Q₁(0, τ) = exp (-τ²/2)`: the envelope of white noise has a Rayleigh law. -/
theorem marcumQ_one_zero {τ : ℝ} (hτ : 0 ≤ τ) : marcumQ 1 0 τ = exp (-τ ^ 2 / 2) := by
  rw [marcumQ_zero_left 1 hτ, mul_one, TauCeti.Probability.chiSquaredMeasure_two,
    cdf_expMeasure_eq (by norm_num)]
  split_ifs with h
  · ring_nf
  · exact absurd (sq_nonneg τ) h

/-- Marcum's `Q₁(|a|, b)` in the integral form `∫_b^∞ x exp (-(x² + a²)/2) I₀(a x) dx`. -/
theorem marcumQ_one_abs_eq_integral (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    marcumQ 1 |a| b = ∫ x in Ioi b, x * exp (-(x ^ 2 + a ^ 2) / 2) * besselI 0 (a * x) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [abs_zero, marcumQ_one_zero hb]
    have hF : ∀ x, HasDerivAt (fun x ↦ -exp (-x ^ 2 / 2)) (x * exp (-x ^ 2 / 2)) x := fun x ↦ by
      have := ((hasDerivAt_pow 2 x).neg.div_const 2).exp.neg
      convert this using 1
      simp only [Pi.neg_apply]
      push_cast
      ring_nf
    have hlim : Tendsto (fun x : ℝ ↦ -exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
      have : Tendsto (fun x : ℝ ↦ -x ^ 2 / 2) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)).atBot_div_const two_pos
      simpa using (tendsto_exp_atBot.comp this).neg
    have hcont : ContinuousWithinAt (fun x : ℝ ↦ -exp (-x ^ 2 / 2)) (Ici b) b :=
      (hF b).continuousAt.continuousWithinAt
    have hint : IntegrableOn (fun x ↦ x * exp (-x ^ 2 / 2)) (Ioi b) :=
      integrableOn_Ioi_deriv_of_nonneg hcont (fun x _ ↦ hF x)
        (fun x hx ↦ mul_nonneg (hb.trans (le_of_lt hx)) (exp_pos _).le) hlim
    have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun x _ ↦ hF x) hint hlim
    have hI : ∀ x : ℝ, x * exp (-(x ^ 2 + 0 ^ 2) / 2) * besselI 0 (0 * x) =
        x * exp (-x ^ 2 / 2) := fun x ↦ by
      simp [besselI_zero, neg_div]
    simp_rw [hI, h]
    ring
  · rw [marcumQ_eq_integral_besselI one_pos (abs_pos.2 ha) hb]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have hI : besselI 0 (|a| * x) = besselI 0 (a * x) :=
      le_antisymm (besselI_zero_le_of_sq_le (by rw [mul_pow, mul_pow, sq_abs]))
        (besselI_zero_le_of_sq_le (by rw [mul_pow, mul_pow, sq_abs]))
    simp only [sub_self, rpow_zero, mul_one, sq_abs, hI]

omit [DecidableEq ι] in
theorem measurable_quadratureSignal (u v : EuclideanSpace ℝ ι) (a : ℝ) :
    Measurable (quadratureSignal u v a) := by
  unfold quadratureSignal; fun_prop

theorem measurable_randomPhaseKernel (u v : EuclideanSpace ℝ ι) (a : ℝ) :
    Measurable fun θ ↦ multivariateGaussian (quadratureSignal u v a θ) (1 : Matrix ι ι ℝ) :=
  measurable_multivariateGaussian.comp
    ((measurable_quadratureSignal u v a).prodMk measurable_const)

/-- Under the random-phase law the envelope exceeds `τ ≥ 0` with probability `Q₁(|a|, τ)`: it
does so with that probability at every phase. -/
theorem measureReal_randomPhaseLaw_envelope_gt {u v : EuclideanSpace ℝ ι}
    (huv : Orthonormal ℝ ![u, v]) (a : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (randomPhaseLaw u v a).real {x | τ < envelope u v x} = marcumQ 1 |a| τ := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-π) π) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith [pi_pos])
  have hA : MeasurableSet {x | τ < envelope u v x} :=
    measurableSet_lt measurable_const (measurable_envelope u v)
  have hθ : ∀ θ, multivariateGaussian (quadratureSignal u v a θ) 1 {x | τ < envelope u v x} =
      ENNReal.ofReal (marcumQ 1 |a| τ) := fun θ ↦ by
    rw [← ofReal_measureReal (measure_ne_top _ _), measureReal_envelope_gt huv _ hτ,
      envelope_quadratureSignal huv]
  rw [measureReal_def, randomPhaseLaw,
    Measure.bind_apply hA (measurable_randomPhaseKernel u v a).aemeasurable]
  simp only [hθ, lintegral_const, measure_univ, mul_one]
  exact ENNReal.toReal_ofReal (marcumQ_nonneg zero_le_one _ _)

instance (u v : EuclideanSpace ℝ ι) (a : ℝ) : IsProbabilityMeasure (randomPhaseLaw u v a) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-π) π) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith [pi_pos])
  constructor
  rw [randomPhaseLaw, Measure.bind_apply MeasurableSet.univ
    (measurable_randomPhaseKernel u v a).aemeasurable]
  simp

/-- **Target 4.3 of roadmap 3425.** For `τ ≥ 0` the envelope test `1_{r > τ}` has
false-alarm probability `exp (-τ²/2)` and detection probability Marcum's
`Q₁(a, τ) = ∫_τ^∞ x exp (-(x² + a²)/2) I₀(a x) dx`, and no test of no larger false-alarm
probability detects the random-phase signal with larger probability. -/
theorem envelopeTest_mostPowerful {u v : EuclideanSpace ℝ ι} (huv : Orthonormal ℝ ![u, v])
    (a : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    let φ : EuclideanSpace ℝ ι → ℝ := fun x ↦ if τ < envelope u v x then 1 else 0
    (∫ x, φ x ∂multivariateGaussian 0 1) = exp (-τ ^ 2 / 2) ∧
      (∫ x, φ x ∂randomPhaseLaw u v a) =
        (∫ x in Ioi τ, x * exp (-(x ^ 2 + a ^ 2) / 2) * besselI 0 (a * x)) ∧
      ∀ ψ : EuclideanSpace ℝ ι → ℝ, IsStatisticalTest ψ →
        (∫ x, ψ x ∂multivariateGaussian 0 1) ≤ ∫ x, φ x ∂multivariateGaussian 0 1 →
          (∫ x, ψ x ∂randomPhaseLaw u v a) ≤ ∫ x, φ x ∂randomPhaseLaw u v a := by
  intro φ
  set A := {x | τ < envelope u v x}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_envelope u v)
  have hφA : ∀ P : Measure (EuclideanSpace ℝ ι), ∫ x, φ x ∂P = P.real A := fun P ↦ by
    rw [← integral_indicator_one hA]
    rfl
  refine ⟨?_, ?_, fun ψ hψ hle ↦ ?_⟩
  · rw [hφA, measureReal_envelope_gt huv 0 hτ, show envelope u v 0 = 0 by simp [envelope],
      marcumQ_one_zero hτ]
  · rw [hφA, measureReal_randomPhaseLaw_envelope_gt huv a hτ, marcumQ_one_abs_eq_integral a hτ]
  -- Neyman–Pearson, with the noise law as reference measure
  obtain ⟨hac, hrn⟩ := rnDeriv_randomPhaseLaw huv a
  set P₀ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 1
  set P₁ := randomPhaseLaw u v a
  set f₁ : EuclideanSpace ℝ ι → ℝ := fun x ↦ exp (-a ^ 2 / 2) * besselI 0 (a * envelope u v x)
  have h₀ : TauCeti.HasDensity P₀ P₀ fun _ ↦ (1 : ℝ) :=
    ⟨measurable_const, .of_forall fun _ ↦ zero_le_one, by simp⟩
  have h₁ : TauCeti.HasDensity P₁ P₀ f₁ := by
    refine ⟨?_, .of_forall fun x ↦ (mul_pos (exp_pos _) (besselI_zero_left_pos _)).le, ?_⟩
    · exact measurable_const.mul (measurable_besselI.comp
        (measurable_const.prodMk (measurable_const.mul (measurable_envelope u v))))
    · have : P₁.HaveLebesgueDecomposition P₀ := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
      rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
      exact withDensity_congr_ae hrn
  have hφ : TauCeti.IsStatisticalTest φ :=
    .mk (Measurable.ite hA measurable_const measurable_const) fun x ↦ by
      simp only [φ]; split_ifs <;> simp
  refine TauCeti.integral_le_of_neyman_pearson P₀ P₁ P₀ h₀ h₁
    (k := exp (-a ^ 2 / 2) * besselI 0 (a * τ)) hφ (.mk hψ.1 hψ.2) (.of_forall fun x ↦ ?_) hle
  have henv : 0 ≤ envelope u v x := Real.sqrt_nonneg _
  by_cases hx : τ < envelope u v x
  · refine ⟨fun _ ↦ by simp [φ, hx], fun hlt ↦ absurd hlt (not_lt.2 ?_)⟩
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left (besselI_zero_le_of_sq_le (by
      rw [mul_pow, mul_pow]; gcongr)) (exp_pos _).le
  · refine ⟨fun hlt ↦ absurd hlt (not_lt.2 ?_), fun _ ↦ by simp [φ, hx]⟩
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left (besselI_zero_le_of_sq_le (by
      rw [mul_pow, mul_pow]; gcongr; exact not_lt.1 hx)) (exp_pos _).le

end SignalDetection
