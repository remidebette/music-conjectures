module

public import KnownResults.Probability.SignalDetection.LikelihoodRatio
public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Probability.Distributions.Gaussian.Transforms
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# The matched-filter test is most powerful

Target 1.2 of the Tau Ceti roadmap 3425 (`notes/known/roadmap-3425/`). To decide between noise
`N(0, S)` and signal plus noise `N(s, S)`, threshold the matched filter `T x = ⟪S⁻¹ s, x⟫` at
`τ = d Φ⁻¹(1 - α)`, where `d = √⟪s, S⁻¹ s⟫` is the deflection and `Φ` the standard Gaussian
distribution function:

* **`SignalDetection.map_matchedFilter`**: under `N(m, S)` the statistic `T` is Gaussian with mean
  `T m` and variance `d²`;
* **`SignalDetection.falseAlarm_matchedFilter`** and **`SignalDetection.detection_matchedFilter`**:
  the test rejects with probability `α` under noise and `Φ(d - Φ⁻¹(1 - α))` under the signal;
* **`SignalDetection.matchedFilter_mostPowerful`**: for any threshold `τ`, no randomized test
  that rejects noise no more often detects the signal more often;
* **`SignalDetection.isGreatest_power_gaussianROC`**: at level `α` the best detection probability
  is `Φ(d - Φ⁻¹(1 - α))`.

The laws come from Tau Ceti's `TauCeti.Probability.map_inner_multivariateGaussian`. Optimality is
the Neyman–Pearson argument with the likelihood ratio of target 1.1: the ratio
`exp (T x - d² / 2)` exceeds `k = exp (τ - d² / 2)` exactly where the test rejects, so
`(1_{T > τ} - φ) (ratio - k) ≥ 0` pointwise. PaperLib has the general lemma
(`ProbabilityTheory.isMostPowerfulTest_npTest`, AI-written and agent-reviewed) with densities
taken against `P₀ + P₁`; here the density against `N(0, S)` is already explicit, so the argument is
run directly.

## Source

J. Neyman and E. S. Pearson, *On the problem of the most efficient tests of statistical hypotheses*,
Phil. Trans. R. Soc. A 231 (1933), https://doi.org/10.1098/rsta.1933.0009, for the lemma. R. Nowak,
*ECE 830 Statistical Signal Processing*, University of Wisconsin–Madison, Fall 2011, Lecture 6,
https://nowak.ece.wisc.edu/ece830/ece830_fall11_lecture6.pdf: Lemma 1 (Neyman–Pearson) p. 2 and the
detection probability p. 4; R. Nowak, *ECE 830 Statistical Signal Processing*, University of
Wisconsin–Madison, Fall 2011, Lecture 8,
https://nowak.ece.wisc.edu/ece830/ece830_fall11_lecture8.pdf: the matched filter, §1 and §1.1 p. 1,
and its detection probability, §1.3 p. 2. The statements are the roadmap's (Brett Koonce,
Apache-2.0); the proofs are ours.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped RealInnerProductSpace ENNReal

namespace SignalDetection

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}

/-- `S` sends `S⁻¹ s` back to `s`. -/
theorem toEuclideanLin_inv_apply (hS : S.PosDef) (s : EuclideanSpace ℝ ι) :
    S.toEuclideanLin (S⁻¹.toEuclideanLin s) = s := by
  simp only [Matrix.toEuclideanLin]
  ext i
  simp [Matrix.ofLp_toLpLin, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S).1 hS.isUnit)]

/-- The squared deflection `⟪s, S⁻¹ s⟫` is positive for a nonzero signal. -/
theorem inner_inv_pos (hS : S.PosDef) {s : EuclideanSpace ℝ ι} (hs : s ≠ 0) :
    0 < ⟪s, S⁻¹.toEuclideanLin s⟫ := by
  have h := hS.inv.dotProduct_mulVec_pos (x := WithLp.ofLp s) (by simpa using hs)
  simp only [Matrix.toEuclideanLin, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.ofLp_toLpLin] at h ⊢
  rwa [dotProduct_comm]

/-- The square of the deflection is `⟪s, S⁻¹ s⟫`. -/
theorem deflection_sq (hS : S.PosDef) (s : EuclideanSpace ℝ ι) :
    deflection S s ^ 2 = ⟪s, S⁻¹.toEuclideanLin s⟫ := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [deflection]
  · exact Real.sq_sqrt (inner_inv_pos hS hs).le

/-- **Target 1.2 of roadmap 3425 (laws).** Under `N(m, S)` the matched filter is Gaussian with
mean `T m` and variance `⟪s, S⁻¹ s⟫`. -/
theorem map_matchedFilter (hS : S.PosDef) (s m : EuclideanSpace ℝ ι) :
    (multivariateGaussian m S).map (matchedFilter S s) =
      gaussianReal (matchedFilter S s m) (⟪s, S⁻¹.toEuclideanLin s⟫).toNNReal := by
  have h := map_inner_multivariateGaussian m (S⁻¹.toEuclideanLin s) hS.posSemidef
  rw [toEuclideanLin_inv_apply hS, real_inner_comm s (S⁻¹.toEuclideanLin s)] at h
  exact h

theorem measurable_matchedFilter (s : EuclideanSpace ℝ ι) : Measurable (matchedFilter S s) :=
  (continuous_const.inner continuous_id).measurable

/-- The rejection probability of the threshold `τ` under `N(m, S)`. -/
private theorem measureReal_matchedFilter_gt (hS : S.PosDef) {s : EuclideanSpace ℝ ι}
    (hs : s ≠ 0) (m : EuclideanSpace ℝ ι) (τ : ℝ) :
    (multivariateGaussian m S).real {x | τ < matchedFilter S s x} =
      cdf (gaussianReal 0 1) ((matchedFilter S s m - τ) / deflection S s) := by
  have he := inner_inv_pos hS hs
  have hv : (⟪s, S⁻¹.toEuclideanLin s⟫).toNNReal ≠ 0 := by simpa using he
  rw [show {x | τ < matchedFilter S s x} = matchedFilter S s ⁻¹' Ioi τ from rfl,
    ← map_measureReal_apply (measurable_matchedFilter s) measurableSet_Ioi,
    map_matchedFilter hS, measureReal_Ioi_gaussianReal_eq_cdf _ hv, Real.coe_toNNReal _ he.le]
  rfl

/-- **Target 1.2 of roadmap 3425 (false alarm).** At `τ = d Φ⁻¹(1 - α)` the matched-filter test
rejects noise with probability `α`. -/
theorem falseAlarm_matchedFilter (hS : S.PosDef) {s : EuclideanSpace ℝ ι} (hs : s ≠ 0)
    {α : ℝ} (hα : α ∈ Ioo 0 1) :
    (multivariateGaussian 0 S).real
        {x | deflection S s * (gaussianReal 0 1).quantile (1 - α) < matchedFilter S s x} = α := by
  have hd : deflection S s ≠ 0 := (Real.sqrt_pos.2 (inner_inv_pos hS hs)).ne'
  have hu : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  rw [measureReal_matchedFilter_gt hS hs, show matchedFilter S s 0 = 0 by simp [matchedFilter],
    zero_sub, neg_div, mul_div_cancel_left₀ _ hd, cdf_gaussianReal_zero_one_neg,
    cdf_quantile_gaussianReal 0 one_ne_zero hu]
  ring

/-- **Target 1.2 of roadmap 3425 (detection).** At the same threshold the matched-filter test
detects the signal with probability `Φ(d - Φ⁻¹(1 - α))`. -/
theorem detection_matchedFilter (hS : S.PosDef) {s : EuclideanSpace ℝ ι} (hs : s ≠ 0) (α : ℝ) :
    (multivariateGaussian s S).real
        {x | deflection S s * (gaussianReal 0 1).quantile (1 - α) < matchedFilter S s x} =
      gaussianROC (deflection S s) α := by
  have hd : deflection S s ≠ 0 := (Real.sqrt_pos.2 (inner_inv_pos hS hs)).ne'
  rw [measureReal_matchedFilter_gt hS hs, gaussianROC]
  congr 1
  rw [show matchedFilter S s s = deflection S s ^ 2 by
    rw [deflection_sq hS, matchedFilter, real_inner_comm]]
  field_simp

/-- The threshold test `1_{T > τ}` integrates to the probability of `T > τ`. -/
private theorem integral_thresholdIndicator (P : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure P] (s : EuclideanSpace ℝ ι) (τ : ℝ) :
    ∫ x, (if τ < matchedFilter S s x then (1 : ℝ) else 0) ∂P =
      P.real {x | τ < matchedFilter S s x} := by
  rw [← integral_indicator_one (measurableSet_lt measurable_const (measurable_matchedFilter s))]
  rfl

/-- The Neyman–Pearson step: a randomized test that rejects noise no more often than the
threshold test `1_{T > τ}` detects the signal no more often. -/
private theorem integral_le_of_level (hS : S.PosDef) (s : EuclideanSpace ℝ ι) (τ : ℝ)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : IsStatisticalTest ψ)
    (hlevel : ∫ x, ψ x ∂multivariateGaussian 0 S ≤
      (multivariateGaussian 0 S).real {x | τ < matchedFilter S s x}) :
    ∫ x, ψ x ∂multivariateGaussian s S ≤
      (multivariateGaussian s S).real {x | τ < matchedFilter S s x} := by
  obtain ⟨hφm, hφ⟩ := hψ
  set P₀ := multivariateGaussian 0 S
  set P₁ := multivariateGaussian s S
  have : P₁.HaveLebesgueDecomposition P₀ := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  set T := matchedFilter S s
  set e := ⟪s, S⁻¹.toEuclideanLin s⟫
  set A := {x | τ < T x}
  set k := exp (τ - e / 2)
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_matchedFilter s)
  obtain ⟨hac, hrn⟩ := rnDeriv_multivariateGaussian_shift hS s
  set g : EuclideanSpace ℝ ι → ℝ := fun x => A.indicator 1 x - ψ x
  have hgm : Measurable g := (measurable_one.indicator hA).sub hφm
  have hgb : ∀ x, ‖g x‖ ≤ 1 := fun x => by
    have h0 := (hφ x).1
    have h1 := (hφ x).2
    by_cases hx : x ∈ A
    · have : g x = 1 - ψ x := by simp [g, hx]
      rw [this, Real.norm_eq_abs, abs_le]; constructor <;> linarith
    · have : g x = -ψ x := by simp [g, hx]
      rw [this, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hgi : ∀ P : Measure (EuclideanSpace ℝ ι), [IsFiniteMeasure P] → Integrable g P :=
    fun P _ => (integrable_const (1 : ℝ)).mono' hgm.aestronglyMeasurable (.of_forall hgb)
  have hψi : ∀ P : Measure (EuclideanSpace ℝ ι), [IsFiniteMeasure P] → Integrable ψ P :=
    fun P _ => (integrable_const (1 : ℝ)).mono' hφm.aestronglyMeasurable
      (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hφ x).1, (hφ x).2])
  -- the detection gap is `∫ ratio * g` against noise
  have hgap : ∫ x, g x ∂P₁ = ∫ x, (P₁.rnDeriv P₀ x).toReal * g x ∂P₀ :=
    (integral_toReal_rnDeriv_mul hac).symm
  have hRgi : Integrable (fun x => (P₁.rnDeriv P₀ x).toReal * g x) P₀ :=
    (integrable_toReal_rnDeriv_mul_iff hac).2 (hgi P₁)
  -- pointwise, `ratio * g ≥ k * g`
  have hpt : ∀ᵐ x ∂P₀, k * g x ≤ (P₁.rnDeriv P₀ x).toReal * g x := by
    filter_upwards [hrn] with x hx
    rw [hx, ENNReal.toReal_ofReal (exp_pos _).le]
    have hφx := hφ x
    by_cases hxA : x ∈ A
    · have : g x = 1 - ψ x := by simp [g, hxA]
      have hτ : τ < T x := hxA
      rw [this]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (by simp only [T] at hτ; linarith))
        (by linarith [hφx.2])
    · have : g x = -ψ x := by simp [g, hxA]
      have hτ : ¬ τ < T x := hxA
      rw [this, mul_neg, mul_neg, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (by simp only [T] at hτ; linarith))
        hφx.1
  have hmono := integral_mono_ae ((hgi P₀).const_mul k) hRgi hpt
  rw [integral_const_mul, ← hgap] at hmono
  have hint : ∀ (P : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure P],
      ∫ x, g x ∂P = P.real A - ∫ x, ψ x ∂P := fun P _ => by
    simp only [g]
    rw [integral_sub (f := A.indicator 1) ((integrable_const (1 : ℝ)).indicator hA) (hψi P),
      integral_indicator_one hA]
  rw [hint P₀, hint P₁] at hmono
  nlinarith [exp_pos (τ - e / 2), mul_nonneg (exp_pos (τ - e / 2)).le (sub_nonneg.2 hlevel)]

/-- **Target 1.2 of roadmap 3425.** The matched-filter threshold test has false-alarm
probability `Φ (-τ/d)` and detection probability `Φ (d - τ/d)`, and no test of no larger
false-alarm probability detects with larger probability. -/
theorem matchedFilter_mostPowerful (hS : S.PosDef) {s : EuclideanSpace ℝ ι}
    (hs : s ≠ 0) (τ : ℝ) :
    let φ : EuclideanSpace ℝ ι → ℝ := fun x ↦ if τ < matchedFilter S s x then 1 else 0
    (∫ x, φ x ∂multivariateGaussian 0 S) = cdf (gaussianReal 0 1) (-(τ / deflection S s)) ∧
      (∫ x, φ x ∂multivariateGaussian s S) =
        cdf (gaussianReal 0 1) (deflection S s - τ / deflection S s) ∧
      ∀ ψ : EuclideanSpace ℝ ι → ℝ, IsStatisticalTest ψ →
        (∫ x, ψ x ∂multivariateGaussian 0 S) ≤ ∫ x, φ x ∂multivariateGaussian 0 S →
          (∫ x, ψ x ∂multivariateGaussian s S) ≤ ∫ x, φ x ∂multivariateGaussian s S := by
  intro φ
  have hd : deflection S s ≠ 0 := (Real.sqrt_pos.2 (inner_inv_pos hS hs)).ne'
  simp only [φ, integral_thresholdIndicator]
  refine ⟨?_, ?_, fun ψ hψ hle => integral_le_of_level hS s τ hψ hle⟩
  · rw [measureReal_matchedFilter_gt hS hs, show matchedFilter S s 0 = 0 by simp [matchedFilter],
      zero_sub, neg_div]
  · rw [measureReal_matchedFilter_gt hS hs, show matchedFilter S s s = deflection S s ^ 2 by
      rw [deflection_sq hS, matchedFilter, real_inner_comm]]
    congr 1
    field_simp

/-- **Target 1.2 of roadmap 3425.** At every level `α ∈ (0, 1)` the largest detection
probability of a test of false-alarm probability at most `α` is `gaussianROC d α`. -/
theorem isGreatest_power_gaussianROC (hS : S.PosDef) (s : EuclideanSpace ℝ ι)
    {α : ℝ} (hα : α ∈ Ioo 0 1) :
    IsGreatest {β : ℝ | ∃ ψ : EuclideanSpace ℝ ι → ℝ, IsStatisticalTest ψ ∧
        (∫ x, ψ x ∂multivariateGaussian 0 S) ≤ α ∧ β = ∫ x, ψ x ∂multivariateGaussian s S}
      (gaussianROC (deflection S s) α) := by
  have hu : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  rcases eq_or_ne s 0 with rfl | hs
  · have h0 : gaussianROC (deflection S 0) α = α := by
      simp only [gaussianROC, deflection, map_zero, inner_zero_left, Real.sqrt_zero, zero_sub]
      rw [cdf_gaussianReal_zero_one_neg, cdf_quantile_gaussianReal 0 one_ne_zero hu]
      ring
    rw [h0]
    refine ⟨⟨fun _ => α, ⟨measurable_const, fun _ => ⟨hα.1.le, hα.2.le⟩⟩, by simp, by simp⟩, ?_⟩
    rintro _ ⟨ψ, -, hle, rfl⟩
    exact hle
  · set τ := deflection S s * (gaussianReal 0 1).quantile (1 - α)
    have hA0 := falseAlarm_matchedFilter hS hs hα
    have hA1 := detection_matchedFilter hS hs α
    refine ⟨⟨fun x => if τ < matchedFilter S s x then 1 else 0,
      ⟨(measurable_const.ite (measurableSet_lt measurable_const (measurable_matchedFilter s))
        measurable_const), fun x => by dsimp only; split_ifs <;> simp⟩, ?_, ?_⟩, ?_⟩
    · rw [integral_thresholdIndicator, hA0]
    · rw [integral_thresholdIndicator, hA1]
    · rintro _ ⟨ψ, hψ, hle, rfl⟩
      rw [← hA1]
      exact integral_le_of_level hS s τ hψ (hA0 ▸ hle)

end SignalDetection
