module

public import KnownResults.Probability.SignalDetection.Defs
public import PaperLib.Statistics.Classification.RocAuc
public import TauCeti.Probability.Quantile
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The area under the ROC curve is the Mann–Whitney probability

Target 2.1 of the Tau Ceti roadmap 3425 (`notes/known/roadmap-3425/`), for any two laws of a score
on `ℝ`: `P₀` under noise, `P₁` under signal. At level `α`, the randomized threshold test rejects a
score `y` with probability `thresholdTest P₀ α y`: always when `P₀(y, ∞) + P₀{y} ≤ α`, never when
`α ≤ P₀(y, ∞)`, and with the linear interpolation in between (equivalently, it rejects when
`P₀(y, ∞) + V · P₀{y} ≤ α` for an independent uniform `V`).

* **`SignalDetection.integral_thresholdTest`**: at every level `0 < α < 1` the test has size
  exactly `α` under `P₀`;
* **`SignalDetection.integral_rocCurve`**: the area under the roadmap's ROC curve
  `rocCurve P₀ P₁` (threshold the quantile of `P₀` at `1 - α`, randomized at an atom) is the
  probability that a signal score beats a noise score, ties counted half (Mann–Whitney). The
  detection probability of `thresholdTest` is that curve off countably many levels (where the
  threshold is an atom of `P₁` but not of `P₀`), and its area is PaperLib's
  `distributionalAuc P₁ P₀` (`SignalDetection.integral_integral_thresholdTest`).

Exact size: at the quantile `t` of `P₀` at `1 - α`, the test rejects every score above `t`, none
below, and `t` with the probability that fills the gap. Area: for a fixed score `y` the rejection
probability rises linearly from `0` to `1` as `α` crosses `[P₀(y, ∞), P₀[y, ∞)]`, so its integral
over `α` is `P₀(-∞, y) + P₀{y} / 2`; Fubini then gives the Mann–Whitney probability. PaperLib's
`ProbabilityTheory.distributionalAuc` and `rocIndicator` are AI-written and agent-reviewed; the
statements used here are their definitions.

## Source

T. Fawcett, *An introduction to ROC analysis*, Pattern Recognition Letters 27 (2006),
https://doi.org/10.1016/j.patrec.2005.10.010, §7 p. 868 (the area is the Wilcoxon–Mann–Whitney
probability), as the roadmap cites it. The statement is the roadmap's (Brett Koonce,
Apache-2.0); the definitions of the test and the proofs are ours.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace SignalDetection

/-- The randomized threshold test of level `α` for scores of law `P₀`: the probability of
rejecting the score `y`. -/
def thresholdTest (P₀ : Measure ℝ) (α y : ℝ) : ℝ :=
  if P₀.real {y} = 0 then (if P₀.real (Ioi y) ≤ α then 1 else 0)
  else max 0 (min 1 ((α - P₀.real (Ioi y)) / P₀.real {y}))

variable {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]

theorem thresholdTest_mem_Icc (P₀ : Measure ℝ) (α y : ℝ) : thresholdTest P₀ α y ∈ Icc 0 1 := by
  unfold thresholdTest
  split_ifs <;> simp

private theorem measureReal_Iio_add_singleton (y : ℝ) :
    P₀.real (Iio y) + P₀.real {y} = cdf P₀ y := by
  rw [cdf_eq_real, ← Iio_union_right, measureReal_union
    (disjoint_singleton_right.2 (lt_irrefl y)) (measurableSet_singleton y)]

private theorem measureReal_three (y : ℝ) :
    P₀.real (Iio y) + P₀.real {y} + P₀.real (Ioi y) = 1 := by
  rw [measureReal_Iio_add_singleton, Measure.measureReal_Ioi_eq_one_sub_cdf]
  ring

theorem measurable_measureReal_Ioi (P₀ : Measure ℝ) [IsFiniteMeasure P₀] :
    Measurable fun y => P₀.real (Ioi y) := by
  have h : Antitone fun y => P₀.real (Ioi y) := fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)
  exact h.measurable

theorem measurable_measureReal_singleton : Measurable fun y => P₀.real {y} := by
  have h : (fun y => P₀.real {y}) = fun y => cdf P₀ y - P₀.real (Iio y) := by
    funext y; rw [← measureReal_Iio_add_singleton]; ring
  rw [h]
  have hm : Monotone fun y => P₀.real (Iio y) := fun _ _ h => measureReal_mono (Iio_subset_Iio h)
  exact (monotone_cdf P₀).measurable.sub hm.measurable

theorem measurable_thresholdTest : Measurable fun q : ℝ × ℝ => thresholdTest P₀ q.1 q.2 := by
  have ha : Measurable fun q : ℝ × ℝ => P₀.real (Ioi q.2) :=
    (measurable_measureReal_Ioi P₀).comp measurable_snd
  have hp : Measurable fun q : ℝ × ℝ => P₀.real {q.2} :=
    (measurable_measureReal_singleton (P₀ := P₀)).comp measurable_snd
  refine Measurable.ite (measurableSet_eq_fun hp measurable_const)
    (Measurable.ite (measurableSet_le ha measurable_fst) measurable_const measurable_const)
    (measurable_const.max (measurable_const.min ((measurable_fst.sub ha).div hp)))

/-- At a level `0 < α < 1` the test rejects every score above the threshold `t`, none below,
and `t` with probability `thresholdTest P₀ α t`. -/
theorem thresholdTest_eq_indicator {α : ℝ} (hα : α ∈ Ioo 0 1) (y : ℝ) :
    thresholdTest P₀ α y = (Ioi (rocThreshold P₀ α)).indicator 1 y +
      ({rocThreshold P₀ α} : Set ℝ).indicator
        (fun _ => thresholdTest P₀ α (rocThreshold P₀ α)) y := by
  set u := 1 - α
  have hu0 : 0 < u := by simp only [u]; linarith [hα.2]
  have hu1 : u < 1 := by simp only [u]; linarith [hα.1]
  have ht : rocThreshold P₀ α = P₀.quantile u := rfl
  set t := P₀.quantile u
  rw [ht]
  have hlt : ∀ y < t, cdf P₀ y < u := fun y hy => by
    by_contra h
    exact absurd ((Measure.quantile_le_iff P₀ hu0 hu1).2 (not_lt.1 h)) (not_le.2 hy)
  have hct : u ≤ cdf P₀ t := Measure.le_cdf_quantile P₀ hu1
  rcases lt_trichotomy y t with hy | rfl | hy
  · have h1 : α < P₀.real (Ioi y) := by
      rw [Measure.measureReal_Ioi_eq_one_sub_cdf]; linarith [hlt y hy]
    simp only [indicator_of_notMem (notMem_Ioi.2 hy.le),
      indicator_of_notMem (show y ∉ ({t} : Set ℝ) from hy.ne), add_zero, thresholdTest]
    split_ifs with hp h2
    · linarith
    · rfl
    · have hp' : 0 < P₀.real {y} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)
      have : (α - P₀.real (Ioi y)) / P₀.real {y} < 0 := div_neg_of_neg_of_pos (by linarith) hp'
      simp [this.le]
  · simp
  · have hcG : cdf P₀ t ≤ P₀.real (Iio y) := by
      rw [cdf_eq_real]; exact measureReal_mono (Iic_subset_Iio.2 hy)
    have h3 := measureReal_three (P₀ := P₀) y
    simp only [indicator_of_mem (mem_Ioi.2 hy), Pi.one_apply,
      indicator_of_notMem (show y ∉ ({t} : Set ℝ) from hy.ne'), add_zero, thresholdTest]
    split_ifs with hp h2
    · rfl
    · exact absurd (by simp only [u] at hct; linarith) h2
    · have hp' : 0 < P₀.real {y} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)
      have : 1 ≤ (α - P₀.real (Ioi y)) / P₀.real {y} := by
        rw [le_div_iff₀ hp']; simp only [u] at hct; linarith
      simp [this]

/-- At the threshold, the atom times the randomization fills the gap `cdf P₀ t - (1 - α)`. -/
theorem measureReal_singleton_mul_thresholdTest {α : ℝ} (hα : α ∈ Ioo 0 1) :
    P₀.real {rocThreshold P₀ α} * thresholdTest P₀ α (rocThreshold P₀ α) =
      cdf P₀ (rocThreshold P₀ α) - (1 - α) := by
  set u := 1 - α
  have hu0 : 0 < u := by simp only [u]; linarith [hα.2]
  have hu1 : u < 1 := by simp only [u]; linarith [hα.1]
  have ht : rocThreshold P₀ α = P₀.quantile u := rfl
  set t := P₀.quantile u
  rw [ht]
  have hct : u ≤ cdf P₀ t := Measure.le_cdf_quantile P₀ hu1
  have hGt : P₀.real (Iio t) ≤ u := Measure.measureReal_Iio_quantile_le P₀ hu0
  have h1 := measureReal_Iio_add_singleton (P₀ := P₀) t
  unfold thresholdTest
  split_ifs with hp h2
  · rw [hp] at h1 ⊢; linarith
  · rw [hp] at h1 ⊢; linarith
  · have hp' : 0 < P₀.real {t} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)
    have hIoi := Measure.measureReal_Ioi_eq_one_sub_cdf P₀ t
    have e : (α - P₀.real (Ioi t)) / P₀.real {t} = (cdf P₀ t - u) / P₀.real {t} := by
      rw [hIoi]; simp only [u]; ring_nf
    have hle : (cdf P₀ t - u) / P₀.real {t} ≤ 1 := by rw [div_le_one hp']; linarith
    have hge : 0 ≤ (cdf P₀ t - u) / P₀.real {t} := div_nonneg (by linarith) hp'.le
    rw [e, min_eq_right hle, max_eq_right hge]
    field_simp

/-- **Target 2.1 of roadmap 3425 (exact size).** At every level `0 < α < 1` the randomized
threshold test rejects a score of law `P₀` with probability exactly `α`. -/
theorem integral_thresholdTest {α : ℝ} (hα : α ∈ Ioo 0 1) :
    ∫ y, thresholdTest P₀ α y ∂P₀ = α := by
  set t := rocThreshold P₀ α
  rw [integral_congr_ae (.of_forall (thresholdTest_eq_indicator hα)),
    integral_add (f := (Ioi t).indicator 1)
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
      ((integrable_const _).indicator (measurableSet_singleton t)),
    integral_indicator_one measurableSet_Ioi,
    integral_indicator_const _ (measurableSet_singleton t), smul_eq_mul,
    measureReal_singleton_mul_thresholdTest hα, Measure.measureReal_Ioi_eq_one_sub_cdf]
  ring

/-- For a fixed score `y`, the rejection probability integrated over the levels in `[0, 1]` is
`P₀(-∞, y) + P₀{y} / 2`. -/
theorem integral_thresholdTest_level (y : ℝ) :
    ∫ α in (0 : ℝ)..1, thresholdTest P₀ α y = P₀.real (Iio y) + P₀.real {y} / 2 := by
  set a := P₀.real (Ioi y)
  set p := P₀.real {y}
  have h3 : P₀.real (Iio y) + p + a = 1 := measureReal_three y
  have ha0 : 0 ≤ a := measureReal_nonneg
  have hG0 : 0 ≤ P₀.real (Iio y) := measureReal_nonneg
  have hii : ∀ b c : ℝ, IntervalIntegrable (fun α => thresholdTest P₀ α y) volume b c :=
    fun b c => (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      ((measurable_thresholdTest (P₀ := P₀)).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun α => by
        have := thresholdTest_mem_Icc P₀ α y
        show ‖thresholdTest P₀ α y‖ ≤ 1
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])
  rcases eq_or_ne p 0 with hp | hp
  · have hf : ∀ α, thresholdTest P₀ α y = if a ≤ α then 1 else 0 := fun α => by
      simp [thresholdTest, a, show P₀.real {y} = 0 from hp]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 a) (hii a 1)]
    have e1 : ∫ α in (0 : ℝ)..a, thresholdTest P₀ α y = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
      · simp
      · filter_upwards [compl_mem_ae_iff.2 (Real.volume_singleton (a := a))] with α hα hmem
        rw [uIoc_of_le ha0] at hmem
        rw [hf]; simp [not_le.2 (lt_of_le_of_ne hmem.2 hα)]
    have e2 : ∫ α in a..1, thresholdTest P₀ α y = 1 - a := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
      · simp
      · intro α hα
        rw [uIcc_of_le (by linarith)] at hα
        dsimp only
        rw [hf]; simp [hα.1]
    rw [e1, e2, hp]; linarith
  · have hp' : 0 < p := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)
    have hf : ∀ α, thresholdTest P₀ α y = max 0 (min 1 ((α - a) / p)) := fun α => by
      simp [thresholdTest, p, a, show P₀.real {y} ≠ 0 from hp]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 a) (hii a 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hii a (a + p)) (hii (a + p) 1)]
    have e1 : ∫ α in (0 : ℝ)..a, thresholdTest P₀ α y = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro α hα
        rw [uIcc_of_le ha0] at hα
        have : (α - a) / p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hα.2]) hp'.le
        dsimp only
        rw [hf, min_eq_right (this.trans zero_le_one), max_eq_left this]
    have e2 : ∫ α in a..a + p, thresholdTest P₀ α y = p / 2 := by
      rw [intervalIntegral.integral_congr (g := fun α => (α - a) / p)]
      · rw [intervalIntegral.integral_div,
          intervalIntegral.integral_comp_sub_right (fun x => x) a, integral_id]
        field_simp
        ring
      · intro α hα
        rw [uIcc_of_le (by linarith)] at hα
        have h0 : 0 ≤ (α - a) / p := div_nonneg (by linarith [hα.1]) hp'.le
        have h1 : (α - a) / p ≤ 1 := by rw [div_le_one hp']; linarith [hα.2]
        dsimp only
        rw [hf, min_eq_right h1, max_eq_right h0]
    have e3 : ∫ α in a + p..1, thresholdTest P₀ α y = 1 - (a + p) := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
      · simp
      · intro α hα
        rw [uIcc_of_le (by linarith)] at hα
        have : 1 ≤ (α - a) / p := by rw [le_div_iff₀ hp']; linarith [hα.1]
        dsimp only
        rw [hf, min_eq_left this, max_eq_right zero_le_one]
    rw [e1, e2, e3]; linarith

/-- The area under the detection probabilities of the tests `thresholdTest P₀ α` is PaperLib's
`distributionalAuc P₁ P₀`. -/
theorem integral_integral_thresholdTest (P₁ : Measure ℝ) [IsProbabilityMeasure P₁] :
    ∫ α in (0 : ℝ)..1, ∫ y, thresholdTest P₀ α y ∂P₁ = distributionalAuc P₁ P₀ := by
  have hint : Integrable (Function.uncurry fun α y => thresholdTest P₀ α y)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod P₁) :=
    (integrable_const (1 : ℝ)).mono' (measurable_thresholdTest (P₀ := P₀)).aestronglyMeasurable
      (.of_forall fun q => by
        have := thresholdTest_mem_Icc P₀ q.1 q.2
        show ‖thresholdTest P₀ q.1 q.2‖ ≤ 1
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])
  rw [intervalIntegral.integral_of_le zero_le_one]
  rw [integral_integral_swap hint, distributionalAuc_def,
    integral_prod _ (integrable_rocIndicator P₁ P₀)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_thresholdTest_level]
  have hr : (fun z => rocIndicator y z) =
      fun z => (Iio y).indicator 1 z + ({y} : Set ℝ).indicator (fun _ => (1 : ℝ) / 2) z := by
    funext z
    rcases lt_trichotomy z y with h | rfl | h
    · simp [h, h.ne]
    · simp [rocIndicator_self]
    · simp [rocIndicator_of_gt h, not_lt.2 h.le, h.ne']
  rw [hr, integral_add (f := (Iio y).indicator 1) ((integrable_const (1 : ℝ)).indicator measurableSet_Iio)
      ((integrable_const _).indicator (measurableSet_singleton y)),
    integral_indicator_one measurableSet_Iio,
    integral_indicator_const _ (measurableSet_singleton y), smul_eq_mul]
  ring

/-- Off the levels where the threshold is an atom of `μ₁` but not of `μ₀`, the roadmap's
`rocCurve μ₀ μ₁` is the detection probability of `thresholdTest μ₀`. -/
theorem integral_thresholdTest_eq_rocCurve (P₁ : Measure ℝ) [IsProbabilityMeasure P₁]
    {α : ℝ} (hα : α ∈ Ioo 0 1)
    (h : ¬ (P₀.real {rocThreshold P₀ α} = 0 ∧ P₁.real {rocThreshold P₀ α} ≠ 0)) :
    ∫ y, thresholdTest P₀ α y ∂P₁ = rocCurve P₀ P₁ α := by
  set t := rocThreshold P₀ α
  rw [integral_congr_ae (.of_forall (thresholdTest_eq_indicator hα)),
    integral_add (f := (Ioi t).indicator 1)
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
      ((integrable_const _).indicator (measurableSet_singleton t)),
    integral_indicator_one measurableSet_Ioi,
    integral_indicator_const _ (measurableSet_singleton t), smul_eq_mul, rocCurve]
  congr 1
  rw [mul_comm]
  by_cases hp : P₀.real {t} = 0
  · have : P₁.real {t} = 0 := by by_contra h'; exact h ⟨hp, h'⟩
    rw [this, mul_zero, mul_zero]
  · congr 1
    simp only [rocRandomization, thresholdTest]
    rw [show rocThreshold P₀ α = t from rfl]
    simp only [hp, ↓reduceIte]
    have hp' : 0 < P₀.real {t} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)
    have hm := measureReal_singleton_mul_thresholdTest (P₀ := P₀) hα
    have h1 := measureReal_Iio_add_singleton (P₀ := P₀) t
    have hGt : P₀.real (Iio t) ≤ 1 - α :=
      Measure.measureReal_Iio_quantile_le P₀ (by linarith [hα.2])
    have hct : 1 - α ≤ cdf P₀ t := Measure.le_cdf_quantile P₀ (by linarith [hα.1])
    have hIoi := Measure.measureReal_Ioi_eq_one_sub_cdf P₀ t
    have hle : (α - P₀.real (Ioi t)) / P₀.real {t} ≤ 1 := by
      rw [div_le_one hp']; linarith
    have hge : 0 ≤ (α - P₀.real (Ioi t)) / P₀.real {t} := div_nonneg (by linarith) hp'.le
    rw [min_eq_right hle, max_eq_right hge]

/-- **Target 2.1 of roadmap 3425.** The area under the ROC curve is the Mann–Whitney probability
`P(X₀ < X₁) + P(X₀ = X₁)/2` for independent `X₀ ∼ μ₀` and `X₁ ∼ μ₁`. -/
theorem integral_rocCurve (μ₀ μ₁ : Measure ℝ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] :
    (∫ α in (0 : ℝ)..1, rocCurve μ₀ μ₁ α) =
      (μ₀.prod μ₁).real {p | p.1 < p.2} + (μ₀.prod μ₁).real {p | p.1 = p.2} / 2 := by
  -- the levels where the two curves may differ are countably many
  set E := {α | α ∈ Ioo (0 : ℝ) 1 ∧ μ₀.real {rocThreshold μ₀ α} = 0 ∧
    μ₁.real {rocThreshold μ₀ α} ≠ 0}
  have hE : E.Countable := by
    refine MapsTo.countable_of_injOn (f := rocThreshold μ₀) (t := {x | 0 < μ₁ {x}}) ?_ ?_
      (Measure.countable_meas_pos_of_disjoint_iUnion (fun x => measurableSet_singleton x)
        (fun x y hxy => disjoint_singleton.2 hxy))
    · rintro α ⟨-, -, h⟩
      exact pos_iff_ne_zero.2 fun h0 : μ₁ {rocThreshold μ₀ α} = 0 => h (by simp [measureReal_def, h0])
    · rintro α ⟨hα, h0, -⟩ β ⟨hβ, -, -⟩ hαβ
      have key : ∀ γ ∈ Ioo (0 : ℝ) 1, μ₀.real {rocThreshold μ₀ γ} = 0 →
          cdf μ₀ (rocThreshold μ₀ γ) = 1 - γ := fun γ hγ hz => by
        have := measureReal_singleton_mul_thresholdTest (P₀ := μ₀) hγ
        rw [hz, zero_mul] at this; linarith
      have h1 := key α hα h0
      have h0' : μ₀.real {rocThreshold μ₀ β} = 0 := by simpa [← hαβ] using h0
      have h2 := key β hβ h0'
      rw [hαβ] at h1
      linarith
  have hae : ∀ᵐ α ∂volume, α ∈ Ι (0 : ℝ) 1 →
      rocCurve μ₀ μ₁ α = ∫ y, thresholdTest μ₀ α y ∂μ₁ := by
    filter_upwards [(hE.union (countable_singleton (1 : ℝ))).ae_notMem volume] with α hα hmem
    rw [uIoc_of_le zero_le_one] at hmem
    have h1 : α ≠ 1 := fun h => hα (Or.inr h)
    have hα' : α ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 h1⟩
    exact (integral_thresholdTest_eq_rocCurve μ₁ hα' fun h => hα (Or.inl ⟨hα', h⟩)).symm
  rw [intervalIntegral.integral_congr_ae hae, integral_integral_thresholdTest,
    distributionalAuc_eq_measureReal_lt_add_half_eq, ← Measure.prod_swap,
    map_measureReal_apply measurable_swap (measurableSet_lt measurable_snd measurable_fst),
    map_measureReal_apply measurable_swap (measurableSet_eq_fun measurable_snd measurable_fst)]
  have e1 : Prod.swap ⁻¹' {p : ℝ × ℝ | p.2 < p.1} = {p | p.1 < p.2} := rfl
  have e2 : Prod.swap ⁻¹' {p : ℝ × ℝ | p.2 = p.1} = {p | p.1 = p.2} := rfl
  rw [e1, e2]
  ring

end SignalDetection
