/-
Copyright the contributors to TauCetiProject/TauCetiRoadmap.
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except
in compliance with the License. You may obtain a copy of the License at
http://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed under the License
is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and limitations under the
License.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Quantile
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Matched filter, deflection, ROC curves, signals of unknown phase

The definitions of the Tau Ceti roadmap 3425 (`notes/known/roadmap-3425/`), copied from
its `Suggested.lean` (Brett Koonce, Apache-2.0,
https://github.com/TauCetiProject/TauCetiRoadmap/pull/3425, commit `063bbb5`):

* `matchedFilter S s x = ⟪S⁻¹ s, x⟫`: the observation `x` correlated with the signal `s`,
  weighted by the inverse noise covariance `S⁻¹`;
* `deflection S s = √⟪s, S⁻¹ s⟫`: the signal-to-noise ratio the matched filter achieves;
* `gaussianROC d α = Φ (d - Φ⁻¹ (1 - α))`: the best detection probability at false-alarm
  probability `α` for deflection `d`, with `Φ` the standard Gaussian distribution function;
* `IsStatisticalTest φ`: `φ` is a randomized test, measurable with values in `[0, 1]`;
* `rocThreshold`, `rocRandomization`, `rocCurve μ₀ μ₁`: the randomized threshold test of size
  `α` on a score of null law `μ₀` (threshold the quantile of `μ₀` at `1 - α`, randomized at an
  atom), and its detection probability under `μ₁`;
* `quadratureSignal u v a θ = a (cos θ u + sin θ v)`, `envelope u v x = √(⟪u, x⟫² + ⟪v, x⟫²)`
  and `randomPhaseLaw u v a`, the law of the observation when the phase is uniform on `(-π, π]`
  and the noise white.

The names `rocThreshold` and `rocRandomization` are as there; nothing here is renamed.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace SignalDetection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matched-filter statistic `⟪S⁻¹ s, x⟫`. -/
def matchedFilter (S : Matrix ι ι ℝ) (s x : EuclideanSpace ℝ ι) : ℝ :=
  ⟪S⁻¹.toEuclideanLin s, x⟫

/-- The deflection `d = √⟪s, S⁻¹ s⟫` of the signal `s` in noise of covariance `S`. -/
def deflection (S : Matrix ι ι ℝ) (s : EuclideanSpace ℝ ι) : ℝ :=
  √⟪s, S⁻¹.toEuclideanLin s⟫

/-- The Neyman–Pearson ROC of the Gaussian shift problem with deflection `d`:
`α ↦ Φ (d - Φ⁻¹ (1 - α))`. -/
def gaussianROC (d α : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (d - (gaussianReal 0 1).quantile (1 - α))

/-- A randomized test: measurable, with values in `[0, 1]`. -/
def IsStatisticalTest {X : Type*} [MeasurableSpace X] (φ : X → ℝ) : Prop :=
  Measurable φ ∧ ∀ x, φ x ∈ Icc 0 1

/-- The threshold of the size-`α` test on a score with null law `μ₀`: the quantile of `μ₀` at
`1 - α`. -/
def rocThreshold (μ₀ : Measure ℝ) (α : ℝ) : ℝ :=
  μ₀.quantile (1 - α)

/-- The randomization at the threshold: `(α - μ₀ (t, ∞)) / μ₀ {t}` when `t` is an atom of `μ₀`,
and `0` otherwise. -/
def rocRandomization (μ₀ : Measure ℝ) (α : ℝ) : ℝ :=
  if μ₀.real {rocThreshold μ₀ α} = 0 then 0
  else (α - μ₀.real (Ioi (rocThreshold μ₀ α))) / μ₀.real {rocThreshold μ₀ α}

/-- The ROC curve: the detection probability under `μ₁` of the randomized threshold test of
size `α`. -/
def rocCurve (μ₀ μ₁ : Measure ℝ) (α : ℝ) : ℝ :=
  μ₁.real (Ioi (rocThreshold μ₀ α)) + rocRandomization μ₀ α * μ₁.real {rocThreshold μ₀ α}

/-- The signal `a (cos θ u + sin θ v)` of amplitude `a` and phase `θ` on the quadrature pair
`u`, `v`. -/
def quadratureSignal (u v : EuclideanSpace ℝ ι) (a θ : ℝ) : EuclideanSpace ℝ ι :=
  a • (cos θ • u + sin θ • v)

/-- The envelope `√(⟪u, x⟫² + ⟪v, x⟫²)` of the two quadrature matched filters. -/
def envelope (u v x : EuclideanSpace ℝ ι) : ℝ :=
  √(⟪u, x⟫ ^ 2 + ⟪v, x⟫ ^ 2)

/-- The law of the observation when the phase is uniform on `(-π, π]` and the noise is white: the
mixture of `N(a (cos θ u + sin θ v), I)` over `θ`. -/
def randomPhaseLaw (u v : EuclideanSpace ℝ ι) (a : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  (TauCeti.Probability.uniformMeasure (-π) π).bind
    fun θ ↦ multivariateGaussian (quadratureSignal u v a θ) 1

end SignalDetection
