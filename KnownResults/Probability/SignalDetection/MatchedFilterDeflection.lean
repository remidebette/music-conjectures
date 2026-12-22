module

public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The matched filter maximizes the deflection

**`SignalDetection.sq_inner_le_deflection_sq_mul`** (target 1.3 of the Tau Ceti roadmap 3425,
`notes/known/roadmap-3425/`). For a positive definite covariance `S`, a signal `s` and any
linear statistic `x ↦ ⟪q, x⟫`, `⟪q, s⟫² ≤ ⟪s, S⁻¹ s⟫ ⟪q, S q⟫`: the squared mean shift of the
statistic, divided by its variance `⟪q, S q⟫` under the noise, is at most the squared deflection
`⟪s, S⁻¹ s⟫` of the matched filter `q = S⁻¹ s`. For `s ≠ 0` equality holds exactly at the
multiples of `S⁻¹ s`.

The inequality is Cauchy–Schwarz for the inner product `⟪x, S y⟫`, written at `q` and `S⁻¹ s`
(Mathlib has it as `Matrix.PosDef.star_dotProduct_mulVec_mul_le`, without the equality case). The
proof here, ours, also gives the equality case: with `w = S⁻¹ s` and `c = ⟪q, S w⟫ / ⟪w, S w⟫`,
the defect `⟪w, S w⟫ ⟪q, S q⟫ - ⟪q, S w⟫²` is `⟪w, S w⟫ ⟪e, S e⟫` for `e = q - c w`.

## Source

R. Vio and P. Andreani, arXiv 2107.09378v1, https://arxiv.org/abs/2107.09378, §4 pp. 2–3,
eq. (24): the matched filter maximizes the signal-to-noise ratio, which for a known mean shift is
the deflection. They obtain it by a constrained minimization; the proof here, by the Cauchy–Schwarz
inequality for the inner product `⟪S⁻¹ ·, ·⟫`, is ours. The statement is the roadmap's
(Brett Koonce, Apache-2.0).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace SignalDetection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Target 1.3 of roadmap 3425.** The matched filter maximizes the deflection among linear
statistics: `⟪q, s⟫² ≤ ⟪s, S⁻¹ s⟫ ⟪q, S q⟫`, with equality for `s ≠ 0` exactly at the multiples
of `S⁻¹ s`. -/
theorem sq_inner_le_deflection_sq_mul {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (s q : EuclideanSpace ℝ ι) :
    ⟪q, s⟫ ^ 2 ≤ ⟪s, S⁻¹.toEuclideanLin s⟫ * ⟪q, S.toEuclideanLin q⟫ ∧
      (s ≠ 0 → (⟪q, s⟫ ^ 2 = ⟪s, S⁻¹.toEuclideanLin s⟫ * ⟪q, S.toEuclideanLin q⟫ ↔
        ∃ c : ℝ, q = c • S⁻¹.toEuclideanLin s)) := by
  set T := S.toEuclideanLin
  set w := S⁻¹.toEuclideanLin s
  -- `T` is symmetric, positive, and inverts `S⁻¹`
  have hsymm : ∀ x y, ⟪x, T y⟫ = ⟪T x, y⟫ := fun x y =>
    ((Matrix.isSymmetric_toEuclideanLin_iff).2 hS.isHermitian x y).symm
  have hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫ := by
    intro x hx
    have h := hS.dotProduct_mulVec_pos (x := WithLp.ofLp x) (by simpa using hx)
    simp only [T, Matrix.toEuclideanLin, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.ofLp_toLpLin] at h ⊢
    rwa [dotProduct_comm]
  have hnn : ∀ x, 0 ≤ ⟪x, T x⟫ := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact (hpos x hx).le
  have hTw : T w = s := by
    simp only [T, w, Matrix.toEuclideanLin]
    ext i
    simp [Matrix.ofLp_toLpLin, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S).1 hS.isUnit)]
  have hqs : ⟪q, s⟫ = ⟪q, T w⟫ := by rw [hTw]
  have hss : ⟪s, w⟫ = ⟪w, T w⟫ := by rw [← hTw, ← hsymm, real_inner_comm]
  rw [hqs, hss]
  -- the defect is `⟪w, T w⟫ ⟪e, T e⟫`
  have hwq : ⟪w, T q⟫ = ⟪q, T w⟫ := by rw [hsymm, real_inner_comm]
  have defect : ∀ c : ℝ, ⟪q - c • w, T (q - c • w)⟫ =
      ⟪q, T q⟫ - 2 * c * ⟪q, T w⟫ + c ^ 2 * ⟪w, T w⟫ := fun c => by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hwq]
    ring
  rcases eq_or_ne w 0 with hw | hw
  · have hs0 : s = 0 := by rw [← hTw, hw, map_zero]
    refine ⟨by simp [hw], fun h => absurd hs0 h⟩
  have hβ := hpos w hw
  set c := ⟪q, T w⟫ / ⟪w, T w⟫
  have key : ⟪w, T w⟫ * ⟪q, T q⟫ - ⟪q, T w⟫ ^ 2 =
      ⟪w, T w⟫ * ⟪q - c • w, T (q - c • w)⟫ := by
    rw [defect]; simp only [c]; field_simp; ring
  refine ⟨?_, fun _ => ⟨fun h => ⟨c, ?_⟩, ?_⟩⟩
  · nlinarith [hnn (q - c • w), mul_nonneg hβ.le (hnn (q - c • w))]
  · by_contra hne
    have := hpos _ (sub_ne_zero.2 hne)
    have : 0 < ⟪w, T w⟫ * ⟪q - c • w, T (q - c • w)⟫ := mul_pos hβ this
    linarith
  · rintro ⟨c', rfl⟩
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring

end SignalDetection
