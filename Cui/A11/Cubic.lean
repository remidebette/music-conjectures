module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Field.Basic

/-!
# Same-axis exclusion from two cubic identities

At an exterior row and exterior column, the two outside factors in the
cubic product are unchanged. Only the inverse phase in the middle changes.
Comparison of two values therefore suffices even in characteristic two.
The dual matrix need not be defined by a field involution.
-/

@[expose] public section

namespace A11.Cubic

open Matrix Classical

variable {I J K : Type*} [Field K]

/-- Multiply precisely one rectangle by a scalar. -/
noncomputable def twist (U : Set I) (V : Set J) (z : K) (D : Matrix I J K) :
    Matrix I J K :=
  Matrix.of fun i j => if i ∈ U ∧ j ∈ V then z * D i j else D i j

theorem twistDifference {U : Set I} {V : Set J} {E : Matrix J I K}
    {f : I → K} {g : J → K} (z : K)
    (rankOne : ∀ i ∈ U, ∀ j ∈ V, E j i = g j * f i) :
    twist V U z E - E = (z - 1) • vecMulVec (V.indicator g) (U.indicator f) := by
  ext j i
  by_cases hj : j ∈ V
  · by_cases hi : i ∈ U
    · simp [twist, Matrix.vecMulVec_apply, hj, hi, rankOne i hi j hj, sub_mul]
    simp [twist, Matrix.vecMulVec_apply, hj, hi]
  simp [twist, Matrix.vecMulVec_apply, hj]

variable [Fintype I] [Fintype J]

/-- The exterior coefficient vanishes as soon as both products satisfy
the same cubic equation. No infinitude assumption or interpolation is needed. -/
theorem exterior {D D' : Matrix I J K} {E E' : Matrix J I K}
    {m : K} {x : I} {y : J}
    (base : D * E * D = m • D)
    (changed : D' * E' * D' = m • D')
    (rowFixed : ∀ j, D' x j = D x j) (colFixed : ∀ i, D' i y = D i y) :
    (D * (E' - E) * D) x y = 0 := by
  have e : (D' * E' * D') x y = (D * E' * D) x y := by
    simp only [Matrix.mul_apply, rowFixed, colFixed]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, ← e, changed, base,
    Matrix.smul_apply, Matrix.smul_apply, rowFixed, sub_self]

/-- A simultaneous pair of nonzero same-axis witnesses for this
representative is impossible. Synchronizing primitive substitutions
across different representatives is a separate step. -/
theorem sameAxis {U : Set I} {V : Set J} {D : Matrix I J K} {E : Matrix J I K}
    {m z : K} {f : I → K} {g : J → K} {x : I} {y : J}
    (hz : z ≠ 1)
    (base : D * E * D = m • D)
    (changed : twist U V z D * twist V U z⁻¹ E * twist U V z D = m • twist U V z D)
    (rankOne : ∀ i ∈ U, ∀ j ∈ V, E j i = g j * f i)
    (hx : x ∉ U) (hy : y ∉ V) :
    (D *ᵥ V.indicator g) x = 0 ∨ (U.indicator f ᵥ* D) y = 0 := by
  have c := exterior base changed (x := x) (y := y)
    (fun j => by simp [twist, hx]) (fun i => by simp [twist, hy])
  rw [twistDifference z⁻¹ rankOne, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply] at c
  have ne : z⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hz)
  exact mul_eq_zero.mp ((mul_eq_zero.mp c).resolve_left ne)

end A11.Cubic
