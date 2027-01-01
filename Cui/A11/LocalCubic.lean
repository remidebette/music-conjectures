module

public import Cui.A11.Cubic

/-!
# Complementary blocks and twisting

All matrices are extended by zero on the full ambient index sets. The
hypotheses are localized orthogonality statements with the original phases
retained. The statement applies to any field, including characteristic two.
-/

@[expose] public section

namespace A11.Cubic

open Matrix Classical

variable {I J K : Type*} [Field K]

noncomputable def cut (U : Set I) (V : Set J) (D : Matrix I J K) : Matrix I J K :=
  Matrix.of fun i j => if i ∈ U ∧ j ∈ V then D i j else 0

theorem twistCut (U P : Set I) (V R : Set J) (z : K) (D : Matrix I J K) :
    twist (U ∩ P) (V ∩ R) z (cut U V D) = cut U V (twist P R z D) := by
  ext i j
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ V <;> simp [cut, twist, hi, hj]

noncomputable def pairing [Fintype J] (D : Matrix I J K) (E : Matrix J I K)
    (V : Set J) (x w : I) : K :=
  ∑ j, if j ∈ V then D x j * E j w else 0

section OneSide

variable [Fintype J] {D : Matrix I J K} {E : Matrix J I K}

theorem pairingUniv (x w : I) : pairing D E Set.univ x w = (D * E) x w := by
  simp [pairing, Matrix.mul_apply]

/-- The sole additional sum needed for this twist is on the intersection
of both tested prefixes, and only when the two rows straddle P. -/
theorem pairingTwist {P : Set I} {V R : Set J} {x w : I} {a b : K}
    (ab : a * b = 1)
    (cross : ¬ (x ∈ P ↔ w ∈ P) → pairing D E (V ∩ R) x w = 0) :
    pairing (twist P R a D) (twist R P b E) V x w = pairing D E V x w := by
  let r := (if x ∈ P then a else 1) * (if w ∈ P then b else 1)
  have e : pairing (twist P R a D) (twist R P b E) V x w - pairing D E V x w =
      (r - 1) * pairing D E (V ∩ R) x w := by
    unfold pairing
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ V
    · by_cases hr : j ∈ R
      · have f : twist P R a D x j = (if x ∈ P then a else 1) * D x j := by
          by_cases hx : x ∈ P <;> simp [twist, hx, hr]
        have g : twist R P b E j w = (if w ∈ P then b else 1) * E j w := by
          by_cases hw : w ∈ P <;> simp [twist, hw, hr]
        simp only [hj, hr, Set.mem_inter_iff, and_self, ite_true, f, g]
        rw [mul_mul_mul_comm, sub_mul, one_mul]
      simp [twist, hr]
    simp [hj]
  apply sub_eq_zero.mp
  rw [e]
  by_cases same : x ∈ P ↔ w ∈ P
  · have hr : r = 1 := by
      by_cases hx : x ∈ P
      · simp [r, hx, same.mp hx, ab]
      simp [r, hx, show w ∉ P from fun hw => hx (same.mpr hw)]
    rw [hr, sub_self, zero_mul]
  rw [cross same, mul_zero]

private theorem cutPair (U : Set I) (V : Set J) (x w : I) :
    (cut U V D * cut V U E) x w =
      if x ∈ U ∧ w ∈ U then pairing D E V x w else 0 := by
  by_cases hx : x ∈ U <;> by_cases hw : w ∈ U <;>
    simp [cut, Matrix.mul_apply, pairing, hx, hw, ite_mul, mul_ite]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ V <;> simp [hj]

private theorem fullPair (V : Set J) (x w : I) :
    (cut Set.univ V D * E) x w = pairing D E V x w := by
  simp [cut, Matrix.mul_apply, pairing, ite_mul]

end OneSide

variable [Fintype I] [Fintype J] [DecidableEq J]
  {D : Matrix I J K} {E : Matrix J I K} {m : K}
  {U P : Set I} {V R : Set J}

/-- Orthogonality of columns and cancellation across U on the V block
give the cubic equation on the complementary block. -/
theorem blockCubic (cols : E * D = m • (1 : Matrix J J K))
    (outside : ∀ x ∈ U, ∀ w ∉ U, pairing D E V x w = 0) :
    cut U V D * cut V U E * cut U V D = m • cut U V D := by
  ext x y
  by_cases hx : x ∈ U
  · by_cases hy : y ∈ V
    · have e : (cut U V D * cut V U E * cut U V D) x y =
          (cut Set.univ V D * E * D) x y := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro w _
        rw [cutPair, fullPair]
        by_cases hw : w ∈ U
        · simp [cut, hx, hy, hw]
        simp [hw, outside x hx w hw]
      rw [e, Matrix.mul_assoc, cols, Matrix.mul_smul, Matrix.mul_one]
      simp [cut, hx, hy]
    simp [cut, Matrix.mul_apply, hy]
  simp [cut, Matrix.mul_apply, hx]

/-- The two extra cross-prefix hypotheses suffice to retain the cubic
equation after a twist in the other coordinate. -/
theorem twistedCubic {z : K} (hz : z ≠ 0)
    (cols : E * D = m • (1 : Matrix J J K))
    (outside : ∀ x ∈ U, ∀ w ∉ U, pairing D E V x w = 0)
    (onP : ∀ y j, ¬ (y ∈ R ↔ j ∈ R) → pairing E D P y j = 0)
    (both : ∀ x ∈ U, ∀ w ∉ U, ¬ (x ∈ P ↔ w ∈ P) → pairing D E (V ∩ R) x w = 0) :
    cut U V (twist P R z D) * cut V U (twist R P z⁻¹ E) * cut U V (twist P R z D) =
      m • cut U V (twist P R z D) := by
  apply blockCubic
  · rw [← cols]
    ext y j
    rw [← pairingUniv, ← pairingUniv (D := E) (E := D)]
    apply pairingTwist (inv_mul_cancel₀ hz)
    simpa using onP y j
  intro x hx w hw
  rw [pairingTwist (mul_inv_cancel₀ hz) (both x hx w hw), outside x hx w hw]

/-- Conditional same-axis exclusion from orthogonality on the indicated
prefix classes, with no assumptions of a cubic identity. -/
theorem localizedExclusion {z : K} {f : I → K} {g : J → K} {x : I} {y : J}
    (hz : z ≠ 0) (hz1 : z ≠ 1)
    (cols : E * D = m • (1 : Matrix J J K))
    (outside : ∀ i ∈ U, ∀ w ∉ U, pairing D E V i w = 0)
    (onP : ∀ j l, ¬ (j ∈ R ↔ l ∈ R) → pairing E D P j l = 0)
    (both : ∀ i ∈ U, ∀ w ∉ U, ¬ (i ∈ P ↔ w ∈ P) → pairing D E (V ∩ R) i w = 0)
    (rankOne : ∀ i ∈ U ∩ P, ∀ j ∈ V ∩ R, E j i = g j * f i)
    (hx : x ∉ U ∩ P) (hy : y ∉ V ∩ R) :
    (cut U V D *ᵥ (V ∩ R).indicator g) x = 0 ∨
      ((U ∩ P).indicator f ᵥ* cut U V D) y = 0 := by
  apply sameAxis hz1 (blockCubic cols outside) _ _ hx hy
  · rw [twistCut, twistCut]
    exact twistedCubic hz cols outside onP both
  intro i hi j hj
  simp [cut, hi.1, hj.1, rankOne i hi j hj]

end A11.Cubic
