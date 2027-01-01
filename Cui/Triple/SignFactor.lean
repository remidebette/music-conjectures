module

public import Cui.Triple.OffBlock

/-! At one cut replace the Fourier phases by the sign matrix J−2I.
This uses only a single matrix per digit. -/

@[expose] public section

namespace TriplePriority
open Matrix Finset
open scoped ComplexOrder

noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {p : ℕ}

def cutSign (i j : Fin p) : ℂ := if i=j then -1 else 1

theorem cutSign_star (i j : Fin p) : star (cutSign i j) = cutSign i j := by
  unfold cutSign
  split <;> simp

theorem cutSign_norm (i j : Fin p) : cutSign i j * cutSign i j = 1 := by
  unfold cutSign
  split <;> simp

theorem cutSign_dot (i k : Fin p) (h : i ≠ k) :
    ∑ j, cutSign i j * cutSign k j = (p:ℂ) - 4 := by
  have hj (j) : cutSign i j * cutSign k j =
      1 - (if j=i then 2 else 0) - (if j=k then 2 else 0) := by
    by_cases hi : i=j
    · subst j
      simp [cutSign,h,h.symm]
      norm_num
    by_cases hk : k=j
    · subst j
      simp [cutSign,h,h.symm]
      norm_num
    simp [cutSign,hi,hk,Ne.symm hi,Ne.symm hk]
  simp only [hj,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,sum_ite_eq',mem_univ,ite_true]
  ring

/-- Projections on the row space obtained by transporting the column
digit classes. The off-block law records the phases before replacement. -/
structure DigitSystem (X : Type*) [Fintype X] [DecidableEq X] (p : ℕ) [NeZero p] where
  f : X → Fin p
  Q : Fin p → Matrix X X ℂ
  θ : Fin p → Fin p → ℂ
  unit : ∀ i j, star (θ i j) * θ i j = 1
  herm : ∀ j, (Q j)ᴴ = Q j
  mul : ∀ i j, Q i * Q j = if i=j then Q i else 0
  total : ∑ j, Q j = 1
  phase : ∀ x y, f x ≠ f y → ∀ j, Q j x y = θ (f x) j * star (θ (f y) j) * Q 0 x y

variable [NeZero p]

def signScale (d : DigitSystem X p) (i j : Fin p) : ℂ :=
  cutSign i j * star (d.θ i j)

def signDiag (d : DigitSystem X p) (j : Fin p) : Matrix X X ℂ :=
  diagonal fun x ↦ signScale d (d.f x) j

def signFactor (d : DigitSystem X p) : Matrix X X ℂ :=
  ∑ j, signDiag d j * d.Q j

theorem signFactor_eq (d : DigitSystem X p) :
    signFactor d * (signFactor d)ᴴ =
      ∑ j, signDiag d j * d.Q j * (signDiag d j)ᴴ := by
  unfold signFactor
  rw [conjTranspose_sum,Matrix.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_sum, sum_eq_single i]
  · rw [conjTranspose_mul,d.herm, ← Matrix.mul_assoc,Matrix.mul_assoc (signDiag d i),d.mul,
      ite_eq_left rfl]
  · intro j _ hji
    rw [conjTranspose_mul,d.herm, ← Matrix.mul_assoc,Matrix.mul_assoc (signDiag d i),d.mul,
      ite_eq_right hji.symm, Matrix.mul_zero, Matrix.zero_mul]
  · simp

theorem cross_products (d : DigitSystem X p) (x y z : X) (hx : d.f x ≠ d.f z)
    (hy : d.f x = d.f y) (i : Fin p) :
    d.Q i x z * d.Q i z y = d.Q 0 x z * d.Q 0 z y := by
  rw [d.phase x z hx, d.phase z y (by rw [← hy];exact hx.symm), ← hy]
  calc
    _ = (star (d.θ (d.f x) i) * d.θ (d.f x) i) *
        (star (d.θ (d.f z) i) * d.θ (d.f z) i) * (d.Q 0 x z * d.Q 0 z y) := by ring
    _ = _ := by rw [d.unit,d.unit,one_mul,one_mul]

theorem signFactor_term (d : DigitSystem X p) (i : Fin p) (x y : X) :
    (signDiag d i * d.Q i * (signDiag d i)ᴴ) x y =
      if d.f x = d.f y then d.Q i x y else
        cutSign (d.f x) i * cutSign (d.f y) i * d.Q 0 x y := by
  unfold signDiag
  rw [diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [signScale,Pi.star_apply,star_mul,cutSign_star,star_star]
  split
  next h =>
    rw [← h]
    calc
      _ = (star (d.θ (d.f x) i) * d.θ (d.f x) i) *
          (cutSign (d.f x) i * cutSign (d.f x) i) * d.Q i x y := by ring
      _ = _ := by rw [d.unit, cutSign_norm, one_mul,one_mul]
  next h =>
    rw [d.phase x y h]
    calc
      _ = (star (d.θ (d.f x) i) * d.θ (d.f x) i) *
          (star (d.θ (d.f y) i) * d.θ (d.f y) i) *
          (cutSign (d.f x) i * cutSign (d.f y) i * d.Q 0 x y) := by ring
      _ = _ := by rw [d.unit,d.unit,one_mul,one_mul]

theorem signFactor_gram (d : DigitSystem X p) :
    signFactor d * (signFactor d)ᴴ = 1 + ((p:ℂ)-4) • offBlock d.f (d.Q 0) := by
  rw [signFactor_eq]
  ext x y
  rw [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, offBlock_apply]
  by_cases h : d.f x = d.f y
  · simp only [signFactor_term,h,ite_true,mul_zero,add_zero]
    rw [← Matrix.sum_apply,d.total]
  · have hxy : x ≠ y := fun hx ↦ h (congrArg d.f hx)
    simp only [signFactor_term,ite_eq_right h,← Finset.sum_mul,cutSign_dot _ _ h,Matrix.one_apply,
      ite_eq_right hxy,zero_add]

theorem signFactor_scalar (d : DigitSystem X p) (ho : 2 < p) :
    sameBlock d.f (d.Q 0) * offBlock d.f (d.Q 0) = (p:ℂ)⁻¹ • offBlock d.f (d.Q 0) := by
  have hi (i) : d.Q i*d.Q i = d.Q i := (d.mul i i).trans (ite_eq_left rfl)
  have horth (i j) (h : i≠j) : d.Q i*d.Q j = 0 := (d.mul i j).trans (ite_eq_right h)
  refine sameBlock_offBlock d.f (d.Q 0) (d.herm 0) (hi 0) _ ?_
  intro k
  refine cutGram_polynomial ho (labelCut d.f k) d.Q d.herm hi horth
    (by rw [d.total, Matrix.mul_one,Matrix.one_mul]) ?_ 0
  intro x hx y hy z hz i j
  simp only [labelCut_mem] at hx hy hz
  have hz' : d.f x ≠ d.f z := by rw [hx];exact Ne.symm hz
  rw [cross_products d x y z hz' (hx.trans hy.symm) i,
    cross_products d x y z hz' (hx.trans hy.symm) j]

end
end TriplePriority
