module

public import Cui.Triple.LocalGram
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Analysis.Complex.Basic

/-!
# Local Gram formulas on a row cut

The parent projection need only commute with the cut. It may be a proper
projection. We complete the compressed child family on its common kernel,
then remove the added summand before taking traces.
-/

@[expose] public section

namespace TriplePriority

open Matrix Finset
open scoped ComplexOrder

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {p : ℕ}

def cutP (S : Finset X) : Matrix X X ℂ :=
  Matrix.diagonal fun x ↦ if x ∈ S then 1 else 0

def cutGram (S : Finset X) (Q : Matrix X X ℂ) : Matrix X X ℂ :=
  cutP S * Q * cutP S

omit [Fintype X] in
@[simp] theorem cutP_star (S : Finset X) : (cutP S)ᴴ = cutP S := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [cutP, Matrix.conjTranspose_apply]
  · simp [cutP, Matrix.conjTranspose_apply, h, Ne.symm h]

@[simp] theorem cutP_mul (S : Finset X) (Q : Matrix X X ℂ) (x y : X) :
    (cutP S * Q) x y = if x ∈ S then Q x y else 0 := by
  simp [cutP, diagonal_mul, ite_mul]

@[simp] theorem mul_cutP (S : Finset X) (Q : Matrix X X ℂ) (x y : X) :
    (Q * cutP S) x y = if y ∈ S then Q x y else 0 := by
  simp [cutP, mul_diagonal, mul_ite]

@[simp] theorem cutP_idem (S : Finset X) : cutP S * cutP S = cutP S := by
  ext x y
  rw [cutP_mul]
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx]
  · simp [cutP, Matrix.diagonal_apply, hx]

theorem cutGram_apply (S : Finset X) (Q : Matrix X X ℂ) (x y : X) :
    cutGram S Q x y = if x ∈ S ∧ y ∈ S then Q x y else 0 := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [cutGram, hx, hy]

theorem cutGram_trace_eq (S : Finset X) (Q : Matrix X X ℂ) :
    (cutGram S Q).trace = ∑ x ∈ S, Q x x := by
  simp only [Matrix.trace, Matrix.diag_apply, cutGram_apply, and_self]
  rw [← Finset.sum_filter]
  simp

/-- The defect at two rows inside the cut is exactly the sum over
intermediate indices outside the cut. -/
theorem cutGram_defect_entry (S : Finset X) (Q : Matrix X X ℂ) (hid : Q * Q = Q)
    (x y : X) :
    (cutGram S Q - cutGram S Q * cutGram S Q) x y =
      if x ∈ S ∧ y ∈ S then ∑ z : X, if z ∈ S then 0 else Q x z * Q z y else 0 := by
  rw [Matrix.sub_apply, Matrix.mul_apply, cutGram_apply]
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · rw [ite_eq_left ⟨hx, hy⟩, ite_eq_left ⟨hx, hy⟩]
      have he : Q x y = ∑ z, Q x z * Q z y := by rw [← Matrix.mul_apply, hid]
      rw [he, ← sum_sub_distrib]
      apply sum_congr rfl
      intro z _
      by_cases hz : z ∈ S <;> simp [cutGram_apply,hx,hy,hz]
    · simp [cutGram_apply,hy]
  · simp [cutGram_apply,hx]

theorem cutGram_idem (S : Finset X) (Q : Matrix X X ℂ) (hid : Q * Q = Q)
    (hz : ∀ x ∈ S, ∀ z ∉ S, Q x z = 0) : cutGram S Q * cutGram S Q = cutGram S Q := by
  symm
  apply sub_eq_zero.mp
  ext x y
  rw [cutGram_defect_entry S Q hid, Matrix.zero_apply]
  split
  · rename_i h
    apply sum_eq_zero
    intro z _
    by_cases he : z ∈ S
    · rw [ite_eq_left he]
    · rw [ite_eq_right he,hz x h.1 z he,zero_mul]
  · rfl

theorem cutGram_trace_nat (S : Finset X) (Q : Matrix X X ℂ) (hid : Q * Q = Q)
    (hz : ∀ x ∈ S, ∀ z ∉ S, Q x z = 0) :
    ∃ k : ℕ, (cutGram S Q).trace = (k : ℂ) :=
  LocalGram.trace_of_idempotent _ (cutGram_idem S Q hid hz)

theorem cutGram_dvd (S : Finset X) (Q : Matrix X X ℂ) (hid : Q * Q = Q)
    (hz : ∀ x ∈ S, ∀ z ∉ S, Q x z = 0)
    (m h : ℕ) (hflat : (cutGram S Q).trace * (m : ℂ) = (S.card : ℂ) * h) :
    m ∣ S.card * h := by
  obtain ⟨k,hk⟩ := cutGram_trace_nat S Q hid hz
  rw [hk, mul_comm (k : ℂ)] at hflat
  exact ⟨k,by exact_mod_cast hflat.symm⟩

/-- Identical products on all off-cut entries imply common defect. -/
theorem cutGram_common_defect (S : Finset X) (Q : Fin p → Matrix X X ℂ)
    (hid : ∀ i, Q i * Q i = Q i)
    (hcross : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∉ S, ∀ i j,
      Q i x z * Q i z y = Q j x z * Q j z y)
    (i j : Fin p) :
    cutGram S (Q i) - cutGram S (Q i) * cutGram S (Q i) =
      cutGram S (Q j) - cutGram S (Q j) * cutGram S (Q j) := by
  ext x y
  rw [cutGram_defect_entry S _ (hid i), cutGram_defect_entry S _ (hid j)]
  by_cases h : x ∈ S ∧ y ∈ S
  · rw [ite_eq_left h, ite_eq_left h]
    apply sum_congr rfl
    intro z _
    by_cases hz : z ∈ S
    · rw [ite_eq_left hz,ite_eq_left hz]
    · rw [ite_eq_right hz,ite_eq_right hz,hcross x h.1 y h.2 z hz i j]
  · rw [ite_eq_right h,ite_eq_right h]


/-- Extension of the common-defect lemma to a family whose sum acts as
identity on each member. Add the complementary projection to one child. -/
theorem gram_on_support (hp : 2 < p) (A : Fin p → Matrix X X ℂ)
    (hg : ∀ i, ∃ B : Matrix X X ℂ, A i = Bᴴ * B)
    (hs : ∀ i, (∑ j, A j) * A i = A i)
    (hd : ∀ i j, A i - A i * A i = A j - A j * A j)
    (i : Fin p) :
    (A i - (p : ℂ)⁻¹ • 1) * (A i - A i * A i) = 0 := by
  let T := ∑ j, A j
  let C := 1 - T
  have ht : T * T = T := by
    calc
      _ = ∑ j, T * A j := Matrix.mul_sum _ _ _
      _ = T := sum_congr rfl (fun j _ => hs j)
  have ha (j) : (A j)ᴴ = A j := by
    obtain ⟨B,hb⟩ := hg j
    rw [hb, conjTranspose_mul, conjTranspose_conjTranspose]
  have hc : Cᴴ = C := by
    unfold C T
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_sum]
    exact congrArg (fun x : Matrix X X ℂ => 1 - x) (sum_congr rfl (fun j _ => ha j))
  have hc2 : C * C = C := by
    unfold C
    rw [sub_mul, one_mul, mul_sub, mul_one, ht, sub_self, sub_zero]
  have hca (j) : C * A j = 0 := by
    unfold C T
    rw [sub_mul, one_mul, hs, sub_self]
  have hac (j) : A j * C = 0 := by
    have h := congrArg Matrix.conjTranspose (hca j)
    rwa [conjTranspose_mul, ha, hc, conjTranspose_zero] at h
  let B (j : Fin p) := A j + if j = i then C else 0
  have hsum : ∑ j, B j = 1 := by
    unfold B
    rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)]
    change T + (1-T) = _
    exact add_sub_cancel _ _
  have hgram (j) : ∃ M : Matrix (X ⊕ X) X ℂ, B j = Mᴴ * M := by
    obtain ⟨N,hn⟩ := hg j
    refine ⟨Matrix.fromRows N (if j = i then C else 0), ?_⟩
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, ← hn]
    by_cases h : j = i
    · simp only [B, ite_eq_left h, hc, hc2]
    · simp [B,h]
  have he (j) : B j - B j * B j = A j - A j * A j := by
    by_cases h : j = i
    · simp only [B, ite_eq_left h, add_mul, mul_add, hac, hca, hc2, add_zero, zero_add,
        add_sub_add_right_eq_sub]
    · simp [B,h]
  have hdef (j k) : B j - B j * B j = B k - B k * B k := by
    rw [he, he, hd j k]
  have h := LocalGram.common_defect hp B hgram hsum hdef i
  rw [he] at h
  have hz : C * (A i - A i * A i) = 0 := by
    rw [mul_sub, ← mul_assoc, hca, zero_mul, sub_zero]
  have hb : B i - (p : ℂ)⁻¹ • 1 = (A i - (p : ℂ)⁻¹ • 1) + C := by
    simp only [B, ite_true]
    abel
  rwa [hb,add_mul,hz,add_zero] at h

/-- The cut of the parent projection acts identically on the compressed
children because the parent commutes with the cut. -/
theorem cutGram_sum_mul (S : Finset X) (Q : Fin p → Matrix X X ℂ)
    (hid : ∀ i, Q i * Q i = Q i)
    (horth : ∀ i j, i ≠ j → Q i * Q j = 0)
    (hcomm : cutP S * (∑ i, Q i) = (∑ i, Q i) * cutP S) (i : Fin p) :
    (∑ j, cutGram S (Q j)) * cutGram S (Q i) = cutGram S (Q i) := by
  have hq : (∑ j, Q j) * Q i = Q i := by
    rw [Matrix.sum_mul, sum_eq_single i, hid]
    · exact fun j _ h => horth j i h
    · simp
  have hfix : cutP S * (∑ j, Q j) * cutP S = cutP S * (∑ j, Q j) := by
    rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, cutP_idem]
  unfold cutGram
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hfix, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hfix, Matrix.mul_assoc (cutP S), hq]

/-- Scalar action of the child compression on its defect. -/
theorem cutGram_polynomial (hp : 2 < p) (S : Finset X) (Q : Fin p → Matrix X X ℂ)
    (hstar : ∀ i, (Q i)ᴴ = Q i) (hid : ∀ i, Q i * Q i = Q i)
    (horth : ∀ i j, i ≠ j → Q i * Q j = 0)
    (hcomm : cutP S * (∑ i, Q i) = (∑ i, Q i) * cutP S)
    (hcross : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∉ S, ∀ i j,
      Q i x z * Q i z y = Q j x z * Q j z y) (i : Fin p) :
    (cutGram S (Q i) - (p : ℂ)⁻¹ • 1) *
      (cutGram S (Q i) - cutGram S (Q i) * cutGram S (Q i)) = 0 := by
  refine gram_on_support hp (fun j => cutGram S (Q j)) ?_
    (cutGram_sum_mul S Q hid horth hcomm) (cutGram_common_defect S Q hid hcross) i
  intro j
  refine ⟨Q j * cutP S, ?_⟩
  change cutP S * Q j * cutP S = _
  rw [conjTranspose_mul, cutP_star, hstar, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Q j), hid]

/-- The compressed children have the same fractional trace contribution. -/
theorem cutGram_trace (hp : 2 < p) (S : Finset X) (Q : Fin p → Matrix X X ℂ)
    (hstar : ∀ i, (Q i)ᴴ = Q i) (hid : ∀ i, Q i * Q i = Q i)
    (horth : ∀ i j, i ≠ j → Q i * Q j = 0)
    (hcomm : cutP S * (∑ i, Q i) = (∑ i, Q i) * cutP S)
    (hcross : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∉ S, ∀ i j,
      Q i x z * Q i z y = Q j x z * Q j z y) :
    ∃ R : ℕ, ∀ i, ∃ k : ℕ, (cutGram S (Q i)).trace = (k : ℂ) + (R : ℂ) / p := by
  let A := fun i => cutGram S (Q i)
  let a : Fin p := ⟨0,by omega⟩
  let D := A a - A a * A a
  have hd (i) : D = A i - A i * A i := cutGram_common_defect S Q hid hcross a i
  have ha (i) : (A i - (p : ℂ)⁻¹ • 1) * D = 0 := by
    rw [hd i]
    exact cutGram_polynomial hp S Q hstar hid horth hcomm hcross i
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have h1 : (p : ℂ) ≠ 1 := by exact_mod_cast (show p ≠ 1 by omega)
  have hc : (p : ℂ)⁻¹ - (p : ℂ)⁻¹ * (p : ℂ)⁻¹ ≠ 0 := by
    rw [← mul_one_sub]
    exact mul_ne_zero (inv_ne_zero hn) (sub_ne_zero.mpr (Ne.symm (inv_ne_one.mpr h1)))
  obtain ⟨R,hR⟩ := LocalGram.traces_from_defect A D (p : ℂ)⁻¹ hc hd ha a
  refine ⟨R, fun i => ?_⟩
  obtain ⟨k,hk⟩ := hR i
  refine ⟨k, ?_⟩
  change (A i).trace = _
  rw [hk, div_eq_mul_inv, mul_comm]

theorem cutGram_reflected_dvd (hp : 2 < p) (S : Finset X) (Q : Fin p → Matrix X X ℂ)
    (hstar : ∀ i, (Q i)ᴴ = Q i) (hid : ∀ i, Q i * Q i = Q i)
    (horth : ∀ i j, i ≠ j → Q i * Q j = 0)
    (hcomm : cutP S * (∑ i, Q i) = (∑ i, Q i) * cutP S)
    (hcross : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∉ S, ∀ i j,
      Q i x z * Q i z y = Q j x z * Q j z y)
    (i : Fin p) (m h : ℕ)
    (hflat : (cutGram S (Q i)).trace * (m : ℂ) = (S.card : ℂ) * h) :
    m ∣ p * S.card * h := by
  obtain ⟨R,hR⟩ := cutGram_trace hp S Q hstar hid horth hcomm hcross
  obtain ⟨k,hk⟩ := hR i
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  refine ⟨p*k + R, ?_⟩
  have he : (p : ℂ) * S.card * h = (m : ℂ) * ((p : ℂ) * k + R) := by
    rw [mul_assoc, ← hflat, ← mul_assoc, hk, mul_add, mul_div_cancel₀ _ hn, mul_comm]
  exact_mod_cast he

end

end TriplePriority
