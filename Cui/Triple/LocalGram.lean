module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.Abel
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.NoncommRing

/-!
# Common defect of local Gram matrices

A family of at least three positive matrices which sum to the identity
and have the same defect A - A² acts by 1/ℓ on the image of that defect.
We use Gram factors and the trace, without a choice of eigenbasis.
-/

@[expose] public section

namespace TriplePriority.LocalGram

open Finset Matrix

variable {F : Type*} [Field F] [StarRing F] [PartialOrder F] [StarOrderedRing F]
    [CharZero F] {n : Type*} [Fintype n] [DecidableEq n] {ℓ : ℕ}

omit [StarRing F] [PartialOrder F] [StarOrderedRing F] [CharZero F] in
/-- The difference anticommutes with the remaining sum. -/
theorem defect_anticommute (A B : Matrix n n F) (h : A - A * A = B - B * B) :
    (1 - A - B) * (A - B) + (A - B) * (1 - A - B) = 0 := by
  calc
    _ = (A - A*A - (B - B*B)) + (A - A*A - (B - B*B)) := by noncomm_ring
    _ = 0 := by rw [h, sub_self, add_zero]

omit [StarRing F] [PartialOrder F] [StarOrderedRing F] [DecidableEq n] in
theorem trace_of_anticommute (C X : Matrix n n F) (h : C * X + X * C = 0) :
    (X * C * X).trace = 0 := by
  have he := congrArg (fun Y : Matrix n n F => (Y * X).trace) h
  change ((C * X + X * C) * X).trace = (0 * X).trace at he
  rw [add_mul, trace_add, Matrix.zero_mul, trace_zero, trace_mul_cycle C X X,
    ← two_mul] at he
  exact (mul_eq_zero.mp he).resolve_left two_ne_zero

variable {m : Type*} [Fintype m]

/-- A third Gram operator kills the difference of any two others.
The statement also applies to compressions with nontrivial kernel. -/
theorem third_kills_difference (A : Fin ℓ → Matrix n n F)
    (hGram : ∀ i, ∃ B : Matrix m n F, A i = Bᴴ * B)
    (hSum : ∑ i, A i = 1)
    (hDef : ∀ i j, A i - A i * A i = A j - A j * A j)
    (i j k : Fin ℓ) (hki : k ≠ i) (hkj : k ≠ j) :
    A k * (A i - A j) = 0 := by
  by_cases hij : i = j
  · rw [hij, sub_self, Matrix.mul_zero]
  let X := A i - A j
  have hHerm (l : Fin ℓ) : (A l)ᴴ = A l := by
    obtain ⟨B,hB⟩ := hGram l
    rw [hB, conjTranspose_mul, conjTranspose_conjTranspose]
  have hx : Xᴴ = X := by simp only [X,conjTranspose_sub,hHerm]
  let s := (univ.erase i).erase j
  have hs : ∑ l ∈ s, A l = 1 - A i - A j := by
    unfold s
    rw [← hSum, ← sum_erase_add _ _ (mem_univ i), add_sub_cancel_right,
      ← sum_erase_add _ _ (mem_erase.mpr ⟨Ne.symm hij,mem_univ j⟩), add_sub_cancel_right]
  have hz : ∑ l ∈ s, (X * A l * X).trace = 0 := by
    rw [← trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, hs]
    exact trace_of_anticommute _ _ (defect_anticommute _ _ (hDef i j))
  have hxy (l : Fin ℓ) (B : Matrix m n F) (hB : A l = Bᴴ * B) :
      X * A l * X = (B * X)ᴴ * (B * X) := by
    rw [hB, conjTranspose_mul, hx]
    simp only [Matrix.mul_assoc]
  have hn (l) (_ : l ∈ s) : 0 ≤ (X * A l * X).trace := by
    obtain ⟨B,hB⟩ := hGram l
    rw [hxy l B hB]
    exact (posSemidef_conjTranspose_mul_self _).trace_nonneg
  have hk : k ∈ s := mem_erase.mpr ⟨hkj, mem_erase.mpr ⟨hki, mem_univ _⟩⟩
  have he := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz k hk
  obtain ⟨B,hB⟩ := hGram k
  rw [hxy k B hB, trace_conjTranspose_mul_self_eq_zero_iff] at he
  change A k * X = 0
  rw [hB, Matrix.mul_assoc, he, Matrix.mul_zero]

/-- The common defect annihilates all pairwise differences. -/
theorem defect_kills_difference (hℓ : 2 < ℓ) (A : Fin ℓ → Matrix n n F)
    (hGram : ∀ i, ∃ B : Matrix m n F, A i = Bᴴ * B)
    (hSum : ∑ i, A i = 1)
    (hDef : ∀ i j, A i - A i * A i = A j - A j * A j)
    (i j : Fin ℓ) :
    (A i - A i * A i) * (A i - A j) = 0 := by
  have hcard : 0 < ((univ.erase i).erase j).card := by
    have h := pred_card_le_card_erase (s := univ.erase i) (a := j)
    simp [card_erase_of_mem] at h
    omega
  obtain ⟨k,hk⟩ := card_pos.mp hcard
  obtain ⟨hkj,hk'⟩ := mem_erase.mp hk
  have hki := (mem_erase.mp hk').1
  have he := third_kills_difference A hGram hSum hDef i j k hki hkj
  rw [hDef i k, sub_mul, Matrix.mul_assoc, he, Matrix.mul_zero, sub_zero]

/-- The scalar-action identity used by the cross-block argument. -/
theorem common_defect (hℓ : 2 < ℓ) (A : Fin ℓ → Matrix n n F)
    (hGram : ∀ i, ∃ B : Matrix m n F, A i = Bᴴ * B)
    (hSum : ∑ i, A i = 1)
    (hDef : ∀ i j, A i - A i * A i = A j - A j * A j)
    (i : Fin ℓ) :
    (A i - (ℓ : F)⁻¹ • 1) * (A i - A i * A i) = 0 := by
  let D := A i - A i * A i
  have hz : ∑ j, D * (A i - A j) = 0 :=
    sum_eq_zero (fun j _ => defect_kills_difference hℓ A hGram hSum hDef i j)
  rw [← Finset.mul_sum, sum_sub_distrib, hSum, sum_const, card_univ, Fintype.card_fin,
    mul_sub, Matrix.mul_one, sub_eq_zero, ← Nat.cast_smul_eq_nsmul F,
    Matrix.mul_smul] at hz
  have hc : D * A i = A i * D := by
    unfold D
    rw [sub_mul, mul_sub, Matrix.mul_assoc]
  have hℓ' : (ℓ : F) ≠ 0 := by exact_mod_cast (show ℓ ≠ 0 by omega)
  change (A i - (ℓ : F)⁻¹ • 1) * D = 0
  rw [sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero, ← hc]
  exact (eq_inv_smul_iff₀ hℓ').mpr hz


/-- Compressions of a resolution by self-adjoint projections have the
required Gram factors. The complementary compression supplies the defect. -/
theorem compressed_common_defect [DecidableEq m]
    (hℓ : 2 < ℓ) (P : Matrix m n F) (Q : Fin ℓ → Matrix m m F)
    (hp : Pᴴ * P = 1) (hq : ∀ j, (Q j)ᴴ = Q j)
    (hid : ∀ j, Q j * Q j = Q j) (hs : ∑ j, Q j = 1)
    (hcross : ∀ i j, Pᴴ * Q i * (1 - P * Pᴴ) * Q i * P =
      Pᴴ * Q j * (1 - P * Pᴴ) * Q j * P) (i : Fin ℓ) :
    let A := Pᴴ * Q i * P
    (A - (ℓ : F)⁻¹ • 1) * (A - A * A) = 0 := by
  let A (j) := Pᴴ * Q j * P
  have hGram (j) : ∃ B : Matrix m n F, A j = Bᴴ * B := by
    refine ⟨Q j * P, ?_⟩
    unfold A
    rw [conjTranspose_mul, hq, Matrix.mul_assoc Pᴴ, Matrix.mul_assoc Pᴴ,
      ← Matrix.mul_assoc (Q j), hid]
  have hsum : ∑ j, A j = 1 := by
    unfold A
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hs, Matrix.mul_one, hp]
  have he (j) : Pᴴ * Q j * (1 - P * Pᴴ) * Q j * P = A j - A j * A j := by
    unfold A
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q j) (Q j) P, hid]
  have hd (j k) : A j - A j * A j = A k - A k * A k := by
    rw [← he j, ← he k, hcross]
  exact common_defect hℓ A hGram hsum hd i


/-- A local Fourier block version. P includes one row child. The R k
can be the projections onto the other row children. Changing the column
child modifies each off-diagonal block by a phase. No rank or nonzero
spectrum condition on the compression is assumed. -/
theorem local_fourier_compression [DecidableEq m] {κ : Type*} [Fintype κ]
    (hℓ : 2 < ℓ) (P : Matrix m n F) (Q : Fin ℓ → Matrix m m F)
    (hp : Pᴴ * P = 1) (hq : ∀ j, (Q j)ᴴ = Q j)
    (hid : ∀ j, Q j * Q j = Q j) (hs : ∑ j, Q j = 1)
    (R : κ → Matrix m m F) (hr : ∑ k, (R k)ᴴ * R k = 1 - P * Pᴴ)
    (hphase : ∀ k i j, ∃ z : F, star z * z = 1 ∧
      R k * Q i * P = z • (R k * Q j * P)) (i : Fin ℓ) :
    let A := Pᴴ * Q i * P
    (A - (ℓ : F)⁻¹ • 1) * (A - A * A) = 0 := by
  have he (k j) : Pᴴ * Q j * ((R k)ᴴ * R k) * Q j * P =
      (R k * Q j * P)ᴴ * (R k * Q j * P) := by
    rw [conjTranspose_mul, conjTranspose_mul, hq]
    simp only [Matrix.mul_assoc]
  refine compressed_common_defect hℓ P Q hp hq hid hs ?_ i
  intro a b
  rw [← hr, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.sum_mul]
  apply sum_congr rfl
  intro k _
  obtain ⟨z,hz,hw⟩ := hphase k a b
  rw [he k a, he k b, hw, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hz, one_smul]


omit [StarRing F] [PartialOrder F] [StarOrderedRing F] [CharZero F] [DecidableEq n] in
theorem trace_of_idempotent (T : Matrix n n F) (ht : T * T = T) :
    ∃ k : ℕ, T.trace = (k : F) := by
  have he : IsIdempotentElem T.mulVecLin := by
    change T.mulVecLin * T.mulVecLin = T.mulVecLin
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, ht]
  rw [← Matrix.trace_mulVecLin_eq]
  exact ⟨_, ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr he).trace⟩

omit [StarRing F] [PartialOrder F] [StarOrderedRing F] [CharZero F] in
/-- Split a compression algebraically into its common and exclusive parts. -/
theorem split_compression (A D : Matrix n n F) (c : F)
    (hc : c - c*c ≠ 0) (hd : D = A - A*A)
    (ha : (A - c • 1) * D = 0) :
    let C := (c-c*c)⁻¹ • D
    C * C = C ∧ (A - c • C) * (A - c • C) = A - c • C := by
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at ha
  have he : D * A = c • D := by
    rw [← ha, hd, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  have hD : D * D = (c-c*c) • D := by
    calc
      _ = (A - A*A) * D := by rw [← hd]
      _ = _ := by
        rw [Matrix.sub_mul, Matrix.mul_assoc, ha, Matrix.mul_smul, ha, smul_smul,
          sub_smul]
  let C := (c-c*c)⁻¹ • D
  have hCC : C * C = C := by
    unfold C
    rw [Matrix.smul_mul, Matrix.mul_smul, hD, inv_smul_smul₀ hc]
  have hCA : C * A = c • C := by
    unfold C
    rw [Matrix.smul_mul, he, smul_comm]
  have hAC : A * C = c • C := by
    unfold C
    rw [Matrix.mul_smul, ha, smul_comm]
  have hEA : (A - c • C) * A = A - c • C := by
    have hd' : (c-c*c) • C = A - A*A := by
      unfold C
      rw [smul_inv_smul₀ hc, hd]
    rw [sub_smul] at hd'
    rw [Matrix.sub_mul, Matrix.smul_mul, hCA, smul_smul]
    have h : A*A = A - (c • C - (c*c) • C) := by rw [hd', sub_sub_cancel]
    rw [h]
    abel
  have hEC : (A - c • C) * C = 0 := by
    rw [Matrix.sub_mul, hAC, Matrix.smul_mul, hCC, sub_self]
  refine ⟨hCC, ?_⟩
  change (A - c • C) * (A - c • C) = _
  rw [Matrix.mul_sub, hEA, Matrix.mul_smul, hEC, smul_zero, sub_zero]

omit [StarRing F] [PartialOrder F] [StarOrderedRing F] [CharZero F] in
/-- A common multiplicity and a family of integral exclusive ranks. -/
theorem traces_from_defect (A : Fin ℓ → Matrix n n F) (D : Matrix n n F) (c : F)
    (hc : c - c*c ≠ 0) (hd : ∀ j, D = A j - A j * A j)
    (ha : ∀ j, (A j - c • 1) * D = 0) (i : Fin ℓ) :
    ∃ R : ℕ, ∀ j, ∃ k : ℕ, (A j).trace = (k : F) + c * (R : F) := by
  let C := (c-c*c)⁻¹ • D
  obtain ⟨R,hR⟩ := trace_of_idempotent C
    (split_compression (A i) D c hc (hd i) (ha i)).1
  refine ⟨R, fun j => ?_⟩
  obtain ⟨k,hk⟩ := trace_of_idempotent (A j - c • C)
    (split_compression (A j) D c hc (hd j) (ha j)).2
  rw [Matrix.trace_sub, Matrix.trace_smul, hR, smul_eq_mul] at hk
  exact ⟨k,sub_eq_iff_eq_add.mp hk⟩

/-- Local trace formula at a fixed row child. -/
theorem common_defect_trace (hℓ : 2 < ℓ) (A : Fin ℓ → Matrix n n F)
    (hGram : ∀ i, ∃ B : Matrix m n F, A i = Bᴴ * B)
    (hSum : ∑ i, A i = 1)
    (hDef : ∀ i j, A i - A i * A i = A j - A j * A j) :
    ∃ R : ℕ, ∀ j, ∃ k : ℕ, (A j).trace = (k : F) + (R : F) / ℓ := by
  let i : Fin ℓ := ⟨0,by omega⟩
  let D := A i - A i * A i
  have hd (j) : D = A j - A j * A j := hDef i j
  have ha (j) : (A j - (ℓ : F)⁻¹ • 1) * D = 0 := by
    rw [hd j]
    exact common_defect hℓ A hGram hSum hDef j
  have hn : (ℓ : F) ≠ 0 := by exact_mod_cast (show ℓ ≠ 0 by omega)
  have h1 : (ℓ : F) ≠ 1 := by exact_mod_cast (show ℓ ≠ 1 by omega)
  have hc : (ℓ : F)⁻¹ - (ℓ : F)⁻¹ * (ℓ : F)⁻¹ ≠ 0 := by
    rw [← mul_one_sub]
    exact mul_ne_zero (inv_ne_zero hn) (sub_ne_zero.mpr (Ne.symm (inv_ne_one.mpr h1)))
  obtain ⟨R,hR⟩ := traces_from_defect A D (ℓ : F)⁻¹ hc hd ha i
  refine ⟨R, fun j => ?_⟩
  obtain ⟨k,hk⟩ := hR j
  exact ⟨k,by rw [hk,div_eq_mul_inv,mul_comm]⟩


/-- Divisibility at the reflected cut, from the trace of a flat rectangle. -/
theorem reflected_divisibility (hℓ : 2 < ℓ) (A : Fin ℓ → Matrix n n F)
    (hGram : ∀ i, ∃ B : Matrix m n F, A i = Bᴴ * B)
    (hSum : ∑ i, A i = 1)
    (hDef : ∀ i j, A i - A i * A i = A j - A j * A j)
    (i : Fin ℓ) (x y size : ℕ)
    (hflat : (A i).trace * (size : F) = (x : F) * y) :
    size ∣ ℓ * x * y := by
  obtain ⟨R,hR⟩ := common_defect_trace hℓ A hGram hSum hDef
  obtain ⟨k,hk⟩ := hR i
  have hn : (ℓ : F) ≠ 0 := by exact_mod_cast (show ℓ ≠ 0 by omega)
  refine ⟨ℓ*k + R, ?_⟩
  have he : (ℓ : F) * x * y = (size : F) * ((ℓ : F) * k + R) := by
    rw [mul_assoc, ← hflat, ← mul_assoc, hk, mul_add, mul_div_cancel₀ _ hn, mul_comm]
  exact_mod_cast he


end TriplePriority.LocalGram
