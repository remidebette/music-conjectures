module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Projections that differ only on the diagonal blocks have congruent traces

Let `k` be a positive integer and `D_t`, for `t` in a set of at least 3 indices, positive
semidefinite matrices with `k D_t - D_t² = Z` for one matrix `Z` and `∑_t D_t ≤ k`. Then the traces
of the `D_t` differ by multiples of `k` (`Matrix.exists_trace_sub_eq`).

With `D_t < k` in addition, the `D_t` are equal: that is `EqualProjections.lean`.

**The proof.** Let `X = D_t - D_s`, `S = D_t + D_s` and `R = k - S`. The common `Z` gives
`R X + X R = 0`, and `R ≥ 0`, so `R X = 0`: `S X = k X`. A third index `r` has `D_r ≤ R`, so
`D_r X = 0`, `Z X = 0` and `D_t² X = k D_t X`, the same for `s`. With `X² + S² = 2 (D_t² + D_s²)` this
gives `X³ = k² X`: so `(X² + k X) / 2k²` and `(X² - k X) / 2k²` are idempotent, and the trace of
`X`, `k` times the difference of their traces, is `k` times an integer.

**Source.** The Lean project `Er1c0v0/fuglede-cyclic-lean` (`compact/Fuglede/Trace.lean`,
`Independent.defect_congr`), after `LocalMatrix.lean` of A. Uyar's `fuglede-cyclic-pnm-lean4`. The
proof is written again here, with the two idempotents.
-/

@[expose] public section

namespace Matrix

open scoped ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- `Xᴴ A X = 0` with `A ≥ 0` only if `A X = 0`. -/
private theorem mul_eq_zero_of_conj {A X : Matrix n n ℂ} (hA : A.PosSemidef)
    (h : Xᴴ * A * X = 0) : A * X = 0 := by
  classical
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hA.nonneg
  rw [star_eq_conjTranspose] at h ⊢
  have h1 : (B * X)ᴴ * (B * X) = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, ← Matrix.mul_assoc, h]
  rw [Matrix.mul_assoc, conjTranspose_mul_self_eq_zero.1 h1, Matrix.mul_zero]

/-- An `X` with `X³ = k² X` has trace `k` times an integer. -/
theorem exists_trace_eq_mul_int {X : Matrix n n ℂ} {k : ℂ} (hk : k ≠ 0)
    (h : X * X * X = (k * k) • X) : ∃ m : ℤ, X.trace = k * m := by
  have h4 : X * X * (X * X) = (k * k) • (X * X) := by
    rw [← Matrix.mul_assoc, h, smul_mul_assoc]
  have h3 : X * (X * X) = (k * k) • X := by rw [← Matrix.mul_assoc, h]
  have key : ∀ e : ℂ, e * e = k * k →
      IsIdempotentElem ((2 * (k * k))⁻¹ • (X * X + e • X)) := fun e he => by
    have h2 : (2 * (k * k)) ≠ 0 := mul_ne_zero two_ne_zero (mul_ne_zero hk hk)
    have h5 : (X * X + e • X) * (X * X + e • X) = (2 * (k * k)) • (X * X + e • X) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h4, h3, h, smul_smul, he,
        smul_add]
      module
    rw [IsIdempotentElem, smul_mul_smul_comm, h5, smul_smul, mul_assoc, inv_mul_cancel₀ h2, mul_one]
  have hr : ∀ e : ℂ, e * e = k * k → ∃ r : ℕ, ((2 * (k * k))⁻¹ • (X * X + e • X)).trace = r :=
    fun e he => ⟨_, Matrix.IsIdempotentElem.trace_eq_rank (key e he)⟩
  obtain ⟨r₁, h1⟩ := hr k rfl
  obtain ⟨r₂, h2⟩ := hr (-k) (by ring)
  refine ⟨(r₁ : ℤ) - r₂, ?_⟩
  push_cast
  rw [← h1, ← h2]
  simp only [trace_smul, trace_add, smul_eq_mul]
  field_simp
  ring

/-- **Congruent traces.** Positive semidefinite `D_t`, at least 3, with one matrix `k D_t - D_t²` and
a sum at most `k`: the traces differ by multiples of `k`. -/
theorem exists_trace_sub_eq {τ : Type*} {T : Finset τ} (hT : 3 ≤ T.card) {D : τ → Matrix n n ℂ}
    {k : ℂ} (hk : k ≠ 0) (hD : ∀ t ∈ T, (D t).PosSemidef)
    (hZ : ∀ t ∈ T, ∀ s ∈ T, k • D t - D t * D t = k • D s - D s * D s)
    (hsum : (k • (1 : Matrix n n ℂ) - ∑ t ∈ T, D t).PosSemidef) {t s : τ} (ht : t ∈ T) (hs : s ∈ T) :
    ∃ m : ℤ, (D t).trace - (D s).trace = k * m := by
  classical
  by_cases hts : t = s
  · exact ⟨0, by simp [hts]⟩
  -- a third index
  obtain ⟨r, hr⟩ : ((T.erase t).erase s).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hts, hs⟩),
      Finset.card_erase_of_mem ht]
    lia
  have hrT : r ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
  set X := D t - D s with hX
  set R := k • (1 : Matrix n n ℂ) - (D t + D s) with hR
  have hXH : Xᴴ = X := by
    rw [hX, conjTranspose_sub, (hD t ht).isHermitian.eq, (hD s hs).isHermitian.eq]
  have hRr : (R - D r).PosSemidef := by
    have h1 : R - D r = (k • (1 : Matrix n n ℂ) - ∑ t ∈ T, D t) +
        ∑ i ∈ ((T.erase t).erase s).erase r, D i := by
      rw [← Finset.add_sum_erase T _ ht, ← Finset.add_sum_erase (T.erase t) _
        (Finset.mem_erase.2 ⟨Ne.symm hts, hs⟩), ← Finset.add_sum_erase _ _ hr, hR]
      abel
    rw [h1]
    exact hsum.add (posSemidef_sum _ fun i hi => hD i
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))))
  have hRp : R.PosSemidef := by simpa using hRr.add (hD r hrT)
  have hrel : R * X + X * R = 0 := by
    have h1 := hZ t ht s hs
    have h2 : R * X + X * R = (k • D t - D t * D t - (k • D s - D s * D s)) +
        (k • D t - D t * D t - (k • D s - D s * D s)) := by
      simp only [hR, hX, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
        mul_one, smul_sub]
      abel
    rw [h2, h1, sub_self, add_zero]
  have hRX : R * X = 0 := by
    refine mul_eq_zero_of_conj hRp ?_
    have h1 := hRp.conjTranspose_mul_mul_same X
    refine h1.trace_eq_zero_iff.1 ?_
    have h2 := congrArg (fun M => (M * X).trace) hrel
    simp only [add_mul, zero_mul, trace_add, trace_zero] at h2
    rw [trace_mul_cycle R X X, ← two_mul] at h2
    rw [hXH]
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  clear_value X
  have hrX : D r * X = 0 := by
    refine mul_eq_zero_of_conj (hD r hrT) ?_
    have h1 := (hD r hrT).conjTranspose_mul_mul_same X
    have h2 := hRr.conjTranspose_mul_mul_same X
    rw [mul_sub, sub_mul, Matrix.mul_assoc Xᴴ R, hRX, mul_zero, zero_sub] at h2
    exact le_antisymm (neg_nonneg.1 h2.nonneg) h1.nonneg
  have hsqq : X * X = D t * D t + D s * D s + (D t * D t + D s * D s) -
      (D t + D s) * (D t + D s) := by
    simp only [hX, sub_mul, mul_sub, add_mul, mul_add]
    abel
  have hSX : (D t + D s) * X = k • X := by
    rw [hR, sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at hRX
    exact hRX.symm
  have hsq : ∀ i ∈ T, D i * D i * X = k • (D i * X) := fun i hi => by
    have h1 := congrArg (· * X) (hZ i hi r hrT)
    simp only [sub_mul, smul_mul_assoc, Matrix.mul_assoc, hrX, mul_zero, smul_zero, sub_zero,
      sub_eq_zero] at h1
    rw [Matrix.mul_assoc, h1]
  have hcube : X * X * X = (k * k) • X := by
    rw [hsqq, sub_mul, add_mul, add_mul, hsq t ht, hsq s hs, ← smul_add, ← add_mul, hSX,
      Matrix.mul_assoc, hSX, mul_smul_comm, hSX, smul_smul]
    abel
  rw [← trace_sub, ← hX]
  exact exists_trace_eq_mul_int hk hcube

end Matrix
