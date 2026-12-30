module

public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic.LinearCombination

/-!
# Powers of a `2 × 2` matrix that are scalar

Let `F` be a finite field with `q` elements, of characteristic `p`, and `B` an invertible `2 × 2`
matrix over `F`.

* `Matrix.exists_pow_eq_smul_one`: `B ^ (q + 1)`, `B ^ (q - 1)` or `B ^ p` is a scalar matrix. So
  the orders of the elements of `PGL(2, q)` divide `q + 1` or `q - 1`, or are 1 or `p`.
* `Matrix.exists_pow_eq_smul_one_of_mem_subfield`: if the trace and the determinant of `B` are in a
  subfield with `k` elements, `B ^ j` is a scalar matrix for some `j` with `1 ≤ j ≤ k + 1`.

L. E. Dickson, *Linear groups, with an exposition of the Galois field theory*, Teubner, 1901,
chapter XII, for the first one. The second one is by counting: the powers of `B` are combinations of
`B` and 1 with coefficients in the subfield, and there are `k + 1` such combinations up to a factor.
-/

@[expose] public section

namespace Matrix

open Polynomial

variable {F : Type*} [Field F]

/-- The theorem of Cayley and Hamilton for `2 × 2` matrices. -/
theorem sq_eq_trace_smul_sub_det_smul (B : Matrix (Fin 2) (Fin 2) F) :
    B * B = B.trace • B - B.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, trace_fin_two, det_fin_two] <;> ring

/-- A power of `B`, when the trace and the determinant are in a subfield. -/
theorem exists_pow_eq_smul_add_smul {K : Subfield F} {B : Matrix (Fin 2) (Fin 2) F}
    (ht : B.trace ∈ K) (hd : B.det ∈ K) (i : ℕ) :
    ∃ v : K × K, B ^ i = (v.1 : F) • B + (v.2 : F) • 1 := by
  induction i with
  | zero => exact ⟨(0, 1), by simp⟩
  | succ i ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨(v.1 * ⟨_, ht⟩ + v.2, -(v.1 * ⟨_, hd⟩)), ?_⟩
    rw [pow_succ, hv, add_mul, smul_mul_assoc, sq_eq_trace_smul_sub_det_smul, smul_mul_assoc,
      one_mul]
    push_cast
    module

/-- If the trace and the determinant of `B` are in a subfield with `k` elements, one of the first
`k + 1` powers of `B` is a scalar matrix. -/
theorem exists_pow_eq_smul_one_of_mem_subfield {K : Subfield F} [Finite K]
    {B : Matrix (Fin 2) (Fin 2) F} (hB : B.det ≠ 0) (ht : B.trace ∈ K) (hd : B.det ∈ K) :
    ∃ j, 0 < j ∧ j ≤ Nat.card K + 1 ∧ ∃ l : F, B ^ j = l • 1 := by
  classical
  have := Fintype.ofFinite K
  choose v hv using exists_pow_eq_smul_add_smul ht hd
  have hB' : IsUnit B := (isUnit_iff_isUnit_det _).2 hB.isUnit
  have hne : ∀ i, v i ≠ 0 := fun i h => by
    have h1 := (hB'.pow i).ne_zero
    rw [hv, h] at h1
    simp at h1
  -- the ratio of the two coefficients
  let r : K × K → Option K := fun w => if w.2 = 0 then none else some (w.1 / w.2)
  have hr : ∀ {w w' : K × K}, w ≠ 0 → w' ≠ 0 → r w = r w' → ∃ m : K, w' = m • w := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ hw hw' h
    by_cases hy : y = 0
    · have hy' : y' = 0 := by by_contra h'; simp [r, hy, h'] at h
      subst hy hy'
      have hx : x ≠ 0 := fun h => hw (by rw [h]; rfl)
      exact ⟨x' / x, by simp [hx]⟩
    · have hy' : y' ≠ 0 := by rintro h'; simp [r, hy, h'] at h
      simp only [r, hy, hy', ite_false, Option.some.injEq] at h
      refine ⟨y' / y, Prod.ext ?_ ?_⟩
      · simp only [Prod.smul_mk, smul_eq_mul]
        field_simp at h ⊢
        linear_combination -h
      · simp [hy]
  obtain ⟨i, hi, i', hi', hii, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (Nat.card K + 2)) (t := (Finset.univ : Finset (Option K)))
    (by simp [Nat.card_eq_fintype_card]) (f := fun i => r (v i))
    fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  wlog hlt : i < i' generalizing i i'
  · exact this i' hi' i hi hii.symm h.symm (by omega)
  obtain ⟨m, hm⟩ := hr (hne i) (hne i') h
  rw [Finset.mem_range] at hi hi'
  refine ⟨i' - i, by omega, by omega, m, ?_⟩
  have h1 : B ^ i * B ^ (i' - i) = B ^ i * ((m : F) • 1) := by
    rw [← pow_add, Nat.add_sub_cancel' hlt.le, hv i', hv i, hm, mul_smul_comm, mul_one, smul_add,
      smul_smul, smul_smul]
    rfl
  exact (hB'.pow i).mul_left_cancel h1

variable [Finite F]

/-- `B ^ (q + 1)`, `B ^ (q - 1)` or `B ^ p` is a scalar matrix, over a field with `q` elements, of
characteristic `p`. -/
theorem exists_pow_eq_smul_one (p : ℕ) [Fact p.Prime] [CharP F p] {B : Matrix (Fin 2) (Fin 2) F}
    (hB : B.det ≠ 0) : (∃ l : F, B ^ (Nat.card F + 1) = l • 1) ∨
      (∃ l : F, B ^ (Nat.card F - 1) = l • 1) ∨ ∃ l : F, B ^ p = l • 1 := by
  have := Fintype.ofFinite F
  set q := Nat.card F with hq
  have hq' : Fintype.card F = q := (Nat.card_eq_fintype_card).symm
  have hq1 : 1 < q := Finite.one_lt_card
  have hdvd : ∀ {f : F[X]} (_ : B.charpoly ∣ f), aeval B f = 0 := by
    rintro _ ⟨g, rfl⟩
    rw [map_mul, aeval_self_charpoly, zero_mul]
  have hch : B.charpoly = X ^ 2 - C B.trace * X + C B.det := charpoly_fin_two B
  by_cases hroot : ∃ a, B.charpoly.IsRoot a
  · obtain ⟨a, ha⟩ := hroot
    set b := B.trace - a with hb
    have hab : a * b = B.det := by
      rw [hch] at ha
      simp at ha
      linear_combination -ha
    have hf : B.charpoly = (X - C a) * (X - C b) := by
      rw [hch, ← hab, hb]
      simp only [map_sub, map_mul]
      ring
    have ha0 : a ≠ 0 := fun h => hB (by rw [← hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hB (by rw [← hab, h, mul_zero])
    by_cases h : a = b
    · refine .inr (.inr ⟨a ^ p, ?_⟩)
      have h1 : aeval B ((X - C a) ^ p) = 0 := by
        refine hdvd ?_
        rw [hf, ← h, ← sq]
        exact pow_dvd_pow _ (Fact.out : p.Prime).two_le
      rw [sub_pow_char, ← C_pow] at h1
      simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h1
      rw [h1, Algebra.algebraMap_eq_smul_one, smul_pow, one_pow]
    · refine .inr (.inl ⟨1, ?_⟩)
      have hr : ∀ {c : F}, c ≠ 0 → (X - C c) ∣ (X ^ (q - 1) - 1 : F[X]) := fun {c} hc => by
        rw [dvd_iff_isRoot]
        simp [← hq', FiniteField.pow_card_sub_one_eq_one c hc]
      have h1 := hdvd (f := X ^ (q - 1) - 1) (by
        rw [hf]
        exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 h).isUnit).mul_dvd (hr ha0) (hr hb0))
      simpa [sub_eq_zero] using h1
  · refine .inl ⟨B.det, ?_⟩
    have hdeg : B.charpoly.natDegree = 2 := by simp [charpoly_natDegree_eq_dim]
    have hirr : Irreducible B.charpoly := by
      refine (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega)
        (by omega)).2 (Multiset.eq_zero_of_forall_notMem fun a ha => hroot ⟨a, (mem_roots'.1 ha).2⟩)
    have : Fact (Irreducible B.charpoly) := ⟨hirr⟩
    let r := AdjoinRoot.root B.charpoly
    have h0 : r ^ 2 - algebraMap F _ B.trace * r + algebraMap F _ B.det = 0 := by
      have := AdjoinRoot.eval₂_root B.charpoly
      have h1 : eval₂ (AdjoinRoot.of B.charpoly) r (X ^ 2 - C B.trace * X + C B.det) = 0 :=
        hch ▸ this
      simpa using h1
    -- the other root is `r ^ q`
    have h1 : (r ^ q) ^ 2 - algebraMap F _ B.trace * r ^ q + algebraMap F _ B.det = 0 := by
      have := congrArg (FiniteField.frobeniusAlgHom F (AdjoinRoot B.charpoly)) h0
      rw [map_add, map_sub, map_mul, map_pow, AlgHom.commutes, AlgHom.commutes, map_zero] at this
      simpa only [FiniteField.coe_frobeniusAlgHom, hq'] using this
    have h2 : r ^ q ≠ r := fun h => by
      have : Module.Finite F (AdjoinRoot B.charpoly) := (AdjoinRoot.powerBasis hirr.ne_zero).finite
      have : Finite (AdjoinRoot B.charpoly) := Module.finite_of_finite F
      have h3 := FiniteField.orderOf_frobeniusAlgHom F (AdjoinRoot B.charpoly)
      rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg,
        show FiniteField.frobeniusAlgHom F (AdjoinRoot B.charpoly) = 1 from
          AdjoinRoot.algHom_ext (by
            rw [FiniteField.coe_frobeniusAlgHom, hq']; exact h),
        orderOf_one] at h3
      omega
    have h3 : r ^ q + r = algebraMap F _ B.trace :=
      mul_right_cancel₀ (sub_ne_zero.2 h2) (by linear_combination h1 - h0)
    have h4 : r ^ (q + 1) = algebraMap F _ B.det := by
      rw [pow_succ]
      linear_combination r * h3 - h0
    have h5 := hdvd (f := X ^ (q + 1) - C B.det) (AdjoinRoot.mk_eq_zero.1 (by
      rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero]
      exact h4))
    simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h5
    rw [h5, Algebra.algebraMap_eq_smul_one]

end Matrix
