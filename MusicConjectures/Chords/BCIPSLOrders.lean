module

public import KnownResults.FieldTheory.Finite.ReciprocalOrder
public import KnownResults.GroupTheory.SpecificGroups.PSLActions
public import Mathlib.FieldTheory.Fixed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

/-!
# Orders of the automorphisms of `PSL(n, q)`

Let `F` have `q` elements, of characteristic `p`. The bounds here come from the characteristic
polynomial alone: if it divides `X ^ M - 1`, then the matrix has order at most `M`.

* `exists_pow_eq_one_of_mapAut`: if `c = conjGL g * mapAut σ` and `σ` has order `e`, with
  `q = k ^ e`, then `c ^ (e M) = 1` for some `M < k ^ n`.
* `exists_conjGL_pow_eq_one`: if `p` divides the order of `conjGL g`, a power of `conjGL g` with
  exponent `p ^ 2 M`, for some `M < q ^ (n - 2)`, is 1.
* `exists_pow_eq_one_of_inverseTranspose`: the matrix `B = g g⁻ᵀ` is an isometry of the bilinear
  form of matrix `g`, and `B ^ (2 N p ^ j) = 1` with `N ≤ (q + 1) ^ h`, `2 h ≤ n`.
* `exists_pow_eq_one_of_map_inverseTranspose`: for `q = k ^ 2` and `σ` of order 2, the same with
  `B = g σ(g)⁻ᵀ` and `N ≤ (k + 1) ^ h`, `h ≤ n`.
-/

@[expose] public section

open Polynomial

namespace Matrix.ProjectiveSpecialLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

local notation "GLₙ" => Matrix.GeneralLinearGroup n F

theorem pow_eq_one_of_charpoly_dvd {B : GLₙ} {M : ℕ} (h : B.val.charpoly ∣ X ^ M - 1) :
    B ^ M = 1 := by
  have h1 := aeval_eq_zero_of_dvd_aeval_eq_zero h (aeval_self_charpoly B.val)
  rw [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at h1
  exact Units.ext (by simpa using h1)

theorem charpoly_coeff_zero_ne_zero (B : GLₙ) : B.val.charpoly.coeff 0 ≠ 0 := by
  have h1 := det_eq_sign_charpoly_coeff B.val
  intro h
  rw [h, mul_zero] at h1
  exact ((isUnit_iff_isUnit_det _).1 B.isUnit).ne_zero h1

theorem charpoly_conj (g B : GLₙ) : (g * B * g⁻¹).val.charpoly = B.val.charpoly := by
  rw [Units.val_mul, Units.val_mul, coe_units_inv]
  exact charpoly_units_conj g B.val

/-- The inverse transpose has the reciprocal characteristic polynomial. -/
theorem associated_charpoly_inverseTranspose (B : GLₙ) :
    Associated B.val.charpoly.reverse (GeneralLinearGroup.inverseTranspose B).val.charpoly := by
  rw [GeneralLinearGroup.coe_inverseTranspose, charpoly_transpose, coe_units_inv,
    charpoly_inv _ B.isUnit, reverse_charpoly]
  refine (associated_isUnit_mul_right_iff ?_).2 (Associated.refl _)
  exact ((isUnit_one.neg : IsUnit (-1 : F[X])).pow _).mul
    (isUnit_C.2 ((isUnit_iff_isUnit_det _).1 B.isUnit).ringInverse)

section Fixed

variable [Finite F]

/-- The fixed field of an automorphism of order `e` has `k` elements with `|F| = k ^ e`. -/
theorem card_eq_card_fixedField_pow (σ : F ≃+* F) :
    Nat.card F = Nat.card (FixedPoints.subfield (Subgroup.zpowers σ) F) ^ orderOf σ := by
  classical
  have : Finite (F ≃+* F) := Finite.of_injective _ (DFunLike.coe_injective (F := F ≃+* F))
  have := Fintype.ofFinite (Subgroup.zpowers σ)
  rw [Module.natCard_eq_pow_finrank (K := FixedPoints.subfield (Subgroup.zpowers σ) F),
    FixedPoints.finrank_eq_card, ← Nat.card_eq_fintype_card, Nat.card_zpowers]

omit [Finite F] in
theorem mem_fixedField {σ : F ≃+* F} {x : F} (hx : σ x = x) :
    x ∈ FixedPoints.subfield (Subgroup.zpowers σ) F := by
  rintro ⟨_, m, rfl⟩
  exact (Subgroup.zpowers_le.2 (show σ ∈ MulAction.stabilizer (F ≃+* F) x from hx)) ⟨m, rfl⟩

/-- An automorphism of order 2 is `a ↦ a ^ k`, and the field has `k ^ 2` elements. -/
theorem exists_eq_pow_of_orderOf_eq_two {σ : F ≃+* F} (h : orderOf σ = 2) :
    ∃ k, Nat.card F = k ^ 2 ∧ ∀ a, σ a = a ^ k := by
  classical
  let K := FixedPoints.subfield (Subgroup.zpowers σ) F
  have hc := card_eq_card_fixedField_pow σ
  rw [h] at hc
  refine ⟨Nat.card K, hc, ?_⟩
  have := Fintype.ofFinite K
  have hrank : Module.finrank K F = 2 := by
    have h1 := Module.natCard_eq_pow_finrank (K := K) (V := F)
    rw [hc] at h1
    exact (Nat.pow_right_injective Finite.one_lt_card h1).symm
  let τ : Gal(F/K) := AlgEquiv.ofCommutes σ fun x => x.2 ⟨σ, Subgroup.mem_zpowers σ⟩
  obtain ⟨⟨m, hm⟩, hτ⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K F).2 τ
  rw [hrank] at hm
  have hσ : ∀ a, σ a = τ a := fun _ => rfl
  dsimp only at hτ
  interval_cases m
  · rw [pow_zero] at hτ
    have : σ = 1 := RingEquiv.ext fun a => by rw [hσ, ← hτ]; rfl
    rw [this, orderOf_one] at h
    omega
  · intro a
    rw [hσ, ← hτ, pow_one, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Nat.card_eq_fintype_card]

/-- **The order of an automorphism** of `PSL(n, F)` without inverse transpose, that acts on `F` with
order `e`: it divides `e M` for some `M < k ^ n`, where `F` has `k ^ e` elements. -/
theorem exists_pow_eq_one_of_mapAut [Nonempty n] (g : GLₙ) (σ : F ≃+* F) :
    ∃ k M, Nat.card F = k ^ orderOf σ ∧ 0 < M ∧ M < k ^ Fintype.card n ∧
      (conjGL g * mapAut σ) ^ (orderOf σ * M) = 1 := by
  obtain ⟨B, h1, h2⟩ := exists_pow_orderOf_eq g σ
  let K := FixedPoints.subfield (Subgroup.zpowers σ) F
  have hχ : B.val.charpoly.map (σ : F →+* F) = B.val.charpoly := by
    conv_rhs => rw [← h2, charpoly_conj]
    exact (charpoly_map _ _).symm
  have hl : B.val.charpoly ∈ lifts K.subtype := by
    rw [lifts_iff_coeff_lifts]
    intro i
    have := congrArg (fun f : F[X] => f.coeff i) hχ
    simp only [coeff_map] at this
    exact ⟨⟨_, mem_fixedField this⟩, rfl⟩
  obtain ⟨χ, hχ1, hχ2, hχ3⟩ := lifts_and_natDegree_eq_and_monic hl (charpoly_monic _)
  rw [charpoly_natDegree_eq_dim] at hχ2
  have h0 : χ.coeff 0 ≠ 0 := fun h => charpoly_coeff_zero_ne_zero B (by
    rw [← hχ1, coeff_map, h, map_zero])
  have hle := order_le_card_pow_sub_one (f := χ) (by rw [hχ2]; exact Fintype.card_pos)
  rw [hχ2] at hle
  have hpos : 0 < Nat.card K ^ Fintype.card n := pow_pos Nat.card_pos _
  refine ⟨Nat.card K, χ.order, card_eq_card_fixedField_pow σ,
    Nat.pos_of_ne_zero (order_eq_zero_iff.not.2 h0), by omega, ?_⟩
  rw [pow_mul, h1, ← map_pow, pow_eq_one_of_charpoly_dvd, map_one]
  rw [← hχ1]
  simpa using Polynomial.map_dvd K.subtype χ.dvd_X_pow_order_sub_one

end Fixed

section Order

variable [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] in
theorem not_dvd_order {P : F[X]} (hP : Irreducible P) (h0 : P.coeff 0 ≠ 0) : ¬ p ∣ P.order := by
  intro h
  have := Fintype.ofFinite F
  obtain ⟨m, hp, hm⟩ := FiniteField.card F p
  have h1 := h.trans (hP.order_dvd_card_pow_sub_one h0)
  rw [Nat.card_eq_fintype_card, hm, ← pow_mul] at h1
  have h2 : p ∣ p ^ (m * P.natDegree) :=
    dvd_pow_self p (Nat.mul_pos m.pos hP.natDegree_pos).ne'
  have h3 := Nat.dvd_sub h2 h1
  rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hp.pos)] at h3
  exact hp.one_lt.ne' (Nat.dvd_one.1 h3)

/-- If the characteristic divides the order of `B`, modulo the scalars, then the characteristic
polynomial of `B` has a square factor. -/
theorem not_squarefree_charpoly {B : GLₙ} (h : p ∣ orderOf (conjGL B)) :
    ¬ Squarefree B.val.charpoly := by
  intro hs
  have h0 := charpoly_coeff_zero_ne_zero B
  obtain ⟨t, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (order_eq_zero_iff.not.2 h0) p
    (Fact.out : p.Prime).ne_one
  refine hm (h.trans (orderOf_dvd_of_pow_eq_one ?_))
  rw [← map_pow, pow_eq_one_of_charpoly_dvd, map_one]
  refine dvd_X_pow_sub_one_of_squarefree hs fun P hP hPχ => ?_
  have hP0 : P.coeff 0 ≠ 0 := by
    obtain ⟨Q, hQ⟩ := hPχ
    rw [hQ, mul_coeff_zero] at h0
    exact left_ne_zero_of_mul h0
  have h1 : P.order ∣ p ^ t * m := by
    rw [← he, ← dvd_X_pow_sub_one_iff_order_dvd]
    exact hPχ.trans (dvd_X_pow_order_sub_one _)
  exact (Nat.Coprime.pow_right t (((Fact.out : p.Prime).coprime_iff_not_dvd.2
    (not_dvd_order p hP hP0)).symm)).dvd_of_dvd_mul_left h1

/-- **The order of a conjugation**, if the characteristic `p` divides it: it divides `M p ^ 2` for
some `M < q ^ (n - 2)`. -/
theorem exists_conjGL_pow_eq_one (hn : 3 ≤ Fintype.card n) {g : GLₙ}
    (h : p ∣ orderOf (conjGL g)) :
    ∃ M, 0 < M ∧ M < Nat.card F ^ (Fintype.card n - 2) ∧ conjGL g ^ (M * p ^ 2) = 1 := by
  have hp : p.Prime := Fact.out
  have h0 := charpoly_coeff_zero_ne_zero g
  have hs := not_squarefree_charpoly p h
  have hχ : g.val.charpoly ≠ 0 := (charpoly_monic _).ne_zero
  obtain ⟨P, hP, R, hR⟩ : ∃ P : F[X], Irreducible P ∧ P * P ∣ g.val.charpoly := by
    rw [Squarefree] at hs
    push Not at hs
    obtain ⟨x, hx, hx'⟩ := hs
    obtain ⟨P, hP, hPx⟩ := WfDvdMonoid.exists_irreducible_factor hx'
      (fun h => hχ (by rw [h, zero_mul] at hx; exact zero_dvd_iff.1 hx))
    exact ⟨P, hP, (mul_dvd_mul hPx hPx).trans hx⟩
  have hR0 : R ≠ 0 := by rintro rfl; exact hχ (by rw [hR, mul_zero])
  have hdeg : 2 * P.natDegree + R.natDegree = Fintype.card n := by
    rw [← charpoly_natDegree_eq_dim g.val, hR, natDegree_mul (mul_ne_zero hP.ne_zero hP.ne_zero) hR0,
      natDegree_mul hP.ne_zero hP.ne_zero, two_mul]
  rw [hR, mul_coeff_zero, mul_coeff_zero] at h0
  have hP0 := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have hRc := right_ne_zero_of_mul h0
  -- it is enough to have `M` and a scalar
  suffices ∃ (a : F) (M : ℕ), 0 < M ∧ M < Nat.card F ^ (Fintype.card n - 2) ∧
      P ∣ X ^ M - C a ∧ R ∣ X ^ M - C a by
    obtain ⟨a, M, hM, hM', h1, h2⟩ := this
    refine ⟨M, hM, hM', ?_⟩
    have h3 : g.val.charpoly ∣ X ^ (M * p ^ 2) - C (a ^ p ^ 2) := by
      rw [pow_mul, C_pow, ← sub_pow_char_pow, hR]
      refine (mul_dvd_mul (mul_dvd_mul h1 h1) h2).trans ?_
      rw [← sq, ← pow_succ]
      exact pow_dvd_pow _ (by have := Nat.pow_le_pow_left hp.two_le 2; omega)
    have h4 := aeval_eq_zero_of_dvd_aeval_eq_zero h3 (aeval_self_charpoly g.val)
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_eq_smul_one] at h4
    rw [← map_pow]
    exact conjGL_eq_one_of_eq_smul (by simpa using h4)
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hPd := hP.natDegree_pos
  rcases Nat.lt_or_ge 1 P.natDegree with hPd2 | hPd1
  · -- a factor of degree at least 2
    have hd : (P * R).natDegree = P.natDegree + R.natDegree := natDegree_mul hP.ne_zero hR0
    have h1 := order_le_card_pow_sub_one (f := P * R) (by omega)
    have h2 : Nat.card F ^ (P * R).natDegree ≤ Nat.card F ^ (Fintype.card n - 2) :=
      Nat.pow_le_pow_right hq.le (by omega)
    have h3 := pow_pos (Nat.card_pos (α := F)) (P * R).natDegree
    have h4 := (P * R).dvd_X_pow_order_sub_one
    refine ⟨1, (P * R).order, Nat.pos_of_ne_zero (order_eq_zero_iff.not.2 ?_), by omega, ?_, ?_⟩
    · rw [mul_coeff_zero]; exact mul_ne_zero hP0 hRc
    · rw [C_1]; exact (Dvd.intro _ rfl).trans h4
    · rw [C_1]; exact (Dvd.intro_left _ rfl).trans h4
  · -- a linear factor
    obtain ⟨b, hb⟩ := exists_root_of_degree_eq_one (degree_eq_iff_natDegree_eq_of_pos
      one_pos |>.2 (by omega : P.natDegree = 1))
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact hP0 (by rw [coeff_zero_eq_eval_zero]; exact hb)
    have hPb : Associated P (X - C b) :=
      ((irreducible_X_sub_C b).associated_of_dvd hP (dvd_iff_isRoot.2 hb)).symm
    let S := R.comp (C b * X)
    have hS : S.natDegree = R.natDegree := by
      rw [natDegree_comp, natDegree_C_mul_X _ hb0, mul_one]
    have hS0 : S.coeff 0 ≠ 0 := by
      rw [coeff_zero_eq_eval_zero, eval_comp]
      simpa [← coeff_zero_eq_eval_zero] using hRc
    have h1 := order_le_card_pow_sub_one (f := S) (by omega)
    have h3 := pow_pos (Nat.card_pos (α := F)) S.natDegree
    rw [show Fintype.card n - 2 = S.natDegree by omega]
    refine ⟨b ^ S.order, S.order, Nat.pos_of_ne_zero (order_eq_zero_iff.not.2 hS0), by omega,
      hPb.dvd.trans ?_, ?_⟩
    · rw [C_pow]; exact sub_dvd_pow_sub_pow _ _ _
    · obtain ⟨Q, hQ⟩ := S.dvd_X_pow_order_sub_one
      have h5 := congrArg (fun f : F[X] => C (b ^ S.order) * f.comp (C b⁻¹ * X)) hQ
      have h6 : S.comp (C b⁻¹ * X) = R := by
        have : (C b * X).comp (C b⁻¹ * X) = (X : F[X]) := by
          rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hb0, C_1, one_mul]
        rw [comp_assoc, this, comp_X]
      simp only [mul_comp, h6, sub_comp, X_pow_comp, one_comp] at h5
      refine ⟨C (b ^ S.order) * Q.comp (C b⁻¹ * X), ?_⟩
      rw [mul_left_comm, ← h5, mul_pow, mul_sub, ← mul_assoc, ← C_pow, ← C_mul, ← mul_pow,
        mul_inv_cancel₀ hb0, one_pow, C_1, one_mul, mul_one]

/-- **The square of an automorphism with inverse transpose**, first case. The matrix `B = g g⁻ᵀ` is
an isometry of the bilinear form of matrix `g`. -/
theorem exists_pow_eq_one_of_inverseTranspose (g : GLₙ) {B : GLₙ}
    (hB : B = g * GeneralLinearGroup.inverseTranspose g) :
    ∃ N h, 0 < N ∧ N ≤ (Nat.card F + 1) ^ h ∧ 2 * h ≤ Fintype.card n ∧ N.Coprime (Nat.card F) ∧
      (∃ j, B ^ (2 * N * p ^ j) = 1) ∧
      (¬ Squarefree B.val.charpoly → 2 * h + 2 ≤ Fintype.card n) := by
  have h1 : Associated B.val.charpoly.reverse B.val.charpoly := by
    refine (associated_charpoly_inverseTranspose B).trans ?_
    have h2 : GeneralLinearGroup.inverseTranspose B = g⁻¹ * B * g := by
      rw [hB, map_mul, GeneralLinearGroup.inverseTranspose_inverseTranspose]
      group
    have h3 := charpoly_conj g⁻¹ B
    rw [inv_inv, ← h2] at h3
    rw [h3]
  obtain ⟨N, h, hN, hN', hh, hc, hd, hs⟩ := exists_order_dvd_of_associated_reverse
    (charpoly_coeff_zero_ne_zero B) h1
  rw [charpoly_natDegree_eq_dim] at hh hs
  obtain ⟨j, hj⟩ := exists_dvd_X_pow_sub_one p (charpoly_monic _).ne_zero hd
  exact ⟨N, h, hN, hN', hh, hc, ⟨j, pow_eq_one_of_charpoly_dvd hj⟩, hs⟩

/-- **The square of an automorphism with inverse transpose**, second case. If `F` has `k ^ 2`
elements and `σ a = a ^ k`, the matrix `B = g σ(g)⁻ᵀ` is an isometry of a form of matrix `g`,
linear in one variable only. -/
theorem exists_pow_eq_one_of_map_inverseTranspose {k : ℕ} (hk : Nat.card F = k ^ 2) (σ : F ≃+* F)
    (hσ : ∀ a, σ a = a ^ k) (g : GLₙ) {B : GLₙ}
    (hB : B = g * GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map σ.toRingHom g)) :
    ∃ N h, 0 < N ∧ N ≤ (k + 1) ^ h ∧ h ≤ Fintype.card n ∧ N.Coprime (Nat.card F) ∧
      (∃ j, B ^ (N * p ^ j) = 1) ∧
      (¬ Squarefree B.val.charpoly → h + 1 ≤ Fintype.card n) := by
  have := Fintype.ofFinite F
  have h1 : Associated (B.val.charpoly.reverse.map (σ : F →+* F)) B.val.charpoly := by
    let B' := GeneralLinearGroup.map σ.toRingHom B
    have h4 : B.val.charpoly.reverse.map (σ : F →+* F) = B'.val.charpoly.reverse := by
      have : B'.val.charpoly = B.val.charpoly.map (σ : F →+* F) := charpoly_map _ _
      rw [this, reverse_map_of_leadingCoeff_ne_zero]
      exact (_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 (charpoly_monic _).ne_zero)
    rw [h4]
    refine (associated_charpoly_inverseTranspose B').trans ?_
    have hσσ : GeneralLinearGroup.map σ.toRingHom (GeneralLinearGroup.map σ.toRingHom g) = g := by
      ext i j
      change σ (σ (g.val i j)) = _
      rw [hσ, hσ, ← pow_mul, ← sq, ← hk, Nat.card_eq_fintype_card, FiniteField.pow_card]
    have h5 : B' = GeneralLinearGroup.map σ.toRingHom g * GeneralLinearGroup.inverseTranspose g := by
      have := GeneralLinearGroup.map_inverseTranspose σ.toRingHom
        (GeneralLinearGroup.map σ.toRingHom g)
      change GeneralLinearGroup.map σ.toRingHom B = _
      rw [hB, map_mul]
      congr 1
      refine this.trans ?_
      congr 1
    have h2 : GeneralLinearGroup.inverseTranspose B' = g⁻¹ * B * g := by
      rw [h5, hB, map_mul, GeneralLinearGroup.inverseTranspose_inverseTranspose]
      group
    have h3 := charpoly_conj g⁻¹ B
    rw [inv_inv, ← h2] at h3
    rw [h3]
  obtain ⟨N, h, hN, hN', hh, hc, hd, hs⟩ := exists_order_dvd_of_associated_map_reverse σ hk hσ
    (charpoly_coeff_zero_ne_zero B) h1
  rw [charpoly_natDegree_eq_dim] at hh hs
  obtain ⟨j, hj⟩ := exists_dvd_X_pow_sub_one p (charpoly_monic _).ne_zero hd
  exact ⟨N, h, hN, hN', hh, hc, ⟨j, pow_eq_one_of_charpoly_dvd hj⟩, hs⟩

end Order

end Matrix.ProjectiveSpecialLinearGroup
