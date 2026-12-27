module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo

/-!
# The automorphisms of `PSL(2, F)`, `F` a finite field

Every automorphism of `PSL(2, F)` is the action of an automorphism `σ` of the field `F` on the
entries, followed by the conjugation by an element of `GL(2, F)`
(`Matrix.ProjectiveSpecialLinearGroup.exists_eq_conjGL_mul_mapAut`). So the group of automorphisms
is `PΓL(2, F)`, and its order divides `q (q ^ 2 - 1) f` for `q = p ^ f` elements (`card_mulAut_dvd`,
`card_ringAut`).

O. Schreier and B. L. van der Waerden, *Die Automorphismen der projektiven Gruppen*, Abh. Math. Sem.
Univ. Hamburg 6 (1928), 303–322, for all fields and all dimensions. The proof here is for finite
fields of characteristic `p` and dimension 2.

*Proof.* Let `u x` and `v y` be the classes of the upper and lower transvections. A `p`-group that
acts on the projective line, of `|F| + 1` points, fixes a point. So after a conjugation the
automorphism carries each `u x` to some `u (α x)` and each `v y` to some `v (β y)`. For `x ≠ 0` let
`w x = u x * v (-x⁻¹) * u x`. The relation `w x * u z = v (-z / x ^ 2) * w x` gives
`β (-x⁻¹) = -(α x)⁻¹` and, with `γ = α / α 1`, `γ (z * y ^ 2) = γ z * γ y ^ 2`. The map `γ` is
additive, and each element of `F` is a square or a difference of two squares, so `γ` is an
automorphism of `F`.
-/

@[expose] public section

namespace Matrix.ProjectiveSpecialLinearGroup

open Matrix.SpecialLinearGroup Projectivization
open scoped MatrixGroups LinearAlgebra.Projectivization

variable {F : Type*} [Field F]

/-- The matrix `!![1, x; 0, 1]`. -/
abbrev upper (x : F) : SL(2, F) :=
  Matrix.SpecialLinearGroup.transvection zero_ne_one x

/-- The matrix `!![1, 0; y, 1]`. -/
abbrev lower (y : F) : SL(2, F) :=
  Matrix.SpecialLinearGroup.transvection one_ne_zero y

theorem coe_upper (x : F) : (upper x : Matrix (Fin 2) (Fin 2) F) = !![1, x; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [transvection_coe]

theorem coe_lower (y : F) : (lower y : Matrix (Fin 2) (Fin 2) F) = !![1, 0; y, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [transvection_coe]

/-- `mk_eq_mk_iff` of Tau Ceti, with the sign as a scalar. -/
private theorem exists_eq_smul {A B : SL(2, F)} (h : (A : PSL(2, F)) = B) :
    ∃ s : F, (B : Matrix (Fin 2) (Fin 2) F) = s • (A : Matrix (Fin 2) (Fin 2) F) := by
  rcases mk_eq_mk_iff.1 h with rfl | rfl
  · exact ⟨1, (one_smul _ _).symm⟩
  · exact ⟨-1, by simp⟩

theorem upper_injective {x y : F} (h : (upper x : PSL(2, F)) = upper y) : x = y :=
  upperRightHom_injective (by simpa only [upperRightHom_apply] using h)

theorem lower_injective {x y : F} (h : (lower x : PSL(2, F)) = lower y) : x = y := by
  obtain ⟨s, h⟩ := exists_eq_smul h
  rw [coe_lower, coe_lower] at h
  have h0 := congrFun₂ h 0 0
  have h1 := congrFun₂ h 1 0
  simp at h0 h1
  rw [h1, ← h0, one_mul]

/-! ### Elements whose order is a power of the characteristic -/

section Unipotent

variable {p : ℕ} [Fact p.Prime] [CharP F p] {k : ℕ}

private theorem diag_eq {A : SL(2, F)} (h : (A : PSL(2, F)) ^ p ^ k = 1)
    (h0 : ∀ m : ℕ, ((A : Matrix (Fin 2) (Fin 2) F) ^ m) 0 0 = A 0 0 ^ m ∧
      ((A : Matrix (Fin 2) (Fin 2) F) ^ m) 1 1 = A 1 1 ^ m) : A 1 1 = A 0 0 := by
  rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_one, eq_comm] at h
  obtain ⟨s, h⟩ := exists_eq_smul h
  rw [coe_pow, coe_one] at h
  have h1 := (h0 (p ^ k)).1
  have h2 := (h0 (p ^ k)).2
  rw [h] at h1 h2
  simp at h1 h2
  exact iterateFrobenius_inj F p k (by rw [iterateFrobenius_def, iterateFrobenius_def, ← h1, ← h2])

theorem exists_eq_upper {A : SL(2, F)} (h : (A : PSL(2, F)) ^ p ^ k = 1) (h0 : A 1 0 = 0) :
    ∃ x : F, (A : PSL(2, F)) = upper x := by
  have hd := diag_eq h fun m => by
    have : ((A : Matrix (Fin 2) (Fin 2) F) ^ m) 0 0 = A 0 0 ^ m ∧
        ((A : Matrix (Fin 2) (Fin 2) F) ^ m) 1 1 = A 1 1 ^ m ∧
        ((A : Matrix (Fin 2) (Fin 2) F) ^ m) 1 0 = 0 := by
      induction m with
      | zero => simp
      | succ m ih =>
        simp only [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2.1, ih.2.2]
        refine ⟨?_, ?_, ?_⟩ <;> simp [h0]
    exact ⟨this.1, this.2.1⟩
  exact ⟨A 0 0 * A 0 1, by rw [mk_eq_upperRightHom A h0 hd.symm, upperRightHom_apply]⟩

theorem exists_eq_lower {A : SL(2, F)} (h : (A : PSL(2, F)) ^ p ^ k = 1) (h0 : A 0 1 = 0) :
    ∃ x : F, (A : PSL(2, F)) = lower x := by
  have hd := diag_eq h fun m => by
    have : ((A : Matrix (Fin 2) (Fin 2) F) ^ m) 0 0 = A 0 0 ^ m ∧
        ((A : Matrix (Fin 2) (Fin 2) F) ^ m) 1 1 = A 1 1 ^ m ∧
        ((A : Matrix (Fin 2) (Fin 2) F) ^ m) 0 1 = 0 := by
      induction m with
      | zero => simp
      | succ m ih =>
        simp only [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2.1, ih.2.2]
        refine ⟨?_, ?_, ?_⟩ <;> simp [h0]
    exact ⟨this.1, this.2.1⟩
  have hdet := A.det_coe
  rw [Matrix.det_fin_two, h0, hd, zero_mul, sub_zero] at hdet
  refine ⟨A 0 0 * A 1 0, mk_eq_mk_iff.2 ?_⟩
  rcases mul_self_eq_one_iff.1 hdet with h1 | h1
  · refine .inl (Subtype.ext ?_)
    rw [coe_lower]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h0, hd, h1]
  · refine .inr (Subtype.ext ?_)
    rw [coe_lower, coe_neg]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h0, hd, h1]

end Unipotent

/-! ### The two points `0` and `∞` of the projective line -/

/-- The point of the `i`-th basis vector. -/
abbrev pt (i : Fin 2) : ℙ F (Fin 2 → F) := .mk F (Pi.single i 1) (by simp)

theorem apply_eq_zero_of_smul_pt {A : SL(2, F)} {i j : Fin 2} (hij : j ≠ i)
    (h : (A : PSL(2, F)) • pt (F := F) i = pt i) : A j i = 0 := by
  rw [smul_proj_mk, smul_mk, mk_eq_mk_iff'] at h
  obtain ⟨a, h⟩ := h
  have := congrFun h j
  simpa [SpecialLinearGroup.smul_def, hij] using this.symm

section Finite

variable [Finite F]

/-- A `p`-group of elements of `PSL(2, F)` fixes a point of the projective line. -/
theorem exists_fixed (p : ℕ) [Fact p.Prime] [CharP F p] {Q : Subgroup PSL(2, F)}
    (hQ : IsPGroup p Q) : ∃ P : ℙ F (Fin 2 → F), ∀ g ∈ Q, g • P = P := by
  have := Fintype.ofFinite F
  have : Finite (ℙ F (Fin 2 → F)) := inferInstance
  have h1 : Nat.card (ℙ F (Fin 2 → F)) = Nat.card F + 1 :=
    Projectivization.card_of_finrank_two F _ (by simp)
  have h2 := hQ.card_modEq_card_fixedPoints (ℙ F (Fin 2 → F))
  have h3 : p ∣ Nat.card F := by
    obtain ⟨n, -, h⟩ := FiniteField.card F p
    rw [Nat.card_eq_fintype_card, h]
    exact dvd_pow_self p n.ne_zero
  have h4 : ¬ p ∣ Nat.card (MulAction.fixedPoints Q (ℙ F (Fin 2 → F))) := fun h => by
    have h5 := (Nat.modEq_zero_iff_dvd.2 h).symm.trans h2.symm
    have h6 := (Nat.modEq_zero_iff_dvd.1 h5.symm)
    rw [h1] at h6
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h3).1 h6))
  obtain ⟨P, hP⟩ : (MulAction.fixedPoints Q (ℙ F (Fin 2 → F))).Nonempty := by
    by_contra h
    exact h4 (by simp [Set.not_nonempty_iff_eq_empty.1 h])
  exact ⟨P, fun g hg => hP ⟨g, hg⟩⟩

/-- After a conjugation, an injective map of `PSL(2, F)` to itself carries the upper transvections
to upper ones and the lower ones to lower ones. -/
theorem exists_conj_upper_lower {φ : PSL(2, F) →* PSL(2, F)} (hφ : Function.Injective φ) :
    ∃ g : SL(2, F),
      (∀ x : F, ∃ y : F, (g : PSL(2, F)) * φ (upper x) * (g : PSL(2, F))⁻¹ = upper y) ∧
      ∀ x : F, ∃ y : F, (g : PSL(2, F)) * φ (lower x) * (g : PSL(2, F))⁻¹ = lower y := by
  obtain ⟨p, hp⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hU : ∀ x : F, (upper x : PSL(2, F)) ^ p ^ 1 = 1 := fun x => by
    have : ∀ m : ℕ, upper x ^ m = upper (m * x) := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ih, ← transvection_add]; congr 1; push_cast; ring
    rw [← QuotientGroup.mk_pow, this]; simp
  have hL : ∀ x : F, (lower x : PSL(2, F)) ^ p ^ 1 = 1 := fun x => by
    have : ∀ m : ℕ, lower x ^ m = lower (m * x) := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ih, ← transvection_add]; congr 1; push_cast; ring
    rw [← QuotientGroup.mk_pow, this]; simp
  -- the two groups, as ranges
  let fU : Multiplicative F →* PSL(2, F) := MonoidHom.mk' (fun x => φ (upper x.toAdd)) fun a b => by
    rw [← map_mul, ← QuotientGroup.mk_mul, ← transvection_add]; rfl
  let fL : Multiplicative F →* PSL(2, F) := MonoidHom.mk' (fun x => φ (lower x.toAdd)) fun a b => by
    rw [← map_mul, ← QuotientGroup.mk_mul, ← transvection_add]; rfl
  obtain ⟨P, hP⟩ := exists_fixed p (Q := fU.range) (by
    rintro ⟨_, x, rfl⟩
    exact ⟨1, Subtype.ext (by
      change φ (upper x.toAdd) ^ p ^ 1 = 1
      rw [← map_pow, hU, map_one])⟩)
  obtain ⟨Q, hQ⟩ := exists_fixed p (Q := fL.range) (by
    rintro ⟨_, x, rfl⟩
    exact ⟨1, Subtype.ext (by
      change φ (lower x.toAdd) ^ p ^ 1 = 1
      rw [← map_pow, hL, map_one])⟩)
  replace hP : ∀ x, φ (upper x) • P = P := fun x => hP _ ⟨.ofAdd x, rfl⟩
  replace hQ : ∀ x, φ (lower x) • Q = Q := fun x => hQ _ ⟨.ofAdd x, rfl⟩
  have hconj : ∀ (g : SL(2, F)) (a : PSL(2, F)) (R S : ℙ F (Fin 2 → F)), a • R = R →
      (g : PSL(2, F)) • R = S → ((g : PSL(2, F)) * a * (g : PSL(2, F))⁻¹) • S = S := by
    rintro g a R _ h rfl
    rw [mul_smul, inv_smul_smul, mul_smul, h]
  have hord : ∀ (g : SL(2, F)) (a : PSL(2, F)), a ^ p ^ 1 = 1 →
      ((g : PSL(2, F)) * φ a * (g : PSL(2, F))⁻¹) ^ p ^ 1 = 1 := fun g a h => by
    rw [conj_pow, ← map_pow, h, map_one, mul_one, mul_inv_cancel]
  have hup : ∀ a : PSL(2, F), a ^ p ^ 1 = 1 → a • pt (F := F) 0 = pt 0 → ∃ x : F, a = upper x := by
    intro a h h'
    induction a using QuotientGroup.induction_on with
    | H A => exact exists_eq_upper h (apply_eq_zero_of_smul_pt (by decide) h')
  have hlo : ∀ a : PSL(2, F), a ^ p ^ 1 = 1 → a • pt (F := F) 1 = pt 1 → ∃ x : F, a = lower x := by
    intro a h h'
    induction a using QuotientGroup.induction_on with
    | H A => exact exists_eq_lower h (apply_eq_zero_of_smul_pt (by decide) h')
  have h01 : pt (F := F) 0 ≠ pt 1 := fun h => by
    rw [mk_eq_mk_iff'] at h
    obtain ⟨a, h⟩ := h
    simpa using congrFun h 0
  have hPQ : P ≠ Q := by
    rintro rfl
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(2, F) P (pt 0)
    obtain ⟨x, hx⟩ := hup _ (hord g _ (hU 1)) (hconj g _ P _ (hP 1) hg)
    obtain ⟨y, hy⟩ := hup _ (hord g _ (hL 1)) (hconj g _ P _ (hQ 1) hg)
    have h3 : (upper x : PSL(2, F)) * upper y = upper y * upper x := by
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← transvection_add, ← transvection_add,
        add_comm]
    rw [← hx, ← hy] at h3
    have h4 : φ (upper (1 : F)) * φ (lower (1 : F)) = φ (lower (1 : F)) * φ (upper (1 : F)) := by
      refine (MulAut.conj (g : PSL(2, F))).injective ?_
      simpa [mul_assoc] using h3
    rw [← map_mul, ← map_mul] at h4
    obtain ⟨s, h5⟩ := exists_eq_smul (hφ h4)
    rw [coe_mul, coe_mul, coe_upper, coe_lower] at h5
    have h6 := congrFun₂ h5 0 1
    have h7 := congrFun₂ h5 0 0
    simp at h6 h7
    rw [← h6] at h7
    simp at h7
  obtain ⟨g, hg0, hg1⟩ := MulAction.is_two_pretransitive_iff.1
    (inferInstance : MulAction.IsMultiplyPretransitive SL(2, F) (ℙ F (Fin 2 → F)) 2) hPQ h01
  exact ⟨g, fun x => hup _ (hord g _ (hU x)) (hconj g _ P _ (hP x) hg0),
    fun x => hlo _ (hord g _ (hL x)) (hconj g _ Q _ (hQ x) hg1)⟩

omit [Finite F] in
/-- The relation between the upper and the lower transvections. -/
theorem weyl_mul_upper {x : F} (hx : x ≠ 0) (z : F) :
    upper x * lower (-x⁻¹) * upper x * upper z =
      lower (-(z / x ^ 2)) * (upper x * lower (-x⁻¹) * upper x) := by
  apply Subtype.ext
  simp only [coe_mul, coe_upper, coe_lower]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> grind

/-- An additive map with `γ 1 = 1` and `γ (z * y ^ 2) = γ z * γ y ^ 2` is multiplicative, on a
finite field. -/
theorem map_mul_of_map_mul_sq {γ : F → F} (hadd : ∀ x y, γ (x + y) = γ x + γ y) (h1 : γ 1 = 1)
    (hsq : ∀ z y, γ (z * y ^ 2) = γ z * γ y ^ 2) (x y : F) : γ (x * y) = γ x * γ y := by
  have hneg : ∀ x y, γ (x - y) = γ x - γ y := fun x y => by
    rw [eq_sub_iff_add_eq, ← hadd, sub_add_cancel]
  have hsq' : ∀ y, γ (y ^ 2) = γ y ^ 2 := fun y => by simpa [h1] using hsq 1 y
  by_cases h2 : ringChar F = 2
  · obtain ⟨r, rfl⟩ := FiniteField.isSquare_of_char_two h2 y
    rw [← sq, hsq, hsq']
  · have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero h2
    have : y = ((y + 1) / 2) ^ 2 - ((y - 1) / 2) ^ 2 := by field_simp; ring
    rw [this, mul_sub, hneg, hneg, hsq, hsq, hsq', hsq', mul_sub]

/-- An injective map of `PSL(2, F)` to itself: the entries go through an automorphism of `F`, then
the matrix is conjugated in `GL(2, F)`. -/
theorem exists_monoidHom_eq (φ : PSL(2, F) →* PSL(2, F)) (hφ : Function.Injective φ) :
    ∃ (g : GL (Fin 2) F) (σ : F ≃+* F), ∀ A : SL(2, F), toPGL (φ A) =
      ProjGenLinGroup.mk (g * toGL (SpecialLinearGroup.map σ.toRingHom A) * g⁻¹) := by
  obtain ⟨g, hU, hL⟩ := exists_conj_upper_lower hφ
  choose α hα using hU
  choose β hβ using hL
  let ψ : PSL(2, F) →* PSL(2, F) := (MulAut.conj (g : PSL(2, F))).toMonoidHom.comp φ
  have hψ : Function.Injective ψ := (MulAut.conj (g : PSL(2, F))).injective.comp hφ
  replace hα : ∀ x, ψ (upper x) = upper (α x) := hα
  replace hβ : ∀ x, ψ (lower x) = lower (β x) := hβ
  have hadd : ∀ x y, α (x + y) = α x + α y := fun x y => upper_injective <| by
    rw [← hα, show upper (x + y) = upper x * upper y from transvection_add _ _ _,
      QuotientGroup.mk_mul, map_mul, hα, hα, ← QuotientGroup.mk_mul,
      ← transvection_add]
  have hinj : Function.Injective α := fun x y h => upper_injective <| hψ <| by rw [hα, hα, h]
  have h0 : α 0 = 0 := by simpa using hadd 0 0
  have hne : ∀ {x}, x ≠ 0 → α x ≠ 0 := fun hx h => hx (hinj (h.trans h0.symm))
  -- the relation, after `ψ`
  have hrel : ∀ {x}, x ≠ 0 → ∀ z, ∃ s : F,
      ((lower (β (-(z / x ^ 2))) * (upper (α x) * lower (β (-x⁻¹)) * upper (α x)) : SL(2, F)) :
        Matrix (Fin 2) (Fin 2) F) = s • ((upper (α x) * lower (β (-x⁻¹)) * upper (α x) *
          upper (α z) : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) := fun {x} hx z => by
    have h := congrArg (fun A : SL(2, F) => ψ A) (weyl_mul_upper hx z)
    simp only [QuotientGroup.mk_mul, map_mul, hα, hβ] at h
    simp only [← QuotientGroup.mk_mul] at h
    obtain ⟨s, h⟩ := exists_eq_smul h
    exact ⟨s, h⟩
  have hinv : ∀ {x}, x ≠ 0 → α x * β (-x⁻¹) = -1 := fun {x} hx => by
    obtain ⟨s, h⟩ := hrel hx 1
    simp only [coe_mul, coe_upper, coe_lower] at h
    have h00 := congrFun₂ h 0 0
    have h01 := congrFun₂ h 0 1
    simp at h00 h01
    by_contra hw
    have hw : 1 + α x * β (-x⁻¹) ≠ 0 := fun h => hw (by linear_combination h)
    obtain rfl : s = 1 := mul_right_cancel₀ hw (by linear_combination -h00)
    exact mul_ne_zero hw (hne one_ne_zero) (by linear_combination -h01)
  have hrel' : ∀ {x}, x ≠ 0 → ∀ z, β (-(z / x ^ 2)) * α x ^ 2 = -α z := fun {x} hx z => by
    obtain ⟨s, h⟩ := hrel hx z
    simp only [coe_mul, coe_upper, coe_lower] at h
    have h10 := congrFun₂ h 1 0
    have h11 := congrFun₂ h 1 1
    simp at h10 h11
    have hi := hinv hx
    have hY : β (-x⁻¹) ≠ 0 := fun h => by simp [h] at hi
    obtain rfl : s = 1 := mul_right_cancel₀ hY (by linear_combination -h10 + β (-(z / x ^ 2)) * hi)
    linear_combination α x * h11 + (α z - β (-(z / x ^ 2)) * α x ^ 2) * hi
  set a := α 1 with ha
  have ha0 : a ≠ 0 := hne one_ne_zero
  have hβα : ∀ z, β (-z) * a ^ 2 = -α z := fun z => by simpa using hrel' one_ne_zero z
  have h2 : ∀ {x}, x ≠ 0 → ∀ z, α (z / x ^ 2) * α x ^ 2 = a ^ 2 * α z := fun {x} hx z => by
    linear_combination α x ^ 2 * hβα (z / x ^ 2) - a ^ 2 * hrel' hx z
  have h3 : ∀ {x}, x ≠ 0 → α x⁻¹ * α x = a ^ 2 := fun {x} hx => by
    have := h2 hx x
    rw [show x / x ^ 2 = x⁻¹ by field_simp] at this
    exact mul_right_cancel₀ (hne hx) (by linear_combination this)
  have hsq : ∀ z y, α (z * y ^ 2) * a ^ 2 = α z * α y ^ 2 := fun z y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp [h0]
    have h4 := h2 (inv_ne_zero hy) z
    rw [show z / y⁻¹ ^ 2 = z * y ^ 2 by field_simp] at h4
    have h5 := h3 hy
    refine mul_left_cancel₀ (pow_ne_zero 2 ha0) ?_
    linear_combination α y ^ 2 * h4 - α (z * y ^ 2) * (α y⁻¹ * α y + a ^ 2) * h5
  -- the automorphism of the field
  let σ₀ : F →+* F :=
    { toFun := fun x => α x / a
      map_one' := div_self ha0
      map_zero' := by simp [h0]
      map_add' := fun x y => by rw [hadd, add_div]
      map_mul' := map_mul_of_map_mul_sq (γ := fun x => α x / a)
        (fun x y => by rw [hadd, add_div]) (div_self ha0) fun z y => by
          have := hsq z y
          field_simp
          linear_combination this }
  let σ : F ≃+* F := .ofBijective σ₀ (Finite.injective_iff_bijective.1 σ₀.injective)
  have hσ : ∀ x, α x = a * σ x := fun x => (mul_div_cancel₀ _ ha0).symm
  have hσ' : ∀ y, β y = σ y * a⁻¹ := fun y => by
    have := hβα (-y)
    rw [neg_neg, hσ, map_neg] at this
    field_simp
    exact mul_right_cancel₀ ha0 (by linear_combination this)
  let D : GL (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero !![a, 0; 0, 1] (by simp [ha0])
  have key : ∀ A : SL(2, F), toPGL (ψ A) =
      ProjGenLinGroup.mk (D * toGL (SpecialLinearGroup.map σ.toRingHom A) * D⁻¹) := by
    refine SL2.transvection_induction _ (fun i j hij c => ?_) fun A B hA hB => ?_
    · have h4 : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
      rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [show ψ (Matrix.SpecialLinearGroup.transvection hij c : SL(2, F)) = _ from hα c,
          toPGL_mk]
        congr 1
        rw [eq_mul_inv_iff_mul_eq]
        apply Units.ext
        ext k l
        fin_cases k <;> fin_cases l <;> simp [D, hσ, transvection_coe, Matrix.mul_apply]
      · rw [show ψ (Matrix.SpecialLinearGroup.transvection hij c : SL(2, F)) = _ from hβ c,
          toPGL_mk]
        congr 1
        rw [eq_mul_inv_iff_mul_eq]
        apply Units.ext
        ext k l
        fin_cases k <;> fin_cases l <;> simp [D, hσ', transvection_coe, Matrix.mul_apply, ha0]
    · rw [QuotientGroup.mk_mul, map_mul, map_mul, hA, hB, ← map_mul]
      congr 1
      simp only [map_mul]
      group
  refine ⟨(toGL g)⁻¹ * D, σ, fun A => ?_⟩
  have h5 : φ A = (g : PSL(2, F))⁻¹ * ψ A * g := by simp [ψ, mul_assoc]
  rw [h5, map_mul, map_mul, key, map_inv, toPGL_mk, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  group

end Finite

/-! ### The group of automorphisms -/

/-- The image of `PSL(2, F)` in `PGL(2, F)` is a normal subgroup. -/
instance normal_range_toPGL : (toPGL (n := Fin 2) (R := F)).range.Normal := by
  have h : (toPGL (n := Fin 2) (R := F)).range =
      (GeneralLinearGroup.det (n := Fin 2) (R := F)).ker.map ProjGenLinGroup.mk := by
    ext x
    constructor
    · rintro ⟨A, rfl⟩
      induction A using QuotientGroup.induction_on with
      | H A => exact ⟨toGL A, by ext; simp, rfl⟩
    · rintro ⟨B, hB, rfl⟩
      let A : SL(2, F) := .mk B.val (by simpa using congrArg Units.val (MonoidHom.mem_ker.1 hB))
      exact ⟨QuotientGroup.mk A, congrArg ProjGenLinGroup.mk (Units.ext rfl)⟩
  rw [h]
  exact Subgroup.Normal.map inferInstance _ ProjGenLinGroup.mk_surjective

/-- The action of `GL(2, F)` on `PSL(2, F)` by conjugation. -/
noncomputable def conjGL : GL (Fin 2) F →* MulAut PSL(2, F) :=
  ((MulAut.congr
    (MonoidHom.ofInjective (toPGL_injective (n := Fin 2) (R := F))).symm).toMonoidHom.comp
    (MulAut.conjNormal (H := (toPGL (n := Fin 2) (R := F)).range))).comp ProjGenLinGroup.mk

theorem toPGL_conjGL (g : GL (Fin 2) F) (x : PSL(2, F)) :
    toPGL (conjGL g x) = ProjGenLinGroup.mk g * toPGL x * (ProjGenLinGroup.mk g)⁻¹ := by
  let e := MonoidHom.ofInjective (toPGL_injective (n := Fin 2) (R := F))
  have h : e (conjGL g x) = MulAut.conjNormal (ProjGenLinGroup.mk g) (e x) := e.apply_symm_apply _
  exact (congrArg Subtype.val h).trans (MulAut.conjNormal_apply _ _)

/-- The action of an automorphism of `F` on `PGL(2, F)`. -/
noncomputable def mapPGL (σ : F ≃+* F) : PGL(2, F) →* PGL(2, F) :=
  QuotientGroup.map _ _ (GeneralLinearGroup.mapEquiv (Fin 2) σ).toMonoidHom
    (Subgroup.map_le_iff_le_comap.1
      (Subgroup.map_center_eq (GeneralLinearGroup.mapEquiv (Fin 2) σ)).le)

theorem mapPGL_mk (σ : F ≃+* F) (g : GL (Fin 2) F) :
    mapPGL σ (ProjGenLinGroup.mk g) = ProjGenLinGroup.mk (GeneralLinearGroup.map σ.toRingHom g) :=
  rfl

/-- The action of the automorphisms of `F` on `PSL(2, F)`. -/
noncomputable def mapAut : (F ≃+* F) →* MulAut PSL(2, F) where
  toFun σ := QuotientGroup.congr _ _ (SpecialLinearGroup.mapEquiv (Fin 2) σ)
    (Subgroup.map_center_eq _)
  map_one' := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H A => rfl
  map_mul' σ τ := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H A => rfl

theorem toPGL_mapAut (σ : F ≃+* F) (x : PSL(2, F)) : toPGL (mapAut σ x) = mapPGL σ (toPGL x) := by
  induction x using QuotientGroup.induction_on with
  | H A =>
    rw [toPGL_mk, mapPGL_mk]
    exact congrArg ProjGenLinGroup.mk (Units.ext rfl)

theorem mapAut_mul_conjGL (σ : F ≃+* F) (g : GL (Fin 2) F) :
    mapAut σ * conjGL g = conjGL (GeneralLinearGroup.map σ.toRingHom g) * mapAut σ := by
  ext x
  apply toPGL_injective
  rw [MulAut.mul_apply, MulAut.mul_apply, toPGL_mapAut, toPGL_conjGL, toPGL_conjGL, toPGL_mapAut,
    map_mul, map_mul, map_inv, mapPGL_mk]

theorem conjGL_scalar (u : Fˣ) : conjGL (GeneralLinearGroup.scalar (Fin 2) u) = 1 := by
  ext x
  apply toPGL_injective
  rw [toPGL_conjGL, ProjGenLinGroup.mk_scalar]
  simp

variable [Finite F]

/-- **The automorphisms of `PSL(2, F)`**, `F` a finite field, are the products of the action of an
automorphism of `F` and of the conjugation by an element of `GL(2, F)`. -/
theorem exists_eq_conjGL_mul_mapAut (φ : MulAut PSL(2, F)) :
    ∃ (g : GL (Fin 2) F) (σ : F ≃+* F), φ = conjGL g * mapAut σ := by
  obtain ⟨g, σ, h⟩ := exists_monoidHom_eq φ.toMonoidHom φ.injective
  refine ⟨g, σ, MulEquiv.ext fun x => toPGL_injective ?_⟩
  induction x using QuotientGroup.induction_on with
  | H A =>
    refine (h A).trans ?_
    rw [MulAut.mul_apply, toPGL_conjGL, map_mul, map_mul, map_inv]
    rfl

/-- The order of the group of automorphisms of `PSL(2, F)` divides `|PGL(2, F)| |Aut F|`. -/
theorem card_mulAut_dvd : Nat.card (MulAut PSL(2, F)) ∣
    Nat.card F * (Nat.card F ^ 2 - 1) * Nat.card (F ≃+* F) := by
  have := Fintype.ofFinite F
  have hfin : Finite (MulAut PSL(2, F)) :=
    Finite.of_injective _ (DFunLike.coe_injective (F := MulAut PSL(2, F)))
  set q := Nat.card F with hq
  have hq1 : 1 < q := Finite.one_lt_card
  let N := (conjGL (F := F)).range
  have hN : N.Normal := ⟨by
    rintro _ ⟨g, rfl⟩ φ
    obtain ⟨h, σ, rfl⟩ := exists_eq_conjGL_mul_mapAut φ
    refine ⟨h * GeneralLinearGroup.map σ.toRingHom g * h⁻¹, ?_⟩
    rw [map_mul, map_mul, map_inv, mul_assoc (conjGL h) (mapAut σ), mapAut_mul_conjGL]
    group⟩
  -- the quotient is an image of the group of automorphisms of `F`
  have h1 : N.index ∣ Nat.card (F ≃+* F) := by
    refine Subgroup.card_dvd_of_surjective (f := (QuotientGroup.mk' N).comp mapAut) fun y => ?_
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk'_surjective N y
    obtain ⟨h, σ, rfl⟩ := exists_eq_conjGL_mul_mapAut φ
    refine ⟨σ, ?_⟩
    have h2 : QuotientGroup.mk' N (conjGL h) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨h, rfl⟩
    rw [map_mul, h2, one_mul]
    rfl
  -- the scalar matrices act trivially
  have h2 : Nat.card N ∣ q * (q ^ 2 - 1) := by
    have h3 : Nat.card Fˣ ∣ Nat.card (conjGL (F := F)).ker := by
      let s : Fˣ →* (conjGL (F := F)).ker :=
        (GeneralLinearGroup.scalar (Fin 2)).codRestrict _ fun u => conjGL_scalar u
      refine Subgroup.card_dvd_of_injective s fun u v h => ?_
      have := congrArg (fun g : (conjGL (F := F)).ker => (g : GL (Fin 2) F).val 0 0) h
      change (GeneralLinearGroup.scalar (Fin 2) u).val 0 0 =
        (GeneralLinearGroup.scalar (Fin 2) v).val 0 0 at this
      exact Units.ext (by simpa using this)
    have h4 := Subgroup.card_mul_index (conjGL (F := F)).ker
    rw [Subgroup.index_ker, card_GL_field, Fin.prod_univ_two, ← Nat.card_eq_fintype_card,
      ← hq] at h4
    obtain ⟨k, hk⟩ := h3
    rw [hk, Nat.card_units, ← hq] at h4
    refine ⟨k, Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) ?_⟩
    have h5 : q ^ 2 - q = (q - 1) * q := by rw [Nat.sub_mul, one_mul, sq]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, h5] at h4
    change _ = (q - 1) * (Nat.card N * k)
    linarith
  rw [← N.card_mul_index]
  exact mul_dvd_mul h2 h1

/-- A field with `p ^ f` elements has `f` automorphisms. -/
theorem card_ringAut {p f : ℕ} [Fact p.Prime] (h : Nat.card F = p ^ f) :
    Nat.card (F ≃+* F) = f := by
  have := Fintype.ofFinite F
  have hf : f ≠ 0 := by
    rintro rfl
    exact Finite.one_lt_card.ne' (h.trans (pow_zero p))
  have hc : CharP F p := by
    obtain ⟨r, hr⟩ := CharP.exists F
    have : Fact r.Prime := ⟨CharP.char_is_prime F r⟩
    obtain ⟨n, hr', hn⟩ := FiniteField.card F r
    rw [← Nat.card_eq_fintype_card, h] at hn
    obtain rfl : p = r := (Nat.prime_dvd_prime_iff_eq (Fact.out) hr').1
      ((Fact.out : p.Prime).dvd_of_dvd_pow (hn ▸ dvd_pow_self p hf))
    exact hr
  let := ZMod.algebra F p
  have h1 := IsGalois.card_aut_eq_finrank (ZMod p) F
  have h2 : Nat.card F = p ^ Module.finrank (ZMod p) F := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  rw [h] at h2
  rw [Nat.pow_right_injective (Fact.out : p.Prime).two_le h2, ← h1]
  exact Nat.card_congr
    { toFun := fun σ => AlgEquiv.ofCommutes σ fun x => by
        exact congrFun (congrArg DFunLike.coe (Subsingleton.elim
          ((σ : F →+* F).comp (algebraMap (ZMod p) F)) (algebraMap (ZMod p) F))) x
      invFun := fun σ => σ.toRingEquiv
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Matrix.ProjectiveSpecialLinearGroup
