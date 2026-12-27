module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

/-!
# Two actions on `PSL(n, F)`

The group `GL(n, F)` acts on `PSL(n, F)` by conjugation (`conjGL`), and the group of automorphisms
of the field `F` acts on it through the entries (`mapAut`). Both are homomorphisms to the group of
automorphisms of `PSL(n, F)`, and `mapAut_mul_conjGL` is the relation between them.

R. A. Wilson, *The Finite Simple Groups*, Graduate Texts in Mathematics 251, Springer, 2009,
chapter 3.
-/

@[expose] public section

namespace Matrix.ProjectiveSpecialLinearGroup

open Matrix.SpecialLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

local notation "SLₙ" => Matrix.SpecialLinearGroup n F
local notation "GLₙ" => Matrix.GeneralLinearGroup n F
local notation "PSLₙ" => Matrix.ProjectiveSpecialLinearGroup n F
local notation "PGLₙ" => Matrix.ProjGenLinGroup n F

/-- Two matrices of determinant 1 have the same class when they are proportional. -/
theorem mk_eq_mk_iff_exists_smul {A B : SLₙ} :
    (A : PSLₙ) = B ↔ ∃ s : F, (B : Matrix n n F) = s • (A : Matrix n n F) := by
  rw [QuotientGroup.eq, mem_center_iff]
  constructor
  · rintro ⟨s, -, h⟩
    refine ⟨s, ?_⟩
    have h1 := congrArg ((A : Matrix n n F) * ·) h
    simp only [← coe_mul, mul_inv_cancel_left] at h1
    rw [← h1, scalar_apply, ← smul_one_eq_diagonal, Matrix.mul_smul, mul_one]
  · rintro ⟨s, h⟩
    refine ⟨s, ?_, ?_⟩
    · have := congrArg det h
      rwa [det_smul, det_coe, det_coe, mul_one, eq_comm] at this
    · rw [coe_mul, h, Matrix.mul_smul, ← coe_mul, inv_mul_cancel, coe_one, scalar_apply,
        ← smul_one_eq_diagonal]

/-- The image of `PSL(n, F)` in `PGL(n, F)` is a normal subgroup. -/
instance normal_range_toPGL : (toPGL (n := n) (R := F)).range.Normal := by
  have h : (toPGL (n := n) (R := F)).range =
      (GeneralLinearGroup.det (n := n) (R := F)).ker.map ProjGenLinGroup.mk := by
    ext x
    constructor
    · rintro ⟨A, rfl⟩
      induction A using QuotientGroup.induction_on with
      | H A => exact ⟨toGL A, by ext; simp, rfl⟩
    · rintro ⟨B, hB, rfl⟩
      let A : SLₙ := .mk B.val (by simpa using congrArg Units.val (MonoidHom.mem_ker.1 hB))
      exact ⟨QuotientGroup.mk A, congrArg ProjGenLinGroup.mk (Units.ext rfl)⟩
  rw [h]
  exact Subgroup.Normal.map inferInstance _ ProjGenLinGroup.mk_surjective

/-- The action of `GL(n, F)` on `PSL(n, F)` by conjugation. -/
noncomputable def conjGL : GLₙ →* MulAut PSLₙ :=
  ((MulAut.congr
    (MonoidHom.ofInjective (toPGL_injective (n := n) (R := F))).symm).toMonoidHom.comp
    (MulAut.conjNormal (H := (toPGL (n := n) (R := F)).range))).comp ProjGenLinGroup.mk

theorem toPGL_conjGL (g : GLₙ) (x : PSLₙ) :
    toPGL (conjGL g x) = ProjGenLinGroup.mk g * toPGL x * (ProjGenLinGroup.mk g)⁻¹ := by
  let e := MonoidHom.ofInjective (toPGL_injective (n := n) (R := F))
  have h : e (conjGL g x) = MulAut.conjNormal (ProjGenLinGroup.mk g) (e x) := e.apply_symm_apply _
  exact (congrArg Subtype.val h).trans (MulAut.conjNormal_apply _ _)

/-- The action of an automorphism of `F` on `PGL(n, F)`. -/
noncomputable def mapPGL (σ : F ≃+* F) : PGLₙ →* PGLₙ :=
  QuotientGroup.map _ _ (GeneralLinearGroup.mapEquiv n σ).toMonoidHom
    (Subgroup.map_le_iff_le_comap.1
      (Subgroup.map_center_eq (GeneralLinearGroup.mapEquiv n σ)).le)

theorem mapPGL_mk (σ : F ≃+* F) (g : GLₙ) :
    mapPGL σ (ProjGenLinGroup.mk g) = ProjGenLinGroup.mk (GeneralLinearGroup.map σ.toRingHom g) :=
  rfl

/-- The action of the automorphisms of `F` on `PSL(n, F)`. -/
noncomputable def mapAut : (F ≃+* F) →* MulAut PSLₙ where
  toFun σ := QuotientGroup.congr _ _ (SpecialLinearGroup.mapEquiv n σ)
    (Subgroup.map_center_eq _)
  map_one' := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H A => rfl
  map_mul' σ τ := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H A => rfl

theorem toPGL_mapAut (σ : F ≃+* F) (x : PSLₙ) : toPGL (mapAut σ x) = mapPGL σ (toPGL x) := by
  induction x using QuotientGroup.induction_on with
  | H A =>
    rw [toPGL_mk, mapPGL_mk]
    exact congrArg ProjGenLinGroup.mk (Units.ext rfl)

theorem mapAut_mul_conjGL (σ : F ≃+* F) (g : GLₙ) :
    mapAut σ * conjGL g = conjGL (GeneralLinearGroup.map σ.toRingHom g) * mapAut σ := by
  ext x
  apply toPGL_injective
  rw [MulAut.mul_apply, MulAut.mul_apply, toPGL_mapAut, toPGL_conjGL, toPGL_conjGL, toPGL_mapAut,
    map_mul, map_mul, map_inv, mapPGL_mk]

theorem conjGL_scalar (u : Fˣ) : conjGL (GeneralLinearGroup.scalar n u) = 1 := by
  ext x
  apply toPGL_injective
  rw [toPGL_conjGL, ProjGenLinGroup.mk_scalar]
  simp

/-- The inverse transpose, as an automorphism of `SL(n, F)`. -/
def _root_.Matrix.SpecialLinearGroup.dualEquiv : SLₙ ≃* SLₙ where
  toFun A := (A⁻¹).transpose
  invFun A := A.transpose⁻¹
  left_inv A := by
    change (A⁻¹).transpose.transpose⁻¹ = A
    rw [show (A⁻¹).transpose.transpose = A⁻¹ from Subtype.ext (transpose_transpose _), inv_inv]
  right_inv A := by
    change (A.transpose⁻¹)⁻¹.transpose = A
    rw [inv_inv, show A.transpose.transpose = A from Subtype.ext (transpose_transpose _)]
  map_mul' A B := Subtype.ext (by
    rw [_root_.mul_inv_rev]
    exact transpose_mul _ _)

theorem _root_.Matrix.SpecialLinearGroup.coe_dualEquiv (A : SLₙ) :
    (dualEquiv A).val = (A⁻¹).val.transpose := rfl

/-- The inverse transpose, as an automorphism of `PSL(n, F)`. -/
noncomputable def dualAut : MulAut PSLₙ :=
  QuotientGroup.congr _ _ dualEquiv (Subgroup.map_center_eq _)

theorem dualAut_mk (A : SLₙ) : dualAut (A : PSLₙ) = (dualEquiv A : SLₙ) := rfl

theorem mapAut_mk (σ : F ≃+* F) (A : SLₙ) :
    mapAut σ (A : PSLₙ) = (SpecialLinearGroup.map σ.toRingHom A : SLₙ) := rfl

theorem dualAut_mul_self : (dualAut : MulAut PSLₙ) * dualAut = 1 := by
  ext x
  induction x using QuotientGroup.induction_on with
  | H A =>
    rw [MulAut.mul_apply, dualAut_mk, dualAut_mk]
    refine congrArg _ (Subtype.ext ?_)
    have h : (dualEquiv A)⁻¹ = A.transpose := by
      rw [inv_eq_iff_mul_eq_one]
      apply Subtype.ext
      rw [coe_mul, coe_dualEquiv, coe_transpose, ← transpose_mul, ← coe_mul, mul_inv_cancel,
        coe_one, transpose_one]
    rw [coe_dualEquiv, h]
    exact transpose_transpose _

theorem dualAut_mul_mapAut (σ : F ≃+* F) :
    (dualAut : MulAut PSLₙ) * mapAut σ = mapAut σ * dualAut := by
  ext x
  induction x using QuotientGroup.induction_on with
  | H A =>
    rw [MulAut.mul_apply, MulAut.mul_apply, dualAut_mk, mapAut_mk, mapAut_mk, dualAut_mk]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_dualEquiv, ← map_inv]
    rfl

/-- The inverse transpose on `PGL(n, F)`. -/
noncomputable def dualPGL : PGLₙ →* PGLₙ :=
  QuotientGroup.map _ _ (GeneralLinearGroup.inverseTranspose (n := n) (A := F)).toMonoidHom
    (Subgroup.map_le_iff_le_comap.1 (Subgroup.map_center_eq
      (GeneralLinearGroup.inverseTranspose (n := n) (A := F))).le)

theorem toPGL_dualAut (x : PSLₙ) : toPGL (dualAut x) = dualPGL (toPGL x) := by
  induction x using QuotientGroup.induction_on with
  | H A =>
    rw [toPGL_mk]
    refine congrArg ProjGenLinGroup.mk (Units.ext ?_)
    refine Eq.trans ?_ (GeneralLinearGroup.coe_inverseTranspose (toGL A)).symm
    rw [← map_inv]
    rfl

theorem dualAut_mul_conjGL (g : GLₙ) : (dualAut : MulAut PSLₙ) * conjGL g =
    conjGL (GeneralLinearGroup.inverseTranspose g) * dualAut := by
  ext x
  apply toPGL_injective
  rw [MulAut.mul_apply, MulAut.mul_apply, toPGL_dualAut, toPGL_conjGL, toPGL_conjGL, toPGL_dualAut,
    map_mul, map_mul, map_inv]
  rfl

theorem conjGL_eq_one_of_eq_smul {B : GLₙ} {l : F} (h : B.val = l • 1) : conjGL B = 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim B 1, map_one]
  have hl : l ≠ 0 := by
    rintro rfl
    exact B.isUnit.ne_zero (by rw [h, zero_smul])
  have : B = GeneralLinearGroup.scalar n (Units.mk0 l hl) := by
    ext i j
    rw [h]
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [this, conjGL_scalar]

/-- The power of an automorphism whose exponent is the order of its action on the field. -/
theorem exists_pow_orderOf_eq (g : GLₙ) (σ : F ≃+* F) :
    ∃ B : GLₙ, (conjGL g * mapAut σ) ^ orderOf σ = conjGL B ∧
      g * GeneralLinearGroup.map σ.toRingHom B * g⁻¹ = B := by
  have key : ∀ m : ℕ, ∃ B : GLₙ, (conjGL g * mapAut σ) ^ m = conjGL B * mapAut (σ ^ m) ∧
      g * GeneralLinearGroup.map σ.toRingHom B =
        B * GeneralLinearGroup.map (σ ^ m).toRingHom g := by
    intro m
    induction m with
    | zero => exact ⟨1, by simp, by simp; ext; rfl⟩
    | succ m ih =>
      obtain ⟨B, h1, h2⟩ := ih
      refine ⟨g * GeneralLinearGroup.map σ.toRingHom B, ?_, ?_⟩
      · rw [pow_succ', h1, mul_assoc, ← mul_assoc (mapAut σ), mapAut_mul_conjGL, map_mul, pow_succ',
          map_mul]
        simp only [mul_assoc]
      · rw [mul_assoc]
        congr 1
        conv_lhs => rw [h2]
        rw [map_mul]
        congr 1
        ext i j
        simp [pow_succ']
  obtain ⟨B, h1, h2⟩ := key (orderOf σ)
  rw [pow_orderOf_eq_one] at h1 h2
  refine ⟨B, by rw [h1, map_one, mul_one], ?_⟩
  rw [h2, mul_assoc, mul_eq_left]
  exact mul_inv_eq_one.2 (by ext; rfl)

/-- The square of an automorphism that involves the inverse transpose. -/
theorem conjGL_mul_dualAut_mul_mapAut_sq (g : GLₙ) (σ : F ≃+* F) :
    (conjGL g * dualAut * mapAut σ : MulAut PSLₙ) ^ 2 =
      conjGL (g * GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map σ.toRingHom g)) *
        mapAut (σ ^ 2) := by
  have h1 := mapAut_mul_conjGL σ g
  have h2 := dualAut_mul_conjGL (GeneralLinearGroup.map σ.toRingHom g)
  have h3 := dualAut_mul_mapAut (n := n) σ
  have h4 := dualAut_mul_self (n := n) (F := F)
  rw [map_mul, sq, sq, map_mul]
  generalize (conjGL g : MulAut PSLₙ) = A at *
  generalize (dualAut : MulAut PSLₙ) = D at *
  generalize (mapAut σ : MulAut PSLₙ) = S at *
  calc A * D * S * (A * D * S) = A * D * (S * A) * D * S := by group
    _ = A * (D * conjGL (GeneralLinearGroup.map σ.toRingHom g)) * S * D * S := by rw [h1]; group
    _ = A * conjGL (GeneralLinearGroup.inverseTranspose
          (GeneralLinearGroup.map σ.toRingHom g)) * D * (S * D) * S := by rw [h2]; group
    _ = A * conjGL (GeneralLinearGroup.inverseTranspose
          (GeneralLinearGroup.map σ.toRingHom g)) * (D * D) * (S * S) := by rw [← h3]; group
    _ = _ := by rw [h4, mul_one]

end Matrix.ProjectiveSpecialLinearGroup
