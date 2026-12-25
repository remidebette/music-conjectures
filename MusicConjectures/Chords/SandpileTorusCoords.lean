module

public import MusicConjectures.Chords.SandpileTorusNotes

/-!
# H₂, the torus types: coordinates on `J_c / z J_c`

Tools for the notes at the odd levels (torus §4″ of `notes/problems/sandpile-h2-torus.md`).

* **`O = 𝔹/z𝔹`** (`Ob`): a domain, with `ℤ₃`-basis `1, ū` (`exists_coords`, `coords_inj`),
  `ū² = 3ū − 3` (`uO_sq`), the residue `O → F₃` with kernel `ūO` (`resO`, `mem_uSub_one_iff`), and
  `[O : ūᵏO] = 3ᵏ` (`index_uSub`).
* **Coordinates** (`coord`): with `J_c = (x₂, x₁)` the ideal of the level `c`
  (`x₁ = xp(πᶜ)`, `x₂ = xp(πᶜ⁺¹)`), `c₂x₂ + c₁x₁ ↦ (c̄₁ + ūc̄₂, −c̄₂ mod ūᶜ)` is well defined
  (`syz_all`), onto `O × O/ūᶜ` (`coord_surjective`), with kernel `z J_c`
  (`coord_eq_zero_iff`); `x̄ = x̄₁ · (coord x).1` (`mkO_eq_mul_coord`).
* **The step `×3`** (`coordF_three_mul`): if `E ∈ J_a` has coordinates `(α, β)`, then `3E ∈
  J_(a+1)` has `(λα, (1 + δ)(α + ūβ))` with `λ = 3 − ū` and `δ ∈ ūO` depending only on `a`
  (`exists_delta`; `δ = 0` at odd `a`, from `step_level_modules`).
* **The index of `3^r Q_b(N)`** (`index_nsmul_quot_eq`): `3^r [𝔹 : J_b + (3^r)]
  [J_b/zJ_b : n₀Λ + (J_b ∩ (3^r))]`, `Λ = ℤ₃x₂ + ℤ₃x₁`.

Ours (elementary).
-/

@[expose] public section

open PowerSeries AddCommGroup IsLocalRing

namespace Sandpile

namespace CurveRing

/-! ### `O = 𝔹/z𝔹` -/

/-- `O = 𝔹/z𝔹`. -/
def Ob : Type := CurveRing ⧸ Ideal.span {z}

noncomputable instance : CommRing Ob := Ideal.Quotient.commRing _

instance : (Ideal.span {z} : Ideal CurveRing).IsPrime := isPrime_span_z

instance : IsDomain Ob := Ideal.Quotient.isDomain _

noncomputable def mkO : CurveRing →+* Ob := Ideal.Quotient.mk _

noncomputable abbrev uO : Ob := mkO u

/-- The constants `ℤ₃ → O`. -/
noncomputable abbrev cO : ℤ_[3] →+* Ob := mkO.comp constHom

theorem mkO_eq_zero_iff {b : CurveRing} : mkO b = 0 ↔ b ∈ Ideal.span {z} :=
  Ideal.Quotient.eq_zero_iff_mem

theorem mkO_z : mkO z = 0 := mkO_eq_zero_iff.2 (Ideal.mem_span_singleton_self z)

theorem mkO_surjective : Function.Surjective mkO := Ideal.Quotient.mk_surjective

theorem uO_sq : uO ^ 2 = 3 * uO - 3 := by
  have := (mkO_eq_zero_iff).2 u_sq_sub_mem
  simp only [map_sub, map_pow, map_mul, map_ofNat] at this
  exact sub_eq_zero.1 this

theorem uO_mul_three_sub : uO * (3 - uO) = 3 := by linear_combination -uO_sq

theorem isUnit_uO_sub_one : IsUnit (uO - 1) := by
  have h : IsUnit (u - 1 : CurveRing) := (isUnit_iff _).2 (by rw [map_sub, map_one, branchU_u]; simp)
  simpa using h.map mkO

theorem uO_ne_zero : uO ≠ 0 := fun h => u_notMem_span_z ((mkO_eq_zero_iff).1 h)

theorem mkO_v : mkO v = 6 - 2 * uO := by
  have := (mkO_eq_zero_iff).2 v_sub_mem
  simp only [map_sub, map_mul, map_ofNat] at this
  exact sub_eq_zero.1 this

/-- Every element of `O` is `s + t ū`. -/
theorem exists_coords (α : Ob) : ∃ s t : ℤ_[3], α = cO s + cO t * uO := by
  obtain ⟨b, rfl⟩ := mkO_surjective α
  obtain ⟨l₁, l₂, t, rfl⟩ := exists_eq_const_add b
  have hz : mkO (z * t) = 0 := mkO_eq_zero_iff.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self z))
  refine ⟨l₁, l₂, ?_⟩
  rw [map_add, hz, add_zero, map_add, map_mul]
  rfl

theorem coords_unique {s t : ℤ_[3]} (h : cO s + cO t * uO = 0) : s = 0 ∧ t = 0 := by
  apply eq_zero_of_const_add_mem
  rw [← mkO_eq_zero_iff]
  simpa using h

theorem coords_inj {s t s' t' : ℤ_[3]} (h : cO s + cO t * uO = cO s' + cO t' * uO) :
    s = s' ∧ t = t' := by
  have := coords_unique (s := s - s') (t := t - t') (by
    simp only [map_sub]; linear_combination h)
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩

/-- The `ū`-coordinate, as a function. -/
noncomputable def tcoF (α : Ob) : ℤ_[3] := (exists_coords α).choose_spec.choose

theorem tcoF_eq {α : Ob} {s t : ℤ_[3]} (h : α = cO s + cO t * uO) : tcoF α = t := by
  have h' := (exists_coords α).choose_spec.choose_spec
  exact (coords_inj (h'.symm.trans h)).2

/-- The `ū`-coordinate. -/
noncomputable def tco : Ob →+ ℤ_[3] where
  toFun := tcoF
  map_zero' := tcoF_eq (s := 0) (by simp only [map_zero]; ring)
  map_add' α β := by
    obtain ⟨s, t, hα⟩ := exists_coords α
    obtain ⟨s', t', hβ⟩ := exists_coords β
    rw [tcoF_eq hα, tcoF_eq hβ, tcoF_eq (s := s + s')]
    rw [hα, hβ, map_add, map_add]; ring

theorem tco_eq {α : Ob} {s t : ℤ_[3]} (h : α = cO s + cO t * uO) : tco α = t := tcoF_eq h

theorem tco_cO_add (s t : ℤ_[3]) : tco (cO s + cO t * uO) = t := tco_eq rfl

/-! ### Modulo `ū` -/

/-- `𝔹 → F₃`, the constant term. -/
noncomputable abbrev res₀ : CurveRing →+* ZMod 3 := constantCoeff.comp branchU

theorem res₀_z : res₀ z = 0 := by
  obtain ⟨w, hw, -, -⟩ := exists_branchU_z_eq
  simp [res₀, hw]

/-- `O → F₃ = O/ū`. -/
noncomputable def resO : Ob →+* ZMod 3 :=
  Ideal.Quotient.lift (Ideal.span {z}) res₀ fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, res₀_z, mul_zero]

@[simp] theorem resO_mkO (b : CurveRing) : resO (mkO b) = constantCoeff (branchU b) :=
  Ideal.Quotient.lift_mk _ _ _

@[simp] theorem resO_uO : resO uO = 0 := by
  rw [resO_mkO, branchU_u, constantCoeff_X]

@[simp] theorem resO_cO (l : ℤ_[3]) : resO (cO l) = red l := by
  rw [RingHom.comp_apply, resO_mkO, constHom_apply, branchU_const, constantCoeff_C]

theorem resO_surjective : Function.Surjective resO := fun x => by
  obtain ⟨l, rfl⟩ := ZMod.ringHom_surjective red x
  exact ⟨cO l, resO_cO l⟩

/-- `ū^k O`, as a subgroup. -/
noncomputable def uSub (k : ℕ) : AddSubgroup Ob := (AddMonoidHom.mulLeft (uO ^ k)).range

theorem mem_uSub {k : ℕ} {x : Ob} : x ∈ uSub k ↔ ∃ y, uO ^ k * y = x := Iff.rfl

theorem mem_uSub_one_iff {α : Ob} : α ∈ uSub 1 ↔ resO α = 0 := by
  rw [mem_uSub]
  constructor
  · rintro ⟨c, rfl⟩
    rw [map_mul, map_pow, resO_uO, zero_pow one_ne_zero, zero_mul]
  · intro h
    obtain ⟨s, t, rfl⟩ := exists_coords α
    simp only [map_add, map_mul, resO_cO, resO_uO, mul_zero, add_zero] at h
    obtain ⟨s', rfl⟩ := exists_eq_three_mul h
    refine ⟨(3 - uO) * cO s' + cO t, ?_⟩
    simp only [map_mul, map_ofNat, pow_one]
    linear_combination cO s' * uO_mul_three_sub

theorem index_uSub_one : (uSub 1).index = 3 := by
  have hk : resO.toAddMonoidHom.ker = uSub 1 := by
    ext α; rw [mem_uSub_one_iff]; rfl
  have hr : resO.toAddMonoidHom.range = ⊤ := AddMonoidHom.range_eq_top.2 resO_surjective
  rw [← hk, AddSubgroup.index_ker, hr, AddSubgroup.card_top, Nat.card_zmod]

theorem uSub_succ_le (k : ℕ) : uSub (k + 1) ≤ uSub k := by
  rintro _ ⟨y, rfl⟩
  exact ⟨uO * y, by simp only [AddMonoidHom.coe_mulLeft]; ring⟩

theorem uSub_le {k l : ℕ} (h : k ≤ l) : uSub l ≤ uSub k := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih => exact (uSub_succ_le l).trans ih

theorem index_uSub (k : ℕ) : (uSub k).index = 3 ^ k := by
  induction k with
  | zero =>
    have : uSub 0 = ⊤ := by
      ext x; simp only [AddSubgroup.mem_top, iff_true]; exact ⟨x, by simp⟩
    rw [this, AddSubgroup.index_top, pow_zero]
  | succ k ih =>
    rw [← AddSubgroup.relIndex_mul_index (uSub_succ_le k), ih, Nat.pow_succ']
    congr 1
    have hinj : Function.Injective (AddMonoidHom.mulLeft (uO ^ k)) :=
      fun a b h => mul_left_cancel₀ (pow_ne_zero k uO_ne_zero) h
    have h1 : (uSub 1).map (AddMonoidHom.mulLeft (uO ^ k)) = uSub (k + 1) := by
      rw [uSub, ← AddMonoidHom.range_comp]
      congr 1
      ext x; simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft]; ring
    have h2 : (⊤ : AddSubgroup Ob).map (AddMonoidHom.mulLeft (uO ^ k)) = uSub k := by
      rw [← AddMonoidHom.range_eq_map]; rfl
    rw [← h1, ← h2, AddSubgroup.relIndex_map_map_of_injective _ _ hinj,
      AddSubgroup.relIndex_top_right, index_uSub_one]

/-! ### `T_c = O/ū^c` and the coordinates on `J_c/zJ_c` -/

/-- `O/ū^c`, as a group. -/
abbrev Tq (c : ℕ) : Type := Ob ⧸ uSub c

noncomputable abbrev projT (c : ℕ) : Ob →+ Tq c := QuotientAddGroup.mk' (uSub c)

theorem projT_eq_zero_iff {c : ℕ} {α : Ob} : projT c α = 0 ↔ α ∈ uSub c :=
  QuotientAddGroup.eq_zero_iff α

theorem projT_surjective (c : ℕ) : Function.Surjective (projT c) :=
  QuotientAddGroup.mk'_surjective _

/-- Multiplication by `r ∈ O` on `O/ū^c`. -/
noncomputable def mulT (c : ℕ) (r : Ob) : Tq c →+ Tq c :=
  QuotientAddGroup.map _ _ (AddMonoidHom.mulLeft r) (by
    rintro _ ⟨y, rfl⟩
    exact ⟨r * y, by simp only [AddMonoidHom.coe_mulLeft]; ring⟩)

@[simp] theorem mulT_projT (c : ℕ) (r α : Ob) : mulT c r (projT c α) = projT c (r * α) := rfl

/-- Multiplication by `ū`, `O/ū^c → O/ū^(c+1)`. -/
noncomputable def shiftT (c : ℕ) : Tq c →+ Tq (c + 1) :=
  QuotientAddGroup.map _ _ (AddMonoidHom.mulLeft uO) (by
    rintro _ ⟨y, rfl⟩
    exact ⟨y, by simp only [AddMonoidHom.coe_mulLeft]; ring⟩)

@[simp] theorem shiftT_projT (c : ℕ) (α : Ob) : shiftT c (projT c α) = projT (c + 1) (uO * α) := rfl

/-- `x₁` of the level `c`: `x̄p(π^c)`. -/
noncomputable abbrev xA (c : ℕ) : CurveRing := xp (mulPiPow c (1, 0))

/-- `x₂` of the level `c`: `x̄p(π^(c+1))`. -/
noncomputable abbrev xB (c : ℕ) : CurveRing := xp (mulPiPow c (2, -1))

/-- `J_c = I'_c = (x₂, x₁)`. -/
noncomputable abbrev Jc (c : ℕ) : Ideal CurveRing := Ideal.span {xB c, xA c}

theorem idealOf_level (c : ℕ) : idealOf (level c) = Jc c := by
  rw [level_eq, idealOf_closure_pair]

theorem xp_mem_Jc {c : ℕ} {φ : ℤ × ℤ} (h : φ ∈ level c) : xp φ ∈ Jc c := by
  rw [← idealOf_level]; exact Ideal.subset_span ⟨φ, h, rfl⟩

theorem mkO_xA (c : ℕ) : mkO (xA c) = uO ^ c * (uO - 1) := by
  have h := (mkO_eq_zero_iff).2 (xp_mulPiPow_sub_mem c (1, 0))
  rw [xp_one_zero, map_sub, map_mul, map_pow, map_sub, map_one] at h
  exact sub_eq_zero.1 h

theorem mkO_xB (c : ℕ) : mkO (xB c) = uO * mkO (xA c) := by
  have h := (mkO_eq_zero_iff).2 (xp_level_two_neg_one c)
  rw [map_sub, map_mul] at h
  exact sub_eq_zero.1 h

theorem mkO_xA_ne_zero (c : ℕ) : mkO (xA c) ≠ 0 := by
  rw [mkO_xA]
  exact mul_ne_zero (pow_ne_zero _ uO_ne_zero) isUnit_uO_sub_one.ne_zero

theorem projT_mul_xA (c : ℕ) (r : Ob) : projT c (mkO (xA c) * r) = 0 :=
  projT_eq_zero_iff.2 ⟨(uO - 1) * r, by
    show uO ^ c * ((uO - 1) * r) = _
    rw [mkO_xA]; ring⟩

/-- The relations of `x₂, x₁` at every level (at level 0, `x₁` is a unit). -/
theorem syz_all (c : ℕ) {c₂ c₁ : CurveRing} (h : c₂ * xB c + c₁ * xA c = 0) :
    ∃ r, c₂ = r * xA c ∧ c₁ = -(r * xB c) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have hu : IsUnit (xA 0) := by
      have : xA 0 = u - 1 := by simp [xA, mulPiPow, xp_one_zero]
      rw [this, isUnit_iff, map_sub, map_one, branchU_u]; simp
    obtain ⟨ι, hι⟩ := hu.exists_left_inv
    refine ⟨c₂ * ι, by linear_combination -c₂ * hι, ?_⟩
    linear_combination ι * h - c₁ * hι
  · exact syz_level hc c₂ c₁ h

/-- The coordinates of `c₂ x₂ + c₁ x₁` in `J_c/zJ_c ≅ O ⊕ O/ū^c`. -/
noncomputable def coordOf (c : ℕ) (c₂ c₁ : CurveRing) : Ob × Tq c :=
  (mkO c₁ + uO * mkO c₂, -projT c (mkO c₂))

theorem coordOf_eq {c : ℕ} {c₂ c₁ c₂' c₁' : CurveRing}
    (h : c₂ * xB c + c₁ * xA c = c₂' * xB c + c₁' * xA c) :
    coordOf c c₂ c₁ = coordOf c c₂' c₁' := by
  obtain ⟨r, h₂, h₁⟩ := syz_all c (c₂ := c₂ - c₂') (c₁ := c₁ - c₁') (by linear_combination h)
  have e₂ : c₂ = c₂' + r * xA c := by linear_combination h₂
  have e₁ : c₁ = c₁' - r * xB c := by linear_combination h₁
  simp only [coordOf, e₂, e₁, map_add, map_sub, map_mul, mkO_xB, Prod.mk.injEq]
  refine ⟨by ring, ?_⟩
  rw [mul_comm (mkO r), projT_mul_xA, add_zero]

theorem exists_coeffs {c : ℕ} {E : CurveRing} (h : E ∈ Jc c) :
    ∃ c₂ c₁, c₂ * xB c + c₁ * xA c = E := Ideal.mem_span_pair.1 h

open Classical in
/-- The coordinates on `J_c`. -/
noncomputable def coordF (c : ℕ) (E : CurveRing) : Ob × Tq c :=
  if h : E ∈ Jc c then coordOf c (exists_coeffs h).choose (exists_coeffs h).choose_spec.choose
  else 0

theorem coordF_eq {c : ℕ} {E c₂ c₁ : CurveRing} (h : c₂ * xB c + c₁ * xA c = E) :
    coordF c E = coordOf c c₂ c₁ := by
  have hE : E ∈ Jc c := h ▸ Ideal.mem_span_pair.2 ⟨c₂, c₁, rfl⟩
  rw [coordF, dite_eq_left_of_eq_true (eq_true hE)]
  exact coordOf_eq ((exists_coeffs hE).choose_spec.choose_spec.trans h.symm)

/-- **The coordinates** `J_c → O ⊕ O/ū^c`, with kernel `z J_c`. -/
noncomputable def coord (c : ℕ) : (Jc c).toAddSubgroup →+ Ob × Tq c where
  toFun E := coordF c E
  map_zero' := by
    rw [coordF_eq (c₂ := 0) (c₁ := 0) (by simp)]
    simp [coordOf]
  map_add' E F := by
    obtain ⟨a, b, ha⟩ := exists_coeffs E.2
    obtain ⟨a', b', ha'⟩ := exists_coeffs F.2
    simp only [AddSubgroup.coe_add]
    rw [coordF_eq ha, coordF_eq ha', coordF_eq (c₂ := a + a') (c₁ := b + b') (by
      rw [← ha, ← ha']; ring)]
    simp only [coordOf, map_add, Prod.mk_add_mk, neg_add]
    refine Prod.ext ?_ rfl
    simp only; ring

theorem coord_eq {c : ℕ} (E : (Jc c).toAddSubgroup) {c₂ c₁ : CurveRing}
    (h : c₂ * xB c + c₁ * xA c = E) : coord c E = coordOf c c₂ c₁ := coordF_eq h

theorem mem_Jc_of_eq {c : ℕ} {c₂ c₁ : CurveRing} : c₂ * xB c + c₁ * xA c ∈ (Jc c).toAddSubgroup :=
  Ideal.mem_span_pair.2 ⟨c₂, c₁, rfl⟩

theorem coord_mk {c : ℕ} (c₂ c₁ : CurveRing) :
    coord c ⟨c₂ * xB c + c₁ * xA c, mem_Jc_of_eq⟩ = coordOf c c₂ c₁ := coord_eq _ rfl

theorem coord_surjective (c : ℕ) : Function.Surjective (coord c) := by
  rintro ⟨α, β⟩
  obtain ⟨a, rfl⟩ := mkO_surjective α
  obtain ⟨β', rfl⟩ := projT_surjective c β
  obtain ⟨b, rfl⟩ := mkO_surjective β'
  refine ⟨⟨(-b) * xB c + (a + u * b) * xA c, mem_Jc_of_eq⟩, ?_⟩
  rw [coord_mk]
  simp only [coordOf, map_neg, map_add, map_mul, neg_neg, Prod.mk.injEq, and_true]
  ring

/-- The value of an element of `J_c` is `x̄₁` times its first coordinate. -/
theorem mkO_eq_mul_coord {c : ℕ} (E : (Jc c).toAddSubgroup) :
    mkO E = mkO (xA c) * (coord c E).1 := by
  obtain ⟨a, b, ha⟩ := exists_coeffs E.2
  rw [coord_eq E ha, ← ha]
  simp only [coordOf, map_add, map_mul, mkO_xB]; ring

/-- **The kernel of the coordinates is `z J_c`.** -/
theorem coord_eq_zero_iff {c : ℕ} (E : (Jc c).toAddSubgroup) :
    coord c E = 0 ↔ ∃ w ∈ Jc c, (E : CurveRing) = z * w := by
  obtain ⟨a, b, ha⟩ := exists_coeffs E.2
  rw [coord_eq E ha]
  constructor
  · intro h
    simp only [coordOf, Prod.mk_eq_zero, neg_eq_zero, projT_eq_zero_iff] at h
    obtain ⟨h₁, y, hy⟩ := h
    replace hy : uO ^ c * y = mkO a := hy
    obtain ⟨y', rfl⟩ := mkO_surjective y
    have hu : IsUnit (u - 1 : CurveRing) := (isUnit_iff _).2 (by rw [map_sub, map_one, branchU_u]; simp)
    obtain ⟨ι, hι⟩ := hu.exists_left_inv
    set w := ι * y'
    have ea : mkO a = mkO (xA c * w) := by
      rw [← hy, map_mul, mkO_xA, map_mul]
      have : mkO ι * (uO - 1) = 1 := by
        have := congrArg mkO hι
        rwa [map_mul, map_sub, map_one] at this
      linear_combination (-(uO ^ c * mkO y')) * this
    have eb : mkO b = mkO (-(xB c * w)) := by
      rw [map_neg, map_mul, mkO_xB, mul_assoc, ← map_mul, ← ea]
      linear_combination h₁
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.1
      ((mkO_eq_zero_iff (b := a - xA c * w)).1 (by rw [map_sub, ea, sub_self]))
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1
      ((mkO_eq_zero_iff (b := b - -(xB c * w))).1 (by rw [map_sub, eb, sub_self]))
    refine ⟨p * xB c + q * xA c, Ideal.mem_span_pair.2 ⟨p, q, rfl⟩, ?_⟩
    linear_combination (-1 : CurveRing) * ha - xB c * hp - xA c * hq
  · rintro ⟨w, hw, hE⟩
    obtain ⟨a', b', ha'⟩ := exists_coeffs hw
    have := coordOf_eq (c := c) (c₂ := a) (c₁ := b) (c₂' := z * a') (c₁' := z * b')
      (by rw [ha, hE, ← ha']; ring)
    rw [this]
    simp [coordOf, map_mul, mkO_z]

/-! ### Calculus of the coordinates -/

theorem coordF_add {c : ℕ} {E F : CurveRing} (hE : E ∈ Jc c) (hF : F ∈ Jc c) :
    coordF c (E + F) = coordF c E + coordF c F :=
  (coord c).map_add ⟨E, hE⟩ ⟨F, hF⟩

theorem coordF_zero (c : ℕ) : coordF c 0 = 0 := (coord c).map_zero

theorem coordF_neg {c : ℕ} {E : CurveRing} (hE : E ∈ Jc c) : coordF c (-E) = -coordF c E :=
  (coord c).map_neg ⟨E, hE⟩

theorem coordF_sub {c : ℕ} {E F : CurveRing} (hE : E ∈ Jc c) (hF : F ∈ Jc c) :
    coordF c (E - F) = coordF c E - coordF c F :=
  (coord c).map_sub ⟨E, hE⟩ ⟨F, hF⟩

theorem coordF_mul {c : ℕ} (r : CurveRing) {E : CurveRing} (hE : E ∈ Jc c) :
    coordF c (r * E) = (mkO r * (coordF c E).1, mulT c (mkO r) (coordF c E).2) := by
  obtain ⟨a, b, ha⟩ := exists_coeffs hE
  rw [coordF_eq ha, coordF_eq (c₂ := r * a) (c₁ := r * b) (by rw [← ha]; ring)]
  simp only [coordOf, map_mul, map_neg, mulT_projT, Prod.mk.injEq, and_true]
  ring

theorem coordF_z_mul {c : ℕ} {E : CurveRing} (hE : E ∈ Jc c) : coordF c (z * E) = 0 := by
  obtain ⟨a, b, ha⟩ := exists_coeffs hE
  rw [coordF_eq (c₂ := z * a) (c₁ := z * b) (by rw [← ha]; ring)]
  simp [coordOf, mkO_z]

theorem coordF_xA (c : ℕ) : coordF c (xA c) = (1, 0) := by
  rw [coordF_eq (c₂ := 0) (c₁ := 1) (by ring)]
  simp [coordOf]

theorem coordF_xB (c : ℕ) : coordF c (xB c) = (uO, -projT c 1) := by
  rw [coordF_eq (c₂ := 1) (c₁ := 0) (by ring)]
  simp [coordOf]

theorem xA_mem (c : ℕ) : xA c ∈ Jc c := Ideal.subset_span (by simp)

theorem xB_mem (c : ℕ) : xB c ∈ Jc c := Ideal.subset_span (by simp)

/-- `φ ↦ coord(xp φ)` is additive on the level. -/
theorem coordF_xp_add {c : ℕ} {φ ψ : ℤ × ℤ} (hφ : φ ∈ level c) (hψ : ψ ∈ level c) :
    coordF c (xp (φ + ψ)) = coordF c (xp φ) + coordF c (xp ψ) := by
  have h1 := xp_mem_Jc hφ
  have h2 := xp_mem_Jc hψ
  rw [xp_add, mul_assoc, coordF_add ((Jc c).add_mem h1 h2)
    (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ h2)), coordF_add h1 h2,
    coordF_z_mul (Ideal.mul_mem_left _ _ h2), add_zero]

theorem coordF_xp_neg {c : ℕ} {φ : ℤ × ℤ} (hφ : φ ∈ level c) :
    coordF c (xp (-φ)) = -coordF c (xp φ) := by
  have := coordF_xp_add hφ (neg_mem hφ)
  rw [add_neg_cancel, xp_zero, coordF_zero] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem coordF_xp_sub {c : ℕ} {φ ψ : ℤ × ℤ} (hφ : φ ∈ level c) (hψ : ψ ∈ level c) :
    coordF c (xp (φ - ψ)) = coordF c (xp φ) - coordF c (xp ψ) := by
  rw [sub_eq_add_neg, coordF_xp_add hφ (neg_mem hψ), coordF_xp_neg hψ, sub_eq_add_neg]

theorem coordF_xp_three {c : ℕ} {φ : ℤ × ℤ} (hφ : φ ∈ level c) :
    coordF c (xp (3 • φ)) = 3 • coordF c (xp φ) := by
  have h2 : (2 • φ) ∈ level c := nsmul_mem hφ 2
  rw [show 3 • φ = 2 • φ + φ by rw [succ_nsmul], coordF_xp_add h2 hφ,
    show 2 • φ = φ + φ by rw [two_nsmul], coordF_xp_add hφ hφ]
  abel

theorem mulPiPow_mem_level (c : ℕ) (e : ℤ × ℤ) : mulPiPow c e ∈ level c :=
  mem_level_iff.2 ⟨e, rfl⟩

theorem mulPiPow_succ_one_zero (a : ℕ) : mulPiPow (a + 1) (1, 0) = mulPiPow a (2, -1) := by
  rw [mulPiPow_succ_apply]; rfl

theorem xA_succ (a : ℕ) : xA (a + 1) = xB a := by
  simp only [xA, xB, mulPiPow_succ_one_zero]

theorem three_smul_mulPiPow (a : ℕ) :
    3 • mulPiPow a (1, 0) = 3 • mulPiPow (a + 1) (1, 0) - mulPiPow (a + 1) (2, -1) := by
  rw [mulPiPow_succ_apply, mulPiPow_succ_apply, ← map_nsmul, ← map_nsmul, ← map_sub]
  congr 1

/-- `y = xp(3π^a)` has coordinates `(3 − ū, 1)` at level `a + 1`. -/
theorem coordF_y (a : ℕ) : coordF (a + 1) (xp (3 • mulPiPow a (1, 0))) = (3 - uO, projT (a + 1) 1) := by
  rw [three_smul_mulPiPow, coordF_xp_sub (nsmul_mem (mulPiPow_mem_level _ _) 3)
    (mulPiPow_mem_level _ _), coordF_xp_three (mulPiPow_mem_level _ _)]
  change 3 • coordF (a + 1) (xA (a + 1)) - coordF (a + 1) (xB (a + 1)) = _
  rw [coordF_xA, coordF_xB]
  refine Prod.ext ?_ ?_ <;> simp

/-- `J_{a+1} = (x₂, y)`. -/
theorem Jc_succ_eq (a : ℕ) : Jc (a + 1) = Ideal.span {xB a, xp (3 • mulPiPow a (1, 0))} := by
  rw [← idealOf_level, level_succ_eq, idealOf_closure_pair]

theorem y_mem (a : ℕ) : xp (3 • mulPiPow a (1, 0)) ∈ Jc (a + 1) := by
  rw [Jc_succ_eq]; exact Ideal.subset_span (by simp)

theorem three_mul_xA_mem {a : ℕ} (ha : 1 ≤ a) : 3 * xA a ∈ Jc (a + 1) := by
  rw [Jc_succ_eq]; exact three_mul_xp_mem_level ha

/-- `D = 3x₁ − y`, of value `0`. -/
noncomputable abbrev Dc (a : ℕ) : CurveRing := 3 * xA a - xp (3 • mulPiPow a (1, 0))

theorem Dc_mem {a : ℕ} (ha : 1 ≤ a) : Dc a ∈ Jc (a + 1) := (Jc _).sub_mem (three_mul_xA_mem ha) (y_mem a)

theorem Dc_eq (a : ℕ) : Dc a = -(z * (xA a * (3 * xA a + z * xA a ^ 2))) := by
  rw [Dc, xp_three_mul]; ring

theorem mkO_eq_zero_of_coord {c : ℕ} {E : CurveRing} (hE : E ∈ Jc c) (h : mkO E = 0) :
    (coordF c E).1 = 0 := by
  have := mkO_eq_mul_coord (c := c) ⟨E, hE⟩
  rw [h] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (mkO_xA_ne_zero c)

theorem coordF_Dc_fst {a : ℕ} (ha : 1 ≤ a) : (coordF (a + 1) (Dc a)).1 = 0 :=
  mkO_eq_zero_of_coord (Dc_mem ha) (by
    rw [Dc_eq, map_neg, map_mul, mkO_z, zero_mul, neg_zero])

theorem three_smul_coordF_Dc {a : ℕ} (ha : 1 ≤ a) : 3 • coordF (a + 1) (Dc a) = 0 := by
  have h3 : (3 : CurveRing) * Dc a = z * -((3 * xA a) * (3 * xA a + z * xA a ^ 2)) := by
    rw [Dc_eq]; ring
  have := (coord (a + 1)).map_nsmul 3 (⟨Dc a, Dc_mem ha⟩ : (Jc (a + 1)).toAddSubgroup)
  change _ = 3 • coordF (a + 1) (Dc a) at this
  rw [← this]
  have h' : (3 : CurveRing) * Dc a = 3 • Dc a := by rw [nsmul_eq_mul]; norm_num
  change coordF (a + 1) (3 • Dc a) = 0
  rw [← h', h3, coordF_z_mul (neg_mem (Ideal.mul_mem_right _ _ (three_mul_xA_mem ha)))]

theorem coordF_Dc_of_odd {a : ℕ} (ha : 1 ≤ a) (hodd : Odd a) : coordF (a + 1) (Dc a) = 0 := by
  obtain ⟨A, B, hA, hB, h⟩ := (step_level_modules ha).2 hodd
  obtain ⟨A', rfl⟩ := Ideal.mem_span_singleton'.1 hA
  obtain ⟨B', hB'⟩ := Ideal.mem_span_singleton'.1 hB
  have : Dc a = z * (A' * xA (a + 1) + B' * xp (3 • mulPiPow a (1, 0))) := by
    rw [Dc, xA_succ]
    linear_combination h - xp (3 • mulPiPow a (1, 0)) * hB'
  rw [this]
  exact coordF_z_mul ((Jc _).add_mem (Ideal.mul_mem_left _ _ (xA_mem _))
    (Ideal.mul_mem_left _ _ (y_mem a)))

theorem uO_sq_eq : uO ^ 2 = 3 * (uO - 1) := by linear_combination uO_sq

/-- The correction `δ ∈ ūO` of the step at level `a`: `D` has coordinates `(0, δ)`. -/
theorem exists_delta {a : ℕ} (ha : 1 ≤ a) :
    ∃ δ, δ ∈ uSub 1 ∧ (coordF (a + 1) (Dc a)).2 = projT (a + 1) δ := by
  rcases Nat.even_or_odd a with he | ho
  · obtain ⟨k, rfl⟩ : ∃ k, a = k + 2 := ⟨a - 2, by obtain ⟨m, hm⟩ := he; omega⟩
    obtain ⟨δ₀, hδ⟩ := projT_surjective _ (coordF (k + 2 + 1) (Dc (k + 2))).2
    have h3 := congrArg Prod.snd (three_smul_coordF_Dc ha)
    rw [Prod.smul_snd, ← hδ, ← map_nsmul, Prod.snd_zero, projT_eq_zero_iff] at h3
    obtain ⟨y, hy⟩ := h3
    replace hy : uO ^ (k + 3) * y = 3 * δ₀ := by
      have := hy
      simp only [AddMonoidHom.coe_mulLeft, nsmul_eq_mul, Nat.cast_ofNat] at this
      exact this
    have e : δ₀ = uO * (uO ^ k * (uO - 1) * y) := by
      refine mul_left_cancel₀ (pow_ne_zero 2 uO_ne_zero) ?_
      linear_combination (-(uO - 1)) * hy + δ₀ * uO_sq_eq
    exact ⟨δ₀, ⟨uO ^ k * (uO - 1) * y, by rw [e]; simp⟩, hδ.symm⟩
  · exact ⟨0, zero_mem _, by rw [coordF_Dc_of_odd ha ho, map_zero]; rfl⟩

theorem mulT_zero_apply (c : ℕ) (r : Ob) : mulT c r 0 = 0 := map_zero _

/-- **The step `×3`**: `coord_{a+1}(3E) = (λα, (1 + δ)(α + ūβ))` where `coord_a E = (α, β)`. -/
theorem coordF_three_mul {a : ℕ} (ha : 1 ≤ a) {δ : Ob}
    (hδ : (coordF (a + 1) (Dc a)).2 = projT (a + 1) δ) {E : CurveRing} (hE : E ∈ Jc a)
    {α β : Ob} (h : coordF a E = (α, projT a β)) :
    coordF (a + 1) (3 * E) = ((3 - uO) * α, projT (a + 1) ((1 + δ) * (α + uO * β))) := by
  obtain ⟨c₂, c₁, hc⟩ := exists_coeffs hE
  rw [coordF_eq hc] at h
  simp only [coordOf, Prod.mk.injEq] at h
  obtain ⟨hα, hβ⟩ := h
  have hw : projT a (β + mkO c₂) = 0 := by rw [map_add, ← hβ, neg_add_cancel]
  obtain ⟨w, hw⟩ := projT_eq_zero_iff.1 hw
  replace hw : uO ^ a * w = β + mkO c₂ := hw
  have e3 : 3 * E = (3 * c₂) * xA (a + 1) + c₁ * xp (3 • mulPiPow a (1, 0)) + c₁ * Dc a := by
    rw [← hc, xA_succ, Dc]; ring
  have m1 : (3 * c₂) * xA (a + 1) ∈ Jc (a + 1) := Ideal.mul_mem_left _ _ (xA_mem _)
  have m2 : c₁ * xp (3 • mulPiPow a (1, 0)) ∈ Jc (a + 1) := Ideal.mul_mem_left _ _ (y_mem a)
  have m3 : c₁ * Dc a ∈ Jc (a + 1) := Ideal.mul_mem_left _ _ (Dc_mem ha)
  rw [e3, coordF_add ((Jc _).add_mem m1 m2) m3, coordF_add m1 m2, coordF_mul _ (xA_mem _),
    coordF_mul _ (y_mem a), coordF_mul _ (Dc_mem ha), coordF_xA, coordF_y, coordF_Dc_fst ha, hδ]
  simp only [mulT_zero_apply, mulT_projT, Prod.mk_add_mk, add_zero, zero_add, mul_zero, mul_one,
    map_mul, map_ofNat, Prod.mk.injEq]
  constructor
  · rw [← hα]; linear_combination (-(mkO c₂)) * uO_mul_three_sub
  · rw [← map_add, ← sub_eq_zero, ← map_sub, projT_eq_zero_iff]
    refine ⟨-((1 + δ) * w), ?_⟩
    show uO ^ (a + 1) * -((1 + δ) * w) = _
    rw [← hα]
    linear_combination (-(uO * (1 + δ))) * hw

/-! ### The index of `3^r Q_b(N)` through the coordinates -/

/-- `x ↦ k x` on a subgroup. -/
noncomputable abbrev mulSub (k : CurveRing) (H : AddSubgroup CurveRing) : AddSubgroup CurveRing :=
  H.map (AddMonoidHom.mulLeft k)

/-- `n₀Λ + zJ = x₂ N + x₁ N` at level `b`. -/
noncomputable def Lpre (n₀ : CurveRing) (b : ℕ) : AddSubgroup CurveRing :=
  ((lineSub n₀).prod (lineSub n₀)).map
    ((AddMonoidHom.mulLeft (xB b)).comp (AddMonoidHom.fst _ _) +
      (AddMonoidHom.mulLeft (xA b)).comp (AddMonoidHom.snd _ _))

theorem mem_Lpre {n₀ : CurveRing} {b : ℕ} {x : CurveRing} :
    x ∈ Lpre n₀ b ↔ ∃ a ∈ lineSub n₀, ∃ c ∈ lineSub n₀, xB b * a + xA b * c = x := by
  simp only [Lpre, AddSubgroup.mem_map, AddSubgroup.mem_prod, Prod.exists, AddMonoidHom.add_apply,
    AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd,
    Function.comp_apply]
  constructor
  · rintro ⟨a, c, ⟨ha, hc⟩, rfl⟩; exact ⟨a, ha, c, hc, rfl⟩
  · rintro ⟨a, ha, c, hc, rfl⟩; exact ⟨a, c, ⟨ha, hc⟩, rfl⟩

theorem Lpre_le (n₀ : CurveRing) (b : ℕ) : Lpre n₀ b ≤ (Jc b).toAddSubgroup := by
  intro x hx
  obtain ⟨a, -, c, -, rfl⟩ := mem_Lpre.1 hx
  exact (Jc b).add_mem (Ideal.mul_mem_right _ _ (xB_mem b)) (Ideal.mul_mem_right _ _ (xA_mem b))

theorem levelSub_eq_map (n₀ : CurveRing) (b : ℕ) :
    levelSub n₀ (level b) = mulSub z (Lpre n₀ b) := by
  rw [level_eq, levelSub_closure_pair]
  ext x
  simp only [mem_pairSub, AddSubgroup.mem_map, mem_Lpre, AddMonoidHom.coe_mulLeft]
  constructor
  · rintro ⟨a, ha, c, hc, rfl⟩; exact ⟨_, ⟨a, ha, c, hc, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨a, ha, c, hc, rfl⟩, rfl⟩; exact ⟨a, ha, c, hc, by ring⟩

/-- `z𝔹` as a subgroup. -/
noncomputable abbrev Zs : AddSubgroup CurveRing := (Ideal.span {z}).toAddSubgroup

theorem Zs_eq : Zs = mulSub z ⊤ := by
  ext x
  simp only [Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton', AddSubgroup.mem_map,
    AddSubgroup.mem_top, true_and, AddMonoidHom.coe_mulLeft]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, mul_comm _ _⟩
  · rintro ⟨a, rfl⟩; exact ⟨a, mul_comm _ _⟩

theorem Zs_le_lineSub (n₀ : CurveRing) : Zs ≤ lineSub n₀ := fun _ hx => mem_lineSub_of_mem_span hx

theorem mem_span_z_of_pow_mul {r : ℕ} {n : CurveRing} (h : 3 ^ r * n ∈ Ideal.span {z}) :
    n ∈ Ideal.span {z} :=
  (isPrime_span_z.mem_or_mem h).resolve_left fun h3 =>
    three_notMem_span_z (isPrime_span_z.mem_of_pow_mem r h3)

variable {n₀ : CurveRing} (hn₀ : n₀ = 1 ∨ n₀ = v)
include hn₀

/-- `[N : z𝔹 + 3^r N] = 3^r`. -/
theorem relIndex_Zs_sup (r : ℕ) :
    (Zs ⊔ mulSub (3 ^ r) (lineSub n₀)).relIndex (lineSub n₀) = 3 ^ r := by
  have hc : (Zs ⊔ mulSub (3 ^ r) (lineSub n₀)).addSubgroupOf (lineSub n₀) =
      (nsmulSubgroup ℤ_[3] (3 ^ r)).comap (value hn₀) := by
    ext ⟨x, hx⟩
    simp only [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_comap, mem_nsmulSubgroup_iff]
    constructor
    · intro h
      obtain ⟨y, hy, _, ⟨n, hn, rfl⟩, hxy⟩ := AddSubgroup.mem_sup.1 h
      refine ⟨value hn₀ ⟨n, hn⟩, ?_⟩
      have hy' : y ∈ lineSub n₀ := Zs_le_lineSub n₀ hy
      have e : (⟨x, hx⟩ : lineSub n₀) = ⟨y, hy'⟩ + 3 ^ r • ⟨n, hn⟩ := by
        ext; simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, nsmul_eq_mul, ← hxy]
        simp
      rw [e, map_add, map_nsmul, value_eq hn₀ (l := 0) (b := ⟨y, hy'⟩) (by simpa using hy),
        zero_add]
    · rintro ⟨l, hl⟩
      have hs := value_spec hn₀ ⟨x, hx⟩
      rw [← hl] at hs
      refine AddSubgroup.mem_sup.2 ⟨_, hs, _, ⟨constHom l * n₀, (lineConst n₀ l).2, rfl⟩, ?_⟩
      simp only [AddMonoidHom.coe_mulLeft, nsmul_eq_mul, map_mul, map_natCast]
      push_cast; ring
  have hs : Function.Surjective (value hn₀) := fun l => ⟨lineConst n₀ l, value_lineConst hn₀ l⟩
  rw [AddSubgroup.relIndex, hc, AddSubgroup.index_comap_of_surjective _ hs,
    index_nsmulSubgroup_padicInt]

omit hn₀ in
theorem levelSub_le_Zs (b : ℕ) : levelSub n₀ (level b) ≤ Zs := by
  rw [levelSub_eq_map, Zs_eq]; exact AddSubgroup.map_mono le_top

omit hn₀ in
theorem levelSub_le_lineSub' (b : ℕ) : levelSub n₀ (level b) ≤ lineSub n₀ :=
  (levelSub_le_Zs b).trans (Zs_le_lineSub n₀)

omit hn₀ in
theorem mulSub_le_lineSub (r : ℕ) : mulSub (3 ^ r) (lineSub n₀) ≤ lineSub n₀ := by
  rintro _ ⟨n, hn, rfl⟩
  simpa [nsmul_eq_mul] using (lineSub n₀).nsmul_mem hn (3 ^ r)

omit hn₀ in
/-- `|Q/3^r Q| = [N : L + 3^r N]`. -/
theorem index_nsmul_eq_relIndex (b r : ℕ) :
    (nsmulSubgroup (Quot n₀ (level b)) (3 ^ r)).index =
      (levelSub n₀ (level b) ⊔ mulSub (3 ^ r) (lineSub n₀)).relIndex (lineSub n₀) := by
  rw [index_nsmulSubgroup_eq_sup (QuotientAddGroup.mk' _) (QuotientAddGroup.mk'_surjective _),
    QuotientAddGroup.ker_mk', AddSubgroup.relIndex]
  congr 1
  ext ⟨x, hx⟩
  simp only [AddSubgroup.mem_addSubgroupOf]
  constructor
  · intro h
    obtain ⟨a, ha, c, hc, hac⟩ := AddSubgroup.mem_sup.1 h
    have e : x = (a : CurveRing) + c := by rw [← AddSubgroup.coe_add, hac]
    rw [e]
    obtain ⟨d, rfl⟩ := mem_nsmulSubgroup_iff.1 hc
    refine AddSubgroup.add_mem_sup (AddSubgroup.mem_addSubgroupOf.1 ha) ⟨d, d.2, ?_⟩
    simp [nsmul_eq_mul]
  · intro h
    obtain ⟨l, hl, _, ⟨n, hn, rfl⟩, hx'⟩ := AddSubgroup.mem_sup.1 h
    have e : (⟨x, hx⟩ : lineSub n₀) = ⟨l, levelSub_le_lineSub' b hl⟩ + 3 ^ r • ⟨n, hn⟩ := by
      ext; simp [← hx', nsmul_eq_mul]
    rw [e]
    exact AddSubgroup.add_mem_sup (AddSubgroup.mem_addSubgroupOf.2 hl)
      (mem_nsmulSubgroup_iff.2 ⟨⟨n, hn⟩, rfl⟩)

omit hn₀ in
theorem Zs_inf_sup (b r : ℕ) :
    (levelSub n₀ (level b) ⊔ mulSub (3 ^ r) (lineSub n₀)) ⊓ Zs =
      levelSub n₀ (level b) ⊔ mulSub (3 ^ r) Zs := by
  apply le_antisymm
  · rintro x ⟨h, hz⟩
    obtain ⟨l, hl, _, ⟨n, -, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 h
    have hn : n ∈ Ideal.span {z} := by
      refine mem_span_z_of_pow_mul (r := r) ?_
      have := (Ideal.span {z}).sub_mem hz (levelSub_le_Zs b hl)
      simpa using this
    exact AddSubgroup.add_mem_sup hl ⟨n, hn, rfl⟩
  · refine sup_le (le_inf le_sup_left (levelSub_le_Zs b)) ?_
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨AddSubgroup.mem_sup_right ⟨n, Zs_le_lineSub n₀ hn, rfl⟩,
      Ideal.mul_mem_left _ _ hn⟩

omit hn₀ in
/-- `[z𝔹 + 3^r N : L + 3^r N] = [𝔹 : n₀Λ + zJ + 3^r 𝔹]`. -/
theorem relIndex_sup_Zs (b r : ℕ) :
    (levelSub n₀ (level b) ⊔ mulSub (3 ^ r) (lineSub n₀)).relIndex
        (Zs ⊔ mulSub (3 ^ r) (lineSub n₀)) =
      (Lpre n₀ b ⊔ (Ideal.span {(3 : CurveRing) ^ r}).toAddSubgroup).index := by
  set K := levelSub n₀ (level b) ⊔ mulSub (3 ^ r) (lineSub n₀)
  have hK : Zs ⊔ mulSub (3 ^ r) (lineSub n₀) = K ⊔ Zs := by
    apply le_antisymm
    · exact sup_le le_sup_right ((le_sup_right : mulSub (3 ^ r) (lineSub n₀) ≤ K).trans le_sup_left)
    · exact sup_le (sup_le ((levelSub_le_Zs b).trans le_sup_left) le_sup_right) le_sup_left
  rw [hK, AddSubgroup.relIndex_sup_left, ← AddSubgroup.inf_relIndex_right, Zs_inf_sup]
  have hm : mulSub (3 ^ r) Zs = mulSub z (Ideal.span {(3 : CurveRing) ^ r}).toAddSubgroup := by
    ext x
    simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton',
      AddMonoidHom.coe_mulLeft]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨_, ⟨a, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨_, ⟨a, rfl⟩, by ring⟩
  rw [hm, levelSub_eq_map, Zs_eq, ← AddSubgroup.map_sup,
    AddSubgroup.relIndex_map_map_of_injective _ _ mulLeft_z_injective,
    AddSubgroup.relIndex_top_right]

/-- `(3^r)` as a subgroup. -/
noncomputable abbrev Ts (r : ℕ) : AddSubgroup CurveRing := (Ideal.span {(3 : CurveRing) ^ r}).toAddSubgroup

omit hn₀ in
theorem index_Lpre_sup (b r : ℕ) :
    (Lpre n₀ b ⊔ Ts r).index = ((Jc b).toAddSubgroup ⊔ Ts r).index *
      (Lpre n₀ b ⊔ ((Jc b).toAddSubgroup ⊓ Ts r)).relIndex (Jc b).toAddSubgroup := by
  set K := Lpre n₀ b ⊔ Ts r
  have hle : K ≤ (Jc b).toAddSubgroup ⊔ Ts r := sup_le ((Lpre_le n₀ b).trans le_sup_left) le_sup_right
  have hK : (Jc b).toAddSubgroup ⊔ Ts r = K ⊔ (Jc b).toAddSubgroup := by
    apply le_antisymm
    · exact sup_le le_sup_right ((le_sup_right : Ts r ≤ K).trans le_sup_left)
    · exact sup_le hle le_sup_left
  have hmod : K ⊓ (Jc b).toAddSubgroup = Lpre n₀ b ⊔ ((Jc b).toAddSubgroup ⊓ Ts r) := by
    apply le_antisymm
    · rintro x ⟨h, hJ⟩
      obtain ⟨l, hl, t, ht, rfl⟩ := AddSubgroup.mem_sup.1 h
      have htJ : t ∈ (Jc b).toAddSubgroup := by
        have := (Jc b).toAddSubgroup.sub_mem hJ (Lpre_le n₀ b hl)
        simpa using this
      exact AddSubgroup.add_mem_sup hl ⟨htJ, ht⟩
    · exact sup_le (le_inf le_sup_left (Lpre_le n₀ b))
        (le_inf (inf_le_right.trans le_sup_right) inf_le_left)
  rw [← AddSubgroup.relIndex_mul_index hle, hK, AddSubgroup.relIndex_sup_left,
    ← AddSubgroup.inf_relIndex_right, hmod, mul_comm]

/-- The image in `J_c/zJ_c` of a subgroup of `J_c`. -/
noncomputable def cimg (c : ℕ) (X : AddSubgroup CurveRing) : AddSubgroup (Ob × Tq c) :=
  (X.addSubgroupOf (Jc c).toAddSubgroup).map (coord c)

omit hn₀ in
theorem mem_cimg {c : ℕ} {X : AddSubgroup CurveRing} {p : Ob × Tq c} :
    p ∈ cimg c X ↔ ∃ E ∈ X, E ∈ Jc c ∧ coordF c E = p := by
  simp only [cimg, AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf]
  constructor
  · rintro ⟨⟨E, hE⟩, hX, rfl⟩; exact ⟨E, hX, hE, rfl⟩
  · rintro ⟨E, hX, hE, rfl⟩; exact ⟨⟨E, hE⟩, hX, rfl⟩

omit hn₀ in
theorem relIndex_eq_index_cimg {c : ℕ} {X : AddSubgroup CurveRing}
    (hz : ∀ w ∈ Jc c, z * w ∈ X) : X.relIndex (Jc c).toAddSubgroup = (cimg c X).index := by
  have hker : (coord c).ker ≤ X.addSubgroupOf (Jc c).toAddSubgroup := by
    intro E hE
    obtain ⟨w, hw, hEw⟩ := (coord_eq_zero_iff E).1 hE
    rw [AddSubgroup.mem_addSubgroupOf, hEw]
    exact hz w hw
  rw [AddSubgroup.relIndex, cimg, ← AddSubgroup.index_comap_of_surjective _ (coord_surjective c),
    AddSubgroup.comap_map_eq, sup_eq_left.2 hker]

omit hn₀ in
theorem cimg_sup {c : ℕ} {X Y : AddSubgroup CurveRing} (hX : X ≤ (Jc c).toAddSubgroup)
    (hY : Y ≤ (Jc c).toAddSubgroup) : cimg c (X ⊔ Y) = cimg c X ⊔ cimg c Y := by
  rw [cimg, AddSubgroup.addSubgroupOf_sup hX hY, AddSubgroup.map_sup]; rfl

/-- The image of `J_b ∩ (3^r)`. -/
noncomputable abbrev Rimg (b r : ℕ) : AddSubgroup (Ob × Tq b) := cimg b ((Jc b).toAddSubgroup ⊓ Ts r)

omit hn₀ in
theorem z_mul_mem_Lpre {b : ℕ} {w : CurveRing} (hw : w ∈ Jc b) : z * w ∈ Lpre n₀ b := by
  obtain ⟨c₂, c₁, rfl⟩ := exists_coeffs hw
  exact mem_Lpre.2 ⟨z * c₂, z_mul_mem_lineSub _ _, z * c₁, z_mul_mem_lineSub _ _, by ring⟩

/-- **The index of `3^r Q_b(N)`**: `3^r [𝔹 : J_b + (3^r)] [S_b : n₀Λ + R_b(r)]`. -/
theorem index_nsmul_quot_eq (b r : ℕ) :
    (nsmulSubgroup (Quot n₀ (level b)) (3 ^ r)).index =
      3 ^ r * ((Jc b).toAddSubgroup ⊔ Ts r).index * (cimg b (Lpre n₀ b) ⊔ Rimg b r).index := by
  have hle1 : levelSub n₀ (level b) ⊔ mulSub (3 ^ r) (lineSub n₀) ≤
      Zs ⊔ mulSub (3 ^ r) (lineSub n₀) := sup_le ((levelSub_le_Zs b).trans le_sup_left) le_sup_right
  have hle2 : Zs ⊔ mulSub (3 ^ r) (lineSub n₀) ≤ lineSub n₀ :=
    sup_le (Zs_le_lineSub n₀) (mulSub_le_lineSub r)
  rw [index_nsmul_eq_relIndex, ← AddSubgroup.relIndex_mul_relIndex _ _ _ hle1 hle2,
    relIndex_Zs_sup hn₀ r, relIndex_sup_Zs, index_Lpre_sup,
    relIndex_eq_index_cimg (fun w hw => AddSubgroup.mem_sup_left (z_mul_mem_Lpre hw)),
    cimg_sup (Lpre_le n₀ b) inf_le_left]
  ring

end CurveRing

end Sandpile
