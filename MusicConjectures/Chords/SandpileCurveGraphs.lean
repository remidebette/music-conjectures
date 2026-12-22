module

public import Mathlib.Algebra.Group.Action.Sum
public import MusicConjectures.Chords.SandpileCurveTheta
public import MusicConjectures.Chords.SandpileGroupGraphs

/-!
# H₂: the graph side modulo `3^J` has the size of `Q_L(N)/3^J`

Row G4 of `notes/problems/sandpile-h2-lean.md`, the comparison. Take a finite abelian group `P`
with a surjection `π : ℤ² → P` of kernel `L` containing `(0, 3^k)`, and the note graph
(`lapNote`) or the triad graph (`lapTriad 3 (biadj c)`) on `P` with offsets `0, π(1, 0), π(0, 1)`
(G1, `SandpileGroupGraphs.lean`). Write `GraphQ M q = ℤ^V / (M ℤ^V + q ℤ^V)` for the cokernel of
its Laplacian `M` modulo `q = 3^J`.

* `P` acts on `GraphQ` by translating the vertices, as `M` commutes with the translations
  (`IsTranslInv`, `tauG`); through `π` this is an action of `ℤ²` trivial on `L`.
* In the curve ring `𝔹`, `g` and `h` satisfy the Laplacian's relations: for the notes
  `gh (6 − g − g⁻¹ − h − h⁻¹ − g h⁻¹ − h g⁻¹) = 0` (`notes_rel`, `sum_gpow_offs`); for the
  triads `(1 + g + h) m₁ = 3 m₂` and `3 g h m₁ = (gh + g + h) m₂` (`triads_rel_one`,
  `triads_rel_two`). They are checked by clearing the factor `1 − u` (`𝔹` is a domain).
* So `δ_v ↦ g^φ e` (for `v = π φ`, `e = 1` for the notes, `e = m₁` or `m₂` for the two kinds of
  triad) is a map `Ψ` from `GraphQ` onto `Q_L(N)/3^J` (onto by G3's generators, `qOf_mem`), and
  the map `Θ` of G4a (`exists_thetaQ`), built with this action, undoes it on the `δ_v`. So `Ψ` is
  a bijection (`index_eq_of_comp_eq`) and the two indices agree
  (`index_graphSub_lapNote`, `index_graphSub_lapTriad`).

Ours (elementary).
-/

@[expose] public section

open AddCommGroup
open scoped Matrix

namespace Sandpile

/-! ### Translations of the vertices -/

section Transl

variable {P : Type*} [AddCommGroup P] {V : Type*} [AddAction P V]

/-- Translation by `t` of functions on the vertices: `(transl t f) v = f (−t + v)`. -/
def transl (t : P) : (V → ℤ) →+ (V → ℤ) where
  toFun f v := f (-t +ᵥ v)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem transl_apply (t : P) (f : V → ℤ) (v : V) : transl t f v = f (-t +ᵥ v) := rfl

theorem transl_add (s t : P) (f : V → ℤ) : transl (s + t) f = transl s (transl t f) := by
  ext v; simp only [transl_apply, neg_add_rev, add_vadd]

theorem transl_zero (f : V → ℤ) : transl (0 : P) f = f := by
  ext v; simp [transl_apply]

theorem transl_single [DecidableEq V] (t : P) (v : V) :
    transl t (Pi.single v (1 : ℤ)) = Pi.single (t +ᵥ v) 1 := by
  ext w; simp only [transl_apply, Pi.single_apply, neg_vadd_eq_iff]

variable [Fintype V] [DecidableEq V]

/-- A matrix unchanged by the translations. -/
def IsTranslInv (P : Type*) [AddCommGroup P] [AddAction P V] (M : Matrix V V ℤ) : Prop :=
  ∀ (t : P) a b, M (t +ᵥ a) (t +ᵥ b) = M a b

omit [DecidableEq V] in
theorem mulVec_transl {M : Matrix V V ℤ} (hM : IsTranslInv P M) (t : P) (f : V → ℤ) :
    M *ᵥ transl t f = transl t (M *ᵥ f) := by
  ext a
  simp only [Matrix.mulVec, dotProduct, transl_apply]
  exact Fintype.sum_equiv (AddAction.toPerm (-t)) _ _ fun b => by
    simp only [AddAction.toPerm_apply]
    rw [← hM (-t) a b]

/-- `range M + q ℤ^V`. -/
def graphSub (M : Matrix V V ℤ) (q : ℕ) : AddSubgroup (V → ℤ) :=
  (LinearMap.range M.mulVecLin).toAddSubgroup ⊔ nsmulSubgroup (V → ℤ) q

omit [DecidableEq V] in
theorem transl_mem_graphSub {M : Matrix V V ℤ} (hM : IsTranslInv P M) {q : ℕ} (t : P)
    {f : V → ℤ} (hf : f ∈ graphSub M q) : transl t f ∈ graphSub M q := by
  obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.1 hf
  rw [map_add]
  refine add_mem (AddSubgroup.mem_sup_left ?_) (AddSubgroup.mem_sup_right ?_)
  · obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 (Submodule.mem_toAddSubgroup _ |>.1 ha)
    exact (Submodule.mem_toAddSubgroup _).2 ⟨transl t x, by simp [mulVec_transl hM]⟩
  · obtain ⟨y, rfl⟩ := mem_nsmulSubgroup_iff.1 hb
    exact mem_nsmulSubgroup_iff.2 ⟨transl t y, by rw [map_nsmul]⟩

/-- The graph side modulo `q`: `ℤ^V / (range M + q ℤ^V)`. -/
abbrev GraphQ (M : Matrix V V ℤ) (q : ℕ) : Type _ := (V → ℤ) ⧸ graphSub M q

/-- The translations on `GraphQ`. -/
def translQ {M : Matrix V V ℤ} (hM : IsTranslInv P M) (q : ℕ) (t : P) :
    AddMonoid.End (GraphQ M q) :=
  QuotientAddGroup.map _ _ (transl t) fun _ hf => transl_mem_graphSub hM t hf

omit [DecidableEq V] in
theorem translQ_mk {M : Matrix V V ℤ} (hM : IsTranslInv P M) (q : ℕ) (t : P) (f : V → ℤ) :
    translQ hM q t (f : GraphQ M q) = ((transl t f : V → ℤ) : GraphQ M q) := rfl

/-- The action of `ℤ²` on `GraphQ` through `π : ℤ² → P`. -/
def tauG {M : Matrix V V ℤ} (hM : IsTranslInv P M) (q : ℕ) (π : ℤ × ℤ →+ P) :
    Multiplicative (ℤ × ℤ) →* AddMonoid.End (GraphQ M q) where
  toFun φ := translQ hM q (π φ.toAdd)
  map_one' := by
    refine AddMonoidHom.ext fun x => ?_
    induction x using QuotientAddGroup.induction_on with
    | H f =>
      change ((transl (π (Multiplicative.toAdd 1)) f : V → ℤ) : GraphQ M q) = (f : GraphQ M q)
      rw [toAdd_one, map_zero, transl_zero]
  map_mul' φ ψ := by
    refine AddMonoidHom.ext fun x => ?_
    induction x using QuotientAddGroup.induction_on with
    | H f =>
      change ((transl (π (Multiplicative.toAdd (φ * ψ))) f : V → ℤ) : GraphQ M q) =
        ((transl (π φ.toAdd) (transl (π ψ.toAdd) f) : V → ℤ) : GraphQ M q)
      rw [toAdd_mul, map_add, transl_add]

omit [DecidableEq V] in
theorem tauG_mk {M : Matrix V V ℤ} (hM : IsTranslInv P M) (q : ℕ) (π : ℤ × ℤ →+ P)
    (φ : ℤ × ℤ) (f : V → ℤ) :
    tauG hM q π (.ofAdd φ) (f : GraphQ M q) = ((transl (π φ) f : V → ℤ) : GraphQ M q) := rfl

omit [DecidableEq V] in
theorem zsmul_graphQ (M : Matrix V V ℤ) (q : ℕ) (x : GraphQ M q) : (q : ℤ) • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H f =>
    rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff, natCast_zsmul]
    exact AddSubgroup.mem_sup_right (mem_nsmulSubgroup_iff.2 ⟨f, rfl⟩)

omit [DecidableEq V] in
theorem mk_mulVec_eq_zero (M : Matrix V V ℤ) (q : ℕ) (f : V → ℤ) :
    ((M *ᵥ f : V → ℤ) : GraphQ M q) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2
    (AddSubgroup.mem_sup_left ((Submodule.mem_toAddSubgroup _).2 ⟨f, rfl⟩))

theorem sum_single (f : V → ℤ) : f = ∑ v, f v • Pi.single v (1 : ℤ) := by
  conv_lhs => rw [← Finset.univ_sum_single f]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Pi.single_smul, smul_eq_mul, mul_one]

end Transl

/-! ### The map `Ψ` from the graph side, and the comparison -/

namespace CurveRing

section Psi

variable {V : Type*} [Fintype V] [DecidableEq V] {Q : Type*} [AddCommGroup Q]

/-- `f ↦ ∑ f(v) ψ(v)`. -/
def psiHom (ψ : V → Q) : (V → ℤ) →+ Q where
  toFun f := ∑ v, f v • ψ v
  map_zero' := by simp
  map_add' f f' := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem psiHom_single (ψ : V → Q) (v : V) : psiHom ψ (Pi.single v 1) = ψ v := by
  simp only [psiHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.single_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem psiHom_le_ker {M : Matrix V V ℤ} {q : ℕ} (ψ : V → Q) (hq : ∀ x : Q, q • x = 0)
    (hcol : ∀ w, psiHom ψ (M *ᵥ Pi.single w 1) = 0) : graphSub M q ≤ (psiHom ψ).ker := by
  refine sup_le ?_ ?_
  · rintro _ hf
    obtain ⟨f, rfl⟩ := LinearMap.mem_range.1 ((Submodule.mem_toAddSubgroup _).1 hf)
    rw [AddMonoidHom.mem_ker, Matrix.mulVecLin_apply, sum_single f, Matrix.mulVec_sum, map_sum]
    exact Finset.sum_eq_zero fun w _ => by rw [Matrix.mulVec_smul, map_zsmul, hcol, smul_zero]
  · intro f hf
    obtain ⟨y, rfl⟩ := mem_nsmulSubgroup_iff.1 hf
    rw [AddMonoidHom.mem_ker, map_nsmul, hq]

/-- **Two maps, one a section of the other, give equal counts**. -/
theorem index_eq_of_comp_eq {M : Matrix V V ℤ} {q : ℕ} {G : AddSubgroup Q}
    (Ψ : GraphQ M q →+ Q ⧸ G) (Θ : Q ⧸ G →+ GraphQ M q) (hΨ : Function.Surjective Ψ)
    (h : ∀ v, Θ (Ψ (Pi.single v (1 : ℤ) : V → ℤ)) = (Pi.single v (1 : ℤ) : V → ℤ)) :
    (graphSub M q).index = G.index := by
  have hid : ∀ x, Θ (Ψ x) = x := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H f =>
      rw [sum_single f]
      simp only [QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul, map_sum, map_zsmul, h]
  have hinj : Function.Injective Ψ := Function.LeftInverse.injective hid
  exact Nat.card_congr (Equiv.ofBijective Ψ ⟨hinj, hΨ⟩)

end Psi

/-! ### The relations of `g` and `h` in `𝔹` -/

section Relations

theorem g_eq_seven : (gUnit : CurveRing) = 7 - 2 * u - v := by
  linear_combination g_eq - z_mul_one_sub_u

theorem one_sub_u_ne_zero : (1 - u : CurveRing) ≠ 0 := fun h => by
  have := congrArg branchV h
  rw [map_sub, map_one, branchV_u, sub_zero, map_zero] at this
  exact one_ne_zero this

theorem ofNat_two_ne_zero : (2 : CurveRing) ≠ 0 := fun h => by
  have := congrArg branchV h
  rw [map_ofNat, map_zero] at this
  have h3 := congrArg PowerSeries.constantCoeff this
  rw [map_ofNat, map_zero] at h3
  exact absurd h3 (by decide)

/-- **The notes' Laplacian in `𝔹`**: `(1 + h) g² = (6h − 1 − h²) g − h − h²`, that is
`gh (6 − g − g⁻¹ − h − h⁻¹ − g h⁻¹ − h g⁻¹) = 0`. -/
theorem notes_rel : (1 + (hUnit : CurveRing)) * gUnit ^ 2 -
    (6 * hUnit - 1 - (hUnit : CurveRing) ^ 2) * gUnit + hUnit + (hUnit : CurveRing) ^ 2 = 0 := by
  have hw : (1 - u) ^ 2 * ((1 + (hUnit : CurveRing)) * gUnit ^ 2 -
      (6 * hUnit - 1 - (hUnit : CurveRing) ^ 2) * gUnit + hUnit + (hUnit : CurveRing) ^ 2) = 0 := by
    rw [g_eq_seven]
    linear_combination ((1 - u) * ((7 - 2 * u - v) ^ 2 - 6 * (7 - 2 * u - v) + 1) +
      ((hUnit : CurveRing) * (1 - u) + (u + v - 5)) * ((7 - 2 * u - v) + 1)) * h_mul_one_sub_u +
      (-36 + 12 * v - v ^ 2 + 24 * u - 4 * u * v - 4 * u ^ 2) * u_mul_v
  exact (mul_eq_zero.1 hw).resolve_left (pow_ne_zero _ one_sub_u_ne_zero)

/-- **The triads in `𝔹`, first relation**: `(1 + g + h) m₁ = 3 m₂`. -/
theorem triads_rel_one : (1 + (gUnit : CurveRing) + hUnit) * m₁ = 3 * m₂ := by
  have h2 : 2 * ((1 + (gUnit : CurveRing) + hUnit) * m₁ - 3 * m₂) = 0 := by
    have hz : (hUnit : CurveRing) = 1 + z := by rw [z]; ring
    rw [m₂, hz, g_eq]
    linear_combination (1 + (1 + z * (u - 1)) + (1 + z)) * two_mul_m₁ - 3 * two_mul_m₁ +
      z * u_mul_v
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left ofNat_two_ne_zero)

/-- **The triads in `𝔹`, second relation**: `3 g h m₁ = (gh + g + h) m₂`. -/
theorem triads_rel_two : 3 * gUnit * hUnit * m₁ =
    ((gUnit : CurveRing) * hUnit + gUnit + hUnit) * m₂ := by
  have hz : (hUnit : CurveRing) = 1 + z := by rw [z]; ring
  have h2 : (1 - u) ^ 2 * (2 * (3 * gUnit * hUnit * m₁ -
      ((gUnit : CurveRing) * hUnit + gUnit + hUnit) * m₂)) = 0 := by
    have e : 2 * (3 * gUnit * hUnit * m₁ - ((gUnit : CurveRing) * hUnit + gUnit + hUnit) * m₂) =
        3 * (1 + z) * gUnit * v - ((1 + z) * gUnit + gUnit + 1 + z) * (2 * z + v) := by
      rw [m₂, hz]
      linear_combination (3 * (1 + z) * gUnit - ((1 + z) * gUnit + gUnit + 1 + z)) * two_mul_m₁
    rw [e, g_eq_seven]
    set g' : CurveRing := 7 - 2 * u - v
    linear_combination ((1 - u) * (3 * g' * v - (2 * (2 * g' + 1) + (g' + 1) * v)) +
      (z * (1 - u) + (2 * u + v - 6)) * (-2 * (g' + 1))) * z_mul_one_sub_u +
      (66 - 23 * v + 2 * v ^ 2 - 40 * u + 7 * u * v + 6 * u ^ 2) * u_mul_v
  have := (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ one_sub_u_ne_zero)
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ofNat_two_ne_zero)

end Relations

/-! ### `Q_L(N)/3^J` and its elements `g^φ e` -/

section QuotQ

variable (n₀ : CurveRing) (L : AddSubgroup (ℤ × ℤ)) (J : ℕ)

/-- `Q_L(N)/3^J`. -/
abbrev QuotQ : Type := Quot n₀ L ⧸ nsmulSubgroup (Quot n₀ L) (3 ^ J)

/-- `N → Q_L(N)/3^J`. -/
noncomputable def qOf : lineSub n₀ →+ QuotQ n₀ L J :=
  (QuotientAddGroup.mk' _).comp (QuotientAddGroup.mk' _)

variable {n₀}

/-- The class of `g^φ e`. -/
noncomputable def psi0 {e : CurveRing} (he : e ∈ lineSub n₀) (φ : ℤ × ℤ) : QuotQ n₀ L J :=
  qOf n₀ L J ⟨(gpow φ : CurveRing) * e, mul_mem_lineSub (gpow_mem_lineSub_one φ) he⟩

theorem psi0_congr {e : CurveRing} (he : e ∈ lineSub n₀) {φ φ' : ℤ × ℤ} (h : φ' - φ ∈ L) :
    psi0 L J he φ = psi0 L J he φ' := by
  unfold psi0 qOf
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, QuotientAddGroup.coe_mk']
  congr 1
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  refine AddSubgroup.subset_closure ⟨φ' - φ, h, _, mul_mem_lineSub (gpow_mem_lineSub_one φ) he, ?_⟩
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
  rw [show φ' = (φ' - φ) + φ by abel, gpow_add, Units.val_mul]
  simp only [sub_add_cancel]; ring

theorem qOf_three_pow (y : lineSub n₀) : qOf n₀ L J (3 ^ J • y) = 0 := by
  rw [map_nsmul]
  exact (QuotientAddGroup.eq_zero_iff _).2 (mem_nsmulSubgroup_iff.2 ⟨_, rfl⟩)

theorem qOf_levelSub (y : lineSub n₀) (hy : (y : CurveRing) ∈ levelSub n₀ L) : qOf n₀ L J y = 0 := by
  unfold qOf
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, QuotientAddGroup.coe_mk']
  rw [(QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 hy)]
  rfl

theorem gpow_zero_nat (i : ℕ) : (gpow ((0 : ℤ), (i : ℤ)) : CurveRing) = (hUnit : CurveRing) ^ i := by
  simp [gpow]

/-- **Every class is a combination of the `h^i e₁`, `h^i e₂`**, by G3's generation. -/
theorem qOf_mem {k : ℕ} {e₁ e₂ : CurveRing} (he₁ : e₁ ∈ lineSub n₀) (he₂ : e₂ ∈ lineSub n₀)
    (hgen : ∀ y ∈ lineSub n₀, ∃ (a b : ℤ), ∃ w₁ ∈ lineSub n₀, ∃ w₂ ∈ lineSub n₀,
      y = a * e₁ + b * e₂ + 3 * w₁ + z * w₂)
    (hk : ((0 : ℤ), (3 : ℤ) ^ k) ∈ L) (R : AddSubgroup (QuotQ n₀ L J))
    (h₁ : ∀ i : ℕ, psi0 L J he₁ (0, i) ∈ R) (h₂ : ∀ i : ℕ, psi0 L J he₂ (0, i) ∈ R)
    (y : lineSub n₀) : qOf n₀ L J y ∈ R := by
  obtain ⟨αβ, a, ha, w, hw, hy⟩ := exists_gen k hgen J y.2
  have hc : combHom k e₁ e₂ αβ ∈ lineSub n₀ := by
    rw [combHom_eq_combP]; exact combP_mem he₁ he₂ _ _
  have hxw : hx k * w ∈ levelSub n₀ L := by
    refine AddSubgroup.subset_closure ⟨_, hk, w, hw, ?_⟩
    simp only [gpow, zpow_zero, one_mul, hx]
    norm_cast
  have hy' : y = ⟨_, hc⟩ + 3 ^ J • ⟨a, ha⟩ + ⟨_, levelSub_le_lineSub n₀ L hxw⟩ := by
    ext; simp [hy]
  rw [hy', map_add, map_add, qOf_three_pow, qOf_levelSub L J ⟨_, _⟩ hxw, add_zero, add_zero]
  have hsum : (⟨_, hc⟩ : lineSub n₀) = ∑ i : Fin (3 ^ k), (αβ.1 i • ⟨_, mul_mem_lineSub
      (gpow_mem_lineSub_one (0, (i : ℕ))) he₁⟩ + αβ.2 i • ⟨_, mul_mem_lineSub
      (gpow_mem_lineSub_one (0, (i : ℕ))) he₂⟩) := by
    ext
    simp [combHom_apply, gpow_zero_nat, mul_assoc]
  rw [hsum, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_add, map_zsmul, map_zsmul]
  exact add_mem (zsmul_mem (h₁ i) _) (zsmul_mem (h₂ i) _)

end QuotQ

/-! ### The notes -/

section Notes

variable {P : Type*} [AddCommGroup P] [Fintype P] [DecidableEq P]

/-- `0, (1, 0), (0, 1)`: the offsets `0, g, h` in `ℤ²`. -/
def offs : Fin 3 → ℤ × ℤ := ![0, (1, 0), (0, 1)]

theorem sum_erase_three {A : Type*} [AddCommMonoid A] (F : Fin 3 → Fin 3 → A) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, F i j =
      F 0 1 + F 0 2 + (F 1 0 + F 1 2) + (F 2 0 + F 2 1) := by
  rw [Fin.sum_univ_three, show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide]
  simp

omit [Fintype P] in
theorem lapNote_isTranslInv (c : Fin 3 → P) : IsTranslInv P (lapNote c) := by
  intro t a b
  simp only [vadd_eq_add, lapNote, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.sum_apply, shift_apply, add_left_cancel_iff, add_assoc]

theorem shift_mulVec (s : P) (f : P → ℤ) : shift s *ᵥ f = transl (-s) f := by
  ext a
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single_of_mem (a + s) (Finset.mem_univ _)
    fun b _ hb => by simp [shift_apply, hb], transl_apply, neg_neg, vadd_eq_add, add_comm s]
  simp [shift_apply]

theorem lapNote_mulVec (c : Fin 3 → P) (f : P → ℤ) :
    lapNote c *ᵥ f = (6 : ℕ) • f - ∑ i, ∑ j ∈ Finset.univ.erase i, transl (c i - c j) f := by
  rw [lapNote, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec]
  simp only [Matrix.sum_mulVec, shift_mulVec, neg_sub]

/-- `E φ`: the class of the note `π φ`. -/
abbrev noteE {M : Matrix P P ℤ} {q : ℕ} (π : ℤ × ℤ →+ P) (φ : ℤ × ℤ) : GraphQ M q :=
  ((Pi.single (π φ) (1 : ℤ) : P → ℤ) : GraphQ M q)

theorem tauG_noteE {M : Matrix P P ℤ} (hM : IsTranslInv P M) (q : ℕ) (π : ℤ × ℤ →+ P)
    (ψ φ : ℤ × ℤ) : tauG hM q π (.ofAdd ψ) (noteE (M := M) (q := q) π φ) = noteE π (ψ + φ) := by
  rw [tauG_mk, transl_single, vadd_eq_add, ← map_add]

/-- **The notes' Laplacian on the graph side**: `6 E(φ) = ∑ E(φ + offs i − offs j)`. -/
theorem noteE_rel (π : ℤ × ℤ →+ P) (q : ℕ) (φ : ℤ × ℤ) :
    (6 : ℕ) • noteE (M := lapNote fun i => π (offs i)) (q := q) π φ =
      ∑ i, ∑ j ∈ Finset.univ.erase i, noteE π (offs i - offs j + φ) := by
  have := mk_mulVec_eq_zero (lapNote fun i => π (offs i)) q (Pi.single (π φ) 1)
  rw [lapNote_mulVec, QuotientAddGroup.mk_sub, sub_eq_zero, QuotientAddGroup.mk_nsmul,
    QuotientAddGroup.mk_sum] at this
  rw [this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [QuotientAddGroup.mk_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [transl_single, vadd_eq_add, ← map_sub, ← map_add]

theorem end_neg_apply' {Gr : Type*} [AddCommGroup Gr] (f : AddMonoid.End Gr) (x : Gr) :
    (-f) x = -f x := rfl

/-- **The notes' Laplacian in `𝔹`, summed**: the six `g^(offs i − offs j)` add up to `6`. -/
theorem sum_gpow_offs : ∑ i, ∑ j ∈ Finset.univ.erase i, (gpow (offs i - offs j) : CurveRing) = 6 := by
  rw [sum_erase_three]
  simp only [offs, gpow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
  norm_num
  set gi : CurveRing := ((gUnit⁻¹ : CurveRingˣ) : CurveRing)
  set hi : CurveRing := ((hUnit⁻¹ : CurveRingˣ) : CurveRing)
  have hgi : gi * gUnit = 1 := Units.inv_mul gUnit
  have hhi : hi * hUnit = 1 := Units.inv_mul hUnit
  set S : CurveRing := gi + hi + (gUnit + gUnit * hi) + (hUnit + gi * hUnit)
  have key : (gUnit : CurveRing) * hUnit * (S - 6) = 0 := by
    linear_combination notes_rel + (hUnit + (hUnit : CurveRing) ^ 2) * hgi +
      (gUnit + (gUnit : CurveRing) ^ 2) * hhi
  linear_combination gi * hi * key - (S - 6) * hgi - (S - 6) * gi * gUnit * hhi

omit [Fintype P] [DecidableEq P] in
theorem tauG_trivial {V : Type*} [Fintype V] [DecidableEq V] [AddAction P V] {M : Matrix V V ℤ} (hM : IsTranslInv P M) (q : ℕ) {π : ℤ × ℤ →+ P}
    {L : AddSubgroup (ℤ × ℤ)} (hker : π.ker = L) (e : ℤ × ℤ) (he : e ∈ L) :
    tauG hM q π (.ofAdd e) = 1 := by
  refine AddMonoidHom.ext fun x => ?_
  induction x using QuotientAddGroup.induction_on with
  | H f =>
    change ((transl (π e) f : V → ℤ) : GraphQ M q) = (f : GraphQ M q)
    rw [show π e = 0 by rw [← AddMonoidHom.mem_ker, hker]; exact he, transl_zero]

omit [Fintype P] [DecidableEq P] in
theorem psi0_surjInv {L : AddSubgroup (ℤ × ℤ)} {J : ℕ} {π : ℤ × ℤ →+ P}
    (hπ : Function.Surjective π) (hker : π.ker = L) {n₀ e : CurveRing} (he : e ∈ lineSub n₀)
    (φ : ℤ × ℤ) : psi0 L J he (Function.surjInv hπ (π φ)) = psi0 L J he φ :=
  psi0_congr L J he (by rw [← hker, AddMonoidHom.mem_ker, map_sub, Function.surjInv_eq hπ, sub_self])

/-- **G4 for the notes**: the graph side modulo `3^J` and `Q_L(𝔸)/3^J` have the same size. -/
theorem index_graphSub_lapNote (L : AddSubgroup (ℤ × ℤ)) (π : ℤ × ℤ →+ P)
    (hπ : Function.Surjective π) (hker : π.ker = L) {k : ℕ} (hk : ((0 : ℤ), (3 : ℤ) ^ k) ∈ L)
    (J : ℕ) :
    (graphSub (lapNote fun i => π (offs i)) (3 ^ J)).index =
      (nsmulSubgroup (Quot 1 L) (3 ^ J)).index := by
  set M := lapNote fun i => π (offs i)
  have hM : IsTranslInv P M := lapNote_isTranslInv _
  set τ := tauG hM (3 ^ J) π
  have hq : ∀ x : GraphQ M (3 ^ J), (3 ^ J : ℤ) • x = 0 := fun x => by
    have := zsmul_graphQ M (3 ^ J) x; push_cast at this; exact this
  set δ := noteE (M := M) (q := 3 ^ J) π 0
  have hrel₁ : (1 + (hUnit : CurveRing)) * gUnit * 1 = combP 1 gUnit 0 (1 + Polynomial.X) := by
    simp [combP]
  have hrel₂ : (1 + (hUnit : CurveRing)) * gUnit * gUnit = combP 1 gUnit
      (-Polynomial.X - Polynomial.X ^ 2) (6 * Polynomial.X - 1 - Polynomial.X ^ 2) := by
    simp only [combP, map_sub, map_neg, map_mul, map_pow, map_one, Polynomial.aeval_X, map_ofNat]
    linear_combination notes_rel
  have hgr₁ : (1 + τ (.ofAdd (0, 1))) (τ (.ofAdd (1, 0)) δ) =
      thetaP (τ (.ofAdd (0, 1))) δ (τ (.ofAdd (1, 0)) δ) 0 (1 + Polynomial.X) := by
    simp [thetaP]
  have hgr₂ : (1 + τ (.ofAdd (0, 1))) (τ (.ofAdd (1, 0)) (τ (.ofAdd (1, 0)) δ)) =
      thetaP (τ (.ofAdd (0, 1))) δ (τ (.ofAdd (1, 0)) δ) (-Polynomial.X - Polynomial.X ^ 2)
        (6 * Polynomial.X - 1 - Polynomial.X ^ 2) := by
    have h := noteE_rel π (3 ^ J) (1, 1)
    rw [show (lapNote fun i => π (offs i)) = M from rfl] at h
    rw [sum_erase_three] at h
    simp only [thetaP, map_sub, map_neg, map_mul, map_one, Polynomial.aeval_X,
      map_ofNat, end_add_apply, end_sub_apply, end_mul_apply, end_one_apply, end_neg_apply', sq,
      AddMonoid.End.ofNat_apply, τ, δ, tauG_noteE] at h ⊢
    simp only [offs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, zero_add] at h ⊢
    norm_num at h ⊢
    linear_combination (norm := module) -h
  obtain ⟨Θ, hΘ⟩ := exists_thetaQ τ δ (τ (.ofAdd (1, 0)) δ) L (Or.inl rfl) one_mem_lineSub_one
    g_mem_lineSub_one (fun y hy => exists_gen_one hy)
    (fun αβ a b hb h => polyOf_eq_zero_one hb h) hq hk (fun e he => tauG_trivial hM _ hker e he)
    hrel₁ hrel₂ hgr₁ hgr₂
  -- the map `Ψ`
  set ψ : P → QuotQ 1 L J := fun p => psi0 L J one_mem_lineSub_one (Function.surjInv hπ p)
  have hψ : ∀ φ, ψ (π φ) = psi0 L J one_mem_lineSub_one φ :=
    psi0_surjInv hπ hker one_mem_lineSub_one
  have hqQ : ∀ x : QuotQ 1 L J, (3 ^ J) • x = 0 := fun x => by
    induction x using QuotientAddGroup.induction_on with
    | H y => exact (QuotientAddGroup.eq_zero_iff _).2 (mem_nsmulSubgroup_iff.2 ⟨y, rfl⟩)
  have hcol : ∀ w, psiHom ψ (M *ᵥ Pi.single w 1) = 0 := by
    intro w
    obtain ⟨φ, rfl⟩ := hπ w
    rw [lapNote_mulVec, map_sub, map_nsmul, map_sum, psiHom_single, hψ, sub_eq_zero]
    simp only [map_sum, transl_single, vadd_eq_add, psiHom_single, ← map_sub (f := π),
      ← map_add (f := π), hψ]
    unfold psi0
    simp only [← map_sum]
    refine congrArg (qOf 1 L J) (Subtype.ext ?_)
    simp only [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul, nsmul_eq_mul,
      mul_one, gpow_add, Units.val_mul]
    simp only [← Finset.sum_mul]
    rw [sum_gpow_offs]
    push_cast; ring
  set Ψ : GraphQ M (3 ^ J) →+ QuotQ 1 L J :=
    QuotientAddGroup.lift _ (psiHom ψ) (psiHom_le_ker ψ hqQ hcol)
  have hΨ : ∀ v, Ψ (Pi.single v (1 : ℤ) : P → ℤ) = ψ v := fun v => psiHom_single ψ v
  have hsurj : Function.Surjective Ψ := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      induction y using QuotientAddGroup.induction_on with
      | H y =>
        have := qOf_mem L J one_mem_lineSub_one g_mem_lineSub_one
          (fun y hy => exists_gen_one hy) hk Ψ.range
          (fun i => ⟨_, (hΨ (π (0, i))).trans (hψ _)⟩)
          (fun i => ⟨_, (hΨ (π (1, i))).trans ((hψ _).trans (by
            unfold psi0; congr 2; simp [gpow, mul_comm]))⟩) y
        exact this
  refine index_eq_of_comp_eq Ψ Θ hsurj fun p => ?_
  rw [hΨ]
  obtain ⟨φ, rfl⟩ := hπ p
  rw [hψ]
  have := (hΘ φ).1
  change Θ (psi0 L J one_mem_lineSub_one φ) = _ at this
  rw [this]
  change tauG hM (3 ^ J) π (.ofAdd φ) (noteE π 0) = _
  rw [tauG_noteE, add_zero]

end Notes

/-! ### The triads -/

section Triads

variable {P : Type*} [AddCommGroup P] [Fintype P] [DecidableEq P]

omit [Fintype P] in
theorem lapTriad_isTranslInv (c : Fin 3 → P) : IsTranslInv P (lapTriad (3 : ℤ) (biadj c)) := by
  rintro t (a | a) (b | b) <;>
    simp [lapTriad, biadj, Matrix.sum_apply, shift_apply, Matrix.ofNat_apply,
      add_assoc]

theorem lapTriad_mulVec_inl (c : Fin 3 → P) (w : P) :
    lapTriad (3 : ℤ) (biadj c) *ᵥ Pi.single (Sum.inl w) 1 =
      (3 : ℕ) • Pi.single (Sum.inl w) 1 - ∑ i, Pi.single (Sum.inr (c i + w)) 1 := by
  rw [Matrix.mulVec_single_one]
  ext (a | a) <;>
    simp [lapTriad, biadj, Matrix.sum_apply, shift_apply, Matrix.ofNat_apply, Pi.single_apply, Finset.sum_apply, add_comm]

theorem lapTriad_mulVec_inr (c : Fin 3 → P) (w : P) :
    lapTriad (3 : ℤ) (biadj c) *ᵥ Pi.single (Sum.inr w) 1 =
      (3 : ℕ) • Pi.single (Sum.inr w) 1 - ∑ i, Pi.single (Sum.inl (w - c i)) 1 := by
  rw [Matrix.mulVec_single_one]
  ext (a | a) <;>
    simp [lapTriad, biadj, Matrix.sum_apply, shift_apply, Matrix.ofNat_apply, Pi.single_apply, Finset.sum_apply, eq_sub_iff_add_eq, eq_comm]

/-- The class of the triad `inl (π φ)` (the side of `m₂`). -/
abbrev triL {M : Matrix (P ⊕ P) (P ⊕ P) ℤ} {q : ℕ} (π : ℤ × ℤ →+ P) (φ : ℤ × ℤ) : GraphQ M q :=
  ((Pi.single (Sum.inl (π φ)) (1 : ℤ) : P ⊕ P → ℤ) : GraphQ M q)

/-- The class of the triad `inr (π φ)` (the side of `m₁`). -/
abbrev triR {M : Matrix (P ⊕ P) (P ⊕ P) ℤ} {q : ℕ} (π : ℤ × ℤ →+ P) (φ : ℤ × ℤ) : GraphQ M q :=
  ((Pi.single (Sum.inr (π φ)) (1 : ℤ) : P ⊕ P → ℤ) : GraphQ M q)

theorem tauG_triL {M : Matrix (P ⊕ P) (P ⊕ P) ℤ} (hM : IsTranslInv P M) (q : ℕ)
    (π : ℤ × ℤ →+ P) (ψ φ : ℤ × ℤ) :
    tauG hM q π (.ofAdd ψ) (triL (M := M) (q := q) π φ) = triL π (ψ + φ) := by
  rw [tauG_mk, transl_single, Sum.vadd_inl, vadd_eq_add, ← map_add]

theorem tauG_triR {M : Matrix (P ⊕ P) (P ⊕ P) ℤ} (hM : IsTranslInv P M) (q : ℕ)
    (π : ℤ × ℤ →+ P) (ψ φ : ℤ × ℤ) :
    tauG hM q π (.ofAdd ψ) (triR (M := M) (q := q) π φ) = triR π (ψ + φ) := by
  rw [tauG_mk, transl_single, Sum.vadd_inr, vadd_eq_add, ← map_add]

/-- **The triads' Laplacian on the graph side, column `inl`**. -/
theorem triL_rel (π : ℤ × ℤ →+ P) (q : ℕ) (φ : ℤ × ℤ) :
    (3 : ℕ) • triL (M := lapTriad (3 : ℤ) (biadj fun i => π (offs i))) (q := q) π φ =
      ∑ i, triR π (offs i + φ) := by
  have := mk_mulVec_eq_zero (lapTriad (3 : ℤ) (biadj fun i => π (offs i))) q
    (Pi.single (Sum.inl (π φ)) 1)
  rw [lapTriad_mulVec_inl, QuotientAddGroup.mk_sub, sub_eq_zero, QuotientAddGroup.mk_nsmul,
    QuotientAddGroup.mk_sum] at this
  rw [this]
  exact Finset.sum_congr rfl fun i _ => by simp only [triR, map_add]

/-- **The triads' Laplacian on the graph side, column `inr`**. -/
theorem triR_rel (π : ℤ × ℤ →+ P) (q : ℕ) (φ : ℤ × ℤ) :
    (3 : ℕ) • triR (M := lapTriad (3 : ℤ) (biadj fun i => π (offs i))) (q := q) π φ =
      ∑ i, triL π (φ - offs i) := by
  have := mk_mulVec_eq_zero (lapTriad (3 : ℤ) (biadj fun i => π (offs i))) q
    (Pi.single (Sum.inr (π φ)) 1)
  rw [lapTriad_mulVec_inr, QuotientAddGroup.mk_sub, sub_eq_zero, QuotientAddGroup.mk_nsmul,
    QuotientAddGroup.mk_sum] at this
  rw [this]
  exact Finset.sum_congr rfl fun i _ => by simp only [triL, map_sub]

theorem gpow_zero' : (gpow 0 : CurveRing) = 1 := by simp [gpow]

theorem gpow_sub_mul (φ e : ℤ × ℤ) : (gpow (φ - e) : CurveRing) * gpow e = gpow φ := by
  rw [← Units.val_mul, ← gpow_add, sub_add_cancel]

theorem gpow_one_zero : (gpow ((1 : ℤ), (0 : ℤ)) : CurveRing) = gUnit := by simp [gpow]

theorem gpow_zero_one : (gpow ((0 : ℤ), (1 : ℤ)) : CurveRing) = hUnit := by simp [gpow]

/-- **G4 for the triads**: the graph side modulo `3^J` and `Q_L(𝔸 v)/3^J` have the same size. -/
theorem index_graphSub_lapTriad (L : AddSubgroup (ℤ × ℤ)) (π : ℤ × ℤ →+ P)
    (hπ : Function.Surjective π) (hker : π.ker = L) {k : ℕ} (hk : ((0 : ℤ), (3 : ℤ) ^ k) ∈ L)
    (J : ℕ) :
    (graphSub (lapTriad (3 : ℤ) (biadj fun i => π (offs i))) (3 ^ J)).index =
      (nsmulSubgroup (Quot v L) (3 ^ J)).index := by
  set M := lapTriad (3 : ℤ) (biadj fun i => π (offs i))
  have hM : IsTranslInv P M := lapTriad_isTranslInv _
  set τ := tauG hM (3 ^ J) π
  have hq : ∀ x : GraphQ M (3 ^ J), (3 ^ J : ℤ) • x = 0 := fun x => by
    have := zsmul_graphQ M (3 ^ J) x; push_cast at this; exact this
  set δ₁ := triR (M := M) (q := 3 ^ J) π 0
  set δ₂ := triL (M := M) (q := 3 ^ J) π 0
  have hrel₁ : (1 + (hUnit : CurveRing)) * gUnit * m₁ = combP m₁ m₂
      (-1 - 2 * Polynomial.X - Polynomial.X ^ 2) (3 + 3 * Polynomial.X) := by
    simp only [combP, map_sub, map_add, map_neg, map_mul, map_pow, map_one, Polynomial.aeval_X,
      map_ofNat]
    linear_combination (1 + (hUnit : CurveRing)) * triads_rel_one
  have hrel₂ : (1 + (hUnit : CurveRing)) * gUnit * m₂ = combP m₁ m₂
      (-3 * Polynomial.X - 3 * Polynomial.X ^ 2) (8 * Polynomial.X) := by
    simp only [combP, map_sub, map_neg, map_mul, map_pow, Polynomial.aeval_X,
      map_ofNat]
    linear_combination -triads_rel_two + 3 * (hUnit : CurveRing) * triads_rel_one
  have hl : ∀ φ, (3 : ℕ) • triL (M := M) (q := 3 ^ J) π φ = ∑ i, triR π (offs i + φ) :=
    triL_rel π (3 ^ J)
  have hr : ∀ φ, (3 : ℕ) • triR (M := M) (q := 3 ^ J) π φ = ∑ i, triL π (φ - offs i) :=
    triR_rel π (3 ^ J)
  have hgr₁ : (1 + τ (.ofAdd (0, 1))) (τ (.ofAdd (1, 0)) δ₁) =
      thetaP (τ (.ofAdd (0, 1))) δ₁ δ₂ (-1 - 2 * Polynomial.X - Polynomial.X ^ 2)
        (3 + 3 * Polynomial.X) := by
    have h0 := hl 0
    have h1 := hl (0, 1)
    simp only [thetaP, map_sub, map_add, map_neg, map_mul, map_one, Polynomial.aeval_X,
      map_ofNat, end_add_apply, end_sub_apply, end_mul_apply, end_one_apply, end_neg_apply', sq,
      AddMonoid.End.ofNat_apply, τ, δ₁, δ₂, tauG_triL, tauG_triR, Fin.sum_univ_three] at h0 h1 ⊢
    simp only [offs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Prod.mk_add_mk, add_zero, zero_add] at h0 h1 ⊢
    norm_num at h0 h1 ⊢
    linear_combination (norm := module) -h0 - h1
  have hgr₂ : (1 + τ (.ofAdd (0, 1))) (τ (.ofAdd (1, 0)) δ₂) =
      thetaP (τ (.ofAdd (0, 1))) δ₁ δ₂ (-3 * Polynomial.X - 3 * Polynomial.X ^ 2)
        (8 * Polynomial.X) := by
    have h0 := hr (1, 1)
    have h1 := hl (0, 1)
    simp only [thetaP, map_sub, map_neg, map_mul, Polynomial.aeval_X,
      map_ofNat, end_add_apply, end_sub_apply, end_mul_apply, end_one_apply, end_neg_apply', sq,
      AddMonoid.End.ofNat_apply, τ, δ₁, δ₂, tauG_triL, tauG_triR, Fin.sum_univ_three] at h0 h1 ⊢
    simp only [offs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, zero_add,
      sub_zero] at h0 h1 ⊢
    norm_num at h0 h1 ⊢
    linear_combination (norm := module) -h0 - 3 • h1
  obtain ⟨Θ, hΘ⟩ := exists_thetaQ τ δ₁ δ₂ L (Or.inr rfl) m₁_mem m₂_mem
    (fun y hy => exists_gen_v hy)
    (fun αβ a b hb h => polyOf_eq_zero_v hb h) hq hk (fun e he => tauG_trivial hM _ hker e he)
    hrel₁ hrel₂ hgr₁ hgr₂
  -- the map `Ψ`
  set ψ : P ⊕ P → QuotQ v L J := Sum.elim
    (fun p => psi0 L J m₂_mem (Function.surjInv hπ p))
    (fun p => psi0 L J m₁_mem (Function.surjInv hπ p))
  have hψl : ∀ φ, ψ (Sum.inl (π φ)) = psi0 L J m₂_mem φ := psi0_surjInv hπ hker m₂_mem
  have hψr : ∀ φ, ψ (Sum.inr (π φ)) = psi0 L J m₁_mem φ := psi0_surjInv hπ hker m₁_mem
  have hqQ : ∀ x : QuotQ v L J, (3 ^ J) • x = 0 := fun x => by
    induction x using QuotientAddGroup.induction_on with
    | H y => exact (QuotientAddGroup.eq_zero_iff _).2 (mem_nsmulSubgroup_iff.2 ⟨y, rfl⟩)
  have hgi : ((gUnit⁻¹ : CurveRingˣ) : CurveRing) * gUnit = 1 := Units.inv_mul gUnit
  have hhi : ((hUnit⁻¹ : CurveRingˣ) : CurveRing) * hUnit = 1 := Units.inv_mul hUnit
  have hcol : ∀ w, psiHom ψ (M *ᵥ Pi.single w 1) = 0 := by
    rintro (w | w) <;> obtain ⟨φ, rfl⟩ := hπ w
    · rw [lapTriad_mulVec_inl, map_sub, map_nsmul, map_sum, psiHom_single, hψl]
      simp only [psiHom_single, ← map_add (f := π), hψr]
      unfold psi0
      rw [← map_nsmul, ← map_sum, ← map_sub]
      refine (congrArg (qOf v L J) (Subtype.ext ?_)).trans (map_zero _)
      simp only [AddSubgroup.coe_sub, AddSubmonoidClass.coe_nsmul,
        nsmul_eq_mul, gpow_add, Units.val_mul, Fin.sum_univ_three, offs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        gpow_one_zero, gpow_zero_one, gpow_zero', ZeroMemClass.coe_zero]
      push_cast
      linear_combination -(gpow φ : CurveRing) * triads_rel_one
    · rw [lapTriad_mulVec_inr, map_sub, map_nsmul, map_sum, psiHom_single, hψr]
      simp only [psiHom_single, ← map_sub (f := π), hψl]
      unfold psi0
      rw [← map_nsmul, ← map_sum, ← map_sub]
      refine (congrArg (qOf v L J) (Subtype.ext ?_)).trans (map_zero _)
      have hA := gpow_sub_mul φ (1, 0)
      have hB := gpow_sub_mul φ (0, 1)
      rw [gpow_one_zero] at hA
      rw [gpow_zero_one] at hB
      simp only [AddSubgroup.coe_sub, AddSubmonoidClass.coe_nsmul,
        nsmul_eq_mul, Fin.sum_univ_three, offs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sub_zero,
        ZeroMemClass.coe_zero]
      push_cast
      set G : CurveRing := ((gpow φ : CurveRingˣ) : CurveRing)
      set E : CurveRing := 3 * (G * m₁) - (G * m₂ + gpow (φ - (1, 0)) * m₂ +
        gpow (φ - (0, 1)) * m₂)
      have key : (gUnit : CurveRing) * hUnit * E = 0 := by
        linear_combination G * triads_rel_two - (hUnit : CurveRing) * m₂ * hA -
          (gUnit : CurveRing) * m₂ * hB
      linear_combination ((gUnit⁻¹ : CurveRingˣ) : CurveRing) * ((hUnit⁻¹ : CurveRingˣ) :
        CurveRing) * key - E * ((hUnit⁻¹ : CurveRingˣ) : CurveRing) * hUnit * hgi - E * hhi
  set Ψ : GraphQ M (3 ^ J) →+ QuotQ v L J :=
    QuotientAddGroup.lift _ (psiHom ψ) (psiHom_le_ker ψ hqQ hcol)
  have hΨ : ∀ w, Ψ (Pi.single w (1 : ℤ) : P ⊕ P → ℤ) = ψ w := fun w => psiHom_single ψ w
  have hsurj : Function.Surjective Ψ := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      induction y using QuotientAddGroup.induction_on with
      | H y =>
        exact qOf_mem L J m₁_mem m₂_mem (fun y hy => exists_gen_v hy) hk Ψ.range
          (fun i => ⟨_, (hΨ (Sum.inr (π (0, i)))).trans (hψr _)⟩)
          (fun i => ⟨_, (hΨ (Sum.inl (π (0, i)))).trans (hψl _)⟩) y
  refine index_eq_of_comp_eq Ψ Θ hsurj fun w => ?_
  rw [hΨ]
  rcases w with p | p <;> obtain ⟨φ, rfl⟩ := hπ p
  · rw [hψl]
    have := (hΘ φ).2
    change Θ (psi0 L J m₂_mem φ) = _ at this
    rw [this]
    change tauG hM (3 ^ J) π (.ofAdd φ) (triL π 0) = _
    rw [tauG_triL, add_zero]
  · rw [hψr]
    have := (hΘ φ).1
    change Θ (psi0 L J m₁_mem φ) = _ at this
    rw [this]
    change tauG hM (3 ^ J) π (.ofAdd φ) (triR π 0) = _
    rw [tauG_triR, add_zero]

end Triads

end CurveRing

end Sandpile
