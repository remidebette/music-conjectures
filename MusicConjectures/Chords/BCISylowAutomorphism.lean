module

public import MusicConjectures.Chords.BCICellCount
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Sylow
public import TauCeti.GroupTheory.TitsSystem.NormalSubgroup

/-!
# An automorphism of large prime order does not fix a Sylow subgroup

Let `G` be a finite group with a Tits system `(B, N)`, two simple reflections and root groups
(`TitsSystem.RootGroups`), in characteristic `p`, where `B` is the `p`-group `U`, and let `Γ` be a
normal subgroup that contains `⁅V, V⁆ ≠ 1`.

* `RootGroups.relIndex_eq_index_of_normal`, `RootGroups.center_eq_bot_of_normal`: the index of
  `B ∩ Γ` in `Γ` is that of `B` in `G`, and the centre of `Γ` is trivial.
* `RootGroups.eq_one_of_pow_eq_one_of_normal`: an automorphism `φ` of `Γ` of prime order `r` does
  not preserve the Sylow subgroup `U ∩ Γ`, if `r` is larger than `1 + |X i|` and divides no
  `p ^ k - 1` with `p ^ k < |U|`. Indeed `φ` fixes the elements of `U ∩ Γ`
  (`MulAut.apply_eq_of_pow_eq_one`), so it preserves the intersections of `Γ` with the two
  parabolic subgroups over `B`; as `B` has less than `r` cosets in them, `φ` fixes their elements.

This is for the group `²F₄(2)`, with `r = 13` (`notes/problems/bci-lie-type-argument.md`).
-/

@[expose] public section

/-- An automorphism `φ` with `φ ^ r = 1` fixes the elements of a `p`-subgroup `A` that it preserves,
if `|A| < p ^ e` and `r` divides no `p ^ k - 1` with `0 < k < e`; and if `|A| = p ^ e` it fixes them
or fixes only 1. -/
theorem MulAut.apply_eq_of_pow_eq_one_aux {Γ : Type*} [Group Γ] {p r e : ℕ} [Fact p.Prime]
    [Fact r.Prime] (hpr : r ≠ p) (he : ∀ k, 0 < k → k < e → ¬ r ∣ p ^ k - 1) {φ : MulAut Γ}
    (hφ : φ ^ r = 1) {A : Subgroup Γ} [Finite A] (hA : IsPGroup p A) (hφA : ∀ x ∈ A, φ x ∈ A)
    (hc : Nat.card A ≤ p ^ e) :
    (∀ x ∈ A, φ x = x) ∨ Nat.card A = p ^ e ∧ ∀ x ∈ A, φ x = x → x = 1 := by
  classical
  have hp : p.Prime := Fact.out
  have hr : r.Prime := Fact.out
  have := Fintype.ofFinite A
  let f : A → A := fun x => ⟨φ x, hφA x x.2⟩
  have hf : ∀ (k : ℕ) (x : A), (f^[k] x : Γ) = (φ ^ k) x := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply, pow_succ]
      exact ih (f x)
  have h1 : f^[r ^ 1] = id := by
    funext x
    apply Subtype.ext
    rw [pow_one, hf, hφ]
    rfl
  let F : Subgroup A := (φ.toMonoidHom.eqLocus (MonoidHom.id Γ)).subgroupOf A
  have hF : Nat.card (Function.fixedPoints f) = Nat.card F :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x =>
      ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩)
  have h2 := Equiv.Perm.card_fixedPoints_modEq h1
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hF] at h2
  obtain ⟨a, ha⟩ := hA.exists_card_eq
  obtain ⟨b, hb⟩ := (hA.to_subgroup F).exists_card_eq
  have hle : Nat.card F ≤ Nat.card A := Subgroup.card_le_card_group F
  have hba : b ≤ a := (Nat.pow_le_pow_iff_right hp.one_lt).1 (ha ▸ hb ▸ hle)
  rcases hba.eq_or_lt with rfl | hlt
  · left
    have : F = ⊤ := Subgroup.eq_top_of_card_eq F (hb.trans ha.symm)
    exact fun x hx => (this ▸ Subgroup.mem_top (⟨x, hx⟩ : A) : (⟨x, hx⟩ : A) ∈ F)
  right
  have h3 : r ∣ p ^ b * (p ^ (a - b) - 1) := by
    have := (Nat.modEq_iff_dvd' (hb ▸ ha ▸ hle)).1 (ha ▸ hb ▸ h2.symm)
    rwa [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hba]
  have h4 : r ∣ p ^ (a - b) - 1 := (hr.dvd_mul.1 h3).resolve_left fun h =>
    hpr ((Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow h))
  have h5 : e ≤ a - b := not_lt.1 fun h => he _ (by omega) h h4
  have h6 : a ≤ e := (Nat.pow_le_pow_iff_right hp.one_lt).1 (ha ▸ hc)
  obtain rfl : b = 0 := by omega
  obtain rfl : a = e := by omega
  refine ⟨ha, fun x hx h => ?_⟩
  have h7 : F = ⊥ := Subgroup.card_eq_one.1 (by rw [hb, pow_zero])
  have h8 : (⟨x, hx⟩ : A) ∈ F := h
  rw [h7, Subgroup.mem_bot] at h8
  exact congrArg Subtype.val h8

/-- An automorphism `φ` with `φ ^ r = 1` fixes the elements of a `p`-subgroup `A` that it preserves,
if `r` divides no `p ^ k - 1` with `0 < k < e`, and `|A| ≤ p ^ e`, and `A` is not commutative if
`|A| = p ^ e`. -/
theorem MulAut.apply_eq_of_pow_eq_one {Γ : Type*} [Group Γ] {p r e : ℕ} [Fact p.Prime]
    [Fact r.Prime] (hpr : r ≠ p) (he : ∀ k, 0 < k → k < e → ¬ r ∣ p ^ k - 1) {φ : MulAut Γ}
    (hφ : φ ^ r = 1) {A : Subgroup Γ} [Finite A] (hA : IsPGroup p A) (hφA : ∀ x ∈ A, φ x ∈ A)
    (hc : Nat.card A ≤ p ^ e) (hn : Nat.card A = p ^ e → ∃ x ∈ A, ∃ y ∈ A, x * y ≠ y * x) :
    ∀ x ∈ A, φ x = x := by
  refine (MulAut.apply_eq_of_pow_eq_one_aux hpr he hφ hA hφA hc).resolve_right ?_
  rintro ⟨h1, h2⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hn h1
  -- the centre of `A`
  let Z : Subgroup Γ := (Subgroup.center A).map A.subtype
  have hZA : Z ≤ A := Subgroup.map_subtype_le _
  have hsurj : ∀ y ∈ A, ∃ z ∈ A, φ z = y := by
    intro y hy
    have hinj : Function.Injective fun z : A => (⟨φ z, hφA z z.2⟩ : A) := fun a b h =>
      Subtype.ext (φ.injective (congrArg Subtype.val h))
    obtain ⟨z, hz⟩ := Finite.surjective_of_injective hinj ⟨y, hy⟩
    exact ⟨z, z.2, congrArg Subtype.val hz⟩
  have hφZ : ∀ z ∈ Z, φ z ∈ Z := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨⟨φ z, hφA z z.2⟩, Subgroup.mem_center_iff.2 fun ⟨y, hy⟩ => Subtype.ext ?_, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hsurj y hy
    have := congrArg Subtype.val (Subgroup.mem_center_iff.1 hz ⟨w, hw⟩)
    exact (map_mul φ _ _).symm.trans ((congrArg φ this).trans (map_mul φ _ _))
  have : Finite Z := Finite.of_injective _ (Subgroup.inclusion_injective hZA)
  have hZlt : Nat.card Z < p ^ e := by
    rw [← h1]
    refine lt_of_le_of_ne (Subgroup.card_le_of_le hZA) fun h => ?_
    have h3 := Subgroup.eq_of_le_of_card_ge hZA h.ge
    obtain ⟨z, hz, rfl⟩ := (h3 ▸ hx : x ∈ Z)
    exact hxy (congrArg Subtype.val (Subgroup.mem_center_iff.1 hz ⟨y, hy⟩)).symm
  have hZ := (MulAut.apply_eq_of_pow_eq_one_aux hpr he hφ (hA.to_le hZA) hφZ hZlt.le).resolve_right
    fun h => hZlt.ne h.1
  have : Nontrivial A := ⟨⟨x, hx⟩, 1, fun h => hxy (by
    obtain rfl : x = 1 := congrArg Subtype.val h
    simp)⟩
  obtain ⟨⟨z, hz⟩, hz1⟩ := @exists_ne _ hA.center_nontrivial 1
  have h4 : (z : Γ) ∈ Z := ⟨z, hz, rfl⟩
  exact hz1 (Subtype.ext (Subtype.ext (h2 _ z.2 (hZ _ h4))))

namespace TauCeti.TitsSystem

variable {G : Type*} [Group G] {T : TitsSystem G}

/-- The parabolic subgroup of one simple reflection is the union of two cells. -/
theorem mem_standardParabolic_singleton {i : T.simple} {g : G}
    (hg : g ∈ T.standardParabolic {i}) :
    g ∈ T.subgroupB ∨ g ∈ T.bruhatCell (i : T.WeylGroup) := by
  obtain ⟨w, hw, hg⟩ := T.mem_standardParabolic_iff.1 hg
  rw [Set.image_singleton] at hw
  obtain ⟨n, rfl⟩ := Subgroup.mem_closure_singleton.1 hw
  have hs : (i : T.WeylGroup) * i = 1 := mul_eq_one_iff_eq_inv.2 (T.inv_simple i.2).symm
  rcases Int.even_or_odd' n with ⟨n, rfl | rfl⟩
  · rw [zpow_mul, zpow_two, hs, one_zpow, T.bruhatCell_one] at hg
    exact .inl hg
  · rw [zpow_add, zpow_mul, zpow_two, hs, one_zpow, one_mul, zpow_one] at hg
    exact .inr hg

namespace RootGroups

variable {p q : ℕ} (R : T.RootGroups p q)

/-- A normal subgroup that contains `⁅V, V⁆ ≠ 1` is not in `B`, if `B` contains no normal subgroup
but 1. -/
theorem not_le_subgroupB_of_normal (hcore : T.subgroupB.normalCore = ⊥) (hVV : ⁅R.V, R.V⁆ ≠ ⊥)
    {Γ : Subgroup G} [Γ.Normal] (hVVΓ : ⁅R.V, R.V⁆ ≤ Γ) : ¬ Γ ≤ T.subgroupB := fun h =>
  hVV (eq_bot_iff.2 (hVVΓ.trans (hcore ▸ Subgroup.normal_le_normalCore.2 h)))

/-- For a normal subgroup `Γ` that contains `⁅V, V⁆ ≠ 1`, the group is `Γ B`. -/
theorem sup_subgroupB_eq_top (hirr : T.IsIrreducible) (hcore : T.subgroupB.normalCore = ⊥)
    (hVV : ⁅R.V, R.V⁆ ≠ ⊥) {Γ : Subgroup G} [Γ.Normal] (hVVΓ : ⁅R.V, R.V⁆ ≤ Γ) :
    Γ ⊔ T.subgroupB = ⊤ :=
  (T.le_normalCore_or_sup_eq_top_of_normal hirr Γ).resolve_left fun h =>
    R.not_le_subgroupB_of_normal hcore hVV hVVΓ (h.trans (Subgroup.normalCore_le _))

/-- The index of `B ∩ Γ` in such a subgroup `Γ` is that of `B` in the group. -/
theorem relIndex_eq_index_of_normal [Finite G] (hirr : T.IsIrreducible)
    (hcore : T.subgroupB.normalCore = ⊥) (hVV : ⁅R.V, R.V⁆ ≠ ⊥) {Γ : Subgroup G} [Γ.Normal]
    (hVVΓ : ⁅R.V, R.V⁆ ≤ Γ) : T.subgroupB.relIndex Γ = T.subgroupB.index := by
  have h1 : Γ.relIndex T.subgroupB = Γ.index := by
    rw [← Subgroup.relIndex_sup_left, R.sup_subgroupB_eq_top hirr hcore hVV hVVΓ,
      Subgroup.relIndex_top_right]
  refine Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := T.subgroupB)) ?_
  rw [Subgroup.card_mul_index, ← Γ.card_mul_index, ← h1, ← Γ.relIndex_mul_card T.subgroupB,
    ← T.subgroupB.relIndex_mul_card Γ, inf_comm Γ]
  ring

/-- Such a subgroup `Γ` has a trivial centre. -/
theorem center_eq_bot_of_normal (hirr : T.IsIrreducible)
    (hcore : T.subgroupB.normalCore = ⊥) (hVV : ⁅R.V, R.V⁆ ≠ ⊥) {Γ : Subgroup G} [Γ.Normal]
    (hVVΓ : ⁅R.V, R.V⁆ ≤ Γ) : Subgroup.center Γ = ⊥ := by
  have hVB : ⁅R.V, R.V⁆ ≤ T.subgroupB := (Subgroup.commutator_le_self _).trans R.V_le
  set Z : Subgroup G := (Subgroup.center Γ).map Γ.subtype with hZ
  have h1 : Z.Normal := inferInstance
  have h2 : Z = ⊥ := by
    refine (T.le_normalCore_or_sup_eq_top_of_normal hirr Z).elim
      (fun h => eq_bot_iff.2 (hcore ▸ h)) fun h => ?_
    -- otherwise `Z B` normalises `Γ ∩ B`
    have hN : (Γ ⊓ T.subgroupB).Normal := by
      have hB : ∀ b ∈ T.subgroupB, ∀ x ∈ Γ ⊓ T.subgroupB, b * x * b⁻¹ ∈ Γ ⊓ T.subgroupB :=
        fun b hb x hx => ⟨(inferInstance : Γ.Normal).conj_mem x hx.1 b,
          T.subgroupB.mul_mem (T.subgroupB.mul_mem hb hx.2) (T.subgroupB.inv_mem hb)⟩
      have hZ' : ∀ z ∈ Z, ∀ x ∈ Γ ⊓ T.subgroupB, z * x * z⁻¹ ∈ Γ ⊓ T.subgroupB := by
        rintro _ ⟨z, hz, rfl⟩ x hx
        have h3 := congrArg Subtype.val (Subgroup.mem_center_iff.1 hz ⟨x, hx.1⟩)
        have h4 : (z : G) * x * (z : G)⁻¹ = x := mul_inv_eq_iff_eq_mul.2 h3.symm
        exact h4.symm ▸ hx
      constructor
      intro x hx g
      obtain ⟨z, hz, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 (h ▸ Subgroup.mem_top g)
      have := hZ' z hz _ (hB b hb x hx)
      simpa only [mul_inv_rev, mul_assoc] using this
    exact (R.not_le_subgroupB_of_normal hcore hVV (le_inf hVVΓ hVB) inf_le_right).elim
  exact (Subgroup.map_eq_bot_iff_of_injective _ Γ.subtype_injective).1 h2

/-- **The automorphisms of prime order `r` of a normal subgroup `Γ` that preserve `U ∩ Γ` are
trivial**, for a finite group with root groups and two simple reflections, if `B = U`, if
`1 + |X i| < r`, and if `|U| ≤ p ^ e`, where `r` divides no `p ^ k - 1` with `0 < k < e`. -/
theorem eq_one_of_pow_eq_one_of_normal [Finite G] {Γ : Subgroup G} [Γ.Normal]
    (hVVΓ : ⁅R.V, R.V⁆ ≤ Γ) [Fact p.Prime] {r e : ℕ} [Fact r.Prime]
    (hpr : r ≠ p) (he : ∀ k, 0 < k → k < e → ¬ r ∣ p ^ k - 1) (hBU : T.subgroupB ≤ R.U)
    {a b : T.simple} (hab : ∀ i, i = a ∨ i = b) (hirr : T.IsIrreducible)
    (hcore : T.subgroupB.normalCore = ⊥) (hVV : ⁅R.V, R.V⁆ ≠ ⊥) (hU : Nat.card R.U ≤ p ^ e)
    (hX : ∀ i, Nat.card (R.X i) + 1 < r) {φ : MulAut Γ} (hφ : φ ^ r = 1)
    (hφU : ∀ x : Γ, (x : G) ∈ R.U → (φ x : G) ∈ R.U) : φ = 1 := by
  classical
  have hr : r.Prime := Fact.out
  have hp : p.Prime := Fact.out
  have hVVV : ⁅R.V, R.V⁆ ≤ R.V := Subgroup.commutator_le_self _
  -- `Γ B` is the whole group
  have hΓB : Γ ⊔ T.subgroupB = ⊤ := R.sup_subgroupB_eq_top hirr hcore hVV hVVΓ
  -- `φ` fixes the elements of `Q = U ∩ Γ`
  have hQp : IsPGroup p (R.U.subgroupOf Γ) :=
    R.isPGroup.comap_of_injective _ (Subgroup.subtype_injective _)
  have hcardQ : Nat.card (R.U.subgroupOf Γ) = Nat.card (R.U ⊓ Γ : Subgroup G) := by
    rw [← Subgroup.subgroupOf_map_subtype]
    exact (Nat.card_congr ((R.U.subgroupOf Γ).equivMapOfInjective _
      (Subgroup.subtype_injective _)).toEquiv)
  have hQ : ∀ x ∈ R.U.subgroupOf Γ, φ x = x := by
    refine MulAut.apply_eq_of_pow_eq_one hpr he hφ hQp hφU ?_ fun h => ?_
    · rw [hcardQ]
      exact (Subgroup.card_le_of_le inf_le_left).trans hU
    · have h1 : R.U ⊓ Γ = R.U := Subgroup.eq_of_le_of_card_ge inf_le_left (by
        rw [← hcardQ, h]; exact hU)
      have hVΓ : R.V ≤ Γ := (le_sup_left.trans h1.ge).trans inf_le_right
      by_contra! hc
      refine hVV (Subgroup.commutator_eq_bot_iff_le_centralizer.2 fun v hv =>
        Subgroup.mem_centralizer_iff.2 fun w hw => ?_)
      exact congrArg Subtype.val (hc ⟨w, hVΓ hw⟩ (le_sup_left (a := R.V) hw) ⟨v, hVΓ hv⟩
        (le_sup_left (a := R.V) hv))
  -- `φ` preserves the intersections of `Γ` with the parabolic subgroups
  have hP : ∀ i, ∀ g : Γ, (g : G) ∈ T.standardParabolic {i} →
      (φ g : G) ∈ T.standardParabolic {i} := by
    intro i
    set A : Subgroup G := R.part {i}ᶜ ⊓ Γ with hA
    have hAU : A ≤ R.U := inf_le_left.trans (R.part_le_U _)
    have hconj : ∀ g : G, (∀ y ∈ A, g * y * g⁻¹ ∈ A) → (∀ y ∈ A, g⁻¹ * y * g ∈ A) →
        g ∈ Subgroup.normalizer (A : Set G) := fun g h1 h2 =>
      Subgroup.mem_normalizer_iff.2 fun y => ⟨h1 y, fun h => by
        have := h2 _ h
        simpa [mul_assoc] using this⟩
    have hBN : T.subgroupB ≤ Subgroup.normalizer (A : Set G) := by
      have h1 : ∀ g ∈ T.subgroupB, ∀ y ∈ A, g * y * g⁻¹ ∈ A := fun g hg y hy =>
        ⟨R.conj_mem_part hg hy.1, (inferInstance : Γ.Normal).conj_mem _ hy.2 g⟩
      exact fun g hg => hconj g (h1 g hg) fun y hy => by simpa using h1 _ (inv_mem hg) y hy
    have hN : Subgroup.normalizer (A : Set G) = T.standardParabolic {i} := by
      have hi : T.bruhatCell (i : T.WeylGroup) ⊆ Subgroup.normalizer (A : Set G) := by
        obtain ⟨n, hn⟩ := exists_rep (T := T) (i : T.WeylGroup)
        have hn' : ((n⁻¹ : T.subgroupN) : T.WeylGroup) = i := by
          rw [QuotientGroup.mk_inv, hn, T.inv_simple i.2]
        refine T.bruhatCell_subset_of_mem hBN (mem_bruhatCell_of_mk hn)
          (hconj _ (fun y hy => ⟨R.simple_conj_mem_part hn hy.1,
            (inferInstance : Γ.Normal).conj_mem _ hy.2 _⟩) fun y hy => ?_)
        have h1 : ((n⁻¹ : T.subgroupN) : G) * y * ((n⁻¹ : T.subgroupN) : G)⁻¹ ∈ A :=
          ⟨R.simple_conj_mem_part hn' hy.1, (inferInstance : Γ.Normal).conj_mem _ hy.2 _⟩
        rwa [Subgroup.coe_inv, inv_inv] at h1
      rw [← T.standardParabolic_eq_of_subgroupB_le hBN]
      congr 1
      ext j
      refine ⟨fun hj => ?_, ?_⟩
      · by_contra hji
        have h1 : T.standardParabolic Set.univ ≤ Subgroup.normalizer (A : Set G) := by
          refine (T.standardParabolic_le_iff _ _).2 ⟨hBN, fun k _ => ?_⟩
          have hk : k = i ∨ k = j := by
            have hji : j ≠ i := hji
            rcases hab i with h | h <;> rcases hab j with h' | h' <;>
              rcases hab k with h'' | h'' <;> simp_all
          rcases hk with rfl | rfl
          exacts [hi, hj]
        rw [T.standardParabolic_univ, top_le_iff, Subgroup.normalizer_eq_top_iff] at h1
        exact R.not_le_subgroupB_of_normal hcore hVV (Γ := A)
          (le_inf (hVVV.trans (R.V_le_part _)) hVVΓ) (hAU.trans R.U_le)
      · rintro rfl
        exact hi
    intro g hg
    rw [← hN] at hg ⊢
    have key : ∀ g : Γ, (g : G) ∈ Subgroup.normalizer (A : Set G) → ∀ y ∈ A,
        (φ g : G) * y * (φ g : G)⁻¹ ∈ A := by
      intro g hg y hy
      have h1 := (Subgroup.mem_normalizer_iff.1 hg y).1 hy
      have h2 : φ (g * ⟨y, hy.2⟩ * g⁻¹) = g * ⟨y, hy.2⟩ * g⁻¹ := hQ _ (hAU h1)
      rw [map_mul, map_mul, hQ ⟨y, hy.2⟩ (hAU hy), map_inv] at h2
      have h3 := congrArg Subtype.val h2
      exact (congrArg (· ∈ A) h3).mpr h1
    refine hconj _ (key g hg) fun y hy => ?_
    have := key g⁻¹ (inv_mem hg) y hy
    rwa [map_inv, Subgroup.coe_inv, inv_inv] at this
  -- `φ` fixes the elements of these intersections
  have hfix : ∀ i, ∀ g : Γ, (g : G) ∈ T.standardParabolic {i} → φ g = g := by
    intro i g hg
    obtain ⟨n, hn⟩ := exists_rep (T := T) (i : T.WeylGroup)
    have hgk : ∀ k : ℕ, ((φ ^ k) g : G) ∈ T.standardParabolic {i} := by
      intro k
      induction k with
      | zero => exact hg
      | succ k ih => rw [pow_succ']; exact hP i _ ih
    have hlab : ∀ k : ℕ, ∃ l : Option (R.X i),
        (l.elim 1 fun x => (x : G) * n)⁻¹ * ((φ ^ k) g : G) ∈ T.subgroupB := by
      intro k
      rcases mem_standardParabolic_singleton (hgk k) with h | h
      · exact ⟨none, by simpa using h⟩
      · obtain ⟨x, hx, c, hc, e⟩ := R.exists_of_mem_bruhatCell_simple hn h
        exact ⟨some ⟨x, hx⟩, by simpa [e, mul_assoc] using hc⟩
    choose l hl using hlab
    have := Fintype.ofFinite (R.X i)
    obtain ⟨k, j, hkj, hlkj⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin r => l k) (by
      rw [Fintype.card_option, Fintype.card_fin, ← Nat.card_eq_fintype_card]
      exact hX i)
    wlog hlt : (k : ℕ) < j generalizing k j
    · exact this j k hkj.symm hlkj.symm (by
        have : (k : ℕ) ≠ j := fun h => hkj (Fin.ext h)
        omega)
    set h := (φ ^ (k : ℕ)) g with hh
    set m : ℕ := j - k with hm
    have hjk : (φ ^ (j : ℕ)) g = (φ ^ m) h := by
      rw [hh, ← MulAut.mul_apply, ← pow_add]
      congr 2
      omega
    let u : Γ := h⁻¹ * (φ ^ m) h
    have hu : u ∈ R.U.subgroupOf Γ := by
      have h1 := mul_mem (inv_mem (hl k)) (hl j)
      have hlkj : l k = l j := hlkj
      rw [hlkj, hjk] at h1
      refine hBU ?_
      simpa [u, mul_assoc] using h1
    have hum : ∀ t : ℕ, (φ ^ t) u = u := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [pow_succ, MulAut.mul_apply, hQ u hu, ih]
    have h2 : ∀ t : ℕ, ((φ ^ m) ^ t) h = h * u ^ t := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, hum, pow_succ', ← mul_assoc]
        congr 1
        simp [u]
    have h3 : u ^ r = 1 := by
      have := h2 r
      rw [← pow_mul, mul_comm, pow_mul, hφ, one_pow] at this
      simpa using this.symm
    have h4 : u = 1 := by
      obtain ⟨s, hs⟩ := hQp ⟨u, hu⟩
      have hs : u ^ p ^ s = 1 := congrArg Subtype.val hs
      have hco : Nat.Coprime r (p ^ s) := ((Nat.coprime_primes hr hp).2 hpr).pow_right s
      exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hco (orderOf_dvd_of_pow_eq_one h3)
        (orderOf_dvd_of_pow_eq_one hs))
    have h5 : (φ ^ m) h = h := by
      have := h2 1
      rwa [h4, pow_one, one_pow, mul_one] at this
    have h6 : φ h = h := by
      have hco : Nat.Coprime m (orderOf φ) := by
        refine Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hφ) ?_
        refine (hr.coprime_iff_not_dvd.2 fun hd => ?_).symm
        have := Nat.le_of_dvd (by omega) hd
        have := j.2
        omega
      obtain ⟨t, ht⟩ := exists_pow_eq_self_of_coprime hco
      have := h2 t
      rwa [ht, h4, one_pow, mul_one] at this
    refine (φ ^ (k : ℕ)).injective ?_
    rw [← MulAut.mul_apply, ← pow_succ, pow_succ', MulAut.mul_apply]
    exact h6
  -- they generate `Γ`
  let M : Subgroup G := ⨆ i, T.standardParabolic {i} ⊓ Γ
  have hMΓ : M ≤ Γ := iSup_le fun _ => inf_le_right
  have hBM : T.subgroupB ≤ Subgroup.normalizer (M : Set G) := by
    have h1 : ∀ c ∈ T.subgroupB, ∀ y ∈ M, c * y * c⁻¹ ∈ M := fun c hc y hy => by
      have h2 : M ≤ M.comap (MulAut.conj c).toMonoidHom := iSup_le fun i z hz =>
        le_iSup (fun i => T.standardParabolic {i} ⊓ Γ) i
          ⟨mul_mem (mul_mem (T.subgroupB_le_standardParabolic _ hc) hz.1)
            ((T.standardParabolic {i}).inv_mem (T.subgroupB_le_standardParabolic _ hc)),
              (inferInstance : Γ.Normal).conj_mem _ hz.2 c⟩
      exact h2 hy
    exact fun c hc => Subgroup.mem_normalizer_iff.2 fun y => ⟨h1 c hc y, fun h => by
      simpa [mul_assoc] using h1 _ (inv_mem hc) _ h⟩
  have hM : M ⊔ T.subgroupB = ⊤ := by
    rw [eq_top_iff, ← T.standardParabolic_univ, T.standardParabolic_le_iff]
    refine ⟨le_sup_right, fun i _ g hg => ?_⟩
    obtain ⟨γ, hγ, c, hc, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 (hΓB ▸ Subgroup.mem_top g)
    refine mul_mem (le_sup_left (a := M) ((le_iSup (fun i => T.standardParabolic {i} ⊓ Γ) i)
      ⟨?_, hγ⟩)) (le_sup_right (a := M) hc)
    have := mul_mem (T.bruhatCell_subset_standardParabolic (Set.mem_singleton i) hg)
      (inv_mem (T.subgroupB_le_standardParabolic {i} hc))
    simpa using this
  have hΓM : Γ ≤ M := by
    intro γ hγ
    have h1 : γ ∈ ((M ⊔ T.subgroupB : Subgroup G) : Set G) := hM ▸ Subgroup.mem_top γ
    rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _ hBM] at h1
    obtain ⟨x, hx, c, hc, rfl⟩ := h1
    have hcΓ : c ∈ Γ := by simpa using mul_mem (inv_mem (hMΓ hx)) hγ
    exact mul_mem hx ((le_iSup (fun i => T.standardParabolic {i} ⊓ Γ) a)
      ⟨T.subgroupB_le_standardParabolic _ hc, hcΓ⟩)
  have hMF : M ≤ (φ.toMonoidHom.eqLocus (MonoidHom.id Γ)).map Γ.subtype :=
    iSup_le fun i g hg => ⟨⟨g, hg.2⟩, hfix i ⟨g, hg.2⟩ hg.1, rfl⟩
  refine MulEquiv.ext fun γ => ?_
  obtain ⟨x, hx, e⟩ := hMF (hΓM γ.2)
  obtain rfl : x = γ := Subtype.ext e
  exact hx

end RootGroups

end TauCeti.TitsSystem
