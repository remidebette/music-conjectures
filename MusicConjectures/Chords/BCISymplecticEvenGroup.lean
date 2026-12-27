module

public import MusicConjectures.Chords.BCISymplectic
public import MusicConjectures.Chords.BCIUnitary

/-!
# Two groups of transvections in characteristic 2

Let `ω` be a nondegenerate alternating form on a space `V` of dimension at least 3 over a finite
field `K` of characteristic 2, and `Γ` its isometry group. Let `v ≠ 0`, and let `u`, `w` be
orthogonal to `v` with `ω w u = 1`. In characteristic 2 the transvections with centre `v` are not
commutators of the elements of the group `siegelGroup ω v`, which is commutative. The proofs use a
larger 2-group, `flagGroup`: that group with the transvections with centre `u`.

* For `c` in `K`, let `b c` be the isometry `x ↦ x + c ω w x • v + c ω v x • w` (`flagMap`), and
  let `t s` be the transvection with centre `u` and parameter `s`. The commutator `D s c` of `t s`
  and `b c` is `x ↦ x + s c • (ω u x • v + ω v x • u) + s c ^ 2 ω v x • v`. If `s c = s' c'`, the
  product of `D s c` and `D s' c'` is the transvection with centre `v` and parameter
  `s c (c + c')` (`symplecticTransvection_eq_mul`).
* Let `M` be a subgroup of index 1 or 2 of `flagGroup`. If `K` has more than 4 elements, a group
  that has the commutators of `M` has all the transvections with centre `v`
  (`symplecticTransvection_mem_of_commutator_mem`).
* Let the image of `Γ` by an injective homomorphism be a normal subgroup, with trivial centraliser,
  of a finite group `G`. If the dimension is 4 and `q` is the order of `K`, an odd prime that
  divides no `2 ^ i - 1` with `2 ^ i < q ^ 4` does not divide the index of the image
  (`not_dvd_index_range_of_two`).

*Proof of the last statement.* Let `U` be the image of a Sylow 2-subgroup of `Γ` that contains
`flagGroup`; its order is `q ^ 4`. By Sylow's theorem `G` is the product of the image of `Γ` and the
normaliser of `U`, so if `r` divides the index, some `y` of order `r` normalises `U`. It normalises
the centre of `U`, which is neither 1 nor `U`, so it commutes with the centre, and then with `U`
(`commute_of_card_eq_prime_pow_of_le`). So it commutes with the transvections with centre `v`, and
conjugation by `y` permutes the groups of transvections, for these are conjugate in `Γ`. Then `y`
commutes with the image of `Γ` (`commute_of_map_conj_eq`), and it is 1.

The graph automorphism of `Sp(4, q)`, `q` even, does not permute the groups of transvections: this
is why the first step is made with a Sylow subgroup.
-/

@[expose] public section

/-- In a finite commutative group with more than 4 elements, a set `S` such that `c' - c` is in `S`
for `c`, `c'` not in `S` has two elements that are not 0. -/
theorem Set.exists_ne_zero_ne_of_sub_mem {K : Type*} [AddCommGroup K] [Finite K]
    (hK : 4 < Nat.card K) (S : Set K) (hS : ∀ c ∉ S, ∀ c' ∉ S, c' - c ∈ S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by
  classical
  by_contra! hc
  have h2 : S.ncard ≤ 2 := by
    by_contra! h
    obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := (Set.two_lt_ncard_iff (Set.toFinite S)).1 h
    by_cases ha0 : a = 0
    · subst ha0
      exact hbc (hc b hb c hc' hab.symm hac.symm)
    by_cases hb0 : b = 0
    · subst hb0
      exact hac (hc a ha c hc' ha0 hbc.symm)
    exact hab (hc a ha b hb ha0 hb0)
  have h3 : Sᶜ.ncard ≤ S.ncard := by
    rcases Sᶜ.eq_empty_or_nonempty with h | ⟨c, hcS⟩
    · rw [h, Set.ncard_empty]; exact Nat.zero_le _
    · exact Set.ncard_le_ncard_of_injOn (fun c' => c' - c) (fun c' h => hS c hcS c' h)
        (fun _ _ _ _ h => sub_left_injective h) (Set.toFinite S)
  have := Set.ncard_add_ncard_compl S
  omega

namespace LinearMap.BilinForm.IsAlt

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ω : LinearMap.BilinForm K V}
  (hω : ω.IsAlt)

/-- The isometry `x ↦ x + c ω w x • v + c ω v x • w`, for `w` orthogonal to `v`. -/
noncomputable def flagMap (v w : V) (c : K) : ω.isometryGroup :=
  hω.siegelMap v (c • w) * hω.symplecticTransvection v (-1)

theorem flagMap_apply {v w : V} (h : ω v w = 0) (c : K) (x : V) :
    (hω.flagMap v w c).1 x = x + (c * ω w x) • v + (c * ω v x) • w := by
  change (hω.siegelMap v (c • w)).1 ((hω.symplecticTransvection v (-1)).1 x) = _
  rw [hω.siegelMap_apply (by rw [map_smul, h, smul_zero]), hω.symplecticTransvection_apply]
  simp only [map_add, map_smul, LinearMap.smul_apply, hω.self_eq_zero,
    hω.apply_eq_zero_symm h, smul_eq_mul, mul_zero, add_zero]
  module

theorem flagMap_mem {v w : V} (h : ω v w = 0) (c : K) : hω.flagMap v w c ∈ siegelGroup ω v :=
  mul_mem (hω.siegelMap_mem (by rw [map_smul, h, smul_zero]))
    (hω.symplecticTransvection_mem_siegelGroup v _)

theorem flagMap_add {v w : V} (h : ω v w = 0) (c c' : K) :
    hω.flagMap v w (c + c') = hω.flagMap v w c * hω.flagMap v w c' := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  change _ = (hω.flagMap v w c).1 ((hω.flagMap v w c').1 x)
  simp only [hω.flagMap_apply h, map_add, map_smul, hω.self_eq_zero, h,
    hω.apply_eq_zero_symm h, smul_eq_mul, mul_zero, add_zero]
  module

theorem flagMap_neg {v w : V} (h : ω v w = 0) (c : K) :
    hω.flagMap v w (-c) = (hω.flagMap v w c)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← hω.flagMap_add h, neg_add_cancel]
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  rw [hω.flagMap_apply h, zero_mul, zero_mul, zero_smul, zero_smul, add_zero, add_zero]
  rfl

/-- The commutator of a transvection with centre `u` and of `flagMap`, in characteristic 2. -/
theorem commutator_flagMap_apply (h2 : (2 : K) = 0) {v u w : V} (hu : ω v u = 0) (hw : ω v w = 0)
    (hwu : ω w u = 1) (s c : K) (x : V) :
    ((hω.symplecticTransvection u s)⁻¹ * (hω.flagMap v w c)⁻¹ * hω.symplecticTransvection u s *
      hω.flagMap v w c).1 x =
      x + (s * c) • (ω u x • v + ω v x • u) + (s * c * c * ω v x) • v := by
  have h3 : (hω.flagMap v w c)⁻¹.1 u = u - c • v := by
    rw [← hω.flagMap_neg hw, hω.flagMap_apply hw, hwu, hu]
    module
  have h4 := hω.mul_symplecticTransvection_mul_inv (hω.flagMap v w c)⁻¹ u s
  rw [inv_inv, h3] at h4
  rw [mul_assoc, mul_assoc, ← mul_assoc (hω.flagMap v w c)⁻¹, h4, hω.symplecticTransvection_inv]
  change (hω.symplecticTransvection u (-s)).1 ((hω.symplecticTransvection (u - c • v) s).1 x) = _
  simp only [hω.symplecticTransvection_apply, map_add, map_smul, map_sub, LinearMap.sub_apply,
    LinearMap.smul_apply, hω.self_eq_zero, hω.apply_eq_zero_symm hu, smul_eq_mul, mul_zero,
    sub_zero, add_zero]
  have h5 : ∀ y : V, (2 : K) • y = 0 := fun y => by rw [h2, zero_smul]
  linear_combination (norm := module) -(s * c) • h5 (ω u x • v + ω v x • u)

/-- **A transvection as a product of two commutators**, in characteristic 2. -/
theorem symplecticTransvection_eq_mul (h2 : (2 : K) = 0) {v u w : V} (hu : ω v u = 0)
    (hw : ω v w = 0) (hwu : ω w u = 1) {s c s' c' : K} (h : s * c = s' * c') :
    hω.symplecticTransvection v (s * c * (c + c')) =
      ((hω.symplecticTransvection u s)⁻¹ * (hω.flagMap v w c)⁻¹ * hω.symplecticTransvection u s *
        hω.flagMap v w c) *
      ((hω.symplecticTransvection u s')⁻¹ * (hω.flagMap v w c')⁻¹ *
        hω.symplecticTransvection u s' * hω.flagMap v w c') := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  rw [Subgroup.coe_mul, mul_apply_eq_comp, hω.commutator_flagMap_apply h2 hu hw hwu,
    hω.commutator_flagMap_apply h2 hu hw hwu, hω.symplecticTransvection_apply, ← h]
  simp only [map_add, map_smul, hω.self_eq_zero, hu, hω.apply_eq_zero_symm hu, smul_eq_mul,
    mul_zero, add_zero]
  have h5 : ∀ y : V, (2 : K) • y = 0 := fun y => by rw [h2, zero_smul]
  linear_combination (norm := module) -(s * c) • h5 (ω u x • v + ω v x • u)

/-- **The transvections with centre `v`, from the commutators of a subgroup of index 1 or 2**, in
characteristic 2, if the field has more than 4 elements. -/
theorem symplecticTransvection_mem_of_commutator_mem [Finite K] (h2 : (2 : K) = 0)
    (hK : 4 < Nat.card K) {v u w : V} (hu : ω v u = 0) (hw : ω v w = 0) (hwu : ω w u = 1)
    {P M L : Subgroup ω.isometryGroup} (hPu : ∀ s, hω.symplecticTransvection u s ∈ P)
    (hPw : ∀ c, hω.flagMap v w c ∈ P) (hM : ∀ g ∈ P, ∀ k ∈ P, g ∉ M → k ∉ M → g⁻¹ * k ∈ M)
    (hL : ∀ g ∈ M, ∀ k ∈ M, g⁻¹ * k⁻¹ * g * k ∈ L) (a : K) :
    hω.symplecticTransvection v a ∈ L := by
  have hchar : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  have hne : ∀ {x y : K}, x ≠ y → x + y ≠ 0 := fun h h0 => h (CharTwo.add_eq_zero.1 h0)
  by_cases h : ∀ s, ∃ c, hω.flagMap v w c * hω.symplecticTransvection u s ∈ M
  · -- each transvection with centre `u` is in `M`, up to a `flagMap`
    obtain ⟨c, hc, c', hc', hc0, hc0', hcc⟩ := Set.exists_ne_zero_ne_of_sub_mem hK
      {c | hω.flagMap v w c ∈ M} fun c hc c' hc' => by
        change hω.flagMap v w (c' - c) ∈ M
        rw [sub_eq_neg_add, hω.flagMap_add hw, hω.flagMap_neg hw]
        exact hM _ (hPw c) _ (hPw c') hc hc'
    have h3 : ∀ s c, hω.flagMap v w c ∈ M → (hω.symplecticTransvection u s)⁻¹ *
        (hω.flagMap v w c)⁻¹ * hω.symplecticTransvection u s * hω.flagMap v w c ∈ L := by
      intro s c hc
      obtain ⟨d, hd⟩ := h s
      have h4 := hL _ hd _ hc
      have h5 : (hω.flagMap v w d)⁻¹ * (hω.flagMap v w c)⁻¹ * hω.flagMap v w d =
          (hω.flagMap v w c)⁻¹ := by
        rw [← hω.flagMap_neg hw, ← hω.flagMap_neg hw, ← hω.flagMap_add hw, ← hω.flagMap_add hw]
        congr 1
        ring
      rw [← h5]
      convert h4 using 1
      group
    have h6 := hω.symplecticTransvection_eq_mul h2 hu hw hwu (s := a / (c + c') / c) (c := c)
      (s' := a / (c + c') / c') (c' := c') (by field_simp)
    rw [div_mul_cancel₀ _ hc0, div_mul_cancel₀ _ (hne hcc)] at h6
    rw [h6]
    exact mul_mem (h3 _ _ hc) (h3 _ _ hc')
  · -- all the `flagMap` are in `M`
    push Not at h
    obtain ⟨s₀, h0⟩ := h
    have hu0 : hω.symplecticTransvection u s₀ ∉ M := fun h3 => h0 0 (by
      have h4 : hω.flagMap v w 0 = 1 := by
        have h5 := hω.flagMap_add hw 0 0
        rw [add_zero] at h5
        exact mul_eq_left.1 h5.symm
      rwa [h4, one_mul])
    have hb : ∀ c, hω.flagMap v w c ∈ M := fun c => by
      by_contra h3
      have h4 : hω.flagMap v w (-c) ∉ M := fun h5 => h3 (by
        rw [← neg_neg c, hω.flagMap_neg hw]
        exact inv_mem h5)
      refine h0 c ?_
      have h5 := hM _ (hPw _) _ (hPu s₀) h4 hu0
      rwa [hω.flagMap_neg hw, inv_inv] at h5
    obtain ⟨s, hs, s', hs', hs0, hs0', hss⟩ := Set.exists_ne_zero_ne_of_sub_mem hK
      {s | hω.symplecticTransvection u s ∈ M} fun s hs s' hs' => by
        change hω.symplecticTransvection u (s' - s) ∈ M
        rw [sub_eq_neg_add, hω.symplecticTransvection_add, ← hω.symplecticTransvection_inv]
        exact hM _ (hPu s) _ (hPu s') hs hs'
    obtain ⟨l, hl⟩ : IsSquare (a / (1 / s + 1 / s')) := FiniteField.isSquare_of_char_two
      ((CharP.eq K (ringChar.charP K) hchar)) _
    have h1 : 1 / s + 1 / s' ≠ 0 := hne fun h1 => hss (by
      rwa [one_div, one_div, inv_inj] at h1)
    have h6 := hω.symplecticTransvection_eq_mul h2 hu hw hwu (s := s) (c := l / s)
      (s' := s') (c' := l / s') (by field_simp)
    rw [show s * (l / s) * (l / s + l / s') = a by
      rw [mul_div_cancel₀ _ hs0, (div_eq_iff h1).1 hl]; ring] at h6
    rw [h6]
    exact mul_mem (hL _ hs _ (hb _)) (hL _ hs' _ (hb _))

/-! ### The 2-group -/

/-- The group `siegelGroup ω v` with the transvections with centre `u`. -/
def flagGroup (v u : V) : Subgroup ω.isometryGroup :=
  (hω.symplecticTransvectionHom u).range ⊔ siegelGroup ω v

theorem symplecticTransvection_mem_flagGroup (v u : V) (s : K) :
    hω.symplecticTransvection u s ∈ hω.flagGroup v u :=
  Subgroup.mem_sup_left ⟨Multiplicative.ofAdd s, by simp⟩

theorem siegelGroup_le_flagGroup (v u : V) : siegelGroup ω v ≤ hω.flagGroup v u := le_sup_right

theorem isPGroup_flagGroup [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p] {v u : V}
    (hu : ω v u = 0) : IsPGroup p (hω.flagGroup v u) := by
  refine IsPGroup.to_sup_of_normal_right' ?_ (isPGroup_siegelGroup p v) ?_
  · refine IsPGroup.map (H := ⊤) ?_ (hω.symplecticTransvectionHom u) |>.of_equiv
      (MulEquiv.subgroupCongr (MonoidHom.range_eq_map _).symm)
    rintro ⟨x, -⟩
    refine ⟨1, Subtype.ext (Multiplicative.toAdd.injective ?_)⟩
    change p ^ 1 • x.toAdd = 0
    rw [pow_one, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]
  · have h1 : ∀ s, (hω.symplecticTransvection u s).1 v = v := fun s => by
      rw [hω.symplecticTransvection_apply, hω.apply_eq_zero_symm hu, mul_zero, zero_smul, add_zero]
    rintro _ ⟨s, rfl⟩
    rw [hω.symplecticTransvectionHom_apply]
    refine Subgroup.mem_normalizer_iff.2 fun e => ⟨conj_mem_siegelGroup (h1 _), fun he => ?_⟩
    have h3 := conj_mem_siegelGroup (g := (hω.symplecticTransvection u s.toAdd)⁻¹)
      (by rw [hω.symplecticTransvection_inv]; exact h1 _) he
    rwa [show ∀ g : ω.isometryGroup, g⁻¹ * (g * e * g⁻¹) * g⁻¹⁻¹ = e from fun g => by group] at h3

/-! ### The index -/

include hω in
/-- **The index of the image of the isometry group**, in dimension 4 and characteristic 2. -/
theorem not_dvd_index_range_of_two [Finite K] [FiniteDimensional K V] (hnd : ω.Nondegenerate)
    (h2 : (2 : K) = 0) (hdim : Module.finrank K V = 4) {f m : ℕ} (hq : Nat.card K = 2 ^ f)
    (hf : 2 ≤ f) (hm : ¬ 2 ∣ m) (hΓ : Nat.card ω.isometryGroup = 2 ^ (f * 4) * m) {G : Type*}
    [Group G] [Finite G] (π : ω.isometryGroup →* G) (hπ : Function.Injective π)
    [hN : π.range.Normal] (hcent : Subgroup.centralizer (π.range : Set G) = ⊥) {r : ℕ}
    (hr : r.Prime) (hr2 : ¬ r ∣ 2) (hri : ∀ i, 0 < i → i < f * 4 → ¬ r ∣ 2 ^ i - 1) :
    ¬ r ∣ π.range.index := by
  have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  have : Finite ω.isometryGroup := Finite.of_injective π hπ
  have h2' : ∃ t : K, t ≠ 0 ∧ t ≠ 1 := by
    have h3 : 2 < Nat.card K := by
      rw [hq]
      calc 2 < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ f := Nat.pow_le_pow_right two_pos hf
    have := Fintype.ofFinite K
    classical
    obtain ⟨t, -, h4⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {0, 1})
      (t := (Finset.univ : Finset K))
      (lt_of_le_of_lt Finset.card_le_two (by rwa [Finset.card_univ, ← Nat.card_eq_fintype_card]))
    exact ⟨t, fun h => h4 (by simp [h]), fun h => h4 (by simp [h])⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨w, u, hw, hu, hwu⟩ := exists_orthogonal_pair hnd hv (by omega)
  obtain ⟨U, hPU⟩ := (hω.isPGroup_flagGroup 2 hu).exists_le_sylow
  set W := U.1.map π with hW
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 (U.isPGroup.map π)
  have hkf : k ≤ f * 4 := by
    have h3 : 2 ^ k ∣ 2 ^ (f * 4) * m := by
      rw [← hk, ← hΓ, ← Nat.card_congr (U.1.equivMapOfInjective π hπ).toEquiv]
      exact Subgroup.card_subgroup_dvd_card _
    exact (Nat.pow_dvd_pow_iff_le_right one_lt_two).1
      ((((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hm).pow_left k).dvd_of_dvd_mul_right h3)
  -- the centre of `W` is not 1 and not `W`
  set Z := W ⊓ Subgroup.centralizer (W : Set G) with hZ
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).1
    (hk ▸ Subgroup.card_dvd_of_le (inf_le_left : Z ≤ W))
  have hTW : ∀ s, π (hω.symplecticTransvection v s) ∈ W := fun s =>
    ⟨_, hPU (hω.siegelGroup_le_flagGroup v u (hω.symplecticTransvection_mem_siegelGroup v s)), rfl⟩
  have hZW : Z ≠ W := by
    intro h3
    have h4 : π (hω.symplecticTransvection u 1) ∈ Z :=
      h3 ▸ ⟨_, hPU (hω.symplecticTransvection_mem_flagGroup v u 1), rfl⟩
    have h5 := Subgroup.mem_centralizer_iff.1 h4.2 _
      ⟨_, hPU (hω.siegelGroup_le_flagGroup v u (hω.flagMap_mem hw 1)), rfl⟩
    rw [← map_mul, ← map_mul] at h5
    have h6 : (hω.flagMap v w 1).1 ((hω.symplecticTransvection u 1).1 w) =
        (hω.symplecticTransvection u 1).1 ((hω.flagMap v w 1).1 w) :=
      congrArg (fun g : ω.isometryGroup => g.1 w) (hπ h5)
    have h7 : ω u w ≠ 0 := fun h0 => hwu (hω.apply_eq_zero_symm h0)
    rw [hω.symplecticTransvection_apply, map_add, map_smul, hω.flagMap_apply hw,
      hω.flagMap_apply hw, hω.self_eq_zero, hu, hw] at h6
    simp only [mul_zero, zero_smul, add_zero, hω.symplecticTransvection_apply, one_mul,
      smul_add, add_eq_left, add_right_inj, smul_eq_zero, h7, hwu, hv, or_self] at h6
  have hZ1 : Z ≠ ⊥ := by
    intro h3
    have : Nontrivial W := by
      by_contra h4
      rw [not_nontrivial_iff_subsingleton] at h4
      exact hZW (le_antisymm inf_le_left fun x hx => by
        rw [show x = 1 from congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : W) 1)]
        exact one_mem _)
    have := (U.isPGroup.map π).center_nontrivial
    obtain ⟨⟨z, hz⟩, hz1⟩ := exists_ne (1 : Subgroup.center W)
    refine hz1 (Subtype.ext (Subtype.ext ((Subgroup.eq_bot_iff_forall _).1 h3 z.1 ⟨z.2, ?_⟩)))
    exact Subgroup.mem_centralizer_iff.2 fun x hx =>
      congrArg Subtype.val (Subgroup.mem_center_iff.1 hz ⟨x, hx⟩)
  have hb0 : 0 < b := Nat.pos_of_ne_zero fun h0 => hZ1 (Subgroup.eq_bot_of_card_eq Z (by
    rw [hb, h0, pow_zero]))
  have hbk : b < k := by
    by_contra! h3
    exact hZW (Subgroup.eq_of_le_of_card_ge inf_le_left (by
      rw [hb, hk]; exact Nat.pow_le_pow_right two_pos h3))
  -- an element of order `r` that normalises `W`
  have hsup := Subgroup.normalizer_sup_eq_top_of_map_conj (S := π.range) (U := W) fun y => by
    obtain ⟨g, hg⟩ := Sylow.exists_map_conj_eq π U y
    exact ⟨π g, ⟨g, rfl⟩, hg⟩
  intro h3
  obtain ⟨y, hyN, hyr, hy1⟩ := Subgroup.exists_mem_normalizer_pow_eq_one hr
    (h3.trans (Subgroup.index_dvd_card_normalizer hsup))
  have hyW := Subgroup.map_conj_eq_of_mem_normalizer hyN
  have hyZ : Z.map (MulAut.conj y).toMonoidHom = Z := by
    rw [hZ, Subgroup.map_inf_centralizer_mulAut, hyW]
  have hcomm : ∀ x ∈ W, Commute y x := fun x hx =>
    commute_of_card_eq_prime_pow_of_le Nat.prime_two hr hr2
      (fun i h4 h5 => hri i h4 (by omega)) hyr hk hyW inf_le_left hb
      (fun x hx => commute_of_card_eq_prime_pow Nat.prime_two hr hr2
        (fun i h4 h5 => hri i h4 (by omega)) hyr hb hyZ hx) hx
  -- it permutes the groups of transvections
  have hyv : ∀ g : G, g = y ∨ g = y⁻¹ → ∀ x ∈ hω.transvectionImage π v, g * x * g⁻¹ = x := by
    rintro g hg x hx
    obtain ⟨s, rfl⟩ := (hω.mem_transvectionImage π).1 hx
    have h4 := hcomm _ (hTW s)
    rcases hg with rfl | rfl
    · exact mul_inv_eq_iff_eq_mul.2 h4.eq
    · exact mul_inv_eq_iff_eq_mul.2 h4.inv_left.eq
  have hfix : ∀ g : G, g = y ∨ g = y⁻¹ →
      (hω.transvectionImage π v).map (MulAut.conj g).toMonoidHom = hω.transvectionImage π v := by
    intro g hg
    ext x
    exact ⟨fun ⟨a, ha, h4⟩ => (h4.symm.trans (hyv g hg a ha) : x = a) ▸ ha,
      fun hx => ⟨x, hx, hyv g hg x hx⟩⟩
  refine hy1 ((Subgroup.eq_bot_iff_forall _).1 hcent y (Subgroup.mem_centralizer_iff.2 ?_))
  rintro _ ⟨g, rfl⟩
  refine (hω.commute_of_map_conj_eq π hnd (by omega) (fun g hg => ⟨1, fun x => ?_⟩) h2'
    Nat.prime_two hq hr hr2 (hdim.symm ▸ hri) hyr (fun g hg x hx => ?_) hv (hfix y (.inl rfl))
    g).eq.symm
  · rw [(map_eq_one_iff π hπ).1 hg, one_smul]; rfl
  · obtain ⟨a, rfl⟩ := hω.exists_isometryGroup_apply_eq hnd hv hx
    obtain ⟨c, hc⟩ : g * π a * g⁻¹ ∈ π.range := hN.conj_mem _ ⟨a, rfl⟩ g
    refine ⟨c.1 v, (LinearEquiv.map_ne_zero_iff _).2 hv, ?_⟩
    rw [← hω.map_conj_transvectionImage, ← hω.map_conj_transvectionImage]
    conv_rhs => rw [← hfix g hg]
    rw [Subgroup.map_map, Subgroup.map_map]
    have h4 : (MulAut.conj g).toMonoidHom.comp (MulAut.conj (π a)).toMonoidHom =
        (MulAut.conj (π c)).toMonoidHom.comp (MulAut.conj g).toMonoidHom := by
      rw [hc]
      ext x
      change g * (π a * x * (π a)⁻¹) * g⁻¹ =
        g * π a * g⁻¹ * (g * x * g⁻¹) * (g * π a * g⁻¹)⁻¹
      group
    rw [h4]

end LinearMap.BilinForm.IsAlt
