module

public import MusicConjectures.Chords.BCISymplectic
public import MusicConjectures.Chords.BCIUnitary

/-!
# Groups of transvections in characteristic 2

Let `ω` be a nondegenerate alternating form on a space `V` of dimension at least 3 over a finite
field `K` of characteristic 2 with more than 2 elements, and `Γ` its isometry group. Let `v ≠ 0`. In
characteristic 2 the transvections with centre `v` are not commutators of the elements of the group
`siegelGroup ω v`, which is commutative. The proofs use a larger 2-group, `flagGroup`: that group
with the transvections that have their centres in a space `E` orthogonal to `v`, on which the form
is 0.

* For `w` orthogonal to `v` and `c` in `K`, let `b w c` be the isometry
  `x ↦ x + c ω w x • v + c ω v x • w` (`flagMap`). The commutator of the transvection with centre `u`
  and parameter `s` and of an isometry that fixes `v` and maps `u` to `u + c • v` is
  `x ↦ x + s c • (ω u x • v + ω v x • u) + s c ^ 2 ω v x • v` (`commutator_apply`). If `s c = s' c'`,
  the product of two of them is the transvection with centre `v` and parameter `s c (c + c')`
  (`symplecticTransvection_eq_mul`).
* Let `M` be a subgroup of index 1 or 2 of `flagGroup`. A group that has the commutators of `M` has
  all the transvections with centre `v`, if `K` has more than 4 elements and `E` is a line
  (`symplecticTransvection_mem_of_commutator_mem`), or if `E` is a plane, which exists in dimension
  at least 5 (`symplecticTransvection_mem_of_commutator_mem_of_plane`).
* Let the image of `Γ` by an injective homomorphism be a normal subgroup, with trivial centraliser,
  of a finite group `G`. If `N` is the dimension and `q` the order of `K`, an odd prime that divides
  no `2 ^ i - 1` with `2 ^ i < q ^ N` does not divide the index of the image
  (`not_dvd_index_range_of_two`).

*Proof of the last statement.* Let `U` be a Sylow 2-subgroup of `Γ`. It fixes a vector `v ≠ 0`, and
has `siegelGroup ω v`. An isometry that fixes `v` and commutes with this group is determined by its
value at one vector (`eq_of_commute_flagMap`), so the centre `Z` of `U` has fewer than `q ^ N`
elements. By Sylow's theorem `G` is the product of the image of `Γ` and the normaliser of the image
of `U`, so if `r` divides the index, some `y` of order `r` normalises it. It normalises the image of
`Z`, and commutes with it, as `r` is too large. So it commutes with the transvections with centre
`v`, and conjugation by `y` permutes the groups of transvections, for these are conjugate in `Γ`.
Then `y` commutes with the image of `Γ` (`commute_of_map_conj_eq`), and it is 1.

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

/-- In characteristic 2 these isometries commute. -/
theorem commute_flagMap (h2 : (2 : K) = 0) {v w w' : V} (h : ω v w = 0) (h' : ω v w' = 0)
    (c c' : K) : Commute (hω.flagMap v w c) (hω.flagMap v w' c') := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  change (hω.flagMap v w c).1 ((hω.flagMap v w' c').1 x) =
    (hω.flagMap v w' c').1 ((hω.flagMap v w c).1 x)
  simp only [hω.flagMap_apply h, hω.flagMap_apply h', map_add, map_smul, hω.self_eq_zero, h, h',
    hω.apply_eq_zero_symm h, hω.apply_eq_zero_symm h', smul_eq_mul, mul_zero, add_zero]
  rw [← hω.neg_eq w w']
  have h5 : (2 : K) • v = 0 := by rw [h2, zero_smul]
  linear_combination (norm := module) (c * c' * ω v x * ω w w') • h5

/-- The commutator of a transvection with centre `u` and of an isometry that fixes `v` and maps `u`
to `u + c • v`, in characteristic 2. -/
theorem commutator_apply (h2 : (2 : K) = 0) {v u : V} (hu : ω v u = 0) {h : ω.isometryGroup}
    {c : K} (hhv : h.1 v = v) (hhu : h.1 u = u + c • v) (s : K) (x : V) :
    ((hω.symplecticTransvection u s)⁻¹ * h⁻¹ * hω.symplecticTransvection u s * h).1 x =
      x + (s * c) • (ω u x • v + ω v x • u) + (s * c * c * ω v x) • v := by
  have h3 : h⁻¹.1 u = u - c • v := by
    have h4 : ∀ y, h⁻¹.1 (h.1 y) = y := h.1.symm_apply_apply
    rw [← h4 (u - c • v), map_sub, map_smul, hhv, hhu, add_sub_cancel_right]
  have h4 := hω.mul_symplecticTransvection_mul_inv h⁻¹ u s
  rw [inv_inv, h3] at h4
  rw [mul_assoc, mul_assoc, ← mul_assoc h⁻¹, h4, hω.symplecticTransvection_inv]
  change (hω.symplecticTransvection u (-s)).1 ((hω.symplecticTransvection (u - c • v) s).1 x) = _
  simp only [hω.symplecticTransvection_apply, map_add, map_smul, map_sub, LinearMap.sub_apply,
    LinearMap.smul_apply, hω.self_eq_zero, hω.apply_eq_zero_symm hu, smul_eq_mul, mul_zero,
    sub_zero, add_zero]
  have h5 : ∀ y : V, (2 : K) • y = 0 := fun y => by rw [h2, zero_smul]
  linear_combination (norm := module) -(s * c) • h5 (ω u x • v + ω v x • u)

/-- **A transvection as a product of two commutators**, in characteristic 2. -/
theorem symplecticTransvection_eq_mul (h2 : (2 : K) = 0) {v u : V} (hu : ω v u = 0)
    {h h' : ω.isometryGroup} {s c s' c' : K} (hhv : h.1 v = v) (hhu : h.1 u = u + c • v)
    (hhv' : h'.1 v = v) (hhu' : h'.1 u = u + c' • v) (hsc : s * c = s' * c') :
    hω.symplecticTransvection v (s * c * (c + c')) =
      ((hω.symplecticTransvection u s)⁻¹ * h⁻¹ * hω.symplecticTransvection u s * h) *
      ((hω.symplecticTransvection u s')⁻¹ * h'⁻¹ * hω.symplecticTransvection u s' * h') := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  rw [Subgroup.coe_mul, mul_apply_eq_comp, hω.commutator_apply h2 hu hhv hhu,
    hω.commutator_apply h2 hu hhv' hhu', hω.symplecticTransvection_apply, ← hsc]
  simp only [map_add, map_smul, hω.self_eq_zero, hu, hω.apply_eq_zero_symm hu, smul_eq_mul,
    mul_zero, add_zero]
  have h5 : ∀ y : V, (2 : K) • y = 0 := fun y => by rw [h2, zero_smul]
  linear_combination (norm := module) -(s * c) • h5 (ω u x • v + ω v x • u)

theorem flagMap_apply_self {v w : V} (h : ω v w = 0) (c : K) : (hω.flagMap v w c).1 v = v := by
  rw [hω.flagMap_apply h, hω.self_eq_zero, hω.apply_eq_zero_symm h]
  module

theorem flagMap_apply_of_eq_zero {v w u : V} (h : ω v w = 0) (hu : ω v u = 0) (c : K) :
    (hω.flagMap v w c).1 u = u + (c * ω w u) • v := by
  rw [hω.flagMap_apply h, hu]
  module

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
    have h7 : ∀ c, (hω.flagMap v w c).1 u = u + c • v := fun c => by
      rw [hω.flagMap_apply_of_eq_zero hw hu, hwu, mul_one]
    have h6 := hω.symplecticTransvection_eq_mul h2 hu (s := a / (c + c') / c)
      (s' := a / (c + c') / c') (hω.flagMap_apply_self hw c) (h7 c)
      (hω.flagMap_apply_self hw c') (h7 c') (by field_simp)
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
    have h7 : ∀ c, (hω.flagMap v w c).1 u = u + c • v := fun c => by
      rw [hω.flagMap_apply_of_eq_zero hw hu, hwu, mul_one]
    have h6 := hω.symplecticTransvection_eq_mul h2 hu (s := s) (s' := s')
      (hω.flagMap_apply_self hw (l / s)) (h7 _) (hω.flagMap_apply_self hw (l / s')) (h7 _)
      (by field_simp)
    rw [show s * (l / s) * (l / s + l / s') = a by
      rw [mul_div_cancel₀ _ hs0, (div_eq_iff h1).1 hl]; ring] at h6
    rw [h6]
    exact mul_mem (hL _ hs _ (hb _)) (hL _ hs' _ (hb _))

include hω in
/-- In dimension at least 5: the vectors used below. -/
theorem exists_orthogonal_plane [FiniteDimensional K V] (hnd : ω.Nondegenerate) {v : V}
    (hv : v ≠ 0) (hdim : 5 ≤ Module.finrank K V) :
    ∃ u u' d d', ω v u = 0 ∧ ω v u' = 0 ∧ ω v d = 0 ∧ ω v d' = 0 ∧ ω u u' = 0 ∧ ω d u = 1 ∧
      ω d u' = 0 ∧ ω d' u' = 1 := by
  obtain ⟨d, u, hd, hu, hdu⟩ := exists_orthogonal_pair hnd hv (by omega)
  let F : V →ₗ[K] K × K × K := (ω v).prod ((ω u).prod (ω d))
  obtain ⟨u', hu', huv⟩ : ∃ u' ∈ LinearMap.ker F, u' ∉ Submodule.span K {v} := by
    by_contra! hc
    have h1 := Submodule.finrank_mono (show LinearMap.ker F ≤ Submodule.span K {v} from hc)
    have h2 := F.finrank_range_add_finrank_ker
    have h3 := Submodule.finrank_le (LinearMap.range F)
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h3
    rw [finrank_span_singleton hv] at h1
    omega
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (LinearMap.mem_ker.1 hu')
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h2
  obtain ⟨x₀, h₀⟩ := exists_apply_eq_one hnd hv
  obtain ⟨d', hd', h4⟩ : ∃ d', ω v d' = 0 ∧ ω u' d' ≠ 0 := by
    by_contra! hc
    exact huv (Submodule.mem_span_singleton.2 ⟨_, (eq_smul_of_forall hnd h₀ hc).symm⟩)
  have h5 : ω d' u' ≠ 0 := fun h => h4 (hω.apply_eq_zero_symm h)
  refine ⟨(ω d u)⁻¹ • u, u', d, (ω d' u')⁻¹ • d', ?_, h1, hd, ?_, ?_, ?_, h3, ?_⟩
  · rw [map_smul, hu, smul_zero]
  · rw [map_smul, hd', smul_zero]
  · rw [map_smul, LinearMap.smul_apply, show ω u u' = 0 from h2, smul_zero]
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hdu]
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ h5]

/-- **The transvections with centre `v`, from the commutators of a subgroup of index 1 or 2**, in
characteristic 2 and in dimension at least 6: here the field can have 4 elements, and the
transvections have their centres in a plane, spanned by `u` and `u'`, on which the form is 0. -/
theorem symplecticTransvection_mem_of_commutator_mem_of_plane [Finite K] (h2 : (2 : K) = 0)
    (h2' : ∃ t : K, t ≠ 0 ∧ t ≠ 1) {v u u' d d' : V} (hu : ω v u = 0) (hu' : ω v u' = 0)
    (hd : ω v d = 0) (hd' : ω v d' = 0) (huu : ω u u' = 0) (hdu : ω d u = 1) (hdu' : ω d u' = 0)
    (hd'u' : ω d' u' = 1) {P M L : Subgroup ω.isometryGroup}
    (hPu : ∀ a b s : K, hω.symplecticTransvection (a • u + b • u') s ∈ P)
    (hPw : ∀ w, ω v w = 0 → ∀ c, hω.flagMap v w c ∈ P)
    (hM : ∀ g ∈ P, ∀ k ∈ P, g ∉ M → k ∉ M → g⁻¹ * k ∈ M)
    (hL : ∀ g ∈ M, ∀ k ∈ M, g⁻¹ * k⁻¹ * g * k ∈ L) (a : K) :
    hω.symplecticTransvection v a ∈ L := by
  have hchar : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  have hsq : ∀ x : K, ∃ l, l * l = x := fun x => by
    obtain ⟨l, hl⟩ := FiniteField.isSquare_of_char_two (CharP.eq K (ringChar.charP K) hchar) x
    exact ⟨l, hl.symm⟩
  obtain ⟨t, ht0, ht1⟩ := h2'
  have hPu1 : ∀ s, hω.symplecticTransvection u s ∈ P := fun s => by
    have := hPu 1 0 s
    rwa [one_smul, zero_smul, add_zero] at this
  have hPu2 : ∀ b s : K, hω.symplecticTransvection (b • u') s ∈ P := fun b s => by
    have := hPu 0 b s
    rwa [zero_smul, zero_add] at this
  by_cases hS : ∀ w, ω v w = 0 → ∀ c, hω.flagMap v w c ∈ M
  · -- all the `flagMap` are in `M`
    have hne : ∀ u₀ : V, (∀ s : K, hω.symplecticTransvection u₀ s ∈ P) →
        ∃ s, s ≠ 0 ∧ hω.symplecticTransvection u₀ s ∈ M := fun u₀ h => by
      by_cases h3 : hω.symplecticTransvection u₀ 1 ∈ M
      · exact ⟨1, one_ne_zero, h3⟩
      by_cases h4 : hω.symplecticTransvection u₀ t ∈ M
      · exact ⟨t, ht0, h4⟩
      refine ⟨-1 + t, fun h0 => ht1 (by linear_combination h0), ?_⟩
      rw [hω.symplecticTransvection_add, ← hω.symplecticTransvection_inv]
      exact hM _ (h _) _ (h _) h3 h4
    have key : ∀ u₀ d₀ : V, ω v u₀ = 0 → ω v d₀ = 0 → ω d₀ u₀ = 1 → ∀ s, s ≠ 0 →
        hω.symplecticTransvection u₀ s ∈ M → ∀ l : K, ∃ D ∈ L, ∀ x, D.1 x =
          x + l • (ω u₀ x • v + ω v x • u₀) + (l * l / s * ω v x) • v := by
      intro u₀ d₀ h3 h4 h5 s hs h6 l
      refine ⟨_, hL _ h6 _ (hS d₀ h4 (l / s)), fun x => ?_⟩
      rw [hω.commutator_apply h2 h3 (hω.flagMap_apply_self h4 _) (c := l / s) (by
        rw [hω.flagMap_apply_of_eq_zero h4 h3, h5, mul_one]), mul_div_cancel₀ _ hs, mul_div_assoc]
    obtain ⟨s₁, hs₁, h₁⟩ := hne u hPu1
    obtain ⟨s₂, hs₂, h₂⟩ := hne u' fun s => by simpa using hPu2 1 s
    obtain ⟨c, hc⟩ := hsq (s₂ / s₁)
    have hc0 : c ≠ 0 := fun h0 => div_ne_zero hs₂ hs₁ (by rw [← hc, h0, zero_mul])
    have h₂' : hω.symplecticTransvection (c • u') s₁ ∈ M := by
      rwa [hω.symplecticTransvection_smul, pow_two, hc, div_mul_cancel₀ _ hs₁]
    obtain ⟨s₃, hs₃, h₃⟩ := hne (u + c • u') fun s => by simpa using hPu 1 c s
    obtain ⟨l, hl⟩ := hsq (a * s₃)
    obtain ⟨D₁, hD₁, e₁⟩ := key u d hu hd hdu s₁ hs₁ h₁ l
    obtain ⟨D₂, hD₂, e₂⟩ := key (c • u') (c⁻¹ • d') (by rw [map_smul, hu', smul_zero])
      (by rw [map_smul, hd', smul_zero]) (by
        rw [map_smul, map_smul, LinearMap.smul_apply, hd'u', smul_eq_mul, smul_eq_mul, mul_one,
          mul_inv_cancel₀ hc0]) s₁ hs₁ h₂' l
    obtain ⟨D₃, hD₃, e₃⟩ := key (u + c • u') d (by rw [map_add, map_smul, hu, hu', smul_zero,
      add_zero]) hd (by rw [map_add, map_smul, hdu, hdu', smul_zero, add_zero]) s₃ hs₃ h₃ l
    have h6 : hω.symplecticTransvection v a = D₁ * D₂ * D₃ := by
      refine Subtype.ext (LinearEquiv.ext fun x => ?_)
      change _ = D₁.1 (D₂.1 (D₃.1 x))
      rw [hω.symplecticTransvection_apply, e₁, e₂, e₃, hl, mul_div_cancel_right₀ _ hs₃]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hω.self_eq_zero, hu,
        hu', huu, hω.apply_eq_zero_symm hu, hω.apply_eq_zero_symm hu', hω.apply_eq_zero_symm huu,
        smul_eq_mul, mul_zero, add_zero]
      have h5 : ∀ y : V, (2 : K) • y = 0 := fun y => by rw [h2, zero_smul]
      linear_combination (norm := module) -l • h5 (ω u x • v + ω v x • u) -
        (l * c) • h5 (ω u' x • v + ω v x • u') - (a * s₃ / s₁ * ω v x) • h5 v
    rw [h6]
    exact mul_mem (mul_mem hD₁ hD₂) hD₃
  · -- each transvection is in `M`, up to a `flagMap`
    push Not at hS
    obtain ⟨w₀, hw₀, c₀, h0⟩ := hS
    obtain ⟨u₀, hu₀, hPu₀, hex⟩ : ∃ u₀, ω v u₀ = 0 ∧
        (∀ s, hω.symplecticTransvection u₀ s ∈ P) ∧ ∀ c, ∃ h ∈ M, h.1 v = v ∧
          h.1 u₀ = u₀ + c • v ∧ Commute h (hω.flagMap v w₀ c₀) := by
      by_cases h3 : ∀ c, hω.flagMap v d c ∈ M
      · exact ⟨u, hu, hPu1, fun c => ⟨_, h3 c, hω.flagMap_apply_self hd c, by
          rw [hω.flagMap_apply_of_eq_zero hd hu, hdu, mul_one], hω.commute_flagMap h2 hd hw₀ _ _⟩⟩
      push Not at h3
      obtain ⟨c₁, h3⟩ := h3
      refine ⟨u', hu', fun s => by simpa using hPu2 1 s, fun c => ?_⟩
      have h4 : (hω.flagMap v d' c).1 u' = u' + c • v := by
        rw [hω.flagMap_apply_of_eq_zero hd' hu', hd'u', mul_one]
      by_cases h5 : hω.flagMap v d' c ∈ M
      · exact ⟨_, h5, hω.flagMap_apply_self hd' c, h4, hω.commute_flagMap h2 hd' hw₀ _ _⟩
      refine ⟨(hω.flagMap v d' (-c))⁻¹ * hω.flagMap v d c₁, hM _ (hPw _ hd' _) _ (hPw _ hd _)
        (fun h6 => h5 ?_) h3, ?_⟩
      · rw [hω.flagMap_neg hd'] at h6
        exact inv_mem_iff.1 h6
      rw [hω.flagMap_neg hd', inv_inv]
      refine ⟨?_, ?_, (hω.commute_flagMap h2 hd' hw₀ _ _).mul_left
        (hω.commute_flagMap h2 hd hw₀ _ _)⟩
      · change (hω.flagMap v d' c).1 ((hω.flagMap v d c₁).1 v) = v
        rw [hω.flagMap_apply_self hd, hω.flagMap_apply_self hd']
      · change (hω.flagMap v d' c).1 ((hω.flagMap v d c₁).1 u') = _
        rw [hω.flagMap_apply_of_eq_zero hd hu', hdu', mul_zero, zero_smul, add_zero, h4]
    have h3 : ∀ s, ∀ h ∈ M, Commute h (hω.flagMap v w₀ c₀) →
        (hω.symplecticTransvection u₀ s)⁻¹ * h⁻¹ * hω.symplecticTransvection u₀ s * h ∈ L := by
      intro s h hh hc
      by_cases h4 : hω.symplecticTransvection u₀ s ∈ M
      · exact hL _ h4 _ hh
      have h5 := hL _ (hM _ (hPw _ hw₀ c₀) _ (hPu₀ s) h0 h4) _ hh
      have h6 : hω.flagMap v w₀ c₀ * h⁻¹ * (hω.flagMap v w₀ c₀)⁻¹ = h⁻¹ := by
        rw [mul_inv_eq_iff_eq_mul]; exact hc.inv_left.eq.symm
      rw [← h6]
      convert h5 using 1
      group
    obtain ⟨h, hh, hhv, hhu, hhc⟩ := hex 1
    obtain ⟨h', hh', hhv', hhu', hhc'⟩ := hex t
    have h1t : 1 + t ≠ 0 := fun h4 => ht1 (by linear_combination h4 - h2)
    have h6 := hω.symplecticTransvection_eq_mul h2 hu₀ (s := a / (1 + t)) (s' := a / (1 + t) / t)
      hhv hhu hhv' hhu' (by rw [mul_one, div_mul_cancel₀ _ ht0])
    rw [mul_one, div_mul_cancel₀ _ h1t] at h6
    rw [h6]
    exact mul_mem (h3 _ _ hh hhc) (h3 _ _ hh' hhc')

/-! ### The 2-group -/

/-- The isometries that act trivially on `E` and on the space modulo `E`. -/
def fixingGroup (ω : LinearMap.BilinForm K V) (E : Submodule K V) : Subgroup ω.isometryGroup where
  carrier := {g | (∀ e ∈ E, g.1 e = e) ∧ ∀ x, g.1 x - x ∈ E}
  one_mem' := ⟨fun _ _ => rfl, fun x => by
    change x - x ∈ E
    rw [sub_self]; exact E.zero_mem⟩
  mul_mem' := by
    rintro g h ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun e he => (congrArg g.1 (h3 e he)).trans (h1 e he), fun x => ?_⟩
    change g.1 (h.1 x) - x ∈ E
    rw [← sub_add_sub_cancel _ (h.1 x)]
    exact E.add_mem (h2 _) (h4 x)
  inv_mem' := by
    rintro g ⟨h1, h2⟩
    have h3 : ∀ x, (g⁻¹).1 (g.1 x) = x := fun x => g.1.symm_apply_apply x
    have h4 : ∀ x, g.1 ((g⁻¹).1 x) = x := fun x => g.1.apply_symm_apply x
    refine ⟨fun e he => by conv_lhs => rw [← h1 e he, h3], fun x => ?_⟩
    have h5 := h2 ((g⁻¹).1 x)
    rw [h4] at h5
    exact neg_sub x _ ▸ E.neg_mem h5

theorem isPGroup_fixingGroup (p : ℕ) [Fact p.Prime] [CharP K p] (E : Submodule K V) :
    IsPGroup p (fixingGroup ω E) := by
  rintro ⟨g, h1, h2⟩
  refine ⟨1, Subtype.ext (Subtype.ext (LinearEquiv.ext fun x => ?_))⟩
  have h3 : ∀ m : ℕ, (g ^ m).1 x = x + (m : K) • (g.1 x - x) := fun m => by
    induction m with
    | zero => rw [Nat.cast_zero, zero_smul, add_zero]; rfl
    | succ m ih =>
      rw [pow_succ']
      change g.1 ((g ^ m).1 x) = _
      rw [ih, map_add, map_smul, h1 _ (h2 x), Nat.cast_add, Nat.cast_one]
      module
  refine (h3 (p ^ 1)).trans ?_
  rw [pow_one, CharP.cast_eq_zero, zero_smul, add_zero]
  rfl

theorem symplecticTransvection_mem_fixingGroup {E : Submodule K V} {u : V} (hu : u ∈ E)
    (hE : ∀ e ∈ E, ω u e = 0) (s : K) : hω.symplecticTransvection u s ∈ fixingGroup ω E := by
  refine ⟨fun e he => ?_, fun x => ?_⟩
  · rw [hω.symplecticTransvection_apply, hE e he, mul_zero, zero_smul, add_zero]
  · rw [hω.symplecticTransvection_apply, add_sub_cancel_left]
    exact E.smul_mem _ hu

/-- The group `siegelGroup ω v` with the group `fixingGroup ω E`. -/
def flagGroup (ω : LinearMap.BilinForm K V) (v : V) (E : Submodule K V) :
    Subgroup ω.isometryGroup := fixingGroup ω E ⊔ siegelGroup ω v

theorem fixingGroup_le_flagGroup (v : V) (E : Submodule K V) : fixingGroup ω E ≤ flagGroup ω v E :=
  le_sup_left

theorem siegelGroup_le_flagGroup (v : V) (E : Submodule K V) : siegelGroup ω v ≤ flagGroup ω v E :=
  le_sup_right

theorem isPGroup_flagGroup (p : ℕ) [Fact p.Prime] [CharP K p] {v : V} {E : Submodule K V}
    (hnd : ω.Nondegenerate) [FiniteDimensional K V] (hE : ∀ e ∈ E, ω v e = 0) :
    IsPGroup p (flagGroup ω v E) := by
  have h1 : ∀ g ∈ fixingGroup ω E, g.1 v = v := fun g hg => by
    refine ext_left hnd fun z => ?_
    have h3 : g.1 ((g⁻¹).1 z) = z := g.1.apply_symm_apply z
    have h4 := hE _ ((inv_mem hg).2 z)
    rw [map_sub, sub_eq_zero] at h4
    conv_lhs => rw [← h3, isometryGroup_apply g]
    exact h4
  refine IsPGroup.to_sup_of_normal_right' (isPGroup_fixingGroup p E) (isPGroup_siegelGroup p v) ?_
  intro g hg
  refine Subgroup.mem_normalizer_iff.2 fun e => ⟨conj_mem_siegelGroup (h1 g hg), fun he => ?_⟩
  have h3 := conj_mem_siegelGroup (h1 _ (inv_mem hg)) he
  rwa [show g⁻¹ * (g * e * g⁻¹) * g⁻¹⁻¹ = e by group] at h3

/-! ### The index -/

/-- An isometry `g` that fixes `v` and commutes with the maps `flagMap v w 1` is determined by its
value at a vector `u` with `ω v u = 1`. -/
theorem eq_of_commute_flagMap {v u : V} (hvu : ω v u = 1) {g h : ω.isometryGroup}
    (hg : g.1 v = v) (hh : h.1 v = v)
    (hgc : ∀ w, ω v w = 0 → Commute g (hω.flagMap v w 1))
    (hhc : ∀ w, ω v w = 0 → Commute h (hω.flagMap v w 1)) (hgh : g.1 u = h.1 u) : g = h := by
  have key : ∀ {g : ω.isometryGroup}, g.1 v = v →
      (∀ w, ω v w = 0 → Commute g (hω.flagMap v w 1)) → ∀ w, ω v w = 0 →
      g.1 w = w + (ω w (g.1 u) - ω w u) • v := fun {g} hg hc w hw => by
    have h1 : g.1 ((hω.flagMap v w 1).1 u) = (hω.flagMap v w 1).1 (g.1 u) :=
      congrArg (fun k : ω.isometryGroup => k.1 u) (hc w hw).eq
    have h2 : ω v (g.1 u) = 1 := by
      conv_lhs => rw [← hg]
      rw [isometryGroup_apply g, hvu]
    simp only [hω.flagMap_apply hw, map_add, map_smul, hg, h2, hvu] at h1
    linear_combination (norm := module) h1
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  have h3 : ω v (x - ω v x • u) = 0 := by
    rw [map_sub, map_smul, hvu, smul_eq_mul, mul_one, sub_self]
  have h4 := key hg hgc _ h3
  rw [hgh, ← key hh hhc _ h3, map_sub, map_sub, map_smul, map_smul, hgh] at h4
  exact sub_left_injective h4

include hω in
/-- **The index of the image of the isometry group**, in characteristic 2, if the field has more
than 2 elements. -/
theorem not_dvd_index_range_of_two [Finite K] [FiniteDimensional K V] (hnd : ω.Nondegenerate)
    (h2 : (2 : K) = 0) (h2' : ∃ t : K, t ≠ 0 ∧ t ≠ 1) (hdim : 3 ≤ Module.finrank K V) {f : ℕ}
    (hq : Nat.card K = 2 ^ f) {G : Type*}
    [Group G] [Finite G] (π : ω.isometryGroup →* G) (hπ : Function.Injective π)
    [hN : π.range.Normal] (hcent : Subgroup.centralizer (π.range : Set G) = ⊥) {r : ℕ}
    (hr : r.Prime) (hr2 : ¬ r ∣ 2)
    (hri : ∀ i, 0 < i → i < f * Module.finrank K V → ¬ r ∣ 2 ^ i - 1) :
    ¬ r ∣ π.range.index := by
  have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  have : Finite V := Module.finite_of_finite K
  have : Finite ω.isometryGroup := Finite.of_injective π hπ
  let U : Sylow 2 ω.isometryGroup := default
  obtain ⟨v, hv, hUv⟩ := exists_forall_apply_eq 2 U.isPGroup
  have hSU := siegelGroup_le_sylow U hUv
  set W := U.1.map π with hW
  -- the centre of `W` has fewer elements than `V`
  set Z := W ⊓ Subgroup.centralizer (W : Set G) with hZ
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.1 ((U.isPGroup.map π).to_le (inf_le_left : Z ≤ W))
  have hTZ : ∀ s, π (hω.symplecticTransvection v s) ∈ Z := fun s =>
    ⟨⟨_, hSU (hω.symplecticTransvection_mem_siegelGroup v s), rfl⟩,
      Subgroup.mem_centralizer_iff.2 (by
        rintro _ ⟨g, hg, rfl⟩
        have h3 := hω.mul_symplecticTransvection_mul_inv g v s
        rw [hUv g hg] at h3
        rw [← map_mul, ← map_mul, mul_inv_eq_iff_eq_mul.1 h3])⟩
  have hbk : b < f * Module.finrank K V := by
    obtain ⟨u, hvu⟩ := exists_apply_eq_one hnd hv
    have h3 : ∀ z : Z, ∃ g ∈ U.1, π g = z ∧ ∀ w, ω v w = 0 → Commute g (hω.flagMap v w 1) := by
      rintro ⟨_, ⟨g, hg, rfl⟩, hc⟩
      refine ⟨g, hg, rfl, fun w hw => hπ ?_⟩
      rw [map_mul, map_mul]
      exact (Subgroup.mem_centralizer_iff.1 hc _ ⟨_, hSU (hω.flagMap_mem hw 1), rfl⟩).symm
    choose e heU heπ hec using h3
    have hinj : Function.Injective fun z : Z => (⟨(e z).1 u, fun h0 => by
        rw [Set.mem_singleton_iff, LinearEquiv.map_eq_zero_iff] at h0
        rw [h0, map_zero] at hvu
        exact zero_ne_one hvu⟩ : ({0}ᶜ : Set V)) := fun a b hab => by
      have h4 := hω.eq_of_commute_flagMap hvu (hUv _ (heU a)) (hUv _ (heU b)) (hec a) (hec b)
        (congrArg Subtype.val hab)
      exact Subtype.ext (by rw [← heπ a, ← heπ b, h4])
    have h4 := Nat.card_le_card_of_injective _ hinj
    rw [hb, Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton,
      Module.natCard_eq_pow_finrank (K := K), hq, ← pow_mul] at h4
    exact (Nat.pow_lt_pow_iff_right one_lt_two).1
      (lt_of_le_of_lt h4 (Nat.sub_lt (Nat.two_pow_pos _) one_pos))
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
  -- it permutes the groups of transvections
  have hyv : ∀ g : G, g = y ∨ g = y⁻¹ → ∀ x ∈ hω.transvectionImage π v, g * x * g⁻¹ = x := by
    rintro g hg x hx
    obtain ⟨s, rfl⟩ := (hω.mem_transvectionImage π).1 hx
    have h4 := commute_of_card_eq_prime_pow Nat.prime_two hr hr2
      (fun i h4 h5 => hri i h4 (by omega)) hyr hb hyZ (hTZ s)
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
  refine (hω.commute_of_map_conj_eq π hnd hdim (fun g hg => ⟨1, fun x => ?_⟩) h2'
    Nat.prime_two hq hr hr2 hri hyr (fun g hg x hx => ?_) hv (hfix y (.inl rfl))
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
