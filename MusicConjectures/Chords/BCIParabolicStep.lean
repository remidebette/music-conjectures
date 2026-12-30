module

public import KnownResults.GroupTheory.TitsSystemFixedPoints
public import MusicConjectures.Chords.BCIEqualOrbits
public import MusicConjectures.Chords.BCIRootGroups
public import TauCeti.GroupTheory.TitsSystem.Parabolic.DoubleCoset

/-!
# A point stabiliser with orbits of the same length is not in a parabolic subgroup

Step 3 of the argument of `notes/problems/bci-lie-type-argument.md`, on the groups of Lie type in
the cyclic step. Let `G` be a finite group with a Tits system `(B, N)` and simple root groups with
at least `q` elements (`TauCeti.TitsSystem.RootGroups`), `U` the product of the positive root
groups, and `P_J` the standard parabolic subgroup of a set `J` of simple reflections.

* `RootGroups.pow_length_le_cosets`: if `v` is the shortest element of `v W_J`, the cell `B v B`
  gives at least `q ^ ℓ(v)` cosets of `P_J`, and at least `|X j| q ^ (ℓ(v) - 1)` if `s_j` is in the
  reduced words of `v` (R. Steinberg, *Lectures on Chevalley Groups*, § 8, has
  the count for `J` empty).
* `RootGroups.pow_le_relIndex_stabilizer`: if `g` is in `B v B` and the elements of `v W_J` have
  length at least `d`, the stabiliser of the coset `g P_J` in `U` has index at least `q ^ d`.
* `RootGroups.not_stabilizer_le_standardParabolic`: let `G` act transitively on a set, so that the
  stabiliser `L` of `x` has orbits of the same length on the other points. If `L ∩ U` is a Sylow
  `p`-subgroup of `L`, of index at most `q` in `U`, then `L` is not in the maximal parabolic
  subgroup `P_J`, `J = I - j`, if a double coset of `W_J` has no element of length 0 or 1.
* `RootGroups.exists_normalClosure_le_stabilizer`: steps 2 and 3 together. If `G` acts transitively
  on `X`, with orbits of the same length for the point stabilisers, and if the subgroups of `U` of
  index at most the `p`-part of `|X|` contain `V`, then a point stabiliser contains all the
  conjugates of `U`.
-/

@[expose] public section

open scoped Pointwise

namespace TauCeti.TitsSystem.RootGroups

variable {G : Type*} [Group G] {T : TitsSystem G} {p q : ℕ} (R : T.RootGroups p q)

/-- If `v` is the shortest element of `v W_J` and `i` a left descent of `v`, then `s_i v` is the
shortest element of `s_i v W_J`. -/
theorem isMinimalCosetRep_simple_mul {J : Set T.simple} {v : T.WeylGroup}
    (hv : T.coxeterSystem.IsMinimalCosetRep J v) {i : T.simple}
    (hl : T.coxeterSystem.length ((i : T.WeylGroup) * v) + 1 = T.coxeterSystem.length v) :
    T.coxeterSystem.IsMinimalCosetRep J ((i : T.WeylGroup) * v) := by
  have hsv : (i : T.WeylGroup) * (i * v) = v := T.simple_mul_simple_cancel_left i.2 v
  rw [T.coxeterSystem.isMinimalCosetRep_iff] at hv ⊢
  intro k hk hd
  apply hv k hk
  rw [CoxeterSystem.IsRightDescent] at hd ⊢
  have h2 := T.coxeterSystem.length_mul_le (i : T.WeylGroup)
    (i * v * T.coxeterSystem.simple k)
  have h3 := T.coxeterSystem.length_simple i
  rw [T.coxeterSystem_simple i] at h3
  rw [← mul_assoc, hsv] at h2
  omega

/-- The number of cosets of the parabolic subgroup `P_J` in the cell of `v`. -/
noncomputable def cosets (J : Set T.simple) (v : T.WeylGroup) : ℕ :=
  ((fun g : G => (g : G ⧸ T.standardParabolic J)) '' T.bruhatCell v).ncard

/-- If `v` is the shortest element of `v W_J` and `i` a left descent of `v`, the cell of `v` gives
at least `|X i|` times as many cosets of `P_J` as the cell of `s_i v`. -/
theorem card_X_mul_cosets_le [Finite G] {J : Set T.simple} {v : T.WeylGroup}
    (hv : T.coxeterSystem.IsMinimalCosetRep J v) {i : T.simple}
    (hl : T.coxeterSystem.length ((i : T.WeylGroup) * v) + 1 = T.coxeterSystem.length v) :
    Nat.card (R.X i) * cosets J ((i : T.WeylGroup) * v) ≤ cosets J v := by
  have hsv : (i : T.WeylGroup) * (i * v) = v := T.simple_mul_simple_cancel_left i.2 v
  obtain ⟨n, hn⟩ := exists_rep (i : T.WeylGroup)
  have hn' : ((n⁻¹ : T.subgroupN) : T.WeylGroup) = i := by
    rw [QuotientGroup.mk_inv, hn, T.inv_simple i.2]
  have hcell : T.bruhatCell (i : T.WeylGroup) * T.bruhatCell ((i : T.WeylGroup) * v) =
      T.bruhatCell v := by
    have h3 := T.coxeterSystem.length_simple i
    rw [T.coxeterSystem_simple] at h3
    rw [T.bruhatCell_mul_of_length (by rw [hsv]; omega), hsv]
  calc Nat.card (R.X i) * cosets J ((i : T.WeylGroup) * v)
      = ((R.X i : Set G) ×ˢ ((fun g : G => (g : G ⧸ T.standardParabolic J)) ''
        T.bruhatCell ((i : T.WeylGroup) * v))).ncard := (Set.ncard_prod).symm
    _ ≤ _ := by
      refine Set.ncard_le_ncard_of_injOn (fun z => (z.1 * (n : G)) • z.2) ?_ ?_ (Set.toFinite _)
      · rintro ⟨x, _⟩ ⟨hx, g, hg, rfl⟩
        refine ⟨x * n * g, ?_, rfl⟩
        rw [← hcell]
        refine Set.mul_mem_mul ?_ hg
        simpa using mul_mem_bruhatCell (R.X_le i hx) (mem_bruhatCell_of_mk hn) (one_mem _)
      · rintro ⟨x, _⟩ ⟨hx, g, hg, rfl⟩ ⟨y, _⟩ ⟨hy, g', hg', rfl⟩ h
        have h : ((x * n * g : G) : G ⧸ T.standardParabolic J) = (y * n * g' : G) := h
        by_cases hxy : x = y
        · subst hxy
          have h1 := QuotientGroup.eq.1 h
          have h2 : (g : G ⧸ T.standardParabolic J) = g' :=
            QuotientGroup.eq.2 (by convert h1 using 1; group)
          exact Prod.ext rfl h2
        · exfalso
          have h1 := QuotientGroup.eq.1 h
          have h2 := R.simple_conj_mem_bruhatCell hn' (mul_mem (inv_mem hx) hy)
            (fun h0 => hxy (inv_mul_eq_one.1 h0))
          have h3 := Set.mul_mem_mul h2 hg'
          rw [hcell] at h3
          have h4 := Set.mul_mem_mul hg h1
          obtain ⟨u, hu, hgu⟩ := (T.mem_bruhatCell_mul_standardParabolic_iff J _ _).1 h4
          have h5 : v = i * v * u := by
            refine T.eq_of_mem_bruhatCell_of_mem h3 ?_
            convert hgu using 1
            simp only [Subgroup.coe_inv]
            group
          rw [closure_image_eq_parabolic] at hu
          have h6 := T.coxeterSystem.length_mul_of_isMinimalCosetRep hv (inv_mem hu)
          have h7 : v * u⁻¹ = i * v := by nth_rewrite 1 [h5]; group
          rw [h7] at h6
          omega

include R in
/-- If `v` is the shortest element of `v W_J`, the cell `B v B` gives at least `q ^ ℓ(v)` cosets of
the parabolic subgroup `P_J`, and at least `|X j| q ^ (ℓ(v) - 1)` if `v` is not in the subgroup
generated by the simple reflections other than `s_j`. -/
theorem pow_length_le_cosets [Finite G] {J : Set T.simple} (v : T.WeylGroup)
    (hv : T.coxeterSystem.IsMinimalCosetRep J v) :
    q ^ T.coxeterSystem.length v ≤ cosets J v ∧
      ∀ j, v ∉ T.coxeterSystem.parabolic {j}ᶜ →
        Nat.card (R.X j) * q ^ (T.coxeterSystem.length v - 1) ≤ cosets J v := by
  induction hm : T.coxeterSystem.length v generalizing v with
  | zero =>
    obtain ⟨n, hn⟩ := exists_rep v
    refine ⟨?_, fun j hj => (hj ?_).elim⟩
    · rw [pow_zero]
      exact (Set.ncard_pos (Set.toFinite _)).2 ⟨_, ⟨_, mem_bruhatCell_of_mk hn, rfl⟩⟩
    · rw [T.coxeterSystem.length_eq_zero_iff.1 hm]
      exact one_mem _
  | succ m ih =>
    have hv1 : v ≠ 1 := by rintro rfl; simp at hm
    obtain ⟨i, hi⟩ := T.coxeterSystem.exists_leftDescent_of_ne_one hv1
    have hl : T.coxeterSystem.length ((i : T.WeylGroup) * v) = m := by
      have := T.coxeterSystem.isLeftDescent_iff.1 hi
      rw [T.coxeterSystem_simple] at this
      omega
    have hsv : (i : T.WeylGroup) * (i * v) = v := T.simple_mul_simple_cancel_left i.2 v
    have h1 := R.card_X_mul_cosets_le hv (i := i) (by omega)
    obtain ⟨h2, h3⟩ := ih _ (isMinimalCosetRep_simple_mul hv (by omega)) hl
    refine ⟨?_, fun j hj => ?_⟩
    · rw [pow_succ']
      exact (Nat.mul_le_mul (R.le_card_X i) h2).trans h1
    · rw [Nat.add_sub_cancel]
      by_cases hij : i = j
      · subst hij
        exact (Nat.mul_le_mul_left _ h2).trans h1
      · have h4 : (i : T.WeylGroup) * v ∉ T.coxeterSystem.parabolic {j}ᶜ := fun h => hj <| by
          have h5 := T.coxeterSystem.simple_mem_parabolic (show i ∈ ({j}ᶜ : Set T.simple) from hij)
          rw [T.coxeterSystem_simple] at h5
          exact hsv ▸ mul_mem h5 h
        have hm0 : m ≠ 0 := by
          rintro rfl
          rw [T.coxeterSystem.length_eq_zero_iff] at hl
          exact h4 (hl ▸ one_mem _)
        have h5 : q ^ m = q * q ^ (m - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm0)]
        calc _ = q * (Nat.card (R.X j) * q ^ (m - 1)) := by rw [h5]; ring
          _ ≤ _ := (Nat.mul_le_mul (R.le_card_X i) (h3 j h4)).trans h1

/-- Let `g` be in the cell of `v`. The index in `U` of the stabiliser of the coset `g P_J` is at
least the number of cosets of `P_J` in the cell of the shortest element of `v W_J`. -/
theorem exists_cosets_le_relIndex_stabilizer [Finite G] {J : Set T.simple} {v : T.WeylGroup}
    {g : G} (hg : g ∈ T.bruhatCell v) :
    ∃ u ∈ T.coxeterSystem.parabolic J, T.coxeterSystem.IsMinimalCosetRep J (v * u) ∧
      cosets J (v * u) ≤
        (MulAction.stabilizer G (g : G ⧸ T.standardParabolic J)).relIndex R.U := by
  obtain ⟨u, hu, hmin⟩ := T.coxeterSystem.exists_isMinimalCosetRep J v
  refine ⟨u, hu, hmin, ?_⟩
  -- another representative of the coset, in the cell of the shortest element
  obtain ⟨g', hg', e⟩ : ∃ g' ∈ T.bruhatCell (v * u),
      (g : G ⧸ T.standardParabolic J) = (g' : G ⧸ T.standardParabolic J) := by
    have h1 : g ∈ T.bruhatCell (v * u) * (T.standardParabolic J : Set G) := by
      rw [T.mem_bruhatCell_mul_standardParabolic_iff]
      exact ⟨u⁻¹, by rw [closure_image_eq_parabolic]; exact inv_mem hu, by simpa using hg⟩
    obtain ⟨g', hg', x, hx, rfl⟩ := h1
    exact ⟨g', hg', QuotientGroup.eq.2 (by simpa using inv_mem hx)⟩
  have h2 : (MulAction.stabilizer G (g : G ⧸ T.standardParabolic J)).relIndex R.U =
      (MulAction.orbit R.U (g : G ⧸ T.standardParabolic J)).ncard := by
    rw [← MulAction.index_stabilizer]
    rfl
  rw [h2, e]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  obtain ⟨n, hn⟩ := exists_rep (v * u)
  -- each coset of the cell is a coset `x n P`, with `x` in `U`
  have key : ∀ a ∈ T.bruhatCell (v * u), ∃ x ∈ R.U,
      (a : G ⧸ T.standardParabolic J) = (x * n : G) := by
    intro a ha
    obtain ⟨b, hb, c, hc, rfl⟩ := exists_of_mem_bruhatCell hn ha
    obtain ⟨x, hx, h, hh, hN, rfl⟩ := R.exists_mul_eq hb
    refine ⟨x, hx, (QuotientGroup.eq.2 ?_).symm⟩
    have h3 : (n : G)⁻¹ * h * n ∈ T.subgroupB := by
      have := T.intersection_normal.conj_mem ⟨h, hN⟩ ((T.mem_intersection _).2 hh) n⁻¹
      simpa [T.mem_intersection] using (T.mem_intersection _).1 this
    have h4 := T.subgroupB_le_standardParabolic J (mul_mem h3 hc)
    convert h4 using 1
    group
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨x, hx, hx'⟩ := key a ha
  obtain ⟨y, hy, hy'⟩ := key g' hg'
  refine ⟨⟨x * y⁻¹, mul_mem hx (inv_mem hy)⟩, ?_⟩
  change (x * y⁻¹) • (g' : G ⧸ T.standardParabolic J) = a
  rw [hy', hx']
  change ((x * y⁻¹ * (y * n) : G) : G ⧸ T.standardParabolic J) = _
  congr 1
  group

/-- Let `g` be in the cell of `v`. If the elements of `v W_J` have length at least `d`, the
stabiliser of the coset `g P_J` in `U` has index at least `q ^ d`. -/
theorem pow_le_relIndex_stabilizer [Finite G] (hq : 0 < q) {J : Set T.simple} {v : T.WeylGroup}
    {g : G} (hg : g ∈ T.bruhatCell v) {d : ℕ}
    (hd : ∀ u ∈ T.coxeterSystem.parabolic J, d ≤ T.coxeterSystem.length (v * u)) :
    q ^ d ≤ (MulAction.stabilizer G (g : G ⧸ T.standardParabolic J)).relIndex R.U := by
  obtain ⟨u, hu, hmin, h⟩ := R.exists_cosets_le_relIndex_stabilizer (J := J) hg
  exact (Nat.pow_le_pow_right hq (hd u hu)).trans ((R.pow_length_le_cosets _ hmin).1.trans h)

/-- Let `g` be in the cell of `v`, and `J` the set of all the simple reflections but `j`. If the
elements of `v W_J` have length at least 2, the stabiliser of the coset `g P_J` in `U` has index at
least `|X j| q`. -/
theorem card_X_mul_le_relIndex_stabilizer [Finite G] {j : T.simple} {v : T.WeylGroup}
    {g : G} (hg : g ∈ T.bruhatCell v)
    (hd : ∀ u ∈ T.coxeterSystem.parabolic {j}ᶜ, 2 ≤ T.coxeterSystem.length (v * u)) :
    Nat.card (R.X j) * q ≤
      (MulAction.stabilizer G (g : G ⧸ T.standardParabolic {j}ᶜ)).relIndex R.U := by
  obtain ⟨u, hu, hmin, h⟩ := R.exists_cosets_le_relIndex_stabilizer (J := {j}ᶜ) hg
  have h1 : v * u ∉ T.coxeterSystem.parabolic {j}ᶜ := fun h1 => by
    have := hd _ (mul_mem hu (inv_mem h1))
    simp at this
  refine le_trans (Nat.mul_le_mul_left _ ?_) (((R.pow_length_le_cosets _ hmin).2 j h1).trans h)
  exact Nat.le_self_pow (by have := hd u hu; omega) q

end TauCeti.TitsSystem.RootGroups

/-- If the orbits of the stabiliser of `x` on the other points have the same number of points, and
`p` divides the number of all the points, `p` does not divide the number of points of an orbit. -/
theorem MulAction.not_dvd_card_orbit_stabilizer {G X : Type*} [Group G] [MulAction G X] [Finite X]
    {p : ℕ} (hp : p ≠ 1) {x y : X}
    (h : ∀ z, z ≠ x → Nat.card (orbit (stabilizer G x) y) = Nat.card (orbit (stabilizer G x) z))
    (hX : p ∣ Nat.card X) : ¬ p ∣ Nat.card (orbit (stabilizer G x) y) := by
  intro hy
  have : Nonempty X := ⟨x⟩
  have h1 := (Nat.dvd_sub_iff_right Nat.card_pos hX).1 (hy.trans (card_orbit_stabilizer_dvd h))
  exact hp (Nat.dvd_one.1 h1)

namespace TauCeti.TitsSystem.RootGroups

variable {G : Type*} [Group G] {T : TitsSystem G} {p q : ℕ} (R : T.RootGroups p q)

/-- If the elements of a double coset of `W_J`, where `J` is the set of all the simple reflections
but `j`, have length at least 2, they have length at least 3: a product `s_a s_b` of length 2 can be
shortened in its double coset, as `a` or `b` is not `j`. -/
theorem three_le_length {j : T.simple} {w : T.WeylGroup}
    (hw : ∀ a ∈ T.coxeterSystem.parabolic {j}ᶜ, ∀ b ∈ T.coxeterSystem.parabolic {j}ᶜ,
      2 ≤ T.coxeterSystem.length (a * w * b)) :
    ∀ a ∈ T.coxeterSystem.parabolic {j}ᶜ, ∀ b ∈ T.coxeterSystem.parabolic {j}ᶜ,
      3 ≤ T.coxeterSystem.length (a * w * b) := by
  intro a ha b hb
  by_contra hlt
  have h2 : T.coxeterSystem.length (a * w * b) = 2 := by have := hw a ha b hb; omega
  obtain ⟨k, hk⟩ := T.coxeterSystem.exists_rightDescent_of_ne_one (w := a * w * b) (by
    intro h; rw [h, T.coxeterSystem.length_one] at h2; omega)
  have h1 : T.coxeterSystem.length (a * w * b * T.coxeterSystem.simple k) = 1 := by
    have h3 := T.coxeterSystem.isRightDescent_iff.1 hk
    omega
  obtain ⟨m, hm⟩ := T.coxeterSystem.length_eq_one_iff.1 h1
  have hx : a * w * b = T.coxeterSystem.simple m * T.coxeterSystem.simple k := by
    rw [← hm, T.coxeterSystem.simple_mul_simple_cancel_right]
  have hkj : k = j := by
    by_contra hkj
    have := hw a ha _ (mul_mem hb (T.coxeterSystem.simple_mem_parabolic (i := k) hkj))
    rw [← mul_assoc, h1] at this
    omega
  have hmj : m = j := by
    by_contra hmj
    have := hw _ (mul_mem (T.coxeterSystem.simple_mem_parabolic (i := m) hmj) ha) b hb
    rw [mul_assoc, mul_assoc, ← mul_assoc a, hx, T.coxeterSystem.simple_mul_simple_cancel_left,
      T.coxeterSystem.length_simple] at this
    omega
  rw [hx, hkj, hmj, T.coxeterSystem.simple_mul_simple_self, T.coxeterSystem.length_one] at h2
  omega

/-- **Step 3.** Let `G` act transitively on `X`, so that the stabiliser `L` of `x` has orbits with
the same number of points on `X - x`. Suppose that `L ∩ U` has the largest order among the
`p`-subgroups of `L`, that its index in `U` is less than `q ^ 3`, and that `p` divides the number of
points or `L` contains `U`. Let `J` be the set of all the simple reflections but `j`. If some double
coset of `W_J` has only elements of length at least 2, then `L` is not in `P_J`. -/
theorem not_stabilizer_le_standardParabolic [Finite G] [Fact p.Prime] (hq : 1 < q)
    {X : Type*} [Finite X] [MulAction G X] {x : X}
    (hor : ∀ y z : X, y ≠ x → z ≠ x →
      Nat.card (MulAction.orbit (MulAction.stabilizer G x) y) =
        Nat.card (MulAction.orbit (MulAction.stabilizer G x) z))
    (hsyl : ∀ A ≤ MulAction.stabilizer G x, IsPGroup p A →
      Nat.card A ≤ Nat.card (MulAction.stabilizer G x ⊓ R.U : Subgroup G))
    (hidx : (MulAction.stabilizer G x).relIndex R.U < q ^ 3)
    (hpX : p ∣ Nat.card X ∨ R.U ≤ MulAction.stabilizer G x) {j : T.simple} {w : T.WeylGroup}
    (hw : ∀ a ∈ T.coxeterSystem.parabolic {j}ᶜ, ∀ b ∈ T.coxeterSystem.parabolic {j}ᶜ,
      2 ≤ T.coxeterSystem.length (a * w * b)) :
    ¬ MulAction.stabilizer G x ≤ T.standardParabolic {j}ᶜ := by
  intro hP
  have hp : p.Prime := Fact.out
  obtain ⟨f, hf⟩ : ∃ f, Nat.card (R.X j) = p ^ f :=
    IsPGroup.iff_card.1 (R.isPGroup.to_le (le_sup_of_le_right (le_iSup R.X j)))
  set L := MulAction.stabilizer G x with hL
  -- the Sylow `p`-subgroup `L ∩ U` of `L`
  have hpg : IsPGroup p ((L ⊓ R.U).subgroupOf L) :=
    (R.isPGroup.to_le (inf_le_right : L ⊓ R.U ≤ R.U)).comap_of_injective _ L.subtype_injective
  obtain ⟨S, hS⟩ := hpg.exists_le_sylow
  have hSe : (S : Subgroup L) = (L ⊓ R.U).subgroupOf L := by
    refine (SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hS ?_ (Set.toFinite _))).symm
    have h1 := hsyl (S.1.map L.subtype) (by rintro _ ⟨a, -, rfl⟩; exact a.2)
      (S.isPGroup.map L.subtype)
    rw [Subgroup.card_map_of_injective L.subtype_injective] at h1
    have h2 : Nat.card ((L ⊓ R.U).subgroupOf L) = Nat.card (L ⊓ R.U : Subgroup G) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
    rw [← h2] at h1
    exact h1
  -- the index in `L ∩ U` of the stabiliser of a point
  have hindex : ∀ (Y : Type _) [MulAction G Y] (y : Y),
      (MulAction.stabilizer S y).index = (MulAction.stabilizer G y).relIndex (L ⊓ R.U) := by
    intro Y _ y
    have h1 : (MulAction.stabilizer G y).relIndex (L ⊓ R.U) =
        (MulAction.orbit (L ⊓ R.U : Subgroup G) y).ncard := by
      rw [← MulAction.index_stabilizer]; rfl
    rw [h1, MulAction.index_stabilizer]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩
      exact ⟨⟨g, (show g ∈ (L ⊓ R.U).subgroupOf L from hSe ▸ hg)⟩, rfl⟩
    · rintro ⟨⟨g, hg⟩, rfl⟩
      have h2 : (⟨g, hg.1⟩ : L) ∈ (S : Subgroup L) := by rw [hSe]; exact hg
      exact ⟨⟨⟨g, hg.1⟩, h2⟩, rfl⟩
  obtain ⟨n, hn⟩ := exists_rep w
  obtain ⟨m, hm⟩ := exists_rep (j : T.WeylGroup)
  have hnP : (n : G) • x ≠ x := by
    intro h
    have h1 := hP (show (n : G) ∈ L from h)
    rw [T.coe_mem_standardParabolic_iff, hn, closure_image_eq_parabolic] at h1
    have := hw _ (inv_mem h1) 1 (one_mem _)
    simp at this
  have hmP : (m : G) • x ≠ x := by
    intro h
    have h1 := hP (show (m : G) ∈ L from h)
    rw [T.coe_mem_standardParabolic_iff, hm, closure_image_eq_parabolic, ← T.coxeterSystem_simple,
      T.coxeterSystem.simple_mem_parabolic_iff] at h1
    exact h1 rfl
  -- a point `z` of the orbit of `n x`, whose stabiliser in `U` has a small index
  obtain ⟨z, hz⟩ : ∃ z : MulAction.orbit L ((n : G) • x),
      (MulAction.stabilizer G (z : X)).relIndex R.U < q ^ 3 ∨
        (MulAction.stabilizer G (z : X)).relIndex R.U ≤ Nat.card (R.X j) := by
    have hmul : ∀ z : X, (MulAction.stabilizer G z).relIndex R.U ≤
        (MulAction.stabilizer S z).index * L.relIndex R.U := by
      intro z
      rw [hindex X z, Subgroup.relIndex_inf_mul_relIndex]
      exact Subgroup.relIndex_le_of_le_left inf_le_left (Subgroup.index_ne_zero_of_finite
        (H := (MulAction.stabilizer G z ⊓ L).subgroupOf R.U))
    have hSo : ∀ z : MulAction.orbit L ((n : G) • x),
        MulAction.stabilizer S z = MulAction.stabilizer S (z : X) := fun z => by
      ext g
      exact Subtype.ext_iff
    rcases hpX with hpX | hU
    · obtain ⟨z, i, hi, e⟩ := S.isPGroup.exists_index_stabilizer (m := 1)
        (X := MulAction.orbit L ((n : G) • x)) (by
          rw [pow_one]
          exact MulAction.not_dvd_card_orbit_stabilizer hp.one_lt.ne'
            (fun z hz => hor _ z hnP hz) hpX)
      obtain rfl : i = 0 := by omega
      refine ⟨z, .inl ((hmul z).trans_lt ?_)⟩
      rwa [← hSo, e, pow_zero, one_mul]
    · have h1 : L.relIndex R.U = 1 := Subgroup.relIndex_eq_one.2 hU
      have h2 : (MulAction.stabilizer S ((m : G) • x)).index ∣ p ^ f := by
        rw [hindex X, inf_eq_right.2 hU, ← hf]
        have h3 : (R.part {j}ᶜ).relIndex R.U = Nat.card (R.X j) := by
          have h4 := Subgroup.relIndex_mul_card (R.part {j}ᶜ) R.U
          rw [inf_eq_left.2 (R.part_le_U _), R.card_U j] at h4
          exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h4
        refine (Subgroup.relIndex_dvd_of_le_left R.U (H := R.part {j}ᶜ) fun r hr => ?_).trans
          (dvd_of_eq h3)
        have hm' : ((m⁻¹ : T.subgroupN) : T.WeylGroup) = j := by
          rw [QuotientGroup.mk_inv, hm, T.inv_simple j.2]
        have h5 : (m : G)⁻¹ * r * m ∈ L := by
          have := hU (R.part_le_U _ (R.simple_conj_mem_part hm' hr))
          simpa using this
        rw [MulAction.mem_stabilizer_iff, ← mul_smul,
          show r * (m : G) = m * ((m : G)⁻¹ * r * m) by group, mul_smul]
        exact congrArg _ h5
      have h3 := S.not_dvd_card_orbit h2
      rw [hor _ _ hmP hnP] at h3
      obtain ⟨z, i, hi, e⟩ := S.isPGroup.exists_index_stabilizer h3
      refine ⟨z, .inr ((hmul z).trans ?_)⟩
      rw [← hSo, e, h1, mul_one, hf]
      exact Nat.pow_le_pow_right hp.pos (by omega)
  obtain ⟨z, l, rfl⟩ := z
  -- it fixes the coset `l n P`, in the double coset of `w`
  have h1 : MulAction.stabilizer G (((l : G) * n) • x) ≤
      MulAction.stabilizer G (((l : G) * n : G) : G ⧸ T.standardParabolic {j}ᶜ) := by
    intro g hg
    rw [MulAction.mem_stabilizer_iff] at hg ⊢
    refine (QuotientGroup.eq.2 (hP ?_)).symm
    change ((l * n : G)⁻¹ * (g * (l * n))) • x = x
    rw [mul_smul, mul_smul g, hg, inv_smul_smul]
  obtain ⟨a, ha, h2⟩ := (T.mem_standardParabolic_mul_bruhatCell_iff {j}ᶜ w ((l : G) * n)).1
    (Set.mul_mem_mul (hP l.2) (mem_bruhatCell_of_mk hn))
  rw [closure_image_eq_parabolic] at ha
  have h3 := R.card_X_mul_le_relIndex_stabilizer h2 (hw a ha)
  have h3' := R.pow_le_relIndex_stabilizer (zero_lt_one.trans hq) h2 (three_le_length hw a ha)
  have h4 := Subgroup.relIndex_le_of_le_left h1
    (Subgroup.index_ne_zero_of_finite (H := (MulAction.stabilizer G _).subgroupOf R.U))
  have hl' : ((l : G) * n) • x = l • (n : G) • x := mul_smul _ _ _
  rw [hl'] at h4
  rcases hz with hz | hz
  · exact absurd (h3'.trans h4) (not_le.2 hz)
  · have h5 : Nat.card (R.X j) * q ≤ Nat.card (R.X j) := h3.trans (h4.trans hz)
    have := R.le_card_X j
    nlinarith

/-- **Steps 2 and 3 together**, with step 2 as a hypothesis. Let `G` act transitively on `X`, so
that the stabiliser of each point has orbits with the same number of points on the others. Let `p ^
(e + 1)` not divide the number of points, with `p ^ e < q ^ 3`. Suppose that `U` contains a Sylow
`p`-subgroup of `G`, and that each maximal parabolic subgroup of the Weyl group has a double coset
with elements of length at least 2 only. Suppose that the stabiliser `L` of `x` is in a maximal
parabolic subgroup if `L ∩ U` has the largest order among the `p`-subgroups of `L`, and an index `p
^ i` in `U` with `i ≤ e`, where `p` divides the number of points if `i ≠ 0`, and if `L` does not
contain all the conjugates of `U`. Then the stabiliser of a point contains all of them. -/
theorem exists_normalClosure_le_stabilizer_of [Finite G] [Fact p.Prime] (hq : 1 < q)
    (hw : ∀ j : T.simple, ∃ w, ∀ a ∈ T.coxeterSystem.parabolic {j}ᶜ,
      ∀ b ∈ T.coxeterSystem.parabolic {j}ᶜ, 2 ≤ T.coxeterSystem.length (a * w * b))
    (hU : ¬ p ∣ R.U.index) {e : ℕ} (he : p ^ e < q ^ 3)
    {X : Type*} [Finite X] [Nonempty X] [MulAction G X] [MulAction.IsPretransitive G X]
    (hX : ¬ p ^ (e + 1) ∣ Nat.card X)
    (hor : ∀ x y z : X, y ≠ x → z ≠ x →
      Nat.card (MulAction.orbit (MulAction.stabilizer G x) y) =
        Nat.card (MulAction.orbit (MulAction.stabilizer G x) z))
    (hstr : ∀ (x : X), ∀ i ≤ e, (MulAction.stabilizer G x).relIndex R.U = p ^ i →
      (i ≠ 0 → p ∣ Nat.card X) →
      (∀ A ≤ MulAction.stabilizer G x, IsPGroup p A →
        Nat.card A ≤ Nat.card (MulAction.stabilizer G x ⊓ R.U : Subgroup G)) →
      ¬ Subgroup.normalClosure (R.U : Set G) ≤ MulAction.stabilizer G x →
      ∃ j, MulAction.stabilizer G x ≤ T.standardParabolic {j}ᶜ) :
    ∃ x : X, Subgroup.normalClosure (R.U : Set G) ≤ MulAction.stabilizer G x := by
  have hp : p.Prime := Fact.out
  have hX0 : Nat.card X ≠ 0 := Nat.card_pos.ne'
  set v := (Nat.card X).factorization p with hv
  have hve : v ≤ e := by
    by_contra h
    exact hX ((pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd _ p))
  have hpv : p ^ v ∣ Nat.card X := Nat.ordProj_dvd _ p
  obtain ⟨x, i, hi, hxi⟩ := R.isPGroup.exists_index_stabilizer (X := X) (m := v + 1)
    (Nat.pow_succ_factorization_not_dvd hX0 hp)
  have hxi : (MulAction.stabilizer G x).relIndex R.U = p ^ i := hxi
  have hcard := Subgroup.relIndex_mul_card (MulAction.stabilizer G x) R.U
  rw [hxi] at hcard
  -- `L ∩ U` has the largest order among the `p`-subgroups of `L`
  have hsyl : ∀ A ≤ MulAction.stabilizer G x, IsPGroup p A →
      Nat.card A ≤ Nat.card (MulAction.stabilizer G x ⊓ R.U : Subgroup G) := by
    intro A hAL hAp
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 hAp
    have h1 : Nat.card A * p ^ v ∣ R.U.index * Nat.card R.U := by
      rw [mul_comm R.U.index, Subgroup.card_mul_index,
        ← Subgroup.card_mul_index (MulAction.stabilizer G x)]
      refine mul_dvd_mul (Subgroup.card_dvd_of_le hAL) ?_
      rwa [MulAction.index_stabilizer_of_transitive]
    rw [ha, ← pow_add] at h1
    have h2 : p ^ (a + v) ∣ Nat.card R.U :=
      (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hU)).dvd_of_dvd_mul_left h1
    have h3 := Nat.le_of_dvd Nat.card_pos h2
    rw [← hcard, pow_add, mul_comm] at h3
    rw [ha]
    exact Nat.le_of_mul_le_mul_left
      (h3.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by omega : i ≤ v))))
      (pow_pos hp.pos v)
  have hvd : v ≠ 0 → p ∣ Nat.card X := fun h => (dvd_pow_self p h).trans hpv
  refine ⟨x, ?_⟩
  by_contra hnot
  obtain ⟨j, hj⟩ := hstr x i (by omega) hxi (fun h => hvd (by omega)) hsyl hnot
  obtain ⟨w, hw⟩ := hw j
  refine R.not_stabilizer_le_standardParabolic hq (hor x) hsyl
    (hxi ▸ (Nat.pow_le_pow_right hp.pos (by omega)).trans_lt he) ?_ hw hj
  by_cases hi0 : i = 0
  · exact .inr (Subgroup.relIndex_eq_one.1 (by rw [hxi, hi0, pow_zero]))
  · exact .inl (hvd (by omega))

/-- **Steps 2 and 3 together.** Let `G` act transitively on `X`, so that the stabiliser of each
point has orbits with the same number of points on the others. Let `p ^ (e + 1)` not divide the
number of points, with `p ^ e ≤ q`. Suppose that `U` contains a Sylow `p`-subgroup of `G`, that `V`
is in each subgroup of `U` of index at most `p ^ e`, that the diagram is connected, with at least
two nodes and not of type `A₂`, and that each maximal parabolic subgroup of the Weyl group has a
double coset with elements of length at least 2 only. Then the stabiliser of a point contains all
the conjugates of `U`. -/
theorem exists_normalClosure_le_stabilizer [Finite G] [Fact p.Prime] [Nontrivial T.simple]
    (hq : 1 < q) (hirr : T.IsIrreducible)
    (hA : (∃ a b c : T.simple, a ≠ b ∧ a ≠ c ∧ b ≠ c) ∨
      ∃ a b : T.simple, (a : T.WeylGroup) * b ≠ b * a ∧ ((a : T.WeylGroup) * b) ^ 3 ≠ 1)
    (hw : ∀ j : T.simple, ∃ w, ∀ a ∈ T.coxeterSystem.parabolic {j}ᶜ,
      ∀ b ∈ T.coxeterSystem.parabolic {j}ᶜ, 2 ≤ T.coxeterSystem.length (a * w * b))
    (hU : ¬ p ∣ R.U.index) {e : ℕ} (he : p ^ e ≤ q)
    (hV : ∀ K : Subgroup G, ∀ i ≤ e, K.relIndex R.U = p ^ i → R.V ≤ K)
    {X : Type*} [Finite X] [Nonempty X] [MulAction G X] [MulAction.IsPretransitive G X]
    (hX : ¬ p ^ (e + 1) ∣ Nat.card X)
    (hor : ∀ x y z : X, y ≠ x → z ≠ x →
      Nat.card (MulAction.orbit (MulAction.stabilizer G x) y) =
        Nat.card (MulAction.orbit (MulAction.stabilizer G x) z)) :
    ∃ x : X, Subgroup.normalClosure (R.U : Set G) ≤ MulAction.stabilizer G x :=
  R.exists_normalClosure_le_stabilizer_of hq hw hU (he.trans_lt (lt_self_pow₀ hq (by norm_num)))
    hX hor fun x i hi hxi _ hsyl hnot =>
      Large.exists_le_standardParabolic hq hirr hA ⟨hV _ i hi hxi, fun {A} => hsyl A⟩
        (hxi ▸ (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi).trans he) hnot

end TauCeti.TitsSystem.RootGroups
