module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import MusicConjectures.Chords.BCISymplecticEvenGroup

/-!
# The symplectic groups over the field with 2 elements

Let `ω` be a nondegenerate alternating form on a space `V` over the field with 2 elements, of
dimension at least 5, and `Γ` its isometry group. For `v ≠ 0` there is one transvection `t v` with
centre `v`.

* Every automorphism of `Γ` is inner (`exists_forall_eq_conj`). So if the image of `Γ` by an
  injective homomorphism is a normal subgroup with trivial centraliser, it is the whole group
  (`range_eq_top_of_card_eq_two`).
* A subgroup of `Γ` that has `siegelGroup ω v` for some `v ≠ 0`, and an element that keeps no
  subspace, is `Γ` (`eq_top_of_siegelGroup_le`; this holds over every field).

*Proof of the first statement.* Let `φ` be an automorphism and `U` a Sylow 2-subgroup. It fixes a
vector `v ≠ 0`, and `t v` is in the centre of `U`. So `φ (t v)` is in the centre of the Sylow
subgroup `φ U`, which fixes a vector `v' ≠ 0`. An element of this centre is `t v'` or an isometry
`x ↦ x + ω u x • v' + ω v' x • u + s ω v' x • v'` with `u` orthogonal to `v'`
(`eq_flagMap_mul_symplecticTransvection`). The product of two transvections has order 1, 2 or 3, and
an isometry of the second type has a conjugate such that the product has order 4
(`exists_conj_pow_ne_one`). So `φ (t v)` is a transvection, and `φ` permutes the transvections. This
permutation of the vectors keeps the form, whose value is 0 if and only if the transvections
commute. So it is linear, and it is an element of `Γ`.

*Proof of the second statement.* Let `S` be the set of the vectors `u ≠ 0` for which the subgroup
has `siegelGroup ω u`. This group is transitive on the vectors `x` with a given value `ω u x ≠ 0`.
So if `S` has one vector not orthogonal to `u`, it has all of them. It has one, for the space
spanned by `S` is `V`. Two vectors that are not 0 have a common vector orthogonal to neither, so `S`
has all the vectors that are not 0.
-/

@[expose] public section

namespace LinearMap.BilinForm.IsAlt

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ω : LinearMap.BilinForm K V}
  (hω : ω.IsAlt)

include hω in
/-- A vector with given products, if one vector is not in the span of two others. -/
theorem exists_apply_eq_one_of_notMem [FiniteDimensional K V] (hnd : ω.Nondegenerate) {a b c : V}
    (h : c ∉ Submodule.span K {a, b}) : ∃ x, ω a x = 0 ∧ ω b x = 0 ∧ ω c x = 1 := by
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  obtain ⟨y, hy⟩ := (LinearMap.BilinForm.toDual ω hnd).surjective f
  have h1 : ∀ x, f x = ω y x := fun x => by rw [← hy]; rfl
  have h2 : ∀ x ∈ Submodule.span K {a, b}, ω x y = 0 := fun x hx =>
    hω.apply_eq_zero_symm ((h1 x).symm.trans
      ((Submodule.mem_bot K).1 (hf' ▸ Submodule.mem_map_of_mem hx)))
  have h3 : ω c y ≠ 0 := fun h0 => hf ((h1 c).trans (hω.apply_eq_zero_symm h0))
  refine ⟨(ω c y)⁻¹ • y, ?_, ?_, ?_⟩
  · rw [map_smul, h2 a (Submodule.subset_span (by simp)), smul_zero]
  · rw [map_smul, h2 b (Submodule.subset_span (by simp)), smul_zero]
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h3]

/-! ### A subgroup with the group of a vector -/

theorem siegelGroup_smul {a : K} (ha : a ≠ 0) (v : V) :
    siegelGroup ω (a • v) = siegelGroup ω v := by
  ext g
  refine and_congr ?_ (forall_congr' fun x => imp_congr ?_ ?_)
  · rw [map_smul]
    exact smul_right_inj ha
  · rw [map_smul, LinearMap.smul_apply, smul_eq_zero, or_iff_right ha]
  · exact ⟨fun ⟨b, hb⟩ => ⟨b * a, by rw [hb, mul_smul]⟩,
      fun ⟨b, hb⟩ => ⟨b * a⁻¹, by rw [hb, smul_smul, inv_mul_cancel_right₀ ha]⟩⟩

theorem conj_mem_siegelGroup_apply {v : V} (g : ω.isometryGroup) {e : ω.isometryGroup}
    (he : e ∈ siegelGroup ω (g.1 v)) : g⁻¹ * e * g ∈ siegelGroup ω v := by
  have h3 : ∀ x, (g⁻¹).1 (g.1 x) = x := fun x => g.1.symm_apply_apply x
  refine ⟨?_, fun x hx => ?_⟩
  · change (g⁻¹).1 (e.1 (g.1 v)) = v
    rw [he.1, h3]
  · obtain ⟨a, ha⟩ := he.2 (g.1 x) (by rw [isometryGroup_apply g, hx])
    refine ⟨a, ?_⟩
    change (g⁻¹).1 (e.1 (g.1 x)) = _
    rw [ha, map_add, map_smul, h3, h3]

include hω in
/-- `siegelGroup ω u` is transitive on the vectors with a given product with `u`. -/
theorem exists_mem_siegelGroup_apply_eq {u x y : V} (h : ω u x ≠ 0) (hxy : ω u x = ω u y) :
    ∃ g ∈ siegelGroup ω u, g.1 x = y := by
  have h1 : ω u (y - x) = 0 := by rw [map_sub, hxy, sub_self]
  refine ⟨hω.flagMap u (y - x) (ω u x)⁻¹ *
    hω.symplecticTransvection u (-((ω u x)⁻¹ * (ω u x)⁻¹ * ω (y - x) x)),
    mul_mem (hω.flagMap_mem h1 _) (hω.symplecticTransvection_mem_siegelGroup u _), ?_⟩
  change (hω.flagMap u (y - x) _).1 ((hω.symplecticTransvection u _).1 x) = y
  rw [hω.symplecticTransvection_apply, map_add, map_smul, hω.flagMap_apply_self h1,
    hω.flagMap_apply h1, inv_mul_cancel₀ h, neg_mul, mul_right_comm, inv_mul_cancel_right₀ h]
  module

include hω in
/-- **A subgroup that has the group of one vector, and an element that keeps no subspace, is the
whole group.** -/
theorem eq_top_of_siegelGroup_le [FiniteDimensional K V] (hnd : ω.Nondegenerate)
    {L : Subgroup ω.isometryGroup} {v : V} (hv : v ≠ 0) (hvL : siegelGroup ω v ≤ L)
    {A : ω.isometryGroup} (hA : A ∈ L)
    (hAW : ∀ W : Submodule K V, (∀ x ∈ W, A.1 x ∈ W) → W = ⊥ ∨ W = ⊤) : L = ⊤ := by
  let S : Set V := {u | u ≠ 0 ∧ siegelGroup ω u ≤ L}
  have hS : ∀ g ∈ L, ∀ u ∈ S, g.1 u ∈ S := fun g hg u hu =>
    ⟨(LinearEquiv.map_ne_zero_iff _).2 hu.1, fun e he => by
      have h1 := L.mul_mem (L.mul_mem hg (hu.2 (conj_mem_siegelGroup_apply g he))) (L.inv_mem hg)
      rwa [show g * (g⁻¹ * e * g) * g⁻¹ = e by group] at h1⟩
  have hstep : ∀ u ∈ S, ∀ y ∈ S, ω u y ≠ 0 → ∀ x, ω u x ≠ 0 → x ∈ S := by
    intro u hu y hy h1 x h2
    have h3 : ω u x / ω u y ≠ 0 := div_ne_zero h2 h1
    have h4 : ω u ((ω u x / ω u y) • y) = ω u x := by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h1]
    obtain ⟨g, hg, h5⟩ := hω.exists_mem_siegelGroup_apply_eq (h4.symm ▸ h2) h4
    exact h5 ▸ hS g (hu.2 hg) _ ⟨smul_ne_zero h3 hy.1, (siegelGroup_smul h3 y).symm ▸ hy.2⟩
  have hspan : Submodule.span K S = ⊤ := by
    refine (hAW _ fun x hx => ?_).resolve_left fun h => hv ?_
    · have h1 : Submodule.span K S ≤ (Submodule.span K S).comap A.1.toLinearMap :=
        Submodule.span_le.2 fun u hu => Submodule.subset_span (hS A hA u hu)
      exact h1 hx
    · exact (Submodule.mem_bot K).1 (h ▸ Submodule.subset_span ⟨hv, hvL⟩)
  have hnbr : ∀ u ∈ S, ∃ y ∈ S, ω u y ≠ 0 := by
    intro u hu
    by_contra! hc
    obtain ⟨x, hx⟩ := exists_apply_ne_zero hnd hu.1
    have h1 : Submodule.span K S ≤ LinearMap.ker (ω u) := Submodule.span_le.2 hc
    exact hx (h1 (hspan ▸ Submodule.mem_top))
  have hall : ∀ u u', u ∈ S → ω u u' ≠ 0 → u' ∈ S := fun u u' hu h => by
    obtain ⟨y, hy, h1⟩ := hnbr u hu
    exact hstep u hu y hy h1 u' h
  refine hω.eq_top_of_symplecticTransvection_mem hnd fun u s => ?_
  by_cases hu : u = 0
  · rw [hu, hω.symplecticTransvection_zero_left]; exact L.one_mem
  obtain ⟨z, hz1, hz2⟩ := exists_apply_ne_zero_and hnd hv hu
  have h1 := hall z u (hall v z ⟨hv, hvL⟩ hz1) fun h => hz2 (hω.apply_eq_zero_symm h)
  exact h1.2 (hω.symplecticTransvection_mem_siegelGroup u s)

/-! ### The centre of a Sylow subgroup -/

/-- In characteristic 2, an isometry that fixes `v` and commutes with the maps `flagMap v w 1` is
the product of one of them and of a transvection with centre `v`. -/
theorem eq_flagMap_mul_symplecticTransvection (h2 : (2 : K) = 0) {v x₀ : V} (h₀ : ω v x₀ = 1)
    {z : ω.isometryGroup} (hz : z.1 v = v)
    (hzc : ∀ w, ω v w = 0 → Commute z (hω.flagMap v w 1)) :
    ∃ u s, ω v u = 0 ∧ z = hω.flagMap v u 1 * hω.symplecticTransvection v s := by
  have hu : ω v (z.1 x₀ - x₀) = 0 := by
    have h1 := isometryGroup_apply z v x₀
    rw [hz] at h1
    rw [map_sub, h1, sub_self]
  have ht : ∀ s, (hω.symplecticTransvection v s).1 v = v := fun s => by
    rw [hω.symplecticTransvection_apply, hω.self_eq_zero, mul_zero, zero_smul, add_zero]
  refine ⟨z.1 x₀ - x₀, -ω (z.1 x₀ - x₀) x₀, hu, hω.eq_of_commute_flagMap h₀ hz ?_ hzc ?_ ?_⟩
  · change (hω.flagMap v _ 1).1 ((hω.symplecticTransvection v _).1 v) = v
    rw [ht, hω.flagMap_apply_self hu]
  · intro w hw
    refine (hω.commute_flagMap h2 hu hw 1 1).mul_left (Commute.symm ?_)
    have h1 := hω.mul_symplecticTransvection_mul_inv (hω.flagMap v w 1) v
      (-ω (z.1 x₀ - x₀) x₀)
    rw [hω.flagMap_apply_self hw] at h1
    exact mul_inv_eq_iff_eq_mul.1 h1
  · change _ = (hω.flagMap v _ 1).1 ((hω.symplecticTransvection v _).1 x₀)
    rw [hω.symplecticTransvection_apply, h₀, map_add, map_smul, hω.flagMap_apply_self hu,
      hω.flagMap_apply hu, h₀]
    module

/-- An element of the second type has a conjugate with which its product has not order 1, 2, 3. -/
theorem exists_conj_pow_ne_one [FiniteDimensional K V] (hnd : ω.Nondegenerate) (h2 : (2 : K) = 0)
    (hdim : 5 ≤ Module.finrank K V) {v u : V} (hv : v ≠ 0) (hu : ω v u = 0)
    (huv : u ∉ Submodule.span K {v}) (s : K) : ∃ g : ω.isometryGroup,
      (hω.flagMap v u 1 * hω.symplecticTransvection v s *
        (g * (hω.flagMap v u 1 * hω.symplecticTransvection v s) * g⁻¹)) ^ 2 ≠ 1 ∧
      (hω.flagMap v u 1 * hω.symplecticTransvection v s *
        (g * (hω.flagMap v u 1 * hω.symplecticTransvection v s) * g⁻¹)) ^ 3 ≠ 1 := by
  have h5 : ∀ y : V, (2 : K) • y = 0 := fun y => by rw [h2, zero_smul]
  have hsymm : ∀ a b, ω a b = ω b a := fun a b => by
    rw [← hω.neg_eq b a]
    linear_combination -ω b a * h2
  -- the vectors
  obtain ⟨z, hz1, -, hz2⟩ := hω.exists_apply_eq_one_of_notMem hnd (a := u) (b := u) (c := v)
    fun h => by
      rw [Set.pair_eq_singleton] at h
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
      have ha0 : a ≠ 0 := fun h0 => hv (by rw [← ha, h0, zero_smul])
      exact huv (Submodule.mem_span_singleton.2 ⟨a⁻¹, by rw [← ha, inv_smul_smul₀ ha0]⟩)
  obtain ⟨u', hu'1, hu'2, hu'3⟩ := hω.exists_apply_eq_one_of_notMem hnd (a := v) (b := z) (c := u)
    fun h => by
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 h
      have h3 : b = 0 := by
        have := congrArg (ω v) hab
        rwa [map_add, map_smul, map_smul, hω.self_eq_zero, hz2, hu, smul_zero, zero_add,
          smul_eq_mul, mul_one] at this
      refine huv (Submodule.mem_span_singleton.2 ⟨a, ?_⟩)
      rw [← hab, h3, zero_smul, add_zero]
  obtain ⟨v', hv', hv'0⟩ : ∃ v' ∈ LinearMap.ker (((ω v).prod (ω u)).prod ((ω z).prod (ω u'))),
      v' ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun h0 => ?_
    have h3 := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 h0)
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h3
    omega
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (LinearMap.mem_ker.1 hv')
  obtain ⟨hv'1, hv'2⟩ := Prod.ext_iff.1 h3
  obtain ⟨hv'3, hv'4⟩ := Prod.ext_iff.1 h4
  change ω v v' = 0 at hv'1
  change ω u v' = 0 at hv'2
  change ω z v' = 0 at hv'3
  change ω u' v' = 0 at hv'4
  obtain ⟨r', hr1, hr2, hr3⟩ := hω.exists_apply_eq_one_of_notMem hnd (a := v) (b := u') (c := v')
    fun h => by
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 h
      have ha : a = 0 := by
        have := congrArg (ω z) hab
        rwa [map_add, map_smul, map_smul, hsymm z v, hz2, hu'2, hv'3, smul_zero, add_zero,
          smul_eq_mul, mul_one] at this
      have hb : b = 0 := by
        have := congrArg (ω u) hab
        rwa [map_add, map_smul, map_smul, hsymm u v, hu, hu'3, hv'2, smul_zero, zero_add,
          smul_eq_mul, mul_one] at this
      exact hv'0 (by rw [← hab, ha, hb, zero_smul, zero_smul, add_zero])
  -- the isometry
  obtain ⟨r, hr1, hr2, hr3⟩ : ∃ r, ω v r = 1 ∧ ω u' r = 0 ∧ ω v' r = 1 :=
    ⟨z + r', by rw [map_add, hz2, hr1, add_zero],
      by rw [map_add, hsymm u' z, hu'2, hr2, add_zero],
      by rw [map_add, hsymm v' z, hv'3, hr3, zero_add]⟩
  let g : ω.isometryGroup := hω.symplecticTransvection (r + v') 1 *
    hω.symplecticTransvection (v + r) 1 * hω.symplecticTransvection (u + u') 1
  have hgv : g.1 v = v' := by
    change (hω.symplecticTransvection (r + v') 1).1 ((hω.symplecticTransvection (v + r) 1).1
      ((hω.symplecticTransvection (u + u') 1).1 v)) = v'
    simp only [hω.symplecticTransvection_apply, map_add, LinearMap.add_apply, map_smul,
      hω.self_eq_zero, hsymm u v, hsymm u' v, hsymm r v, hu, hu'1, hr1, hr3,
      hsymm v' v, hv'1, smul_eq_mul]
    linear_combination (norm := module) h5 (v + (2 : K) • r + v')
  have hgu : g.1 u = u' := by
    change (hω.symplecticTransvection (r + v') 1).1 ((hω.symplecticTransvection (v + r) 1).1
      ((hω.symplecticTransvection (u + u') 1).1 u)) = u'
    have h6 : (hω.symplecticTransvection (u + u') 1).1 u = u' := by
      simp only [hω.symplecticTransvection_apply, map_add, LinearMap.add_apply, hω.self_eq_zero,
        hsymm u' u, hu'3]
      linear_combination (norm := module) h5 u
    rw [h6]
    simp only [hω.symplecticTransvection_apply, map_add, LinearMap.add_apply, map_smul,
      hu'1, hsymm r u', hr2, hsymm v' u', hv'4, smul_eq_mul]
    module
  set x := hω.flagMap v u 1 * hω.symplecticTransvection v s with hx
  have h6 : ∀ y, x.1 y = y + ω u y • v + ω v y • u + (s * ω v y) • v := fun y => by
    change (hω.flagMap v u 1).1 ((hω.symplecticTransvection v s).1 y) = _
    rw [hω.symplecticTransvection_apply, map_add, map_smul, hω.flagMap_apply_self hu,
      hω.flagMap_apply hu]
    module
  have h7 : ∀ y, (g * x * g⁻¹).1 y = y + ω u' y • v' + ω v' y • u' + (s * ω v' y) • v' := by
    intro y
    obtain ⟨y, rfl⟩ := g.1.surjective y
    have h8 : (g⁻¹).1 (g.1 y) = y := g.1.symm_apply_apply y
    change g.1 (x.1 ((g⁻¹).1 (g.1 y))) = _
    rw [h8, h6, ← hgu, ← hgv, isometryGroup_apply, isometryGroup_apply]
    simp only [map_add, map_smul]
  -- the values at `z`
  have hzz : (x * (g * x * g⁻¹)).1 z = z + u + s • v := by
    change x.1 ((g * x * g⁻¹).1 z) = _
    rw [h7, hsymm u' z, hu'2, hsymm v' z, hv'3, zero_smul, zero_smul, mul_zero, zero_smul, add_zero,
      add_zero, add_zero, h6, hz1, hz2]
    module
  have hz2' : (x * (g * x * g⁻¹)).1 (z + u + s • v) = z + v' := by
    change x.1 ((g * x * g⁻¹).1 (z + u + s • v)) = _
    rw [h7, h6]
    simp only [map_add, map_smul, hω.self_eq_zero, hu, hz1, hz2, hsymm u v, hsymm u' z, hu'2,
      hsymm u' u, hu'3, hsymm u' v, hu'1, hsymm v' z, hv'3, hsymm v' u, hv'2, hsymm v' v, hv'1,
      smul_eq_mul]
    linear_combination (norm := module) h5 (u + s • v)
  have hz3 : (x * (g * x * g⁻¹)).1 (z + v') = z + u + s • v + v' := by
    rw [map_add, hzz]
    congr 1
    change x.1 ((g * x * g⁻¹).1 v') = _
    rw [h7, hv'4, hω.self_eq_zero, zero_smul, zero_smul, mul_zero, zero_smul, add_zero,
      add_zero, add_zero, h6, hv'1, hv'2]
    module
  refine ⟨g, fun h => ?_, fun h => ?_⟩
  · have h8 : (x * (g * x * g⁻¹)).1 ((x * (g * x * g⁻¹)).1 z) = z := by
      rw [pow_two] at h
      exact congrArg (fun k : ω.isometryGroup => k.1 z) h
    rw [hzz, hz2'] at h8
    exact hv'0 (add_eq_left.1 h8)
  · have h8 : (x * (g * x * g⁻¹)).1 ((x * (g * x * g⁻¹)).1 ((x * (g * x * g⁻¹)).1 z)) = z := by
      rw [pow_succ', pow_two] at h
      exact congrArg (fun k : ω.isometryGroup => k.1 z) h
    rw [hzz, hz2', hz3] at h8
    have h9 := congrArg (ω u') h8
    simp only [map_add, map_smul, hsymm u' z, hu'2, hsymm u' u, hu'3, hsymm u' v, hu'1, hv'4,
      smul_eq_mul, mul_zero, add_zero, zero_add] at h9
    exact one_ne_zero h9

/-! ### The field with 2 elements -/

section Two

variable [FiniteDimensional K V] (hnd : ω.Nondegenerate) (hK : Nat.card K = 2)

include hK in
theorem _root_.eq_zero_or_eq_one_of_card_eq_two (a : K) : a = 0 ∨ a = 1 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite K
  classical
  by_contra! hc
  have h1 := Finset.card_le_univ ({0, 1, a} : Finset K)
  rw [Finset.card_insert_of_notMem (by simp [hc.1.symm]), Finset.card_pair hc.2.symm,
    ← Nat.card_eq_fintype_card, hK] at h1
  omega

include hK in
theorem _root_.two_eq_zero_of_card_eq_two : (2 : K) = 0 :=
  (eq_zero_or_eq_one_of_card_eq_two hK 2).resolve_right fun h =>
    one_ne_zero (α := K) (by linear_combination h)

include hnd hK

theorem symplecticTransvection_injective :
    Function.Injective fun u : V => hω.symplecticTransvection u 1 := by
  have key : ∀ u w : V, u ≠ 0 → hω.symplecticTransvection u 1 = hω.symplecticTransvection w 1 →
      u = w := fun u w hu h => by
    obtain ⟨x, hx⟩ := exists_apply_eq_one hnd hu
    have h1 : (hω.symplecticTransvection u 1).1 x = (hω.symplecticTransvection w 1).1 x := by
      rw [h]
    rw [hω.symplecticTransvection_apply, hω.symplecticTransvection_apply, hx, add_right_inj,
      one_mul, one_mul, one_smul] at h1
    rcases eq_zero_or_eq_one_of_card_eq_two hK (ω w x) with h2 | h2
    · rw [h2, zero_smul] at h1; exact absurd h1 hu
    · rwa [h2, one_smul] at h1
  intro u w h
  by_cases hu : u = 0
  · by_cases hw : w = 0
    · rw [hu, hw]
    · exact (key w u hw h.symm).symm
  · exact key u w hu h

theorem commute_symplecticTransvection_iff (u w : V) :
    Commute (hω.symplecticTransvection u 1) (hω.symplecticTransvection w 1) ↔ ω u w = 0 := by
  have h1 := hω.mul_symplecticTransvection_mul_inv (hω.symplecticTransvection u 1) w 1
  rw [hω.symplecticTransvection_apply, one_mul] at h1
  constructor
  · intro h
    rw [h.eq, mul_inv_cancel_right] at h1
    have h2 := hω.symplecticTransvection_injective hnd hK h1
    have h3 : ω u w • u = 0 := add_eq_left.1 h2.symm
    by_contra h5
    exact h5 (by rw [(smul_eq_zero.1 h3).resolve_left h5, map_zero, LinearMap.zero_apply])
  · intro h
    rw [h, zero_smul, add_zero] at h1
    exact mul_inv_eq_iff_eq_mul.1 h1

/-- The product of two transvections has order 1, 2 or 3. -/
theorem symplecticTransvection_mul_pow (u w : V) :
    (hω.symplecticTransvection u 1 * hω.symplecticTransvection w 1) ^ 2 = 1 ∨
      (hω.symplecticTransvection u 1 * hω.symplecticTransvection w 1) ^ 3 = 1 := by
  have h2 := two_eq_zero_of_card_eq_two hK
  have hinv : ∀ u : V, (hω.symplecticTransvection u 1)⁻¹ = hω.symplecticTransvection u 1 :=
    fun u => by
      rw [hω.symplecticTransvection_inv]
      congr 1
      linear_combination -h2
  have hsq : ∀ u : V, hω.symplecticTransvection u 1 * hω.symplecticTransvection u 1 = 1 :=
    fun u => by
      conv_lhs => rw [← hinv u, hinv u]
      nth_rw 1 [← hinv u]
      exact inv_mul_cancel _
  rcases eq_zero_or_eq_one_of_card_eq_two hK (ω u w) with h | h
  · left
    have h1 := (hω.commute_symplecticTransvection_iff hnd hK u w).2 h
    rw [h1.mul_pow, pow_two, pow_two, hsq, hsq, one_mul]
  · right
    have h1 := hω.mul_symplecticTransvection_mul_inv (hω.symplecticTransvection u 1) w 1
    have h3 := hω.mul_symplecticTransvection_mul_inv (hω.symplecticTransvection w 1) u 1
    have h4 : ω w u = 1 := by
      rw [← hω.neg_eq, h]
      linear_combination -h2
    rw [hω.symplecticTransvection_apply, h, one_mul, one_smul, hinv] at h1
    rw [hω.symplecticTransvection_apply, h4, one_mul, one_smul, hinv, add_comm, ← h1] at h3
    set a := hω.symplecticTransvection u 1
    set b := hω.symplecticTransvection w 1
    calc (a * b) ^ 3 = (a * b * a) * (b * a * b) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (b * a * b) * (b * a * b) := by rw [h3]
      _ = b * a * (b * b) * a * b := by simp only [mul_assoc]
      _ = b * (a * a) * b := by rw [hsq, mul_one, ← mul_assoc]
      _ = 1 := by rw [hsq, mul_one, hsq]

variable (hdim : 5 ≤ Module.finrank K V)
include hdim

/-- **An automorphism permutes the transvections.** -/
theorem exists_apply_symplecticTransvection (φ : MulAut ω.isometryGroup) (u : V) :
    ∃ u', φ (hω.symplecticTransvection u 1) = hω.symplecticTransvection u' 1 := by
  have h2 := two_eq_zero_of_card_eq_two hK
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have : Finite V := Module.finite_of_finite K
  have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  have : Finite ω.isometryGroup := Finite.of_injective
    (fun g : ω.isometryGroup => (g.1 : V → V)) fun g h hgh =>
      Subtype.ext (LinearEquiv.ext (congrFun hgh))
  by_cases hu0 : u = 0
  · exact ⟨0, by rw [hu0, hω.symplecticTransvection_zero_left, map_one]⟩
  let U : Sylow 2 ω.isometryGroup := default
  obtain ⟨v, hv, hUv⟩ := exists_forall_apply_eq 2 U.isPGroup
  obtain ⟨v', hv', hUv'⟩ := exists_forall_apply_eq 2 (φ • U).isPGroup
  -- the image of one transvection
  suffices h : ∃ u', φ (hω.symplecticTransvection v 1) = hω.symplecticTransvection u' 1 by
    obtain ⟨u', h⟩ := h
    obtain ⟨g, rfl⟩ := hω.exists_isometryGroup_apply_eq hnd hv hu0
    refine ⟨(φ g).1 u', ?_⟩
    rw [← hω.mul_symplecticTransvection_mul_inv, map_mul, map_mul, map_inv, h,
      hω.mul_symplecticTransvection_mul_inv]
  obtain ⟨x₀, h₀⟩ := exists_apply_eq_one hnd hv'
  have hzU : φ (hω.symplecticTransvection v 1) ∈ (φ • U).1 :=
    Subgroup.smul_mem_pointwise_smul _ φ _
      (siegelGroup_le_sylow U hUv (hω.symplecticTransvection_mem_siegelGroup v 1))
  obtain ⟨w, s, hw, hz⟩ := hω.eq_flagMap_mul_symplecticTransvection h2 h₀ (hUv' _ hzU)
    fun w hw => by
    obtain ⟨e, he, h3⟩ := Subgroup.mem_smul_pointwise_iff_exists _ _ _ |>.1
      (siegelGroup_le_sylow (φ • U) hUv' (hω.flagMap_mem hw 1))
    rw [← h3]
    have h4 := hω.mul_symplecticTransvection_mul_inv e v 1
    rw [hUv e he] at h4
    exact (show Commute (hω.symplecticTransvection v 1) e from
      (mul_inv_eq_iff_eq_mul.1 h4).symm).map φ
  by_cases hwv : w ∈ Submodule.span K {v'}
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hwv
    have h3 : hω.flagMap v' (a • v') 1 = 1 := Subtype.ext (LinearEquiv.ext fun x => by
      rw [hω.flagMap_apply hw, map_smul, LinearMap.smul_apply, smul_eq_mul]
      have h5 : (2 : K) • v' = 0 := by rw [h2, zero_smul]
      change _ = x
      linear_combination (norm := module) (a * ω v' x) • h5)
    rw [h3, one_mul] at hz
    rcases eq_zero_or_eq_one_of_card_eq_two hK s with rfl | rfl
    · exfalso
      rw [hω.symplecticTransvection_zero_right, map_eq_one_iff φ φ.injective,
        ← hω.symplecticTransvection_zero_left 1] at hz
      exact hv (hω.symplecticTransvection_injective hnd hK hz)
    · exact ⟨v', hz⟩
  · exfalso
    obtain ⟨g, h3, h4⟩ := hω.exists_conj_pow_ne_one hnd h2 hdim hv' hw hwv s
    obtain ⟨g, rfl⟩ := φ.surjective g
    rw [← hz, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_pow, Ne,
      map_eq_one_iff φ φ.injective, hω.mul_symplecticTransvection_mul_inv] at h3 h4
    exact (hω.symplecticTransvection_mul_pow hnd hK v (g.1 v)).elim h3 h4

include hω in
/-- **Every automorphism of the symplectic group over the field with 2 elements is inner**, in
dimension at least 5. -/
theorem exists_forall_eq_conj (φ : MulAut ω.isometryGroup) :
    ∃ g : ω.isometryGroup, ∀ x, φ x = g * x * g⁻¹ := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have : Finite V := Module.finite_of_finite K
  choose σ hσ using hω.exists_apply_symplecticTransvection hnd hK hdim φ
  have hinj : Function.Injective σ := fun u w h => by
    refine hω.symplecticTransvection_injective hnd hK (φ.injective ?_)
    rw [hσ, hσ, h]
  have hsurj : Function.Surjective σ := Finite.surjective_of_injective hinj
  have hform : ∀ u w, ω (σ u) (σ w) = ω u w := fun u w => by
    have h1 : ω (σ u) (σ w) = 0 ↔ ω u w = 0 := by
      rw [← hω.commute_symplecticTransvection_iff hnd hK,
        ← hω.commute_symplecticTransvection_iff hnd hK, ← hσ, ← hσ]
      exact ⟨fun h => φ.injective (by rw [map_mul, map_mul]; exact h.eq), fun h => h.map φ⟩
    rcases eq_zero_or_eq_one_of_card_eq_two hK (ω u w) with h2 | h2
    · rw [h2, h1.2 h2]
    · rw [h2]
      exact (eq_zero_or_eq_one_of_card_eq_two hK _).resolve_left fun h3 =>
        one_ne_zero (h2.symm.trans (h1.1 h3))
  have hadd : ∀ u w, σ (u + w) = σ u + σ w := fun u w => ext_left hnd fun z => by
    obtain ⟨z, rfl⟩ := hsurj z
    rw [map_add, LinearMap.add_apply, hform, hform, hform, map_add, LinearMap.add_apply]
  have h0 : σ 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact left_eq_add.1 this
  let e : V ≃ₗ[K] V := LinearEquiv.ofBijective
    { toFun := σ
      map_add' := hadd
      map_smul' := fun a u => by
        rcases eq_zero_or_eq_one_of_card_eq_two hK a with rfl | rfl
        · rw [zero_smul, h0, RingHom.id_apply, zero_smul]
        · rw [one_smul, RingHom.id_apply, one_smul] } ⟨hinj, hsurj⟩
  let g : ω.isometryGroup := ⟨e, LinearMap.mem_isometryGroup_iff.2 fun u w => hform u w⟩
  refine ⟨g, fun x => ?_⟩
  have h3 : MonoidHom.eqLocus φ.toMonoidHom (MulAut.conj g).toMonoidHom = ⊤ :=
    hω.eq_top_of_symplecticTransvection_mem hnd fun u s => by
      change φ _ = g * _ * g⁻¹
      rcases eq_zero_or_eq_one_of_card_eq_two hK s with rfl | rfl
      · rw [hω.symplecticTransvection_zero_right, map_one, mul_one, mul_inv_cancel]
      · rw [hω.mul_symplecticTransvection_mul_inv, hσ]
        rfl
  exact (h3 ▸ Subgroup.mem_top x : x ∈ MonoidHom.eqLocus φ.toMonoidHom (MulAut.conj g).toMonoidHom)

include hω in
/-- **A normal image of the isometry group, with trivial centraliser, is the whole group**, over the
field with 2 elements and in dimension at least 5. -/
theorem range_eq_top_of_card_eq_two {G : Type*} [Group G] (π : ω.isometryGroup →* G)
    (hπ : Function.Injective π) [hN : π.range.Normal]
    (hcent : Subgroup.centralizer (π.range : Set G) = ⊥) : π.range = ⊤ := by
  refine top_le_iff.1 fun y _ => ?_
  let E := MonoidHom.ofInjective hπ
  let φ : MulAut ω.isometryGroup := (E.trans (MulAut.conjNormal y)).trans E.symm
  have hφ : ∀ x, π (φ x) = y * π x * y⁻¹ := fun x => by
    have h1 : E (φ x) = MulAut.conjNormal y (E x) := E.apply_symm_apply _
    exact (congrArg Subtype.val h1).trans (MulAut.conjNormal_apply y (E x))
  obtain ⟨g, hg⟩ := hω.exists_forall_eq_conj hnd hK hdim φ
  have h1 : (π g)⁻¹ * y ∈ Subgroup.centralizer (π.range : Set G) := by
    refine Subgroup.mem_centralizer_iff.2 ?_
    rintro _ ⟨x, rfl⟩
    have h2 := hφ x
    rw [hg, map_mul, map_mul, map_inv] at h2
    have h3 : π x = (π g)⁻¹ * (y * π x * y⁻¹) * π g := by rw [← h2]; group
    calc π x * ((π g)⁻¹ * y) = (π g)⁻¹ * (y * π x * y⁻¹) * π g * ((π g)⁻¹ * y) := by rw [← h3]
      _ = (π g)⁻¹ * y * π x := by group
  rw [hcent, Subgroup.mem_bot, inv_mul_eq_one] at h1
  exact ⟨g, h1⟩

end Two

end LinearMap.BilinForm.IsAlt
