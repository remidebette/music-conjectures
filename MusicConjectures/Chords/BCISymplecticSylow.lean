module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.Sylow
public import MusicConjectures.Chords.BCISymplecticAutomorphisms

/-!
# The Sylow subgroups of the symplectic group for the characteristic

Let `ω` be a nondegenerate alternating form on a space `V` of dimension at least 4 over a finite
field of odd characteristic `p`, and let `U` be a Sylow `p`-subgroup of its isometry group. Then `U`
fixes a vector `v ≠ 0`, and

* the elements of `U` that commute with `U` are the transvections with centre `v`; this holds also
  in the image of `U` by a homomorphism with only scalars in its kernel
  (`transvectionImage_eq_inf_centralizer`);
* the transvections with centre `v` are commutators of elements of `U`
  (`symplecticTransvection_mem_commutator`).

By Sylow's theorem, if the image of the isometry group is normal in a group `G`, conjugation by an
element of `G` permutes the images of the groups of transvections (`exists_map_conj_eq_of_normal`).

*Proof.* For `w` orthogonal to `v`, let `e w` be the isometry
`x ↦ x + ω w x • v + ω v x • w + ω v x • v`, a product of two transvections (`siegelMap`). It is in
the group of the isometries that fix `v` and act trivially on the vectors orthogonal to `v`, modulo
`v` (`siegelGroup`). This is a `p`-group, normal in the stabiliser of `v`, so `U` contains it. The
commutator of `e w` and `e w'` is the transvection `x ↦ x + 2 ω w w' ω v x • v`.
-/

@[expose] public section

/-- Conjugation by an element of `G`, for a normal subgroup that is an image: on the image of a
Sylow subgroup it is conjugation by an element of the image. -/
theorem Sylow.exists_map_conj_eq {Γ G : Type*} [Group Γ] [Group G] [Finite Γ] {p : ℕ}
    [Fact p.Prime] (π : Γ →* G) [hN : π.range.Normal] (U : Sylow p Γ) (y : G) :
    ∃ g : Γ, (U.1.map π).map (MulAut.conj y).toMonoidHom =
      (U.1.map π).map (MulAut.conj (π g)).toMonoidHom := by
  let Q : Sylow p π.range := U.mapSurjective π.rangeRestrict_surjective
  have key : ∀ (φ : MulAut π.range) (y : G), (∀ a, (φ a : G) = y * a * y⁻¹) →
      (φ • Q).1.map π.range.subtype = (U.1.map π).map (MulAut.conj y).toMonoidHom := by
    intro φ y h
    ext x
    constructor
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
      exact ⟨π a, ⟨a, ha, rfl⟩, (h (π.rangeRestrict a)).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨φ (π.rangeRestrict a), ⟨_, ⟨a, ha, rfl⟩, rfl⟩, h _⟩
  have : Finite π.range := Finite.of_surjective _ π.rangeRestrict_surjective
  let c : MulAut π.range := MulAut.conjNormal y
  obtain ⟨⟨_, g, rfl⟩, hs⟩ := MulAction.exists_smul_eq π.range Q (c • Q)
  refine ⟨g, ?_⟩
  rw [← key c y fun a => MulAut.conjNormal_apply y a, ← hs, Sylow.smul_def]
  exact key _ _ fun a => rfl

/-- An automorphism maps the centre of a subgroup to the centre of its image. -/
theorem Subgroup.map_inf_centralizer_mulAut {G : Type*} [Group G] (A : Subgroup G) (φ : MulAut G) :
    (A ⊓ Subgroup.centralizer A).map φ.toMonoidHom =
      A.map φ.toMonoidHom ⊓ Subgroup.centralizer (A.map φ.toMonoidHom) := by
  ext x
  constructor
  · rintro ⟨a, ⟨ha, hc⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, Subgroup.mem_centralizer_iff.2 ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.1 hc b hb]
  · rintro ⟨⟨a, ha, rfl⟩, hc⟩
    refine ⟨a, ⟨ha, Subgroup.mem_centralizer_iff.2 fun b hb => φ.injective ?_⟩, rfl⟩
    have h := Subgroup.mem_centralizer_iff.1 hc _ ⟨b, hb, rfl⟩
    rw [← map_mul, ← map_mul] at h
    exact h

/-- A `p`-group that acts on a set whose number of elements `p ^ m` does not divide has a point
stabiliser of index less than `p ^ m`. -/
theorem IsPGroup.exists_index_stabilizer {U X : Type*} [Group U] [Finite U] {p : ℕ}
    [Fact p.Prime] (hU : IsPGroup p U) [MulAction U X] [Finite X] {m : ℕ}
    (hX : ¬ p ^ m ∣ Nat.card X) : ∃ x : X, ∃ j < m, (MulAction.stabilizer U x).index = p ^ j := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : X, ¬ p ^ m ∣ (MulAction.stabilizer U x).index := by
    by_contra! hc
    refine hX ?_
    have := Fintype.ofFinite (Quotient (MulAction.orbitRel U X))
    rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits U X), Nat.card_sigma]
    refine Finset.dvd_sum fun o _ => ?_
    have h := hc o.out
    rwa [MulAction.index_stabilizer, ← Nat.card_coe_set_eq] at h
  obtain ⟨j, hj⟩ := hU.index (MulAction.stabilizer U x)
  exact ⟨x, j, not_le.1 fun h => hx (hj ▸ pow_dvd_pow p h), hj⟩

/-- A subgroup of index 1 or `p` of a `p`-group has the commutators. -/
theorem IsPGroup.commutator_le_of_index {U : Type*} [Group U] [Finite U] {p : ℕ} [Fact p.Prime]
    (hU : IsPGroup p U) {H : Subgroup U} {j : ℕ} (hj1 : j < 2) (hj : H.index = p ^ j) :
    commutator U ≤ H := by
  have hp : p.Prime := Fact.out
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · have : H = ⊤ := Subgroup.index_eq_one.1 (by rw [hj, pow_zero])
    exact this ▸ le_top
  · rw [pow_one] at hj
    have hnt : Nontrivial U := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      have := Subgroup.index_eq_one.2 (Subsingleton.elim H ⊤)
      exact hp.one_lt.ne' (hj.symm.trans this)
    obtain ⟨m, hm0, hm⟩ := hU.nontrivial_iff_card.1 hnt
    have : H.Normal := Subgroup.normal_of_index_eq_minFac_card (by
      rw [hj, hm, hp.pow_minFac hm0.ne'])
    have hcyc : IsCyclic (U ⧸ H) := isCyclic_of_prime_card (p := p) (by
      rw [← hj]; rfl)
    exact Subgroup.Normal.quotient_commutative_iff_commutator_le.1 inferInstance

/-- A `p`-group that acts on a set whose number of elements `p ^ 2` does not divide: its commutators
have a common fixed point. -/
theorem IsPGroup.exists_forall_commutator_smul_eq {U X : Type*} [Group U] [Finite U] {p : ℕ}
    [Fact p.Prime] (hU : IsPGroup p U) [MulAction U X] [Finite X] (hX : ¬ p * p ∣ Nat.card X) :
    ∃ x : X, ∀ g ∈ commutator U, g • x = x := by
  obtain ⟨x, j, hj1, hj⟩ := hU.exists_index_stabilizer (m := 2) (pow_two p ▸ hX)
  exact ⟨x, fun g hg => hU.commutator_le_of_index hj1 hj hg⟩

namespace LinearMap.BilinForm.IsAlt

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ω : LinearMap.BilinForm K V}
  (hω : ω.IsAlt)

theorem isometryGroup_apply (g : ω.isometryGroup) (x y : V) : ω (g.1 x) (g.1 y) = ω x y :=
  LinearMap.isometryGroup_map_app ω g x y

include hω in
theorem apply_eq_zero_symm {x y : V} (h : ω x y = 0) : ω y x = 0 := by
  rw [← hω.neg_eq, h, neg_zero]

section Nondegenerate

variable [FiniteDimensional K V] (hnd : ω.Nondegenerate)
include hnd

theorem ext_left {x y : V} (h : ∀ z, ω x z = ω y z) : x = y :=
  (LinearMap.BilinForm.toDual ω hnd).injective (LinearMap.ext h)

/-- A vector orthogonal to all the vectors orthogonal to `v` is a multiple of `v`. -/
theorem eq_smul_of_forall {v x₀ w : V} (h₀ : ω v x₀ = 1) (h : ∀ x, ω v x = 0 → ω w x = 0) :
    w = ω w x₀ • v := by
  refine ext_left hnd fun z => ?_
  have h1 := h (z - ω v z • x₀) (by rw [map_sub, map_smul, h₀, smul_eq_mul, mul_one, sub_self])
  rw [map_sub, map_smul, sub_eq_zero] at h1
  rw [h1, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

theorem exists_apply_eq_one {v : V} (hv : v ≠ 0) : ∃ x, ω v x = 1 := by
  obtain ⟨x, hx⟩ := exists_apply_ne_zero hnd hv
  exact ⟨(ω v x)⁻¹ • x, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]⟩

theorem exists_orthogonal_pair {v : V} (hv : v ≠ 0) (hdim : 3 ≤ Module.finrank K V) :
    ∃ w w', ω v w = 0 ∧ ω v w' = 0 ∧ ω w w' ≠ 0 := by
  by_contra! hc
  obtain ⟨x₀, h₀⟩ := exists_apply_eq_one hnd hv
  have h1 : LinearMap.ker (ω v) ≤ Submodule.span K {v} := fun w hw =>
    Submodule.mem_span_singleton.2 ⟨_, (eq_smul_of_forall hnd h₀ fun x hx => hc w x hw hx).symm⟩
  have h2 := Submodule.finrank_mono h1
  have h3 := Module.Dual.finrank_ker_add_one_of_ne_zero (f := ω v) fun h0 => by
    rw [h0] at h₀; exact zero_ne_one h₀
  rw [finrank_span_singleton hv] at h2
  omega

/-- Two vectors that are not 0 have a common vector orthogonal to neither. -/
theorem exists_apply_ne_zero_and {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ z, ω u z ≠ 0 ∧ ω v z ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_apply_ne_zero hnd hu
  obtain ⟨b, hb⟩ := exists_apply_ne_zero hnd hv
  by_cases h1 : ω v a = 0
  swap
  · exact ⟨a, ha, h1⟩
  by_cases h2 : ω u b = 0
  swap
  · exact ⟨b, h2, hb⟩
  exact ⟨a + b, by rwa [map_add, h2, add_zero], by rwa [map_add, h1, zero_add]⟩

include hω in
/-- The isometry group is transitive on the vectors that are not 0. -/
theorem exists_isometryGroup_apply_eq {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ g : ω.isometryGroup, g.1 u = v := by
  have key : ∀ {u v : V}, ω u v ≠ 0 → ∃ g : ω.isometryGroup, g.1 u = v := by
    intro u v h
    refine ⟨hω.symplecticTransvection (v - u) (ω v u)⁻¹, ?_⟩
    have h' : ω v u ≠ 0 := fun h0 => h (hω.apply_eq_zero_symm h0)
    rw [hω.symplecticTransvection_apply, map_sub, LinearMap.sub_apply, hω.self_eq_zero, sub_zero,
      inv_mul_cancel₀ h', one_smul, add_sub_cancel]
  obtain ⟨z, hz1, hz2⟩ := exists_apply_ne_zero_and hnd hu hv
  obtain ⟨g, hg⟩ := key hz1
  obtain ⟨h, hh⟩ := key (fun h0 => hz2 (hω.apply_eq_zero_symm h0))
  exact ⟨h * g, (congrArg h.1 hg).trans hh⟩

end Nondegenerate

/-! ### The group of a vector -/

/-- The isometries that fix `v` and act trivially on the vectors orthogonal to `v`, modulo `v`. -/
def siegelGroup (ω : LinearMap.BilinForm K V) (v : V) : Subgroup ω.isometryGroup where
  carrier := {g | g.1 v = v ∧ ∀ x, ω v x = 0 → ∃ a : K, g.1 x = x + a • v}
  one_mem' := ⟨rfl, fun x _ => ⟨0, by rw [zero_smul, add_zero]; rfl⟩⟩
  mul_mem' := by
    rintro g h ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨(congrArg g.1 h3).trans h1, fun x hx => ?_⟩
    obtain ⟨a, ha⟩ := h4 x hx
    obtain ⟨b, hb⟩ := h2 x hx
    refine ⟨b + a, (congrArg g.1 ha).trans ?_⟩
    rw [map_add, map_smul, h1, hb, add_smul, add_assoc]
  inv_mem' := by
    rintro g ⟨h1, h2⟩
    have h3 : ∀ x, (g⁻¹).1 (g.1 x) = x := fun x => g.1.symm_apply_apply x
    have h4 : (g⁻¹).1 v = v := by conv_lhs => rw [← h1]; exact h3 v
    refine ⟨h4, fun x hx => ?_⟩
    obtain ⟨a, ha⟩ := h2 x hx
    refine ⟨-a, ?_⟩
    have h5 := h3 x
    rw [ha, map_add, map_smul, h4] at h5
    rw [neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq, h5]

theorem conj_mem_siegelGroup {v : V} {g e : ω.isometryGroup} (hg : g.1 v = v)
    (he : e ∈ siegelGroup ω v) : g * e * g⁻¹ ∈ siegelGroup ω v := by
  have h3 : ∀ x, g.1 ((g⁻¹).1 x) = x := fun x => g.1.apply_symm_apply x
  have h4 : (g⁻¹).1 v = v := by
    conv_lhs => rw [← hg]
    exact g.1.symm_apply_apply v
  refine ⟨?_, fun x hx => ?_⟩
  · change g.1 (e.1 ((g⁻¹).1 v)) = v
    rw [h4, he.1, hg]
  · obtain ⟨a, ha⟩ := he.2 ((g⁻¹).1 x) (by
      rw [← isometryGroup_apply g, hg, h3, hx])
    refine ⟨a, ?_⟩
    change g.1 (e.1 ((g⁻¹).1 x)) = _
    rw [ha, map_add, map_smul, h3, hg]

theorem isPGroup_siegelGroup (p : ℕ) [hp : Fact p.Prime] [CharP K p] (v : V) :
    IsPGroup p (siegelGroup ω v) := by
  rintro ⟨g, h1, h2⟩
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨0, Subtype.ext (Subtype.ext (LinearEquiv.ext fun x => Subsingleton.elim _ _))⟩
  have : CharP (Module.End K V) p := charP_of_injective_algebraMap' K p
  let N : Module.End K V := g.1.toLinearMap - 1
  have hN : ∀ x, N x = g.1 x - x := fun x => rfl
  have hN3 : N ^ 3 = 0 := LinearMap.ext fun x => by
    change N (N (N x)) = 0
    obtain ⟨a, ha⟩ := h2 (N x) (by
      rw [hN, map_sub, ← isometryGroup_apply g v x, h1, sub_self])
    rw [hN (N x), ha, add_sub_cancel_left, map_smul, hN, h1, sub_self, smul_zero]
  have h3 : N ^ p ^ 2 = 0 := pow_eq_zero_of_le (by have := hp.out.two_le; nlinarith) hN3
  rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, sub_eq_zero] at h3
  refine ⟨2, Subtype.ext (Subtype.ext (LinearEquiv.toLinearMap_injective ?_))⟩
  have h4 : ∀ m : ℕ, ((g ^ m).1 : V →ₗ[K] V) = (g.1 : V →ₗ[K] V) ^ m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, pow_succ, ← ih]; rfl
  exact (h4 _).trans h3

/-- The isometry `x ↦ x + ω w x • v + ω v x • w + ω v x • v`, for `w` orthogonal to `v`. -/
noncomputable def siegelMap (v w : V) : ω.isometryGroup :=
  hω.symplecticTransvection (w + v) 1 * hω.symplecticTransvection w (-1)

theorem siegelMap_apply {v w : V} (h : ω v w = 0) (x : V) :
    (hω.siegelMap v w).1 x = x + ω w x • v + ω v x • w + ω v x • v := by
  change (hω.symplecticTransvection (w + v) 1).1 ((hω.symplecticTransvection w (-1)).1 x) = _
  rw [hω.symplecticTransvection_apply, hω.symplecticTransvection_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, hω.self_eq_zero, h, smul_eq_mul, mul_zero,
    add_zero]
  module

theorem siegelMap_mem {v w : V} (h : ω v w = 0) : hω.siegelMap v w ∈ siegelGroup ω v := by
  refine ⟨?_, fun x hx => ⟨ω w x, ?_⟩⟩
  · rw [hω.siegelMap_apply h, hω.self_eq_zero, hω.apply_eq_zero_symm h]; simp
  · rw [hω.siegelMap_apply h, hx]; simp

theorem symplecticTransvection_mem_siegelGroup (v : V) (s : K) :
    hω.symplecticTransvection v s ∈ siegelGroup ω v := by
  refine ⟨?_, fun x hx => ⟨0, ?_⟩⟩
  · rw [hω.symplecticTransvection_apply, hω.self_eq_zero]; simp
  · rw [hω.symplecticTransvection_apply, hx]; simp

/-- The commutator of two of these isometries. -/
theorem siegelMap_mul_siegelMap {v w w' : V} (h : ω v w = 0) (h' : ω v w' = 0) :
    hω.siegelMap v w * hω.siegelMap v w' =
      hω.symplecticTransvection v (2 * ω w w') * (hω.siegelMap v w' * hω.siegelMap v w) := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  change (hω.siegelMap v w).1 ((hω.siegelMap v w').1 x) =
    (hω.symplecticTransvection v (2 * ω w w')).1 ((hω.siegelMap v w').1 ((hω.siegelMap v w).1 x))
  rw [hω.symplecticTransvection_apply]
  simp only [hω.siegelMap_apply h, hω.siegelMap_apply h', map_add, map_smul,
    hω.self_eq_zero, h, h', hω.apply_eq_zero_symm h, hω.apply_eq_zero_symm h', smul_eq_mul,
    mul_zero, add_zero]
  rw [← hω.neg_eq w w']
  module

/-- An isometry that fixes `v` and commutes with all the maps `siegelMap v w` is a transvection. -/
theorem eq_symplecticTransvection_of_commute [FiniteDimensional K V] (hnd : ω.Nondegenerate)
    (h2 : (2 : K) ≠ 0) {v : V} (hv : v ≠ 0) {z : ω.isometryGroup} (hz : z.1 v = v)
    (h : ∀ w, ω v w = 0 → Commute z (hω.siegelMap v w)) :
    ∃ s, z = hω.symplecticTransvection v s := by
  obtain ⟨x₀, h₀⟩ := exists_apply_eq_one hnd hv
  have hzx : ∀ x, ω v (z.1 x) = ω v x := fun x => by
    conv_lhs => rw [← hz]
    exact isometryGroup_apply z v x
  -- `z` fixes the vectors orthogonal to `v`
  have h3 : ∀ w, ω v w = 0 → z.1 w = w := by
    intro w hw
    have h4 : z.1 ((hω.siegelMap v w).1 x₀) = (hω.siegelMap v w).1 (z.1 x₀) :=
      congrArg (fun g : ω.isometryGroup => g.1 x₀) (h w hw).eq
    rw [hω.siegelMap_apply hw, hω.siegelMap_apply hw, hzx, h₀, map_add, map_add, map_add, map_smul,
      map_smul, map_smul, hz, one_smul, one_smul] at h4
    have h5 : z.1 w = w + (ω w (z.1 x₀) - ω w x₀) • v := by
      rw [sub_smul]
      linear_combination (norm := module) h4
    have h6 := isometryGroup_apply z w x₀
    rw [h5, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hzx, h₀, smul_eq_mul,
      mul_one] at h6
    have h7 : 2 * (ω w (z.1 x₀) - ω w x₀) = 0 := by linear_combination h6
    rw [h5, (mul_eq_zero.1 h7).resolve_left h2, zero_smul, add_zero]
  have h4 := eq_smul_of_forall hnd h₀ (w := z.1 x₀ - x₀) fun x hx => by
    have h5 := isometryGroup_apply z x₀ x
    rw [h3 x hx] at h5
    rw [map_sub, LinearMap.sub_apply, h5, sub_self]
  refine ⟨ω (z.1 x₀ - x₀) x₀, Subtype.ext (LinearEquiv.ext fun x => ?_)⟩
  rw [hω.symplecticTransvection_apply]
  have h5 := h3 (x - ω v x • x₀) (by
    rw [map_sub, map_smul, h₀, smul_eq_mul, mul_one, sub_self])
  rw [map_sub, map_smul] at h5
  rw [mul_comm, mul_smul, ← h4, smul_sub]
  linear_combination (norm := module) h5

/-! ### The Sylow subgroups -/

section Sylow

variable [Finite K] [FiniteDimensional K V] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

theorem exists_forall_apply_eq [Nontrivial V] {U : Subgroup ω.isometryGroup} (hU : IsPGroup p U) :
    ∃ v : V, v ≠ 0 ∧ ∀ g ∈ U, g.1 v = v := by
  have : Finite V := Module.finite_of_finite K
  let : MulAction U V :=
    { smul := fun g x => g.1.1 x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have h1 : p ∣ Nat.card V := by
    rw [Module.natCard_eq_pow_finrank (K := K)]
    refine dvd_pow ?_ Module.finrank_pos.ne'
    have := Fintype.ofFinite K
    obtain ⟨n, -, hn⟩ := FiniteField.card K p
    rw [Nat.card_eq_fintype_card, hn]
    exact dvd_pow_self p n.pos.ne'
  obtain ⟨v, hv, h0⟩ := hU.exists_fixed_point_of_prime_dvd_card_of_fixed_point V h1
    (a := 0) fun g => map_zero g.1.1
  exact ⟨v, h0.symm, fun g hg => hv ⟨g, hg⟩⟩

variable {p} (U : Sylow p ω.isometryGroup) {v : V} (hUv : ∀ g ∈ U, g.1 v = v)
include hUv

omit [FiniteDimensional K V] [Finite K] in
theorem siegelGroup_le_sylow : siegelGroup ω v ≤ U.1 := by
  have h1 : U.1 ≤ Subgroup.normalizer (siegelGroup ω v : Set ω.isometryGroup) := fun g hg => by
    refine Subgroup.mem_normalizer_iff.2 fun e => ⟨fun he => conj_mem_siegelGroup (hUv g hg) he,
      fun he => ?_⟩
    have h2 := conj_mem_siegelGroup (hUv _ (U.1.inv_mem hg)) he
    rwa [show g⁻¹ * (g * e * g⁻¹) * g⁻¹⁻¹ = e by group] at h2
  have h2 := U.isPGroup.to_sup_of_normal_right' (isPGroup_siegelGroup p v) h1
  exact le_sup_right.trans (U.maximal_isPGroup.2 h2 le_sup_left)

omit [Finite K] in
/-- The transvections with centre `v` are commutators. -/
theorem symplecticTransvection_mem_commutator (hnd : ω.Nondegenerate) (h2 : (2 : K) ≠ 0)
    (hdim : 3 ≤ Module.finrank K V) (hv : v ≠ 0) (s : K) :
    hω.symplecticTransvection v s ∈ ⁅U.1, U.1⁆ := by
  obtain ⟨w, w', hw, hw', h⟩ := exists_orthogonal_pair hnd hv hdim
  have hle := siegelGroup_le_sylow U hUv
  have h3 : ω v ((s / (2 * ω w w')) • w) = 0 := by rw [map_smul, hw, smul_zero]
  have h4 := Subgroup.commutator_mem_commutator (hle (hω.siegelMap_mem h3))
    (hle (hω.siegelMap_mem hw'))
  rw [commutatorElement_def, hω.siegelMap_mul_siegelMap h3 hw'] at h4
  convert h4 using 1
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have h5 : 2 * (s / (2 * ω w w') * ω w w') = s := by field_simp
  rw [h5]
  group

omit [Finite K] in
/-- **The centre of the image of a Sylow subgroup** is the image of a group of transvections. -/
theorem transvectionImage_eq_inf_centralizer {G : Type*} [Group G] (π : ω.isometryGroup →* G)
    (hnd : ω.Nondegenerate) (h2 : (2 : K) ≠ 0) (hv : v ≠ 0)
    (hπ : ∀ g ∈ π.ker, ∃ c : K, ∀ x, g.1 x = c • x) :
    hω.transvectionImage π v = U.1.map π ⊓ Subgroup.centralizer (U.1.map π) := by
  have hle := siegelGroup_le_sylow U hUv
  ext y
  constructor
  · intro hy
    obtain ⟨s, rfl⟩ := (hω.mem_transvectionImage π).1 hy
    refine ⟨⟨_, hle (hω.symplecticTransvection_mem_siegelGroup v s), rfl⟩,
      Subgroup.mem_centralizer_iff.2 ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have h3 := hω.mul_symplecticTransvection_mul_inv u v s
    rw [hUv u hu] at h3
    rw [← map_mul, ← map_mul, mul_inv_eq_iff_eq_mul.1 h3]
  · rintro ⟨⟨z, hz, rfl⟩, hc⟩
    obtain ⟨s, rfl⟩ := hω.eq_symplecticTransvection_of_commute hnd h2 hv (hUv z hz) fun w hw => by
      have he := hle (hω.siegelMap_mem hw)
      have h3 := Subgroup.mem_centralizer_iff.1 hc _ ⟨_, he, rfl⟩
      obtain ⟨c, h4⟩ := hπ (z * hω.siegelMap v w * (z⁻¹ * (hω.siegelMap v w)⁻¹)) (by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, ← h3]; group)
      have h5 := hUv _ (U.1.mul_mem (U.1.mul_mem hz he)
        (U.1.mul_mem (U.1.inv_mem hz) (U.1.inv_mem he)))
      rw [h4] at h5
      have h6 : c = 1 := by
        have : (c - 1) • v = 0 := by rw [sub_smul, one_smul, h5, sub_self]
        exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hv)
      have h7 : z * hω.siegelMap v w * (z⁻¹ * (hω.siegelMap v w)⁻¹) = 1 :=
        Subtype.ext (LinearEquiv.ext fun x => by rw [h4, h6, one_smul]; rfl)
      rw [← mul_inv_rev, mul_inv_eq_one] at h7
      exact h7
    exact (hω.mem_transvectionImage π).2 ⟨s, rfl⟩

omit hUv in
/-- **Conjugation permutes the images of the groups of transvections.** -/
theorem exists_map_conj_eq_of_normal {G : Type*} [Group G] (π : ω.isometryGroup →* G)
    [π.range.Normal] (hnd : ω.Nondegenerate) (h2 : (2 : K) ≠ 0)
    (hπ : ∀ g ∈ π.ker, ∃ c : K, ∀ x, g.1 x = c • x) (p : ℕ) [Fact p.Prime] [CharP K p] (y : G)
    {u : V} (hu : u ≠ 0) : ∃ g : ω.isometryGroup,
      (hω.transvectionImage π u).map (MulAut.conj y).toMonoidHom =
        (hω.transvectionImage π u).map (MulAut.conj (π g)).toMonoidHom := by
  have : Nontrivial V := ⟨u, 0, hu⟩
  have : Finite V := Module.finite_of_finite K
  have : Finite ω.isometryGroup := Finite.of_injective
    (fun g : ω.isometryGroup => (g.1 : V → V)) fun g h hgh =>
      Subtype.ext (LinearEquiv.ext (congrFun hgh))
  let U : Sylow p ω.isometryGroup := default
  obtain ⟨v, hv, hUv⟩ := exists_forall_apply_eq p U.isPGroup
  obtain ⟨h, rfl⟩ := hω.exists_isometryGroup_apply_eq hnd hv hu
  obtain ⟨g, hg⟩ := U.exists_map_conj_eq π (y * π h)
  have h3 := hω.transvectionImage_eq_inf_centralizer U hUv π hnd h2 hv hπ
  have h4 : ∀ a b : G, ((hω.transvectionImage π v).map (MulAut.conj a).toMonoidHom).map
      (MulAut.conj b).toMonoidHom =
        (hω.transvectionImage π v).map (MulAut.conj (b * a)).toMonoidHom := fun a b => by
    rw [Subgroup.map_map, map_mul]; rfl
  refine ⟨g * h⁻¹, ?_⟩
  rw [← hω.map_conj_transvectionImage, h4, h4, π.map_mul, π.map_inv, inv_mul_cancel_right, h3,
    Subgroup.map_inf_centralizer_mulAut, Subgroup.map_inf_centralizer_mulAut, hg]

end Sylow

end LinearMap.BilinForm.IsAlt
