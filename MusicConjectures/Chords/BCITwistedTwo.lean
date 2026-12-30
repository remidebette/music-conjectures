module

public import MusicConjectures.Chords.BCIChevalleyTwo
public import MusicConjectures.Chords.BCITwistedFamily
public import MusicConjectures.Chords.BCITwistedOrder

/-!
# The groups `²D_r(2)`, `r > 4`, and `²E₆(2)`

`BCIIndexFour.lean` asks for some properties of a group with a Tits system and root groups. The
groups of the fixed points of the composite of a symmetry `σ` of order 2 of the diagram and of the
Frobenius map of `q = 2` have them, if each orbit of nodes has another one that it is not joined to:

* `cartanMatrix_eq_zero_of_commute`, `commute_twistedRootGroups_X`: if two simple reflections of the
  fixed points commute, the nodes of their orbits are not joined, and their root groups commute;
* `conj_mem_or_exists_twisted`: a normal subgroup of `U` which contains the commutators of `U` with
  its commutator subgroup contains the root groups of the positive roots which are neither simple
  nor the sum of two simple roots;
* the root group of an orbit has 2 or 4 elements, and 4 if `σ` moves a node of the orbit.

So `simplePrimeOnce_twisted_of_card_eq_two` gives the statement `SimplePrimeOnce`. In `²D₄` the
middle node is joined to all the others, and the argument does not apply.

R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, American Mathematical
Society, 2016, chapter 11; R. W. Carter, *Simple Groups of Lie Type*, Wiley, 1972, §§13.4-13.6.
-/

@[expose] public section

open Multiplicative
open scoped commutatorElement

/-- The prime powers equal to 2. -/
theorem Nat.Prime.eq_two_and_eq_one_of_pow_eq_two {p k : ℕ} (hp : p.Prime) (h : p ^ k = 2) :
    p = 2 ∧ k = 1 := by
  have hk : k ≠ 0 := by rintro rfl; simp at h
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (h ▸ dvd_pow_self p hk)
  exact ⟨rfl, Nat.pow_right_injective le_rfl (h.trans (pow_one 2).symm)⟩

namespace TauCeti.DynkinType

universe v

variable {t : DynkinType} (ht : t.Valid) {σ : Equiv.Perm (Fin t.rank)} (hσ : σ ∈ t.diagramSymmetry)
  (p k : ℕ) (K : Type v) [Field K]

/-- The coordinates in a layer of an element of the product of some root groups of this layer. -/
theorem ChevalleyDatum.layerCoord_of_mem_subsystemPoints {t : DynkinType} {ht : t.Valid}
    {D : ChevalleyDatum t ht} {K : Type v} [Field K] (hG : t ≠ G2) {h : ℤ} (hh : 1 ≤ h)
    {S : Set (Fin t.numRoots)} (hS : ∀ γ ∈ S, h ≤ (t.simplyConnectedBase ht).height γ)
    {g : D.points K} (hg : g ∈ D.subsystemPoints S K) :
    g ∈ D.layer K h ∧ ∀ γ ∉ S, layerCoord hG hh g γ = 0 := by
  let H : Subgroup (D.points K) :=
    { carrier := {g | g ∈ D.layer K h ∧ ∀ γ ∉ S, layerCoord hG hh g γ = 0}
      one_mem' := ⟨one_mem _, fun γ _ => by rw [layerCoord_one]; rfl⟩
      mul_mem' := fun hx hy => ⟨mul_mem hx.1 hy.1, fun γ hγ => by
        rw [layerCoord_mul hG hh hx.1 hy.1, Pi.add_apply, hx.2 γ hγ, hy.2 γ hγ, add_zero]⟩
      inv_mem' := fun hx => ⟨inv_mem hx.1, fun γ hγ => by
        rw [layerCoord_inv hG hh hx.1, Pi.neg_apply, hx.2 γ hγ, neg_zero]⟩ }
  have h1 : D.subsystemPoints S K ≤ H := by
    refine D.subsystemPoints_le_iff.2 fun γ hγ u => ⟨rootSubgroupPoints_mem_layer (hS γ hγ) _,
      fun δ hδ => ?_⟩
    classical
    have h2 := layerCoord_rootSubgroupPoints (D := D) (K := K) hG hh (hS γ hγ) (toAdd u)
    rw [ofAdd_toAdd] at h2
    rw [h2]
    split_ifs
    · exact Pi.single_eq_of_ne (by rintro rfl; exact hδ hγ) _
    · rfl
  exact h1 hg

theorem root_diagramRootPerm_eq_add {α β γ : Fin t.numRoots}
    (h : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β) (n : ℕ) :
    (t.simplyConnectedRootDatum ht).root ((t.diagramRootPerm ht hσ ^ n) γ) =
      (t.simplyConnectedRootDatum ht).root ((t.diagramRootPerm ht hσ ^ n) α) +
        (t.simplyConnectedRootDatum ht).root ((t.diagramRootPerm ht hσ ^ n) β) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have h1 : ∀ δ, (t.simplyConnectedRootDatum ht).root (t.diagramRootPerm ht hσ δ) =
        (t.diagramAut ht hσ).toHom.weightMap ((t.simplyConnectedRootDatum ht).root δ) := fun δ => by
      rw [← diagramAut_indexEquiv]
      exact (RootPairing.Hom.root_weightMap_apply _ _ δ _).symm
    simp only [pow_succ', Equiv.Perm.mul_apply, h1, ih, map_add]

theorem root_simpleRootOf_add_notMem_range {i j}
    (h : t.cartanMatrix ((t.scChevalleyDatum ht).simpleNode K i)
      ((t.scChevalleyDatum ht).simpleNode K j) = 0) (hs : t.IsSimplyLaced) :
    (t.simplyConnectedRootDatum ht).root ((t.scChevalleyDatum ht).simpleRootOf K i) +
      (t.simplyConnectedRootDatum ht).root ((t.scChevalleyDatum ht).simpleRootOf K j) ∉
        Set.range (t.simplyConnectedRootDatum ht).root := by
  rintro ⟨γ, hγ⟩
  have h1 := pairing_eq_neg_one_of_root_eq_add hs hγ
  rw [← t.pairing_simpleIndex ht] at h
  exact absurd (h.symm.trans h1) (by norm_num)

variable [ExpChar K p] [IsAlgClosed K]
  (horth : ∀ i j, σ.SameCycle i j → i ≠ j → t.cartanMatrix i j = 0) (hq : 1 < p ^ k)

/-- The simple reflections of the fixed points commute if the nodes of their orbits are not
joined. -/
theorem commute_twistedTitsSystem {i j : (twistedTitsSystem ht hσ p k K horth hq).simple}
    (h : ∀ c d, σ.SameCycle (twistedNode ht hσ p k K horth hq i) c →
      σ.SameCycle (twistedNode ht hσ p k K horth hq j) d →
        t.cartanMatrix c d = 0 ∧ t.cartanMatrix d c = 0) :
    (i : (twistedTitsSystem ht hσ p k K horth hq).WeylGroup) * j = j * i := by
  apply (twistedFixedPointData ht hσ p k K horth hq).weylHom_injective
  rw [map_mul, map_mul]
  refine (((t.scChevalleyDatum ht).elementaryTitsSystem K).coxeterSystem
    |>.commute_of_mem_parabolic_of_forall_commute (fun a ha b hb => ?_)
    ((twistedFixedPointData ht hσ p k K horth hq).weylHom_mem i)
    ((twistedFixedPointData ht hσ p k K horth hq).weylHom_mem j)).eq
  rw [TitsSystem.coxeterSystem_simple, TitsSystem.coxeterSystem_simple]
  apply ((t.scChevalleyDatum ht).elementaryTitsWeylGroupMulEquiv K).injective
  rw [map_mul, map_mul, ← ChevalleyDatum.simpleReflection_simpleNode,
    ← ChevalleyDatum.simpleReflection_simpleNode]
  obtain ⟨h1, h2⟩ := h _ _ ((sameCycle_nodePerm_iff ht K).1 ha) ((sameCycle_nodePerm_iff ht K).1 hb)
  rw [← t.pairing_simpleIndex ht] at h1 h2
  exact RootPairing.weylGroup.commute_ofIdx_of_isOrthogonal _ ⟨h1, h2⟩

/-- If two simple reflections of the fixed points commute, the nodes of their orbits are not
joined. -/
theorem cartanMatrix_eq_zero_of_commute {i j : (twistedTitsSystem ht hσ p k K horth hq).simple}
    (hij : i ≠ j) (h : (i : (twistedTitsSystem ht hσ p k K horth hq).WeylGroup) * j = j * i)
    {c d : Fin t.rank} (hc : σ.SameCycle (twistedNode ht hσ p k K horth hq i) c)
    (hd : σ.SameCycle (twistedNode ht hσ p k K horth hq j) d) : t.cartanMatrix c d = 0 := by
  classical
  let O (s : (twistedTitsSystem ht hσ p k K horth hq).simple) : Finset (Fin t.rank) :=
    Finset.univ.filter fun l => σ.SameCycle (twistedNode ht hσ p k K horth hq s) l
  have hO : ∀ s l, l ∈ O s ↔ σ.SameCycle (twistedNode ht hσ p k K horth hq s) l := by simp [O]
  have hdisj : ∀ {s s'}, s ≠ s' → ∀ {l l'}, l ∈ O s → l' ∈ O s' → l ≠ l' := by
    rintro s s' hne l _ hl hl' rfl
    exact hne (eq_of_sameCycle_twistedNode ht hσ p k K horth hq
      (((hO s l).1 hl).trans ((hO s' l).1 hl').symm))
  have hnode : ∀ s, twistedNode ht hσ p k K horth hq s ∈ O s := fun s =>
    (hO s _).2 (Equiv.Perm.SameCycle.refl _ _)
  have hc' := (hO i c).2 hc
  -- the heights of the images of a simple root
  let _ : One (twistedTitsSystem ht hσ p k K horth hq).WeylGroup := inferInstance
  have h1 : ∀ l, twistedHeight ht hσ p k K horth hq 1 l = 1 := fun l => by
    rw [twistedHeight, map_one, inv_one, map_one, Equiv.Perm.one_apply]
    refine (t.simplyConnectedBase ht).height_one_of_mem_support ?_
    rw [← t.support_rationalBase ht]
    exact simpleIndex_mem_support l
  have h2 : ∀ (s : (twistedTitsSystem ht hσ p k K horth hq).simple) l,
      twistedHeight ht hσ p k K horth hq s l = 1 - ∑ m ∈ O s, t.cartanMatrix l m := fun s l => by
    have := twistedHeight_mul ht hσ p k K horth hq (hO s) 1 l
    rwa [mul_one, h1, h1, mul_one] at this
  have hsum : ∀ s, ∀ l ∈ O s, ∑ m ∈ O s, t.cartanMatrix l m = 2 := fun s l hl => by
    rw [Finset.sum_eq_single l (fun m hm hne => horth l m
      (((hO s l).1 hl).symm.trans ((hO s m).1 hm)) hne.symm) (fun h => absurd hl h)]
    exact t.cartanMatrix_apply_same l
  have h3 := twistedHeight_mul ht hσ p k K horth hq (hO i) (j : TitsSystem.WeylGroup _) c
  have h4 := twistedHeight_mul ht hσ p k K horth hq (hO j) (i : TitsSystem.WeylGroup _) c
  rw [h, h4, hsum i c hc', twistedHeight_eq_of_sameCycle ht hσ p k K horth hq _ hc, h2 i c,
    hsum i c hc', h2 j c, h2 i _] at h3
  have hle : ∀ {s s'}, s ≠ s' → ∀ l ∈ O s, ∀ m ∈ O s', t.cartanMatrix l m ≤ 0 :=
    fun hne l hl m hm => t.cartanMatrix_apply_le_zero_of_ne (hdisj hne hl hm)
  have h5 : ∑ m ∈ O i, t.cartanMatrix (twistedNode ht hσ p k K horth hq j) m ≤ 0 :=
    Finset.sum_nonpos fun m hm => hle hij.symm _ (hnode j) m hm
  have h6 : ∑ m ∈ O j, t.cartanMatrix c m = 0 := by
    have : (∑ m ∈ O j, t.cartanMatrix c m) *
        (2 - ∑ m ∈ O i, t.cartanMatrix (twistedNode ht hσ p k K horth hq j) m) = 0 := by
      linear_combination -h3
    exact (mul_eq_zero.1 this).resolve_right (by omega)
  exact (Finset.sum_eq_zero_iff_of_nonpos fun m hm => hle hij c hc' m hm).1 h6 d ((hO j d).2 hd)

/-- Two root groups of the fixed points commute if their reflections do. -/
theorem commute_twistedRootGroups_X (hs : t.IsSimplyLaced)
    {i j : (twistedTitsSystem ht hσ p k K horth hq).simple}
    (hij : i ≠ j) (h : (i : (twistedTitsSystem ht hσ p k K horth hq).WeylGroup) * j = j * i) :
    ∀ x ∈ (twistedRootGroups ht hσ p k K horth hq).X i,
      ∀ y ∈ (twistedRootGroups ht hσ p k K horth hq).X j, x * y = y * x := by
  intro x hx y hy
  refine Subtype.ext ?_
  have h1 : ⨆ a ∈ (twistedFixedPointData ht hσ p k K horth hq).orbit i,
      (scRootGroups ht K).X a ≤ Subgroup.centralizer
        (⨆ b ∈ (twistedFixedPointData ht hσ p k K horth hq).orbit j,
          (scRootGroups ht K).X b : Subgroup _) := by
    refine iSup₂_le fun a ha => Subgroup.le_centralizer_iff.1 (iSup₂_le fun b hb => ?_)
    intro z hz
    rw [Subgroup.mem_centralizer_iff]
    rintro z' ⟨u, hu⟩
    obtain ⟨u', hu'⟩ := hz
    refine Subtype.ext ?_
    have h0 := cartanMatrix_eq_zero_of_commute ht hσ p k K horth hq hij h
      ((sameCycle_nodePerm_iff ht K).1 ha) ((sameCycle_nodePerm_iff ht K).1 hb)
    have hpos := fun s => ChevalleyDatum.mem_posRoots_iff_height_pos.1
      ((t.scChevalleyDatum ht).simpleRootOf_mem_posRoots K s)
    have := (t.scChevalleyDatum ht).commute_rootSubgroup
      (root_simpleRootOf_add_notMem_range ht K h0 hs)
      (ChevalleyDatum.add_ne_zero_of_height_pos (hpos a) (hpos b)) K u.toAdd u'.toAdd
    rw [Subgroup.coe_mul, Subgroup.coe_mul]
    refine Eq.trans (congrArg₂ _ hu.symm hu'.symm) (Eq.trans this.eq (congrArg₂ _ hu' hu))
  exact (Subgroup.mem_centralizer_iff.1 (h1 hx) _ hy).symm

theorem diagramRootPerm_pow_weylGroupToPerm (w) (m : ℕ) (δ : Fin t.numRoots) :
    (t.simplyConnectedRootDatum ht).weylGroupToPerm (twistedWeylHom ht hσ p k K horth hq w)⁻¹
      ((t.diagramRootPerm ht hσ ^ m) δ) = (t.diagramRootPerm ht hσ ^ m)
        ((t.simplyConnectedRootDatum ht).weylGroupToPerm
          (twistedWeylHom ht hσ p k K horth hq w)⁻¹ δ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih,
      diagramRootPerm_weylGroupToPerm]

/-- The conjugates of the root group of an orbit are in the root groups of an orbit of roots. -/
theorem twistedVal_inv_mul_mul_mem (n : (twistedTitsSystem ht hσ p k K horth hq).subgroupN)
    {i : (twistedTitsSystem ht hσ p k K horth hq).simple}
    {x : fixedSubgroup (twistedEnd ht hσ p k K)}
    (hx : x ∈ (twistedRootGroups ht hσ p k K horth hq).X i) :
    twistedVal ht hσ p k K ((n : fixedSubgroup (twistedEnd ht hσ p k K))⁻¹ * x * n) ∈
      (t.scChevalleyDatum ht).subsystemPoints {δ | (t.diagramRootPerm ht hσ).SameCycle
        ((t.simplyConnectedRootDatum ht).weylGroupToPerm (twistedWeylHom ht hσ p k K horth hq
          (n : (twistedTitsSystem ht hσ p k K horth hq).WeylGroup))⁻¹
            (t.simpleIndex ht (twistedNode ht hσ p k K horth hq i))) δ} K := by
  set S := {δ | (t.diagramRootPerm ht hσ).SameCycle
        ((t.simplyConnectedRootDatum ht).weylGroupToPerm (twistedWeylHom ht hσ p k K horth hq
          (n : (twistedTitsSystem ht hσ p k K horth hq).WeylGroup))⁻¹
            (t.simpleIndex ht (twistedNode ht hσ p k K horth hq i))) δ} with hS
  have h1 := (mem_iSup_simpleRootGroup_iff ht hσ K _ _).1 hx
  have hle : (t.scChevalleyDatum ht).subsystemPoints
      {γ | (t.diagramRootPerm ht hσ).SameCycle ((t.scChevalleyDatum ht).simpleRootOf K
        ((twistedFixedPointData ht hσ p k K horth hq).node i)) γ} K ≤
      ((t.scChevalleyDatum ht).subsystemPoints S K).comap
        (MulAut.conj (twistedVal ht hσ p k K n)⁻¹).toMonoidHom := by
    refine (t.scChevalleyDatum ht).subsystemPoints_le_iff.2 fun γ hγ u => ?_
    obtain ⟨v, hv⟩ := (t.scChevalleyDatum ht).inv_mul_mul_mem_range K
      (TitsSystem.FixedPointData.fixedToN _ _ n) (γ := γ)
      (x := ⟨_, mem_elementarySubgroup_scChevalleyDatum ht K _⟩) ⟨u, rfl⟩
    have h2 : (t.simplyConnectedRootDatum ht).weylGroupToPerm (twistedWeylHom ht hσ p k K horth hq
        (n : (twistedTitsSystem ht hσ p k K horth hq).WeylGroup))⁻¹ γ ∈ S := by
      obtain ⟨m, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hγ
      rw [diagramRootPerm_pow_weylGroupToPerm]
      exact (Equiv.Perm.SameCycle.refl _ _).pow_right
    have h3 := (t.scChevalleyDatum ht).rootSubgroupPoints_mem_subsystemPoints K h2 v
    have h4 := hv ▸ h3
    rw [Subgroup.mem_comap]
    change (twistedVal ht hσ p k K n)⁻¹ * _ * ((twistedVal ht hσ p k K n)⁻¹)⁻¹ ∈ _
    rw [inv_inv]
    exact h4
  have h2 := hle h1
  simpa [mul_assoc] using h2

/-- A root of height 1 is in the orbit of a node. -/
theorem exists_sameCycle_of_height_eq_one {β : Fin t.numRoots}
    (h : (t.simplyConnectedBase ht).height β = 1) :
    ∃ s, (t.diagramRootPerm ht hσ).SameCycle ((t.scChevalleyDatum ht).simpleRootOf K
      ((twistedFixedPointData ht hσ p k K horth hq).node s)) β := by
  rw [(t.simplyConnectedBase ht).height_eq_one_iff, ← t.support_rationalBase ht] at h
  obtain ⟨i, rfl⟩ := (t.scChevalleyDatum ht).exists_simpleRootOf_eq K h
  obtain ⟨s, hs⟩ := (twistedFixedPointData ht hσ p k K horth hq).exists_mem_orbit i
  exact ⟨s, (sameCycle_simpleRootOf_iff ht hσ K).2 ⟨i, hs, rfl⟩⟩

/-- The fixed elements of the orbit of a simple root are in the root group. -/
theorem exists_mem_X_twistedVal_eq_orbitProd {s : (twistedTitsSystem ht hσ p k K horth hq).simple}
    {α : Fin t.numRoots} (hα : (t.diagramRootPerm ht hσ).SameCycle
      ((t.scChevalleyDatum ht).simpleRootOf K
        ((twistedFixedPointData ht hσ p k K horth hq).node s)) α)
    {f : Fin t.numRoots → K} (hf : twistedCoord ht hσ p k K f = f) :
    ∃ x ∈ (twistedRootGroups ht hσ p k K horth hq).X s,
      twistedVal ht hσ p k K x = orbitProd ht hσ K α f := by
  have hpos : 0 < (t.simplyConnectedBase ht).height α := by
    rw [← hα.apply_eq_of_apply_eq (f := (t.simplyConnectedBase ht).height)
      (height_diagramRootPerm ht hσ)]
    exact ChevalleyDatum.mem_posRoots_iff_height_pos.1
      ((t.scChevalleyDatum ht).simpleRootOf_mem_posRoots K _)
  obtain ⟨x, hx⟩ := exists_twistedVal_eq ht hσ p k K (twistedPoints_orbitProd horth hpos hf)
  refine ⟨x, (mem_iSup_simpleRootGroup_iff ht hσ K _ _).2 ?_, hx⟩
  change twistedVal ht hσ p k K x ∈ _
  rw [hx]
  refine Subgroup.list_prod_mem _ fun y hy => ?_
  obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hy
  exact (t.scChevalleyDatum ht).rootSubgroupPoints_mem_subsystemPoints K
    (hα.trans (mem_orbitFinset.1 (Finset.mem_toList.1 hγ))) _

/-- Let `C` be a normal subgroup of `U` which contains the commutators of the elements of `U` with
those of its commutator subgroup. The conjugate by `w⁻¹` of the root group of `s_i`, if it is in `U`
and not a simple root group, is in `C`, unless `w⁻¹ s_i w` is in the group generated by `s_a` and
`s_b`, where `C` contains neither `X a` nor `X b`. -/
theorem conj_mem_or_exists_twisted (hs : t.IsSimplyLaced) (hG : t ≠ G2)
    {C : Subgroup (fixedSubgroup (twistedEnd ht hσ p k K))}
    (hC : ∀ b ∈ (twistedRootGroups ht hσ p k K horth hq).U, ∀ x ∈ C, b * x * b⁻¹ ∈ C)
    (hC' : ∀ x ∈ ⁅(twistedRootGroups ht hσ p k K horth hq).U,
      (twistedRootGroups ht hσ p k K horth hq).U⁆,
        ∀ c ∈ (twistedRootGroups ht hσ p k K horth hq).U, ⁅x, c⁆ ∈ C)
    (n : (twistedTitsSystem ht hσ p k K horth hq).subgroupN)
    (i : (twistedTitsSystem ht hσ p k K horth hq).simple)
    (hl : (twistedTitsSystem ht hσ p k K horth hq).coxeterSystem.length
        (n : (twistedTitsSystem ht hσ p k K horth hq).WeylGroup) <
      (twistedTitsSystem ht hσ p k K horth hq).coxeterSystem.length
        (i * (n : (twistedTitsSystem ht hσ p k K horth hq).WeylGroup)))
    (hn : (n : (twistedTitsSystem ht hσ p k K horth hq).WeylGroup)⁻¹ * i * n ∉
      (twistedTitsSystem ht hσ p k K horth hq).simple) :
    (∀ x ∈ (twistedRootGroups ht hσ p k K horth hq).X i,
        (n : fixedSubgroup (twistedEnd ht hσ p k K))⁻¹ * x * n ∈ C) ∨
      ∃ a b, ¬ (twistedRootGroups ht hσ p k K horth hq).X a ≤ C ∧
        ¬ (twistedRootGroups ht hσ p k K horth hq).X b ≤ C ∧
        (n : (twistedTitsSystem ht hσ p k K horth hq).WeylGroup)⁻¹ * i * n ∈
          (twistedTitsSystem ht hσ p k K horth hq).coxeterSystem.parabolic {a, b} := by
  let P := twistedFixedPointData ht hσ p k K horth hq
  let R := twistedRootGroups ht hσ p k K horth hq
  let D := t.scChevalleyDatum ht
  have hinj := twistedVal_injective ht hσ p k K
  have hXU : ∀ s, R.X s ≤ R.U := fun s => R.part_univ ▸ R.X_le_part (Set.mem_univ s)
  set γ := (t.simplyConnectedRootDatum ht).weylGroupToPerm (twistedWeylHom ht hσ p k K horth hq
    (n : (twistedTitsSystem ht hσ p k K horth hq).WeylGroup))⁻¹
      (t.simpleIndex ht (twistedNode ht hσ p k K horth hq i)) with hγ
  have hpos : 0 < (t.simplyConnectedBase ht).height γ :=
    (twistedHeight_node_pos_iff ht hσ p k K horth hq _ i).2 hl
  have hne : (t.simplyConnectedBase ht).height γ ≠ 1 := by
    intro h
    rw [(t.simplyConnectedBase ht).height_eq_one_iff, ← t.support_rationalBase ht] at h
    obtain ⟨j, hj⟩ := D.exists_simpleRootOf_eq K h
    refine P.inv_mul_mul_notMem hn (P.node_mem_orbit i) ?_
    have h1 : RootPairing.weylGroup.ofIdx _ γ = D.elementaryTitsWeylGroupMulEquiv K
        ((P.weylHom n)⁻¹ * P.node i * P.weylHom n) :=
      D.ofIdx_weylGroupToPerm_inv K (P.node i) (P.weylHom n)
    rw [← hj, D.ofIdx_simpleRootOf] at h1
    rw [← (D.elementaryTitsWeylGroupMulEquiv K).injective h1]
    exact j.2
  have hheight : ∀ δ, (t.diagramRootPerm ht hσ).SameCycle γ δ →
      (t.simplyConnectedBase ht).height δ = (t.simplyConnectedBase ht).height γ := fun δ h =>
    (h.apply_eq_of_apply_eq (f := (t.simplyConnectedBase ht).height)
      (height_diagramRootPerm ht hσ)).symm
  -- the fixed points of the third layer are in `C`
  have h3 : ∀ g ∈ D.layer K (2 + 1), twistedPoints ht hσ p k K g = g →
      g ∈ C.map (twistedVal ht hσ p k K) := fun g hg hF => by
    refine mem_of_mem_layer_succ horth hq hs hG (by norm_num : (1 : ℤ) ≤ 2)
      (fun a ha w hw => ?_) hg hF
    obtain ⟨α, β, f, g, -, hα, hβ, hf, hg, rfl⟩ := hw
    obtain ⟨h1, h2, h3⟩ := commutatorElement_orbitProd horth hG (by omega : 1 ≤ a) hα hβ hf hg
    refine ⟨_, ?_, h1, h2, h3⟩
    obtain ⟨x, hx⟩ := exists_twistedVal_eq ht hσ p k K
      (twistedPoints_orbitProd horth (α := α) (by omega) hf)
    obtain ⟨y, hy⟩ := exists_twistedVal_eq ht hσ p k K
      (twistedPoints_orbitProd horth (α := β) (by omega) hg)
    rw [← hx, ← hy, ← map_commutatorElement]
    refine Subgroup.mem_map_of_mem _ (hC' x ?_ y ?_)
    · refine twistedRootGroups_V_le_commutator ht hσ p k K horth hq hs hG
        ((mem_twistedRootGroups_V_iff ht hσ p k K horth hq x).2 ?_)
      rw [hx]
      exact ChevalleyDatum.layer_mono (by omega) (orbitProd_mem_layer α f)
    · refine (mem_twistedRootGroups_U_iff ht hσ p k K horth hq y).2 ?_
      rw [hy, ← ChevalleyDatum.layer_one]
      exact ChevalleyDatum.layer_mono hβ.ge (orbitProd_mem_layer β g)
  by_cases h2 : 3 ≤ (t.simplyConnectedBase ht).height γ
  · refine .inl fun x hx => (Subgroup.mem_map_iff_mem hinj).1 (h3 _ ?_
      (twistedPoints_twistedVal ht hσ p k K _))
    exact (ChevalleyDatum.layerCoord_of_mem_subsystemPoints hG (by norm_num)
      (fun δ hδ => (hheight δ hδ).symm ▸ h2)
      (twistedVal_inv_mul_mul_mem ht hσ p k K horth hq n hx)).1
  -- the root is a sum of two simple roots
  obtain ⟨α, β, hα, hβ, hsum⟩ := exists_height_root_eq_add (ht := ht) (γ := γ) (by omega)
  replace hα : (t.simplyConnectedBase ht).height α = 1 := by omega
  obtain ⟨a, ha⟩ := exists_sameCycle_of_height_eq_one ht hσ p k K horth hq hα
  obtain ⟨b, hb⟩ := exists_sameCycle_of_height_eq_one ht hσ p k K horth hq hβ
  have key : (∀ x ∈ R.X a, ∀ y ∈ R.X b, ⁅x, y⁆ ∈ C) → ∀ x ∈ R.X i,
      (n : fixedSubgroup (twistedEnd ht hσ p k K))⁻¹ * x * n ∈ C := by
    intro h x hx
    have hF := twistedPoints_twistedVal ht hσ p k K
      ((n : fixedSubgroup (twistedEnd ht hσ p k K))⁻¹ * x * n)
    obtain ⟨h4, h5⟩ := ChevalleyDatum.layerCoord_of_mem_subsystemPoints hG
      (by norm_num : (1 : ℤ) ≤ 1 + 1) (fun δ hδ => by rw [hheight δ hδ]; omega)
      (twistedVal_inv_mul_mul_mem ht hσ p k K horth hq n hx)
    refine (Subgroup.mem_map_iff_mem hinj).1 (mem_of_layerCoord_mem_closure hG (by norm_num)
      (S := bracketSet ht hσ p k K (fun α' β' => (t.diagramRootPerm ht hσ).SameCycle α α' ∧
        (t.diagramRootPerm ht hσ).SameCycle β β') 1) ?_ h3 h4 hF ?_)
    · rintro w ⟨α', β', f, g, ⟨hαα', hββ'⟩, hα', hβ', hf, hg, rfl⟩
      obtain ⟨h1, h2, h3⟩ := commutatorElement_orbitProd horth hG le_rfl hα' hβ' hf hg
      refine ⟨_, ?_, h1, h2, h3⟩
      obtain ⟨x, hxa, hx⟩ := exists_mem_X_twistedVal_eq_orbitProd ht hσ p k K horth hq
        (ha.trans hαα') hf
      obtain ⟨y, hyb, hy⟩ := exists_mem_X_twistedVal_eq_orbitProd ht hσ p k K horth hq
        (hb.trans hββ') hg
      rw [← hx, ← hy, ← map_commutatorElement]
      exact Subgroup.mem_map_of_mem _ (h x hxa y hyb)
    · refine mem_closure_bracketSet horth hq hs hG le_rfl ?_ fun δ hδ => ?_
      · rw [← layerCoord_twistedPoints (hσ := hσ) (p := p) (k := k) hG _ h4, hF]
      · obtain ⟨m, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (not_imp_comm.1 (h5 δ) hδ)
        have hm : ∀ ε, (t.diagramRootPerm ht hσ).SameCycle ε ((t.diagramRootPerm ht hσ ^ m) ε) :=
          fun ε => (Equiv.Perm.SameCycle.refl _ _).pow_right
        have hm' : ∀ ε, (t.simplyConnectedBase ht).height ((t.diagramRootPerm ht hσ ^ m) ε) =
            (t.simplyConnectedBase ht).height ε := fun ε =>
          ((hm ε).apply_eq_of_apply_eq (f := (t.simplyConnectedBase ht).height)
            (height_diagramRootPerm ht hσ)).symm
        exact ⟨_, _, ⟨hm α, hm β⟩, (hm' α).trans hα, (hm' β).trans hβ,
          root_diagramRootPerm_eq_add ht hσ hsum m⟩
  by_cases haC : R.X a ≤ C
  · refine .inl (key fun x hx y hy => ?_)
    rw [commutatorElement_def, mul_assoc, mul_assoc]
    refine mul_mem (haC hx) ?_
    rw [← mul_assoc]
    exact hC y (hXU b hy) _ (inv_mem (haC hx))
  by_cases hbC : R.X b ≤ C
  · refine .inl (key fun x hx y hy => ?_)
    rw [commutatorElement_def]
    exact mul_mem (hC x (hXU a hx) _ (hbC hy)) (inv_mem (hbC hy))
  refine .inr ⟨a, b, haC, hbC, P.mem_parabolic_of_weylHom_mem ?_⟩
  -- the conjugates of the simple reflections of the orbit of `i`
  have hle : ((t.scChevalleyDatum ht).elementaryTitsSystem K).coxeterSystem.parabolic (P.orbit i) ≤
      (((t.scChevalleyDatum ht).elementaryTitsSystem K).coxeterSystem.parabolic
        (⋃ s ∈ ({a, b} : Set (twistedTitsSystem ht hσ p k K horth hq).simple), P.orbit s)).comap
          (MulAut.conj (P.weylHom n)⁻¹).toMonoidHom := by
    rw [CoxeterSystem.parabolic_le_iff]
    intro j hj
    obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq
      ((sameCycle_simpleRootOf_iff ht hσ K).2 ⟨j, hj, rfl⟩)
    have h4 := root_diagramRootPerm_eq_add ht hσ hsum m
    have h5 : (t.diagramRootPerm ht hσ ^ m) γ = (t.simplyConnectedRootDatum ht).weylGroupToPerm
        (D.elementaryTitsWeylGroupMulEquiv K (P.weylHom n))⁻¹ (D.simpleRootOf K j) := by
      rw [← hm]
      exact (diagramRootPerm_pow_weylGroupToPerm ht hσ p k K horth hq _ m _).symm
    obtain ⟨a', ha', ea⟩ := (sameCycle_simpleRootOf_iff ht hσ K).1
      (ha.trans ((Equiv.Perm.SameCycle.refl _ _).pow_right (n := m)))
    obtain ⟨b', hb', eb⟩ := (sameCycle_simpleRootOf_iff ht hσ K).1
      (hb.trans ((Equiv.Perm.SameCycle.refl _ _).pow_right (n := m)))
    rw [h5, ← ea, ← eb] at h4
    have := D.conj_simple_mem_parabolic K hs (J := ⋃ s ∈
      ({a, b} : Set (twistedTitsSystem ht hσ p k K horth hq).simple), P.orbit s)
      (Set.mem_biUnion (by simp) ha') (Set.mem_biUnion (by simp) hb') _ h4
    rw [TitsSystem.coxeterSystem_simple]
    simpa using this
  have := hle (P.weylHom_mem i)
  simpa using this

open OrbitCover.Squarefree

/-- **The statement on the simple group of the fixed points over the field with two elements**, for
a symmetry `σ` of order 2 of the diagram of a simply laced type which is not `A`, if the orbits of
`σ` have no joined nodes, there are at least three of them, and for each node `i` there is a node
`j` such that `i` is joined neither to `j` nor to `σ j`. -/
theorem simplePrimeOnce_twisted_of_card_eq_two {K : Type} [Field K] [ExpChar K p] [IsAlgClosed K]
    [Fact p.Prime] (h2 : p ^ k = 2) (hs : t.IsSimplyLaced) (hA : ∀ n, t ≠ A n)
    (h3 : ∃ a b c : (twistedTitsSystem ht hσ p k K horth hq).simple, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (ho : orderOf σ = 2)
    (h0 : ∀ i, ∃ j, t.cartanMatrix i j = 0 ∧ t.cartanMatrix i (σ j) = 0) {n : ℕ}
    (hn : AlmostSquarefree n) :
    SimplePrimeOnce (FixedPointCandidate (twistedPoints ht hσ p k K)) n := by
  obtain ⟨rfl, rfl⟩ := (Fact.out : p.Prime).eq_two_and_eq_one_of_pow_eq_two h2
  have hG : t ≠ G2 := by rintro rfl; simp at hs
  have hσ2 : ∀ i, σ (σ i) = i := fun i => by
    have := pow_orderOf_eq_one σ
    rw [ho, sq] at this
    exact Equiv.Perm.congr_fun this i
  have hσ1 : ∃ i, σ i ≠ i := by
    by_contra! h
    rw [show σ = 1 from Equiv.ext h, orderOf_one] at ho
    norm_num at ho
  have hfin := finite_fixedSubgroup_twistedEnd ht hσ 2 1 K hq
  let S := twistedTitsSystem ht hσ 2 1 K horth hq
  let R : S.RootGroups 2 2 := twistedRootGroups ht hσ 2 1 K horth hq
  have hr : 1 < t.rank := by
    obtain ⟨i, hi⟩ := hσ1
    have : Nontrivial (Fin t.rank) := ⟨σ i, i, hi⟩
    exact Fin.nontrivial_iff_two_le.1 this
  have hsymm : ∀ i j, t.cartanMatrix i j = 0 → t.cartanMatrix j i = 0 := fun i j h => by
    rw [← t.pairing_simpleIndex ht] at h ⊢
    exact (t.pairing_simplyConnectedRootDatum_comm ht hs _ _).trans h
  -- the orbits have one or two nodes
  have horbit : ∀ i j, σ.SameCycle i j ↔ j = i ∨ j = σ i := by
    intro i j
    constructor
    · intro h
      obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
      induction m with
      | zero => exact .inl rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih ((Equiv.Perm.SameCycle.refl _ _).pow_right) with h | h <;> rw [h]
        exacts [.inr rfl, .inl (hσ2 i)]
    · rintro (rfl | rfl)
      exacts [Equiv.Perm.SameCycle.refl _ _,
        Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)]
  have hncard : ∀ i, (σ i = i → {j | σ.SameCycle i j}.ncard = 1) ∧
      (σ i ≠ i → {j | σ.SameCycle i j}.ncard = 2) := fun i => by
    have h : {j | σ.SameCycle i j} = {i, σ i} := Set.ext fun j => horbit i j
    rw [h]
    exact ⟨fun h => by rw [h, Set.pair_eq_singleton, Set.ncard_singleton],
      fun h => Set.ncard_pair h.symm⟩
  have hcard := fun i => natCard_twistedRootGroups_X ht hσ 2 1 K horth hq i
  have hstar : ∀ j : S.simple, ∃ l, l ≠ j ∧ (l : S.WeylGroup) * j = j * l := by
    intro j
    obtain ⟨l, hl1, hl2⟩ := h0 (twistedNode ht hσ 2 1 K horth hq j)
    obtain ⟨s, hs'⟩ := exists_sameCycle_twistedNode ht hσ 2 1 K horth hq l
    have h : ∀ c d, σ.SameCycle (twistedNode ht hσ 2 1 K horth hq s) c →
        σ.SameCycle (twistedNode ht hσ 2 1 K horth hq j) d → t.cartanMatrix d c = 0 := by
      intro c d hc hd
      have hinv := mem_diagramSymmetry_iff.1 hσ
      rcases (horbit _ _).1 hd with rfl | rfl <;>
        rcases (horbit _ _).1 (hs'.symm.trans hc) with rfl | rfl
      · exact hl1
      · exact hl2
      · rw [← hσ2 c, hinv]; exact hl2
      · rw [hinv]; exact hl1
    refine ⟨s, ?_, commute_twistedTitsSystem ht hσ 2 1 K horth hq fun c d hc hd =>
      ⟨hsymm _ _ (h c d hc hd), h c d hc hd⟩⟩
    rintro rfl
    have := h _ _ (Equiv.Perm.SameCycle.refl _ _) (Equiv.Perm.SameCycle.refl _ _)
    rw [t.cartanMatrix_apply_same] at this
    norm_num at this
  have : Nontrivial S.simple := by
    obtain ⟨a, b, _, h, _⟩ := h3
    exact ⟨a, b, h⟩
  obtain ⟨_, _⟩ := isPerfect_and_nontrivial_commutator_twisted ht hσ 2 1 K horth hq hs hG
  have h : SimplePrimeOnce (FixedPointCandidate (twistedEnd ht hσ 2 1 K)) n := by
    refine simplePrimeOnce_of_forall_equalOrbits (QuotientGroup.mk' _)
      (QuotientGroup.mk'_surjective _) fun hX hor => ?_
    refine TitsSystem.RootGroups.exists_stabilizer_commutator_eq_top_of_two (R := R)
      ((twistedFixedPointData ht hσ 2 1 K horth hq).isIrreducible_fixedPoints
        ((t.scChevalleyDatum ht).isIrreducible_elementaryTitsSystem K)) h3 ?_
      (exists_length_twisted ht hσ 2 1 K horth hq hs hA hr) hstar
      (not_dvd_relIndex_twistedRootGroups_U ht hσ 2 1 K horth hq) (fun i => ?_)
      (twistedRootGroups_V_le_commutator ht hσ 2 1 K horth hq hs hG)
      (fun _ hx _ hy => mul_comm_of_mem_twisted ht hσ 2 1 K horth hq hx hy)
      (fun i j => commute_twistedRootGroups_X ht hσ 2 1 K horth hq hs)
      (fun C h1 h2 n i => conj_mem_or_exists_twisted ht hσ 2 1 K horth hq hs hG h1 h2 n i)
      (hX.symm ▸ hn.1) hor
    · obtain ⟨i, hi⟩ := hσ1
      obtain ⟨s, hs'⟩ := exists_sameCycle_twistedNode ht hσ 2 1 K horth hq i
      refine ⟨s, ((hcard s).trans ?_).ge⟩
      rw [(hncard _).2]
      · norm_num
      · intro h
        exact hi (hs'.eq_of_left h ▸ h)
    · by_cases hi : σ (twistedNode ht hσ 2 1 K horth hq i) = twistedNode ht hσ 2 1 K horth hq i
      · exact .inl ((hcard i).trans (by rw [(hncard _).1 hi]; norm_num))
      · exact .inr ((hcard i).trans (by rw [(hncard _).2 hi]; norm_num))
  let ψ : (t.scChevalleyDatum ht).elementarySubgroup K ≃* (t.scChevalleyDatum ht).points K :=
    (MulEquiv.subgroupCongr (eq_top_iff.2 fun g _ =>
      mem_elementarySubgroup_scChevalleyDatum ht K g)).trans Subgroup.topEquiv
  exact SimplePrimeOnce.congr h (FixedPointCandidate.congr ψ (MonoidHom.ext fun _ => rfl))

end TauCeti.DynkinType
