module

public import MusicConjectures.Chords.BCICellCount
public import MusicConjectures.Chords.BCIChevalleyOrder
public import MusicConjectures.Chords.BCICoxeterCount
public import MusicConjectures.Chords.BCIRootGroupOrders
public import MusicConjectures.Chords.BCITwistedFamily
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.Borel
public import TauCeti.GroupTheory.Perm.Basic
public import TauCeti.LinearAlgebra.RootSystem.LongestElement

/-!
# The orders of the twisted groups

Let `H` be the group of the fixed points of the composite of the automorphism of a symmetry `σ` of
the diagram, whose orbits have no joined nodes, and of the Frobenius map of `q = p ^ k`, with its
Tits system `(B, N)`.

* `natCard_twistedRootGroups_X`: the root group of an orbit of `m` nodes has `q ^ m` elements.
* `twistedWeylHom_smul`: the simple reflection of an orbit `O` maps a weight `x` to
  `x - ∑ j ∈ O, x j α_j`.
* `index_twistedTitsSystem_subgroupB`: the index of `B`, a sum over the Weyl group of `H` that
  `CoxeterSystem.countSum` computes, with the matrix of the sums of the entries of the Cartan matrix
  over the orbits.
* `natCard_twistedTitsSystem_subgroupB_dvd`: the order of `B` divides that of `B` over the field
  with `q ^ o` elements, for `o` the order of `σ`.
* `normalCore_twistedTitsSystem_subgroupB_inf_U`: the largest normal subgroup in `B` meets the
  positive root groups in 1.
* `simplePrimeOnce_twisted_of_countSum`: the statement on the simple group from these orders.

R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, American Mathematical
Society, 2016, §9 and chapter 11.
-/

@[expose] public section

open Multiplicative Function

namespace TauCeti.DynkinType

universe v

variable {t : DynkinType} (ht : t.Valid) {σ : Equiv.Perm (Fin t.rank)} (hσ : σ ∈ t.diagramSymmetry)
  (p k : ℕ) (K : Type v) [Field K] [ExpChar K p] [IsAlgClosed K]
  (horth : ∀ i j, σ.SameCycle i j → i ≠ j → t.cartanMatrix i j = 0) (hq : 1 < p ^ k)

/-! ### The orders of the root groups -/

omit [ExpChar K p] [IsAlgClosed K] in
theorem minimalPeriod_diagramRootPerm_simpleIndex (i : Fin t.rank) :
    minimalPeriod (t.diagramRootPerm ht hσ) (t.simpleIndex ht i) = minimalPeriod σ i := by
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
  have h : (t.diagramRootPerm ht hσ)^[n] (t.simpleIndex ht i) = t.simpleIndex ht (σ^[n] i) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, diagramRootPerm_simpleIndex]
  rw [IsPeriodicPt, IsPeriodicPt, IsFixedPt, IsFixedPt, h, (t.simpleIndex_injective ht).eq_iff]

/-- The order of the root group of an orbit of nodes. -/
theorem natCard_twistedRootGroups_X (s : (twistedTitsSystem ht hσ p k K horth hq).simple) :
    Nat.card ((twistedRootGroups ht hσ p k K horth hq).X s) =
      p ^ (k * {j | σ.SameCycle (twistedNode ht hσ p k K horth hq s) j}.ncard) := by
  have hp1 : p ≠ 1 := by rintro rfl; simp at hq
  have hk : k ≠ 0 := by rintro rfl; simp at hq
  set D := t.scChevalleyDatum ht
  set F := twistedPoints ht hσ p k K
  set i := (twistedFixedPointData ht hσ p k K horth hq).node s
  set α := D.simpleRootOf K i
  set m := minimalPeriod (t.diagramRootPerm ht hσ) α with hm
  have hm' : m = minimalPeriod σ (D.simpleNode K i) :=
    minimalPeriod_diagramRootPerm_simpleIndex ht hσ _
  have hm0 : m ≠ 0 := by
    rw [hm', ← Equiv.Perm.ncard_setOf_sameCycle]
    exact ((Set.ncard_pos).2 ⟨_, Equiv.Perm.SameCycle.refl _ _⟩).ne'
  rw [Equiv.Perm.ncard_setOf_sameCycle, twistedNode, ← hm',
    ← card_frobeniusFixedSubring p K hp1 (mul_ne_zero hk hm0)]
  have hmem := fun g =>
    mem_fixedSubgroup_chevalleyGraphAut_comp_frobenius_inf_subsystemPoints_iff_of_cartan_eq_zero
      ht hσ horth p k (A := K) (α := α) (g := g)
  have hf (a : frobeniusFixedSubring K p (k * m)) :=
    (hmem _).2 ⟨a, mem_frobeniusFixedSubring.1 a.2, rfl⟩
  refine (Nat.card_congr (Equiv.ofBijective (fun a => ⟨⟨⟨_, mem_elementarySubgroup_scChevalleyDatum
    ht K _⟩, Subtype.ext (hf a).1⟩, (mem_iSup_simpleRootGroup_iff ht hσ K _ _).2 (hf a).2⟩)
    ⟨fun a b hab => ?_, fun x => ?_⟩)).symm
  · have hab' := congrArg
        (fun x => ((x.1.1 : D.elementarySubgroup K) : D.points K)) hab
    have := ChevalleyDatum.twistedNorm_rootSubgroupPoints_injective D
      (F := F) (ρ := t.diagramRootPerm ht hσ) (α := α)
      (by
        rintro γ _ ⟨x, hx, rfl⟩
        exact twistedPoints_mem_range ht hσ p k K hx) (t.weightDegree ht) (by
        intro γ hγ
        rw [← weightDegree_root_eq_of_sameCycle ht hσ hγ]
        exact (t.weightDegree_root_pos_iff ht).2 (D.simpleRootOf_mem_posRoots K i)) hab'
    exact Subtype.ext (ofAdd.injective this)
  · obtain ⟨a, ha, h⟩ := (hmem (x.1.1 : D.elementarySubgroup K)).1
      ⟨congrArg Subtype.val x.1.2, (mem_iSup_simpleRootGroup_iff ht hσ K _ _).1 x.2⟩
    exact ⟨⟨a, mem_frobeniusFixedSubring.2 ha⟩, Subtype.ext (Subtype.ext (Subtype.ext h))⟩

/-! ### The action of the simple reflections -/

omit [ExpChar K p] [IsAlgClosed K] in
/-- The elements generated by the reflections of a set of nodes that are not joined. -/
theorem exists_smul_eq_sub_sum {O : Finset (Fin t.rank)}
    (hO : ∀ i ∈ O, ∀ j ∈ O, i ≠ j → t.cartanMatrix i j = 0)
    {a : (t.simplyConnectedRootDatum ht).weylGroup}
    (ha : a ∈ Subgroup.closure (simpleReflection ht '' (O : Set (Fin t.rank)))) :
    ∃ J ⊆ O, ∀ x : Fin t.rank → ℤ, a • x = x - ∑ j ∈ J, x j •
      (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht j) := by
  classical
  have hstep : ∀ l ∈ O, ∀ J ⊆ O, ∃ J' ⊆ O, ∀ x : Fin t.rank → ℤ, simpleReflection ht l •
      (x - ∑ j ∈ J, x j • (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht j)) =
        x - ∑ j ∈ J', x j • (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht j) := by
    intro l hl J hJ
    have h1 (x : Fin t.rank → ℤ) : (∑ j ∈ J, x j •
        (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht j)) l =
          if l ∈ J then 2 * x l else 0 := by
      rw [Finset.sum_apply]
      have : ∀ j ∈ J, (x j • (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht j)) l =
          if j = l then 2 * x l else 0 := by
        intro j hj
        rw [Pi.smul_apply, t.root_simpleIndex ht]
        change x j * t.cartanMatrix j l = _
        split_ifs with h
        · rw [h, t.cartanMatrix_apply_same l, mul_comm]
        · rw [hO j (hJ hj) l hl h, mul_zero]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    by_cases hlJ : l ∈ J
    · refine ⟨J.erase l, (Finset.erase_subset _ _).trans hJ, fun x => ?_⟩
      rw [ofIdx_smul_eq, t.coroot_simpleIndex ht, dotProduct_single, mul_one, Pi.sub_apply, h1,
        ite_eq_left hlJ, ← Finset.add_sum_erase J _ hlJ]
      module
    · refine ⟨insert l J, Finset.insert_subset hl hJ, fun x => ?_⟩
      rw [ofIdx_smul_eq, t.coroot_simpleIndex ht, dotProduct_single, mul_one, Pi.sub_apply, h1,
        ite_eq_right hlJ, Finset.sum_insert hlJ]
      module
  induction ha using Subgroup.closure_induction_left with
  | one => exact ⟨∅, Finset.empty_subset _, fun x => by simp⟩
  | mul_left x hx y _ ih =>
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨J, hJ, h⟩ := ih
    obtain ⟨J', hJ', h'⟩ := hstep l hl J hJ
    exact ⟨J', hJ', fun x => by rw [mul_smul, h, h']⟩
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨J, hJ, h⟩ := ih
    obtain ⟨J', hJ', h'⟩ := hstep l hl J hJ
    exact ⟨J', hJ', fun x => by
      rw [mul_smul, h, simpleReflection, RootPairing.weylGroup.ofIdx_inv_eq, ← h']⟩

/-- The height of the image of a simple root by the inverse of an element of the Weyl group. -/
noncomputable def twistedHeight (w : (twistedTitsSystem ht hσ p k K horth hq).WeylGroup)
    (i : Fin t.rank) : ℤ :=
  (t.simplyConnectedBase ht).height ((t.simplyConnectedRootDatum ht).weylGroupToPerm
    (twistedWeylHom ht hσ p k K horth hq w)⁻¹ (t.simpleIndex ht i))

theorem coe_twistedHeight (w) (i : Fin t.rank) :
    (twistedHeight ht hσ p k K horth hq w i : ℚ) = t.weightDegree ht
      ((twistedWeylHom ht hσ p k K horth hq w)⁻¹ •
        (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i)) := by
  rw [RootPairing.weylGroup_apply_root, weightDegree_root, height_rationalBase]
  rfl

/-- The fixed elements of the Weyl group commute with the symmetry, on the roots. -/
theorem diagramRootPerm_weylGroupToPerm (w) (γ : Fin t.numRoots) :
    t.diagramRootPerm ht hσ ((t.simplyConnectedRootDatum ht).weylGroupToPerm
      (twistedWeylHom ht hσ p k K horth hq w)⁻¹ γ) =
        (t.simplyConnectedRootDatum ht).weylGroupToPerm
          (twistedWeylHom ht hσ p k K horth hq w)⁻¹ (t.diagramRootPerm ht hσ γ) := by
  have h1 : (t.diagramAut ht hσ).weylGroupEquiv (twistedWeylHom ht hσ p k K horth hq w)⁻¹ =
      (twistedWeylHom ht hσ p k K horth hq w)⁻¹ := by
    rw [map_inv, weylGroupEquiv_twistedWeylHom]
  have h2 := RootPairing.Equiv.weylGroupToPerm_weylGroupEquiv (t.diagramAut ht hσ)
    (twistedWeylHom ht hσ p k K horth hq w)⁻¹
  rw [h1, diagramAut_indexEquiv] at h2
  conv_rhs => rw [h2]
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]

theorem twistedHeight_eq_of_sameCycle (w) {i j : Fin t.rank} (h : σ.SameCycle i j) :
    twistedHeight ht hσ p k K horth hq w i = twistedHeight ht hσ p k K horth hq w j := by
  refine h.apply_eq_of_apply_eq (f := twistedHeight ht hσ p k K horth hq w) fun i => ?_
  rw [twistedHeight, twistedHeight,
    ← height_diagramRootPerm ht hσ (RootPairing.weylGroupToPerm _ _ (t.simpleIndex ht i)),
    diagramRootPerm_weylGroupToPerm, diagramRootPerm_simpleIndex]

theorem twistedHeight_pos_iff (w) (i : ((t.scChevalleyDatum ht).elementaryTitsSystem K).simple) :
    0 < twistedHeight ht hσ p k K horth hq w ((t.scChevalleyDatum ht).simpleNode K i) ↔
      ¬ ((t.scChevalleyDatum ht).elementaryTitsSystem K).coxeterSystem.IsLeftDescent
        ((twistedFixedPointData ht hσ p k K horth hq).weylHom w) i := by
  rw [CoxeterSystem.not_isLeftDescent_iff, TitsSystem.coxeterSystem_simple]
  have h := (t.scChevalleyDatum ht).length_lt_length_simple_mul_iff K i
    ((twistedFixedPointData ht hσ p k K horth hq).weylHom w)
  have h1 := ((t.scChevalleyDatum ht).elementaryTitsSystem K).coxeterSystem.length_simple_mul
    ((twistedFixedPointData ht hσ p k K horth hq).weylHom w) i
  rw [TitsSystem.coxeterSystem_simple] at h1
  rw [t.posRoots_rationalRootSystem ht, mem_posRoots] at h
  exact h.symm.trans ⟨fun h => by omega, fun h => by omega⟩

theorem twistedHeight_node_pos_iff (w) (s : (twistedTitsSystem ht hσ p k K horth hq).simple) :
    0 < twistedHeight ht hσ p k K horth hq w (twistedNode ht hσ p k K horth hq s) ↔
      (twistedTitsSystem ht hσ p k K horth hq).coxeterSystem.length w <
        (twistedTitsSystem ht hσ p k K horth hq).coxeterSystem.length (s * w) := by
  constructor
  · intro h
    refine (twistedFixedPointData ht hσ p k K horth hq).length_lt_of_not_isLeftDescent
      fun i hi => ?_
    rw [← twistedHeight_pos_iff, ← twistedHeight_eq_of_sameCycle ht hσ p k K horth hq w
      ((sameCycle_nodePerm_iff ht K).1 hi)]
    exact h
  · intro h
    exact (twistedHeight_pos_iff ht hσ p k K horth hq w _).2
      ((twistedFixedPointData ht hσ p k K horth hq).not_isLeftDescent h
        ((twistedFixedPointData ht hσ p k K horth hq).node_mem_orbit s))

/-- The simple reflections of the fixed points, on the weights. -/
theorem twistedWeylHom_smul {s : (twistedTitsSystem ht hσ p k K horth hq).simple}
    {O : Finset (Fin t.rank)}
    (hO : ∀ j, j ∈ O ↔ σ.SameCycle (twistedNode ht hσ p k K horth hq s) j) (x : Fin t.rank → ℤ) :
    twistedWeylHom ht hσ p k K horth hq s • x = x - ∑ j ∈ O, x j •
      (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht j) := by
  have hO' : {j | σ.SameCycle (twistedNode ht hσ p k K horth hq s) j} = (O : Set (Fin t.rank)) := by
    ext j; exact (hO j).symm
  have h := twistedWeylHom_mem ht hσ p k K horth hq s
  rw [hO'] at h
  have hoO : ∀ i ∈ O, ∀ j ∈ O, i ≠ j → t.cartanMatrix i j = 0 := fun i hi j hj =>
    horth i j (((hO i).1 hi).symm.trans ((hO j).1 hj))
  obtain ⟨J, hJ, hx⟩ := exists_smul_eq_sub_sum ht hoO h
  suffices J = O by rw [hx, this]
  refine hJ.antisymm fun l hl => ?_
  by_contra hlJ
  -- the reflection would fix the simple root of `l`
  obtain ⟨i, rfl⟩ := ((t.scChevalleyDatum ht).simpleNode_bijective K).2 l
  have h1 : twistedWeylHom ht hσ p k K horth hq s •
      (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht
        ((t.scChevalleyDatum ht).simpleNode K i)) =
      (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht
        ((t.scChevalleyDatum ht).simpleNode K i)) := by
    rw [hx, Finset.sum_eq_zero, sub_zero]
    intro j hj
    rw [t.root_simpleIndex ht]
    exact (congrArg (· • _) (hoO _ hl j (hJ hj) fun h => hlJ (h ▸ hj))).trans (zero_smul _ _)
  have hd := (twistedFixedPointData ht hσ p k K horth hq).isLeftDescent_weylHom
    ((sameCycle_nodePerm_iff ht K).2 ((hO _).1 hl))
  refine (twistedHeight_pos_iff ht hσ p k K horth hq s i).1 ?_ hd
  rw [← Int.cast_pos (R := ℚ), coe_twistedHeight, inv_smul_eq_iff.2 h1.symm]
  exact (t.weightDegree_root_pos_iff ht).2 ((t.scChevalleyDatum ht).simpleRootOf_mem_posRoots K i)

theorem twistedHeight_mul {s : (twistedTitsSystem ht hσ p k K horth hq).simple}
    {O : Finset (Fin t.rank)}
    (hO : ∀ j, j ∈ O ↔ σ.SameCycle (twistedNode ht hσ p k K horth hq s) j) (w) (i : Fin t.rank) :
    twistedHeight ht hσ p k K horth hq (s * w) i = twistedHeight ht hσ p k K horth hq w i -
      (∑ j ∈ O, t.cartanMatrix i j) *
        twistedHeight ht hσ p k K horth hq w (twistedNode ht hσ p k K horth hq s) := by
  have hs : (twistedWeylHom ht hσ p k K horth hq s)⁻¹ = twistedWeylHom ht hσ p k K horth hq s := by
    rw [← map_inv, (twistedTitsSystem ht hσ p k K horth hq).inv_simple s.2]
  have h : ∀ j ∈ O, (twistedHeight ht hσ p k K horth hq w j : ℚ) =
      twistedHeight ht hσ p k K horth hq w (twistedNode ht hσ p k K horth hq s) := fun j hj => by
    rw [twistedHeight_eq_of_sameCycle ht hσ p k K horth hq w ((hO j).1 hj)]
  rw [← Int.cast_inj (α := ℚ), Int.cast_sub, Int.cast_mul, Int.cast_sum, Finset.sum_mul,
    coe_twistedHeight, map_mul, mul_inv_rev, hs, mul_smul,
    twistedWeylHom_smul ht hσ p k K horth hq hO, smul_sub, map_sub, ← coe_twistedHeight,
    Finset.smul_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [smul_comm, map_zsmul, ← coe_twistedHeight, h j hj, t.root_simpleIndex ht, zsmul_eq_mul]

/-! ### The order of the group -/

/-- The simple reflections of the fixed points, for nodes `ν i`, one in each orbit `O i` of `σ`. -/
theorem exists_equiv_simple {r : ℕ} {ν : Fin r → Fin t.rank} {O : Fin r → Finset (Fin t.rank)}
    (hO : ∀ i j, j ∈ O i ↔ σ.SameCycle (ν i) j) (hν : ∀ i j, ν j ∈ O i → i = j)
    (hcov : ∀ j, ∃ i, j ∈ O i) :
    ∃ e : Fin r ≃ (twistedTitsSystem ht hσ p k K horth hq).simple,
      ∀ i j, j ∈ O i ↔ σ.SameCycle (twistedNode ht hσ p k K horth hq (e i)) j := by
  choose f hf using fun i => exists_sameCycle_twistedNode ht hσ p k K horth hq (ν i)
  refine ⟨Equiv.ofBijective f ⟨fun i j hij => hν i j ((hO _ _).2
    ((hf i).symm.trans (hij ▸ hf j))), fun s => ?_⟩, fun i j =>
      (hO i j).trans ⟨(hf i).trans, (hf i).symm.trans⟩⟩
  obtain ⟨i, hi⟩ := hcov (twistedNode ht hσ p k K horth hq s)
  exact ⟨i, eq_of_sameCycle_twistedNode ht hσ p k K horth hq ((hf i).trans ((hO _ _).1 hi))⟩

/-- **The index of `B`**, as a sum over the Weyl group of the fixed points. The nodes `ν i` are one
in each orbit `O i` of `σ`. -/
theorem index_twistedTitsSystem_subgroupB {r : ℕ} {ν : Fin r → Fin t.rank}
    {O : Fin r → Finset (Fin t.rank)} (hO : ∀ i j, j ∈ O i ↔ σ.SameCycle (ν i) j)
    (hν : ∀ i j, ν j ∈ O i → i = j) (hcov : ∀ j, ∃ i, j ∈ O i) {m n : ℕ}
    (h : CoxeterSystem.countSum (fun i j => ∑ l ∈ O j, t.cartanMatrix (ν i) l)
      (fun j => p ^ (k * (O j).card)) m [(List.replicate r 1, 1)] 0 = some n) :
    (twistedTitsSystem ht hσ p k K horth hq).subgroupB.index = n := by
  have hfin := finite_fixedSubgroup_twistedEnd ht hσ p k K hq
  set T := twistedTitsSystem ht hσ p k K horth hq
  have : Finite T.WeylGroup := inferInstance
  have := Fintype.ofFinite T.WeylGroup
  obtain ⟨e, hO'⟩ := exists_equiv_simple ht hσ p k K horth hq hO hν hcov
  let v : T.WeylGroup → Fin r → ℤ := fun w i => twistedHeight ht hσ p k K horth hq w (ν i)
  have hv : ∀ w j, v w j = twistedHeight ht hσ p k K horth hq w
      (twistedNode ht hσ p k K horth hq (e j)) := fun w j =>
    (twistedHeight_eq_of_sameCycle ht hσ p k K horth hq w
      ((hO' j _).1 ((hO j _).2 (Equiv.Perm.SameCycle.refl _ _)))).symm
  have h1 := T.coxeterSystem.sum_eq_of_countSum _ _ e (v := v)
    (g := fun w => Nat.card (T.bruhatCell w)) ?_ ?_ ?_ ?_ h
  · rw [← T.card_eq_sum_bruhatCell, T.bruhatCell_one, ← T.subgroupB.index_mul_card] at h1
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
  · intro i
    change (t.simplyConnectedBase ht).height _ = 1
    rw [map_one, inv_one, map_one]
    exact (t.simplyConnectedBase ht).height_one_of_mem_support
      (t.support_rationalBase ht ▸ t.simpleIndex_mem_support (ht := ht) _)
  · intro w j i
    rw [T.coxeterSystem_simple, hv w j]
    exact twistedHeight_mul ht hσ p k K horth hq (hO' j) w (ν i)
  · intro w j
    rw [T.coxeterSystem_simple, hv]
    exact twistedHeight_node_pos_iff ht hσ p k K horth hq w (e j)
  · intro w j hj
    rw [T.coxeterSystem_simple] at hj ⊢
    rw [(twistedRootGroups ht hσ p k K horth hq).card_bruhatCell_simple_mul hj,
      natCard_twistedRootGroups_X, ← Set.ncard_coe_finset]
    congr 4
    ext l
    exact (hO' j l).symm

/-- The order of `B` divides that of `B` over the field with `q ^ o` elements, for `o` the order of
`σ`. -/
theorem natCard_twistedTitsSystem_subgroupB_dvd {o : ℕ} (ho : orderOf σ = o) :
    Nat.card (twistedTitsSystem ht hσ p k K horth hq).subgroupB ∣
      (p ^ (k * o)) ^ (t.numRoots / 2) * (p ^ (k * o) - 1) ^ t.rank := by
  subst ho
  have hp1 : p ≠ 1 := by rintro rfl; simp at hq
  have hk : k ≠ 0 := by rintro rfl; simp at hq
  have hn : k * orderOf σ ≠ 0 := mul_ne_zero hk (orderOf_pos σ).ne'
  have hprime : p.Prime := (expChar_is_prime_or_one K p).resolve_right hp1
  have : Fact p.Prime := ⟨hprime⟩
  have : CharP K p := (expChar_prime_iff K hprime).1 inferInstance
  set D := t.scChevalleyDatum ht
  let L := frobeniusFixedSubfield K p (k * orderOf σ)
  have hL : Nat.card L = p ^ (k * orderOf σ) := card_frobeniusFixedSubfield K p _ hn
  have : Finite L := Nat.finite_of_card_ne_zero (by rw [hL]; exact pow_ne_zero _ hprime.ne_zero)
  have h := D.map_borelSubgroup_eq_inf_fixedSubgroup_frobenius (p := p) (k := k * orderOf σ)
    (f := L.subtype) L.subtype_injective (by
      rw [← toSubring_frobeniusFixedSubfield]
      exact Subring.range_subtype _)
  have h1 : ((twistedTitsSystem ht hσ p k K horth hq).subgroupB).map (twistedVal ht hσ p k K) ≤
      (D.borelSubgroup L).map
        ((D.pointsPresentation L).map (D.pointsPresentation K) L.subtype) := by
    rw [h]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(D.mem_subgroupB_iff K _).1 hx,
      t.fixedSubgroup_chevalleyGraphAut_comp_frobenius_le_fixedSubgroup_frobenius
        ht hσ p k K (pow_orderOf_eq_one σ) (twistedPoints_twistedVal ht hσ p k K x)⟩
  have h2 := (Subgroup.card_dvd_of_le h1).trans (Subgroup.card_map_dvd _ _)
  rw [Subgroup.card_map_of_injective (twistedVal_injective ht hσ p k K)] at h2
  have h3 : (D.elementaryTitsSystem L).subgroupB.map (D.elementarySubgroup L).subtype =
      D.borelSubgroup L := by
    ext x
    exact ⟨fun ⟨y, hy, h⟩ => h ▸ (D.mem_subgroupB_iff L y).1 hy, fun hx =>
      ⟨⟨x, mem_elementarySubgroup_scChevalleyDatum ht L x⟩, (D.mem_subgroupB_iff L _).2 hx, rfl⟩⟩
  rw [← h3, Subgroup.card_map_of_injective (Subgroup.subtype_injective _)] at h2
  exact hL ▸ h2.trans (D.natCard_subgroupB_dvd hL)

/-! ### The normal core of `B` -/

omit [ExpChar K p] [IsAlgClosed K] in
/-- The longest element of the Weyl group is fixed by the symmetries of the diagram. -/
theorem weylGroupEquiv_longestElement [(t.simplyConnectedRootDatum ht).IsReduced] :
    (t.diagramAut ht hσ).weylGroupEquiv
      (longestElement (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht)) =
        longestElement (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht) := by
  refine eq_longestElement_of_inversions_eq_posRoots
    ((inversions_eq_posRoots_iff _ _ _).2 fun γ hγ => ?_)
  have h1 (γ) : t.diagramRootPerm ht hσ γ ∈ posRoots (t.simplyConnectedRootDatum ht)
      (t.simplyConnectedBase ht) ↔ γ ∈ posRoots (t.simplyConnectedRootDatum ht)
        (t.simplyConnectedBase ht) := by
    rw [← t.posRoots_rationalRootSystem ht]
    exact diagramRootPerm_mem_posRoots_iff ht hσ
  rw [RootPairing.Equiv.weylGroupToPerm_weylGroupEquiv, diagramAut_indexEquiv,
    Equiv.permCongr_apply]
  refine (mem_posRoots_or_mem_negRoots _ _ _).resolve_left fun h => ?_
  rw [h1] at h
  have h2 : (t.diagramRootPerm ht hσ).symm γ ∈ posRoots (t.simplyConnectedRootDatum ht)
      (t.simplyConnectedBase ht) := (h1 _).1 (by rwa [Equiv.apply_symm_apply])
  exact (not_mem_posRoots_iff_mem_negRoots _ _ _).2
    (mapsTo_posRoots_negRoots_longestElement _ _ h2) h

/-- The largest normal subgroup in `B` meets `U` in 1. -/
theorem normalCore_twistedTitsSystem_subgroupB_inf_U :
    (twistedTitsSystem ht hσ p k K horth hq).subgroupB.normalCore ⊓
      (twistedRootGroups ht hσ p k K horth hq).U = ⊥ := by
  have := t.isReduced_simplyConnectedRootDatum ht
  set T := twistedTitsSystem ht hσ p k K horth hq
  set D := t.scChevalleyDatum ht
  rw [eq_bot_iff]
  rintro z ⟨hz, hzU⟩
  obtain ⟨v, hv⟩ := exists_twistedWeylHom_eq ht hσ p k K horth hq
    (weylGroupEquiv_longestElement ht hσ)
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective v
  let n₀ : D.weylSubgroup K := ⟨twistedVal ht hσ p k K n, (D.mem_subgroupN_iff K _).1 n.2⟩
  have hn₀ : D.weylProjection K n₀ =
      longestElement (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht) :=
    (ChevalleyDatum.elementaryTitsWeylGroupMulEquiv_mk D K _).symm.trans hv
  have hB : ∀ x ∈ T.subgroupB.normalCore, twistedVal ht hσ p k K x ∈ D.borelSubgroup K :=
    fun x hx => (D.mem_subgroupB_iff K _).1 (Subgroup.normalCore_le T.subgroupB hx)
  have h1 : twistedVal ht hσ p k K z ∈ (D.torusPoints K).range := by
    refine (D.borelSubgroup_inf_map_borelSubgroup_conj_eq_range_torusPoints K n₀
      (hn₀ ▸ inversions_longestElement _ _)).le ⟨hB z hz, _, hB _
        ((Subgroup.normalCore_normal _).conj_mem z hz (n : fixedSubgroup _)⁻¹), ?_⟩
    simp [n₀, MulAut.conj_apply, mul_assoc]
  have h2 : twistedVal ht hσ p k K z ∈ D.positivePoints K ⊓ (D.torusPoints K).range :=
    ⟨(mem_twistedRootGroups_U_iff ht hσ p k K horth hq z).1 hzU, h1⟩
  rw [D.positivePoints_inf_range_torusPoints_eq_bot K, Subgroup.mem_bot] at h2
  exact Subgroup.mem_bot.2 (twistedVal_injective ht hσ p k K (h2.trans (map_one _).symm))

/-! ### The statement -/

open OrbitCover.Squarefree

include horth hq in
/-- **The statement on the simple group of the fixed points from its order.** The order divides
`N = s q' ^ a (q' - 1) ^ l`, where `s` is the index of `B` and `q' = q ^ o`, for `o` the order
of `σ`. The conditions on the primes of `P` are those of
`TitsSystem.RootGroups.simplePrimeOnce_of_index`. -/
theorem simplePrimeOnce_twisted_of_countSum {K : Type} [Field K] [ExpChar K p] [IsAlgClosed K]
    [Fact p.Prime] (hsl : t.IsSimplyLaced) {r : ℕ} (hr : 1 < r) {ν : Fin r → Fin t.rank}
    {O : Fin r → Finset (Fin t.rank)} (hO : ∀ i j, j ∈ O i ↔ σ.SameCycle (ν i) j)
    (hν : ∀ i j, ν j ∈ O i → i = j) (hcov : ∀ j, ∃ i, j ∈ O i) {m s N o : ℕ} (hs0 : s ≠ 0)
    (hs : CoxeterSystem.countSum (fun i j => ∑ l ∈ O j, t.cartanMatrix (ν i) l)
      (fun j => p ^ (k * (O j).card)) m [(List.replicate r 1, 1)] 0 = some s)
    (ho : orderOf σ = o)
    (hN : s * ((p ^ (k * o)) ^ (t.numRoots / 2) * (p ^ (k * o) - 1) ^ t.rank) = N) {P l : List ℕ}
    (hP : ∀ r' ∈ P, r'.Prime ∧ r' ∣ s ∧ r < r' ∧ (∀ j, p ^ (k * (O j).card) < r') ∧ ¬ r' ^ 2 ∣ N)
    (hl : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ N → q ∈ P ∨ q ∈ l) {n : ℕ} (hn : AlmostSquarefree n)
    (H : s ∣ Nat.card (FixedPointCandidate (twistedPoints ht hσ p k K)) →
      ∀ i ∈ (almostSquarefreeList l).filter fun i => i ≠ 1 ∧ ∀ r ∈ P, r ≤ (i - 1).gcd N,
        i = n → SimplePrimeOnce (FixedPointCandidate (twistedPoints ht hσ p k K)) i) :
    SimplePrimeOnce (FixedPointCandidate (twistedPoints ht hσ p k K)) n := by
  have hG : t ≠ G2 := by rintro rfl; simp at hsl
  have hk : k ≠ 0 := by rintro rfl; simp at hq
  have hfin := finite_fixedSubgroup_twistedEnd ht hσ p k K hq
  have hindex := index_twistedTitsSystem_subgroupB ht hσ p k K horth hq hO hν hcov hs
  set T := twistedTitsSystem ht hσ p k K horth hq
  obtain ⟨e, he⟩ := exists_equiv_simple ht hσ p k K horth hq hO hν hcov
  let R : T.RootGroups p (p ^ k) := twistedRootGroups ht hσ p k K horth hq
  have : Finite T.simple := Finite.of_equiv _ e
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 hr
  have : Nontrivial T.simple := e.symm.nontrivial
  let ψ : (t.scChevalleyDatum ht).elementarySubgroup K ≃* (t.scChevalleyDatum ht).points K :=
    (MulEquiv.subgroupCongr (eq_top_iff.2 fun g _ =>
      mem_elementarySubgroup_scChevalleyDatum ht K g)).trans Subgroup.topEquiv
  let E : FixedPointCandidate (twistedEnd ht hσ p k K) ≃*
    FixedPointCandidate (twistedPoints ht hσ p k K) :=
      FixedPointCandidate.congr ψ (MonoidHom.ext fun _ => rfl)
  have hq' : 1 < p ^ (k * o) := Nat.one_lt_pow
    (mul_ne_zero hk (ho ▸ (orderOf_pos σ).ne')) (Fact.out : p.Prime).one_lt
  refine SimplePrimeOnce.congr (R.simplePrimeOnce_derivedCentralQuotient hq
    ((twistedFixedPointData ht hσ p k K horth hq).isIrreducible_fixedPoints
      ((t.scChevalleyDatum ht).isIrreducible_elementaryTitsSystem K))
    (not_dvd_relIndex_twistedRootGroups_U ht hσ p k K horth hq)
    (twistedRootGroups_V_le_commutator ht hσ p k K horth hq hsl hG)
    (fun _ hx _ hy => mul_comm_of_mem_twisted ht hσ p k K horth hq hx hy)
    (normalCore_twistedTitsSystem_subgroupB_inf_U ht hσ p k K horth hq) (N := N)
    hindex.symm.dvd ?_ ?_ (P := P) (fun r' hr' => ?_) hl hn fun h i hi hin => ?_) E
  · rw [← hN]
    exact mul_ne_zero hs0 (mul_ne_zero (pow_ne_zero _ (by omega)) (pow_ne_zero _ (by omega)))
  · rw [← T.subgroupB.index_mul_card, hindex, ← hN]
    exact mul_dvd_mul_left s (natCard_twistedTitsSystem_subgroupB_dvd ht hσ p k K horth hq ho)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hP r' hr'
    refine ⟨h1, h2, by rwa [← Nat.card_congr e, Nat.card_fin], fun i => ?_, h5⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    refine lt_of_eq_of_lt ?_ (h4 j)
    rw [← Set.ncard_coe_finset]
    refine (natCard_twistedRootGroups_X ht hσ p k K horth hq (e j)).trans ?_
    congr 4
    ext l
    exact (he j l).symm
  · exact (H (Nat.card_congr E.toEquiv ▸ h) i hi hin).congr E.symm

end TauCeti.DynkinType
