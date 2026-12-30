module

public import MusicConjectures.Chords.BCIReeF4FixedPoints

/-!
# The root groups of `²F₄(q)`

The Tits system of the fixed points of the Steinberg endomorphism of `F₄` (`reeFixedPointData`) has
root groups with at least `q = 2^(2m+1)` elements (`reeRootGroups`): for the two orbits of simple
roots, the fixed points of the groups of the roots 0, 3 and of the roots 1, 2, 5, 7, and for the
group `V`, those of the group of the 18 other positive roots (`reeV`).

R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, American Mathematical
Society, 2016, §11; R. W. Carter, *Simple Groups of Lie Type*, Wiley, 1972, Chapters 13-14.
-/

@[expose] public section

open Multiplicative

namespace TauCeti.F4ShortRoot

open DynkinType TitsSystem.FixedPointData

variable (K : Type) [Field K] [Algebra (ZMod 2) K] [IsAlgClosed K] [CharP K 2] (m : ℕ)

/-! ### The groups of the roots of some orbits -/

/-- The root groups of `F₄`, without orders. -/
noncomputable def rootGroupsF4 : (titsF4 K).RootGroups 0 0 :=
  chevalleyDatum.rootGroupsOf K (fun _ => ⟨1, by simp⟩) (Nat.zero_le _)

/-- The group of the 18 roots, in the Tits system. -/
noncomputable def groupV : Subgroup (chevalleyDatum.elementarySubgroup K) :=
  (partPoints K reeV).subgroupOf (chevalleyDatum.elementarySubgroup K)

/-- The simple reflections of the fixed points. -/
abbrev ReeSimple : Type := (TitsSystem.fixedPoints (reeFixedPointData K m)).simple

variable {K m} in
/-- The product of `V` and of the groups of some orbits is the group of a list of roots. -/
theorem mem_foldedPart_iff {C : Set (ReeSimple K m)} {l : List (Fin 48)}
    (h : ∀ k, k ∈ l ↔ k ∈ reeV ∨ ∃ s ∈ C, k ∈ block (orbitRoot K m s))
    (g : chevalleyDatum.elementarySubgroup K) :
    g ∈ (reeFixedPointData K m).foldedPart (rootGroupsF4 K) (groupV K) C ↔
      (g : chevalleyDatum.points K) ∈ partPoints K l := by
  constructor
  · intro hg
    refine (FoldedRootGroups.foldedPart_le_iff (R := rootGroupsF4 K) (V := groupV K)
      (K := (partPoints K l).comap (chevalleyDatum.elementarySubgroup K).subtype)).2
        ⟨fun g hg => partPoints_mono (fun k hk => (h k).2 (.inl hk)) hg, fun s hs g hg => ?_⟩ hg
    exact partPoints_mono (fun k hk => (h k).2 (.inr ⟨s, hs, hk⟩))
      ((mem_iSup_orbit_iff K m s g).1 hg)
  · intro hg
    have hle : partPoints K l ≤ ((reeFixedPointData K m).foldedPart (rootGroupsF4 K) (groupV K)
        C).map (chevalleyDatum.elementarySubgroup K).subtype := by
      refine partPoints_le_iff.2 fun k hk u => ?_
      refine ⟨⟨x k u, chevalleyDatum.mem_elementarySubgroup_of_isAlgClosed K _⟩, ?_, rfl⟩
      rcases (h k).1 hk with hk | ⟨s, hs, hk⟩
      · exact FoldedRootGroups.le_foldedPart _ (x_mem_partPoints hk u)
      · exact FoldedRootGroups.iSup_le_foldedPart hs
          ((mem_iSup_orbit_iff K m s _).2 (x_mem_partPoints hk u))
    exact (Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)).1 (hle hg)

/-- The positive roots out of the group of the orbit of the simple root `r`. -/
def coblock (r : Fin 48) : List (Fin 48) := (if r = 0 ∨ r = 3 then block 1 else block 0) ++ reeV

theorem isChain_block_append : ∀ r : Fin 48, (r : ℕ) < 4 → isChain (block r ++ coblock r) := by
  decide +kernel

theorem mem_block_of_lt : ∀ r k : Fin 48, (r : ℕ) < 4 → (k : ℕ) < 24 → k ∉ block r →
    k ∈ coblock r := by
  decide +kernel

theorem mem_coblock : ∀ r k : Fin 48, (r : ℕ) < 4 → k ∈ coblock r →
    (k : ℕ) < 24 ∧ (k ∈ reeV ∨ k ∈ block (if r = 0 ∨ r = 3 then 1 else 0)) := by
  decide +kernel

/-- Two simple roots of different orbits have disjoint groups. -/
theorem mem_block_iff : ∀ r r' k : Fin 48, (r : ℕ) < 4 → (r' : ℕ) < 4 → k ∈ block r →
    k ∈ block r' → r' = r ∨ r' = rho r := by
  decide +kernel

theorem mem_block_of_eq : ∀ r r' k : Fin 48, (r : ℕ) < 4 → (r' = r ∨ r' = rho r) →
    (k ∈ block r' ↔ k ∈ block r) := by
  decide +kernel

theorem notMem_reeV : ∀ r k : Fin 48, (r : ℕ) < 4 → k ∈ block r → k ∉ reeV := by
  decide +kernel

variable {K m} in
theorem exists_orbitRoot (r : Fin 48) (hr : (r : ℕ) < 4) :
    ∃ s : ReeSimple K m, ∀ k, k ∈ block (orbitRoot K m s) ↔ k ∈ block r := by
  obtain ⟨i, rfl⟩ := exists_nodeRoot_eq K hr
  obtain ⟨s, hs⟩ := (reeFixedPointData K m).exists_mem_orbit i
  exact ⟨s, fun k => (mem_block_of_eq _ _ k (orbitRoot_lt K m s) ((mem_orbit_iff K m).1 hs)).symm⟩

variable {K m} in
theorem mem_coblock_iff (s : ReeSimple K m) (k : Fin 48) : k ∈ coblock (orbitRoot K m s) ↔
    k ∈ reeV ∨ ∃ s' ∈ ({s}ᶜ : Set (ReeSimple K m)), k ∈ block (orbitRoot K m s') := by
  have hs := orbitRoot_lt K m s
  constructor
  · intro hk
    refine (mem_coblock _ k hs hk).2.imp_right fun h => ?_
    obtain ⟨s', hs'⟩ := exists_orbitRoot (K := K) (m := m)
      (if orbitRoot K m s = 0 ∨ orbitRoot K m s = 3 then 1 else 0) (by split_ifs <;> decide)
    refine ⟨s', ?_, (hs' k).2 h⟩
    rintro rfl
    have h1 := (hs' k).2 h
    have hd : ∀ r k : Fin 48, (r : ℕ) < 4 → k ∈ block r →
        k ∉ block (if r = 0 ∨ r = 3 then 1 else 0) := by decide +kernel
    exact hd _ k hs h1 h
  · intro h
    refine mem_block_of_lt _ k hs ?_ fun hk => ?_
    · rcases h with h | ⟨s', -, h⟩
      · exact (by decide +kernel : ∀ k ∈ reeV, (k : ℕ) < 24) k h
      · exact (by decide +kernel : ∀ r k : Fin 48, (r : ℕ) < 4 → k ∈ block r → (k : ℕ) < 24)
          _ k (orbitRoot_lt K m s') h
    · rcases h with h | ⟨s', hs', h⟩
      · exact notMem_reeV _ k hs hk h
      · refine hs' ((reeFixedPointData K m).eq_of_mem_orbit (s := s')
          (i := (reeFixedPointData K m).node s') ((reeFixedPointData K m).node_mem_orbit s') ?_)
        exact (mem_orbit_iff K m).2 (mem_block_iff _ _ k hs (orbitRoot_lt K m s') hk h)

/-! ### The action of the Borel subgroup and of the Weyl group -/

variable {K} in
omit [Algebra (ZMod 2) K] [IsAlgClosed K] in
/-- The Borel subgroup normalises the group of a list that the positive root groups normalise. -/
theorem borel_conj_mem {l : List (Fin 48)} (hl : ∀ j ∈ l, (j : ℕ) < 24)
    (h : ∀ i : Fin 48, (i : ℕ) < 24 → combIn i l l) {b g : chevalleyDatum.points K}
    (hb : b ∈ chevalleyDatum.borelSubgroup K) (hg : g ∈ partPoints K l) :
    b * g * b⁻¹ ∈ partPoints K l := by
  obtain ⟨u, hu, s, rfl⟩ := (chevalleyDatum.mem_borelSubgroup_iff K).1 hb
  have h1 := (Subgroup.mem_normalizer_iff.1
    (chevalleyDatum.range_torusPoints_le_normalizer_subsystemPoints _ K ⟨s, rfl⟩) g).1 hg
  have h2 : chevalleyDatum.positivePoints K ≤
      Subgroup.normalizer (partPoints K l : Set (chevalleyDatum.points K)) := by
    rw [ChevalleyDatum.positivePoints_def, ChevalleyDatum.subsystemPoints_le_iff]
    intro γ hγ u
    rw [mem_posRoots, isPos_rationalBase_F4_iff] at hγ
    exact x_mem_normalizer hγ hl (h γ hγ) u.toAdd
  have h3 := (Subgroup.mem_normalizer_iff.1 (h2 hu) _).1 h1
  convert h3 using 1
  group

/-- The action of the Weyl group of the Tits system on the 48 roots. -/
noncomputable def weylPerm : (titsF4 K).WeylGroup →* Equiv.Perm (Fin 48) :=
  ((F4.simplyConnectedRootDatum valid_F4).weylGroupToPerm).comp
    (chevalleyDatum.elementaryTitsWeylGroupMulEquiv K).toMonoidHom

omit [Algebra (ZMod 2) K] [IsAlgClosed K] [CharP K 2] in
theorem weylPerm_simple (i : (titsF4 K).simple) (γ : Fin 48) :
    weylPerm K i γ = f4ReflectionIndex (nodeRoot K i) γ := by
  have h : weylPerm K i γ = (F4.simplyConnectedRootDatum valid_F4).weylGroupToPerm
      (RootPairing.weylGroup.ofIdx (F4.simplyConnectedRootDatum valid_F4)
        (chevalleyDatum.simpleRootOf K i)) γ := by
    rw [ChevalleyDatum.ofIdx_simpleRootOf]; rfl
  rw [h]
  erw [RootPairing.weylGroupToPerm_ofIdx_apply]
  exact reflectionPerm_eq _ _

omit [Algebra (ZMod 2) K] [IsAlgClosed K] [CharP K 2] in
/-- The reflections of an orbit permute the roots out of its group. -/
theorem weylPerm_mem_coblock {i : (titsF4 K).simple} {w : (titsF4 K).WeylGroup}
    (hw : w ∈ (titsF4 K).coxeterSystem.parabolic {j | (reePerm K).SameCycle i j}) {γ : Fin 48}
    (hγ : γ ∈ coblock (nodeRoot K i)) : weylPerm K w γ ∈ coblock (nodeRoot K i) := by
  have hstep : ∀ j, (reePerm K).SameCycle i j → ∀ γ : Fin 48, γ ∈ coblock (nodeRoot K i) →
      weylPerm K j γ ∈ coblock (nodeRoot K i) := by
    intro j hj γ hγ
    rw [weylPerm_simple]
    have hd : ∀ r γ : Fin 48, (r : ℕ) < 4 → γ ∈ coblock r → f4ReflectionIndex r γ ∈ coblock r ∧
        f4ReflectionIndex (rho r) γ ∈ coblock r := by decide +kernel
    rcases (sameCycle_reePerm_iff K).1 hj with h | h <;> rw [h]
    · exact (hd _ γ (nodeRoot_lt K i) hγ).1
    · exact (hd _ γ (nodeRoot_lt K i) hγ).2
  rw [← TitsSystem.closure_image_eq_parabolic] at hw
  induction hw using Subgroup.closure_induction_left generalizing γ with
  | one => rwa [map_one, Equiv.Perm.one_apply]
  | mul_left x hx y _ ih =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [map_mul, Equiv.Perm.mul_apply]
    exact hstep j hj _ (ih hγ)
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [TitsSystem.inv_simple _ j.2, map_mul, Equiv.Perm.mul_apply]
    exact hstep j hj _ (ih hγ)

omit [Algebra (ZMod 2) K] [IsAlgClosed K] [CharP K 2] in
/-- The Weyl group acts on the roots by linear maps. -/
theorem weylPerm_eq_add (w : (titsF4 K).WeylGroup) {i j k : Fin 48} (hi : (i : ℕ) < 24)
    (hj : (j : ℕ) < 24) (h : rootCode k = rootCode i + rootCode j) :
    rootCode (weylPerm K w k) = rootCode (weylPerm K w i) + rootCode (weylPerm K w j) := by
  apply rootCode_of_root_eq_add
  have h1 (γ : Fin 48) := (F4.simplyConnectedRootDatum valid_F4).weylGroup_apply_root
    (chevalleyDatum.elementaryTitsWeylGroupMulEquiv K w) (γ : Fin F4.numRoots)
  refine (h1 k).symm.trans (Eq.trans ?_ (congrArg₂ (· + ·) (h1 i) (h1 j)))
  rw [root_eq_add hi hj h]
  exact smul_add _ _ _

/-- The Weyl group of the fixed points commutes with the permutation `rho` of the roots. -/
theorem weylPerm_weylHom_rho (w : (TitsSystem.fixedPoints (reeFixedPointData K m)).WeylGroup)
    (γ : Fin 48) : weylPerm K ((reeFixedPointData K m).weylHom w) (rho γ) =
      rho (weylPerm K ((reeFixedPointData K m).weylHom w) γ) := by
  obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective ((reeFixedPointData K m).weylHom w)
  have h := ChevalleyDatum.weylGroupToPerm_weylProjection_map (isBased_reeEnd K m)
    ⟨((n : chevalleyDatum.elementarySubgroup K) : chevalleyDatum.points K),
      chevalleyDatum.coe_mem_weylSubgroup_of_mem_elementaryTitsSystem_subgroupN K n⟩ γ
  have h1 := (reeFixedPointData K m).weylEnd_weylHom w
  rw [← hn] at h1 ⊢
  have h2 : weylPerm K (QuotientGroup.mk (⟨ChevalleyDatum.elementaryEnd (reeEnd K m) n,
      (reeFixedPointData K m).map_mem_N n n.2⟩ : (titsF4 K).subgroupN)) (rho γ) =
        rho (weylPerm K (n : (titsF4 K).WeylGroup) γ) := by
    change (F4.simplyConnectedRootDatum valid_F4).weylGroupToPerm
      (chevalleyDatum.elementaryTitsWeylGroupMulEquiv K _) _ =
        rho ((F4.simplyConnectedRootDatum valid_F4).weylGroupToPerm
          (chevalleyDatum.elementaryTitsWeylGroupMulEquiv K _) _)
    rw [ChevalleyDatum.elementaryTitsWeylGroupMulEquiv_mk,
      ChevalleyDatum.elementaryTitsWeylGroupMulEquiv_mk]
    rw [← rootPerm_reeEnd (K := K) (m := m) γ]
    exact h.trans (rootPerm_reeEnd _)
  rw [← h2]
  exact congrArg (fun v => weylPerm K v (rho γ)) (h1.symm.trans (TitsSystem.weylMap_mk _ _ _ _ _ n))

/-- `w⁻¹` does not send a simple root of an orbit to a positive root of the groups of the orbits
that is not simple: `7 = 2 + 5`, but the difference of the roots `r` and `rho r` is not a root. -/
theorem weylPerm_ne (w : (TitsSystem.fixedPoints (reeFixedPointData K m)).WeylGroup) {r γ : Fin 48}
    (hr : (r : ℕ) < 4) (h : weylPerm K ((reeFixedPointData K m).weylHom w) γ = r) :
    γ ≠ 5 ∧ γ ≠ 7 := by
  have h1 := weylPerm_weylHom_rho K m w γ
  rw [h] at h1
  have hadd := weylPerm_eq_add K ((reeFixedPointData K m).weylHom w) (i := 2) (j := 5) (k := 7)
    (by decide) (by decide) (by decide)
  have hd : ∀ r k : Fin 48, (r : ℕ) < 4 → rootCode (rho r) ≠ rootCode k + rootCode r ∧
      rootCode r ≠ rootCode k + rootCode (rho r) := by decide +kernel
  constructor
  · rintro rfl
    rw [h, show (7 : Fin 48) = rho 5 by decide, h1] at hadd
    exact (hd r _ hr).1 hadd
  · rintro rfl
    rw [h, show (5 : Fin 48) = rho 7 by decide, h1] at hadd
    exact (hd r _ hr).2 hadd

/-! ### The root groups of the fixed points -/

omit [Algebra (ZMod 2) K] [IsAlgClosed K] [CharP K 2] in
theorem mem_rootGroupsF4_U_iff (g : chevalleyDatum.elementarySubgroup K) :
    g ∈ (rootGroupsF4 K).U ↔ (g : chevalleyDatum.points K) ∈ partPoints K reeU := by
  refine (chevalleyDatum.mem_U_iff K g).trans ?_
  have : chevalleyDatum.positivePoints K = partPoints K reeU := by
    rw [ChevalleyDatum.positivePoints_def, partPoints]
    congr 1
    ext γ
    rw [mem_posRoots, isPos_rationalBase_F4_iff]
    exact (by decide +kernel : ∀ γ : Fin 48, (γ : ℕ) < 24 ↔ γ ∈ reeU) γ
  rw [this]

/-- The fixed points in the product of the positive root groups are a finite 2-group. -/
theorem finite_isPGroup_fixedPart : Finite (fixedPart K m reeU) ∧
    IsPGroup 2 (fixedPart K m reeU) := by
  have h := chevalleyDatum.finite_isPGroup_positivePoints_inf_frobenius 2 K (by norm_num)
    (n := 2 * m + 1) (by omega)
  have hle : fixedPart K m reeU ≤ chevalleyDatum.positivePoints K ⊓
      fixedSubgroup (chevalleyDatum.frobenius 2 (2 * m + 1) K) := by
    rintro g ⟨hg, hF⟩
    refine ⟨(chevalleyDatum.mem_U_iff K ⟨g, chevalleyDatum.mem_elementarySubgroup_of_isAlgClosed
      K g⟩).1 ((mem_rootGroupsF4_U_iff K _).2 hg), ?_⟩
    have hF : reeEnd K m g = g := hF
    exact (reeEnd_reeEnd g).symm.trans ((congrArg _ hF).trans hF)
  exact ⟨have := h.1; Finite.of_injective _ (Subgroup.inclusion_injective hle), h.2.to_le hle⟩

theorem foldedRootGroups : (reeFixedPointData K m).FoldedRootGroups (rootGroupsF4 K) (groupV K) 2
    (reeOrder m) where
  map_V {g} hg := reeEnd_mem_partPoints (l := reeV) (by decide +kernel) hg
  map_X {i g} hg := by
    obtain ⟨u, hu⟩ := hg
    refine ⟨ofAdd (u.toAdd ^ (2 ^ m * reeExp (nodeRoot K i))), ?_⟩
    have h := reeEnd_x K m (nodeRoot K i) u.toAdd
    rw [← nodeRoot_reePerm] at h
    exact h.symm.trans (congrArg (reeEnd K m) hu)
  eq_one {g} hg hN :=
    chevalleyDatum.eq_one_of_mem_subgroupN K ((chevalleyDatum.mem_U_iff K g).1 hg) hN
  eq_U := by
    ext g
    rw [mem_foldedPart_iff (l := reeU), mem_rootGroupsF4_U_iff]
    intro k
    constructor
    · intro hk
      rcases (by decide +kernel : ∀ k ∈ reeU, k ∈ reeV ∨ k ∈ block 0 ∨ k ∈ block 1) k hk with
        h | h | h
      · exact .inl h
      · obtain ⟨s, hs⟩ := exists_orbitRoot (K := K) (m := m) 0 (by decide)
        exact .inr ⟨s, trivial, (hs k).2 h⟩
      · obtain ⟨s, hs⟩ := exists_orbitRoot (K := K) (m := m) 1 (by decide)
        exact .inr ⟨s, trivial, (hs k).2 h⟩
    · rintro (h | ⟨s, -, h⟩)
      · exact List.mem_append_right _ h
      · exact (by decide +kernel : ∀ r k : Fin 48, (r : ℕ) < 4 → k ∈ block r → k ∈ reeU) _ k
          (orbitRoot_lt K m s) h
  conj_mem_V {b g} hb hg := borel_conj_mem (l := reeV) (by decide +kernel) (by decide +kernel)
    ((chevalleyDatum.mem_subgroupB_iff K b).1 hb) hg
  conj_mem_X {b g s} hb hg := by
    have h := mem_foldedPart_iff (K := K) (m := m) (C := {s})
      (l := block (orbitRoot K m s) ++ reeV) (fun k => by simp [or_comm]) (b * g * b⁻¹)
    simp only [foldedPart, Set.mem_singleton_iff, iSup_iSup_eq_left] at h
    refine h.2 (borel_conj_mem ?_ ?_ ((chevalleyDatum.mem_subgroupB_iff K b).1 hb)
      (partPoints_mono (List.subset_append_left _ _) ((mem_iSup_orbit_iff K m s g).1 hg)))
    · exact (by decide +kernel : ∀ r : Fin 48, (r : ℕ) < 4 → ∀ j ∈ block r ++ reeV, (j : ℕ) < 24) _
        (orbitRoot_lt K m s)
    · exact (by decide +kernel : ∀ r : Fin 48, (r : ℕ) < 4 → ∀ i : Fin 48, (i : ℕ) < 24 →
        combIn i (block r ++ reeV) (block r ++ reeV)) _ (orbitRoot_lt K m s)
  eq_one_of_mem {s g} hg hg' := by
    have h1 := (mem_iSup_orbit_iff K m s g).1 hg
    have h2 := (mem_foldedPart_iff (mem_coblock_iff s) g).1 hg'
    have key : ∀ l l' : List (Fin 48), isChain l → isChain (l ++ l') →
        ∀ g : chevalleyDatum.points K, g ∈ partPoints K l → g ∈ partPoints K l' → g = 1 := by
      intro l l'
      induction l with
      | nil =>
        exact fun _ _ g hg _ => Subgroup.mem_bot.1 ((partPoints_le_iff.2 (by simp) :
          partPoints K [] ≤ ⊥) hg)
      | cons i l ih =>
        intro hl h g hg hg'
        have h' := isChain_cons.1 h
        obtain ⟨c, n, hn, rfl⟩ := exists_eq_mul_of_mem hl hg
        have e : x i c * n = x i 0 * (x i c * n) := by rw [x_zero, one_mul]
        have h3 : c = 0 := x_mul_inj h (partPoints_mono (List.subset_append_left _ _) hn)
          (partPoints_mono (List.subset_append_right _ _) hg') e
        subst h3
        rw [x_zero, one_mul] at hg' ⊢
        exact ih (isChain_cons.1 hl).2.2.2 h'.2.2.2 n hn hg'
    exact Subtype.ext (key _ _
      (isChain_of_isPaired (isPaired_block _ (orbitRoot_lt K m s)))
      (isChain_block_append _ (orbitRoot_lt K m s)) _ h1 h2)
  inv_mul_mul_mem_V {w s} hl hs n hn i hi g hg := by
    have h1 := (chevalleyDatum.length_lt_length_simple_mul_iff K i _).1
      ((reeFixedPointData K m).length_lt hl hi)
    have h2 := chevalleyDatum.inv_mul_mul_mem_range K n hg
    rw [hn, ← map_inv (chevalleyDatum.elementaryTitsWeylGroupMulEquiv K)] at h2
    set γ : Fin 48 := weylPerm K ((reeFixedPointData K m).weylHom w)⁻¹ (nodeRoot K i) with hγ
    have hpos : (γ : ℕ) < 24 := by
      rw [← map_inv (chevalleyDatum.elementaryTitsWeylGroupMulEquiv K), mem_posRoots,
        isPos_rationalBase_F4_iff] at h1
      exact h1
    have hns : ¬ (γ : ℕ) < 4 := by
      intro h
      obtain ⟨j, hj⟩ := exists_nodeRoot_eq K h
      apply (reeFixedPointData K m).inv_mul_mul_notMem hs hi
      have := chevalleyDatum.ofIdx_weylGroupToPerm_inv K i ((reeFixedPointData K m).weylHom w)
      rw [← map_inv (chevalleyDatum.elementaryTitsWeylGroupMulEquiv K)] at this
      have h3 := (congrArg (RootPairing.weylGroup.ofIdx (F4.simplyConnectedRootDatum valid_F4))
        hj).trans this
      rw [← (chevalleyDatum.elementaryTitsWeylGroupMulEquiv K).injective
        ((chevalleyDatum.ofIdx_simpleRootOf K j).symm.trans h3)]
      exact j.2
    have hne : γ ≠ 5 ∧ γ ≠ 7 := weylPerm_ne K m w (nodeRoot_lt K i) (by
      rw [hγ, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply])
    have hV := (by decide +kernel : ∀ γ : Fin 48, (γ : ℕ) < 24 → ¬ (γ : ℕ) < 4 →
      γ ≠ 5 ∧ γ ≠ 7 → γ ∈ reeV) γ hpos hns hne
    obtain ⟨u, hu⟩ := h2
    have h3 : x γ u.toAdd ∈ partPoints K reeV := x_mem_partPoints hV _
    exact (congrArg (· ∈ partPoints K reeV) hu).mp h3
  conj_mem {s n} hn g hg := by
    refine (mem_foldedPart_iff (mem_coblock_iff s) _).2 ?_
    have hle : partPoints K reeV ≤ (partPoints K (coblock (orbitRoot K m s))).comap
        (MulAut.conj ((n : chevalleyDatum.elementarySubgroup K) :
          chevalleyDatum.points K)).toMonoidHom := by
      refine partPoints_le_iff.2 fun k hk u => ?_
      obtain ⟨v, hv⟩ := chevalleyDatum.mul_mul_inv_mem_range K n (γ := (k : Fin F4.numRoots))
        (x := ⟨x k u, chevalleyDatum.mem_elementarySubgroup_of_isAlgClosed K _⟩) ⟨ofAdd u, rfl⟩
      have hw := weylPerm_mem_coblock K ((reeFixedPointData K m).weylHom_mem s)
        (List.mem_append_right _ hk)
      rw [← hn] at hw
      have h := x_mem_partPoints hw v.toAdd
      exact (congrArg (· ∈ partPoints K (coblock (orbitRoot K m s))) hv).mp h
    exact hle hg
  conj_notMem {s n} hn g hg h1 := by
    refine chevalleyDatum.conj_notMem_subgroupB K ?_ (fun j hj => ?_) hg h1
    · rw [hn]; exact (reeFixedPointData K m).weylHom_mul_self s
    · rw [hn]; exact (reeFixedPointData K m).isLeftDescent_weylHom hj
  isPGroup := by
    refine (finite_isPGroup_fixedPart K m).2.of_injective
      ((((chevalleyDatum.elementarySubgroup K).subtype.comp (Subgroup.subtype _)).comp
        (Subgroup.subtype _)).codRestrict _ fun g => ?_) fun g h hgh => ?_
    · exact ⟨(mem_rootGroupsF4_U_iff K _).1 g.2, congrArg Subtype.val g.1.2⟩
    · exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg
        (Subtype.val : fixedPart K m reeU → _) hgh)))
  le_card s := by
    have hp := isPaired_block _ (orbitRoot_lt K m s)
    have hsub : block (orbitRoot K m s) ⊆ reeU :=
      (by decide +kernel : ∀ r : Fin 48, (r : ℕ) < 4 → block r ⊆ reeU) _ (orbitRoot_lt K m s)
    have := (finite_isPGroup_fixedPart K m).1
    let φ : (⨆ i ∈ (reeFixedPointData K m).orbit s, (rootGroupsF4 K).X i).subgroupOf
        (fixedSubgroup (ChevalleyDatum.elementaryEnd (reeEnd K m))) → fixedPart K m reeU :=
      fun g => ⟨((g.1.1 : chevalleyDatum.elementarySubgroup K) : chevalleyDatum.points K),
        partPoints_mono hsub ((mem_iSup_orbit_iff K m s g.1.1).1 g.2),
          congrArg Subtype.val g.1.2⟩
    have := Finite.of_injective φ fun g h hgh => Subtype.ext (Subtype.ext (Subtype.ext
      (congrArg (Subtype.val : fixedPart K m reeU → _) hgh)))
    choose f hf hF using fun c : frobeniusFixedSubfield K 2 (2 * m + 1) =>
      exists_fixed (m := m) hp (mem_frobeniusFixedSubfield.1 c.2)
    rw [reeOrder, ← card_frobeniusFixedSubfield K 2 (2 * m + 1) (by omega)]
    refine Nat.card_le_card_of_injective (fun c => ⟨⟨⟨x (orbitRoot K m s) (c : K) * f c,
      chevalleyDatum.mem_elementarySubgroup_of_isAlgClosed K _⟩, Subtype.ext (hF c)⟩,
        (mem_iSup_orbit_iff K m s _).2 (mul_mem (x_mem_partPoints (by simp [block]) _)
          (partPoints_mono (List.subset_cons_self _ _) (hf c)))⟩) fun c d hcd => ?_
    exact Subtype.ext (x_mul_inj (isChain_of_isPaired hp) (hf c) (hf d) (congrArg
      (fun g => ((g.1.1 : chevalleyDatum.elementarySubgroup K) : chevalleyDatum.points K)) hcd))

/-- The root groups of the group `²F₄(q)`. -/
noncomputable def reeRootGroups :
    (TitsSystem.fixedPoints (reeFixedPointData K m)).RootGroups 2 (reeOrder m) :=
  (foldedRootGroups K m).rootGroups

end TauCeti.F4ShortRoot
