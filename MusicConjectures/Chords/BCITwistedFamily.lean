module

public import MusicConjectures.Chords.BCIDerivedRootGroups
public import MusicConjectures.Chords.BCIPSLTwo
public import MusicConjectures.Chords.BCITwistedNonsimple
public import MusicConjectures.Chords.BCITwistedWeyl
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.Torus
public import TauCeti.GroupTheory.FixedPointCandidate

/-!
# The statement on the simple groups `²D_r(q)`, `²E₆(q)` and `³D₄(q)`

The general argument of `notes/problems/bci-lie-type-argument.md`, on the group of the fixed points
of the composite `F` of the automorphism of a symmetry `σ` of the diagram and of a Frobenius map
`x ↦ x ^ q`, for a simply laced type which is not `A`. Its derived group modulo the centre of this
group is the simple group of the classification.

* `twistedRootGroups_V_le`: the group `V` of the positive root groups that are not simple is in the
  subgroups that contain the commutators of a subgroup of index at most 2 of `U`, if `q > 2`.
* `not_dvd_relIndex_twistedRootGroups_U`: `U` is a Sylow subgroup of `B`.
* `simplePrimeOnce_twisted`: the statement on the simple group, if `q > 2` or if 4 does not divide
  `n`, from the conditions on the simple reflections of `BCITwistedWeyl.lean`.

R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, American Mathematical
Society, 2016, chapter 11; R. W. Carter, *Simple Groups of Lie Type*, Wiley, 1972, §§13.4-14.1.
-/

@[expose] public section

namespace TauCeti.DynkinType

universe v

variable {t : DynkinType} (ht : t.Valid) {σ : Equiv.Perm (Fin t.rank)} (hσ : σ ∈ t.diagramSymmetry)
  (p k : ℕ) (K : Type v) [Field K] [ExpChar K p] [IsAlgClosed K]
  (horth : ∀ i j, σ.SameCycle i j → i ≠ j → t.cartanMatrix i j = 0) (hq : 1 < p ^ k)

omit [IsAlgClosed K] in
theorem finite_fixedSubgroup_twistedEnd (hq : 1 < p ^ k) :
    Finite (fixedSubgroup (twistedEnd ht hσ p k K)) := by
  have hp1 : p ≠ 1 := by rintro rfl; simp at hq
  have hk : k ≠ 0 := by rintro rfl; simp at hq
  have : Finite (fixedSubgroup (twistedPoints ht hσ p k K)) :=
    t.finite_fixedSubgroup_chevalleyGraphAut_comp_frobenius_of_isDomain ht hσ p k K hp1 hk
  let f : fixedSubgroup (twistedEnd ht hσ p k K) → fixedSubgroup (twistedPoints ht hσ p k K) :=
    fun x => ⟨(x : (t.scChevalleyDatum ht).elementarySubgroup K), congrArg Subtype.val x.2⟩
  refine Finite.of_injective f fun x y h => ?_
  have h1 : (f x : (t.scChevalleyDatum ht).points K) = f y := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext h1)

/-- The fixed points, in the points of the group. -/
noncomputable abbrev twistedVal :
    fixedSubgroup (twistedEnd ht hσ p k K) →* (t.scChevalleyDatum ht).points K :=
  ((t.scChevalleyDatum ht).elementarySubgroup K).subtype.comp (Subgroup.subtype _)

omit [IsAlgClosed K] in
theorem twistedVal_injective : Function.Injective (twistedVal ht hσ p k K) := fun _ _ h =>
  Subtype.ext (Subtype.ext h)

omit [IsAlgClosed K] in
theorem twistedPoints_twistedVal (x) :
    twistedPoints ht hσ p k K (twistedVal ht hσ p k K x) = twistedVal ht hσ p k K x :=
  congrArg Subtype.val x.2

omit [IsAlgClosed K] in
theorem exists_twistedVal_eq {g : (t.scChevalleyDatum ht).points K}
    (hg : twistedPoints ht hσ p k K g = g) : ∃ x, twistedVal ht hσ p k K x = g :=
  ⟨⟨⟨g, mem_elementarySubgroup_scChevalleyDatum ht K g⟩, Subtype.ext hg⟩, rfl⟩

theorem mem_twistedRootGroups_U_iff (x) : x ∈ (twistedRootGroups ht hσ p k K horth hq).U ↔
    twistedVal ht hσ p k K x ∈ (t.scChevalleyDatum ht).positivePoints K :=
  ((foldedRootGroups ht hσ p k K horth hq).mem_U_iff x).trans
    (ChevalleyDatum.mem_U_iff (t.scChevalleyDatum ht) K _)

theorem mem_twistedRootGroups_V_iff (x) : x ∈ (twistedRootGroups ht hσ p k K horth hq).V ↔
    twistedVal ht hσ p k K x ∈ (t.scChevalleyDatum ht).layer K 2 := by
  have h : posRoots (t.rationalRootSystem ht) (t.rationalBase ht) \ (t.rationalBase ht).support =
      {γ | 2 ≤ (t.simplyConnectedBase ht).height γ} := by
    ext γ
    have h1 : γ ∈ ((t.rationalBase ht).support : Set (Fin t.numRoots)) ↔
        (t.simplyConnectedBase ht).height γ = 1 := by
      rw [← height_rationalBase]
      exact (t.rationalBase ht).height_eq_one_iff.symm
    rw [Set.mem_sdiff, ChevalleyDatum.mem_posRoots_iff_height_pos, h1, Set.mem_ofPred_eq]
    omega
  change twistedVal ht hσ p k K x ∈ (t.scChevalleyDatum ht).subsystemPoints _ K ↔ _
  rw [h]
  rfl

/-- The group `V` is in the subgroups that contain the commutators of a subgroup `T` of index at
most 2 of `U`, with `T = U` if `q = 2`. -/
theorem twistedRootGroups_V_le (hs : t.IsSimplyLaced) (hG : t ≠ G2)
    {T L : Subgroup (fixedSubgroup (twistedEnd ht hσ p k K))}
    (hT : ∀ x ∈ (twistedRootGroups ht hσ p k K horth hq).U, x ∉ T →
      ∀ y ∈ (twistedRootGroups ht hσ p k K horth hq).U, y ∉ T → x * y ∈ T)
    (hL : ⁅T, T⁆ ≤ L)
    (hT' : (twistedRootGroups ht hσ p k K horth hq).U ≤ T ∨
      ∃ s : K, iterateFrobenius K p k s = s ∧ s ≠ 0 ∧ 1 + s ≠ 0) :
    (twistedRootGroups ht hσ p k K horth hq).V ≤ L := by
  intro x hx
  have hinj := twistedVal_injective ht hσ p k K
  refine (Subgroup.mem_map_iff_mem hinj).1 (mem_of_mem_layer_two (hσ := hσ) (p := p) (k := k)
    horth hq hs hG (T := T.map (twistedVal ht hσ p k K)) ?_ ?_ ?_
    ((mem_twistedRootGroups_V_iff ht hσ p k K horth hq x).1 hx)
    (twistedPoints_twistedVal ht hσ p k K x))
  · intro a ha ha' haT b hb hb' hbT
    obtain ⟨a, rfl⟩ := exists_twistedVal_eq ht hσ p k K ha'
    obtain ⟨b, rfl⟩ := exists_twistedVal_eq ht hσ p k K hb'
    rw [ChevalleyDatum.layer_one] at ha hb
    rw [Subgroup.mem_map_iff_mem hinj] at haT hbT
    rw [← map_mul, Subgroup.mem_map_iff_mem hinj]
    exact hT a ((mem_twistedRootGroups_U_iff ht hσ p k K horth hq a).2 ha) haT b
      ((mem_twistedRootGroups_U_iff ht hσ p k K horth hq b).2 hb) hbT
  · rw [← Subgroup.map_commutator]
    exact Subgroup.map_mono hL
  · refine hT'.imp_left fun hT' a ha ha' => ?_
    obtain ⟨a, rfl⟩ := exists_twistedVal_eq ht hσ p k K ha'
    rw [ChevalleyDatum.layer_one] at ha
    exact Subgroup.mem_map_of_mem _
      (hT' ((mem_twistedRootGroups_U_iff ht hσ p k K horth hq a).2 ha))

theorem twistedRootGroups_V_le_commutator (hs : t.IsSimplyLaced) (hG : t ≠ G2) :
    (twistedRootGroups ht hσ p k K horth hq).V ≤
      ⁅(twistedRootGroups ht hσ p k K horth hq).U, (twistedRootGroups ht hσ p k K horth hq).U⁆ :=
  twistedRootGroups_V_le ht hσ p k K horth hq hs hG (fun _ hx hx' => absurd hx hx') le_rfl
    (.inl le_rfl)

/-- The subgroups of index 1, `p`, or 4 if `p = 2` and `q > 2`, contain `V`. -/
theorem twistedRootGroups_V_le_of_relIndex [Fact p.Prime] (hs : t.IsSimplyLaced) (hG : t ≠ G2)
    {L : Subgroup (fixedSubgroup (twistedEnd ht hσ p k K))} {i : ℕ}
    (hi : i ≤ 1 ∨ i = 2 ∧ p = 2 ∧ 2 ≤ k)
    (h : L.relIndex (twistedRootGroups ht hσ p k K horth hq).U = p ^ i) :
    (twistedRootGroups ht hσ p k K horth hq).V ≤ L := by
  have := finite_fixedSubgroup_twistedEnd ht hσ p k K hq
  have hU := (twistedRootGroups ht hσ p k K horth hq).isPGroup
  obtain rfl | rfl | ⟨rfl, rfl, hk⟩ : i = 0 ∨ i = 1 ∨ i = 2 ∧ p = 2 ∧ 2 ≤ k := by omega
  · rw [pow_zero, Subgroup.relIndex_eq_one] at h
    exact le_sup_left.trans h
  · rw [pow_one] at h
    exact (twistedRootGroups_V_le_commutator ht hσ p k K horth hq hs hG).trans
      (Subgroup.commutator_le_of_relIndex_eq_prime hU h)
  · obtain ⟨T, hTU, h1, h2⟩ := Subgroup.exists_relIndex_eq_two_of_relIndex_eq_four hU h
    refine twistedRootGroups_V_le ht hσ 2 k K horth hq hs hG (T := T) (fun x hx hxT y hy hyT => ?_)
      (Subgroup.commutator_le_of_relIndex_eq_prime (hU.to_le hTU) h2) (.inr ?_)
    · exact (Subgroup.mul_mem_iff_of_index_two h1 (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)).2
        (iff_of_false hxT hyT)
    · classical
      have hcard := card_frobeniusFixedSubring 2 K (by norm_num) (n := k) (by omega)
      have h4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk
      have : Finite (frobeniusFixedSubring K 2 k) := Nat.finite_of_card_ne_zero (by omega)
      let _ := Fintype.ofFinite (frobeniusFixedSubring K 2 k)
      obtain ⟨s, -, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {0, -1})
        (t := (Finset.univ : Finset (frobeniusFixedSubring K 2 k)))
        (Finset.card_le_two.trans_lt (by
          rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; omega))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      refine ⟨s, mem_frobeniusFixedSubring.1 s.2, fun h => hs.1 (Subtype.ext h),
        fun h => hs.2 (Subtype.ext ?_)⟩
      exact eq_neg_of_add_eq_zero_right h

/-- The elements of `B ∩ N` of the fixed points are in the torus. -/
theorem exists_torusPoints_eq_twistedVal {x}
    (hx : x ∈ (twistedTitsSystem ht hσ p k K horth hq).subgroupB ⊓
      (twistedTitsSystem ht hσ p k K horth hq).subgroupN) :
    ∃ s, (t.scChevalleyDatum ht).torusPoints K s = twistedVal ht hσ p k K x :=
  (t.scChevalleyDatum ht).exists_torusPoints_eq K (x := x) ⟨hx.1, hx.2⟩

theorem mul_comm_of_mem_twisted {x y}
    (hx : x ∈ (twistedTitsSystem ht hσ p k K horth hq).subgroupB ⊓
      (twistedTitsSystem ht hσ p k K horth hq).subgroupN)
    (hy : y ∈ (twistedTitsSystem ht hσ p k K horth hq).subgroupB ⊓
      (twistedTitsSystem ht hσ p k K horth hq).subgroupN) : x * y = y * x := by
  obtain ⟨a, ha⟩ := exists_torusPoints_eq_twistedVal ht hσ p k K horth hq hx
  obtain ⟨b, hb⟩ := exists_torusPoints_eq_twistedVal ht hσ p k K horth hq hy
  apply twistedVal_injective ht hσ p k K
  rw [map_mul, map_mul, ← ha, ← hb, ← map_mul, ← map_mul, mul_comm]

/-- `p` does not divide the index of `U` in `B`. -/
theorem not_dvd_relIndex_twistedRootGroups_U [Fact p.Prime] :
    ¬ p ∣ (twistedRootGroups ht hσ p k K horth hq).U.relIndex
      (twistedTitsSystem ht hσ p k K horth hq).subgroupB := by
  have := finite_fixedSubgroup_twistedEnd ht hσ p k K hq
  have hp : p.Prime := Fact.out
  have hk : k ≠ 0 := by rintro rfl; simp at hq
  refine (twistedRootGroups ht hσ p k K horth hq).not_dvd_relIndex_U
    (hp.not_dvd_pow_sub_one (mul_ne_zero hk (orderOf_pos σ).ne')) fun x hx => ?_
  obtain ⟨s, hs⟩ := exists_torusPoints_eq_twistedVal ht hσ p k K horth hq hx
  have h1 := t.fixedSubgroup_chevalleyGraphAut_comp_frobenius_le_fixedSubgroup_frobenius
      ht hσ p k K (pow_orderOf_eq_one σ) (twistedPoints_twistedVal ht hσ p k K x)
  rw [← hs] at h1
  replace h1 := ((t.scChevalleyDatum ht).torusPoints_mem_fixedSubgroup_frobenius_iff p _ K).1 h1
  apply twistedVal_injective ht hσ p k K
  have h2 : s ^ (p ^ (k * orderOf σ) - 1) = 1 := by
    refine mul_right_cancel (b := s) ?_
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos), h1, one_mul]
  rw [map_pow, ← hs, ← map_pow, h2, map_one, map_one]

/-- The derived group of the fixed points is perfect and not trivial. -/
theorem isPerfect_and_nontrivial_commutator_twisted (hs : t.IsSimplyLaced) (hG : t ≠ G2)
    [Nontrivial (twistedTitsSystem ht hσ p k K horth hq).simple] :
    Group.IsPerfect (commutator (fixedSubgroup (twistedEnd ht hσ p k K))) ∧
      Nontrivial (commutator (fixedSubgroup (twistedEnd ht hσ p k K))) := by
  have hirr : (twistedTitsSystem ht hσ p k K horth hq).IsIrreducible :=
    (twistedFixedPointData ht hσ p k K horth hq).isIrreducible_fixedPoints
      ((t.scChevalleyDatum ht).isIrreducible_elementaryTitsSystem K)
  let R := twistedRootGroups ht hσ p k K horth hq
  have hVU : R.V ≤ ⁅R.U, R.U⁆ := twistedRootGroups_V_le_commutator ht hσ p k K horth hq hs hG
  have hc := fun x hx y hy => mul_comm_of_mem_twisted ht hσ p k K horth hq (x := x) (y := y) hx hy
  refine ⟨R.isPerfect_commutator hVU hirr.exists_mul_ne hq hc, ?_⟩
  obtain ⟨a⟩ := (inferInstance :
    Nontrivial (twistedTitsSystem ht hσ p k K horth hq).simple).to_nonempty
  obtain ⟨x, hx, h1⟩ := R.exists_mem_X_ne_one hq a
  have hxU : x ∈ R.U := R.part_univ ▸ R.X_le_part (Set.mem_univ a) hx
  have := R.normalClosure_eq_commutator hVU hirr.exists_mul_ne hq hc
  exact ⟨⟨x, this ▸ Subgroup.subset_normalClosure hxU⟩, 1, fun h => h1 (congrArg Subtype.val h)⟩

open OrbitCover.Squarefree

/-- **The statement on the simple group of the fixed points**, for a symmetry `σ` of the diagram of
a simply laced type which is not `A`, if the orbits of `σ` have no joined nodes, for `q > 2`, and
for `q = 2` if 4 does not divide `n`. -/
theorem simplePrimeOnce_twisted {K : Type} [Field K] [ExpChar K p] [IsAlgClosed K] [Fact p.Prime]
    (hs : t.IsSimplyLaced) (hA : ∀ n, t ≠ A n)
    (hN : (∃ a b c : (twistedTitsSystem ht hσ p k K horth hq).simple, a ≠ b ∧ a ≠ c ∧ b ≠ c) ∨
      ∃ a b : (twistedTitsSystem ht hσ p k K horth hq).simple,
        (a : (twistedTitsSystem ht hσ p k K horth hq).WeylGroup) * b ≠ b * a ∧
          ((a : (twistedTitsSystem ht hσ p k K horth hq).WeylGroup) * b) ^ 3 ≠ 1)
    {n : ℕ} (hn : AlmostSquarefree n) (h2 : p ^ k = 2 → ¬ 4 ∣ n) :
    SimplePrimeOnce (FixedPointCandidate (twistedPoints ht hσ p k K)) n := by
  have hpr : p.Prime := Fact.out
  have hk : k ≠ 0 := by rintro rfl; simp at hq
  have hG : t ≠ G2 := by rintro rfl; simp at hs
  have hfin := finite_fixedSubgroup_twistedEnd ht hσ p k K hq
  set S := twistedTitsSystem ht hσ p k K horth hq
  let R : S.RootGroups p (p ^ k) := twistedRootGroups ht hσ p k K horth hq
  have hnt : Nontrivial S.simple := by
    rcases hN with ⟨a, b, _, h, _⟩ | ⟨a, b, h, _⟩
    · exact ⟨a, b, h⟩
    · exact ⟨a, b, fun e => h (e ▸ rfl)⟩
  have hr : 1 < t.rank := by
    obtain ⟨a, b, hab⟩ := hnt
    have : Nontrivial (Fin t.rank) := ⟨twistedNode ht hσ p k K horth hq a,
      twistedNode ht hσ p k K horth hq b, fun h => hab
        (eq_of_sameCycle_twistedNode ht hσ p k K horth hq (h ▸ Equiv.Perm.SameCycle.refl _ _))⟩
    exact Fin.nontrivial_iff_two_le.1 this
  have hirr : S.IsIrreducible :=
    (twistedFixedPointData ht hσ p k K horth hq).isIrreducible_fixedPoints
    ((t.scChevalleyDatum ht).isIrreducible_elementaryTitsSystem K)
  have hVU : R.V ≤ ⁅R.U, R.U⁆ := twistedRootGroups_V_le_commutator ht hσ p k K horth hq hs hG
  have hc : ∀ s ∈ S.subgroupB ⊓ S.subgroupN, ∀ t ∈ S.subgroupB ⊓ S.subgroupN, s * t = t * s :=
    fun _ hx _ hy => mul_comm_of_mem_twisted ht hσ p k K horth hq hx hy
  -- the derived group is perfect and not trivial
  obtain ⟨hperf, hnt'⟩ := isPerfect_and_nontrivial_commutator_twisted ht hσ p k K horth hq hs hG
  have key : ∀ e : ℕ, p ^ e ≤ p ^ k → ¬ p ^ (e + 1) ∣ n →
      (∀ i ≤ e, i ≤ 1 ∨ i = 2 ∧ p = 2 ∧ 2 ≤ k) →
      SimplePrimeOnce (FixedPointCandidate (twistedEnd ht hσ p k K)) n := by
    intro e he hen hi
    refine simplePrimeOnce_of_forall_equalOrbits (QuotientGroup.mk' _)
      (QuotientGroup.mk'_surjective _) fun hX hor => ?_
    exact R.exists_stabilizer_commutator_eq_top hq hirr hN
      (exists_length_twisted ht hσ p k K horth hq hs hA hr)
      (not_dvd_relIndex_twistedRootGroups_U ht hσ p k K horth hq) hVU hc he
      (fun L i hie hL =>
        twistedRootGroups_V_le_of_relIndex ht hσ p k K horth hq hs hG (hi i hie) hL)
      (hX.symm ▸ hen) hor
  have h : SimplePrimeOnce (FixedPointCandidate (twistedEnd ht hσ p k K)) n := by
    obtain hp | rfl := ne_or_eq p 2
    · exact key 1 (Nat.pow_le_pow_right hpr.pos (Nat.one_le_iff_ne_zero.2 hk))
        (by rw [sq]; exact hn.2 p hpr hp) fun i hi => .inl hi
    · obtain rfl | hk1 : k = 1 ∨ 2 ≤ k := by omega
      · exact key 1 le_rfl (h2 (pow_one 2)) fun i hi => .inl hi
      exact key 2 (Nat.pow_le_pow_right two_pos hk1) hn.1 fun i hi => by omega
  let ψ : (t.scChevalleyDatum ht).elementarySubgroup K ≃* (t.scChevalleyDatum ht).points K :=
    (MulEquiv.subgroupCongr (eq_top_iff.2 fun g _ =>
      mem_elementarySubgroup_scChevalleyDatum ht K g)).trans Subgroup.topEquiv
  exact SimplePrimeOnce.congr h (FixedPointCandidate.congr ψ (MonoidHom.ext fun _ => rfl))

end TauCeti.DynkinType
