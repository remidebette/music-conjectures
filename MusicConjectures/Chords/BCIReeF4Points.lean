module

public import KnownResults.GroupTheory.SpecificGroups.ChevalleyGeneration
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.Bruhat
public import TauCeti.Algebra.Lie.F4.ShortRoot.PrimeField.CharacterMap
public import TauCeti.Algebra.Lie.F4.ShortRoot.PrimeField.Root.Subgroup
public import TauCeti.Algebra.Lie.F4.ShortRoot.PrimeField.SpecialIsogeny.RootSubgroup
public import TauCeti.Algebra.Lie.F4.ShortRoot.Realization
public import TauCeti.FieldTheory.IsAlgClosed.Units
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.Rational

/-!
# The special isogeny of `F₄` in characteristic 2 is a based endomorphism

Tau Ceti has the group `F₄` over an algebraically closed field `K` of characteristic 2 twice: as
the points of a Chevalley group scheme over `ℤ` (`F4ShortRoot.chevalleyDatum`), with a Tits system
and the commutator formula, and as the points of a group scheme over the field with two elements
(`F4ShortRoot.PrimeField.points`), with the special isogeny, which exchanges the long and the short
roots. The two groups of matrices are the same (`primeFieldPoints_eq`), with the same root
subgroups, and the special isogeny is a based endomorphism of the Chevalley group
(`isBased_specialIsogenyEnd`).

R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, American Mathematical
Society, 2016, §10, Theorem 28, and chapter 11.
-/

@[expose] public section

open Multiplicative

namespace TauCeti.F4ShortRoot

open DynkinType TauCeti.UniversalEnvelopingAlgebra

attribute [local instance high] Algebra.toModule

universe v

variable (K : Type v) [Field K] [Algebra (ZMod 2) K]

theorem primeFieldPoints_le : PrimeField.points K ≤ points K := by
  intro g hg
  rw [PrimeField.mem_points_iff] at hg
  rw [mem_points_iff]
  intro x hx
  rw [definingIdeal_def] at hx
  have h1 := map_tmul_mem_kostantToralBaseChangePresentationIdeal_of_mem _ _ _ _ _ _ _ _
    (ZMod 2) 1 hx
  have h2 := hg _ (PrimeField.baseChangePresentationIdeal_le_definingIdeal h1)
  have h3 := GeneralLinear.generalLinearToPoint_coordinateHopfAlgebraBaseChangeIso_hom_one_tmul
    (R := ℤ) (K := ZMod 2) 26 g x
  rw [GeneralLinear.pointsMulEquiv_symm_apply] at h2 ⊢
  exact h3.symm.trans h2

variable [IsAlgClosed K]

theorem points_le_primeFieldPoints : points K ≤ PrimeField.points K := by
  intro g hg
  let g' : chevalleyDatum.points K := (chevalleyDatumPointsEquiv K).symm ⟨g, hg⟩
  have h : g' ∈ chevalleyDatum.elementarySubgroup K := by
    rw [← chevalleyDatum.extendedElementarySubgroup_eq_elementarySubgroup K,
      chevalleyDatum.extendedElementarySubgroup_eq_top]
    trivial
  have h2 : chevalleyDatum.elementarySubgroup K ≤ ((PrimeField.points K).comap
      (points K).subtype).comap (chevalleyDatumPointsEquiv K).toMonoidHom := by
    rw [chevalleyDatum.elementarySubgroup_eq_closure_simpleRootPair, Subgroup.closure_le]
    refine Set.iUnion_subset fun i => ?_
    rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · change (points K).subtype (chevalleyDatumPointsEquiv K _) ∈ PrimeField.points K
      rw [chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex,
        Subgroup.coe_subtype, ← PrimeField.coe_rootSubgroupPoints]
      exact Subtype.property _
    · change (points K).subtype (chevalleyDatumPointsEquiv K _) ∈ PrimeField.points K
      rw [chevalleyDatumPointsEquiv_rootSubgroupPoints_neg_simpleIndex,
        Subgroup.coe_subtype, ← PrimeField.coe_rootSubgroupPoints]
      exact Subtype.property _
  have h3 : (points K).subtype (chevalleyDatumPointsEquiv K g') ∈ PrimeField.points K := h2 h
  rwa [MulEquiv.apply_symm_apply] at h3

/-- The group scheme over the field with two elements and the Chevalley group scheme have the same
points over an algebraically closed field. -/
theorem primeFieldPoints_eq : PrimeField.points K = points K :=
  (primeFieldPoints_le K).antisymm (points_le_primeFieldPoints K)

/-- The two groups of points, as an isomorphism. -/
noncomputable def primeFieldEquiv : chevalleyDatum.points K ≃* PrimeField.points K :=
  (chevalleyDatumPointsEquiv K).trans (MulEquiv.subgroupCongr (primeFieldPoints_eq K).symm)

theorem coe_primeFieldEquiv (g : chevalleyDatum.points K) :
    (primeFieldEquiv K g : Matrix.GeneralLinearGroup (Fin 26) K) =
      chevalleyDatumPointsEquiv K g := rfl

theorem primeFieldEquiv_rootSubgroupPoints_simpleIndex (i : Fin 4) (u : Multiplicative K) :
    primeFieldEquiv K (chevalleyDatum.rootSubgroupPoints (F4.simpleIndex valid_F4 i) K u) =
      PrimeField.rootSubgroupPoints (.inl i) K u := by
  apply Subtype.ext
  rw [coe_primeFieldEquiv, PrimeField.coe_rootSubgroupPoints]
  exact congrArg Subtype.val (chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex i K u)

theorem primeFieldEquiv_rootSubgroupPoints_neg_simpleIndex (i : Fin 4) (u : Multiplicative K) :
    primeFieldEquiv K (chevalleyDatum.rootSubgroupPoints
      ((F4.simplyConnectedRootDatum valid_F4).reflectionPerm
        (F4.simpleIndex valid_F4 i) (F4.simpleIndex valid_F4 i)) K u) =
      PrimeField.rootSubgroupPoints (.inr i) K u := by
  apply Subtype.ext
  rw [coe_primeFieldEquiv, PrimeField.coe_rootSubgroupPoints]
  exact congrArg Subtype.val (chevalleyDatumPointsEquiv_rootSubgroupPoints_neg_simpleIndex i K u)

theorem primeFieldEquiv_torusPoints (s : Fin 4 → Kˣ) :
    primeFieldEquiv K (chevalleyDatum.torusPoints K s) = PrimeField.weightTorusPoints K s := by
  apply Subtype.ext
  rw [coe_primeFieldEquiv, PrimeField.coe_weightTorusPoints]
  exact congrArg Subtype.val (chevalleyDatumPointsEquiv_torusPoints K s)

theorem primeFieldEquiv_weylElement (i : Fin 4) :
    primeFieldEquiv K (chevalleyDatum.weylElement (F4.simpleIndex valid_F4 i) K 1) =
      PrimeField.simpleWeylPoint i K := by
  rw [ChevalleyDatum.weylElement_def, map_mul, map_mul, PrimeField.simpleWeylPoint_def,
    primeFieldEquiv_rootSubgroupPoints_neg_simpleIndex,
    primeFieldEquiv_rootSubgroupPoints_simpleIndex]
  simp

/-- The root subgroups are the same, with the same parameters. -/
theorem primeFieldEquiv_weyl (l : List (Fin 4)) (i : Fin 4) (u : Multiplicative K) :
    primeFieldEquiv K (chevalleyDatum.rootSubgroupPoints (F4.geckWeylRootIndex valid_F4 l i) K u) =
      PrimeField.weylRootSubgroupPoints l i K u := by
  induction l with
  | nil =>
    have h0 : F4.geckWeylRootIndex valid_F4 [] i = F4.simpleIndex valid_F4 i :=
      F4.geckWeylRootIndex_nil valid_F4 i
    erw [h0]
    rw [PrimeField.weylRootSubgroupPoints_nil]
    exact primeFieldEquiv_rootSubgroupPoints_simpleIndex K i u
  | cons j l ih =>
    have hneg (x : K) : -x = x := by
      have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
      exact CharTwo.neg_eq x
    have hs : ((F4.chevalleyWeylSign valid_F4 (F4.simpleIndex valid_F4 j)
        (F4.geckWeylRootIndex valid_F4 l i) : ℤ) : K) * u.toAdd = u.toAdd := by
      rcases Int.units_eq_one_or (F4.chevalleyWeylSign valid_F4 (F4.simpleIndex valid_F4 j)
        (F4.geckWeylRootIndex valid_F4 l i)) with h | h <;> rw [h] <;> simp [hneg]
    have h := chevalleyDatum.weylElement_conj_rootSubgroupPoints j
      (F4.geckWeylRootIndex valid_F4 l i) K u.toAdd
    erw [hs] at h
    rw [ofAdd_toAdd] at h
    erw [F4.geckWeylRootIndex_cons valid_F4 j l i, ← h]
    rw [PrimeField.weylRootSubgroupPoints_cons, ← ih, map_mul, map_mul, map_inv]
    erw [primeFieldEquiv_weylElement]

theorem primeFieldEquiv_rootSubgroupPoints (k : Fin F4.numRoots) (u : Multiplicative K) :
    primeFieldEquiv K (chevalleyDatum.rootSubgroupPoints k K u) =
      PrimeField.rootSubgroupPointsAt k K u := by
  rw [PrimeField.rootSubgroupPointsAt_def, ← primeFieldEquiv_weyl,
    weylRootIndex_rootSubgroupPresentation]

variable (K : Type) [Field K] [Algebra (ZMod 2) K] [IsAlgClosed K]

/-- The permutation of the roots of the special isogeny. -/
def isogenyPerm : Equiv.Perm (Fin F4.numRoots) := f4SpecialIsogenyIndexEquiv

theorem isogenyPerm_mem_posRoots_iff {k : Fin F4.numRoots} :
    isogenyPerm k ∈ posRoots (F4.rationalRootSystem valid_F4) (F4.rationalBase valid_F4) ↔
      k ∈ posRoots (F4.rationalRootSystem valid_F4) (F4.rationalBase valid_F4) := by
  rw [mem_posRoots, mem_posRoots, isPos_rationalBase_F4_iff, isPos_rationalBase_F4_iff]
  exact (iff_of_eq (congrArg (fun i : Fin 48 => (i : ℕ) < 24)
    (f4SpecialIsogenyIndexEquiv_apply k))).trans (f4SpecialIsogenyIndex_lt_twentyFour_iff k)

/-- The special isogeny, as an endomorphism of the Chevalley group. -/
noncomputable def specialIsogenyEnd : chevalleyDatum.points K →* chevalleyDatum.points K :=
  ((primeFieldEquiv K).symm.toMonoidHom.comp (PrimeField.specialIsogeny K)).comp
    (primeFieldEquiv K).toMonoidHom

theorem primeFieldEquiv_specialIsogenyEnd (g : chevalleyDatum.points K) :
    primeFieldEquiv K (specialIsogenyEnd K g) = PrimeField.specialIsogeny K (primeFieldEquiv K g) :=
  (primeFieldEquiv K).apply_symm_apply _

/-- The special isogeny on the root subgroups, for all the roots. -/
theorem specialIsogenyEnd_rootSubgroupPoints (k : Fin F4.numRoots) (u : K) :
    specialIsogenyEnd K (chevalleyDatum.rootSubgroupPoints k K (ofAdd u)) =
      chevalleyDatum.rootSubgroupPoints (isogenyPerm k) K
        (ofAdd (u ^ (f4Length (f4SpecialIsogenyIndex k)).toNat)) := by
  apply (primeFieldEquiv K).injective
  rw [primeFieldEquiv_specialIsogenyEnd, primeFieldEquiv_rootSubgroupPoints]
  refine (PrimeField.specialIsogeny_rootSubgroupPointsAt K k (ofAdd u)).trans ?_
  rw [show isogenyPerm k = _ from (f4SpecialIsogenyIndexEquiv_apply k).trans
    (PrimeField.geckWeylRootIndex_map_rootSubgroupPresentation k).symm]
  exact (primeFieldEquiv_weyl K _ _ _).symm

theorem map_specialIsogenyEnd (k : Fin F4.numRoots) :
    (chevalleyDatum.rootSubgroupPoints k K).range.map (specialIsogenyEnd K) =
      (chevalleyDatum.rootSubgroupPoints (isogenyPerm k) K).range := by
  have hn : 0 < (f4Length (f4SpecialIsogenyIndex k)).toNat := by
    have := f4Length_pos (f4SpecialIsogenyIndex k)
    omega
  apply le_antisymm
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨_, (specialIsogenyEnd_rootSubgroupPoints K k u.toAdd).symm⟩
  · rintro _ ⟨u, rfl⟩
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u.toAdd hn
    refine ⟨_, ⟨ofAdd v, rfl⟩, ?_⟩
    rw [specialIsogenyEnd_rootSubgroupPoints, hv, ofAdd_toAdd]

theorem isCharacterMap_specialIsogenyEnd :
    IsCharacterMap (chevalleyDatum.torusPoints K) (specialIsogenyEnd K)
      f4SpecialIsogeny.weightMap := by
  refine isCharacterMap_iff.2 fun s => ?_
  apply (primeFieldEquiv K).injective
  rw [primeFieldEquiv_specialIsogenyEnd]
  erw [primeFieldEquiv_torusPoints, primeFieldEquiv_torusPoints]
  exact isCharacterMap_iff.1 (PrimeField.isCharacterMap_specialIsogeny K) s

theorem isBased_specialIsogenyEnd : chevalleyDatum.IsBased (specialIsogenyEnd K) := by
  refine (chevalleyDatum.isBased_def _).2 ⟨(chevalleyDatum.isStandard_def _).2
    ⟨⟨f4SpecialIsogeny.weightMap, f4SpecialIsogeny.weightMap_injective,
      isCharacterMap_specialIsogenyEnd K⟩, fun k => ⟨_, map_specialIsogenyEnd K k⟩⟩,
    fun k hk => ⟨_, isogenyPerm_mem_posRoots_iff.2 hk, map_specialIsogenyEnd K k⟩⟩

end TauCeti.F4ShortRoot
