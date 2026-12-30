module

public import MusicConjectures.Chords.BCIChevalleyLayers
public import MusicConjectures.Chords.BCIChevalleyNonsimple
public import MusicConjectures.Chords.BCITwistedRootGroups
public import TauCeti.FieldTheory.IsAlgClosed.FrobeniusFixedPoints

/-!
# Commutators of the unipotent group of a twisted group

Let `F` be the composite of the automorphism of a symmetry `σ` of the Dynkin diagram and the
Frobenius map of `q = p ^ k`, on the simply connected group of a type `A`, `D` or `E` over an
algebraically closed field `K`, where the nodes of each orbit of `σ` are not joined. Let `T` be a
subgroup of the group `U^F` of the fixed points in the product `U` of the positive root groups, of
index at most 2, and `L` a subgroup that contains the commutators of `T`. If `q ≥ 3` or `T = U^F`,
then `L` contains the fixed points in the product of the positive root groups that are not simple
(`DynkinType.mem_of_mem_layer_two`).

The proof goes down the layers `U_h` (`BCIChevalleyLayers.lean`). On the coordinates of a layer,
which are vectors over `K`, `F` is a semilinear map `twistedCoord`. By Lang's lemma (Tau Ceti,
`LinearMap.span_fixedPoints_eq_top_of_injective_iterateFrobenius`) its fixed vectors span, so the
brackets of the fixed vectors of heights `h - 1` and 1 span the vectors of height `h` over `K`, as
no structure constant is 0. A set of fixed vectors that is stable by sum and by the field with `q`
elements contains each fixed vector in its span (`LinearMap.mem_of_mem_span_of_fixed`): so these
brackets give the coordinates of all the fixed points of `U_h`.

R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, American Mathematical
Society, 2016, §3 and chapter 11; R. W. Carter, *Simple Groups of Lie Type*, Wiley, 1972,
§§13.5-13.6.
-/

@[expose] public section

open Multiplicative Function
open scoped commutatorElement

/-- Let `F` be a semilinear map for a Frobenius map, and `W` a group of fixed vectors of `F`, stable
by the scalars that the Frobenius map fixes. A fixed vector in the span of `W` is in `W`. -/
theorem LinearMap.mem_of_mem_span_of_fixed {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {φ : K →+* K} {F : V →ₛₗ[φ] V} {W : AddSubgroup V} (hW : ∀ w ∈ W, F w = w)
    (hs : ∀ c, φ c = c → ∀ w ∈ W, c • w ∈ W) {v : V} (hv : v ∈ Submodule.span K (W : Set V))
    (hF : F v = v) : v ∈ W := by
  obtain ⟨b, hbW, hspan, hli⟩ := exists_linearIndependent K (W : Set V)
  rw [← hspan, ← Subtype.range_coe (s := b)] at hv
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hv
  have h1 : (c.sum fun i a => φ a • (i : V)) = c.sum fun i a => a • (i : V) := by
    rw [← hF, Finsupp.sum, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.map_smulₛₗ, hW _ (hbW i.2)]
  have h2 : ∀ i ∈ c.support, φ (c i) = c i := by
    have := linearIndependent_iff'.1 hli c.support (fun i => φ (c i) - c i) (by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 h1)
    exact fun i hi => sub_eq_zero.1 (this i hi)
  exact sum_mem fun i hi => hs _ (h2 i hi) _ (hbW i.2)

namespace TauCeti.DynkinType

universe v

variable {t : DynkinType} (ht : t.Valid) {σ : Equiv.Perm (Fin t.rank)} (hσ : σ ∈ t.diagramSymmetry)
  (p k : ℕ) (K : Type v) [Field K] [ExpChar K p]

/-- The action of the composite of a graph automorphism and a Frobenius map on the coordinates of
the layers. -/
noncomputable def twistedCoord :
    (Fin t.numRoots → K) →ₛₗ[iterateFrobenius K p k] (Fin t.numRoots → K) where
  toFun f γ := ((t.chevalleyDiagramSign ht hσ ((t.diagramRootPerm ht hσ).symm γ) : ℤ) : K) *
    iterateFrobenius K p k (f ((t.diagramRootPerm ht hσ).symm γ))
  map_add' f g := by funext γ; simp [mul_add]
  map_smul' c f := by funext γ; simp [mul_left_comm]

variable {ht hσ p k K}

theorem twistedCoord_eq_iff {f : Fin t.numRoots → K} :
    twistedCoord ht hσ p k K f = f ↔ ∀ γ, f (t.diagramRootPerm ht hσ γ) =
      ((t.chevalleyDiagramSign ht hσ γ : ℤ) : K) * iterateFrobenius K p k (f γ) := by
  constructor
  · intro h γ
    have := congrFun h (t.diagramRootPerm ht hσ γ)
    simpa [twistedCoord] using this.symm
  · intro h
    funext γ
    have := h ((t.diagramRootPerm ht hσ).symm γ)
    simpa [twistedCoord] using this.symm

theorem chevalleyDiagramSign_ne_zero (γ : Fin t.numRoots) :
    ((t.chevalleyDiagramSign ht hσ γ : ℤ) : K) ≠ 0 := by
  rcases Int.units_eq_one_or (t.chevalleyDiagramSign ht hσ γ) with h | h <;> rw [h] <;> simp

theorem twistedCoord_injective : Injective (twistedCoord ht hσ p k K) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  funext γ
  have := congrFun hf (t.diagramRootPerm ht hσ γ)
  simpa [twistedCoord, chevalleyDiagramSign_ne_zero] using this

theorem twistedCoord_single [DecidableEq (Fin t.numRoots)] (γ : Fin t.numRoots) (u : K) :
    twistedCoord ht hσ p k K (Pi.single γ u) = Pi.single (t.diagramRootPerm ht hσ γ)
      (((t.chevalleyDiagramSign ht hσ γ : ℤ) : K) * u ^ p ^ k) := by
  funext δ
  by_cases h : δ = t.diagramRootPerm ht hσ γ
  · subst h; simp [twistedCoord, iterateFrobenius_def]
  · have h' : (t.diagramRootPerm ht hσ).symm δ ≠ γ := fun e => h (by rw [← e]; simp)
    simp [twistedCoord, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

theorem twistedPoints_mem_layer {h : ℤ} {g : (t.scChevalleyDatum ht).points K}
    (hg : g ∈ (t.scChevalleyDatum ht).layer K h) :
    twistedPoints ht hσ p k K g ∈ (t.scChevalleyDatum ht).layer K h := by
  have : (t.scChevalleyDatum ht).layer K h ≤
      ((t.scChevalleyDatum ht).layer K h).comap (twistedPoints ht hσ p k K) := by
    refine (t.scChevalleyDatum ht).subsystemPoints_le_iff.2 fun γ hγ u => ?_
    obtain ⟨v, hv⟩ := twistedPoints_mem_range ht hσ p k K (γ := γ) ⟨u, rfl⟩
    rw [Subgroup.mem_comap, ← hv]
    refine ChevalleyDatum.rootSubgroupPoints_mem_layer ?_ v
    rw [height_diagramRootPerm]
    exact hγ
  exact this hg

/-- `F` acts on the coordinates of the layers. -/
theorem layerCoord_twistedPoints (hG : t ≠ G2) {h : ℤ} (hh : 1 ≤ h)
    {g : (t.scChevalleyDatum ht).points K} (hg : g ∈ (t.scChevalleyDatum ht).layer K h) :
    ChevalleyDatum.layerCoord hG hh (twistedPoints ht hσ p k K g) =
      twistedCoord ht hσ p k K (ChevalleyDatum.layerCoord hG hh g) := by
  induction hg using ChevalleyDatum.layer_induction with
  | root γ hγ u =>
    rw [twistedPoints_rootSubgroupPoints, ChevalleyDatum.layerCoord_rootSubgroupPoints hG hh hγ,
      ChevalleyDatum.layerCoord_rootSubgroupPoints hG hh (by rwa [height_diagramRootPerm]),
      height_diagramRootPerm]
    split_ifs
    · rw [twistedCoord_single]
    · rw [map_zero]
  | one => rw [map_one, ChevalleyDatum.layerCoord_one, map_zero]
  | mul x hx y hy ihx ihy =>
    rw [map_mul, ChevalleyDatum.layerCoord_mul hG hh (twistedPoints_mem_layer hx)
      (twistedPoints_mem_layer hy), ihx, ihy, ChevalleyDatum.layerCoord_mul hG hh hx hy, map_add]

/-! ### The elements of an orbit -/

variable (ht hσ) in
/-- The roots of an orbit. -/
noncomputable def orbitFinset (α : Fin t.numRoots) : Finset (Fin t.numRoots) :=
  open Classical in Finset.univ.filter fun γ => (t.diagramRootPerm ht hσ).SameCycle α γ

theorem mem_orbitFinset {α γ : Fin t.numRoots} :
    γ ∈ orbitFinset ht hσ α ↔ (t.diagramRootPerm ht hσ).SameCycle α γ := by
  simp [orbitFinset]

theorem height_of_mem_orbitFinset {α γ : Fin t.numRoots} (h : γ ∈ orbitFinset ht hσ α) :
    (t.simplyConnectedBase ht).height γ = (t.simplyConnectedBase ht).height α :=
  ((mem_orbitFinset.1 h).apply_eq_of_apply_eq (f := (t.simplyConnectedBase ht).height)
    (height_diagramRootPerm ht hσ)).symm

variable (ht hσ K) in
/-- The part of a vector on an orbit of roots. -/
noncomputable def orbitPart (α : Fin t.numRoots) :
    (Fin t.numRoots → K) →ₗ[K] (Fin t.numRoots → K) :=
  open Classical in
  { toFun f γ := if γ ∈ orbitFinset ht hσ α then f γ else 0
    map_add' f g := by funext γ; by_cases h : γ ∈ orbitFinset ht hσ α <;> simp [h]
    map_smul' c f := by funext γ; by_cases h : γ ∈ orbitFinset ht hσ α <;> simp [h] }

theorem twistedCoord_orbitPart {f : Fin t.numRoots → K} (hf : twistedCoord ht hσ p k K f = f)
    (α : Fin t.numRoots) :
    twistedCoord ht hσ p k K (orbitPart ht hσ K α f) = orbitPart ht hσ K α f := by
  rw [twistedCoord_eq_iff] at hf ⊢
  intro γ
  have h : t.diagramRootPerm ht hσ γ ∈ orbitFinset ht hσ α ↔ γ ∈ orbitFinset ht hσ α := by
    rw [mem_orbitFinset, mem_orbitFinset, Equiv.Perm.sameCycle_apply_right]
  by_cases hγ : γ ∈ orbitFinset ht hσ α
  · simp [orbitPart, h, hγ, hf γ]
  · simp [orbitPart, h, hγ]

variable (ht hσ K) in
/-- The product of the elements of the root groups of an orbit with given coordinates. -/
noncomputable def orbitProd (α : Fin t.numRoots) (f : Fin t.numRoots → K) :
    (t.scChevalleyDatum ht).points K :=
  ((orbitFinset ht hσ α).toList.map fun γ =>
    (t.scChevalleyDatum ht).rootSubgroupPoints γ K (ofAdd (f γ))).prod

theorem orbitProd_mem_layer (α : Fin t.numRoots) (f : Fin t.numRoots → K) :
    orbitProd ht hσ K α f ∈
      (t.scChevalleyDatum ht).layer K ((t.simplyConnectedBase ht).height α) := by
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hx
  exact ChevalleyDatum.rootSubgroupPoints_mem_layer
    (height_of_mem_orbitFinset (Finset.mem_toList.1 hγ)).ge _

theorem layerCoord_orbitProd (hG : t ≠ G2) {α : Fin t.numRoots} {h : ℤ} (hh : 1 ≤ h)
    (hα : (t.simplyConnectedBase ht).height α = h) (f : Fin t.numRoots → K) :
    ChevalleyDatum.layerCoord hG hh (orbitProd ht hσ K α f) = orbitPart ht hσ K α f := by
  classical
  have key : ∀ l : List (Fin t.numRoots), (∀ γ ∈ l, (t.simplyConnectedBase ht).height γ = h) →
      (l.map fun γ => (t.scChevalleyDatum ht).rootSubgroupPoints γ K (ofAdd (f γ))).prod ∈
        (t.scChevalleyDatum ht).layer K h ∧
      ChevalleyDatum.layerCoord hG hh (l.map fun γ =>
        (t.scChevalleyDatum ht).rootSubgroupPoints γ K (ofAdd (f γ))).prod =
          (l.map fun γ => Pi.single γ (f γ)).sum := by
    intro l hl
    induction l with
    | nil => exact ⟨one_mem _, ChevalleyDatum.layerCoord_one hG hh⟩
    | cons γ l ih =>
      obtain ⟨h1, h2⟩ := ih fun δ hδ => hl δ (List.mem_cons_of_mem _ hδ)
      have hγ := hl γ List.mem_cons_self
      have h3 := ChevalleyDatum.rootSubgroupPoints_mem_layer (D := t.scChevalleyDatum ht) hγ.ge
        (ofAdd (f γ))
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
      exact ⟨mul_mem h3 h1, by
        rw [ChevalleyDatum.layerCoord_mul hG hh h3 h1, h2,
          ChevalleyDatum.layerCoord_rootSubgroupPoints hG hh hγ.ge, ite_eq_left hγ]⟩
  rw [orbitProd, (key _ fun γ hγ => (height_of_mem_orbitFinset (Finset.mem_toList.1 hγ)).trans
    hα).2, Finset.sum_map_toList]
  funext γ
  simp [orbitPart, Finset.sum_apply, Pi.single_apply]

section Orthogonal

variable (horth : ∀ i j, σ.SameCycle i j → i ≠ j → t.cartanMatrix i j = 0)
include horth

theorem commute_orbit {α γ δ : Fin t.numRoots} (hγ : γ ∈ orbitFinset ht hσ α)
    (hδ : δ ∈ orbitFinset ht hσ α) (u v : Multiplicative K) :
    Commute ((t.scChevalleyDatum ht).rootSubgroupPoints γ K u)
      ((t.scChevalleyDatum ht).rootSubgroupPoints δ K v) :=
  ChevalleyDatum.commute_rootSubgroup_of_sameCycle (t.scChevalleyDatum ht) hσ horth
    ((mem_orbitFinset.1 hγ).symm.trans (mem_orbitFinset.1 hδ)) K u.toAdd v.toAdd

theorem commute_orbitProd (α : Fin t.numRoots) (f g : Fin t.numRoots → K) :
    Commute (orbitProd ht hσ K α f) (orbitProd ht hσ K α g) := by
  refine Commute.list_prod_left _ _ fun x hx => Commute.list_prod_right _ _ fun y hy => ?_
  obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hx
  obtain ⟨δ, hδ, rfl⟩ := List.mem_map.1 hy
  exact commute_orbit horth (Finset.mem_toList.1 hγ) (Finset.mem_toList.1 hδ) _ _

theorem orbitProd_add (α : Fin t.numRoots) (f g : Fin t.numRoots → K) :
    orbitProd ht hσ K α (f + g) = orbitProd ht hσ K α f * orbitProd ht hσ K α g := by
  have key : ∀ l : List (Fin t.numRoots), (∀ γ ∈ l, γ ∈ orbitFinset ht hσ α) →
      (l.map fun γ => (t.scChevalleyDatum ht).rootSubgroupPoints γ K (ofAdd ((f + g) γ))).prod =
      (l.map fun γ => (t.scChevalleyDatum ht).rootSubgroupPoints γ K (ofAdd (f γ))).prod *
      (l.map fun γ => (t.scChevalleyDatum ht).rootSubgroupPoints γ K (ofAdd (g γ))).prod := by
    intro l hl
    induction l with
    | nil => simp
    | cons γ l ih =>
      have hc : Commute (l.map fun γ =>
          (t.scChevalleyDatum ht).rootSubgroupPoints γ K (ofAdd (f γ))).prod
          ((t.scChevalleyDatum ht).rootSubgroupPoints γ K (ofAdd (g γ))) := by
        refine Commute.list_prod_left _ _ fun x hx => ?_
        obtain ⟨δ, hδ, rfl⟩ := List.mem_map.1 hx
        exact commute_orbit horth (hl δ (List.mem_cons_of_mem _ hδ)) (hl γ List.mem_cons_self) _ _
      simp only [List.map_cons, List.prod_cons]
      rw [ih fun δ hδ => hl δ (List.mem_cons_of_mem _ hδ), Pi.add_apply, ofAdd_add, map_mul]
      simp only [mul_assoc]
      rw [← mul_assoc (List.prod _) _ (List.prod _), hc.eq, mul_assoc]
  exact key _ fun γ hγ => Finset.mem_toList.1 hγ

theorem twistedPoints_orbitProd {α : Fin t.numRoots}
    (hα : 0 < (t.simplyConnectedBase ht).height α) {f : Fin t.numRoots → K}
    (hf : twistedCoord ht hσ p k K f = f) :
    twistedPoints ht hσ p k K (orbitProd ht hσ K α f) = orbitProd ht hσ K α f := by
  refine (ChevalleyDatum.list_prod_map_rootSubgroupPoints_mem_fixedSubgroup_iff_forall_eq_mul
    (t.scChevalleyDatum ht) (F := twistedPoints ht hσ p k K) (φ := iterateFrobenius K p k)
    (ε := fun γ => ((t.chevalleyDiagramSign ht hσ γ : ℤ) : K)) (ρ := t.diagramRootPerm ht hσ)
    (fun γ u => ?_) (Finset.nodup_toList _) (fun γ hγ => ?_) (fun γ hγ δ hδ _ u v => ?_)
    (t.weightDegree ht) (fun γ hγ => ?_)).2 fun γ _ => twistedCoord_eq_iff.1 hf γ
  · rw [twistedPoints_rootSubgroupPoints, iterateFrobenius_def]
  · rw [Finset.mem_toList, mem_orbitFinset] at hγ ⊢
    exact Equiv.Perm.sameCycle_apply_right.2 hγ
  · exact commute_orbit horth (Finset.mem_toList.1 hγ) (Finset.mem_toList.1 hδ) u v
  · rw [t.weightDegree_root_pos_iff ht, ChevalleyDatum.mem_posRoots_iff_height_pos,
      height_of_mem_orbitFinset (Finset.mem_toList.1 hγ)]
    exact hα

/-! ### The coordinates of the fixed points -/

variable (ht hσ p k K) in
/-- The brackets of the parts of fixed vectors on an orbit of roots of height `a` and on an orbit of
simple roots, for the orbits of the roots `α` and `β` with `Q α β`. -/
def bracketSet (Q : Fin t.numRoots → Fin t.numRoots → Prop) (a : ℤ) : Set (Fin t.numRoots → K) :=
  {w | ∃ α β f g, Q α β ∧ (t.simplyConnectedBase ht).height α = a ∧
    (t.simplyConnectedBase ht).height β = 1 ∧ twistedCoord ht hσ p k K f = f ∧
    twistedCoord ht hσ p k K g = g ∧ w = ChevalleyDatum.layerBracket ht K
      (orbitPart ht hσ K α f) (orbitPart ht hσ K β g)}

theorem twistedCoord_layerBracket (hG : t ≠ G2) {α β : Fin t.numRoots}
    (hα : 0 < (t.simplyConnectedBase ht).height α) (hβ : (t.simplyConnectedBase ht).height β = 1)
    {f g : Fin t.numRoots → K} (hf : twistedCoord ht hσ p k K f = f)
    (hg : twistedCoord ht hσ p k K g = g) :
    twistedCoord ht hσ p k K (ChevalleyDatum.layerBracket ht K (orbitPart ht hσ K α f)
      (orbitPart ht hσ K β g)) = ChevalleyDatum.layerBracket ht K (orbitPart ht hσ K α f)
      (orbitPart ht hσ K β g) := by
  have ha : 1 ≤ (t.simplyConnectedBase ht).height α := hα
  have hx := orbitProd_mem_layer (ht := ht) (hσ := hσ) (K := K) α f
  have hy := orbitProd_mem_layer (ht := ht) (hσ := hσ) (K := K) β g
  rw [hβ] at hy
  have h := ChevalleyDatum.layerCoord_commutatorElement hG ha hx hy
  rw [layerCoord_orbitProd hG ha rfl, layerCoord_orbitProd hG le_rfl hβ] at h
  rw [← h, ← layerCoord_twistedPoints hG _ (ChevalleyDatum.commutatorElement_mem_layer hG ha hx hy),
    map_commutatorElement, twistedPoints_orbitProd horth hα hf,
    twistedPoints_orbitProd horth (by omega) hg]

omit horth in
/-- A root of height more than 1 is the sum of a root and of a simple root. -/
theorem exists_height_root_eq_add {γ : Fin t.numRoots}
    (hγ : 1 < (t.simplyConnectedBase ht).height γ) :
    ∃ α β, (t.simplyConnectedBase ht).height γ = (t.simplyConnectedBase ht).height α + 1 ∧
      (t.simplyConnectedBase ht).height β = 1 ∧ (t.simplyConnectedRootDatum ht).root γ =
        (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β := by
  have := t.isReduced_simplyConnectedRootDatum ht
  obtain ⟨j, hj, i, hi, e⟩ := exists_isPos_root_eq_add_of_notMem_support
    (b := t.simplyConnectedBase ht) (i := γ)
    ((t.simplyConnectedBase ht).isPos_iff.2 (by omega)) (fun h => by
      have := (t.simplyConnectedBase ht).height_one_of_mem_support h
      omega)
  have h1 := (t.simplyConnectedBase ht).height_one_of_mem_support hj
  exact ⟨i, j, h1 ▸ (t.simplyConnectedBase ht).height_add e, h1, e⟩

/-- The coordinates of a fixed point are sums of brackets, for orbits which give each of its
roots. -/
theorem mem_closure_bracketSet [IsAlgClosed K] (hq : 1 < p ^ k) (hs : t.IsSimplyLaced)
    (hG : t ≠ G2) {Q : Fin t.numRoots → Fin t.numRoots → Prop} {a : ℤ} (ha : 1 ≤ a)
    {f : Fin t.numRoots → K} (hf : twistedCoord ht hσ p k K f = f)
    (hsupp : ∀ γ, f γ ≠ 0 → ∃ α β, Q α β ∧ (t.simplyConnectedBase ht).height α = a ∧
      (t.simplyConnectedBase ht).height β = 1 ∧ (t.simplyConnectedRootDatum ht).root γ =
        (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β) :
    f ∈ AddSubgroup.closure (bracketSet ht hσ p k K Q a) := by
  classical
  have hp1 : p ≠ 1 := by rintro rfl; simp at hq
  have hk : k ≠ 0 := by rintro rfl; simp at hq
  have hprime : p.Prime := (expChar_is_prime_or_one K p).resolve_right hp1
  have : Fact p.Prime := ⟨hprime⟩
  have : CharP K p := (expChar_prime_iff K hprime).1 inferInstance
  have htop : Submodule.span K (fixedPoints (twistedCoord ht hσ p k K)) = ⊤ :=
    LinearMap.span_fixedPoints_eq_top_of_injective_iterateFrobenius hk twistedCoord_injective
  refine LinearMap.mem_of_mem_span_of_fixed (F := twistedCoord ht hσ p k K) (fun w hw => ?_)
    (fun c hc w hw => ?_) ?_ hf
  · induction hw using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨α, β, f, g, hQ, hα, hβ, hf, hg, rfl⟩ := hw
      exact twistedCoord_layerBracket horth hG (by omega) hβ hf hg
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | neg x _ hx => rw [map_neg, hx]
  · induction hw using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨α, β, f, g, hQ, hα, hβ, hf, hg, rfl⟩ := hw
      refine AddSubgroup.subset_closure ⟨α, β, c • f, g, hQ, hα, hβ, ?_, hg, ?_⟩
      · rw [LinearMap.map_smulₛₗ, hc, hf]
      · rw [map_smul, ChevalleyDatum.layerBracket_smul_left]
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | neg x _ hx => rw [smul_neg]; exact neg_mem hx
  · set S := Submodule.span K
      (AddSubgroup.closure (bracketSet ht hσ p k K Q a) : Set (Fin t.numRoots → K))
    have key : ∀ α β, Q α β → (t.simplyConnectedBase ht).height α = a →
        (t.simplyConnectedBase ht).height β = 1 → ∀ f g, ChevalleyDatum.layerBracket ht K
          (orbitPart ht hσ K α f) (orbitPart ht hσ K β g) ∈ S := by
      intro α β hQ hα hβ f g
      have hf : f ∈ Submodule.span K (fixedPoints (twistedCoord ht hσ p k K)) := htop ▸ trivial
      have hg : g ∈ Submodule.span K (fixedPoints (twistedCoord ht hσ p k K)) := htop ▸ trivial
      induction hf using Submodule.span_induction with
      | mem f hf =>
        induction hg using Submodule.span_induction with
        | mem g hg =>
          exact Submodule.subset_span
            (AddSubgroup.subset_closure ⟨α, β, f, g, hQ, hα, hβ, hf, hg, rfl⟩)
        | zero => rw [map_zero, ChevalleyDatum.layerBracket_zero_right]; exact zero_mem _
        | add x y _ _ hx hy =>
          rw [map_add, ChevalleyDatum.layerBracket_add_right]; exact add_mem hx hy
        | smul c x _ hx =>
          rw [map_smul, ChevalleyDatum.layerBracket_smul_right]; exact S.smul_mem c hx
      | zero => rw [map_zero, ChevalleyDatum.layerBracket_zero_left]; exact zero_mem _
      | add x y _ _ hx hy =>
        rw [map_add, ChevalleyDatum.layerBracket_add_left]; exact add_mem hx hy
      | smul c x _ hx =>
        rw [map_smul, ChevalleyDatum.layerBracket_smul_left]; exact S.smul_mem c hx
    have hpart : ∀ α (u : K), orbitPart ht hσ K α (Pi.single α u) = Pi.single α u := by
      intro α u
      funext γ
      by_cases h : γ = α
      · subst h
        simp [orbitPart, mem_orbitFinset, Equiv.Perm.SameCycle.refl]
      · simp [orbitPart, Pi.single_eq_of_ne h]
    rw [← Finset.univ_sum_single f]
    refine sum_mem fun γ _ => ?_
    by_cases hγ : f γ = 0
    · rw [hγ, Pi.single_zero]; exact zero_mem _
    obtain ⟨i, j, hQ, h1, h2, e⟩ := hsupp γ hγ
    have hN := structureConstant_ne_zero_of_isSimplyLaced hs K e
    have := key i j hQ h1 h2 (Pi.single i 1)
      (Pi.single j (((t.structureConstant ht i j : ℤ) : K)⁻¹ * f γ))
    rw [hpart, hpart, ChevalleyDatum.layerBracket_single _ _ e, one_mul,
      mul_inv_cancel_left₀ hN] at this
    exact this

/-- The commutator of the elements of two orbits: its coordinates are the bracket. -/
theorem commutatorElement_orbitProd (hG : t ≠ G2) {a : ℤ} (ha : 1 ≤ a) {α β : Fin t.numRoots}
    (hα : (t.simplyConnectedBase ht).height α = a) (hβ : (t.simplyConnectedBase ht).height β = 1)
    {f g : Fin t.numRoots → K} (hf : twistedCoord ht hσ p k K f = f)
    (hg : twistedCoord ht hσ p k K g = g) :
    twistedPoints ht hσ p k K ⁅orbitProd ht hσ K α f, orbitProd ht hσ K β g⁆ =
        ⁅orbitProd ht hσ K α f, orbitProd ht hσ K β g⁆ ∧
      ⁅orbitProd ht hσ K α f, orbitProd ht hσ K β g⁆ ∈ (t.scChevalleyDatum ht).layer K (a + 1) ∧
      ChevalleyDatum.layerCoord hG (by omega : 1 ≤ a + 1)
        ⁅orbitProd ht hσ K α f, orbitProd ht hσ K β g⁆ =
          ChevalleyDatum.layerBracket ht K (orbitPart ht hσ K α f) (orbitPart ht hσ K β g) := by
  have hx := orbitProd_mem_layer (ht := ht) (hσ := hσ) (K := K) α f
  have hy := orbitProd_mem_layer (ht := ht) (hσ := hσ) (K := K) β g
  rw [hα] at hx
  rw [hβ] at hy
  refine ⟨?_, ChevalleyDatum.commutatorElement_mem_layer hG ha hx hy, ?_⟩
  · rw [map_commutatorElement, twistedPoints_orbitProd horth (by omega) hf,
      twistedPoints_orbitProd horth (by omega) hg]
  · rw [ChevalleyDatum.layerCoord_commutatorElement hG ha hx hy, layerCoord_orbitProd hG ha hα,
      layerCoord_orbitProd hG le_rfl hβ]

omit horth in
/-- One step down the layers: a fixed point of a layer is in `L` if `L` contains the fixed points of
the next layer, and fixed points whose coordinates generate those of the given one. -/
theorem mem_of_layerCoord_mem_closure (hG : t ≠ G2)
    {L : Subgroup ((t.scChevalleyDatum ht).points K)} {a : ℤ} (ha : 1 ≤ a + 1)
    {S : Set (Fin t.numRoots → K)}
    (hS : ∀ w ∈ S, ∃ z ∈ L, twistedPoints ht hσ p k K z = z ∧
      z ∈ (t.scChevalleyDatum ht).layer K (a + 1) ∧ ChevalleyDatum.layerCoord hG ha z = w)
    (hL : ∀ g ∈ (t.scChevalleyDatum ht).layer K (a + 1 + 1), twistedPoints ht hσ p k K g = g →
      g ∈ L)
    {g : (t.scChevalleyDatum ht).points K} (hg : g ∈ (t.scChevalleyDatum ht).layer K (a + 1))
    (hF : twistedPoints ht hσ p k K g = g)
    (hmem : ChevalleyDatum.layerCoord hG ha g ∈ AddSubgroup.closure S) : g ∈ L := by
  obtain ⟨z, hzL, hzF, hz, hzg⟩ : ∃ z ∈ L, twistedPoints ht hσ p k K z = z ∧
      z ∈ (t.scChevalleyDatum ht).layer K (a + 1) ∧
      ChevalleyDatum.layerCoord hG ha z = ChevalleyDatum.layerCoord hG ha g := by
    generalize ChevalleyDatum.layerCoord hG ha g = w at hmem
    induction hmem using AddSubgroup.closure_induction with
    | mem w hw => exact hS w hw
    | zero => exact ⟨1, one_mem _, map_one _, one_mem _, ChevalleyDatum.layerCoord_one hG ha⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, h1, h2, h3, rfl⟩ := hx
      obtain ⟨v, h1', h2', h3', rfl⟩ := hy
      exact ⟨u * v, mul_mem h1 h1', by rw [map_mul, h2, h2'], mul_mem h3 h3',
        ChevalleyDatum.layerCoord_mul hG ha h3 h3'⟩
    | neg x _ hx =>
      obtain ⟨u, h1, h2, h3, rfl⟩ := hx
      exact ⟨u⁻¹, inv_mem h1, by rw [map_inv, h2], inv_mem h3,
        ChevalleyDatum.layerCoord_inv hG ha h3⟩
  have h1 : z⁻¹ * g ∈ (t.scChevalleyDatum ht).layer K (a + 1 + 1) := by
    rw [← ChevalleyDatum.layerCoord_eq_zero_iff hG ha (mul_mem (inv_mem hz) hg),
      ChevalleyDatum.layerCoord_mul hG ha (inv_mem hz) hg,
      ChevalleyDatum.layerCoord_inv hG ha hz, hzg, neg_add_cancel]
  simpa using mul_mem hzL (hL _ h1 (by rw [map_mul, map_inv, hzF, hF]))

/-- A subgroup contains the fixed points of a layer if it contains elements whose coordinates are
the brackets, from this layer on. -/
theorem mem_of_mem_layer_succ [IsAlgClosed K] (hq : 1 < p ^ k) (hs : t.IsSimplyLaced)
    (hG : t ≠ G2) {L : Subgroup ((t.scChevalleyDatum ht).points K)} {a₀ : ℤ} (ha₀ : 1 ≤ a₀)
    (hL : ∀ a (ha : a₀ ≤ a), ∀ w ∈ bracketSet ht hσ p k K (fun _ _ => True) a, ∃ z ∈ L,
      twistedPoints ht hσ p k K z = z ∧ z ∈ (t.scChevalleyDatum ht).layer K (a + 1) ∧
        ChevalleyDatum.layerCoord hG (by omega : 1 ≤ a + 1) z = w)
    {g : (t.scChevalleyDatum ht).points K} (hg : g ∈ (t.scChevalleyDatum ht).layer K (a₀ + 1))
    (hF : twistedPoints ht hσ p k K g = g) : g ∈ L := by
  obtain ⟨N, hN⟩ : ∃ N, (t.scChevalleyDatum ht).layer K N = ⊥ := by
    obtain ⟨M, hM⟩ := (Set.finite_range (t.simplyConnectedBase ht).height).bddAbove
    exact ⟨M + 1, ChevalleyDatum.layer_eq_bot fun γ => Int.lt_add_one_iff.2 (hM ⟨γ, rfl⟩)⟩
  suffices ∀ (n : ℕ) (a : ℤ), a₀ ≤ a → N - a ≤ n → ∀ g ∈ (t.scChevalleyDatum ht).layer K (a + 1),
      twistedPoints ht hσ p k K g = g → g ∈ L from
    this (N - a₀).toNat a₀ le_rfl (by omega) g hg hF
  intro n
  induction n with
  | zero =>
    intro a _ hN' g hg _
    have := ChevalleyDatum.layer_mono (h := N) (by omega) hg
    rw [hN, Subgroup.mem_bot] at this
    exact this ▸ one_mem _
  | succ n ih =>
    intro a ha hN' g hg hF
    have ha' : 1 ≤ a + 1 := by omega
    refine mem_of_layerCoord_mem_closure hG ha' (hL a ha)
      (ih (a + 1) (by omega) (by push_cast at hN'; omega)) hg hF
      (mem_closure_bracketSet horth hq hs hG (ha₀.trans ha)
        (by rw [← layerCoord_twistedPoints (hσ := hσ) (p := p) (k := k) hG ha' hg, hF])
        fun γ hγ => ?_)
    have h1 : (t.simplyConnectedBase ht).height γ = a + 1 := by
      by_contra h
      exact hγ (ChevalleyDatum.layerCoord_apply_eq_zero hG ha' g h)
    obtain ⟨α, β, h2, h3, e⟩ := exists_height_root_eq_add (ht := ht) (γ := γ) (by omega)
    exact ⟨α, β, trivial, by omega, h3, e⟩

/-! ### The commutators in a subgroup of index at most 2 -/

/-- A bracket of fixed vectors gives the coordinates of a commutator of two elements of `T`. -/
theorem exists_mem_layerCoord_eq_layerBracket (hG : t ≠ G2)
    {T L : Subgroup ((t.scChevalleyDatum ht).points K)}
    (hT : ∀ x ∈ (t.scChevalleyDatum ht).layer K 1, twistedPoints ht hσ p k K x = x → x ∉ T →
      ∀ y ∈ (t.scChevalleyDatum ht).layer K 1, twistedPoints ht hσ p k K y = y → y ∉ T →
        x * y ∈ T)
    (hL : ⁅T, T⁆ ≤ L)
    (hT' : (∀ x ∈ (t.scChevalleyDatum ht).layer K 1, twistedPoints ht hσ p k K x = x → x ∈ T) ∨
      ∃ s : K, iterateFrobenius K p k s = s ∧ s ≠ 0 ∧ 1 + s ≠ 0)
    {a : ℤ} (ha : 1 ≤ a) {w : Fin t.numRoots → K}
    (hw : w ∈ bracketSet ht hσ p k K (fun _ _ => True) a) :
    ∃ z ∈ L, twistedPoints ht hσ p k K z = z ∧ z ∈ (t.scChevalleyDatum ht).layer K (a + 1) ∧
      ChevalleyDatum.layerCoord hG (by omega : 1 ≤ a + 1) z = w := by
  obtain ⟨α, β, f, g, hQ, hα, hβ, hf, hg, rfl⟩ := hw
  -- the elements of the two orbits
  have hfix : ∀ {f : Fin t.numRoots → K}, twistedCoord ht hσ p k K f = f → ∀ c : K,
      iterateFrobenius K p k c = c → twistedCoord ht hσ p k K (c • f) = c • f := by
    intro f hf c hc
    rw [LinearMap.map_smulₛₗ, hc, hf]
  have hpt : ∀ {α : Fin t.numRoots} {f : Fin t.numRoots → K},
      1 ≤ (t.simplyConnectedBase ht).height α → twistedCoord ht hσ p k K f = f → ∀ c : K,
      iterateFrobenius K p k c = c →
        orbitProd ht hσ K α (c • f) ∈ (t.scChevalleyDatum ht).layer K 1 ∧
        twistedPoints ht hσ p k K (orbitProd ht hσ K α (c • f)) = orbitProd ht hσ K α (c • f) :=
    fun h hf c hc => ⟨ChevalleyDatum.layer_mono h (orbitProd_mem_layer _ _),
      twistedPoints_orbitProd horth h (hfix hf c hc)⟩
  have hex : ∀ {α : Fin t.numRoots} {f : Fin t.numRoots → K},
      1 ≤ (t.simplyConnectedBase ht).height α → twistedCoord ht hσ p k K f = f →
      ∃ s : K, iterateFrobenius K p k s = s ∧ s ≠ 0 ∧ orbitProd ht hσ K α (s • f) ∈ T := by
    intro α f h hf
    rcases hT' with hT' | ⟨s, hs, hs0, hs1⟩
    · exact ⟨1, map_one _, one_ne_zero, hT' _ (hpt h hf 1 (map_one _)).1 (hpt h hf 1 (map_one _)).2⟩
    · by_contra! hc
      refine hc (1 + s) (by rw [map_add, map_one, hs]) hs1 ?_
      rw [add_smul, orbitProd_add horth]
      exact hT _ (hpt h hf 1 (map_one _)).1 (hpt h hf 1 (map_one _)).2
        (hc 1 (map_one _) one_ne_zero) _ (hpt h hf s hs).1 (hpt h hf s hs).2 (hc s hs hs0)
  have hα1 : 1 ≤ (t.simplyConnectedBase ht).height α := by omega
  have hβ1 : 1 ≤ (t.simplyConnectedBase ht).height β := by omega
  -- the commutator of two such elements
  have hcomm : ∀ c d : K, iterateFrobenius K p k c = c → iterateFrobenius K p k d = d → c * d = 1 →
      ⁅orbitProd ht hσ K α (c • f), orbitProd ht hσ K β (d • g)⁆ ∈ L →
      ∃ z ∈ L, twistedPoints ht hσ p k K z = z ∧ z ∈ (t.scChevalleyDatum ht).layer K (a + 1) ∧
        ChevalleyDatum.layerCoord hG (by omega : 1 ≤ a + 1) z = ChevalleyDatum.layerBracket ht K
          (orbitPart ht hσ K α f) (orbitPart ht hσ K β g) := by
    intro c d hc hd hcd hmem
    obtain ⟨h1, h2, h3⟩ := commutatorElement_orbitProd horth hG ha hα hβ (hfix hf c hc)
      (hfix hg d hd)
    refine ⟨_, hmem, h1, h2, h3.trans ?_⟩
    rw [map_smul, map_smul, ChevalleyDatum.layerBracket_smul_left,
      ChevalleyDatum.layerBracket_smul_right, smul_smul, hcd, one_smul]
  by_cases hall : ∀ c : K, iterateFrobenius K p k c = c → orbitProd ht hσ K β (c • g) ∈ T
  · obtain ⟨s, hs, hs0, hsT⟩ := hex hα1 hf
    have hs' : iterateFrobenius K p k s⁻¹ = s⁻¹ := by rw [map_inv₀, hs]
    exact hcomm s s⁻¹ hs hs' (mul_inv_cancel₀ hs0)
      (hL (Subgroup.commutator_mem_commutator hsT (hall _ hs')))
  · push Not at hall
    obtain ⟨c, hc, hcT⟩ := hall
    obtain ⟨s, hs, hs0, hsT⟩ := hex hβ1 hg
    have hs' : iterateFrobenius K p k s⁻¹ = s⁻¹ := by rw [map_inv₀, hs]
    refine hcomm s⁻¹ s hs' hs (inv_mul_cancel₀ hs0) ?_
    by_cases hx : orbitProd ht hσ K α (s⁻¹ • f) ∈ T
    · exact hL (Subgroup.commutator_mem_commutator hx hsT)
    · have h1 := hT _ (hpt hα1 hf _ hs').1 (hpt hα1 hf _ hs').2 hx _ (hpt hβ1 hg c hc).1
        (hpt hβ1 hg c hc).2 hcT
      have h2 := hL (Subgroup.commutator_mem_commutator h1 hsT)
      have h3 := (commute_orbitProd (ht := ht) (hσ := hσ) (K := K) horth β (c • g) (s • g)).eq
      have h4 : ∀ {G : Type v} [Group G] (x y z : G), y * z = z * y → ⁅x * y, z⁆ = ⁅x, z⁆ := by
        intro G _ x y z h
        rw [commutatorElement_def, commutatorElement_def, mul_assoc x y z, h]
        group
      rwa [h4 _ _ _ h3] at h2

/-- Let `T` be a subgroup of index at most 2 in the fixed points of the positive unipotent group,
all of them if the field has only two elements. A subgroup that contains the commutators of `T`
contains the fixed points in the product of the positive root groups that are not simple. -/
theorem mem_of_mem_layer_two [IsAlgClosed K] (hq : 1 < p ^ k) (hs : t.IsSimplyLaced)
    (hG : t ≠ G2) {T L : Subgroup ((t.scChevalleyDatum ht).points K)}
    (hT : ∀ x ∈ (t.scChevalleyDatum ht).layer K 1, twistedPoints ht hσ p k K x = x → x ∉ T →
      ∀ y ∈ (t.scChevalleyDatum ht).layer K 1, twistedPoints ht hσ p k K y = y → y ∉ T →
        x * y ∈ T)
    (hL : ⁅T, T⁆ ≤ L)
    (hT' : (∀ x ∈ (t.scChevalleyDatum ht).layer K 1, twistedPoints ht hσ p k K x = x → x ∈ T) ∨
      ∃ s : K, iterateFrobenius K p k s = s ∧ s ≠ 0 ∧ 1 + s ≠ 0)
    {g : (t.scChevalleyDatum ht).points K} (hg : g ∈ (t.scChevalleyDatum ht).layer K 2)
    (hF : twistedPoints ht hσ p k K g = g) : g ∈ L :=
  mem_of_mem_layer_succ horth hq hs hG le_rfl (fun _ ha _ hw =>
    exists_mem_layerCoord_eq_layerBracket horth hG hT hL hT' ha hw) hg hF

end Orthogonal

end TauCeti.DynkinType
