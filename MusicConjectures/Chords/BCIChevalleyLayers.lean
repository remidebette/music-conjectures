module

public import MusicConjectures.Chords.BCIChevalleyNonsimple
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.OrderedProduct
public import TauCeti.Algebra.Group.Subgroup.OrderedProduct
public import TauCeti.GroupTheory.Commutator.Basic

/-!
# The layers of the unipotent group of a Chevalley group

Let `U` be the product of the positive root groups of a Chevalley group over a field `K`, of a type
which is not `G₂`. The *layer* of `h ≥ 1` is the product `U_h` of the root groups of the roots of
height at least `h`. The quotient `U_h / U_(h+1)` is commutative, with one coordinate in `K` for
each root of height `h`: `ChevalleyDatum.layerCoord` gives these coordinates, as a function on the
roots which is 0 on the other heights.

* `layerCoord_mul`, `layerCoord_eq_zero_iff`: a homomorphism on `U_h`, with kernel `U_(h+1)`.
* `layerCoord_commutatorElement`: the coordinates of a commutator of `x` in `U_a` and `y` in `U_1`
  are a bilinear function of those of `x` and `y`, `ChevalleyDatum.layerBracket`, with the
  structure constants as coefficients.

R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, American Mathematical
Society, 2016, §3; R. W. Carter, *Simple Groups of Lie Type*, Wiley, 1972, §§5.2-5.3.
-/

@[expose] public section

open Multiplicative
open scoped commutatorElement

namespace TauCeti.DynkinType.ChevalleyDatum

universe v

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht) (K : Type v) [Field K]

/-- The product of the root groups of the roots of height at least `h`. -/
noncomputable def layer (h : ℤ) : Subgroup (D.points K) :=
  D.subsystemPoints {γ | h ≤ (t.simplyConnectedBase ht).height γ} K

variable {D K}

theorem rootSubgroupPoints_mem_layer {h : ℤ} {γ : Fin t.numRoots}
    (hγ : h ≤ (t.simplyConnectedBase ht).height γ) (u : Multiplicative K) :
    D.rootSubgroupPoints γ K u ∈ D.layer K h :=
  D.rootSubgroupPoints_mem_subsystemPoints K hγ u

theorem layer_mono {h h' : ℤ} (hh : h ≤ h') : D.layer K h' ≤ D.layer K h :=
  D.subsystemPoints_mono (fun _ hγ => hh.trans hγ) K

theorem mem_posRoots_iff_height_pos {γ : Fin t.numRoots} :
    γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) ↔
      0 < (t.simplyConnectedBase ht).height γ := by
  rw [t.posRoots_rationalRootSystem ht, mem_posRoots, RootPairing.Base.isPos_iff]

theorem layer_one : D.layer K 1 = D.positivePoints K := by
  rw [layer, D.positivePoints_def]
  congr 1
  ext γ
  rw [mem_posRoots_iff_height_pos]
  exact Iff.rfl

theorem add_ne_zero_of_height_pos {α β : Fin t.numRoots}
    (hα : 0 < (t.simplyConnectedBase ht).height α) (hβ : 0 < (t.simplyConnectedBase ht).height β) :
    (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ≠ 0 := by
  intro h0
  have h1 := (t.weightDegree_root_pos_iff ht (γ := α)).2 (mem_posRoots_iff_height_pos.2 hα)
  have h2 := (t.weightDegree_root_pos_iff ht (γ := β)).2 (mem_posRoots_iff_height_pos.2 hβ)
  have := congrArg (t.weightDegree ht) h0
  rw [map_add, map_zero] at this
  linarith

/-- The formula for the commutators of two root groups, modulo the next layer. -/
theorem exists_commutatorElement_eq_mul (hG : t ≠ G2) {α β γ : Fin t.numRoots}
    (hα : 0 < (t.simplyConnectedBase ht).height α) (hβ : 0 < (t.simplyConnectedBase ht).height β)
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β) (u v : K) :
    ∃ n ∈ D.layer K ((t.simplyConnectedBase ht).height γ + 1),
      ⁅D.rootSubgroupPoints α K (ofAdd u), D.rootSubgroupPoints β K (ofAdd v)⁆ =
        D.rootSubgroupPoints γ K (ofAdd ((t.structureConstant ht α β : K) * (u * v))) * n := by
  let _ := t.isReduced_simplyConnectedRootDatum ht
  refine D.exists_commutatorElement_eq K hG hγ (fun δ hδ w => ?_) u v
  refine rootSubgroupPoints_mem_layer ?_ w
  rcases hδ with hδ | hδ <;>
  · have := (t.simplyConnectedBase ht).height_add hδ
    omega

theorem commutatorElement_rootSubgroupPoints_mem_layer (hG : t ≠ G2) {α β : Fin t.numRoots}
    (hα : 0 < (t.simplyConnectedBase ht).height α) (hβ : 0 < (t.simplyConnectedBase ht).height β)
    (u v : Multiplicative K) :
    ⁅D.rootSubgroupPoints α K u, D.rootSubgroupPoints β K v⁆ ∈
      D.layer K ((t.simplyConnectedBase ht).height α + (t.simplyConnectedBase ht).height β) := by
  let _ := t.isReduced_simplyConnectedRootDatum ht
  by_cases h : (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∈
      Set.range (t.simplyConnectedRootDatum ht).root
  · obtain ⟨γ, hγ⟩ := h
    have hh := (t.simplyConnectedBase ht).height_add hγ
    obtain ⟨n, hn, e⟩ := exists_commutatorElement_eq_mul (D := D) hG hα hβ hγ u.toAdd v.toAdd
    rw [ofAdd_toAdd, ofAdd_toAdd] at e
    rw [e]
    exact mul_mem (rootSubgroupPoints_mem_layer hh.ge _) (layer_mono (by omega) hn)
  · have := (D.commute_rootSubgroup h (add_ne_zero_of_height_pos hα hβ) K u.toAdd
      v.toAdd).commutator_eq
    rw [ofAdd_toAdd, ofAdd_toAdd] at this
    rw [this]
    exact one_mem _

theorem layer_eq_closure (h : ℤ) : D.layer K h =
    Subgroup.closure {g | ∃ γ, h ≤ (t.simplyConnectedBase ht).height γ ∧
      ∃ u, D.rootSubgroupPoints γ K u = g} := by
  refine le_antisymm (D.subsystemPoints_le_iff.2 fun γ hγ u =>
    Subgroup.subset_closure ⟨γ, hγ, u, rfl⟩) ((Subgroup.closure_le _).2 ?_)
  rintro _ ⟨γ, hγ, u, rfl⟩
  exact rootSubgroupPoints_mem_layer hγ u

theorem layer_le_normalizer (hG : t ≠ G2) {a h : ℤ} (ha : 1 ≤ a) (hh : 1 ≤ h) :
    D.layer K a ≤ Subgroup.normalizer (D.layer K h : Set (D.points K)) := by
  rw [layer, D.subsystemPoints_eq_iSup]
  refine iSup₂_le fun α hα => ?_
  replace hα : a ≤ (t.simplyConnectedBase ht).height α := hα
  rw [layer_eq_closure (D := D) h, Subgroup.le_normalizer_closure_iff, ← layer_eq_closure]
  rintro _ ⟨u, rfl⟩ _ ⟨β, hβ, v, rfl⟩
  have h1 := layer_mono (D := D) (K := K) (by omega : h ≤ (t.simplyConnectedBase ht).height α +
    (t.simplyConnectedBase ht).height β)
    (commutatorElement_rootSubgroupPoints_mem_layer hG (by omega) (by omega) u v)
  have h2 := mul_mem h1 (rootSubgroupPoints_mem_layer hβ v)
  rwa [commutatorElement_def, inv_mul_cancel_right] at h2

theorem commutator_layer_le (hG : t ≠ G2) {a b : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ⁅D.layer K a, D.layer K b⁆ ≤ D.layer K (a + b) := by
  have h1 := layer_le_normalizer (D := D) (K := K) hG ha (by omega : 1 ≤ a + b)
  have h2 := layer_le_normalizer (D := D) (K := K) hG hb (by omega : 1 ≤ a + b)
  rw [layer_eq_closure a] at h1 ⊢
  rw [layer_eq_closure b] at h2 ⊢
  refine commutator_closure_closure_le h1 h2 ?_
  rintro _ ⟨α, hα, u, rfl⟩ _ ⟨β, hβ, v, rfl⟩
  exact layer_mono (by omega)
    (commutatorElement_rootSubgroupPoints_mem_layer hG (by omega) (by omega) u v)

theorem layer_eq_bot {h : ℤ} (hh : ∀ γ, (t.simplyConnectedBase ht).height γ < h) :
    D.layer K h = ⊥ := by
  rw [layer, show {γ | h ≤ (t.simplyConnectedBase ht).height γ} = ∅ from
    Set.eq_empty_of_forall_notMem fun γ hγ => (not_le.2 (hh γ)) hγ, D.subsystemPoints_empty]

/-- The elements of a layer are ordered products. -/
theorem exists_list_prod_of_mem_layer (hG : t ≠ G2) {h : ℤ} (hh : 1 ≤ h) {l : List (Fin t.numRoots)}
    (hl : l.Nodup) (hlh : ∀ γ, γ ∈ l ↔ h ≤ (t.simplyConnectedBase ht).height γ) {g : D.points K}
    (hg : g ∈ D.layer K h) :
    ∃ u : Fin t.numRoots → K, (l.map fun γ => D.rootSubgroupPoints γ K (ofAdd (u γ))).prod = g := by
  classical
  have hS : D.layer K h = ⨆ γ ∈ l.toFinset, (D.rootSubgroupPoints γ K).range := by
    simp only [layer, D.subsystemPoints_eq_iSup, List.mem_toFinset, hlh, Set.mem_ofPred_eq]
  rw [hS] at hg
  refine (mem_biSup_range_iff_exists_list_prod_map
    (ht := fun γ => (t.simplyConnectedBase ht).height γ) (fun r hr s hs _ => ?_) hl
      fun γ => List.mem_toFinset.symm).1 hg
  rw [List.mem_toFinset, hlh] at hr hs
  refine Subgroup.commutator_le.2 fun _ ⟨u, hu⟩ _ ⟨v, hv⟩ => ?_
  subst hu hv
  have h1 := commutatorElement_rootSubgroupPoints_mem_layer (D := D) hG
    (by omega : 0 < (t.simplyConnectedBase ht).height r)
    (by omega : 0 < (t.simplyConnectedBase ht).height s) u v
  rw [layer, D.subsystemPoints_eq_iSup] at h1
  revert h1
  generalize ⁅D.rootSubgroupPoints r K u, D.rootSubgroupPoints s K v⁆ = c
  revert c
  change _ ≤ (_ : Subgroup (D.points K))
  refine iSup₂_le fun γ hγ => ?_
  replace hγ : _ ≤ (t.simplyConnectedBase ht).height γ := hγ
  refine le_iSup₂_of_le γ (Finset.mem_filter.2 ⟨?_, ?_⟩) le_rfl
  · rw [List.mem_toFinset, hlh]; omega
  · rw [max_lt_iff]; omega

/-- If a product of elements of the root groups of height `h`, in a given order, is in the next
layer, they are 1. -/
theorem eq_zero_of_list_prod_mem_layer (hG : t ≠ G2) {h : ℤ} (hh : 1 ≤ h)
    {l : List (Fin t.numRoots)} (hl : l.Nodup)
    (hlh : ∀ γ ∈ l, (t.simplyConnectedBase ht).height γ = h) {u : Fin t.numRoots → K}
    (hu : (l.map fun γ => D.rootSubgroupPoints γ K (ofAdd (u γ))).prod ∈ D.layer K (h + 1)) :
    ∀ γ ∈ l, u γ = 0 := by
  classical
  let l' := (Finset.univ.filter fun γ => h + 1 ≤ (t.simplyConnectedBase ht).height γ).toList
  have hl' (γ) : γ ∈ l' ↔ h + 1 ≤ (t.simplyConnectedBase ht).height γ := by simp [l']
  obtain ⟨w, hw⟩ := exists_list_prod_of_mem_layer hG (by omega) (Finset.nodup_toList _) hl' hu
  have hdisj : ∀ γ ∈ l, γ ∉ l' := fun γ hγ hγ' => by
    rw [hl', hlh γ hγ] at hγ'
    omega
  have hn : (l ++ l').Nodup :=
    List.nodup_append.2 ⟨hl, Finset.nodup_toList _, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  have h1 : ((l ++ l').map fun γ => D.rootSubgroupPoints γ K
      (ofAdd (if γ ∈ l then u γ else 0))).prod =
      ((l ++ l').map fun γ => D.rootSubgroupPoints γ K
        (ofAdd (if γ ∈ l then 0 else w γ))).prod := by
    rw [List.map_append, List.map_append, List.prod_append, List.prod_append]
    rw [List.prod_eq_one (l := l'.map _), mul_one,
      List.prod_eq_one
        (l := l.map fun γ => D.rootSubgroupPoints γ K (ofAdd (if γ ∈ l then 0 else _))),
      one_mul]
    · rw [List.map_congr_left (g := fun γ => D.rootSubgroupPoints γ K (ofAdd (u γ)))
        fun γ hγ => by rw [ite_eq_left hγ]]
      rw [← hw]
      exact congrArg List.prod (List.map_congr_left fun γ hγ => by
        rw [ite_eq_right fun h => hdisj γ h hγ])
    · intro x hx
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hx
      rw [ite_eq_left hγ, ofAdd_zero, map_one]
    · intro x hx
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hx
      rw [ite_eq_right fun h => hdisj γ h hγ, ofAdd_zero, map_one]
  have h2 := (D.list_prod_map_rootSubgroupPoints_inj K hn (fun γ hγ => by
    rw [mem_posRoots_iff_height_pos]
    rcases List.mem_append.1 hγ with hγ | hγ
    · rw [hlh γ hγ]; omega
    · rw [hl'] at hγ; omega)).1 h1
  intro γ hγ
  have := h2 γ (List.mem_append_left _ hγ)
  rwa [ite_eq_left hγ, ite_eq_left hγ] at this

/-! ### The coordinates -/

section Coord

variable (D K) in
/-- The next layer, as a subgroup of a layer. -/
noncomputable abbrev nextLayer (h : ℤ) : Subgroup (D.layer K h) :=
  (D.layer K (h + 1)).subgroupOf (D.layer K h)

theorem normal_nextLayer (hG : t ≠ G2) {h : ℤ} (hh : 1 ≤ h) : (D.nextLayer K h).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer (layer_le_normalizer hG hh (by omega))

theorem exists_layerCoord (hG : t ≠ G2) {h : ℤ} (hh : 1 ≤ h) :
    ∃ f : D.layer K h →* Multiplicative (Fin t.numRoots → K), f.ker = D.nextLayer K h ∧
      ∀ γ (hγ : h ≤ (t.simplyConnectedBase ht).height γ) (u : K),
        (f ⟨D.rootSubgroupPoints γ K (ofAdd u), rootSubgroupPoints_mem_layer hγ _⟩).toAdd =
          if (t.simplyConnectedBase ht).height γ = h then Pi.single γ u else 0 := by
  classical
  have := normal_nextLayer (D := D) (K := K) hG hh
  have hcomm (x y : D.layer K h ⧸ D.nextLayer K h) : x * y = y * x := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    refine QuotientGroup.commute_mk_iff.2 ?_
    exact layer_mono (by omega) (commutator_layer_le hG hh hh
      (Subgroup.commutator_mem_commutator x.2 y.2))
  let _ : CommGroup (D.layer K h ⧸ D.nextLayer K h) := { mul_comm := hcomm }
  let ι := {γ : Fin t.numRoots // (t.simplyConnectedBase ht).height γ = h}
  let χ (γ : ι) : Multiplicative K →* D.layer K h :=
    (D.rootSubgroupPoints γ.1 K).codRestrict _ fun u => rootSubgroupPoints_mem_layer γ.2.ge u
  let φ : (ι → Multiplicative K) →* D.layer K h ⧸ D.nextLayer K h :=
    ∏ γ : ι, ((QuotientGroup.mk' (D.nextLayer K h)).comp (χ γ)).comp (Pi.evalMonoidHom _ γ)
  have hφ (u : ι → Multiplicative K) :
      φ u = ∏ γ, QuotientGroup.mk' (D.nextLayer K h) (χ γ (u γ)) := by
    simp [φ, MonoidHom.finsetProd_apply]
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro u hu
    let l : List ι := Finset.univ.toList
    let w : Fin t.numRoots → K := fun γ =>
      if hγ : (t.simplyConnectedBase ht).height γ = h then (u ⟨γ, hγ⟩).toAdd else 0
    have h1 : ((l.map Subtype.val).map fun γ => D.rootSubgroupPoints γ K (ofAdd (w γ))).prod ∈
        D.layer K (h + 1) := by
      rw [hφ, ← Finset.prod_map_toList] at hu
      have h2 : (l.map fun γ => QuotientGroup.mk' (D.nextLayer K h) (χ γ (u γ))).prod =
          QuotientGroup.mk' (D.nextLayer K h) (l.map fun γ => χ γ (u γ)).prod := by
        rw [map_list_prod, List.map_map]; rfl
      rw [h2, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
        SubmonoidClass.coe_list_prod, List.map_map] at hu
      convert hu using 2
      rw [List.map_map]
      refine List.map_congr_left fun γ _ => ?_
      simp [w, γ.2, χ]
    have h2 := eq_zero_of_list_prod_mem_layer hG hh
      ((Finset.nodup_toList _).map Subtype.val_injective) (fun γ hγ => by
        obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hγ
        exact γ.2) h1
    funext γ
    have := h2 γ (List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ γ)))
    simpa [w, γ.2] using this
  have hroot (γ) (hγ : h ≤ (t.simplyConnectedBase ht).height γ) (u : K) :
      QuotientGroup.mk' (D.nextLayer K h)
        ⟨D.rootSubgroupPoints γ K (ofAdd u), rootSubgroupPoints_mem_layer hγ _⟩ =
      φ (if hγ' : (t.simplyConnectedBase ht).height γ = h then
        Pi.mulSingle ⟨γ, hγ'⟩ (ofAdd u) else 1) := by
    split_ifs with hγ'
    · rw [hφ, Finset.prod_eq_single ⟨γ, hγ'⟩]
      · rw [Pi.mulSingle_eq_same]; rfl
      · intro δ _ hδ
        rw [Pi.mulSingle_eq_of_ne hδ, map_one, map_one]
      · simp
    · rw [map_one, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact rootSubgroupPoints_mem_layer (by omega) _
  have hsurj : Function.Surjective φ := by
    intro x
    obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk'_surjective _ x
    rw [← MonoidHom.mem_range]
    have hg' := hg
    rw [layer_eq_closure] at hg'
    induction hg' using Subgroup.closure_induction with
    | mem g hg' =>
      obtain ⟨γ, hγ, u, rfl⟩ := hg'
      exact ⟨_, (hroot γ hγ u.toAdd).symm⟩
    | one => exact ⟨1, (map_one _).trans (map_one (QuotientGroup.mk' (D.nextLayer K h))).symm⟩
    | mul x y hx hy ihx ihy =>
      rw [← layer_eq_closure] at hx hy
      have := mul_mem (ihx hx) (ihy hy)
      rwa [← map_mul] at this
    | inv x hx ihx =>
      rw [← layer_eq_closure] at hx
      have := inv_mem (ihx hx)
      rwa [← map_inv] at this
  let e := MulEquiv.ofBijective φ ⟨hinj, hsurj⟩
  let ext : (ι → Multiplicative K) →* Multiplicative (Fin t.numRoots → K) :=
    { toFun u := ofAdd fun γ =>
        if hγ : (t.simplyConnectedBase ht).height γ = h then (u ⟨γ, hγ⟩).toAdd else 0
      map_one' := by
        apply toAdd.injective
        funext γ
        simp
      map_mul' u v := by
        apply toAdd.injective
        funext γ
        by_cases hγ : (t.simplyConnectedBase ht).height γ = h <;> simp [hγ] }
  have hext : Function.Injective ext := by
    intro u v huv
    funext γ
    have := congrFun (toAdd.injective.eq_iff.2 huv) γ.1
    simpa [ext, γ.2] using this
  refine ⟨(ext.comp e.symm.toMonoidHom).comp (QuotientGroup.mk' _), ?_, fun γ hγ u => ?_⟩
  · ext x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply,
      map_eq_one_iff ext hext]
    exact (map_eq_one_iff e.symm e.symm.injective).trans (QuotientGroup.eq_one_iff x)
  · rw [MonoidHom.comp_apply, hroot γ hγ u, MonoidHom.comp_apply]
    have : e.symm.toMonoidHom (φ (if hγ' : (t.simplyConnectedBase ht).height γ = h then
        Pi.mulSingle ⟨γ, hγ'⟩ (ofAdd u) else 1)) = _ := e.symm_apply_apply _
    rw [this]
    funext δ
    by_cases hγ' : (t.simplyConnectedBase ht).height γ = h
    · rw [dite_eq_left hγ', ite_eq_left hγ']
      by_cases hδ : δ = γ
      · subst hδ; simp [ext, hγ']
      · rw [Pi.single_eq_of_ne hδ]
        by_cases hδ' : (t.simplyConnectedBase ht).height δ = h
        · simp only [ext, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, hδ', dite_true]
          rw [Pi.mulSingle_eq_of_ne fun h => hδ (congrArg Subtype.val h), toAdd_one]
        · simp [ext, hδ']
    · rw [dite_eq_right hγ', ite_eq_right hγ', map_one, toAdd_one]

open Classical in
/-- The coordinates of an element of `U_h`, modulo `U_(h+1)`, on the roots of height `h`. It is 0 on
the other roots, and for an element which is not in `U_h`. -/
noncomputable def layerCoord (hG : t ≠ G2) {h : ℤ} (hh : 1 ≤ h) (g : D.points K) :
    Fin t.numRoots → K :=
  if hg : g ∈ D.layer K h then ((exists_layerCoord hG hh).choose ⟨g, hg⟩).toAdd else 0

variable (hG : t ≠ G2) {h : ℤ} (hh : 1 ≤ h)

theorem layerCoord_of_mem {g : D.points K} (hg : g ∈ D.layer K h) :
    layerCoord hG hh g = ((exists_layerCoord hG hh).choose ⟨g, hg⟩).toAdd := dite_eq_left hg

theorem layerCoord_mul {x y : D.points K} (hx : x ∈ D.layer K h) (hy : y ∈ D.layer K h) :
    layerCoord hG hh (x * y) = layerCoord hG hh x + layerCoord hG hh y := by
  rw [layerCoord_of_mem hG hh hx, layerCoord_of_mem hG hh hy,
    layerCoord_of_mem hG hh (mul_mem hx hy), ← toAdd_mul, ← map_mul]
  rfl

theorem layerCoord_one : layerCoord hG hh (1 : D.points K) = 0 := by
  rw [layerCoord_of_mem hG hh (one_mem _), toAdd_eq_zero]
  exact map_one _

theorem layerCoord_inv {x : D.points K} (hx : x ∈ D.layer K h) :
    layerCoord hG hh x⁻¹ = -layerCoord hG hh x := by
  have := layerCoord_mul hG hh hx (inv_mem hx)
  rw [mul_inv_cancel, layerCoord_one] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem layerCoord_eq_zero_iff {g : D.points K} (hg : g ∈ D.layer K h) :
    layerCoord hG hh g = 0 ↔ g ∈ D.layer K (h + 1) := by
  rw [layerCoord_of_mem hG hh hg, toAdd_eq_zero, ← MonoidHom.mem_ker,
    (exists_layerCoord hG hh).choose_spec.1]
  exact Iff.rfl

theorem layerCoord_rootSubgroupPoints {γ : Fin t.numRoots}
    (hγ : h ≤ (t.simplyConnectedBase ht).height γ) (u : K) :
    layerCoord hG hh (D.rootSubgroupPoints γ K (ofAdd u)) =
      if (t.simplyConnectedBase ht).height γ = h then Pi.single γ u else 0 := by
  rw [layerCoord_of_mem hG hh (rootSubgroupPoints_mem_layer hγ _)]
  exact (exists_layerCoord hG hh).choose_spec.2 γ hγ u

/-- To prove a property of the elements of a layer. -/
theorem layer_induction {h : ℤ} {p : ∀ x : D.points K, x ∈ D.layer K h → Prop}
    (root : ∀ γ (hγ : h ≤ (t.simplyConnectedBase ht).height γ) (u : K),
      p (D.rootSubgroupPoints γ K (ofAdd u)) (rootSubgroupPoints_mem_layer hγ _))
    (one : p 1 (one_mem _))
    (mul : ∀ x hx y hy, p x hx → p y hy → p (x * y) (mul_mem hx hy)) {x : D.points K}
    (hx : x ∈ D.layer K h) : p x hx := by
  suffices ∃ (h1 : x ∈ D.layer K h) (h2 : x⁻¹ ∈ D.layer K h), p x h1 ∧ p x⁻¹ h2 from
    this.choose_spec.choose_spec.1
  rw [layer_eq_closure] at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨γ, hγ, u, rfl⟩ := hx
    have h1 := root γ hγ (u⁻¹).toAdd
    have h2 := rootSubgroupPoints_mem_layer (D := D) hγ u⁻¹
    simp only [ofAdd_toAdd, map_inv] at h1 h2
    exact ⟨_, h2, root γ hγ u.toAdd, h1⟩
  | one => exact ⟨one_mem _, by simp, one, by simpa using one⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨hx, hx', h1, h1'⟩ := ihx
    obtain ⟨hy, hy', h2, h2'⟩ := ihy
    have h3 := mul _ hy' _ hx' h2' h1'
    have h4 := mul_mem hy' hx'
    simp only [← mul_inv_rev] at h3 h4
    exact ⟨mul_mem hx hy, h4, mul _ hx _ hy h1 h2, h3⟩
  | inv x _ ihx =>
    obtain ⟨hx, hx', h1, h1'⟩ := ihx
    exact ⟨hx', by simpa using hx, h1', by simpa using h1⟩

theorem layerCoord_apply_eq_zero (g : D.points K) {γ : Fin t.numRoots}
    (hγ : (t.simplyConnectedBase ht).height γ ≠ h) : layerCoord hG hh g γ = 0 := by
  by_cases hg : g ∈ D.layer K h
  · induction hg using layer_induction with
    | root δ hδ u =>
      rw [layerCoord_rootSubgroupPoints hG hh hδ]
      split_ifs with h1
      · have h2 : γ ≠ δ := fun h2 => hγ (by rw [h2]; exact h1)
        rw [Pi.single_eq_of_ne h2]
      · rfl
    | one => rw [layerCoord_one]; rfl
    | mul x hx y hy ihx ihy => rw [layerCoord_mul hG hh hx hy, Pi.add_apply, ihx, ihy, add_zero]
  · rw [layerCoord, dite_eq_right hg]; rfl

include hG hh in
theorem conj_mem_layer {x g : D.points K} (hx : x ∈ D.layer K 1) (hg : g ∈ D.layer K h) :
    x * g * x⁻¹ ∈ D.layer K h :=
  (Subgroup.mem_normalizer_iff.1 (layer_le_normalizer hG le_rfl hh hx) g).1 hg

include hG in
theorem commutatorElement_mem_layer {a : ℤ} (ha : 1 ≤ a) {x y : D.points K} (hx : x ∈ D.layer K a)
    (hy : y ∈ D.layer K 1) : ⁅x, y⁆ ∈ D.layer K (a + 1) :=
  commutator_layer_le hG ha le_rfl (Subgroup.commutator_mem_commutator hx hy)

theorem layerCoord_conj {x g : D.points K} (hx : x ∈ D.layer K 1) (hg : g ∈ D.layer K h) :
    layerCoord hG hh (x * g * x⁻¹) = layerCoord hG hh g := by
  have h1 := inv_mem (commutatorElement_mem_layer hG hh hg hx)
  have h2 : x * g * x⁻¹ = ⁅g, x⁆⁻¹ * g := by rw [commutatorElement_def]; group
  rw [h2, layerCoord_mul hG hh (layer_mono (by omega) h1) hg,
    (layerCoord_eq_zero_iff hG hh (layer_mono (by omega) h1)).2 h1, zero_add]

end Coord

/-! ### The commutators -/

section Bracket

variable (ht K) in
/-- The bilinear function that gives the coordinates of the commutators. -/
noncomputable def layerBracket (f g : Fin t.numRoots → K) : Fin t.numRoots → K :=
  open Classical in fun γ => ∑ α, ∑ β, if (t.simplyConnectedRootDatum ht).root γ =
    (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β then
      (t.structureConstant ht α β : K) * (f α * g β) else 0

theorem layerBracket_add_left (f f' g : Fin t.numRoots → K) :
    layerBracket ht K (f + f') g = layerBracket ht K f g + layerBracket ht K f' g := by
  classical
  funext γ
  simp only [layerBracket, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  split_ifs <;> ring

theorem layerBracket_add_right (f g g' : Fin t.numRoots → K) :
    layerBracket ht K f (g + g') = layerBracket ht K f g + layerBracket ht K f g' := by
  classical
  funext γ
  simp only [layerBracket, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  split_ifs <;> ring

theorem layerBracket_smul_left (c : K) (f g : Fin t.numRoots → K) :
    layerBracket ht K (c • f) g = c • layerBracket ht K f g := by
  classical
  funext γ
  simp only [layerBracket, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  split_ifs <;> ring

theorem layerBracket_smul_right (c : K) (f g : Fin t.numRoots → K) :
    layerBracket ht K f (c • g) = c • layerBracket ht K f g := by
  classical
  funext γ
  simp only [layerBracket, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  split_ifs <;> ring

theorem layerBracket_zero_left (g : Fin t.numRoots → K) : layerBracket ht K 0 g = 0 := by
  simpa using layerBracket_smul_left (ht := ht) (0 : K) 0 g

theorem layerBracket_zero_right (f : Fin t.numRoots → K) : layerBracket ht K f 0 = 0 := by
  simpa using layerBracket_smul_right (ht := ht) (0 : K) f 0

theorem layerBracket_single {α β γ : Fin t.numRoots} (u v : K)
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β) :
    layerBracket ht K (Pi.single α u) (Pi.single β v) =
      Pi.single γ ((t.structureConstant ht α β : K) * (u * v)) := by
  classical
  funext δ
  rw [layerBracket, Finset.sum_eq_single α, Finset.sum_eq_single β, Pi.single_eq_same,
    Pi.single_eq_same]
  · by_cases hδ : δ = γ
    · subst hδ
      rw [ite_eq_left hγ, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hδ, ite_eq_right fun h =>
        hδ ((t.simplyConnectedRootDatum ht).root.injective (h.trans hγ.symm))]
  · intro β' _ h; simp [Pi.single_eq_of_ne h]
  · simp
  · intro α' _ h; simp [Pi.single_eq_of_ne h]
  · simp

theorem layerBracket_single_of_notMem {α β : Fin t.numRoots} (u v : K)
    (h : (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root) :
    layerBracket ht K (Pi.single α u) (Pi.single β v) = 0 := by
  classical
  funext δ
  rw [layerBracket, Finset.sum_eq_single α, Finset.sum_eq_single β,
    ite_eq_right fun h' => h ⟨δ, h'⟩]
  · rfl
  · intro β' _ h; simp [Pi.single_eq_of_ne h]
  · simp
  · intro α' _ h; simp [Pi.single_eq_of_ne h]
  · simp

/-- The coordinates of a commutator. -/
theorem layerCoord_commutatorElement (hG : t ≠ G2) {a : ℤ} (ha : 1 ≤ a) {x y : D.points K}
    (hx : x ∈ D.layer K a) (hy : y ∈ D.layer K 1) :
    layerCoord hG (by omega : 1 ≤ a + 1) ⁅x, y⁆ =
      layerBracket ht K (layerCoord hG ha x) (layerCoord hG le_rfl y) := by
  have := t.isReduced_simplyConnectedRootDatum ht
  have ha' : 1 ≤ a + 1 := by omega
  induction hx using layer_induction with
  | one => rw [commutatorElement_one_left, layerCoord_one, layerCoord_one, layerBracket_zero_left]
  | mul x hx x' hx' ihx ihx' =>
    have h1 := layer_mono (D := D) (K := K) ha hx
    have h2 := commutatorElement_mem_layer hG ha hx' hy
    have e : ⁅x * x', y⁆ = x * ⁅x', y⁆ * x⁻¹ * ⁅x, y⁆ := by
      simp only [commutatorElement_def]; group
    rw [e, layerCoord_mul hG ha' (conj_mem_layer hG ha' h1 h2)
      (commutatorElement_mem_layer hG ha hx hy), layerCoord_conj hG ha' h1 h2, ihx, ihx',
      layerCoord_mul hG ha hx hx', layerBracket_add_left, add_comm]
  | root α hα u =>
    have hxa := rootSubgroupPoints_mem_layer (D := D) hα (ofAdd u)
    induction hy using layer_induction with
    | one =>
      rw [commutatorElement_one_right, layerCoord_one, layerCoord_one, layerBracket_zero_right]
    | mul y hy y' hy' ihy ihy' =>
      have h2 := commutatorElement_mem_layer hG ha hxa hy'
      have e : ⁅D.rootSubgroupPoints α K (ofAdd u), y * y'⁆ =
          ⁅D.rootSubgroupPoints α K (ofAdd u), y⁆ *
            (y * ⁅D.rootSubgroupPoints α K (ofAdd u), y'⁆ * y⁻¹) := by
        simp only [commutatorElement_def]; group
      rw [e, layerCoord_mul hG ha' (commutatorElement_mem_layer hG ha hxa hy)
        (conj_mem_layer hG ha' hy h2), layerCoord_conj hG ha' hy h2, ihy, ihy',
        layerCoord_mul hG le_rfl hy hy', layerBracket_add_right]
    | root β hβ v =>
      have hyb := rootSubgroupPoints_mem_layer (D := D) hβ (ofAdd v)
      have hm := commutatorElement_mem_layer hG ha hxa hyb
      have hα0 : 0 < (t.simplyConnectedBase ht).height α := by omega
      have hβ0 : 0 < (t.simplyConnectedBase ht).height β := by omega
      have hm' := commutatorElement_rootSubgroupPoints_mem_layer (D := D) hG hα0 hβ0
        (ofAdd u) (ofAdd v)
      rw [layerCoord_rootSubgroupPoints hG ha hα, layerCoord_rootSubgroupPoints hG le_rfl hβ]
      by_cases h1 : (t.simplyConnectedBase ht).height α = a
      swap
      · rw [ite_eq_right h1, layerBracket_zero_left, layerCoord_eq_zero_iff hG ha' hm]
        exact layer_mono (h := a + 1 + 1) (by omega) hm'
      by_cases h2 : (t.simplyConnectedBase ht).height β = 1
      swap
      · rw [ite_eq_right h2, layerBracket_zero_right, layerCoord_eq_zero_iff hG ha' hm]
        exact layer_mono (h := a + 1 + 1) (by omega) hm'
      rw [ite_eq_left h1, ite_eq_left h2]
      by_cases h : (t.simplyConnectedRootDatum ht).root α +
          (t.simplyConnectedRootDatum ht).root β ∈ Set.range (t.simplyConnectedRootDatum ht).root
      · obtain ⟨γ, hγ⟩ := h
        have hh := (t.simplyConnectedBase ht).height_add hγ
        obtain ⟨n, hn, e⟩ :=
          exists_commutatorElement_eq_mul (D := D) hG (by omega) (by omega) hγ u v
        have hn' : n ∈ D.layer K (a + 1 + 1) := layer_mono (by omega) hn
        rw [e, layerCoord_mul hG ha' (rootSubgroupPoints_mem_layer (by omega) _)
          (layer_mono (by omega) hn'), (layerCoord_eq_zero_iff hG ha'
            (layer_mono (by omega) hn')).2 hn', add_zero,
          layerCoord_rootSubgroupPoints hG ha' (by omega), ite_eq_left (by omega),
          layerBracket_single u v hγ]
      · rw [(D.commute_rootSubgroup h (add_ne_zero_of_height_pos (by omega) (by omega)) K u
          v).commutator_eq, layerCoord_one, layerBracket_single_of_notMem u v h]

end Bracket

end TauCeti.DynkinType.ChevalleyDatum
