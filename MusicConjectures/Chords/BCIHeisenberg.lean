module

public import MusicConjectures.Chords.BCIChevalleyTwo
public import MusicConjectures.Chords.BCITwistedFamily
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The root groups that the highest root meets, over the field with two elements

A finite group `E` is of Heisenberg type here if its commutators are 1 or an element `z` of its
centre, and its centre is `{1, z}`. A subgroup `A` which does not contain `z` then satisfies
`2 |A|² ≤ |E|` (`Subgroup.two_mul_card_sq_le`), so `E` moves `z` on no set of fewer than
`√(2 |E|)` points (`MulAction.two_mul_card_le_sq`).

Let `θ` be a root of a type `A`, `D` or `E`. The roots `γ` with `⟨γ, θ⟩ > 0` are `θ` and the
roots `γ` such that `θ - γ` is a root. Their root groups generate a group `U_θ` whose commutators
are in the root group of `θ`, which is its centre (`ChevalleyDatum.exists_commutator_coeff`). For
`F` the composite of a symmetry of the diagram that fixes `θ` and of the Frobenius
map of `q = 2`, the fixed points of `F` in `U_θ` are of Heisenberg type
(`DynkinType.heisenberg_twisted`): the form given by the commutators is not degenerate on the
fixed vectors, by Lang's lemma.

R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, American Mathematical
Society, 2016, §3 and chapter 11.
-/

@[expose] public section

open Multiplicative Function
open scoped commutatorElement

section Group

variable {E : Type*} [Group E] {z : E}

/-- In a group whose commutators are 1 or a central element `z`, and whose centre is `{1, z}`, the
order of a subgroup that does not contain `z` is at most `√(|E| / 2)`. -/
theorem Subgroup.two_mul_card_sq_le [Finite E] (hz : z ∈ center E)
    (hcomm : ∀ x y : E, ⁅x, y⁆ = 1 ∨ ⁅x, y⁆ = z) (hcenter : ∀ x ∈ center E, x = 1 ∨ x = z)
    {A : Subgroup E} (hA : z ∉ A) : 2 * Nat.card A ^ 2 ≤ Nat.card E := by
  classical
  have hz1 : z ≠ 1 := by rintro rfl; exact hA (one_mem _)
  have hcen : ∀ x y : E, ⁅x, y⁆ ∈ center E := fun x y => by
    rcases hcomm x y with h | h <;> rw [h]
    exacts [one_mem _, hz]
  have hmul : ∀ a x y : E, ⁅a, x * y⁆ = ⁅a, x⁆ * ⁅a, y⁆ := fun a x y => by
    have h1 : ⁅a, x * y⁆ = ⁅a, x⁆ * (x * ⁅a, y⁆ * x⁻¹) := by
      simp only [commutatorElement_def]; group
    rw [h1, mem_center_iff.1 (hcen a y) x, mul_inv_cancel_right]
  have hzz : ∀ a x y : E, ⁅a, x⁆ = z → ⁅a, y⁆ = z → ⁅a, x * y⁆ = 1 := fun a x y hx hy =>
    (hcomm a (x * y)).resolve_right fun h => hz1 (by
      rw [hmul, hx, hy] at h; simpa using h)
  let C : Subgroup E := centralizer (A : Set E)
  have hCn : C.Normal := ⟨fun c hc e => by
    have h1 : e * c * e⁻¹ = ⁅e, c⁆ * c := by rw [commutatorElement_def]; group
    rw [h1]
    exact mul_mem (center_le_centralizer _ (hcen e c)) hc⟩
  -- the characters
  let χ : E → (E →* ℚ) := fun a =>
    { toFun y := if ⁅a, y⁆ = 1 then 1 else -1
      map_one' := by simp
      map_mul' x y := by
        rcases hcomm a x with hx | hx <;> rcases hcomm a y with hy | hy
        · simp [hmul, hx, hy]
        · simp [hmul, hx, hy, hz1]
        · simp [hmul, hx, hy, hz1]
        · simp [hzz a x y hx hy, hx, hy, hz1] }
  have hχ : ∀ a y, χ a y = 1 ↔ ⁅a, y⁆ = 1 := fun a y => by
    change (if ⁅a, y⁆ = 1 then (1 : ℚ) else -1) = 1 ↔ _
    split_ifs with h
    · simp [h]
    · simp only [h, iff_false]; norm_num
  let ψ : A → (E ⧸ C →* ℚ) := fun a => QuotientGroup.lift C (χ a) fun c hc =>
    (hχ _ _).2 (commutatorElement_eq_one_iff_mul_comm.2 (mem_centralizer_iff.1 hc a a.2))
  have hψ : Injective ψ := by
    intro a b hab
    have h1 : ∀ y, ⁅(a : E), y⁆ = ⁅(b : E), y⁆ := fun y => by
      have h2 : χ a y = χ b y := DFunLike.congr_fun hab (QuotientGroup.mk y)
      have ha := hχ a y
      have hb := hχ b y
      rw [h2] at ha
      rcases hcomm a y with h | h <;> rcases hcomm b y with h' | h' <;> rw [h, h']
      · exact absurd (h'.symm.trans (hb.1 (ha.2 h))) hz1
      · exact absurd (h.symm.trans (ha.1 (hb.2 h'))) hz1
    have h3 : (a : E)⁻¹ * b ∈ center E := mem_center_iff.2 fun y => by
      have := h1 y
      rw [commutatorElement_def, commutatorElement_def, mul_left_inj] at this
      have h4 : (b : E) * y = a * y * (a : E)⁻¹ * b := by rw [this]; group
      rw [mul_assoc, h4]
      group
    rcases hcenter _ h3 with h | h
    · exact Subtype.ext (inv_mul_eq_one.1 h)
    · exact absurd (h ▸ mul_mem (inv_mem a.2) b.2) hA
  have h1 : Nat.card A ≤ Nat.card (E ⧸ C) := by
    have := Fintype.ofFinite (E ⧸ C)
    have := Fintype.ofFinite A
    have h := ((linearIndependent_monoidHom (E ⧸ C) ℚ).comp ψ hψ).fintype_card_le_finrank
    rwa [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card] at h
  have hAC : A ≤ C := fun a ha => mem_centralizer_iff.2 fun b hb =>
    commutatorElement_eq_one_iff_mul_comm.1 ((hcomm b a).resolve_right fun h =>
      hA (h ▸ mul_mem (mul_mem (mul_mem hb ha) (inv_mem hb)) (inv_mem ha)))
  have h2 : 2 * Nat.card A ≤ Nat.card C := by
    let f : Bool × A → C := fun x => if x.1 then ⟨z * x.2, mul_mem (center_le_centralizer _ hz)
      (hAC x.2.2)⟩ else ⟨x.2, hAC x.2.2⟩
    have hf : Injective f := by
      rintro ⟨i, a⟩ ⟨j, b⟩ h
      have h := congrArg Subtype.val h
      cases i <;> cases j <;> simp only [f, Bool.false_eq_true, ite_true, ite_false] at h
      · rw [Subtype.ext h]
      · exact absurd ((eq_mul_inv_of_mul_eq h.symm) ▸ mul_mem a.2 (inv_mem b.2)) hA
      · exact absurd ((eq_mul_inv_of_mul_eq h) ▸ mul_mem b.2 (inv_mem a.2)) hA
      · rw [Subtype.ext (mul_left_cancel h)]
    have := Nat.card_le_card_of_injective f hf
    rwa [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool] at this
  rw [← card_mul_index C, index]
  nlinarith

/-- In a group as in `Subgroup.two_mul_card_sq_le` which acts on a set, if `z` moves a point the set
has at least `√(2 |E|)` points. -/
theorem MulAction.two_mul_card_le_sq [Finite E] (hz : z ∈ Subgroup.center E)
    (hcomm : ∀ x y : E, ⁅x, y⁆ = 1 ∨ ⁅x, y⁆ = z)
    (hcenter : ∀ x ∈ Subgroup.center E, x = 1 ∨ x = z) {X : Type*} [Finite X] [MulAction E X]
    {x : X} (hx : z • x ≠ x) : 2 * Nat.card E ≤ Nat.card X ^ 2 := by
  have h1 := Subgroup.two_mul_card_sq_le hz hcomm hcenter (A := stabilizer E x) hx
  have h2 : Nat.card E = Nat.card (orbit E x) * Nat.card (stabilizer E x) := by
    rw [← Subgroup.card_mul_index (stabilizer E x), index_stabilizer, mul_comm,
      Nat.card_coe_set_eq]
  have h3 : Nat.card (orbit E x) ≤ Nat.card X := Finite.card_subtype_le _
  have h4 : 0 < Nat.card (stabilizer E x) := Nat.card_pos
  have h5 : 2 * Nat.card (stabilizer E x) ≤ Nat.card (orbit E x) := by
    rw [h2, sq] at h1
    exact Nat.le_of_mul_le_mul_right (by linarith) h4
  calc 2 * Nat.card E = Nat.card (orbit E x) * (2 * Nat.card (stabilizer E x)) := by rw [h2]; ring
    _ ≤ Nat.card X * Nat.card X := Nat.mul_le_mul h3 (h5.trans h3)
    _ = _ := (sq _).symm

end Group

namespace TauCeti.DynkinType

universe v

variable {t : DynkinType} (ht : t.Valid)

/-- The roots that have a positive pairing with `θ`. -/
def heisenbergRoots (θ : Fin t.numRoots) : Set (Fin t.numRoots) :=
  {γ | 0 < (t.simplyConnectedRootDatum ht).pairing γ θ}

variable {ht} {θ α β γ : Fin t.numRoots}

theorem pairing_eq_add (h : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β)
    (δ : Fin t.numRoots) : (t.simplyConnectedRootDatum ht).pairing γ δ =
      (t.simplyConnectedRootDatum ht).pairing α δ +
        (t.simplyConnectedRootDatum ht).pairing β δ := by
  rw [← RootPairing.root_coroot'_eq_pairing, h, map_add, RootPairing.root_coroot'_eq_pairing,
    RootPairing.root_coroot'_eq_pairing]

theorem self_mem_heisenbergRoots : θ ∈ heisenbergRoots ht θ := by
  simp [heisenbergRoots]

/-- The roots with a positive pairing with `θ`, other than `θ`, go by pairs of sum `θ`. -/
theorem exists_root_eq_add_of_mem_heisenbergRoots (hs : t.IsSimplyLaced)
    (hγ : γ ∈ heisenbergRoots ht θ) (hne : γ ≠ θ) :
    ∃ δ ∈ heisenbergRoots ht θ, δ ≠ θ ∧ (t.simplyConnectedRootDatum ht).pairing γ θ = 1 ∧
      (t.simplyConnectedRootDatum ht).root θ = (t.simplyConnectedRootDatum ht).root γ +
        (t.simplyConnectedRootDatum ht).root δ := by
  set P := t.simplyConnectedRootDatum ht with hP
  have hc : ∀ i j, P.pairing i j = P.pairing j i := t.pairing_simplyConnectedRootDatum_comm ht hs
  have h1 : 0 < P.pairingIn ℤ θ γ := by
    have : P.pairingIn ℤ θ γ = P.pairing θ γ := by simpa using P.algebraMap_pairingIn ℤ θ γ
    rw [this, hc]
    exact hγ
  obtain ⟨δ, hδ⟩ := P.root_sub_root_mem_of_pairingIn_pos h1 hne.symm
  have h2 : P.root θ = P.root γ + P.root δ := by rw [hδ]; module
  have h3 := pairing_eq_neg_one_of_root_eq_add hs h2
  have h4 := pairing_eq_add h2 θ
  have h5 := pairing_eq_add h2 γ
  have h6 := pairing_eq_add h2 δ
  have h7 := hc γ θ
  have h8 := hc δ θ
  have h9 := hc δ γ
  rw [← hP] at h3 h4 h5 h6
  simp only [P.pairing_same] at h4 h5 h6
  refine ⟨δ, show 0 < P.pairing δ θ by omega, ?_, by omega, h2⟩
  rintro rfl
  simp only [P.pairing_same] at *
  omega

theorem eq_of_root_eq_add_of_mem_heisenbergRoots (hs : t.IsSimplyLaced)
    (hα : α ∈ heisenbergRoots ht θ) (hβ : β ∈ heisenbergRoots ht θ)
    (h : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β) :
    γ = θ := by
  by_contra hne
  have h1 := pairing_eq_add h θ
  have hα' : 0 < (t.simplyConnectedRootDatum ht).pairing α θ := hα
  have hβ' : 0 < (t.simplyConnectedRootDatum ht).pairing β θ := hβ
  have h3 : γ ∈ heisenbergRoots ht θ := by
    change 0 < (t.simplyConnectedRootDatum ht).pairing γ θ
    omega
  obtain ⟨-, -, -, h2, -⟩ := exists_root_eq_add_of_mem_heisenbergRoots hs h3 hne
  omega

namespace ChevalleyDatum

variable (D : ChevalleyDatum t ht) (K : Type v) [Field K]

theorem commutator_rootSubgroupPoints_heisenberg (hs : t.IsSimplyLaced)
    (hα : α ∈ heisenbergRoots ht θ) (hβ : β ∈ heisenbergRoots ht θ) (u v : K) :
    ⁅D.rootSubgroupPoints α K (ofAdd u), D.rootSubgroupPoints β K (ofAdd v)⁆ =
      D.rootSubgroupPoints θ K (ofAdd ((open Classical in
        if (t.simplyConnectedRootDatum ht).root θ = (t.simplyConnectedRootDatum ht).root α +
          (t.simplyConnectedRootDatum ht).root β then (t.structureConstant ht α β : K) * u else 0) *
            v)) := by
  split_ifs with h
  · rw [D.commutatorElement_eq_of_isSimplyLaced K hs h, mul_assoc]
  · rw [zero_mul, ofAdd_zero, map_one, commutatorElement_eq_one_iff_commute]
    refine D.commute_rootSubgroup ?_ (fun h0 => ?_) K u v
    · rintro ⟨γ, hγ⟩
      exact h (eq_of_root_eq_add_of_mem_heisenbergRoots hs hα hβ hγ ▸ hγ)
    · have h1 := congrArg ((t.simplyConnectedRootDatum ht).coroot' θ) h0
      rw [map_add, map_zero, RootPairing.root_coroot'_eq_pairing,
        RootPairing.root_coroot'_eq_pairing] at h1
      have hα' : 0 < (t.simplyConnectedRootDatum ht).pairing α θ := hα
      have hβ' : 0 < (t.simplyConnectedRootDatum ht).pairing β θ := hβ
      omega

/-- The root group of `θ` is in the centre. -/
theorem commute_of_mem_heisenberg (hs : t.IsSimplyLaced) {g : D.points K}
    (hg : g ∈ D.subsystemPoints (heisenbergRoots ht θ) K) (u : Multiplicative K) :
    Commute (D.rootSubgroupPoints θ K u) g := by
  have h : D.subsystemPoints (heisenbergRoots ht θ) K ≤
      Subgroup.centralizer {D.rootSubgroupPoints θ K u} := by
    refine D.subsystemPoints_le_iff.2 fun γ hγ v => Subgroup.mem_centralizer_singleton_iff.2 ?_
    have h1 := D.commutator_rootSubgroupPoints_heisenberg K hs self_mem_heisenbergRoots hγ
      u.toAdd v.toAdd
    rw [ite_eq_right fun h => (t.simplyConnectedRootDatum ht).ne_zero γ (by simpa using h),
      zero_mul, ofAdd_zero, map_one, commutatorElement_eq_one_iff_mul_comm] at h1
    exact h1.symm
  exact (Subgroup.mem_centralizer_singleton_iff.1 (h hg)).symm

/-- **The commutators with an element `g` of `U_θ`** are given by coefficients `c`, and `g` is in
the root group of `θ` if they are 0. -/
theorem exists_commutator_coeff (hs : t.IsSimplyLaced) {g : D.points K}
    (hg : g ∈ D.subsystemPoints (heisenbergRoots ht θ) K) :
    ∃ c : Fin t.numRoots → K, (∀ δ ∈ heisenbergRoots ht θ, ∀ v, ⁅g, D.rootSubgroupPoints δ K
        (ofAdd v)⁆ = D.rootSubgroupPoints θ K (ofAdd (c δ * v))) ∧
      ((∀ δ ∈ heisenbergRoots ht θ, δ ≠ θ → c δ = 0) → g ∈ (D.rootSubgroupPoints θ K).range) := by
  classical
  set P := t.simplyConnectedRootDatum ht
  set l := (Finset.univ.filter (· ∈ heisenbergRoots ht θ)).toList with hl
  have hmem : ∀ γ, γ ∈ l ↔ γ ∈ heisenbergRoots ht θ := by simp [hl]
  have hnd : l.Nodup := Finset.nodup_toList _
  obtain ⟨u, rfl⟩ : ∃ u : Fin t.numRoots → K,
      (l.map fun γ => D.rootSubgroupPoints γ K (ofAdd (u γ))).prod = g := by
    rw [D.subsystemPoints_eq_iSup] at hg
    refine (mem_biSup_range_iff_exists_list_prod_map (S := l.toFinset)
      (ht := fun γ => if γ = θ then 1 else 0) (fun r hr s hs' hrs => ?_) hnd
        fun γ => List.mem_toFinset.symm).1 (by simpa only [List.mem_toFinset, hmem] using hg)
    rw [List.mem_toFinset, hmem] at hr hs'
    refine Subgroup.commutator_le.2 fun _ ⟨u, hu⟩ _ ⟨v, hv⟩ => ?_
    subst hu hv
    have h := D.commutator_rootSubgroupPoints_heisenberg K hs hr hs' u.toAdd v.toAdd
    rw [ofAdd_toAdd, ofAdd_toAdd] at h
    by_cases hrθ : r = θ
    · subst hrθ
      rw [(D.commute_of_mem_heisenberg K hs
        (D.rootSubgroupPoints_mem_subsystemPoints K hs' v) u).commutator_eq]
      exact one_mem _
    by_cases hsθ : s = θ
    · subst hsθ
      rw [(D.commute_of_mem_heisenberg K hs
        (D.rootSubgroupPoints_mem_subsystemPoints K hr u) v).symm.commutator_eq]
      exact one_mem _
    rw [h]
    refine Subgroup.mem_iSup_of_mem θ (Subgroup.mem_iSup_of_mem ?_ ⟨_, rfl⟩)
    simp [hmem, self_mem_heisenbergRoots, hrθ, hsθ]
  let a : Fin t.numRoots → Fin t.numRoots → K := fun γ δ =>
    if P.root θ = P.root γ + P.root δ then (t.structureConstant ht γ δ : K) * u γ else 0
  have key : ∀ δ ∈ heisenbergRoots ht θ, ∀ v, ∀ l' : List (Fin t.numRoots),
      (∀ γ ∈ l', γ ∈ heisenbergRoots ht θ) →
      ⁅(l'.map fun γ => D.rootSubgroupPoints γ K (ofAdd (u γ))).prod,
        D.rootSubgroupPoints δ K (ofAdd v)⁆ =
          D.rootSubgroupPoints θ K (ofAdd ((l'.map fun γ => a γ δ).sum * v)) := by
    intro δ hδ v l' hl'
    induction l' with
    | nil => simp
    | cons γ l' ih =>
      have h1 := ih fun γ' h => hl' γ' (List.mem_cons_of_mem _ h)
      have hγ := hl' γ List.mem_cons_self
      have h2 := D.commutator_rootSubgroupPoints_heisenberg K hs hγ hδ (u γ) v
      have h3 := (D.commute_of_mem_heisenberg K hs (D.rootSubgroupPoints_mem_subsystemPoints K hγ
        (ofAdd (u γ))) (ofAdd ((l'.map fun γ => a γ δ).sum * v))).eq
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
      generalize (l'.map fun γ => D.rootSubgroupPoints γ K (ofAdd (u γ))).prod = b at h1 ⊢
      have e : ⁅D.rootSubgroupPoints γ K (ofAdd (u γ)) * b, D.rootSubgroupPoints δ K (ofAdd v)⁆ =
          D.rootSubgroupPoints γ K (ofAdd (u γ)) * ⁅b, D.rootSubgroupPoints δ K (ofAdd v)⁆ *
            (D.rootSubgroupPoints γ K (ofAdd (u γ)))⁻¹ *
              ⁅D.rootSubgroupPoints γ K (ofAdd (u γ)), D.rootSubgroupPoints δ K (ofAdd v)⁆ := by
        simp only [commutatorElement_def]; group
      rw [e, h1, ← h3, mul_inv_cancel_right, h2, ← map_mul, ← ofAdd_add, add_mul, add_comm]
  refine ⟨fun δ => (l.map fun γ => a γ δ).sum, fun δ hδ v =>
    key δ hδ v l fun γ h => (hmem γ).1 h, fun h => Subgroup.list_prod_mem _ fun x hx => ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hx
  by_cases hne : γ = θ
  · subst hne; exact ⟨_, rfl⟩
  obtain ⟨δ, hδ, hδθ, -, e⟩ := exists_root_eq_add_of_mem_heisenbergRoots hs ((hmem γ).1 hγ) hne
  have h1 : (l.map fun γ' => a γ' δ).sum = a γ δ := by
    rw [← List.sum_toFinset _ hnd]
    refine Finset.sum_eq_single γ (fun γ' _ h' => ite_eq_right fun e' => h' ?_)
      fun h' => absurd (List.mem_toFinset.2 hγ) h'
    exact P.root.injective (add_right_cancel (e'.symm.trans e))
  have h2 := h1.symm.trans (h δ hδ hδθ)
  rw [show a γ δ = (t.structureConstant ht γ δ : K) * u γ from ite_eq_left e] at h2
  have h3 := (mul_eq_zero.1 h2).resolve_left (structureConstant_ne_zero_of_isSimplyLaced hs K e)
  rw [h3, ofAdd_zero, map_one]
  exact one_mem _

/-- The commutators of `U_θ` are in the root group of `θ`. -/
theorem commutatorElement_mem_range_of_mem_heisenberg (hs : t.IsSimplyLaced) {g h : D.points K}
    (hg : g ∈ D.subsystemPoints (heisenbergRoots ht θ) K)
    (hh : h ∈ D.subsystemPoints (heisenbergRoots ht θ) K) :
    ⁅g, h⁆ ∈ (D.rootSubgroupPoints θ K).range := by
  obtain ⟨c, hc, -⟩ := D.exists_commutator_coeff K hs hg
  have key : ∀ b ∈ D.subsystemPoints (heisenbergRoots ht θ) K,
      ∀ x ∈ (D.rootSubgroupPoints θ K).range, b * x * b⁻¹ = x := by
    rintro b hb _ ⟨u, rfl⟩
    rw [← (D.commute_of_mem_heisenberg K hs hb u).eq, mul_inv_cancel_right]
  rw [D.subsystemPoints_eq_closure] at hh
  induction hh using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨δ, hδ, v, rfl⟩ := hx
    exact ⟨_, (hc δ hδ v.toAdd).symm⟩
  | one => rw [commutatorElement_one_right]; exact one_mem _
  | mul a b ha hb iha ihb =>
    rw [← D.subsystemPoints_eq_closure] at ha
    rw [show ⁅g, a * b⁆ = ⁅g, a⁆ * (a * ⁅g, b⁆ * a⁻¹) by simp only [commutatorElement_def]; group,
      key a ha _ ihb]
    exact mul_mem iha ihb
  | inv a ha iha =>
    rw [← D.subsystemPoints_eq_closure] at ha
    rw [show ⁅g, a⁻¹⁆ = a⁻¹ * ⁅g, a⁆⁻¹ * a⁻¹⁻¹ by simp only [commutatorElement_def]; group,
      key _ (inv_mem ha) _ (inv_mem iha)]
    exact inv_mem iha

end ChevalleyDatum

section Twisted

variable (ht) {σ : Equiv.Perm (Fin t.rank)} (hσ : σ ∈ t.diagramSymmetry) (K : Type v) [Field K]
  [ExpChar K 2]

/-- The fixed points in the group `U_θ`. -/
noncomputable def heisenbergPoints (θ : Fin t.numRoots) :
    Subgroup (fixedSubgroup (twistedEnd ht hσ 2 1 K)) :=
  ((t.scChevalleyDatum ht).subsystemPoints (heisenbergRoots ht θ) K).comap (twistedVal ht hσ 2 1 K)

variable {ht hσ K}

theorem diagramRootPerm_mem_heisenbergRoots (hθ : t.diagramRootPerm ht hσ θ = θ) :
    t.diagramRootPerm ht hσ γ ∈ heisenbergRoots ht θ ↔ γ ∈ heisenbergRoots ht θ := by
  have h : (t.simplyConnectedRootDatum ht).pairing (t.diagramRootPerm ht hσ γ) θ =
      (t.simplyConnectedRootDatum ht).pairing γ θ := by
    conv_lhs => rw [← hθ]
    simp only [← RootPairing.root_coroot_eq_pairing,
      t.toLinearMap_simplyConnectedRootDatum_apply_apply ht, dotProduct,
      t.root_diagramRootPerm ht hσ, t.coroot_diagramRootPerm ht hσ]
    exact Equiv.sum_comp σ.symm fun j => (t.simplyConnectedRootDatum ht).root γ j *
      (t.simplyConnectedRootDatum ht).coroot θ j
  rw [heisenbergRoots, Set.mem_ofPred_eq, Set.mem_ofPred_eq, h]

/-- **The fixed points in `U_θ` for `q = 2`**: the commutators are 1 or `z = x_θ(1)`, and the
centre is `{1, z}`. -/
theorem heisenberg_twisted [IsAlgClosed K] (hs : t.IsSimplyLaced)
    (horth : ∀ i j, σ.SameCycle i j → i ≠ j → t.cartanMatrix i j = 0)
    (hθ : t.diagramRootPerm ht hσ θ = θ)
    (hpos : ∀ γ ∈ heisenbergRoots ht θ, 0 < (t.simplyConnectedBase ht).height γ) :
    ∃ z : heisenbergPoints ht hσ K θ, z ≠ 1 ∧ z ∈ Subgroup.center (heisenbergPoints ht hσ K θ) ∧
      (∀ x y : heisenbergPoints ht hσ K θ, ⁅x, y⁆ = 1 ∨ ⁅x, y⁆ = z) ∧
      ∀ x ∈ Subgroup.center (heisenbergPoints ht hσ K θ), x = 1 ∨ x = z := by
  classical
  have : CharP K 2 := (expChar_prime_iff K Nat.prime_two).1 inferInstance
  set D := t.scChevalleyDatum ht
  set F := twistedPoints ht hσ 2 1 K
  let ι : heisenbergPoints ht hσ K θ →* D.points K :=
    (twistedVal ht hσ 2 1 K).comp (Subgroup.subtype _)
  have hι : Injective ι := (twistedVal_injective ht hσ 2 1 K).comp Subtype.val_injective
  have hιS : ∀ x, ι x ∈ D.subsystemPoints (heisenbergRoots ht θ) K := fun x => x.2
  have hιF : ∀ x, F (ι x) = ι x := fun x => twistedPoints_twistedVal ht hσ 2 1 K x
  have hex : ∀ g ∈ D.subsystemPoints (heisenbergRoots ht θ) K, F g = g → ∃ x, ι x = g := by
    intro g hg hF
    obtain ⟨x, rfl⟩ := exists_twistedVal_eq ht hσ 2 1 K hF
    exact ⟨⟨x, hg⟩, rfl⟩
  have hsign : ((t.chevalleyDiagramSign ht hσ θ : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (t.chevalleyDiagramSign ht hσ θ) with h | h <;> rw [h]
    · simp
    · simp [CharTwo.neg_eq]
  have hFθ : ∀ u, F (D.rootSubgroupPoints θ K (ofAdd u)) =
      D.rootSubgroupPoints θ K (ofAdd (u ^ 2)) := fun u => by
    have := twistedPoints_rootSubgroupPoints ht hσ 2 1 K θ u
    rwa [hθ, hsign, one_mul, pow_one] at this
  obtain ⟨z, hz⟩ := hex (D.rootSubgroupPoints θ K (ofAdd 1))
    (D.rootSubgroupPoints_mem_subsystemPoints K self_mem_heisenbergRoots _) (by
      rw [hFθ, one_pow])
  have hrange : ∀ x, ι x ∈ (D.rootSubgroupPoints θ K).range → x = 1 ∨ x = z := by
    rintro x ⟨u, hu⟩
    have h1 := hιF x
    rw [← hu, ← ofAdd_toAdd u, hFθ] at h1
    have h2 : u.toAdd ^ 2 = u.toAdd := ofAdd.injective (D.rootSubgroupPoints_injective θ K h1)
    have h3 : u.toAdd * (u.toAdd - 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h | h
    · refine .inl (hι ?_)
      rw [← hu, ← ofAdd_toAdd u, h, ofAdd_zero, map_one, map_one]
    · refine .inr (hι ?_)
      rw [← hu, ← ofAdd_toAdd u, sub_eq_zero.1 h, hz]
  refine ⟨z, fun h => ?_, Subgroup.mem_center_iff.2 fun x => hι ?_, fun x y => hrange _ ?_,
    fun x hx => hrange x ?_⟩
  · rw [h, map_one, ← map_one (D.rootSubgroupPoints θ K)] at hz
    exact zero_ne_one (ofAdd.injective (D.rootSubgroupPoints_injective θ K hz))
  · rw [map_mul, map_mul, hz]
    exact (D.commute_of_mem_heisenberg K hs (hιS x) _).symm.eq
  · rw [map_commutatorElement]
    exact D.commutatorElement_mem_range_of_mem_heisenberg K hs (hιS x) (hιS y)
  · obtain ⟨c, hc, h⟩ := D.exists_commutator_coeff K hs (hιS x)
    refine h fun δ hδ _ => ?_
    -- the coefficients are orthogonal to the fixed vectors
    have horb : ∀ δ' ∈ orbitFinset ht hσ δ, δ' ∈ heisenbergRoots ht θ := by
      intro δ' h'
      obtain ⟨m, rfl⟩ := (mem_orbitFinset.1 h').exists_nat_pow_eq
      clear h'
      induction m with
      | zero => exact hδ
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (diagramRootPerm_mem_heisenbergRoots hθ).2 ih
    have hprod : ∀ f : Fin t.numRoots → K, ∀ l : List (Fin t.numRoots),
        (∀ δ' ∈ l, δ' ∈ heisenbergRoots ht θ) →
        (l.map fun γ => D.rootSubgroupPoints γ K (ofAdd (f γ))).prod ∈
          D.subsystemPoints (heisenbergRoots ht θ) K ∧
        ⁅ι x, (l.map fun γ => D.rootSubgroupPoints γ K (ofAdd (f γ))).prod⁆ =
          D.rootSubgroupPoints θ K (ofAdd (l.map fun γ => c γ * f γ).sum) := by
      intro f l hl
      induction l with
      | nil => simp
      | cons γ l ih =>
        obtain ⟨h1, h2⟩ := ih fun γ' h' => hl γ' (List.mem_cons_of_mem _ h')
        have hγ := hl γ List.mem_cons_self
        have h3 := D.rootSubgroupPoints_mem_subsystemPoints K hγ (ofAdd (f γ))
        rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
        refine ⟨mul_mem h3 h1, ?_⟩
        generalize (l.map fun γ => D.rootSubgroupPoints γ K (ofAdd (f γ))).prod = b at h2 ⊢
        have e : ⁅ι x, D.rootSubgroupPoints γ K (ofAdd (f γ)) * b⁆ =
            ⁅ι x, D.rootSubgroupPoints γ K (ofAdd (f γ))⁆ *
              (D.rootSubgroupPoints γ K (ofAdd (f γ)) * ⁅ι x, b⁆ *
                (D.rootSubgroupPoints γ K (ofAdd (f γ)))⁻¹) := by
          simp only [commutatorElement_def]; group
        rw [e, h2, ← (D.commute_of_mem_heisenberg K hs h3 _).eq, mul_inv_cancel_right, hc γ hγ,
          ← map_mul, ← ofAdd_add]
    let L : (Fin t.numRoots → K) →ₗ[K] K :=
      ∑ γ ∈ orbitFinset ht hσ δ, c γ • LinearMap.proj γ
    have hL : ∀ f, L f = ((orbitFinset ht hσ δ).toList.map fun γ => c γ * f γ).sum := fun f => by
      rw [Finset.sum_map_toList]
      simp [L, LinearMap.sum_apply]
    have hfix : ∀ f ∈ fixedPoints (twistedCoord ht hσ 2 1 K), L f = 0 := by
      intro f hf
      obtain ⟨h1, h2⟩ := hprod f _ fun δ' h' => horb δ' (Finset.mem_toList.1 h')
      obtain ⟨y, hy⟩ := hex (orbitProd ht hσ K δ f) h1
        (twistedPoints_orbitProd horth (hpos δ hδ) hf)
      have h3 : ⁅ι x, orbitProd ht hσ K δ f⁆ = 1 := by
        rw [← hy, ← map_commutatorElement, commutatorElement_eq_one_iff_mul_comm.2
          (Subgroup.mem_center_iff.1 hx y).symm, map_one]
      rw [hL]
      have h4 := h2.symm.trans h3
      rw [← map_one (D.rootSubgroupPoints θ K)] at h4
      exact ofAdd.injective (D.rootSubgroupPoints_injective θ K h4)
    have htop : Submodule.span K (fixedPoints (twistedCoord ht hσ 2 1 K)) = ⊤ :=
      LinearMap.span_fixedPoints_eq_top_of_injective_iterateFrobenius one_ne_zero
        twistedCoord_injective
    have hL0 : ∀ f, L f = 0 := fun f => by
      have h1 : Submodule.span K (fixedPoints (twistedCoord ht hσ 2 1 K)) ≤ LinearMap.ker L :=
        Submodule.span_le.2 hfix
      exact h1 (htop ▸ trivial)
    have h1 := hL0 (Pi.single δ 1)
    rw [LinearMap.sum_apply, Finset.sum_eq_single δ (fun γ _ hne => by simp [hne])
      (fun h' => absurd (mem_orbitFinset.2 (Equiv.Perm.SameCycle.refl _ _)) h')] at h1
    simpa using h1

end Twisted

end TauCeti.DynkinType
