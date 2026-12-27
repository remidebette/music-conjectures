module

public import KnownResults.GroupTheory.TitsSystemFixedLength
public import MusicConjectures.Chords.BCIRootGroups

/-!
# The root groups of the fixed points of an endomorphism

Let `F` be an endomorphism of a group `G` with a Tits system and root groups (`BCIRootGroups.lean`),
such that the fixed points `G^F` have a Tits system (`KnownResults/GroupTheory/
TitsSystemFixedPoints.lean`), and such that `F` permutes the simple root groups `X i`. Then `G^F`
has root groups as well (`FixedPointData.rootGroups`): the root group of an orbit `O` of simple
reflections is the group of the fixed points in the product of the `X i`, `i` in `O`, if these
commute. This is how the twisted groups of Lie type get their root groups, of unequal size.

`FoldedRootGroups` lists what is asked. The numbers `p` and `q` of the root groups of `G` are not
used: `G` may be infinite, with `RootGroups 0 0`, which asks nothing of orders.

R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, American Mathematical
Society, 2016, chapter 11; R. W. Carter, *Simple Groups of Lie Type*, Wiley, 1972, §§13.5-13.6.
-/

@[expose] public section

namespace TauCeti.TitsSystem

variable {G : Type*} [Group G] {T : TitsSystem G} {F : G →* G} {p p' : ℕ}

namespace RootGroups

/-- Commuting root groups: an element of the product of the `X i`, `i` in `J`, that is in the
product of `V` and the other `X i`, is 1. -/
theorem eq_one_of_mem_iSup (R : T.RootGroups p' 0) {J : Set T.simple} (hJ : J.Finite)
    (hc : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ x ∈ R.X i, ∀ y ∈ R.X j, x * y = y * x) {x : G}
    (hx : x ∈ ⨆ i ∈ J, R.X i) (hx' : x ∈ R.part Jᶜ) : x = 1 := by
  induction J, hJ using Set.Finite.induction_on generalizing x with
  | empty => simpa using hx
  | @insert i J hi _ ih =>
    rw [iSup_insert] at hx
    have hn : R.X i ≤ Subgroup.normalizer ((⨆ j ∈ J, R.X j : Subgroup G) : Set G) := by
      refine le_trans ?_ (Subgroup.centralizer_le_normalizer _)
      rw [Subgroup.le_centralizer_iff]
      refine iSup₂_le fun j hj y hy => ?_
      rw [Subgroup.mem_centralizer_iff]
      exact fun z hz => hc i (.inl rfl) j (.inr hj) (by rintro rfl; exact hi hj) z hz y hy
    rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ hn] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    have hz' : z ∈ R.part {i}ᶜ :=
      (iSup₂_le fun j hj => R.X_le_part fun h : j = i => hi (h ▸ hj) :
        ⨆ j ∈ J, R.X j ≤ R.part {i}ᶜ) hz
    have hy' : y ∈ R.part {i}ᶜ := by
      have := mul_mem (R.part_mono (Set.compl_subset_compl.2
        (Set.singleton_subset_iff.2 (Set.mem_insert i J))) hx') (inv_mem hz')
      simpa using this
    have hy1 : y = 1 := by
      have : y ∈ R.X i ⊓ R.part {i}ᶜ := ⟨hy, hy'⟩
      rwa [show R.X i ⊓ R.part {i}ᶜ = ⊥ from R.disjoint i, Subgroup.mem_bot] at this
    subst hy1
    simp only [one_mul] at hx' ⊢
    exact ih (fun a ha b hb => hc a (.inr ha) b (.inr hb)) hz
      (R.part_mono (Set.compl_subset_compl.2 (Set.subset_insert i J)) hx')

end RootGroups

namespace FixedPointData

variable (P : T.FixedPointData F) [Finite T.simple]

/-- What is asked of the root groups of `G` for `G^F` to have root groups with at least `q`
elements. -/
structure FoldedRootGroups (R : T.RootGroups p' 0) (p q : ℕ) : Prop where
  map_V {x} (hx : x ∈ R.V) : F x ∈ R.V
  map_X {i x} (hx : x ∈ R.X i) : F x ∈ R.X (P.perm i)
  eq_one {x} (hx : x ∈ R.U) (hN : x ∈ T.subgroupN) : x = 1
  /-- The root groups of an orbit commute. -/
  commute {i j} (hij : P.perm.SameCycle i j) (hne : i ≠ j) {x y} (hx : x ∈ R.X i)
    (hy : y ∈ R.X j) : x * y = y * x
  /-- `s_O` permutes the positive roots out of `O`, and those of `V` are not sent to `O`. -/
  conj_mem {s : (fixedPoints P).simple} {n : T.subgroupN} (hn : (n : T.WeylGroup) = P.weylHom s)
    {x} (hx : x ∈ R.V) : (n : G) * x * (n : G)⁻¹ ∈ R.part (P.orbit s)ᶜ
  conj_notMem {s : (fixedPoints P).simple} {n : T.subgroupN} (hn : (n : T.WeylGroup) = P.weylHom s)
    {x} (hx : x ∈ ⨆ i ∈ P.orbit s, R.X i) (h1 : x ≠ 1) :
    (n : G) * x * (n : G)⁻¹ ∉ T.subgroupB
  isPGroup : IsPGroup p (R.U.subgroupOf (fixedSubgroup F))
  le_card (s : (fixedPoints P).simple) :
    q ≤ Nat.card ((⨆ i ∈ P.orbit s, R.X i).subgroupOf (fixedSubgroup F))

namespace FoldedRootGroups

variable {P} {R : T.RootGroups p' 0} {q : ℕ} (h : P.FoldedRootGroups R p q)
include h

/-- The union of the orbits of a set of simple reflections of `G^F`. -/
theorem map_part {A : Set T.simple} (hA : ∀ i ∈ A, P.perm i ∈ A) {x : G} (hx : x ∈ R.part A) :
    F x ∈ R.part A := by
  have : R.part A ≤ (R.part A).comap F :=
    R.part_le_iff.2 ⟨fun y hy => R.V_le_part A (h.map_V hy),
      fun i hi y hy => R.X_le_part (hA i hi) (h.map_X hy)⟩
  exact this hx

theorem map_iSup {s : (fixedPoints P).simple} {x : G} (hx : x ∈ ⨆ i ∈ P.orbit s, R.X i) :
    F x ∈ ⨆ i ∈ P.orbit s, R.X i := by
  have : ⨆ i ∈ P.orbit s, R.X i ≤ (⨆ i ∈ P.orbit s, R.X i).comap F :=
    iSup₂_le fun i hi y hy => (le_iSup₂ (f := fun i (_ : i ∈ P.orbit s) => R.X i) (P.perm i)
      (P.perm_mem_orbit_iff.2 hi)) (h.map_X hy)
  exact this hx

theorem eq_one_of_mem {s : (fixedPoints P).simple} {x : G} (hx : x ∈ ⨆ i ∈ P.orbit s, R.X i)
    (hx' : x ∈ R.part (P.orbit s)ᶜ) : x = 1 :=
  R.eq_one_of_mem_iSup (Set.toFinite _) (fun _ hi _ hj hne _ hx _ hy =>
    h.commute (Equiv.Perm.SameCycle.trans (Equiv.Perm.SameCycle.symm hi) hj) hne hx hy) hx hx'

/-- The fixed points of the product of the root groups of a union of orbits. -/
theorem mem_part_iff (C : Set (fixedPoints P).simple) (x : fixedSubgroup F) :
    x ∈ R.V.subgroupOf (fixedSubgroup F) ⊔
        ⨆ s ∈ C, (⨆ i ∈ P.orbit s, R.X i).subgroupOf (fixedSubgroup F) ↔
      (x : G) ∈ R.part (⋃ s ∈ C, P.orbit s) := by
  constructor
  · intro hx
    refine (sup_le ?_ (iSup₂_le fun s hs => ?_) : _ ≤ (R.part _).subgroupOf (fixedSubgroup F)) hx
    · exact fun y hy => R.V_le_part _ hy
    · exact fun y hy => (iSup₂_le fun i hi => R.X_le_part (Set.mem_biUnion hs hi) :
        ⨆ i ∈ P.orbit s, R.X i ≤ R.part (⋃ s ∈ C, P.orbit s)) hy
  · intro hx
    induction C, C.toFinite using Set.Finite.induction_on generalizing x with
    | empty => simpa [RootGroups.part, Subgroup.mem_subgroupOf] using hx
    | @insert s C hs _ ih =>
      rw [Set.biUnion_insert] at hx
      have h1 : R.part (P.orbit s ∪ ⋃ s ∈ C, P.orbit s) ≤
          (⨆ i ∈ P.orbit s, R.X i) ⊔ R.part (⋃ s ∈ C, P.orbit s) := by
        refine R.part_le_iff.2 ⟨le_sup_of_le_right (R.V_le_part _), fun i hi => ?_⟩
        rcases hi with hi | hi
        · exact le_sup_of_le_left (le_iSup₂_of_le i hi le_rfl)
        · exact le_sup_of_le_right (R.X_le_part hi)
      have h2 := h1 hx
      rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _
        ((iSup₂_le fun i _ => R.X_le i).trans (R.le_normalizer_part _))] at h2
      obtain ⟨y, hy, a, ha, hya⟩ := h2
      have hsub : ⋃ s ∈ C, P.orbit s ⊆ (P.orbit s)ᶜ := by
        refine Set.iUnion₂_subset fun s' hs' i hi hi' => hs ?_
        rwa [P.eq_of_mem_orbit hi' hi]
      have ha' := h.map_part (A := ⋃ s ∈ C, P.orbit s) (fun i hi => by
        obtain ⟨s', hs', hi⟩ := Set.mem_iUnion₂.1 hi
        exact Set.mem_biUnion hs' (P.perm_mem_orbit_iff.2 hi)) ha
      have hF : F y * F a = y * a := by
        have := x.2
        rw [← hya] at this
        simpa using this
      have hF' : y⁻¹ * F y = a * (F a)⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hF, mul_inv_cancel_right]
      have hy1 : F y = y := by
        have := h.eq_one_of_mem (s := s) (mul_mem (inv_mem hy) (h.map_iSup hy)) (by
          rw [hF']; exact R.part_mono hsub (mul_mem ha (inv_mem ha')))
        exact (inv_mul_eq_one.1 this).symm
      have ha1 : F a = a := by rw [hy1] at hF; exact mul_left_cancel hF
      have hx' : x = ⟨y, hy1⟩ * ⟨a, ha1⟩ := Subtype.ext hya.symm
      rw [hx', iSup_insert, sup_left_comm]
      exact mul_mem (Subgroup.mem_sup_left hy) (Subgroup.mem_sup_right (ih ⟨a, ha1⟩ ha))

omit h in
theorem iUnion_orbit_compl (s : (fixedPoints P).simple) :
    ⋃ s' ∈ ({s}ᶜ : Set (fixedPoints P).simple), P.orbit s' = (P.orbit s)ᶜ := by
  ext i
  obtain ⟨s', hs'⟩ := P.exists_mem_orbit i
  simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff, exists_prop]
  constructor
  · rintro ⟨s'', hne, hi⟩ hi'
    exact hne (P.eq_of_mem_orbit hi hi')
  · exact fun hi => ⟨s', by rintro rfl; exact hi hs', hs'⟩

theorem mem_U_iff (x : fixedSubgroup F) :
    x ∈ R.V.subgroupOf (fixedSubgroup F) ⊔
        ⨆ s, (⨆ i ∈ P.orbit s, R.X i).subgroupOf (fixedSubgroup F) ↔ (x : G) ∈ R.U := by
  have hU : ⋃ s ∈ (Set.univ : Set (fixedPoints P).simple), P.orbit s = Set.univ := by
    ext i
    simpa using P.exists_mem_orbit i
  have := h.mem_part_iff Set.univ x
  rw [hU, R.part_univ] at this
  simpa using this

/-- The root groups of the group of the fixed points. -/
def rootGroups : (fixedPoints P).RootGroups p q where
  V := R.V.subgroupOf (fixedSubgroup F)
  X s := (⨆ i ∈ P.orbit s, R.X i).subgroupOf (fixedSubgroup F)
  V_le x hx := R.V_le hx
  X_le s x hx := (iSup₂_le fun i _ => R.X_le i : ⨆ i ∈ P.orbit s, R.X i ≤ T.subgroupB) hx
  exists_mul_eq {b} hb := by
    obtain ⟨u, hu, t, htB, htN, hbt⟩ := R.exists_mul_eq hb
    have hF : F u * F t = u * t := by
      have : (b : G) ∈ fixedSubgroup F := b.2
      rw [show (b : G) = u * t from hbt] at this
      simpa using this
    have hF' : u⁻¹ * F u = t * (F t)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hF, mul_inv_cancel_right]
    have hu' : F u ∈ R.U := by
      rw [← R.part_univ]
      exact h.map_part (fun _ _ => trivial) (R.part_univ ▸ hu)
    have hu1 : F u = u := (inv_mul_eq_one.1 (h.eq_one (mul_mem (inv_mem hu) hu')
      (hF' ▸ mul_mem htN (inv_mem (P.map_mem_N t htN))))).symm
    have ht1 : F t = t := by rw [hu1] at hF; exact mul_left_cancel hF
    exact ⟨⟨u, hu1⟩, (h.mem_U_iff ⟨u, hu1⟩).2 hu, ⟨t, ht1⟩, htB, htN, Subtype.ext hbt⟩
  conj_mem_V hb hx := R.conj_mem_V hb hx
  conj_mem_X {b x} hb {s} hx := by
    have h1 := h.mem_part_iff {s} (b * x * b⁻¹)
    simp only [Set.mem_singleton_iff, iSup_iSup_eq_left, Set.iUnion_iUnion_eq_left] at h1
    rw [h1]
    exact R.conj_mem_part hb
      ((iSup₂_le fun i hi => R.X_le_part hi : ⨆ i ∈ P.orbit s, R.X i ≤ R.part (P.orbit s)) hx)
  isPGroup := by
    have h1 : R.V.subgroupOf (fixedSubgroup F) ⊔
        ⨆ s, (⨆ i ∈ P.orbit s, R.X i).subgroupOf (fixedSubgroup F) =
        R.U.subgroupOf (fixedSubgroup F) := by
      ext x
      rw [h.mem_U_iff, Subgroup.mem_subgroupOf]
    rw [h1]
    exact h.isPGroup
  le_card_X := h.le_card
  disjoint s := by
    rw [eq_bot_iff]
    rintro x ⟨hx, hx'⟩
    replace hx' := (h.mem_part_iff _ x).1 hx'
    rw [iUnion_orbit_compl] at hx'
    exact Subtype.ext (h.eq_one_of_mem hx hx')
  inv_mul_mul_mem_V {n s x} hx hl hs := by
    have : ⨆ i ∈ P.orbit s, R.X i ≤ R.V.comap (MulAut.conj (n : G)⁻¹).toMonoidHom := by
      refine iSup₂_le fun i hi y hy => ?_
      have := R.inv_mul_mul_mem_V (n := fixedToN T F n) hy
        (P.length_lt hl hi)
        (P.inv_mul_mul_notMem hs hi)
      simpa [mul_assoc] using (show (n : G)⁻¹ * y * n ∈ _ from this)
    simpa [mul_assoc, Subgroup.mem_subgroupOf] using this hx
  inv_mul_mul_mem_X {n s x} hx hl k hs := by
    have : ⨆ i ∈ P.orbit s, R.X i ≤
        (⨆ i ∈ P.orbit k, R.X i).comap (MulAut.conj (n : G)⁻¹).toMonoidHom := by
      refine iSup₂_le fun i hi y hy => ?_
      obtain ⟨j, hj, hij⟩ := P.exists_inv_mul_mul_eq hl hs hi
      have := R.inv_mul_mul_mem_X (n := fixedToN T F n) hy
        (P.length_lt hl hi) hij
      have := (le_iSup₂ (f := fun i (_ : i ∈ P.orbit k) => R.X i) j hj) this
      simpa [mul_assoc] using (show (n : G)⁻¹ * y * n ∈ _ from this)
    simpa [mul_assoc, Subgroup.mem_subgroupOf] using this hx
  simple_conj_mem {n s} hn x hx := by
    rw [h.mem_part_iff, iUnion_orbit_compl]
    exact h.conj_mem (n := fixedToN T F n) (congrArg P.weylHom hn) hx
  simple_conj_notMem {n s} hn x hx h1 := by
    exact h.conj_notMem (n := fixedToN T F n) (congrArg P.weylHom hn) hx
      fun h2 => h1 (Subtype.ext h2)

end FoldedRootGroups

end FixedPointData

end TauCeti.TitsSystem
