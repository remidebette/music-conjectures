module

public import PaperLib.Algebra.SchurRing.BasicExt
public import PaperLib.Algebra.SchurRing.CayleyAut

/-!
# The Schur ring of a permutation group, and arc-transitive Cayley digraphs

Let `P` be a group of permutations of a finite group `G` that contains the left translations. The
orbits of the stabiliser of `1` in `P` are the basic sets of a Schur ring
(`Algebra.SchurRing.ofPermGroup`), called the transitivity module of `P`.

A digraph is *arc-transitive* when its automorphisms act transitively on its arcs
(`Digraph.IsArcTransitive`). When the Cayley digraph of `S` is arc-transitive, `S` is a basic set of
the Schur ring of its automorphism group (`Algebra.SchurRing.basicSet_ofPermGroup_eq`). Conversely
the basic sets of `ofPermGroup` have arc-transitive Cayley digraphs, also inside a subgroup that is
a union of basic sets (`isArcTransitive_cayley_subgroup`) and in the quotient by a normal one
(`isArcTransitive_cayley_quotient`).

**Sources.** I. Schur's theorem is H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964,
chapter IV, sections 21 to 24. The use for arc-transitive digraphs is in I. Kovács, "Classifying
arc-transitive circulants", J. Algebraic Combin. 20 (2004) 353–358, Proposition 1, pp. 356–357.
The Lean rests on PaperLib's Schur rings and Cayley digraphs (`PaperLib/Algebra/SchurRing/`,
`PaperLib/Combinatorics/Digraph/Cayley.lean`, release v4.36.0; PaperLib is AI-written and
agent-reviewed).
-/

@[expose] public section

open Finset

/-- A digraph is **arc-transitive** when its automorphisms act transitively on its arcs. -/
def Digraph.IsArcTransitive {V : Type*} (D : Digraph V) : Prop :=
  ∀ ⦃u v u' v' : V⦄, D.Adj u v → D.Adj u' v' → ∃ e : D.Iso D, e u = u' ∧ e v = v'

namespace Algebra.SchurRing

variable {G : Type*} [Group G]

/-- The orbit of `g` under the permutations in `P` that fix `1`. -/
def stabOrbit (P : Subgroup (Equiv.Perm G)) (g : G) : Set G := {h | ∃ σ ∈ P, σ 1 = 1 ∧ σ g = h}

section Orbits

variable {P : Subgroup (Equiv.Perm G)}

theorem mem_stabOrbit_self (g : G) : g ∈ stabOrbit P g := ⟨1, P.one_mem, rfl, rfl⟩

theorem mem_stabOrbit_symm {g h : G} (hh : h ∈ stabOrbit P g) : g ∈ stabOrbit P h := by
  obtain ⟨σ, hσ, h1, rfl⟩ := hh
  exact ⟨σ⁻¹, P.inv_mem hσ, by rw [Equiv.Perm.inv_eq_iff_eq, h1], by simp⟩

theorem mem_stabOrbit_trans {g h k : G} (hh : h ∈ stabOrbit P g) (hk : k ∈ stabOrbit P h) :
    k ∈ stabOrbit P g := by
  obtain ⟨σ, hσ, h1, rfl⟩ := hh
  obtain ⟨τ, hτ, h2, rfl⟩ := hk
  exact ⟨τ * σ, P.mul_mem hτ hσ, by simp [h1, h2], rfl⟩

theorem stabOrbit_eq {g h : G} (hh : h ∈ stabOrbit P g) : stabOrbit P h = stabOrbit P g :=
  Set.ext fun _ => ⟨mem_stabOrbit_trans hh, mem_stabOrbit_trans (mem_stabOrbit_symm hh)⟩

theorem mulLeft_mem (hP : _root_.SchurRing.leftMulSubgroup G ≤ P) (g : G) : Equiv.mulLeft g ∈ P :=
  hP ⟨g, Equiv.ext fun _ => rfl⟩

/-- The relation "`x⁻¹ * y` is in a given orbit" is invariant under `P`. -/
theorem inv_mul_mem_stabOrbit (hP : _root_.SchurRing.leftMulSubgroup G ≤ P) {σ : Equiv.Perm G}
    (hσ : σ ∈ P) (x y : G) : (σ x)⁻¹ * σ y ∈ stabOrbit P (x⁻¹ * y) :=
  ⟨Equiv.mulLeft (σ x)⁻¹ * σ * Equiv.mulLeft x,
    P.mul_mem (P.mul_mem (mulLeft_mem hP _) hσ) (mulLeft_mem hP _),
    by simp only [Equiv.Perm.mul_apply, Equiv.coe_mulLeft, mul_one, inv_mul_cancel],
    by simp only [Equiv.Perm.mul_apply, Equiv.coe_mulLeft, mul_inv_cancel_left]⟩

theorem inv_mem_stabOrbit (hP : _root_.SchurRing.leftMulSubgroup G ≤ P) {g h : G}
    (hh : h ∈ stabOrbit P g) : h⁻¹ ∈ stabOrbit P g⁻¹ := by
  obtain ⟨σ, hσ, h1, rfl⟩ := hh
  simpa [h1] using inv_mul_mem_stabOrbit hP hσ g 1

end Orbits

variable [Finite G]

/-- The orbit of `g` under the permutations in `P` that fix `1`, as a finite set. -/
noncomputable def stabOrbitFinset (P : Subgroup (Equiv.Perm G)) (g : G) : Finset G :=
  (Set.toFinite (stabOrbit P g)).toFinset

theorem mem_stabOrbitFinset {P : Subgroup (Equiv.Perm G)} {g h : G} :
    h ∈ stabOrbitFinset P g ↔ h ∈ stabOrbit P g := Set.Finite.mem_toFinset _

theorem stabOrbitFinset_eq {P : Subgroup (Equiv.Perm G)} {g h : G}
    (hh : h ∈ stabOrbitFinset P g) : stabOrbitFinset P h = stabOrbitFinset P g := by
  ext x
  rw [mem_stabOrbitFinset, mem_stabOrbitFinset, stabOrbit_eq (mem_stabOrbitFinset.mp hh)]

variable (F : Type*) [Field F]

/-- An element of the group algebra that is constant on the orbits is in their span. -/
theorem mem_span_stabOrbit {P : Subgroup (Equiv.Perm G)} {α : MonoidAlgebra F G}
    (hα : ∀ g, ∀ h ∈ stabOrbitFinset P g, α.coeff h = α.coeff g) :
    α ∈ Submodule.span F (simpleQuantity F '' Set.range (stabOrbitFinset P)) := by
  classical
  have := Fintype.ofFinite G
  have hself : ∀ g, g ∈ stabOrbitFinset P g :=
    fun g => mem_stabOrbitFinset.mpr (mem_stabOrbit_self g)
  let c : Finset G → F := fun D => if h : D.Nonempty then α.coeff h.choose else 0
  have hc : ∀ g, c (stabOrbitFinset P g) = α.coeff g := fun g => by
    have hne : (stabOrbitFinset P g).Nonempty := ⟨g, hself g⟩
    simp only [c, hne, ↓reduceDIte]
    exact hα g _ hne.choose_spec
  have hsum : α = ∑ D ∈ univ.image (stabOrbitFinset P), c D • simpleQuantity F D := by
    ext x
    rw [MonoidAlgebra.coeff_sum, Finset.sum_apply',
      sum_eq_single (stabOrbitFinset P x) (fun D hD hne => ?_)
        fun h => absurd (mem_image_of_mem _ (mem_univ x)) h]
    · simp [coeff_simpleQuantity, hself x, hc x]
    · obtain ⟨y, -, rfl⟩ := mem_image.mp hD
      have hx : x ∉ stabOrbitFinset P y := fun h => hne (stabOrbitFinset_eq h).symm
      simp [coeff_simpleQuantity, hx]
  rw [hsum]
  refine Submodule.sum_mem _ fun D hD => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  obtain ⟨y, -, rfl⟩ := mem_image.mp hD
  exact ⟨_, ⟨y, rfl⟩, rfl⟩

/-- **Schur's theorem.** The orbits of the stabiliser of `1`, in a permutation group of `G` that
contains the left translations, are the basic sets of a Schur ring. -/
noncomputable def ofPermGroup (P : Subgroup (Equiv.Perm G))
    (hP : _root_.SchurRing.leftMulSubgroup G ≤ P) : SchurRing F G where
  basicSets := Set.range (stabOrbitFinset P)
  nonempty_of_mem := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g, mem_stabOrbitFinset.mpr (mem_stabOrbit_self g)⟩
  pairwiseDisjoint := by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩ hne
    exact Set.disjoint_left.mpr fun x hx hx' =>
      hne ((stabOrbitFinset_eq hx).symm.trans (stabOrbitFinset_eq hx'))
  exists_mem_basicSets g := ⟨_, ⟨g, rfl⟩, mem_stabOrbitFinset.mpr (mem_stabOrbit_self g)⟩
  one_mem_basicSets := by
    refine ⟨1, ?_⟩
    ext x
    rw [mem_stabOrbitFinset, mem_singleton]
    exact ⟨fun ⟨σ, _, h1, h⟩ => h.symm.trans h1, fun h => by rw [h]; exact mem_stabOrbit_self 1⟩
  dual_mem_basicSets := by
    rintro _ ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    ext x
    rw [mem_dual, mem_stabOrbitFinset, mem_stabOrbitFinset]
    exact ⟨fun h => by simpa using inv_mem_stabOrbit hP h,
      fun h => by simpa using inv_mem_stabOrbit hP h⟩
  mul_mem_span := by
    classical
    rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩
    refine mem_span_stabOrbit F fun g h hh => ?_
    rw [simpleQuantity_mul_coeff, simpleQuantity_mul_coeff]
    congr 1
    have key : ∀ {g h : G}, h ∈ stabOrbit P g →
        #{p ∈ stabOrbitFinset P g₁ ×ˢ stabOrbitFinset P g₂ | p.1 * p.2 = g} ≤
          #{p ∈ stabOrbitFinset P g₁ ×ˢ stabOrbitFinset P g₂ | p.1 * p.2 = h} := by
      rintro g _ ⟨σ, hσ, h1, rfl⟩
      refine card_le_card_of_injOn (fun p => (σ p.1, (σ p.1)⁻¹ * σ g)) (fun p hp => ?_)
        fun p hp q hq hpq => ?_
      · obtain ⟨hpD, hpg⟩ := mem_filter.mp (mem_coe.mp hp)
        obtain ⟨hp1, hp2⟩ := mem_product.mp hpD
        rw [mem_stabOrbitFinset] at hp1 hp2
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_stabOrbitFinset.mpr (mem_stabOrbit_trans hp1 ⟨σ, hσ, h1, rfl⟩),
            mem_stabOrbitFinset.mpr (mem_stabOrbit_trans hp2 ?_)⟩, mul_inv_cancel_left _ _⟩)
        simpa [← hpg] using inv_mul_mem_stabOrbit hP hσ p.1 g
      · have h2 := σ.injective (Prod.ext_iff.mp hpq).1
        have hp' := (mem_filter.mp (mem_coe.mp hp)).2
        have hq' := (mem_filter.mp (mem_coe.mp hq)).2
        exact Prod.ext h2 (mul_left_cancel (a := p.1) (by rw [hp', h2, hq']))
    have hh' := mem_stabOrbitFinset.mp hh
    exact le_antisymm (key (mem_stabOrbit_symm hh')) (key hh')

variable {F}

theorem mem_ofPermGroup_basicSet {P : Subgroup (Equiv.Perm G)}
    {hP : _root_.SchurRing.leftMulSubgroup G ≤ P} {g h : G} :
    h ∈ (ofPermGroup F P hP).basicSet g ↔ ∃ σ ∈ P, σ 1 = 1 ∧ σ g = h := by
  rw [(ofPermGroup F P hP).basicSet_eq_of_mem (D := stabOrbitFinset P g) ⟨g, rfl⟩
    (mem_stabOrbitFinset.mpr (mem_stabOrbit_self g))]
  exact mem_stabOrbitFinset

/-- The permutations in `P` preserve the relation "`x⁻¹ * y` is in `S`", for a union `S` of basic
sets. -/
theorem inv_mul_mem_iff {P : Subgroup (Equiv.Perm G)}
    {hP : _root_.SchurRing.leftMulSubgroup G ≤ P} {S : Set G} (hS : (ofPermGroup F P hP).IsASet S)
    {σ : Equiv.Perm G} (hσ : σ ∈ P) (x y : G) : (σ x)⁻¹ * σ y ∈ S ↔ x⁻¹ * y ∈ S := by
  have h := inv_mul_mem_stabOrbit hP hσ x y
  exact ⟨fun h1 => hS _ h1 (mem_ofPermGroup_basicSet.mpr (mem_stabOrbit_symm h)),
    fun h1 => hS _ h1 (mem_ofPermGroup_basicSet.mpr h)⟩

/-- Two pairs whose quotients are in one basic set are exchanged by an element of `P`. -/
theorem exists_mem_apply_eq {P : Subgroup (Equiv.Perm G)}
    {hP : _root_.SchurRing.leftMulSubgroup G ≤ P} {g u v u' v' : G}
    (h : u⁻¹ * v ∈ (ofPermGroup F P hP).basicSet g)
    (h' : u'⁻¹ * v' ∈ (ofPermGroup F P hP).basicSet g) : ∃ τ ∈ P, τ u = u' ∧ τ v = v' := by
  rw [← (ofPermGroup F P hP).basicSet_eq_of_mem ((ofPermGroup F P hP).basicSet_mem g) h,
    mem_ofPermGroup_basicSet] at h'
  obtain ⟨σ, hσ, h1, h2⟩ := h'
  refine ⟨Equiv.mulLeft u' * σ * Equiv.mulLeft u⁻¹,
    P.mul_mem (P.mul_mem (mulLeft_mem hP _) hσ) (mulLeft_mem hP _), ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, Equiv.coe_mulLeft, inv_mul_cancel, h1, mul_one]
  · simp only [Equiv.Perm.mul_apply, Equiv.coe_mulLeft, h2, mul_inv_cancel_left]

/-- When the Cayley digraph of `S` is arc-transitive, `S` is a basic set of the Schur ring of its
automorphism group. -/
theorem basicSet_ofPermGroup_eq {S : Set G} (hS : (Digraph.cayley G S).IsArcTransitive) {s : G}
    (hs : s ∈ S) :
    ((ofPermGroup F _ (_root_.SchurRing.leftMulSubgroup_le_cayleyDigraphAut S)).basicSet s :
      Set G) = S := by
  ext x
  rw [mem_coe, mem_ofPermGroup_basicSet]
  constructor
  · rintro ⟨σ, hσ, h1, rfl⟩
    have := (_root_.SchurRing.mem_cayleyDigraphAut_iff.mp hσ 1 s).mpr (by simpa using hs)
    simpa [h1] using this
  · intro hx
    obtain ⟨e, h1, h2⟩ := hS (u := 1) (v := s) (u' := 1) (v' := x) (by simpa using hs)
      (by simpa using hx)
    exact ⟨e.toEquiv, fun _ _ => e.map_rel_iff, h1, h2⟩

/-- A basic set inside a subgroup that is a union of basic sets has an arc-transitive Cayley digraph
in this subgroup. -/
theorem isArcTransitive_cayley_subgroup {P : Subgroup (Equiv.Perm G)}
    {hP : _root_.SchurRing.leftMulSubgroup G ≤ P} {H : Subgroup G}
    (hH : (ofPermGroup F P hP).IsASubgroup H) (g : G) :
    (Digraph.cayley H {h : H | (h : G) ∈ (ofPermGroup F P hP).basicSet g}).IsArcTransitive := by
  intro u v u' v' huv huv'
  rw [Digraph.cayley_adj, Set.mem_ofPred_eq] at huv huv'
  obtain ⟨τ, hτ, hτu, hτv⟩ := exists_mem_apply_eq huv huv'
  have hτH : ∀ x, τ x ∈ H ↔ x ∈ H := fun x => by
    have h3 := inv_mul_mem_iff hH hτ u x
    rw [hτu] at h3
    simpa [Subgroup.mul_mem_cancel_left] using h3
  refine ⟨⟨τ.subtypePerm hτH, fun {a b} => ?_⟩, Subtype.ext hτu, Subtype.ext hτv⟩
  exact inv_mul_mem_iff ((ofPermGroup F P hP).isASet_basicSet g) hτ a b

/-- The image of a basic set in the quotient by a normal subgroup that is a union of basic sets has
an arc-transitive Cayley digraph. -/
theorem isArcTransitive_cayley_quotient {P : Subgroup (Equiv.Perm G)}
    {hP : _root_.SchurRing.leftMulSubgroup G ≤ P} {H : Subgroup G} [H.Normal]
    (hH : (ofPermGroup F P hP).IsASubgroup H) (g : G) :
    (Digraph.cayley (G ⧸ H)
      (QuotientGroup.mk '' ((ofPermGroup F P hP).basicSet g : Set G))).IsArcTransitive := by
  -- an element of `P` acts on the quotient
  have hmk : ∀ {σ : Equiv.Perm G}, σ ∈ P → ∀ a b : G,
      (QuotientGroup.mk a : G ⧸ H) = QuotientGroup.mk b ↔
        (QuotientGroup.mk (σ a) : G ⧸ H) = QuotientGroup.mk (σ b) := fun hσ a b => by
    rw [QuotientGroup.eq, QuotientGroup.eq]
    exact (inv_mul_mem_iff hH hσ a b).symm
  have hadj : ∀ a b : G, (Digraph.cayley (G ⧸ H)
      (QuotientGroup.mk '' ((ofPermGroup F P hP).basicSet g : Set G))).Adj a b ↔
        ∃ c, (QuotientGroup.mk c : G ⧸ H) = QuotientGroup.mk b ∧
          a⁻¹ * c ∈ (ofPermGroup F P hP).basicSet g := by
    intro a b
    rw [Digraph.cayley_adj]
    constructor
    · rintro ⟨s, hs, hsab⟩
      refine ⟨a * s, ?_, by simpa using hs⟩
      rw [QuotientGroup.mk_mul, hsab, mul_inv_cancel_left]
    · rintro ⟨c, hc, hcs⟩
      exact ⟨a⁻¹ * c, hcs, by rw [← hc]; rfl⟩
  intro u v u' v' huv huv'
  induction u using QuotientGroup.induction_on with | H u => ?_
  induction v using QuotientGroup.induction_on with | H v => ?_
  induction u' using QuotientGroup.induction_on with | H u' => ?_
  induction v' using QuotientGroup.induction_on with | H v' => ?_
  obtain ⟨c, hc, huc⟩ := (hadj u v).mp huv
  obtain ⟨c', hc', huc'⟩ := (hadj u' v').mp huv'
  obtain ⟨τ, hτ, hτu, hτc⟩ := exists_mem_apply_eq huc huc'
  let e : Equiv.Perm (G ⧸ H) := Quotient.congr τ fun a b =>
    Quotient.eq''.symm.trans ((hmk hτ a b).trans Quotient.eq'')
  have he : ∀ a : G, e (QuotientGroup.mk a) = QuotientGroup.mk (τ a) := fun _ => rfl
  refine ⟨⟨e, fun {a b} => ?_⟩, (he u).trans (congrArg _ hτu), ?_⟩
  · induction a using QuotientGroup.induction_on with | H a => ?_
    induction b using QuotientGroup.induction_on with | H b => ?_
    rw [he, he, hadj, hadj]
    constructor
    · rintro ⟨d, hd, had⟩
      refine ⟨τ.symm d, (hmk hτ _ _).mpr (by rw [τ.apply_symm_apply, hd]), ?_⟩
      refine (inv_mul_mem_iff ((ofPermGroup F P hP).isASet_basicSet g) hτ _ _).mp ?_
      rwa [τ.apply_symm_apply]
    · rintro ⟨d, hd, had⟩
      exact ⟨τ d, (hmk hτ _ _).mp hd,
        (inv_mul_mem_iff ((ofPermGroup F P hP).isASet_basicSet g) hτ _ _).mpr had⟩
  · change e (QuotientGroup.mk v) = _
    rw [← hc, he, hτc, hc']

end Algebra.SchurRing
