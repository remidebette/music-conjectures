module

public import Mathlib.Data.Fintype.Defs
public import MusicConjectures.Regions.FoldedGraph
public import MusicConjectures.Regions.GridSwaps
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Notation
public import MusicConjectures.Regions.PeriodicGraphs

/-!
# Spanning trees of the folded graph are domains with a tree inside

Setting of `MusicConjectures.FoldedGraph`: a graph `G` on `V`, a group `Γ` acting on `V` by
automorphisms, freely, with finitely many orbits. There the edges of the folded graph
(`FEdge`) are the edges of `G` themselves, not divided by `Γ`, which is what the leaf exchanges
need but makes the trees infinitely many as soon as `Γ` is infinite. To count, an edge of the
folded graph is here an edge of `G` **up to `Γ`** (`QEdge`, the quotient by `edgeSetoid`), with
the same ends (`qends`): this is the folded multigraph of the note, where the edges of `G`
between two orbits that are moves of each other count once.

**Main result** (`foldEquiv`): fix a vertex `v0`. The spanning trees of the folded multigraph
are in bijection with the pairs (a connected fundamental domain containing `v0`, a spanning tree
of the subgraph of `G` induced on it). One way, a tree inside the domain is folded edge by edge
(`fold`); the other way, a folded tree is lifted from `v0` one edge at a time
(`exists_qTreeOfReps`), and the lift containing `v0` is unique (`QTreeOfReps.unique`, from
`TreeOfReps.unique` of `MusicConjectures.FoldedGraph`).

Counting corollaries: `card_foldedTrees` (the number of folded trees is the number of such
pairs) and `card_foldedTrees_eq_sum` (it is the sum, over the connected fundamental domains
containing `v0`, of the number of spanning trees inside each, when those domains are finitely
many). Every domain taken up to `Γ` has exactly one move containing `v0`, by freeness, so the
sum runs over the domains up to `Γ`.

**On the square grid** (`card_foldedTrees_grid`): with `L` a subgroup of `ℤⁿ` of finite index
`m`, the folded trees number `m` times the sum, over the connected domains up to *all*
translations of `ℤⁿ` (`GDomClass`), of the spanning trees inside each (`treeCount`). A region up
to translation has exactly `m` translates containing `0`, one per point (`natCard_fiber`), and
finitely many connected domains contain `0`, as they lie in the ℓ¹ ball of radius `m`
(`finite_domAt`).

This is the identity "spanning trees of the folded graph = m · W" of
`notes/problems/mo-92966.md` (section "Counting"), before passing from `Γ` to all the
translations of the grid. The argument is the one written there (step 1 of "A proof by the
folded graph and its trees"); the formal proof is ours. Up to `Γ` the folded multigraph is
Serre's quotient graph (*Trees*, ch. I, §3.1, p. 25), and a pair (domain, tree inside it) is a
tree of representatives in his sense: `foldEquiv` counts the trees of representatives through
`v0`.

Mathlib results relied on: `SimpleGraph.isTree_iff_connected_and_card`, `Nat.card_sigma`,
`SimpleGraph.Iso.isTree_iff`, `SimpleGraph.Walk.IsPath.length_lt`, `Finset.sum_fiberwise`,
`AddSubgroup.IsComplement.card_left`, `IsCancelSMul` (Mathlib's class for a free action).
-/

@[expose] public section

namespace MusicConjectures.Periodic

open MusicConjectures.LeafExchange Pointwise

universe uV uΓ

variable {V : Type uV} {G : SimpleGraph V} {Γ : Type uΓ} [Group Γ] [MulAction Γ V]

theorem orb_comp_smul (γ : Γ) : (orb Γ ∘ (γ • ·) : V → Orb V Γ) = orb Γ :=
  funext fun x => orb_smul γ x

variable (G Γ) in
/-- Two edges of the folded graph are moves of each other by `Γ`. -/
def edgeSetoid : Setoid (FEdge G Γ) where
  r f f' := ∃ γ : Γ, f'.1 = f.1.map (γ • ·)
  iseqv := {
    refl := fun f => ⟨1, by simp⟩
    symm := fun {f f'} ⟨γ, h⟩ => ⟨γ⁻¹, by
      rw [h, Sym2.map_map]
      have : ((γ⁻¹ • ·) ∘ (γ • ·) : V → V) = id := funext fun x => inv_smul_smul γ x
      rw [this, Sym2.map_id, id]⟩
    trans := fun {f f' f''} ⟨γ, h⟩ ⟨δ, h'⟩ => ⟨δ * γ, by
      rw [h', h, Sym2.map_map]
      have : ((δ • ·) ∘ (γ • ·) : V → V) = ((δ * γ) • ·) := funext fun x => (mul_smul δ γ x).symm
      rw [this]⟩ }

variable (G Γ) in
/-- The edges of the folded multigraph: the edges of `G` between two orbits, up to `Γ`. -/
def QEdge : Type uV :=
  Quotient (edgeSetoid G Γ)

/-- The class of an edge. -/
def qmk (f : FEdge G Γ) : QEdge G Γ :=
  Quotient.mk (edgeSetoid G Γ) f

theorem qmk_eq_iff {f f' : FEdge G Γ} : qmk f = qmk f' ↔ ∃ γ : Γ, f'.1 = f.1.map (γ • ·) :=
  Quotient.eq

theorem qmk_surjective : Function.Surjective (qmk : FEdge G Γ → QEdge G Γ) :=
  Quotient.mk_surjective

/-- The ends of an edge of the folded multigraph: two orbits. -/
def qends : QEdge G Γ → Sym2 (Orb V Γ) :=
  Quotient.lift fends fun f f' (h : ∃ γ : Γ, f'.1 = f.1.map (γ • ·)) => by
    obtain ⟨γ, h⟩ := h
    change f.1.map (orb Γ) = f'.1.map (orb Γ)
    rw [h, Sym2.map_map, orb_comp_smul]

@[simp]
theorem qends_qmk (f : FEdge G Γ) : qends (qmk f) = fends f :=
  rfl

theorem fends_out (q : QEdge G Γ) : fends (Quotient.out q) = qends q := by
  conv_rhs => rw [← Quotient.out_eq q]
  rfl

theorem qmk_out (q : QEdge G Γ) : qmk (Quotient.out q) = q :=
  Quotient.out_eq q

/-- An edge of `G` moved by an automorphism in `Γ`. -/
theorem smul_mem_fedge (hG : ActsByAutomorphisms G Γ) (γ : Γ) {z : Sym2 V}
    (hz : z ∈ G.edgeSet ∧ ¬ (z.map (orb Γ)).IsDiag) :
    z.map (γ • ·) ∈ G.edgeSet ∧ ¬ ((z.map (γ • ·)).map (orb Γ)).IsDiag := by
  refine ⟨?_, by rw [Sym2.map_map, orb_comp_smul]; exact hz.2⟩
  obtain ⟨h1, -⟩ := hz
  induction z using Sym2.ind with
  | h x y => rw [Sym2.map_mk]; exact hG γ x y h1

/-- An edge of the folded graph moved by `γ`. -/
def FEdge.smul (hG : ActsByAutomorphisms G Γ) (γ : Γ) (f : FEdge G Γ) : FEdge G Γ :=
  ⟨f.1.map (γ • ·), smul_mem_fedge hG γ f.2⟩

theorem qmk_smul (hG : ActsByAutomorphisms G Γ) (γ : Γ) (f : FEdge G Γ) :
    qmk (f.smul hG γ) = qmk f :=
  (qmk_eq_iff.mpr ⟨γ, rfl⟩).symm

/-- **An edge up to `Γ` has at most one move inside a fundamental domain**, the action being
free. -/
theorem eq_of_qmk_eq [IsCancelSMul Γ V] {D : Set V}
    (hD : IsFundamentalDomain Γ D) {f f' : FEdge G Γ} (h : qmk f = qmk f')
    (hf : ∀ v ∈ f.1, v ∈ D) (hf' : ∀ v ∈ f'.1, v ∈ D) : f = f' := by
  obtain ⟨γ, hγ⟩ := qmk_eq_iff.mp h
  obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep f.1
  have hx : x ∈ f.1 := by rw [← hxy]; exact Sym2.mem_mk_left _ _
  have hγx : γ • x ∈ f'.1 := by rw [hγ]; exact Sym2.mem_map.mpr ⟨x, hx, rfl⟩
  have h1 : x = γ • x := hD.eq_of_smul (hf x hx) (hf' _ hγx) γ rfl
  have h2 : γ = 1 := IsCancelSMul.eq_one_of_smul h1.symm
  subst h2
  exact Subtype.ext (by rw [hγ]; simp)

/-! ### The vertices of a fundamental domain -/

variable [Fintype (Orb V Γ)]

omit [Fintype (Orb V Γ)] in
theorem IsFundamentalDomain.bijective_orb {D : Set V} (hD : IsFundamentalDomain Γ D) :
    Function.Bijective (fun d : D => orb Γ d.1) := by
  refine ⟨fun d e h => Subtype.ext (hD.eq_of_orb d.2 e.2 h), fun o => ?_⟩
  obtain ⟨d, hd, rfl⟩ := hD.exists_rep o
  exact ⟨⟨d, hd⟩, rfl⟩

theorem IsFundamentalDomain.finite_type {D : Set V} (hD : IsFundamentalDomain Γ D) : Finite D :=
  Finite.of_injective _ hD.bijective_orb.1

/-- A fundamental domain has as many vertices as there are orbits. -/
theorem IsFundamentalDomain.natCard {D : Set V} (hD : IsFundamentalDomain Γ D) :
    Nat.card D = Fintype.card (Orb V Γ) := by
  rw [Nat.card_eq_of_bijective _ hD.bijective_orb, Nat.card_eq_fintype_card]

/-! ### Folding a tree inside a domain -/

section Fold

variable {D : Set V} (hD : IsFundamentalDomain Γ D) {H : SimpleGraph D} (hH : H ≤ G.induce D)

omit [Fintype (Orb V Γ)] in
include hD hH in
/-- An edge of a subgraph of `G` induced on a fundamental domain joins two orbits. -/
theorem fedge_of_le {z : Sym2 D} (hz : z ∈ H.edgeSet) :
    z.map Subtype.val ∈ G.edgeSet ∧ ¬ ((z.map Subtype.val).map (orb Γ)).IsDiag := by
  induction z using Sym2.ind with
  | h a b =>
    have hab : H.Adj a b := hz
    have hG : G.Adj a.1 b.1 := SimpleGraph.induce_adj.mp (hH hab)
    refine ⟨by simpa using hG, ?_⟩
    rw [Sym2.map_mk, Sym2.map_mk, Sym2.mk_isDiag_iff]
    exact fun h => hab.ne (Subtype.ext (hD.eq_of_orb a.2 b.2 h))

/-- An edge of `H`, as an edge of the folded graph. -/
def toF (z : H.edgeSet) : FEdge G Γ :=
  ⟨z.1.map Subtype.val, fedge_of_le hD hH z.2⟩

omit [Fintype (Orb V Γ)] in
theorem toF_mem {z : H.edgeSet} {v : V} (hv : v ∈ (toF hD hH z).1) : v ∈ D := by
  obtain ⟨a, -, rfl⟩ := Sym2.mem_map.mp hv
  exact a.2

include hD in
theorem finite_edgeSet_of_domain : Finite H.edgeSet := by
  have := hD.finite_type
  infer_instance

/-- The folded tree: the edges of `H`, each taken up to `Γ`. -/
noncomputable def fold : Finset (QEdge G Γ) :=
  haveI := finite_edgeSet_of_domain hD (H := H)
  (Set.finite_range (fun z : H.edgeSet => qmk (toF hD hH z))).toFinset

theorem mem_fold {q : QEdge G Γ} : q ∈ fold hD hH ↔ ∃ z : H.edgeSet, qmk (toF hD hH z) = q := by
  simp [fold]

omit [Fintype (Orb V Γ)] in
theorem toF_injective [IsCancelSMul Γ V] {z z' : H.edgeSet}
    (h : qmk (toF hD hH z) = qmk (toF hD hH z')) : z = z' := by
  have h' := eq_of_qmk_eq hD h (fun v hv => toF_mem hD hH hv) (fun v hv => toF_mem hD hH hv)
  exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h'))

/-- The folded tree has as many edges as `H`. -/
theorem card_fold [IsCancelSMul Γ V] :
    (fold hD hH).card = Nat.card H.edgeSet := by
  rw [← Nat.card_eq_finsetCard]
  refine (Nat.card_eq_of_bijective (fun z : H.edgeSet => (⟨qmk (toF hD hH z),
    (mem_fold hD hH).mpr ⟨z, rfl⟩⟩ : {q // q ∈ fold hD hH})) ⟨fun z z' h => ?_, ?_⟩).symm
  · exact toF_injective hD hH (congrArg Subtype.val h)
  · rintro ⟨q, hq⟩
    obtain ⟨z, rfl⟩ := (mem_fold hD hH).mp hq
    exact ⟨z, rfl⟩

/-- **A spanning tree inside a fundamental domain folds to a spanning tree of the folded
multigraph.** -/
theorem isSTree_fold [IsCancelSMul Γ V] (hT : H.IsTree) :
    IsSTree qends (fold hD hH) := by
  have := hD.finite_type
  refine ⟨?_, ?_⟩
  · intro X h1 h2
    obtain ⟨o, ho⟩ := h1
    obtain ⟨o', ho'⟩ := h2
    obtain ⟨d, hd, rfl⟩ := hD.exists_rep o
    obtain ⟨d', hd', rfl⟩ := hD.exists_rep o'
    obtain ⟨a, ha, b, hb, hab⟩ := LeafExchange.exists_adj_of_connected hT.connected
      (X := {d : D | orb Γ d.1 ∈ X}) ⟨⟨d, hd⟩, ho⟩ ⟨⟨d', hd'⟩, ho'⟩
    let z : H.edgeSet := ⟨s(a, b), hab⟩
    exact ⟨qmk (toF hD hH z), (mem_fold hD hH).mpr ⟨z, rfl⟩, orb Γ a.1, orb Γ b.1, rfl, ha, hb⟩
  · rw [card_fold hD hH, ← hD.natCard]
    exact (SimpleGraph.isTree_iff_connected_and_card.mp hT).2

end Fold

/-! ### Lifting a folded tree -/

/-- `D` carries a tree of representatives over the folded edges `T` taken up to `Γ` (Serre's
quotient graph, *Trees*, ch. I, §3.1, p. 25): a fundamental domain holding both ends of a move
of each (as `TreeOfReps` of `MusicConjectures.FoldedGraph`). -/
def QTreeOfReps (D : Set V) (T : Finset (QEdge G Γ)) : Prop :=
  IsFundamentalDomain Γ D ∧ ∀ q ∈ T, ∃ f : FEdge G Γ, qmk f = q ∧ ∀ v ∈ f.1, v ∈ D

theorem qTreeOfReps_fold {D : Set V} (hD : IsFundamentalDomain Γ D) {H : SimpleGraph D}
    (hH : H ≤ G.induce D) : QTreeOfReps D (fold hD hH) := by
  refine ⟨hD, fun q hq => ?_⟩
  obtain ⟨z, rfl⟩ := (mem_fold hD hH).mp hq
  exact ⟨toF hD hH z, rfl, fun v hv => toF_mem hD hH hv⟩

/-- One edge of `G` chosen in each class: back to the setting of
`MusicConjectures.FoldedGraph`. -/
noncomputable def outT (T : Finset (QEdge G Γ)) : Finset (FEdge G Γ) :=
  open Classical in T.image Quotient.out

omit [Fintype (Orb V Γ)] in
theorem mem_outT {T : Finset (QEdge G Γ)} {f : FEdge G Γ} :
    f ∈ outT T ↔ ∃ q ∈ T, Quotient.out q = f := by
  classical
  exact Finset.mem_image

theorem isSTree_outT {T : Finset (QEdge G Γ)} (hT : IsSTree qends T) : IsSTree fends (outT T) := by
  classical
  refine ⟨fun X h1 h2 => ?_, ?_⟩
  · obtain ⟨q, hq, a, b, hab, ha, hb⟩ := hT.1 X h1 h2
    exact ⟨Quotient.out q, mem_outT.mpr ⟨q, hq, rfl⟩, a, b, by rw [fends_out, hab], ha, hb⟩
  · have hinj : Function.Injective (Quotient.out : QEdge G Γ → FEdge G Γ) := fun a b h => by
      exact (qmk_out a).symm.trans ((congrArg qmk h).trans (qmk_out b))
    have : (outT T).card = T.card := Finset.card_image_of_injective T hinj
    rw [this]
    exact hT.2

omit [Fintype (Orb V Γ)] in
theorem treeOfReps_outT {D : Set V} {T : Finset (QEdge G Γ)} (hD : QTreeOfReps D T) :
    TreeOfReps D (outT T) := by
  refine ⟨hD.1, fun f hf => ?_⟩
  obtain ⟨q, hq, rfl⟩ := mem_outT.mp hf
  obtain ⟨g, hgq, hg⟩ := hD.2 q hq
  obtain ⟨γ, hγ⟩ := qmk_eq_iff.mp ((qmk_out q).trans hgq.symm)
  exact ⟨γ, fun v hv => hg v (hγ ▸ hv)⟩

/-- **A folded spanning tree lifts to a fundamental domain containing any given vertex**,
built one edge at a time from `v0`. -/
theorem exists_qTreeOfReps (hG : ActsByAutomorphisms G Γ) {T : Finset (QEdge G Γ)}
    (hT : IsSTree qends T) (v0 : V) : ∃ D : Set V, v0 ∈ D ∧ QTreeOfReps D T := by
  classical
  have key : ∀ k, k + 1 ≤ Fintype.card (Orb V Γ) → ∃ A : Finset V, ∃ S ⊆ T, v0 ∈ A ∧
      A.card = k + 1 ∧ S.card = k ∧ Set.InjOn (orb Γ) (A : Set V) ∧
      ∀ q ∈ S, ∃ f : FEdge G Γ, qmk f = q ∧ ∀ v ∈ f.1, v ∈ A := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨{v0}, ∅, Finset.empty_subset _, by simp, by simp, by simp, by simp, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨A, S, hST, hv0, hA, hS, hinj, hlift⟩ := ih (by omega)
      let X : Set (Orb V Γ) := orb Γ '' (A : Set V)
      have hXc : Xᶜ.Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
        have : Fintype.card (Orb V Γ) ≤ A.card := by
          calc Fintype.card (Orb V Γ) = (Finset.univ : Finset (Orb V Γ)).card :=
                Finset.card_univ.symm
            _ ≤ (A.image (orb Γ)).card := Finset.card_le_card (fun o _ => by
                have : o ∈ X := h ▸ Set.mem_univ o
                obtain ⟨d, hd, rfl⟩ := this
                exact Finset.mem_image_of_mem _ hd)
            _ ≤ A.card := Finset.card_image_le
        omega
      obtain ⟨q, hq, a, b, hab, ha, hb⟩ := hT.1 X ⟨orb Γ v0, v0, hv0, rfl⟩ hXc
      obtain ⟨f, rfl⟩ := qmk_surjective q
      obtain ⟨x, y, hfxy, hxa, hyb, -, -, -⟩ :=
        exists_ends_of_lift (γ := (1 : Γ)) (D := Set.univ) (fun _ _ => trivial) hab
      obtain ⟨d, hd, rfl⟩ := ha
      obtain ⟨γ, hγ⟩ := orb_eq_iff'.mp hxa.symm
      have hyA : γ • y ∉ A := fun h => hb ⟨γ • y, h, by rw [orb_smul, hyb]⟩
      have hfS : qmk f ∉ S := by
        intro h
        obtain ⟨g, hgf, hg⟩ := hlift _ h
        have he : fends g = s(orb Γ d, b) := by rw [← qends_qmk, hgf]; exact hab
        have hbg : b ∈ g.1.map (orb Γ) := by
          change b ∈ fends g
          rw [he]
          exact Sym2.mem_mk_right _ _
        obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.mp hbg
        exact hb ⟨v, hg v hv, rfl⟩
      refine ⟨insert (γ • y) A, insert (qmk f) S, Finset.insert_subset hq hST,
        Finset.mem_insert_of_mem hv0, by rw [Finset.card_insert_of_notMem hyA, hA],
        by rw [Finset.card_insert_of_notMem hfS, hS], ?_, ?_⟩
      · rw [Finset.coe_insert, Set.injOn_insert (by simpa using hyA)]
        exact ⟨hinj, fun h => hb (by rwa [orb_smul, hyb] at h)⟩
      · intro q hq'
        rcases Finset.mem_insert.mp hq' with rfl | hq'
        · refine ⟨f.smul hG γ, qmk_smul hG γ f, fun v hv => ?_⟩
          change v ∈ f.1.map (γ • ·) at hv
          rw [hfxy, Sym2.map_mk, Sym2.mem_iff] at hv
          rcases hv with rfl | rfl
          · rw [hγ]
            exact Finset.mem_insert_of_mem hd
          · exact Finset.mem_insert_self _ _
        · obtain ⟨g, hg, hgA⟩ := hlift q hq'
          exact ⟨g, hg, fun v hv => Finset.mem_insert_of_mem (hgA v hv)⟩
  have hpos : 0 < Fintype.card (Orb V Γ) := Fintype.card_pos_iff.mpr ⟨orb Γ v0⟩
  obtain ⟨A, S, hST, hv0, hA, hS, hinj, hlift⟩ :=
    key (Fintype.card (Orb V Γ) - 1) (by omega)
  have himg : A.image (orb Γ) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, hA]; omega)
  have hSD : S = T := Finset.eq_of_subset_of_card_le hST (by have := hT.2; omega)
  subst hSD
  refine ⟨A, hv0, fun x => ?_, fun q hq => ?_⟩
  · obtain ⟨d, hd, hdx⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ (orb Γ x))
    obtain ⟨γ, hγ⟩ := orb_eq_iff'.mp hdx.symm
    refine ⟨d, ⟨hd, γ, hγ⟩, ?_⟩
    rintro e ⟨he, δ, hδ⟩
    have : orb Γ x = orb Γ e := orb_eq_iff'.mpr ⟨δ, hδ⟩
    exact hinj he hd (this.symm.trans hdx.symm)
  · obtain ⟨f, hf, hfA⟩ := hlift q hq
    exact ⟨f, hf, fun v hv => hfA v hv⟩

/-- **The lift containing `v0` is unique**, the action being free. -/
theorem QTreeOfReps.unique [IsCancelSMul Γ V] {T : Finset (QEdge G Γ)}
    (hT : IsSTree qends T) {D D' : Set V} (hD : QTreeOfReps D T) (hD' : QTreeOfReps D' T) {v0 : V}
    (h0 : v0 ∈ D) (h0' : v0 ∈ D') : D = D' := by
  obtain ⟨γ, hγ⟩ := TreeOfReps.unique (isSTree_outT hT) (treeOfReps_outT hD) (treeOfReps_outT hD')
  rw [hγ] at h0'
  obtain ⟨d, hd, hdv⟩ := h0'
  have h1 : d = v0 := hD.1.eq_of_smul hd h0 γ hdv
  subst h1
  have h2 : γ = 1 := IsCancelSMul.eq_one_of_smul hdv
  subst h2
  rw [hγ]
  simp

/-- The tree inside `D` whose edges are the moves of the edges of `T` lying in `D`. -/
def treeOf (D : Set V) (T : Finset (QEdge G Γ)) : SimpleGraph D where
  Adj a b := ∃ f : FEdge G Γ, qmk f ∈ T ∧ f.1 = s(a.1, b.1)
  symm := ⟨fun _ _ ⟨f, hf, h⟩ => ⟨f, hf, by rw [h, Sym2.eq_swap]⟩⟩
  loopless := ⟨fun a ⟨f, _, h⟩ => f.2.2 (by rw [h, Sym2.map_mk]; exact Sym2.mk_isDiag_iff.mpr rfl)⟩

omit [Fintype (Orb V Γ)] in
theorem treeOf_le (D : Set V) (T : Finset (QEdge G Γ)) : treeOf D T ≤ G.induce D := by
  rintro a b ⟨f, -, h⟩
  have := f.2.1
  rw [h] at this
  exact SimpleGraph.induce_adj.mpr this

theorem fold_treeOf {D : Set V} {T : Finset (QEdge G Γ)} (hD : QTreeOfReps D T) :
    fold hD.1 (treeOf_le D T) = T := by
  ext q
  constructor
  · intro hq
    obtain ⟨⟨z, hz⟩, rfl⟩ := (mem_fold hD.1 (treeOf_le D T)).mp hq
    induction z using Sym2.ind with
    | h a b =>
      obtain ⟨f, hfT, hf⟩ := id hz
      have e : toF hD.1 (treeOf_le D T) ⟨s(a, b), hz⟩ = f := Subtype.ext (by rw [hf]; rfl)
      rw [e]
      exact hfT
  · intro hq
    obtain ⟨f, hfq, hfD⟩ := hD.2 q hq
    obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep f.1
    have hxy' : f.1 = s(x, y) := hxy.symm
    have hx : x ∈ D := hfD x (by rw [hxy']; exact Sym2.mem_mk_left _ _)
    have hy : y ∈ D := hfD y (by rw [hxy']; exact Sym2.mem_mk_right _ _)
    have hz : s((⟨x, hx⟩ : D), ⟨y, hy⟩) ∈ (treeOf D T).edgeSet := ⟨f, hfq ▸ hq, hxy'⟩
    refine (mem_fold hD.1 (treeOf_le D T)).mpr ⟨⟨_, hz⟩, ?_⟩
    have e : toF hD.1 (treeOf_le D T) ⟨_, hz⟩ = f := Subtype.ext (by rw [hxy']; rfl)
    rw [e, hfq]

/-- **The lift of a folded spanning tree is a spanning tree of the domain.** -/
theorem treeOf_isTree [IsCancelSMul Γ V] {D : Set V}
    {T : Finset (QEdge G Γ)} (hD : QTreeOfReps D T) (hT : IsSTree qends T) : (treeOf D T).IsTree := by
  have := hD.1.finite_type
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · have hne : Nonempty (Orb V Γ) := Fintype.card_pos_iff.mp (by have := hT.2; omega)
    obtain ⟨o0⟩ := hne
    obtain ⟨d0, hd0, -⟩ := hD.1.exists_rep o0
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨d0, hd0⟩, ?_⟩
    let X : Set (Orb V Γ) := {o | ∃ d, ∃ hd : d ∈ D, orb Γ d = o ∧
      (treeOf D T).Reachable ⟨d0, hd0⟩ ⟨d, hd⟩}
    have hX : X = Set.univ := by
      by_contra hX
      obtain ⟨q, hq, a, b, hab, ha, hb⟩ := hT.1 X ⟨orb Γ d0, d0, hd0, rfl, .refl _⟩
        (by simpa [Set.nonempty_compl] using hX)
      obtain ⟨f, rfl, hfD⟩ := hD.2 q hq
      obtain ⟨x, y, hfxy, hxa, hyb, hx, hy, -⟩ := exists_ends_of_lift (γ := (1 : Γ)) (D := D)
        (fun v hv => hfD v (by simpa using hv)) hab
      rw [one_smul] at hx hy
      obtain ⟨d, hdD, hda, hr⟩ := ha
      have hdx : d = x := hD.1.eq_of_orb hdD hx (hda.trans hxa.symm)
      subst hdx
      exact hb ⟨y, hy, hyb, hr.trans (SimpleGraph.Adj.reachable ⟨f, hq, hfxy⟩)⟩
    intro d
    have : orb Γ d.1 ∈ X := hX ▸ Set.mem_univ _
    obtain ⟨e, he, hed, hr⟩ := this
    rwa [show (⟨e, he⟩ : D) = d from Subtype.ext (hD.1.eq_of_orb he d.2 hed)] at hr
  · rw [← card_fold hD.1 (treeOf_le D T), fold_treeOf hD, hD.1.natCard]
    exact hT.2

/-! ### The bijection and the count -/

variable (G Γ) in
/-- The connected fundamental domains containing `v0`: one in each class up to `Γ`. -/
abbrev DomAt (v0 : V) : Type uV :=
  {D : Set V // IsConnectedDomain G Γ D ∧ v0 ∈ D}

variable (G) in
/-- The spanning trees of the subgraph of `G` induced on `D`. -/
abbrev TreesIn (D : Set V) : Type uV :=
  {H : SimpleGraph D // H ≤ G.induce D ∧ H.IsTree}

variable (G Γ) in
/-- The spanning trees of the folded multigraph. -/
abbrev FoldedTrees : Type uV :=
  {T : Finset (QEdge G Γ) // IsSTree qends T}

/-- From a domain and a tree inside it to the folded tree. -/
noncomputable def foldMap [IsCancelSMul Γ V] (v0 : V) :
    (Σ D : DomAt G Γ v0, TreesIn G D.1) → FoldedTrees G Γ :=
  fun p => ⟨fold p.1.2.1.1 p.2.2.1, isSTree_fold p.1.2.1.1 p.2.2.1 p.2.2.2⟩

/-- Two trees inside one domain with the same folded tree are equal. -/
theorem adj_of_fold_eq [IsCancelSMul Γ V] {D : Set V}
    (hD : IsFundamentalDomain Γ D) {H H' : SimpleGraph D} (hH : H ≤ G.induce D)
    (hH' : H' ≤ G.induce D) (h : fold hD hH = fold hD hH') {a b : D} (hab : H.Adj a b) :
    H'.Adj a b := by
  let z : H.edgeSet := ⟨s(a, b), hab⟩
  have hz : qmk (toF hD hH z) ∈ fold hD hH' := h ▸ (mem_fold hD hH).mpr ⟨z, rfl⟩
  obtain ⟨z', hz'⟩ := (mem_fold hD hH').mp hz
  have e := eq_of_qmk_eq hD hz' (fun v hv => toF_mem hD hH' hv)
    (fun v hv => toF_mem hD hH hv)
  have e' : z'.1 = s(a, b) :=
    Sym2.map.injective Subtype.val_injective (congrArg Subtype.val e)
  have := z'.2
  rw [e'] at this
  exact this

theorem foldMap_bijective (hG : ActsByAutomorphisms G Γ) [IsCancelSMul Γ V] (v0 : V) :
    Function.Bijective (foldMap (G := G) (Γ := Γ) v0) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨D, hD, h0⟩, H, hH, hHt⟩ ⟨⟨D', hD', h0'⟩, H', hH', hHt'⟩ h
    have h' : fold hD.1 hH = fold hD'.1 hH' := congrArg Subtype.val h
    have hDD : D = D' := QTreeOfReps.unique (isSTree_fold hD.1 hH hHt)
      (qTreeOfReps_fold hD.1 hH) (h' ▸ qTreeOfReps_fold hD'.1 hH') h0 h0'
    subst hDD
    have hHH : H = H' := SimpleGraph.ext <| funext fun a => funext fun b => propext
      ⟨adj_of_fold_eq hD.1 hH hH' h', adj_of_fold_eq hD.1 hH' hH h'.symm⟩
    subst hHH
    rfl
  · rintro ⟨T, hT⟩
    obtain ⟨D, h0, hD⟩ := exists_qTreeOfReps hG hT v0
    have htree := treeOf_isTree hD hT
    refine ⟨⟨⟨D, ⟨hD.1, htree.connected.mono (treeOf_le D T)⟩, h0⟩,
      ⟨treeOf D T, treeOf_le D T, htree⟩⟩, Subtype.ext (fold_treeOf hD)⟩

/-- **The bijection.** Spanning trees of the folded multigraph correspond to the pairs (a
connected fundamental domain containing `v0`, a spanning tree inside it). -/
noncomputable def foldEquiv (hG : ActsByAutomorphisms G Γ) [IsCancelSMul Γ V] (v0 : V) :
    (Σ D : DomAt G Γ v0, TreesIn G D.1) ≃ FoldedTrees G Γ :=
  Equiv.ofBijective _ (foldMap_bijective hG v0)

/-- **The count, as pairs.** -/
theorem card_foldedTrees (hG : ActsByAutomorphisms G Γ) [IsCancelSMul Γ V] (v0 : V) :
    Nat.card (FoldedTrees G Γ) = Nat.card (Σ D : DomAt G Γ v0, TreesIn G D.1) :=
  (Nat.card_congr (foldEquiv hG v0)).symm

omit [Fintype (Orb V Γ)] in
theorem finite_treesIn {D : Set V} [Finite D] : Finite (TreesIn G D) := by
  have : Finite (SimpleGraph D) :=
    Finite.of_injective (fun H : SimpleGraph D => H.Adj) fun _ _ h => SimpleGraph.ext h
  infer_instance

/-- **The count, as a sum.** The number of spanning trees of the folded multigraph is the sum,
over the connected fundamental domains containing `v0`, of the number of spanning trees of the
subgraph of `G` induced on each. -/
theorem card_foldedTrees_eq_sum (hG : ActsByAutomorphisms G Γ)
    [IsCancelSMul Γ V] (v0 : V) [Fintype (DomAt G Γ v0)] :
    Nat.card (FoldedTrees G Γ) = ∑ D : DomAt G Γ v0, Nat.card (TreesIn G D.1) := by
  rw [card_foldedTrees hG v0]
  have : ∀ D : DomAt G Γ v0, Finite (TreesIn G D.1) := fun D =>
    haveI := D.2.1.1.finite_type
    finite_treesIn
  exact Nat.card_sigma

/-! ### Tree counts are invariant under isomorphism -/

omit [Fintype (Orb V Γ)] in
/-- Isomorphic induced subgraphs have as many spanning trees. -/
theorem natCard_treesIn_iso {W W' : Type uV} {G : SimpleGraph W} {G' : SimpleGraph W'}
    {D : Set W} {D' : Set W'} (φ : G.induce D ≃g G'.induce D') :
    Nat.card (TreesIn G D) = Nat.card (TreesIn G' D') := by
  refine Nat.card_congr (Equiv.subtypeEquiv φ.toEquiv.simpleGraph fun H => ?_)
  rw [Equiv.simpleGraph_apply]
  refine and_congr ⟨fun h a b hab => ?_, fun h a b hab => ?_⟩
    (SimpleGraph.Iso.comap φ.toEquiv.symm H).isTree_iff.symm
  · exact φ.symm.map_adj_iff.mp (h hab)
  · have h' := @h (φ a) (φ b) (by
      show H.Adj (φ.toEquiv.symm (φ.toEquiv a)) (φ.toEquiv.symm (φ.toEquiv b))
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply])
    exact φ.map_adj_iff.mp h'

/-! ### The square grid: domains up to all translations -/

section Grid

variable {n : ℕ}

theorem norm1_add_le (a b : Fin n → ℤ) : norm1 (a + b) ≤ norm1 a + norm1 b := by
  unfold norm1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _

theorem norm1_neg (a : Fin n → ℤ) : norm1 (-a) = norm1 a := by
  simp [norm1]

theorem norm1_single (i : Fin n) : norm1 (Pi.single i (1 : ℤ)) = 1 := by
  unfold norm1
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem natAbs_le_norm1 (a : Fin n → ℤ) (i : Fin n) : (a i).natAbs ≤ norm1 a :=
  Finset.single_le_sum (f := fun j => (a j).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

/-- One grid step changes the ℓ¹ size by at most one. -/
theorem norm1_le_of_adj {x y : Fin n → ℤ} (h : (grid n).Adj x y) : norm1 y ≤ norm1 x + 1 := by
  simp only [grid, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact (norm1_add_le _ _).trans (by rw [norm1_single])
  · have := norm1_add_le (y + Pi.single i 1) (-(Pi.single i 1))
    rw [norm1_neg, norm1_single, add_neg_cancel_right] at this
    exact this

theorem norm1_le_of_walk {D : Set (Fin n → ℤ)} {u v : D} (p : ((grid n).induce D).Walk u v) :
    norm1 v.1 ≤ norm1 u.1 + p.length := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    have := norm1_le_of_adj (SimpleGraph.induce_adj.mp h)
    rw [SimpleGraph.Walk.length_cons]
    omega

variable (L : AddSubgroup (Fin n → ℤ))

/-- A fundamental domain of the grid has `L.index` points. -/
theorem natCard_domain_grid {E : Set (Fin n → ℤ)}
    (hE : IsFundamentalDomain (Multiplicative L) E) : Nat.card E = L.index :=
  ((isFundamentalDomain_iff_isComplement L E).mp hE).card_left

variable {L}

theorem isConnectedDomain_vadd {D : Set (Fin n → ℤ)}
    (h : IsConnectedDomain (grid n) (Multiplicative L) D) (p : Fin n → ℤ) :
    IsConnectedDomain (grid n) (Multiplicative L) (p +ᵥ D) := by
  refine ⟨fun x => ?_, (vaddIso p D).connected_iff.mp h.2⟩
  obtain ⟨d, ⟨hd, γ, hγ⟩, hu⟩ := h.1 (-p + x)
  refine ⟨p + d, ⟨Set.vadd_mem_vadd_set hd, γ, ?_⟩, fun e ⟨he, δ, hδ⟩ => ?_⟩
  · rw [smul_eq] at hγ ⊢
    rw [add_left_comm, hγ, add_neg_cancel_left]
  · have := hu (-p + e) ⟨Set.mem_vadd_set_iff_neg_vadd_mem.mp he, δ, by
      rw [smul_eq] at hδ ⊢; rw [add_left_comm, hδ]⟩
    rw [← this, add_neg_cancel_left]

/-- No translation but zero fixes a finite nonempty set. -/
theorem eq_zero_of_vadd_eq {D : Set (Fin n → ℤ)} (hfin : D.Finite) (hne : D.Nonempty)
    {q : Fin n → ℤ} (h : q +ᵥ D = D) : q = 0 := by
  classical
  set F := hfin.toFinset
  have hF : q +ᵥ F = F := by
    rw [← Finset.coe_inj, Finset.coe_vadd_finset, Set.Finite.coe_toFinset, h]
  have hsum : ∑ x ∈ F, (q + x) = ∑ x ∈ F, x := by
    conv_rhs => rw [← hF]
    exact (Finset.sum_image (f := id) (add_right_injective q).injOn).symm
  rw [Finset.sum_add_distrib, Finset.sum_const, add_eq_right] at hsum
  have hc : F.card ≠ 0 := by
    obtain ⟨x, hx⟩ := hne
    exact Finset.card_ne_zero.mpr ⟨x, by simpa [F] using hx⟩
  funext i
  have := congrFun hsum i
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul] at this
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (by exact_mod_cast h) hc
  · exact h

variable (L)

/-- The connected fundamental domains of the grid. -/
abbrev GDom : Type :=
  {D : Set (Fin n → ℤ) // IsConnectedDomain (grid n) (Multiplicative L) D}

/-- Two connected domains are translates of each other, by any vector of `ℤⁿ`. -/
def transSetoid : Setoid (GDom L) where
  r D E := ∃ p : Fin n → ℤ, E.1 = p +ᵥ D.1
  iseqv := {
    refl := fun D => ⟨0, (zero_vadd _ _).symm⟩
    symm := fun {D E} ⟨p, h⟩ => ⟨-p, by rw [h, neg_vadd_vadd]⟩
    trans := fun {D E F} ⟨p, h⟩ ⟨q, h'⟩ => ⟨q + p, by rw [h', h, vadd_vadd]⟩ }

/-- The connected domains up to translation: the regions of the note. -/
def GDomClass : Type :=
  Quotient (transSetoid L)

/-- The number of spanning trees inside a region, the same for all its translates. -/
noncomputable def treeCount : GDomClass L → ℕ :=
  Quotient.lift (fun D : GDom L => Nat.card (TreesIn (grid n) D.1)) fun D E
    (h : ∃ p : Fin n → ℤ, E.1 = p +ᵥ D.1) => by
      obtain ⟨p, h⟩ := h
      simp only [h]
      exact natCard_treesIn_iso (vaddIso p D.1)

/-- The class of a domain containing `0`. -/
def toClass (D : DomAt (grid n) (Multiplicative L) 0) : GDomClass L :=
  Quotient.mk (transSetoid L) ⟨D.1, D.2.1⟩

variable {L}

theorem treeCount_toClass (D : DomAt (grid n) (Multiplicative L) 0) :
    treeCount L (toClass L D) = Nat.card (TreesIn (grid n) D.1) :=
  rfl

/-- The translate of a domain that brings its point `c` to `0`. -/
def atZero (E : GDom L) (c : E.1) : DomAt (grid n) (Multiplicative L) 0 :=
  ⟨-c.1 +ᵥ E.1, isConnectedDomain_vadd E.2 _, ⟨c.1, c.2, neg_add_cancel c.1⟩⟩

theorem toClass_atZero (E : GDom L) (c : E.1) :
    toClass L (atZero E c) = Quotient.mk (transSetoid L) E :=
  Quotient.sound ⟨c.1, (vadd_neg_vadd c.1 E.1).symm⟩

/-- **Each region up to translation has exactly `L.index` translates containing `0`**, one for
each of its points. -/
theorem natCard_fiber (hL : L.FiniteIndex) (x : GDomClass L) :
    Nat.card {D : DomAt (grid n) (Multiplicative L) 0 // toClass L D = x} = L.index := by
  induction x using Quotient.inductionOn with
  | h E =>
    rw [← natCard_domain_grid L E.2.1]
    symm
    refine Nat.card_eq_of_bijective (fun c => ⟨atZero E c, toClass_atZero E c⟩) ⟨?_, ?_⟩
    · intro c c' h
      have h' : -c.1 +ᵥ E.1 = -c'.1 +ᵥ E.1 := congrArg (fun D => D.1.1) h
      have h'' : (c.1 + -c'.1) +ᵥ E.1 = E.1 := by rw [← vadd_vadd, ← h', vadd_neg_vadd]
      have hfin := IsFundamentalDomain.finite hL E.2.1
      exact Subtype.ext (add_neg_eq_zero.mp (eq_zero_of_vadd_eq hfin ⟨c.1, c.2⟩ h''))
    · rintro ⟨D, hD⟩
      obtain ⟨p, hp⟩ := Quotient.exact hD
      -- `E = p +ᵥ D`, so `D = -p +ᵥ E` and `p ∈ E`
      have hD' : D.1 = -p +ᵥ E.1 := by rw [hp, neg_vadd_vadd]
      have hpE : p ∈ E.1 := by rw [hp]; exact ⟨0, D.2.2, add_zero p⟩
      exact ⟨⟨p, hpE⟩, Subtype.ext (Subtype.ext hD'.symm)⟩

/-- Every region has a translate containing `0`. -/
theorem toClass_surjective : Function.Surjective (toClass L) := by
  intro x
  induction x using Quotient.inductionOn with
  | h E =>
    obtain ⟨c, hc, -⟩ := E.2.1 0
    exact ⟨atZero E ⟨c, hc.1⟩, toClass_atZero E _⟩

/-- **Finitely many connected domains contain `0`**: each lies in the ℓ¹ ball of radius the
index. -/
theorem finite_domAt (hL : L.FiniteIndex) : Finite (DomAt (grid n) (Multiplicative L) 0) := by
  let B : Set (Fin n → ℤ) := Set.pi Set.univ fun _ => Set.Icc (-(L.index : ℤ)) L.index
  have hB : B.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  have hsub : ∀ D : DomAt (grid n) (Multiplicative L) 0, D.1 ⊆ B := by
    intro D d hd
    have hfin := IsFundamentalDomain.finite hL D.2.1.1
    have : Fintype D.1 := hfin.fintype
    obtain ⟨w⟩ := D.2.1.2.preconnected ⟨0, D.2.2⟩ ⟨d, hd⟩
    have hlen := w.toPath.2.length_lt
    have hcard : Fintype.card D.1 = L.index := by
      rw [← Nat.card_eq_fintype_card, natCard_domain_grid L D.2.1.1]
    have hn := norm1_le_of_walk w.toPath.1
    simp only [norm1, Pi.zero_apply, Int.natAbs_zero, Finset.sum_const_zero, zero_add] at hn
    intro i _
    have hi := natAbs_le_norm1 d i
    unfold norm1 at hi
    simp only [Set.mem_Icc]
    omega
  have : Finite {S : Set (Fin n → ℤ) | S ⊆ B} := hB.finite_subsets.to_subtype
  refine Finite.of_injective (β := {S : Set (Fin n → ℤ) | S ⊆ B})
    (fun D => ⟨D.1, hsub D⟩) fun D D' h => ?_
  have := congrArg Subtype.val h
  exact Subtype.ext this

theorem finite_gDomClass (hL : L.FiniteIndex) : Finite (GDomClass L) :=
  have := finite_domAt hL
  Finite.of_surjective _ toClass_surjective

/-- **The identity on the square grid.** With `L` of finite index `m`, the spanning trees of the
folded multigraph number `m` times the sum, over the connected fundamental domains up to all
translations of `ℤⁿ`, of the number of spanning trees inside each. -/
theorem card_foldedTrees_grid (hL : L.FiniteIndex)
    [Fintype (Orb (Fin n → ℤ) (Multiplicative L))] [Fintype (GDomClass L)] :
    Nat.card (FoldedTrees (grid n) (Multiplicative L)) =
      L.index * ∑ x : GDomClass L, treeCount L x := by
  classical
  have := finite_domAt hL
  let _ : Fintype (DomAt (grid n) (Multiplicative L) 0) := Fintype.ofFinite _
  rw [card_foldedTrees_eq_sum (actsByAutomorphisms_grid L) 0,
    ← Finset.sum_fiberwise Finset.univ (toClass L), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : ∀ D ∈ Finset.univ.filter (fun D => toClass L D = x),
      Nat.card (TreesIn (grid n) D.1) = treeCount L x := by
    intro D hD
    rw [← (Finset.mem_filter.mp hD).2]
    rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [← natCard_fiber hL x, Nat.card_eq_fintype_card, Fintype.card_subtype]

end Grid

end MusicConjectures.Periodic
