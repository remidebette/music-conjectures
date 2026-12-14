module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import KnownResults.Combinatorics.Graph.LeafExchange.Ends
public import KnownResults.Combinatorics.Graph.LeafExchange.Ends.TreeLike
public import MusicConjectures.Regions.MultigraphBridge
public import MusicConjectures.Regions.PeriodicGraphs

/-!
# The swap theorem in three steps: Serre's lifting, a swap is a leaf exchange, the tree lemma

Setting of `MusicConjectures.PeriodicGraphs`: a graph `G` on `V` and a group `Γ` acting on `V`.
The **folded graph** has the orbits as vertices (`Orb`); its edges (`FEdge`) are the edges of
`G` whose two ends lie in different orbits, each with the pair of orbits of its ends as ends
(`fends`). It is Serre's quotient graph `Γ\G` (J.-P. Serre, *Trees*, ch. I, §3.1) except that
the edges are not divided by `Γ`: an edge and its moves are parallel edges here, which changes
nothing for the leaf exchanges (a tree never holds two parallel edges).

**The map of the proof.** Any two connected fundamental domains are linked by steps
(`allLinked_of_linked`, then `allLinked_of_noCutOrbit` and the other forms below) in three steps:

- **(i) Serre's lifting: a connected domain is a tree of representatives.** A connected
  fundamental domain carries a tree of representatives over a spanning tree of the folded graph
  (`exists_treeOfReps`; Serre, *Trees*, ch. I, §3.1, Proposition 14, p. 25), a set carrying one
  is connected (`TreeOfReps.connected`), and two over one tree are moves of each other
  (`TreeOfReps.unique`, the action being free).
- **(ii) A swap is a leaf exchange** (`TreeOfReps.leafEx`, our observation): moving a leaf of
  the tree to another neighbour moves its representative to another point of its orbit, a swap
  of one vertex of the domain.
- **(iii) The tree lemma**: leaf exchanges link all spanning trees of the folded graph. With no
  cut vertex, `MusicConjectures.LeafExchange.leafEx_linked` (Lovász 1977, Theorem 2; Li,
  Neumann-Lara and Rivera-Campo 2005 for multigraphs); when it is tree-like,
  `leafEx_linked_treeLike` (Broersma and Li 1996, Theorem 1, for multigraphs).

So a chain of leaf exchanges between the trees of two domains lifts to a chain of swaps, and the
last domain is a move of the target. The hypothesis on `G` is said in `G` itself for the case
with no cut vertex (`sepFree_of_noCut`: outside an orbit, a vertex reaches the orbit of any other
by a walk that avoids it). Third form: symmetric (`allLinked_of_orbTransitive`: maps of `G` that
respect the orbits move any orbit to any other, so the folded graph has no cut vertex).

What is ours: step (ii), the assembly, and the proofs; steps (i) and (iii) are known results,
proved here again for this setting.
-/

@[expose] public section

namespace MusicConjectures.Periodic

open MusicConjectures.LeafExchange

universe uV uΓ

/-- The orbits: the vertices of the folded graph. -/
abbrev Orb (V : Type uV) (Γ : Type uΓ) [Group Γ] [MulAction Γ V] : Type uV :=
  MulAction.orbitRel.Quotient Γ V

variable {V : Type uV} (G : SimpleGraph V) (Γ : Type uΓ) [Group Γ] [MulAction Γ V]

/-- The orbit of a vertex. -/
def orb (x : V) : Orb V Γ :=
  Quotient.mk (MulAction.orbitRel Γ V) x

/-- The edges of the folded graph: the edges of `G` between two different orbits. -/
def FEdge : Type uV :=
  {z : Sym2 V // z ∈ G.edgeSet ∧ ¬ (z.map (orb Γ)).IsDiag}

variable {G Γ}

/-- The ends of a folded edge: the orbits of the ends of the edge. -/
def fends (f : FEdge G Γ) : Sym2 (Orb V Γ) :=
  f.1.map (orb Γ)

/-- `D` carries a **tree of representatives** over the folded edges `T`: a fundamental domain
holding, for each edge of `T`, both ends of one of its moves by `Γ`. When `T` is a spanning tree
of the folded graph, these moved edges form a subtree of `G` with vertex set `D` that lifts `T`:
a tree of representatives in the sense of J.-P. Serre, *Trees* (Springer, 1980), ch. I, §3.1,
p. 25 (after Proposition 14), where every
orbit meets it in exactly one vertex. Serre's quotient graph has one edge per orbit of edges;
the folded graph here keeps one edge per edge of `G`, which changes nothing for its trees. -/
def TreeOfReps (D : Set V) (T : Finset (FEdge G Γ)) : Prop :=
  IsFundamentalDomain Γ D ∧ ∀ f ∈ T, ∃ γ : Γ, ∀ v ∈ f.1.map (γ • ·), v ∈ D

theorem orb_eq_iff {x y : V} : orb Γ x = orb Γ y ↔ x ∈ MulAction.orbit Γ y := by
  rw [orb, orb, Quotient.eq]
  exact MulAction.orbitRel_apply

theorem orb_eq_iff' {x y : V} : orb Γ x = orb Γ y ↔ ∃ γ : Γ, γ • y = x := by
  rw [orb_eq_iff, MulAction.mem_orbit_iff]

theorem orb_smul (γ : Γ) (x : V) : orb Γ (γ • x) = orb Γ x :=
  orb_eq_iff'.mpr ⟨γ, rfl⟩

theorem orb_surjective : Function.Surjective (orb Γ : V → Orb V Γ) :=
  Quotient.mk_surjective

theorem loopless_fends : Loopless (fends : FEdge G Γ → Sym2 (Orb V Γ)) :=
  fun f => f.2.2

theorem fends_eq {f : FEdge G Γ} {a b : V} (h : f.1 = s(a, b)) :
    fends f = s(orb Γ a, orb Γ b) := by
  rw [fends, h, Sym2.map_mk]

/-- A fundamental domain has a vertex in each orbit. -/
theorem IsFundamentalDomain.exists_rep {D : Set V} (hD : IsFundamentalDomain Γ D) (o : Orb V Γ) :
    ∃ d ∈ D, orb Γ d = o := by
  obtain ⟨x, rfl⟩ := orb_surjective o
  obtain ⟨d, ⟨hd, γ, hγ⟩, -⟩ := hD x
  exact ⟨d, hd, (orb_eq_iff'.mpr ⟨γ⁻¹, by rw [← hγ, inv_smul_smul]⟩)⟩

/-- A fundamental domain has one vertex in each orbit. -/
theorem IsFundamentalDomain.eq_of_orb {D : Set V} (hD : IsFundamentalDomain Γ D) {d e : V}
    (hd : d ∈ D) (he : e ∈ D) (h : orb Γ d = orb Γ e) : d = e := by
  obtain ⟨γ, hγ⟩ := orb_eq_iff'.mp h.symm
  exact hD.eq_of_smul hd he γ hγ

/-- Replacing a vertex of a fundamental domain by another of its orbit gives one. -/
theorem IsFundamentalDomain.swap {D : Set V} (hD : IsFundamentalDomain Γ D) {x y : V}
    (hx : x ∈ D) (hxy : orb Γ y = orb Γ x) : IsFundamentalDomain Γ (insert y (D \ {x})) := by
  intro z
  obtain ⟨d, hd, hdz⟩ := hD.exists_rep (orb Γ z)
  have hmem : ∀ e, (e ∈ insert y (D \ {x}) ∧ ∃ γ : Γ, γ • e = z) ↔
      (e ∈ insert y (D \ {x}) ∧ orb Γ e = orb Γ z) := by
    intro e
    rw [eq_comm (a := orb Γ e), orb_eq_iff']
  simp only [hmem]
  by_cases hdx : d = x
  · subst hdx
    refine ⟨y, ⟨Set.mem_insert _ _, hxy.trans hdz⟩, ?_⟩
    rintro e ⟨he | ⟨heD, hex⟩, hez⟩
    · exact he
    · exact absurd (hD.eq_of_orb heD hd (hez.trans hdz.symm)) hex
  · refine ⟨d, ⟨Or.inr ⟨hd, hdx⟩, hdz⟩, ?_⟩
    rintro e ⟨rfl | ⟨heD, -⟩, hez⟩
    · exact absurd (hD.eq_of_orb hx hd (hxy.symm.trans (hez.trans hdz.symm))).symm hdx
    · exact hD.eq_of_orb heD hd (hez.trans hdz.symm)

/-- The ends of a folded edge moved by `γ`, in a set `D`, as two vertices. -/
theorem exists_ends_of_lift {f : FEdge G Γ} {γ : Γ} {D : Set V}
    (h : ∀ v ∈ f.1.map (γ • ·), v ∈ D) {a b : Orb V Γ} (hf : fends f = s(a, b)) :
    ∃ x y : V, f.1 = s(x, y) ∧ orb Γ x = a ∧ orb Γ y = b ∧ γ • x ∈ D ∧ γ • y ∈ D ∧
      G.Adj x y := by
  obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep f.1
  have hxy' : f.1 = s(x, y) := hxy.symm
  have hadj : G.Adj x y := by
    have := f.2.1
    rwa [hxy'] at this
  have hx : γ • x ∈ D := h _ (by rw [hxy', Sym2.map_mk]; exact Sym2.mem_mk_left _ _)
  have hy : γ • y ∈ D := h _ (by rw [hxy', Sym2.map_mk]; exact Sym2.mem_mk_right _ _)
  rw [fends_eq hxy', Sym2.eq_iff] at hf
  rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨x, y, hxy', h1, h2, hx, hy, hadj⟩
  · exact ⟨y, x, by rw [hxy', Sym2.eq_swap], h2, h1, hy, hx, hadj.symm⟩

/-! ### Step (i): a connected domain is a tree of representatives (Serre) -/

variable [Fintype (Orb V Γ)]

/-- **Step (i), one way: Serre's lifting.** A connected fundamental domain carries a tree of
representatives over a spanning tree of the folded graph: a spanning tree of the domain,
folded. (Serre, *Trees*, ch. I, §3.1, Proposition 14, p. 25, lifts every subtree of the quotient;
here the converse direction, from the domain to the tree, which is the one the problem needs.
The proof is ours.) -/
theorem exists_treeOfReps [DecidableEq (FEdge G Γ)] {D : Set V} (hD : IsConnectedDomain G Γ D) :
    ∃ T : Finset (FEdge G Γ), IsSTree fends T ∧ TreeOfReps D T := by
  classical
  have hbij : Function.Bijective (fun d : D => orb Γ d.1) := by
    refine ⟨fun d e h => Subtype.ext (hD.1.eq_of_orb d.2 e.2 h), fun o => ?_⟩
    obtain ⟨d, hd, rfl⟩ := hD.1.exists_rep o
    exact ⟨⟨d, hd⟩, rfl⟩
  have : Finite D := Finite.of_injective _ hbij.1
  have : Fintype D := Fintype.ofFinite D
  obtain ⟨F, hF, hT⟩ := hD.2.exists_isTree_le
  have hedge : ∀ z ∈ F.edgeSet, z.map Subtype.val ∈ G.edgeSet ∧
      ¬ ((z.map Subtype.val).map (orb Γ)).IsDiag := by
    intro z hz
    induction z using Sym2.ind with
    | h a b =>
      have hab : F.Adj a b := hz
      have hG : G.Adj a.1 b.1 := SimpleGraph.induce_adj.mp (hF hab)
      refine ⟨by simpa using hG, ?_⟩
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.mk_isDiag_iff]
      exact fun h => hab.ne (Subtype.ext (hD.1.eq_of_orb a.2 b.2 h))
  let c : F.edgeSet → FEdge G Γ := fun z => ⟨z.1.map Subtype.val, hedge z.1 z.2⟩
  have hinj : Function.Injective c := by
    intro z z' h
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
  refine ⟨Finset.univ.image c, ⟨?_, ?_⟩, hD.1, ?_⟩
  · intro X h1 h2
    obtain ⟨o, ho⟩ := h1
    obtain ⟨o', ho'⟩ := h2
    obtain ⟨d, hd, rfl⟩ := hD.1.exists_rep o
    obtain ⟨d', hd', rfl⟩ := hD.1.exists_rep o'
    obtain ⟨a, ha, b, hb, hab⟩ := LeafExchange.exists_adj_of_connected hT.connected
      (X := {d : D | orb Γ d.1 ∈ X}) ⟨⟨d, hd⟩, ho⟩ ⟨⟨d', hd'⟩, ho'⟩
    have hz : s(a, b) ∈ F.edgeSet := hab
    refine ⟨c ⟨s(a, b), hz⟩, by simp, orb Γ a.1, orb Γ b.1, ?_, ha, hb⟩
    simp [c, fends, Sym2.map_mk]
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
      ← SimpleGraph.edgeFinset_card, hT.card_edgeFinset]
    exact Fintype.card_of_bijective hbij
  · intro f hf
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hf
    refine ⟨1, fun v hv => ?_⟩
    simp only [one_smul, Sym2.map_id', c] at hv
    obtain ⟨a, -, rfl⟩ := Sym2.mem_map.mp hv
    exact a.2

/-- **Step (i), the other way.** A set carrying a tree of representatives over a spanning tree
is connected, when `Γ` acts by automorphisms (the lifted edges connect it). Ours. -/
theorem TreeOfReps.connected (hG : ActsByAutomorphisms G Γ) {D : Set V} {T : Finset (FEdge G Γ)}
    (hT : IsSTree fends T) (hD : TreeOfReps D T) : (G.induce D).Connected := by
  have hne : Nonempty (Orb V Γ) := Fintype.card_pos_iff.mp (by have := hT.2; omega)
  obtain ⟨o0⟩ := hne
  obtain ⟨d0, hd0, -⟩ := hD.1.exists_rep o0
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨d0, hd0⟩, ?_⟩
  let X : Set (Orb V Γ) := {o | ∃ d ∈ D, ∃ hd : d ∈ D, orb Γ d = o ∧
    (G.induce D).Reachable ⟨d0, hd0⟩ ⟨d, hd⟩}
  have hX : X = Set.univ := by
    by_contra hX
    obtain ⟨f, hf, a, b, hab, ha, hb⟩ := hT.1 X ⟨orb Γ d0, d0, hd0, hd0, rfl, .refl _⟩
      (by simpa [Set.nonempty_compl] using hX)
    obtain ⟨γ, hγ⟩ := hD.2 f hf
    obtain ⟨x, y, -, hxa, hyb, hx, hy, hxy⟩ := exists_ends_of_lift hγ hab
    obtain ⟨d, hdD, hd, hda, hr⟩ := ha
    have hdx : d = γ • x := hD.1.eq_of_orb hdD hx (by rw [hda, orb_smul, hxa])
    subst hdx
    apply hb
    refine ⟨γ • y, hy, hy, by rw [orb_smul, hyb], hr.trans (SimpleGraph.Adj.reachable ?_)⟩
    exact SimpleGraph.induce_adj.mpr (hG γ x y hxy)
  intro d
  have : orb Γ d.1 ∈ X := hX ▸ Set.mem_univ _
  obtain ⟨e, heD, he, hed, hr⟩ := this
  rwa [show (⟨e, he⟩ : D) = d from Subtype.ext (hD.1.eq_of_orb he d.2 hed)] at hr

/-- **Two trees of representatives over one tree are moves of each other** by `Γ`, when the
action is free. Ours. -/
theorem TreeOfReps.unique [IsCancelSMul Γ V] {D D' : Set V}
    {T : Finset (FEdge G Γ)} (hT : IsSTree fends T) (hD : TreeOfReps D T) (hD' : TreeOfReps D' T) :
    ∃ γ : Γ, D' = (γ • ·) '' D := by
  have hne : Nonempty (Orb V Γ) := Fintype.card_pos_iff.mp (by have := hT.2; omega)
  obtain ⟨o0⟩ := hne
  obtain ⟨d0, hd0, -⟩ := hD.1.exists_rep o0
  obtain ⟨d0', hd0', hd0o⟩ := hD'.1.exists_rep (orb Γ d0)
  obtain ⟨γ, hγ⟩ := orb_eq_iff'.mp hd0o
  -- the orbits where `γ` sends the vertex of `D` into `D'`
  let X : Set (Orb V Γ) := {o | ∃ d ∈ D, orb Γ d = o ∧ γ • d ∈ D'}
  have hX : X = Set.univ := by
    by_contra hX
    obtain ⟨f, hf, a, b, hab, ha, hb⟩ := hT.1 X ⟨orb Γ d0, d0, hd0, rfl, hγ ▸ hd0'⟩
      (by simpa [Set.nonempty_compl] using hX)
    obtain ⟨δ, hδ⟩ := hD.2 f hf
    obtain ⟨δ', hδ'⟩ := hD'.2 f hf
    obtain ⟨x, y, hfxy, hxa, hyb, hx, hy, -⟩ := exists_ends_of_lift hδ hab
    -- the same two ends, seen from `D'`
    have hx' : δ' • x ∈ D' := hδ' _ (by rw [hfxy, Sym2.map_mk]; exact Sym2.mem_mk_left _ _)
    have hy' : δ' • y ∈ D' := hδ' _ (by rw [hfxy, Sym2.map_mk]; exact Sym2.mem_mk_right _ _)
    obtain ⟨d, hdD, hda, hdD'⟩ := ha
    have hdx : d = δ • x := hD.1.eq_of_orb hdD hx (by rw [hda, orb_smul, hxa])
    subst hdx
    have h1 : δ' • x = γ • δ • x :=
      hD'.1.eq_of_orb hx' hdD' (by rw [orb_smul, orb_smul, orb_smul])
    have h2 : δ' = γ * δ := by
      have := IsCancelSMul.eq_one_of_smul (g := (γ * δ)⁻¹ * δ') (x := x)
        (by rw [mul_smul, h1, ← mul_smul γ δ x, inv_smul_smul])
      rw [inv_mul_eq_one] at this
      exact this.symm
    apply hb
    refine ⟨δ • y, hy, by rw [orb_smul, hyb], ?_⟩
    rw [← mul_smul, ← h2]
    exact hy'
  refine ⟨γ, Set.ext fun z => ⟨fun hz => ?_, ?_⟩⟩
  · have : orb Γ z ∈ X := hX ▸ Set.mem_univ _
    obtain ⟨d, hdD, hdz, hdD'⟩ := this
    refine ⟨d, hdD, hD'.1.eq_of_orb hdD' hz (by rw [orb_smul, hdz])⟩
  · rintro ⟨d, hdD, rfl⟩
    have : orb Γ d ∈ X := hX ▸ Set.mem_univ _
    obtain ⟨d', hd'D, hd'd, hd'D'⟩ := this
    rwa [hD.1.eq_of_orb hd'D hdD hd'd] at hd'D'

/-! ### Step (ii): a swap is a leaf exchange -/

omit [Fintype (Orb V Γ)] in
/-- **Step (ii): a swap is a leaf exchange.** A leaf exchange of the tree under a tree of
representatives lifts to the swap of one vertex of the domain (the leaf's representative moves
to the orbit point next to its new neighbour's). Our observation; not found in the literature
searched (`notes/problems/mo-92966.md`, "A wider literature search"). -/
theorem TreeOfReps.leafEx [DecidableEq (FEdge G Γ)] {D : Set V} {T T' : Finset (FEdge G Γ)}
    (hD : TreeOfReps D T) (h : LeafEx fends T T') :
    ∃ x ∈ D, ∃ y : V, TreeOfReps (insert y (D \ {x})) T' := by
  obtain ⟨o, g, f, ⟨hg, hog, hleaf⟩, hof, rfl⟩ := h
  obtain ⟨ob, hbo, hfo⟩ := exists_other loopless_fends hof
  obtain ⟨x0, z0, hf, hx0, hz0, -⟩ : ∃ x0 z0 : V, f.1 = s(x0, z0) ∧ orb Γ x0 = o ∧
      orb Γ z0 = ob ∧ True := by
    obtain ⟨⟨x0, z0⟩, h⟩ := Quot.exists_rep f.1
    have h' : f.1 = s(x0, z0) := h.symm
    rw [fends_eq h', Sym2.eq_iff] at hfo
    rcases hfo with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨x0, z0, h', h1, h2, trivial⟩
    · exact ⟨z0, x0, by rw [h', Sym2.eq_swap], h2, h1, trivial⟩
  obtain ⟨dy, hdy, hdyo⟩ := hD.1.exists_rep o
  obtain ⟨db, hdb, hdbo⟩ := hD.1.exists_rep ob
  obtain ⟨γ, hγ⟩ := orb_eq_iff'.mp (hdbo.trans hz0.symm)
  refine ⟨dy, hdy, γ • x0, hD.1.swap hdy (by rw [orb_smul, hx0, hdyo]), ?_⟩
  intro k hk
  rcases Finset.mem_insert.mp hk with rfl | hk
  · refine ⟨γ, fun v hv => ?_⟩
    rw [hf, Sym2.map_mk, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Set.mem_insert _ _
    · rw [hγ]
      refine Or.inr ⟨hdb, fun h => hbo ?_⟩
      rw [← hdbo, ← hdyo, Set.mem_singleton_iff.mp h]
  · obtain ⟨hkg, hkT⟩ := Finset.mem_erase.mp hk
    obtain ⟨δ, hδ⟩ := hD.2 k hkT
    refine ⟨δ, fun v hv => Or.inr ⟨hδ v hv, fun h => hkg (hleaf k hkT ?_)⟩⟩
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hv
    rw [← Set.mem_singleton_iff.mp h, orb_smul] at hdyo
    rw [← hdyo]
    exact Sym2.mem_map.mpr ⟨a, ha, rfl⟩

/-! ### Step (iii): the tree lemma, and the three steps put together -/

omit [Fintype (Orb V Γ)] in
/-- "No cut vertex", said in `G`, gives no cut vertex in the folded graph. -/
theorem sepFree_of_noCut (hcut : ∀ x y z : V, y ∉ MulAction.orbit Γ x →
      z ∉ MulAction.orbit Γ x →
      ∃ γ : Γ, ∃ p : G.Walk y (γ • z), ∀ v ∈ p.support, v ∉ MulAction.orbit Γ x)
    (o : Orb V Γ) : SepFree (fends : FEdge G Γ → Sym2 (Orb V Γ)) {o} := by
  obtain ⟨x, rfl⟩ := orb_surjective o
  intro X hd h1 h2 hc
  obtain ⟨oy, hoy⟩ := h1
  obtain ⟨oz, hoz⟩ := h2
  obtain ⟨y, rfl⟩ := orb_surjective oy
  obtain ⟨z, rfl⟩ := orb_surjective oz
  have hyx : y ∉ MulAction.orbit Γ x := fun h =>
    Set.disjoint_left.mp hd hoy (orb_eq_iff.mpr h)
  have hzx : z ∉ MulAction.orbit Γ x := fun h => hoz (Or.inr (orb_eq_iff.mpr h))
  obtain ⟨γ, p, hp⟩ := hcut x y z hyx hzx
  -- along a walk avoiding the orbit of `x`, the orbits stay in `X`
  have key : ∀ (a b : V) (q : G.Walk a b), (∀ v ∈ q.support, v ∉ MulAction.orbit Γ x) →
      orb Γ a ∈ X → orb Γ b ∈ X := by
    intro a b q
    induction q with
    | nil => exact fun _ h => h
    | @cons a c b hac q ih =>
      intro hq ha
      apply ih (fun v hv => hq v (List.mem_cons_of_mem _ hv))
      by_cases hsame : orb Γ a = orb Γ c
      · rwa [← hsame]
      · let f : FEdge G Γ := ⟨s(a, c), hac, by
          rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
          exact hsame⟩
        rcases hc f (orb Γ a) (orb Γ c) (fends_eq rfl) ha with h | h
        · exact h
        · exact absurd (orb_eq_iff.mp (Set.mem_singleton_iff.mp h))
            (hq c (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q)))
  have := key y (γ • z) p hp hoy
  rw [orb_smul] at this
  exact hoz (Or.inl this)

/-- **The three steps put together**: from any proof that the spanning trees of the folded
graph are linked by leaf exchanges (step (iii)), any two connected fundamental domains are linked
by steps: lift each domain to a tree (step (i)), follow the chain of leaf exchanges by swaps
(step (ii)), and end with a move by `Γ` (step (i), uniqueness). -/
theorem allLinked_of_linked [DecidableEq (FEdge G Γ)] (hG : ActsByAutomorphisms G Γ)
    [IsCancelSMul Γ V]
    (hlink : ∀ T T' : Finset (FEdge G Γ), IsSTree fends T → IsSTree fends T' →
      Relation.ReflTransGen (LeafEx fends) T T') :
    AllLinked G Γ := by
  intro D E
  obtain ⟨TD, hTD, hD⟩ := exists_treeOfReps D.2
  obtain ⟨TE, hTE, hE⟩ := exists_treeOfReps E.2
  have hchain := hlink TD TE hTD hTE
  -- along the chain of trees, a chain of domains lifting them
  have key : ∀ T, Relation.ReflTransGen (LeafEx fends) TD T → IsSTree fends T ∧
      ∃ D' : {D : Set V // IsConnectedDomain G Γ D}, TreeOfReps D'.1 T ∧
        Relation.ReflTransGen (fun A B : {D : Set V // IsConnectedDomain G Γ D} =>
          Step Γ A.1 B.1) D D' := by
    intro T hT
    induction hT with
    | refl => exact ⟨hTD, D, hD, .refl⟩
    | @tail T T' _ hTT' ih =>
      obtain ⟨hT, D', hD', hDD'⟩ := ih
      have hT' := hT.of_leafEx loopless_fends hTT'
      obtain ⟨x, hx, y, hD''⟩ := TreeOfReps.leafEx hD' hTT'
      refine ⟨hT', ⟨insert y (D'.1 \ {x}), hD''.1, TreeOfReps.connected hG hT' hD''⟩, hD'', ?_⟩
      exact hDD'.tail (Or.inr ⟨x, hx, y, rfl⟩)
  obtain ⟨-, D', hD', hDD'⟩ := key TE hchain
  obtain ⟨γ, hγ⟩ := TreeOfReps.unique hTE hD' hE
  exact hDD'.tail (Or.inl ⟨γ, hγ⟩)

/-- The general theorem, with the orbits given as a `Fintype`. -/
theorem allLinked_of_noCutOrbit_of_fintype (hG : ActsByAutomorphisms G Γ) [IsCancelSMul Γ V]
    (hcut : ∀ x y z : V, y ∉ MulAction.orbit Γ x → z ∉ MulAction.orbit Γ x →
      ∃ γ : Γ, ∃ p : G.Walk y (γ • z), ∀ v ∈ p.support, v ∉ MulAction.orbit Γ x) :
    AllLinked G Γ := by
  classical
  exact allLinked_of_linked hG fun T T' hT hT' =>
    leafEx_linked ⟨hT.1.sepFree, sepFree_of_noCut hcut⟩ hT hT'

omit [Fintype (Orb V Γ)] in
/-- **The general theorem.** When `Γ` acts on `G` by automorphisms, freely, with finitely many
orbits, and the folded graph has no cut vertex (`hcut`: outside any orbit, a vertex reaches
the orbit of any other by a walk that avoids it), any two connected fundamental domains are
linked by steps through connected fundamental domains. -/
theorem allLinked_of_noCutOrbit (hG : ActsByAutomorphisms G Γ) [IsCancelSMul Γ V]
    (hfin : Finite (MulAction.orbitRel.Quotient Γ V))
    (hcut : ∀ x y z : V, y ∉ MulAction.orbit Γ x → z ∉ MulAction.orbit Γ x →
      ∃ γ : Γ, ∃ p : G.Walk y (γ • z), ∀ v ∈ p.support, v ∉ MulAction.orbit Γ x) :
    AllLinked G Γ :=
  have := Fintype.ofFinite (Orb V Γ)
  allLinked_of_noCutOrbit_of_fintype hG hcut

omit [Fintype (Orb V Γ)] in
/-- **The general theorem, tree-like case.** When `Γ` acts on `G` by automorphisms, freely,
with finitely many orbits, and the folded graph is tree-like (every block of it that is not a
single edge holds at most one cut vertex: `MusicConjectures.LeafExchange.TreeLike`), any two
connected fundamental domains are linked by steps. -/
theorem allLinked_of_treeLike (hG : ActsByAutomorphisms G Γ) [IsCancelSMul Γ V]
    (hfin : Finite (Orb V Γ)) (htl : TreeLike (fends : FEdge G Γ → Sym2 (Orb V Γ))) :
    AllLinked G Γ := by
  classical
  have := Fintype.ofFinite (Orb V Γ)
  exact allLinked_of_linked hG fun T T' hT hT' => leafEx_linked_treeLike loopless_fends htl hT hT'

omit [Fintype (Orb V Γ)] in
/-- **The general theorem, symmetric case.** When `Γ` acts on `G` by automorphisms, freely,
with finitely many orbits, and for any two vertices `x`, `y` some map `φ` of the vertices keeps
the edges, sends two vertices to one orbit exactly when they were in one orbit, and sends the
orbit of `x` to the orbit of `y`, then the folded graph has no cut vertex and any two connected
fundamental domains are linked by steps. (The maps induce symmetries of the folded graph that
move any vertex to any other; a finite connected graph has a vertex that is not a cut vertex.) -/
theorem allLinked_of_orbTransitive (hG : ActsByAutomorphisms G Γ) [IsCancelSMul Γ V]
    (hfin : Finite (Orb V Γ))
    (htrans : ∀ x y : V, ∃ φ : V → V, (∀ a b, G.Adj a b → G.Adj (φ a) (φ b)) ∧
      (∀ a b, orb Γ a = orb Γ b ↔ orb Γ (φ a) = orb Γ (φ b)) ∧ orb Γ (φ x) = orb Γ y) :
    AllLinked G Γ := by
  classical
  have := Fintype.ofFinite (Orb V Γ)
  refine allLinked_of_linked hG fun T T' hT hT' =>
    leafEx_linked (twoConn_of_transitive hT.1.sepFree ?_) hT hT'
  intro o o'
  obtain ⟨x, rfl⟩ := orb_surjective (Γ := Γ) o
  obtain ⟨y, rfl⟩ := orb_surjective (Γ := Γ) o'
  obtain ⟨φ, hadj, hiff, hxy⟩ := htrans x y
  let σ0 : Orb V Γ → Orb V Γ :=
    Quotient.lift (fun a => orb Γ (φ a)) (fun a b h => (hiff a b).mp (Quotient.sound h))
  have hσ0 : ∀ a, σ0 (orb Γ a) = orb Γ (φ a) := fun a => rfl
  have hinj : Function.Injective σ0 := by
    intro p q h
    obtain ⟨a, rfl⟩ := orb_surjective (Γ := Γ) p
    obtain ⟨b, rfl⟩ := orb_surjective (Γ := Γ) q
    rw [hσ0, hσ0] at h
    exact (hiff a b).mpr h
  let σ : Orb V Γ ≃ Orb V Γ := Equiv.ofBijective σ0 (Finite.injective_iff_bijective.mp hinj)
  have hσ : ∀ a, σ (orb Γ a) = orb Γ (φ a) := fun a => rfl
  refine ⟨σ, ?_, by rw [hσ, hxy]⟩
  intro f a b hab
  obtain ⟨⟨x0, y0⟩, hxy0⟩ := Quot.exists_rep f.1
  have h0 : f.1 = s(x0, y0) := hxy0.symm
  have hadj0 : G.Adj x0 y0 := by
    have := f.2.1
    rwa [h0] at this
  have key : σ (orb Γ x0) = σ (orb Γ y0) ∨
      ∃ f' : FEdge G Γ, fends f' = s(σ (orb Γ x0), σ (orb Γ y0)) := by
    rw [hσ, hσ]
    by_cases hs : orb Γ (φ x0) = orb Γ (φ y0)
    · exact Or.inl hs
    · exact Or.inr ⟨⟨s(φ x0, φ y0), hadj x0 y0 hadj0, by
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
        exact hs⟩, fends_eq rfl⟩
  rw [fends_eq h0, Sym2.eq_iff] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key
  · rcases key with h | ⟨f', hf'⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨f', by rw [hf', Sym2.eq_swap]⟩

/-- **The statement `main` of `notes/drafts/periodic-swaps.lean`**, proved: when `Γ` acts on
`G` by automorphisms, freely, with finitely many orbits, and the folded graph has no cut vertex,
any two connected fundamental domains are linked by steps. -/
theorem periodic_main : ∀ (V Γ : Type) [Group Γ] [MulAction Γ V] (G : SimpleGraph V),
    (∀ (γ : Γ) (x y : V), G.Adj x y → G.Adj (γ • x) (γ • y)) →
    (∀ (γ : Γ) (v : V), γ • v = v → γ = 1) →
    Finite (MulAction.orbitRel.Quotient Γ V) →
    (∀ x y z : V, y ∉ MulAction.orbit Γ x → z ∉ MulAction.orbit Γ x →
      ∃ γ : Γ, ∃ p : G.Walk y (γ • z), ∀ v ∈ p.support, v ∉ MulAction.orbit Γ x) →
    ∀ D E : {D : Set V // IsConnectedDomain G Γ D},
      Relation.ReflTransGen (fun A B : {D : Set V // IsConnectedDomain G Γ D} =>
        Step Γ A.1 B.1) D E :=
  fun _ _ _ _ _ hG hfree hfin hcut =>
    have := isCancelSMul_iff_eq_one_of_smul_eq.mpr hfree
    allLinked_of_noCutOrbit hG hfin hcut

end MusicConjectures.Periodic
