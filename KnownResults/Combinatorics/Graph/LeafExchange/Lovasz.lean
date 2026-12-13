module

public import KnownResults.Combinatorics.Graph.LeafExchange
public import KnownResults.Combinatorics.Graph.LeafExchange.Ends
import all TauCeti.Combinatorics.Graph.Connectivity.CutVertex

/-!
# Lovász's leaf-exchange theorem for Mathlib's multigraphs

A proof of `Graph.LovaszLeafExchange` (stated in `KnownResults.Combinatorics.Graph.LeafExchange`):
in a finite connected multigraph `G : Graph α β` with no cut vertex, any two spanning trees are
linked by leaf exchanges, through spanning trees, that never move a chosen vertex.

The proof is carried over from `KnownResults.Combinatorics.Graph.LeafExchange.Ends`, where the
theorem is proved (`MusicConjectures.LeafExchange.leafEx_linked_rooted`, Lovász's own argument)
for a multigraph given by the two ends of each edge. Here `G` is turned into such a multigraph:
its vertices are `↥V(G)`, its edges the edges of `G` that are not loops (`Graph.nonloopEdges`),
with their ends (`Graph.endsOf`). Loops play no part: they are in no spanning tree and change no
connectivity. Then:

* connected with no cut vertex gives `TwoConn` (`Graph.twoConn_endsOf`);
* the spanning tree sets of `G` are the spanning trees there, by their edges
  (`Graph.IsSpanningTreeSet.exists_isSTree`, `Graph.isSpanningTreeSet_of_isSTree`): a forest has
  no loop and every edge of it is a bridge (Tau Ceti's `Graph.isForest_iff_forall_isBridge`), so
  a spanning tree grown inside it uses all its edges; conversely a tree edge that was no bridge
  could be taken off with the rest still connecting all vertices, one edge too few;
* a leaf exchange there is a `Graph.LeafExchange` (`Graph.leafExchange_of_leafExIn`), and it
  keeps a spanning tree (`MusicConjectures.LeafExchange.IsSTree.of_leafEx`), so the chain of
  exchanges passes through spanning trees only.

## Main results

* `Graph.Connected.leafExchangeLinked`: the theorem for one graph.
* `Graph.lovaszLeafExchange`: `Graph.LovaszLeafExchange` holds.

Sources: L. Lovász, *A homology theory for spanning trees of a graph*, Acta Math. Acad. Sci.
Hungar. 30 (1977), 241-251, Theorem 2, p. 241 (there an unpublished lemma of Bondy and Lovász),
proof in §2, p. 243; for any two spanning trees and no chosen vertex, F. Harary, R. J. Mokken,
M. J. Plantholt, IEEE Trans. Circuits Syst. 30 (1983), 429-432, Theorem 1, p. 429 (simple graphs),
and X. Li, V. Neumann-Lara, E. Rivera-Campo, *Two approaches for the generalization of leaf edge
exchange graphs on spanning trees to connected spanning k-edge subgraphs of a graph*, Ars Combin.
75 (2005), 257-265 (multigraphs).

Libraries used, statements read: Mathlib's `Graph` (`Graph.restrict`, `Graph.deleteEdges`,
`Graph.deleteVerts`, `Graph.edgeCut`, `Graph.IsLink.isLink_iff_sym2_eq`); Tau Ceti's
connectivity (`Graph.connected_iff_forall_reachable`, `Graph.Reachable.edgeCut_nonempty`,
`Graph.IsCutVertex`, and in `Connectivity/Bridge/Basic.lean`: `Graph.isForest_iff_forall_isBridge`,
`Graph.IsForest.loopless`, `Graph.IsBridge.not_reachable_deleteEdges`,
`Graph.IsLink.isBridge_iff_not_reachable_deleteEdges`).
-/

@[expose] public section

open scoped Graph
open MusicConjectures.LeafExchange

universe u v

namespace Graph

variable {α : Type u} {β : Type v} {G : Graph α β}

/-! ### The multigraph of the edges that are not loops -/

/-- The edges of `G` with two different ends. -/
def nonloopEdges (G : Graph α β) : Set β :=
  {e | ∃ x y, x ≠ y ∧ G.IsLink e x y}

/-- The two ends of an edge that is not a loop, as vertices of `G`. -/
noncomputable def endsOf (G : Graph α β) (e : G.nonloopEdges) : Sym2 V(G) :=
  have h := Classical.choose_spec (Classical.choose_spec e.2)
  s(⟨_, h.2.left_mem⟩, ⟨_, h.2.right_mem⟩)

theorem exists_endsOf (e : G.nonloopEdges) :
    ∃ x y : V(G), x ≠ y ∧ G.IsLink e x y ∧ G.endsOf e = s(x, y) :=
  have h := Classical.choose_spec (Classical.choose_spec e.2)
  ⟨⟨_, h.2.left_mem⟩, ⟨_, h.2.right_mem⟩, fun hxy => h.1 (congrArg Subtype.val hxy), h.2, rfl⟩

theorem endsOf_eq_iff {e : G.nonloopEdges} {x y : V(G)} :
    G.endsOf e = s(x, y) ↔ G.IsLink e x y := by
  obtain ⟨x₀, y₀, -, hl, he⟩ := exists_endsOf e
  rw [he, hl.isLink_iff_sym2_eq, Sym2.eq_iff, Sym2.eq_iff]
  simp only [Subtype.ext_iff]

theorem mem_endsOf_iff {e : G.nonloopEdges} {x : V(G)} : x ∈ G.endsOf e ↔ G.Inc e x := by
  rw [Sym2.mem_iff_exists]
  constructor
  · rintro ⟨y, hy⟩
    exact (endsOf_eq_iff.mp hy).inc_left
  · rintro ⟨y, hy⟩
    exact ⟨⟨y, hy.right_mem⟩, (endsOf_eq_iff (y := ⟨y, hy.right_mem⟩)).mpr hy⟩

theorem loopless_endsOf (G : Graph α β) : Loopless G.endsOf := fun e h => by
  obtain ⟨x, y, hxy, -, he⟩ := exists_endsOf e
  rw [he, Sym2.mk_isDiag_iff] at h
  exact hxy h

/-! ### Connectivity -/

/-- When deleting the vertices `S` leaves the others reachable from each other, no closed set
separates them. -/
theorem sepFree_endsOf {S : Set V(G)}
    (h : ∀ x y : V(G), x ∉ S → y ∉ S → (G.deleteVerts (Subtype.val '' S)).Reachable x y) :
    SepFree G.endsOf S := by
  intro X hXS ⟨x, hx⟩ ⟨z, hz⟩ hc
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hz
  obtain ⟨e, he⟩ := (h x z (Set.disjoint_left.mp hXS hx) hz.2).edgeCut_nonempty
    (S := Subtype.val '' X) ⟨x, hx, rfl⟩ (fun ⟨z', hz', hzz⟩ => hz.1 (Subtype.ext hzz ▸ hz'))
  obtain ⟨p, q, hpq, ⟨p', hp', rfl⟩, hq⟩ := mem_edgeCut_iff.mp he
  rw [deleteVerts_isLink] at hpq
  obtain ⟨hl, -, hqS⟩ := hpq
  have hne : (p' : α) ≠ q := by
    rintro rfl
    exact hq ⟨p', hp', rfl⟩
  rcases hc ⟨e, p', q, hne, hl⟩ p' ⟨q, hl.right_mem⟩ (endsOf_eq_iff.mpr hl) hp' with h' | h'
  · exact hq ⟨_, h', rfl⟩
  · exact hqS ⟨_, h', rfl⟩

/-- Connected with no cut vertex: our `TwoConn`. -/
theorem twoConn_endsOf (hG : G.Connected) (hcut : ∀ x, ¬ G.IsCutVertex x) :
    TwoConn G.endsOf := by
  refine ⟨sepFree_endsOf fun x y _ _ => ?_, fun v => sepFree_endsOf fun x y hx hy => ?_⟩
  · simpa using hG.reachable x.2 y.2
  · rw [Set.image_singleton]
    by_contra hr
    exact hcut v ⟨x, y, fun h => hx (Subtype.ext h), fun h => hy (Subtype.ext h),
      hG.reachable x.2 y.2, hr⟩

/-- Edges that connect all vertices make the restriction to them connected. -/
theorem reachable_of_spans {S : Set G.nonloopEdges} (h : Spans G.endsOf S) (x y : V(G)) :
    (G.restrict (Subtype.val '' S)).Reachable x y := by
  by_contra hxy
  obtain ⟨f, hf, a, b, hab, ha, hb⟩ :=
    h {z | (G.restrict (Subtype.val '' S)).Reachable x z} ⟨x, Reachable.refl (by simp)⟩ ⟨y, hxy⟩
  exact hb (Reachable.trans ha (IsLink.reachable ⟨⟨f, hf, rfl⟩, endsOf_eq_iff.mp hab⟩))

/-- A connected restriction: its edges connect all vertices. -/
theorem spans_of_connected {T : Set β} (h : (G.restrict T).Connected) :
    Spans G.endsOf {e : G.nonloopEdges | (e : β) ∈ T} := by
  intro X ⟨x, hx⟩ ⟨z, hz⟩
  obtain ⟨e, he⟩ := (h.reachable (x := x) (y := z) (by simp) (by simp)).edgeCut_nonempty
    (S := Subtype.val '' X) ⟨x, hx, rfl⟩ (fun ⟨z', hz', hzz⟩ => hz (Subtype.ext hzz ▸ hz'))
  obtain ⟨p, q, ⟨heT, hl⟩, ⟨p', hp', rfl⟩, hq⟩ := mem_edgeCut_iff.mp he
  have hne : (p' : α) ≠ q := by
    rintro rfl
    exact hq ⟨p', hp', rfl⟩
  exact ⟨⟨e, p', q, hne, hl⟩, heT, p', ⟨q, hl.right_mem⟩, endsOf_eq_iff.mpr hl, hp',
    fun h' => hq ⟨_, h', rfl⟩⟩

/-! ### Spanning trees -/

/-- A spanning tree set of `G` is a spanning tree of the multigraph of its edges. -/
theorem IsSpanningTreeSet.exists_isSTree [Fintype V(G)] {T : Set β}
    (hT : G.IsSpanningTreeSet T) :
    ∃ T₀ : Finset G.nonloopEdges, Subtype.val '' (T₀ : Set G.nonloopEdges) = T ∧
      IsSTree G.endsOf T₀ := by
  obtain ⟨hsub, hconn, hforest⟩ := hT
  have : Nonempty V(G) := by simpa using hconn.nonempty.to_subtype
  have hnl : ∀ e ∈ T, e ∈ G.nonloopEdges := fun e he => by
    obtain ⟨x, y, hl⟩ := exists_isLink_of_mem_edgeSet (hsub he)
    have := hforest.loopless
    exact ⟨x, y, IsLink.ne (G := G.restrict T) ⟨he, hl⟩, hl⟩
  obtain ⟨T₁, hT₁, h1⟩ := exists_isSTree_subset (spans_of_connected hconn)
  refine ⟨T₁, Set.Subset.antisymm ?_ fun e he => ?_, h1⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact hT₁ hk
  by_contra hne
  obtain ⟨x, y, -, hl, -⟩ := exists_endsOf ⟨e, hnl e he⟩
  have hbr := hforest.isBridge (show e ∈ E(G.restrict T) by simp [hsub he, he])
  refine hbr.not_reachable_deleteEdges (show (G.restrict T).IsLink e x y from ⟨he, hl⟩) ?_
  refine (reachable_of_spans h1.1 x y).mono ⟨by simp, fun f p q hf => ?_⟩
  obtain ⟨⟨k, hk, rfl⟩, hl'⟩ := hf
  simp only [deleteEdges_isLink, restrict_isLink, Set.mem_singleton_iff]
  exact ⟨⟨hT₁ hk, hl'⟩, fun h => hne ⟨k, hk, h⟩⟩

/-- A spanning tree of the multigraph of the edges is a spanning tree set of `G`. -/
theorem isSpanningTreeSet_of_isSTree [Fintype V(G)] {T₀ : Finset G.nonloopEdges}
    (h : IsSTree G.endsOf T₀) :
    G.IsSpanningTreeSet (Subtype.val '' (T₀ : Set G.nonloopEdges)) := by
  classical
  obtain ⟨w⟩ : Nonempty V(G) := Fintype.card_pos_iff.mp (by have := h.2; omega)
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨k, -, rfl⟩
    obtain ⟨x, y, -, hl, -⟩ := exists_endsOf k
    exact hl.edge_mem
  · exact connected_iff_forall_reachable.mpr ⟨⟨w, by simp⟩, fun x y hx hy =>
      reachable_of_spans h.1 ⟨x, by simpa using hx⟩ ⟨y, by simpa using hy⟩⟩
  · refine isForest_iff_forall_isBridge.mpr fun e he => ?_
    obtain ⟨-, k, hk, rfl⟩ := (by simpa using he :
      e ∈ E(G) ∧ e ∈ Subtype.val '' (T₀ : Set G.nonloopEdges))
    obtain ⟨x, y, -, hl, hkxy⟩ := exists_endsOf k
    rw [(show (G.restrict (Subtype.val '' (T₀ : Set G.nonloopEdges))).IsLink k x y from
      ⟨⟨k, hk, rfl⟩, hl⟩).isBridge_iff_not_reachable_deleteEdges]
    intro hr
    have hsp : Spans G.endsOf ((T₀.erase k : Finset G.nonloopEdges) : Set G.nonloopEdges) := by
      intro X h1 h2
      obtain ⟨f, hf, a, b, hab, ha, hb⟩ := h.1 X h1 h2
      by_cases hfk : f = k
      · rw [hfk, hkxy, Sym2.eq_iff] at hab
        have hr' : ((G.restrict (Subtype.val '' (T₀ : Set G.nonloopEdges))).deleteEdges
            {(k : β)}).Reachable a b := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hr
          · exact hr.symm
        obtain ⟨g, hg⟩ := hr'.edgeCut_nonempty (S := Subtype.val '' X) ⟨a, ha, rfl⟩
          (fun ⟨b', hb', hbb⟩ => hb (Subtype.ext hbb ▸ hb'))
        obtain ⟨p, q, hpq, ⟨p', hp', rfl⟩, hq⟩ := mem_edgeCut_iff.mp hg
        simp only [deleteEdges_isLink, restrict_isLink, Set.mem_singleton_iff] at hpq
        obtain ⟨⟨⟨k', hk', rfl⟩, hl'⟩, hne⟩ := hpq
        exact ⟨k', Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨fun h => hne (congrArg Subtype.val h), hk'⟩), p', ⟨q, hl'.right_mem⟩,
          endsOf_eq_iff.mpr hl', hp', fun hq' => hq ⟨_, hq', rfl⟩⟩
      · exact ⟨f, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hfk, hf⟩), a, b, hab, ha, hb⟩
    have h3 := card_le_of_spans hsp
    have h4 := h.2
    rw [Finset.card_erase_of_mem hk] at h3
    have := Finset.card_pos.mpr ⟨k, hk⟩
    omega

/-- A leaf exchange of the multigraph of the edges, at a leaf other than `a`, is a leaf exchange
of `G` that does not move `a`. -/
theorem leafExchange_of_leafExIn [DecidableEq G.nonloopEdges] {a : V(G)}
    {T₀ T₀' : Finset G.nonloopEdges} (h : LeafExIn G.endsOf {a}ᶜ T₀ T₀') :
    G.LeafExchange a (Subtype.val '' (T₀ : Set G.nonloopEdges))
      (Subtype.val '' (T₀' : Set G.nonloopEdges)) := by
  obtain ⟨y, hy, g, f, ⟨hg, hyg, hleaf⟩, hyf, rfl⟩ := h
  refine ⟨y, g, f, fun h => hy (Subtype.ext h), ⟨⟨g, hg, rfl⟩, mem_endsOf_iff.mp hyg, ?_⟩,
    mem_endsOf_iff.mp hyf, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩ hinc
    rw [hleaf k hk (mem_endsOf_iff.mpr hinc)]
  · rw [Finset.coe_insert, Finset.coe_erase, Set.image_insert_eq,
      Set.image_sdiff Subtype.val_injective, Set.image_singleton]

/-! ### The theorem -/

/-- **Lovász's leaf-exchange theorem for one graph** (1977, Theorem 2): in a connected multigraph
with finitely many vertices and no cut vertex, any two spanning trees are linked by leaf
exchanges, through spanning trees, that never move a chosen vertex. -/
theorem Connected.leafExchangeLinked (hG : G.Connected) (hV : V(G).Finite)
    (hcut : ∀ x, ¬ G.IsCutVertex x) : G.LeafExchangeLinked := by
  classical
  have : Fintype V(G) := hV.fintype
  intro a ha T T' hT hT'
  obtain ⟨T₀, rfl, h0⟩ := hT.exists_isSTree
  obtain ⟨T₁, rfl, h1⟩ := hT'.exists_isSTree
  have key : ∀ S, Relation.ReflTransGen (LeafExIn G.endsOf {⟨a, ha⟩}ᶜ) T₀ S →
      IsSTree G.endsOf S ∧ Relation.ReflTransGen
        (fun S S' => G.IsSpanningTreeSet S ∧ G.IsSpanningTreeSet S' ∧ G.LeafExchange a S S')
        (Subtype.val '' (T₀ : Set G.nonloopEdges)) (Subtype.val '' (S : Set G.nonloopEdges)) := by
    intro S hS
    induction hS with
    | refl => exact ⟨h0, .refl⟩
    | tail _ hstep ih =>
      have h' := ih.1.of_leafEx (loopless_endsOf G) hstep.leafEx
      exact ⟨h', ih.2.tail ⟨isSpanningTreeSet_of_isSTree ih.1, isSpanningTreeSet_of_isSTree h',
        leafExchange_of_leafExIn hstep⟩⟩
  exact (key T₁ (leafEx_linked_rooted (twoConn_endsOf hG hcut) ⟨a, ha⟩ h0 h1)).2

/-- **Lovász's leaf-exchange theorem** (1977, Theorem 2), for every multigraph of Mathlib with
finitely many vertices. -/
theorem lovaszLeafExchange : LovaszLeafExchange.{u, v} :=
  fun _ _ _ hV hG hcut => hG.leafExchangeLinked hV hcut

end Graph
