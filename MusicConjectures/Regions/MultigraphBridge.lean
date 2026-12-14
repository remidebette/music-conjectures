module

public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Delete
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import KnownResults.Combinatorics.Graph.LeafExchange.Ends
public import PaperLib.Combinatorics.Graph.Tree
public import TauCeti.Combinatorics.Graph.Connectivity.CutVertex
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut
import all TauCeti.Combinatorics.Graph.Connectivity.EdgeCut

/-!
# Our multigraphs as Mathlib's `Graph`, and what the libraries then give

`MusicConjectures.LeafExchange` says connectivity of a multigraph `ends : E → Sym2 W` by closed
sets of vertices (`Spans`, `SepFree`, `TwoConn`), with no walks. Here the same multigraph is a
Mathlib `Graph W E` (`toGraph`), and our notions are those of the libraries:

- `Spans` is connectedness of the multigraph restricted to the edges (`spans_iff_connected`),
  and a spanning tree (`IsSTree`) is a tree among the restrictions (`isSTree_iff_isTree`);
- `SepFree S` is reachability after deleting the vertices `S` (`sepFree_iff`), so `TwoConn` is
  "connected, and no vertex is a cut vertex" (`twoConn_iff`).

All three are instances of one fact: every set of vertices holding a vertex and missing one is
left by an edge exactly when all vertices reach each other (`forall_edgeCut_nonempty_iff`).

PaperLib is still used for one thing: our spanning trees are PaperLib's trees (`isSTree_iff_isTree`,
through `Graph.isTree_iff_connected_and_ncard_vertexSet_eq`), which `MusicConjectures.FoldedMatrixTree`
needs to reach PaperLib's matrix-tree theorem. Three facts first taken from PaperLib here are now
proved without it in `KnownResults.Combinatorics.Graph.LeafExchange.Ends`, and their names here
only point there: edges connecting a part `A` are at least `|A| − 1` (`card_le_on`), edges
connecting all vertices hold a spanning tree (`exists_isSTree`), and a leaf exchange keeps a
spanning tree (`IsSTree.leafEx`).

Libraries used, statements read: Mathlib's `Graph` (`Graph.restrict`, `Graph.induce`,
`Graph.deleteVerts`, `Graph.edgeCut`); Tau Ceti's connectivity
(`TauCeti/Combinatorics/Graph/Connectivity/Component.lean`: `Graph.Connected`,
`Graph.connected_iff_forall_reachable`, `Graph.componentCount_eq_one_iff`;
`Connectivity/EdgeCut.lean`: `Graph.edgeCut_setOf_reachable`, `Graph.Reachable.edgeCut_nonempty`;
`Connectivity/CutVertex.lean`: `Graph.IsCutVertex`, after Diestel, *Graph Theory*, 5th ed.,
§1.4); PaperLib (google-deepmind/formal-papers, release v4.36.0, written by AI agents and
reviewed only by agents): `PaperLib/Combinatorics/Graph/Tree.lean`
(`Graph.isTree_iff_connected_and_ncard_vertexSet_eq`).
-/

@[expose] public section

namespace MusicConjectures.LeafExchange

open scoped Graph

universe u v

variable {W : Type u} {E : Type v}

/-- The multigraph of `ends` as a Mathlib `Graph`: all of `W` as vertices, `e` linking `x` and
`y` when its ends are `s(x, y)`. -/
def toGraph (ends : E → Sym2 W) : Graph W E where
  vertexSet := Set.univ
  IsLink e x y := ends e = s(x, y)
  isLink_symm _ _ := ⟨fun _ _ h => h.trans Sym2.eq_swap⟩
  eq_or_eq_of_isLink_of_isLink e x y v w h h' := by
    have hx := Sym2.mem_mk_left x y
    rw [← h, h'] at hx
    exact Sym2.mem_iff.mp hx
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

variable {ends : E → Sym2 W}

@[simp]
theorem toGraph_isLink {e : E} {x y : W} : (toGraph ends).IsLink e x y ↔ ends e = s(x, y) :=
  Iff.rfl

@[simp]
theorem vertexSet_toGraph : V(toGraph ends) = Set.univ :=
  rfl

@[simp]
theorem edgeSet_toGraph : E(toGraph ends) = Set.univ :=
  Set.eq_univ_of_forall fun e =>
    Sym2.ind (f := fun z => ∃ x y, z = s(x, y)) (fun x y => ⟨x, y, rfl⟩) (ends e)

/-- In any multigraph, every set of vertices that holds a vertex and misses one is left by an
edge exactly when all vertices reach each other. -/
theorem forall_edgeCut_nonempty_iff {H : Graph W E} :
    (∀ X : Set W, (∃ x ∈ V(H), x ∈ X) → (∃ y ∈ V(H), y ∉ X) → (H.edgeCut X).Nonempty) ↔
      ∀ ⦃x y⦄, x ∈ V(H) → y ∈ V(H) → H.Reachable x y := by
  refine ⟨fun h x y hx hy => ?_, fun h X ⟨x, hx, hxX⟩ ⟨y, hy, hyX⟩ =>
    (h hx hy).edgeCut_nonempty hxX hyX⟩
  by_contra hxy
  have := h {z | H.Reachable x z} ⟨x, hx, Graph.Reachable.refl hx⟩ ⟨y, hy, hxy⟩
  rw [Graph.edgeCut_setOf_reachable] at this
  exact Set.not_nonempty_empty this

/-- Our `Spans` is connectedness of the restricted Mathlib multigraph. -/
theorem spans_iff_connected [Nonempty W] (T : Set E) :
    Spans ends T ↔ ((toGraph ends).restrict T).Connected := by
  rw [Graph.connected_iff_forall_reachable, ← forall_edgeCut_nonempty_iff]
  simp only [Graph.vertexSet_restrict, vertexSet_toGraph, Set.mem_univ, true_and,
    Set.univ_nonempty]
  refine forall_congr' fun X => imp_congr Iff.rfl (imp_congr (by simp [Set.Nonempty]) ?_)
  exact ⟨fun ⟨f, hf, a, b, h, ha, hb⟩ => ⟨f, a, b, ⟨hf, h⟩, ha, hb⟩,
    fun ⟨f, a, b, ⟨hf, h⟩, ha, hb⟩ => ⟨f, hf, a, b, h, ha, hb⟩⟩

/-- Our spanning trees are Mathlib's (PaperLib's) trees among the restrictions. -/
theorem isSTree_iff_isTree [Fintype W] [Nonempty W] (T : Finset E) :
    IsSTree ends T ↔ ((toGraph ends).restrict (T : Set E)).IsTree := by
  have : Finite E(((toGraph ends).restrict (T : Set E))) := by
    rw [Graph.edgeSet_restrict]
    exact (T.finite_toSet.subset Set.inter_subset_right).to_subtype
  rw [Graph.isTree_iff_connected_and_ncard_vertexSet_eq, ← spans_iff_connected, IsSTree]
  simp only [Graph.vertexSet_restrict, vertexSet_toGraph, Graph.edgeSet_restrict,
    edgeSet_toGraph, Set.univ_inter, Set.ncard_univ, Nat.card_eq_fintype_card,
    Set.ncard_coe_finset]
  exact and_congr_right fun _ => eq_comm

/-- A spanning subgraph is the restriction to its own edges. -/
theorem restrict_edgeSet_eq {F : Graph W E} (hF : F ≤s toGraph ends) :
    (toGraph ends).restrict E(F) = F :=
  Graph.ext (by rw [Graph.vertexSet_restrict, hF.vertexSet_eq]) fun e x y =>
    ⟨fun ⟨he, hxy⟩ => (hF.le.isLink_iff he).mpr hxy, fun hxy => ⟨hxy.edge_mem, hxy.mono hF.le⟩⟩

/-- **Edges connecting all vertices hold a spanning tree**: now proved without PaperLib,
`exists_isSTree_subset` in `KnownResults.Combinatorics.Graph.LeafExchange.Ends`; this name is kept
for the files that use it. -/
theorem exists_isSTree [Fintype W] [Nonempty W] {S : Set E} (h : Spans ends S) :
    ∃ T : Finset E, (T : Set E) ⊆ S ∧ IsSTree ends T :=
  exists_isSTree_subset h

/-- `SepFree S`: the vertices outside `S` reach each other once `S` is deleted. -/
theorem sepFree_iff (S : Set W) :
    SepFree ends S ↔ ∀ ⦃x y⦄, x ∉ S → y ∉ S → ((toGraph ends).deleteVerts S).Reachable x y := by
  have hV : ∀ x, x ∈ V((toGraph ends).deleteVerts S) ↔ x ∉ S := by simp
  simp only [← hV]
  rw [← forall_edgeCut_nonempty_iff]
  simp only [hV]
  constructor
  · rintro h X ⟨x, hxS, hxX⟩ ⟨y, hyS, hyX⟩
    by_contra hc
    refine h (X \ S) Set.disjoint_sdiff_left ⟨x, hxX, hxS⟩ ⟨y, ?_⟩ fun f a b hf ha => ?_
    · simp [hyX, hyS]
    · by_contra hb
      simp only [Set.mem_sdiff, not_and, not_not, not_or] at hb ha
      exact hc ⟨f, a, b, by simp [hf, ha.2, hb.2], ha.1, fun hbX => hb.2 (hb.1 hbX)⟩
  · rintro h X hXS ⟨x, hx⟩ ⟨z, hz⟩ hc
    simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hz
    obtain ⟨f, a, b, hl, ha, hb⟩ := h X ⟨x, Set.disjoint_left.mp hXS hx, hx⟩ ⟨z, hz.2, hz.1⟩
    rw [Graph.deleteVerts_isLink, toGraph_isLink] at hl
    exact (hc f a b hl.1 ha).elim hb hl.2.2

/-- **No cut vertex.** Our `TwoConn` is Tau Ceti's: connected, and no vertex is a cut vertex. -/
theorem twoConn_iff [Nonempty W] :
    TwoConn ends ↔ (toGraph ends).Connected ∧ ∀ v, ¬ (toGraph ends).IsCutVertex v := by
  simp only [TwoConn, sepFree_iff, Graph.deleteVerts_empty, Set.notMem_empty, not_false_eq_true,
    forall_const, Set.mem_singleton_iff, Graph.connected_iff_forall_reachable,
    vertexSet_toGraph, Set.mem_univ, Set.univ_nonempty, true_and, Graph.isCutVertex_def,
    not_exists, not_and, not_not]
  exact and_congr_right fun h => forall_congr' fun v =>
    ⟨fun h' u w hu hw _ => h' hu hw, fun h' u w hu hw => h' u w hu hw (@h u w)⟩

/-- Edges inside `A` that connect it make a connected multigraph on `A`. -/
theorem SpansOn.connected {A : Set W} {T : Set E} (hA : A.Nonempty)
    (hT : ∀ f ∈ T, Inside ends A f) (h : SpansOn ends A T) :
    (((toGraph ends).restrict T).induce A).Connected := by
  rw [Graph.connected_iff_forall_reachable, ← forall_edgeCut_nonempty_iff]
  refine ⟨hA, fun X ⟨x, hxA, hxX⟩ ⟨y, hyA, hyX⟩ => ?_⟩
  obtain ⟨f, hf, a, b, hab, ha, hb⟩ :=
    h (X ∩ A) Set.inter_subset_right ⟨x, hxX, hxA⟩ ⟨y, hyA, fun h => hyX h.1⟩
  have hbA : b ∈ A := hT f hf b (by rw [hab]; exact Sym2.mem_mk_right _ _)
  exact ⟨f, a, b, ⟨⟨hf, hab⟩, ha.2, hbA⟩, ha.1, fun hbX => hb ⟨hbX, hbA⟩⟩

/-- Edges connecting a part are at least its size minus one: now proved without PaperLib,
`card_le_of_spansOn` in `KnownResults.Combinatorics.Graph.LeafExchange.Ends`; this name is kept
for the files that use it. -/
theorem card_le_on {A : Finset W} {T : Finset E} (hT : ∀ f ∈ T, Inside ends (A : Set W) f)
    (h : SpansOn ends (A : Set W) (T : Set E)) : A.card ≤ T.card + 1 :=
  card_le_of_spansOn hT h

/-- **A leaf exchange keeps a spanning tree**: now proved without PaperLib, `IsSTree.of_leafEx` in
`KnownResults.Combinatorics.Graph.LeafExchange.Ends`; this name is kept for the files that use
it. -/
theorem IsSTree.leafEx [Fintype W] [DecidableEq E] (hl : Loopless ends) {T T' : Finset E}
    (hT : IsSTree ends T) (h : LeafEx ends T T') : IsSTree ends T' :=
  hT.of_leafEx hl h