module

public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.CutVertex

/-!
# Leaf exchanges between spanning trees of a multigraph: definitions and statement

The statement, in the language of Mathlib's multigraphs (`Graph α β`) and Tau Ceti's
connectivity, of a theorem of Lovász: in a connected multigraph with no cut vertex, any two
spanning trees are linked by leaf exchanges that never move one chosen vertex.

The proof is in `KnownResults.Combinatorics.Graph.LeafExchange.Lovasz` (`Graph.lovaszLeafExchange`),
carried over from multigraphs given by a function `ends : E → Sym2 W`
(`KnownResults.Combinatorics.Graph.LeafExchange.Ends`, `leafEx_linked_rooted`); this file fixes
what the theorem says for any `Graph`.

Sources:
* L. Lovász, *A homology theory for spanning trees of a graph*, Acta Math. Acad. Sci. Hungar.
  30 (1977), 241-251, Theorem 2, p. 241 (introduced there as an unpublished lemma of Bondy and
  Lovász): for a 2-connected graph and a vertex `a`, the spanning trees are linked by exchanges
  of an end edge at an end vertex other than `a`.
* With no vertex kept still, for simple graphs: F. Harary, R. J. Mokken, M. J. Plantholt,
  *Interpolation theorem for diameters of spanning trees*, IEEE Trans. Circuits Syst. 30 (1983),
  429-432, Theorem 1, p. 429 (their "endline exchanges").
* X. Li, V. Neumann-Lara, E. Rivera-Campo, *Two approaches for the generalization of leaf edge
  exchange graphs on spanning trees to connected spanning k-edge subgraphs of a graph*,
  Ars Combin. 75 (2005), 257-265: leaf exchanges link the spanning trees
  of a 2-connected multigraph (the case `k = n − 1`; multigraphs without loops, p. 258).

What differs from the sources: the graph may have loops and parallel edges and any vertex and
edge types; a spanning tree is given by its set of edges; "2-connected" is said as "connected
and no cut vertex" (`Graph.IsCutVertex`, Tau Ceti), so the graphs with one or two vertices are
included.

## Main definitions

* `Graph.IsSpanningTreeSet G T`: the edges `T` of `G` form a spanning tree.
* `Graph.IsLeafEdge G T v e`: `e` is the only edge of `T` at the vertex `v`.
* `Graph.LeafExchange G a T T'`: `T'` is `T` with the only edge at some vertex `v ≠ a` replaced
  by another edge at `v`.
* `Graph.LeafExchangeLinked G`: any two spanning trees are linked by such exchanges, through
  spanning trees, for every choice of `a`.
* `Graph.IsLeafExchange`, `Graph.SpanningTreesLinked`: the same with no vertex kept still (used by
  `KnownResults.Combinatorics.Graph.LeafExchange.TreeLike`).
* `Graph.LovaszLeafExchange`: the theorem, as a statement.
-/

@[expose] public section

open scoped Graph

universe u v

namespace Graph

variable {α : Type u} {β : Type v}

/-- The edges `T` of `G` form a spanning tree: restricted to them, `G` (on all its vertices) is
connected and has no cycle. -/
def IsSpanningTreeSet (G : Graph α β) (T : Set β) : Prop :=
  T ⊆ E(G) ∧ (G.restrict T).Connected ∧ (G.restrict T).IsForest

/-- `e` is the only edge of `T` at the vertex `v`: in a spanning tree, `v` is a leaf and `e` its
edge. -/
def IsLeafEdge (G : Graph α β) (T : Set β) (v : α) (e : β) : Prop :=
  e ∈ T ∧ G.Inc e v ∧ ∀ f ∈ T, G.Inc f v → f = e

theorem IsLeafEdge.mem {G : Graph α β} {T : Set β} {v : α} {e : β} (h : G.IsLeafEdge T v e) :
    e ∈ T :=
  h.1

theorem IsLeafEdge.inc {G : Graph α β} {T : Set β} {v : α} {e : β} (h : G.IsLeafEdge T v e) :
    G.Inc e v :=
  h.2.1

/-- A leaf exchange that does not move `a`: the only edge of `T` at some vertex `v ≠ a` is
replaced by another edge of `G` at `v`. -/
def LeafExchange (G : Graph α β) (a : α) (T T' : Set β) : Prop :=
  ∃ v e f, v ≠ a ∧ G.IsLeafEdge T v e ∧ G.Inc f v ∧ T' = insert f (T \ {e})

/-- Any two spanning trees of `G` are linked by leaf exchanges that do not move `a`, passing
through spanning trees only, for every vertex `a`. -/
def LeafExchangeLinked (G : Graph α β) : Prop :=
  ∀ a ∈ V(G), ∀ T T' : Set β, G.IsSpanningTreeSet T → G.IsSpanningTreeSet T' →
    Relation.ReflTransGen
      (fun S S' => G.IsSpanningTreeSet S ∧ G.IsSpanningTreeSet S' ∧ G.LeafExchange a S S') T T'

/-- A leaf exchange, at any vertex: the only edge of `T` at some vertex `v` is replaced by another
edge of `G` at `v`. -/
def IsLeafExchange (G : Graph α β) (T T' : Set β) : Prop :=
  ∃ v e f, G.IsLeafEdge T v e ∧ G.Inc f v ∧ T' = insert f (T \ {e})

/-- Any two spanning trees of `G` are linked by leaf exchanges (at any vertex), passing through
spanning trees only. -/
def SpanningTreesLinked (G : Graph α β) : Prop :=
  ∀ T T' : Set β, G.IsSpanningTreeSet T → G.IsSpanningTreeSet T' →
    Relation.ReflTransGen
      (fun S S' => G.IsSpanningTreeSet S ∧ G.IsSpanningTreeSet S' ∧ G.IsLeafExchange S S') T T'

/-- **Lovász's theorem, as a statement** (1977, Theorem 2): in a finite connected multigraph
with no cut vertex, the spanning trees are linked by leaf exchanges that never move a chosen
vertex. Proved in `KnownResults.Combinatorics.Graph.LeafExchange.Lovasz`. -/
def LovaszLeafExchange : Prop :=
  ∀ (α : Type u) (β : Type v) (G : Graph α β),
    V(G).Finite → G.Connected → (∀ x, ¬ G.IsCutVertex x) → G.LeafExchangeLinked

end Graph
