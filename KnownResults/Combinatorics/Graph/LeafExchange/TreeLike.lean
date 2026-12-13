module

public import KnownResults.Combinatorics.Graph.LeafExchange

/-!
# Tree-like multigraphs: definition and statement of Broersma and Li's theorem

The statement, in the language of Mathlib's multigraphs (`Graph α β`) and Tau Ceti's
connectivity, of the theorem of H. Broersma and Li Xueliang: in a finite connected multigraph,
leaf exchanges link all spanning trees exactly when the multigraph is *tree-like*.

Source: H. Broersma, X. Li, *The connectivity of the leaf-exchange spanning tree graph of a
graph*, Ars Combin. 43 (1996), 225-231, Theorem 1, p. 226. There a graph is tree-like when every
block that is not a single edge holds at most one cut vertex; the graphs are simple, and the
multigraph case is called obvious in the introduction (p. 225) without proof.

What differs from the source:
* multigraphs, with loops and parallel edges, and any vertex and edge types; a spanning tree is
  given by its set of edges (`Graph.IsSpanningTreeSet`), and the leaf exchanges are those of
  `Graph.IsLeafExchange` (no vertex kept still);
* the condition is said without blocks (`Graph.IsTreeLike`), by the pieces left at each cut
  vertex: for every cut vertex `c` and every connected component `H` of `G` without `c`, either
  exactly one edge joins `c` to `H`, or `H` with `c` has no cut vertex. In a connected
  multigraph this is the block condition with "a single edge" read as one edge of the
  multigraph: two parallel edges between two cut vertices make a block that is not a single edge
  (and then two spanning trees differing in that edge are not linked). The equivalence with
  blocks is argued on paper, not proved here; Tau Ceti's vertex blocks (`Graph.IsBlock`) do not
  see parallel edges, so the block form would need the edge count of each block as well.

## Main definitions

* `Graph.IsTreeLike G`: the condition above.
* `Graph.BroersmaLiTreeLike`: the theorem, as a statement, proved in
  `KnownResults.Combinatorics.Graph.LeafExchange.BroersmaLi` (`Graph.broersmaLiTreeLike`).
-/

@[expose] public section

open scoped Graph

universe u v

namespace Graph

variable {α : Type u} {β : Type v}

/-- **Tree-like** (the condition of Broersma and Li, said by pieces): for every cut vertex `c`
and every connected component `H` of `G` without `c`, either exactly one edge of `G` joins `c` to
a vertex of `H`, or the multigraph induced on `H` and `c` has no cut vertex. -/
def IsTreeLike (G : Graph α β) : Prop :=
  ∀ c, G.IsCutVertex c → ∀ H : Graph α β, H.IsConnectedComponentOf (G.deleteVerts {c}) →
    (∃! e, ∃ x ∈ V(H), G.IsLink e c x) ∨ ∀ v, ¬ (G.induce (insert c V(H))).IsCutVertex v

/-- **Broersma and Li's theorem, as a statement** (1996, Theorem 1): a finite connected
multigraph has all its spanning trees linked by leaf exchanges exactly when it is tree-like.
Proved in `KnownResults.Combinatorics.Graph.LeafExchange.BroersmaLi`. -/
def BroersmaLiTreeLike : Prop :=
  ∀ (α : Type u) (β : Type v) (G : Graph α β),
    V(G).Finite → G.Connected → (G.IsTreeLike ↔ G.SpanningTreesLinked)

end Graph
