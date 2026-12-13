module

public import TauCeti.Combinatorics.Graph.Serre.Quotient
public import TauCeti.Combinatorics.Graph.Serre.SpanningTree

/-!
# Trees of representatives, in Tau Ceti's language of Serre graphs: statement

The statement, for Tau Ceti's Serre graphs (`TauCeti.SerreGraph`), its quotients by a group
acting without inversions (`SerreGraph.quotient`, `SerreGraph.quotientMap`) and its spanning
trees (`SerreGraph.SpanningTree`), of Serre's lifting of trees: a spanning tree of the quotient
of a connected graph lifts to a subtree of the graph that the projection maps isomorphically onto
it, a *tree of representatives*.

Source: J.-P. Serre, *Trees* (Springer, 1980), ch. I, §3.1, Proposition 14, p. 25; the name *tree of
representatives* is that of §3.1, after the proposition. There the group acts without inversion on a
connected graph `X`, and every subtree of the quotient `G \ X` lifts to a subtree of `X`; a lift of
a maximal tree meets each orbit of vertices once.

What differs from the source:
* only spanning trees of the quotient are lifted (the case used for trees of representatives);
  a subtree that is not spanning is a spanning tree of a part of the quotient, which is not
  itself a quotient here, so the general case would need its own statement;
* the group acts through a homomorphism `φ : G →* Γ.Aut`, Tau Ceti's form, and "without
  inversion" is Tau Ceti's hypothesis `hφ`: no element sends a dart to its reverse;
* the lift is given by a set `A` of vertices and a reversal-closed set `D` of darts starting in
  `A` (`SerreGraph.subgraph`), with the two bijections said by `Set.BijOn`. Together they make
  the projection an isomorphism of the subgraph onto the tree (`Hom.toIso`), so the statement
  also says that the subgraph is a tree.

The proof is in `KnownResults.Combinatorics.Graph.Serre.TreeOfReps.Lift`
(`TauCeti.SerreGraph.treeOfRepresentatives`). The same result for coverings of Mathlib's quivers
is `KnownResults.Quiver.TreeOfReps`.

## Main definitions

* `TauCeti.SerreGraph.IsTreeOfReps`: a subgraph that the projection maps bijectively onto a
  spanning tree of the quotient.
* `TauCeti.SerreGraph.TreeOfRepresentatives`: Serre's Proposition 14 for spanning trees, as a
  statement.
-/

@[expose] public section

universe u v w

namespace TauCeti
namespace SerreGraph

variable {G : Type w} [Group G] (Γ : SerreGraph.{u, v}) (φ : G →* Γ.Aut)
  (hφ : ∀ (g : G) (e : Γ.E), φ g • e ≠ Γ.rev e)

/-- A **tree of representatives** of a spanning tree `T` of the quotient `Γ.quotient φ hφ`: a set
`A` of vertices and a reversal-closed set `D` of darts starting in `A`, forming a tree, that the
projection maps bijectively onto all vertices of the quotient and onto the darts of `T`. -/
def IsTreeOfReps (T : (Γ.quotient φ hφ).SpanningTree) (A : Set Γ.V) (D : Set Γ.E) : Prop :=
  ∃ (hsrc : ∀ e ∈ D, Γ.src e ∈ A) (hrev : ∀ e ∈ D, Γ.rev e ∈ D),
    (Γ.subgraph A D hsrc hrev).IsTree ∧
    Set.BijOn (Γ.quotientMap φ hφ).mapV A Set.univ ∧
    Set.BijOn (Γ.quotientMap φ hφ).mapE D T.darts

/-- **Serre's lifting of trees, as a statement** (*Trees*, I §3.1, Proposition 14, for spanning
trees): for a group acting without inversions on a connected Serre graph, every spanning tree of
the quotient has a tree of representatives. Proved in
`KnownResults.Combinatorics.Graph.Serre.TreeOfReps.Lift`. -/
def TreeOfRepresentatives : Prop :=
  ∀ (Γ : SerreGraph.{u, v}) (G : Type w) [Group G] (φ : G →* Γ.Aut)
    (hφ : ∀ (g : G) (e : Γ.E), φ g • e ≠ Γ.rev e), Γ.Connected →
    ∀ T : (Γ.quotient φ hφ).SpanningTree, ∃ A D, Γ.IsTreeOfReps φ hφ T A D

end SerreGraph
end TauCeti
