module

public import PaperLib.Combinatorics.SimpleGraph.CayleyHamiltonian

/-!
# Graphs isomorphic to Cayley graphs

Mathlib's Cayley graphs (`SimpleGraph.mulCayley s`: `u` joined to `u * g` for `g ∈ s`) and
Google DeepMind's PaperLib (formal-papers, v4.36.0,
`PaperLib/Combinatorics/SimpleGraph/CayleyHamiltonian.lean`; AI-written and only agent-reviewed,
the statements used here read in this work, none depending on a `@[megatheorem]` axiom:
`scripts/CheckAxioms.lean`) give the symmetries and the connectedness of a graph once it is
written as a Cayley graph:

* `vertexTransitive_of_iso`: a graph isomorphic to a Cayley graph is vertex-transitive, by
  PaperLib's left translations `SimpleGraph.mulCayleyMulLeftIso`;
* `connected_iff_of_iso`: it is connected exactly when the generators generate the group,
  PaperLib's `SimpleGraph.connected_mulCayley_iff_closure_eq_top`.

Used for the triads under P, L, R (`MusicConjectures.TriadCycles.plrIso`, the dihedral group of
order 24 by three reflections) and the graph `G20` of Wu and Peng
(`MusicConjectures.BackbiteStuck.G20Iso`).

Ours (no source): the two transfers (one line each).
-/

@[expose] public section

namespace MusicConjectures.Cayley

open SimpleGraph

variable {V M : Type*} [Group M] {G : SimpleGraph V} {s : Set M}

/-- **A graph isomorphic to a Cayley graph is vertex-transitive**: conjugate PaperLib's left
translation by `e y * (e x)⁻¹`. -/
theorem vertexTransitive_of_iso (e : G ≃g mulCayley s) (x y : V) :
    ∃ φ : G ≃g G, φ x = y :=
  ⟨(e.trans (mulCayleyMulLeftIso s (e y * (e x)⁻¹))).trans e.symm, by simp⟩

/-- **Connected exactly when the generators generate the group** (PaperLib). -/
theorem connected_iff_of_iso (e : G ≃g mulCayley s) :
    G.Connected ↔ Subgroup.closure s = ⊤ :=
  e.connected_iff.trans (connected_mulCayley_iff_closure_eq_top s)

end MusicConjectures.Cayley
