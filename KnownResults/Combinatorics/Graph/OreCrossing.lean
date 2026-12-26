module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Ore's crossing count on a Hamiltonian path

Let `x₀ x₁ … xₗ` be a Hamiltonian path of a finite simple graph on `n` vertices (so `l = n - 1`).
If the degrees of its two ends add up to at least `n`, then for some `i < l` the first vertex is
joined to `xᵢ₊₁` and the last one to `xᵢ`.

* `SimpleGraph.Walk.IsHamiltonian.exists_adj_getVert_of_card_le_degree_add_degree`

The proof is a pigeonhole count. The indices `i < l` with `x₀` joined to `xᵢ₊₁` are as many as the
neighbours of `x₀`, those with `xₗ` joined to `xᵢ` as many as the neighbours of `xₗ`; together they
are at least `n`, and there are only `n - 1` indices.

## Source

J. A. Bondy and V. Chvátal, *A method in graph theory*, Discrete Math. 15 (1976), (2.1) and its
proof, p. 112: on a Hamiltonian path whose ends have degrees adding up to at least the number of
vertices, such an index exists. They credit the result (2.1) to O. Ore, *Note on Hamilton circuits*, Amer.
Math. Monthly 67 (1960), p. 55, who proves Theorems 1 and 2 there by the same count.

What differs: Ore counts along a cyclic arrangement of the vertices with as few gaps (consecutive
vertices not joined) as possible, not along a path. In both papers the two vertices are not joined,
which the count does not use and is not asked here; and the index is a step towards a Hamiltonian
cycle, here it is the conclusion.

## In the libraries

Tau Ceti makes the same count inside the proof of
`SimpleGraph.Walk.IsHamiltonian.isHamiltonian_of_card_le_degree_add_degree`
(`TauCeti/Combinatorics/SimpleGraph/Hamiltonian/DegreeSum.lean`), which concludes that the graph
is Hamiltonian and does not state the index. cslib-frontier has it inside a private lemma
(`exists_cycEquiv_of_spanningPath`, `BondyChvatal.lean`), PaperLib a version for longest paths
inside another (`longest_isPath_cycle_or_degree_sum_le`, `ErdosGallaiCliques.lean`).
-/

@[expose] public section

open Finset

namespace SimpleGraph.Walk

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}

/-- **Ore's crossing count** (Bondy and Chvátal, Discrete Math. 15 (1976), proof of (2.1), p. 112;
Ore, Amer. Math. Monthly 67 (1960), p. 55, on a cyclic arrangement). On a Hamiltonian path whose ends
`u` and `v` have degrees adding up to at least the number of vertices, there are consecutive vertices
`xᵢ`, `xᵢ₊₁` with `u` joined to `xᵢ₊₁` and `v` joined to `xᵢ`. -/
theorem IsHamiltonian.exists_adj_getVert_of_card_le_degree_add_degree {p : G.Walk u v}
    (hp : p.IsHamiltonian) (hdeg : Fintype.card V ≤ G.degree u + G.degree v) :
    ∃ i < p.length, G.Adj u (p.getVert (i + 1)) ∧ G.Adj v (p.getVert i) := by
  have hA : G.degree u ≤ #{i ∈ range p.length | G.Adj u (p.getVert (i + 1))} := by
    rw [← card_neighborFinset_eq_degree]
    refine card_le_card_of_surjOn (fun i ↦ p.getVert (i + 1)) fun w hw ↦ ?_
    replace hw : G.Adj u w := by simpa using hw
    obtain ⟨j, rfl, hj⟩ := mem_support_iff_exists_getVert.mp (hp.mem_support w)
    obtain _ | j := j
    · simp at hw
    · exact ⟨j, by simpa using ⟨hj, hw⟩, rfl⟩
  have hB : G.degree v ≤ #{i ∈ range p.length | G.Adj v (p.getVert i)} := by
    rw [← card_neighborFinset_eq_degree]
    refine card_le_card_of_surjOn p.getVert fun w hw ↦ ?_
    replace hw : G.Adj v w := by simpa using hw
    obtain ⟨j, rfl, hj⟩ := mem_support_iff_exists_getVert.mp (hp.mem_support w)
    obtain rfl | hj := hj.eq_or_lt
    · simp at hw
    · exact ⟨j, by simpa using ⟨hj, hw⟩, rfl⟩
  obtain ⟨i, hi⟩ := inter_nonempty_of_card_lt_card_add_card
    (filter_subset (fun i ↦ G.Adj u (p.getVert (i + 1))) (range p.length))
    (filter_subset (fun i ↦ G.Adj v (p.getVert i)) _)
    (by have := hp.length_eq; have := Fintype.card_pos_iff.mpr ⟨u⟩; rw [card_range]; omega)
  simp only [mem_inter, mem_filter, mem_range] at hi
  exact ⟨i, hi.1.1, hi.1.2, hi.2.2⟩

end SimpleGraph.Walk
