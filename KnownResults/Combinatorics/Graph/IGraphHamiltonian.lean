module

public import KnownResults.Combinatorics.Graph.IGraphOdd
public import KnownResults.Combinatorics.Graph.IGraphPart

/-!
# Connected I-graphs are Hamiltonian

**`SimpleGraph.iGraphTheorem`**: the I-graph with steps `a`, `b` on `n` notes, neither step its own opposite and the two
together generating, has a Hamilton cycle, unless it is a generalized Petersen graph `G(n, 2)` with `n` congruent to 5
modulo 6.

The numbers of outer and inner cycles have no common factor. Either both are 1 and both steps generate, or one of them
is even and the other is 1, or, up to exchanging the two copies, the first is odd and at least 3.

**Source.** For the generalized Petersen graphs: B. Alspach, "The classification of Hamiltonian generalized Petersen
graphs", Journal of Combinatorial Theory, Series B 34 (1983), 293–312. For I-graphs: S. Bonvicini and T. Pisanski, "A
novel characterization of cubic Hamiltonian graphs via the associated quartic graphs", Ars Mathematica Contemporanea 12
(2017), 1–24, Theorems 1.1 and 1.2, p. 2. The result is known; the proof here is ours and relies on none of their
results. One part of it, `IGraphArcs.lean`, takes up an idea of the second paper (Theorem 2.2 and Section 6, pp. 15–20).
-/

@[expose] public section

namespace SimpleGraph

/-- **Connected I-graphs are Hamiltonian**, apart from `G(n, 2)` with `n` congruent to 5 modulo 6. -/
theorem iGraphTheorem : IGraphTheorem := by
  intro n _ a b ha hb hab hne
  obtain ⟨N, V, F⟩ := exists_frame hab
  have hba : AddSubgroup.closure {b, a} = ⊤ := by rwa [Set.pair_comm]
  have hn := F.size ha
  have hc := F.cop
  rcases Nat.even_or_odd (AddSubgroup.zmultiples a).index with h | h
  · have h' : Odd (AddSubgroup.zmultiples b).index := by
      rw [← Nat.not_even_iff_odd]
      intro h'
      have := Nat.dvd_gcd h.two_dvd h'.two_dvd
      rw [hc] at this
      omega
    by_cases h1 : (AddSubgroup.zmultiples b).index = 1
    · rw [h1] at F
      exact isHamiltonian_of_even_index F.isUnit_right ha h
    · exact isHamiltonian_igraph_swap hn (isHamiltonian_of_odd_index hba hb ha h' h1)
  · by_cases h1 : (AddSubgroup.zmultiples a).index = 1
    · obtain ⟨V', F'⟩ := F.swap
      rw [h1] at F'
      have hu := F'.isUnit_right
      rcases Nat.even_or_odd (AddSubgroup.zmultiples b).index with h2 | h2
      · exact isHamiltonian_igraph_swap hn (isHamiltonian_of_even_index hu hb h2)
      · by_cases h3 : (AddSubgroup.zmultiples b).index = 1
        · rw [h3] at F
          exact isHamiltonian_of_isUnit hu F.isUnit_right ha hb hne
        · exact isHamiltonian_igraph_swap hn (isHamiltonian_of_odd_index hba hb ha h2 h3)
    · exact isHamiltonian_of_odd_index hab ha hb h h1

end SimpleGraph
