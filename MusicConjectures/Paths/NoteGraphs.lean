module

public import MusicConjectures.Paths.Cayley
public import MusicConjectures.Paths.BackbiteNotes
public import MusicConjectures.Paths.HexTours
public import PaperLibDropped.Combinatorics.SimpleGraph.CayleyEdgeHamiltonian

/-!
# Note graphs are Hamiltonian: Marušič's theorem through PaperLib

A **note graph** is a circulant graph of the note clock: the notes `ZMod n`, a note joined to the notes
a step of `s` above or below (Mathlib's `SimpleGraph.circulantGraph s`). On an abelian group a
circulant graph is a Cayley graph (`circulantGraph_eq_addCayley`: `u - v ∈ s` or `v - u ∈ s`, the
same as `-u + v ∈ s` or `-v + u ∈ s`), which answers the TODO of Mathlib's
`Mathlib/Combinatorics/SimpleGraph/Cayley.lean` for abelian groups.

**`circulantGraph_isHamiltonian`**: on a note clock of at least 3 notes, if the steps generate the
note clock (`AddSubgroup.closure s = ⊤`; it suffices that `1` is a sum of steps and their negatives,
`closure_eq_top_of_one_mem`), the note graph is Hamiltonian (Mathlib's
`SimpleGraph.IsHamiltonian`): a tour through all the notes, each once, back to the first. This is
**Marušič's theorem** (every connected Cayley graph of a finite abelian group of order at least 3
is Hamiltonian). The name follows PaperLib; D. Witte and J. A. Gallian, "A survey: Hamiltonian
cycles in Cayley graphs", Discrete Math. 51 (1984) 293–304, p. 295, say it was shown
independently by several authors, and cite D. Marušič, "Hamiltonian circuits in Cayley graphs",
Discrete Math. 46 (1983) 49–54, for a step beyond abelian groups; C. C. Chen and N. F. Quimpo,
"On strongly hamiltonian abelian group graphs", Combinatorial Mathematics VIII, LNM 884 (1981)
23–34, Thm 4 p. 33, prove more: a Hamiltonian path between any two vertices, unless the graph is
a cycle or bipartite. Proved in Google DeepMind's PaperLib
(formal-papers, v4.36.0, `PaperLib/Combinatorics/SimpleGraph/CayleyHamiltonian.lean`,
`SimpleGraph.addCayley_isHamiltonian_of_connected`), with its connectedness criterion
`SimpleGraph.connected_addCayley_iff_closure_eq_top`. PaperLib is AI-written and only
agent-reviewed; the two statements use only the standard axioms
(`#print axioms`, and `scripts/CheckAxioms.lean` over this module).

Examples: the 12 notes by thirds (`thirds_isHamiltonian`, steps 3 and 4,
`BackbiteNotes.thirds`, 126 tours counted in `BackbiteCycles`)
and the 12 notes of the hexagonal pads (`hexNotes_isHamiltonian`, steps 3, 4 and 5,
`HexTours.hexNotes`, where three tours are written out): `4 - 3 = 1`.

Ours (no source but the one above): the identification with Cayley graphs and the corollaries.
-/

@[expose] public section

namespace NoteGraphs

open SimpleGraph

/-- **A circulant graph of an abelian group is its Cayley graph.** -/
theorem circulantGraph_eq_addCayley {A : Type*} [AddCommGroup A] (s : Set A) :
    circulantGraph s = addCayley s := by
  ext u v
  simp [addCayley_adj, neg_add_eq_sub, or_comm]

variable {n : ℕ} [NeZero n]

/-- Steps generate the note clock as soon as `1` is a sum of steps and their negatives. -/
theorem closure_eq_top_of_one_mem {s : Set (ZMod n)} (h : (1 : ZMod n) ∈ AddSubgroup.closure s) :
    AddSubgroup.closure s = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [← ZMod.natCast_zmod_val x, ← nsmul_one]
  exact AddSubgroup.nsmul_mem _ h _

omit [NeZero n] in
/-- **A note graph is connected exactly when its steps generate the note clock** (PaperLib). -/
theorem connected_circulantGraph_iff (s : Set (ZMod n)) :
    (circulantGraph s).Connected ↔ AddSubgroup.closure s = ⊤ := by
  rw [circulantGraph_eq_addCayley, connected_addCayley_iff_closure_eq_top]

/-- **A note graph whose steps generate the note clock is Hamiltonian** (Marušič's theorem, from
PaperLib's `SimpleGraph.addCayley_isHamiltonian_of_connected`; AI-written and agent-reviewed). -/
theorem circulantGraph_isHamiltonian (hn : 3 ≤ n) {s : Set (ZMod n)}
    (hs : AddSubgroup.closure s = ⊤) : (circulantGraph s).IsHamiltonian := by
  have hc := (connected_circulantGraph_iff s).mpr hs
  rw [circulantGraph_eq_addCayley] at hc ⊢
  exact addCayley_isHamiltonian_of_connected (by rwa [ZMod.card]) hc

/-- **Every step of a connected note graph lies in a tour.** On a note clock of at least 3 notes
whose steps generate it, any two neighbouring notes are consecutive in some Hamiltonian cycle:
each single interval move can be part of a tour through all the notes. Every edge of a connected
Cayley graph of a finite abelian group of order at least 3 lies on a Hamiltonian cycle: when the
graph is neither a cycle nor bipartite this follows from C. C. Chen and N. F. Quimpo (LNM 884
(1981) 23–34, Thm 4 p. 33: a Hamiltonian path joins any two vertices), and the statement with
the bipartite case is Thm 1.4.8 p. 8 of E. Westlund's thesis,
https://doi.org/10.37099/mtu.dc.etds/206, attributed there to Chen and Quimpo. From PaperLib's
`SimpleGraph.addCayley_exists_isHamiltonianCycle_mem_edges` (copied in `PaperLibDropped`, from a
module PaperLib dropped at v4.37; AI-written and agent-reviewed). -/
theorem circulantGraph_exists_isHamiltonianCycle_mem_edges (hn : 3 ≤ n) {s : Set (ZMod n)}
    (hs : AddSubgroup.closure s = ⊤) {x y : ZMod n} (hxy : (circulantGraph s).Adj x y) :
    ∃ (u : ZMod n) (C : (circulantGraph s).Walk u u), C.IsHamiltonianCycle ∧ s(x, y) ∈ C.edges := by
  have hc := (connected_circulantGraph_iff s).mpr hs
  rw [circulantGraph_eq_addCayley] at hc hxy ⊢
  exact addCayley_exists_isHamiltonianCycle_mem_edges hc (by rwa [ZMod.card]) hxy

/-- `4 - 3 = 1`: steps containing 3 and 4 generate the 12-note clock. -/
theorem closure_of_three_four {s : Set (ZMod 12)} (h3 : (3 : ZMod 12) ∈ s)
    (h4 : (4 : ZMod 12) ∈ s) : AddSubgroup.closure s = ⊤ :=
  closure_eq_top_of_one_mem <| by
    have := AddSubgroup.sub_mem _ (AddSubgroup.subset_closure h4)
      (AddSubgroup.subset_closure h3)
    rwa [show (4 : ZMod 12) - 3 = 1 by decide] at this

/-- **The 12 notes by thirds are Hamiltonian.** -/
theorem thirds_isHamiltonian : BackbiteNotes.thirds.IsHamiltonian :=
  circulantGraph_isHamiltonian (by norm_num) (closure_of_three_four (by simp) (by simp))

/-- **Every third lies in a tour of the 12 notes by thirds**: any move by a minor or a major third
is part of a twelve-tone row that moves only by thirds. -/
theorem thirds_exists_isHamiltonianCycle_mem_edges {x y : ZMod 12}
    (hxy : BackbiteNotes.thirds.Adj x y) :
    ∃ (u : ZMod 12) (C : BackbiteNotes.thirds.Walk u u), C.IsHamiltonianCycle ∧
      s(x, y) ∈ C.edges :=
  circulantGraph_exists_isHamiltonianCycle_mem_edges (by norm_num)
    (closure_of_three_four (by simp) (by simp)) hxy

/-- **The 12 notes of the hexagonal pads are Hamiltonian.** -/
theorem hexNotes_isHamiltonian : HexTours.hexNotes.IsHamiltonian :=
  circulantGraph_isHamiltonian (by norm_num) (closure_of_three_four (by simp) (by simp))

end NoteGraphs
