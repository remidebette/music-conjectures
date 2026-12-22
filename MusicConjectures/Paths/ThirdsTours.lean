module

public import MusicConjectures.Paths.HexTours
public import MusicConjectures.Paths.BackbiteNotes

/-!
# Two tours by thirds: a Hamilton decomposition of the 12 notes, steps 3 and 4

The 12 notes joined by minor and major thirds (`BackbiteNotes.thirds`, Mathlib's
`SimpleGraph.circulantGraph {3, 4}` on `ZMod 12`) form a 4-regular graph with 24 edges.

**`isHamiltonDecomposition_thirds`**: the two twelve-tone rows

* `0 3 6 10 1 9 5 2 11 7 4 8`,
* `0 4 1 5 8 11 3 7 10 2 6 9`,

each closed back to its first note, move only by thirds, share no move, and together use every
third of the 12 notes once: a Hamilton decomposition in the sense of PaperLib's
`PaperLib.SimpleGraph.IsHamiltonDecomposition` (AI-written and agent-reviewed). The rows were
found by a search over the Hamiltonian cycles of the graph; the proof is by the kernel
(`decide +kernel`), with the checks of `HexTours.isHamiltonianCycleSubgraph_tour`.

That such a decomposition exists is known in general: every connected 4-regular Cayley graph of
a finite abelian group splits into two Hamiltonian cycles (J.-C. Bermond, O. Favaron and
M. Maheo, *Hamiltonian decomposition of Cayley graphs of degree 4*, J. Combin. Theory Ser. B 46
(1989) 142–153, Main Theorem p. 143). In degree 4 this alone puts every edge on a Hamiltonian
cycle, which `NoteGraphs.circulantGraph_exists_isHamiltonianCycle_mem_edges` gives in every
degree. For a note graph with steps
`±a, ±b` on `ZMod n` the hypotheses read: `a`, `b`, `-a`, `-b` four different nonzero notes
(so `2a ≠ 0`, `2b ≠ 0`, `a ≠ ±b`) and `gcd(a, b, n) = 1`. Its proof is not in Lean anywhere we
looked (Mathlib, Tau Ceti, PaperLib and its dropped `HamiltonDecomposition` modules, which have
the definitions and the 4-regular framework but not this theorem), so only this instance is
proved here. Ours: the two rows and the proof.
-/

@[expose] public section

namespace ThirdsTours

open SimpleGraph HexTours

instance : DecidableRel BackbiteNotes.thirds.Adj := fun x y =>
  decidable_of_iff (x ≠ y ∧ (x - y ∈ ({3, 4} : Finset (ZMod 12)) ∨
    y - x ∈ ({3, 4} : Finset (ZMod 12)))) (by
    simp [BackbiteNotes.thirds, circulantGraph_adj, Finset.mem_insert, Finset.mem_singleton])

/-- The two rows by thirds. -/
def r₁ : List (ZMod 12) := [0, 3, 6, 10, 1, 9, 5, 2, 11, 7, 4, 8]
def r₂ : List (ZMod 12) := [0, 4, 1, 5, 8, 11, 3, 7, 10, 2, 6, 9]

/-- The two rows as a family. -/
def rows : Fin 2 → List (ZMod 12) :=
  ![r₁, r₂]

/-- The two tours as a family. -/
def tours (i : Fin 2) : SimpleGraph (ZMod 12) :=
  tour (rows i)

instance (i : Fin 2) : DecidableRel (tours i).Adj :=
  inferInstanceAs (DecidableRel (tour (rows i)).Adj)

theorem cycle₁ : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph BackbiteNotes.thirds (tour r₁) :=
  isHamiltonianCycleSubgraph_tour r₁ rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem cycle₂ : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph BackbiteNotes.thirds (tour r₂) :=
  isHamiltonianCycleSubgraph_tour r₂ rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Two tours by thirds**: the two rows form a Hamilton decomposition of the 12 notes with
steps 3 and 4. -/
theorem isHamiltonDecomposition_thirds :
    PaperLib.SimpleGraph.IsHamiltonDecomposition BackbiteNotes.thirds tours := by
  rw [PaperLib.SimpleGraph.isHamiltonDecomposition_iff]
  refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
  · fin_cases i
    exacts [cycle₁, cycle₂]
  · show Disjoint (tours i) (tours j)
    rw [disjoint_iff_inf_le]
    intro x y h
    simp only [inf_adj] at h
    revert x y
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide +kernel
  · ext x y
    simp only [iSup_adj, Fin.exists_fin_succ, Fin.exists_fin_zero]
    revert x y
    decide +kernel

end ThirdsTours
