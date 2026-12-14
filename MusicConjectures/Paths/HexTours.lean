module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Tactic.FinCases
public import PaperLib.Combinatorics.SimpleGraph.HamiltonDecomposition.Basic

/-!
# Three tours on the hexagonal pads: a Hamilton decomposition of the 12 notes, steps 3, 4, 5

The graph `hexNotes`: the 12-note clock with a note joined to the notes a minor third, a major
third or a fourth above or below (Mathlib's `SimpleGraph.circulantGraph {3, 4, 5}` on `ZMod 12`).
It is the folded graph of the hexagonal pads: on the pads the third direction is the fifth, and
`7 = -5` on the note clock, so the steps 3, 4, 7 give the same graph. Each note has six neighbours and
there are 36 edges.

**`isHamiltonDecomposition_hexNotes`**: the three twelve-tone rows

* `0 3 6 2 5 9 1 10 7 11 8 4`,
* `0 5 10 3 8 1 6 11 4 9 2 7`,
* `0 8 5 1 4 7 3 11 2 10 6 9`,

each closed back to its first note, are Hamiltonian cycles of `hexNotes` that share no edge and
together use all 36: a **Hamilton decomposition**, in the sense of PaperLib's
`PaperLib.SimpleGraph.IsHamiltonDecomposition` (`PaperLib/Combinatorics/SimpleGraph/
HamiltonDecomposition/Basic.lean`: each part a Hamiltonian cycle subgraph, the parts pairwise
disjoint, their supremum the graph). PaperLib is AI-written and only agent-reviewed; the
definitions used here were read in this work. The cycles were found by `scripts/hamilton_tours.py`.

That such a decomposition exists is known: a 6-regular connected Cayley graph of an abelian group
with a generator of full order has one (M. Dean, "On Hamilton cycle decomposition of 6-regular
circulant graphs", Graphs Combin. 22 (2006) 331–340, Main Theorem p. 331;
`notes/problems/alspach-hamilton-decomposition-abelian-cayley.md`).
Ours: this instance (the three rows) and the proof, by the kernel (`decide +kernel`, no
`native_decide`).
-/

@[expose] public section

namespace MusicConjectures.HexTours

open SimpleGraph

/-- **The 12 notes on hexagonal pads**: steps 3, 4 and 5 (up or down). -/
def hexNotes : SimpleGraph (ZMod 12) :=
  circulantGraph {3, 4, 5}

instance : DecidableRel hexNotes.Adj := fun x y =>
  decidable_of_iff (x ≠ y ∧ (x - y ∈ ({3, 4, 5} : Finset (ZMod 12)) ∨
    y - x ∈ ({3, 4, 5} : Finset (ZMod 12)))) (by
    simp [hexNotes, circulantGraph_adj, Finset.mem_insert, Finset.mem_singleton])

/-- The cycle closing a list: each note joined to the next, the last to the first. -/
def tour (l : List (ZMod 12)) : SimpleGraph (ZMod 12) :=
  fromRel fun x y => (x, y) ∈ l.zip (l.rotate 1)

instance (l : List (ZMod 12)) : DecidableRel (tour l).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- The three tours. -/
def t₁ : List (ZMod 12) := [0, 3, 6, 2, 5, 9, 1, 10, 7, 11, 8, 4]
def t₂ : List (ZMod 12) := [0, 5, 10, 3, 8, 1, 6, 11, 4, 9, 2, 7]
def t₃ : List (ZMod 12) := [0, 8, 5, 1, 4, 7, 3, 11, 2, 10, 6, 9]

/-- The three rows. -/
def rows : Fin 3 → List (ZMod 12) :=
  ![t₁, t₂, t₃]

/-- The tours as a family. -/
def tours (i : Fin 3) : SimpleGraph (ZMod 12) :=
  tour (rows i)

instance (i : Fin 3) : DecidableRel (tours i).Adj :=
  inferInstanceAs (DecidableRel (tour (rows i)).Adj)

/-- A tour, closed, as a walk of its own graph from `0` to `0`. -/
def walkOf (l : List (ZMod 12)) (h0 : (l ++ [0]).head (by simp) = 0)
    (hl : (l ++ [0]).getLast (by simp) = 0) (hch : (l ++ [0]).IsChain (tour l).Adj) :
    (tour l).Walk 0 0 :=
  (Walk.ofSupport (l ++ [0]) (by simp) hch).copy h0 hl

/-- The checks that make a closed list a Hamiltonian cycle subgraph. -/
theorem isHamiltonianCycleSubgraph_tour (l : List (ZMod 12)) (h0 : (l ++ [0]).head (by simp) = 0)
    (hl : (l ++ [0]).getLast (by simp) = 0) (hch : (l ++ [0]).IsChain (tour l).Adj)
    (hle : ∀ x y, (tour l).Adj x y → hexNotes.Adj x y)
    (hcyc : (walkOf l h0 hl hch).edges.Nodup ∧ (walkOf l h0 hl hch).support.tail.Nodup ∧
      ∀ a, (walkOf l h0 hl hch).support.tail.count a = 1)
    (hedges : ∀ x y, (tour l).Adj x y ↔ s(x, y) ∈ (walkOf l h0 hl hch).edges) :
    PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph hexNotes (tour l) := by
  have hne : walkOf l h0 hl hch ≠ Walk.nil := by
    intro h
    have := hcyc.2.2 0
    rw [h] at this
    simp at this
  rw [PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff]
  refine ⟨fun x y h => hle x y h, 0, walkOf l h0 hl hch, ?_, hedges⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one, Walk.isCycle_def,
    Walk.isTrail_def]
  exact ⟨⟨hcyc.1, hne, hcyc.2.1⟩, hcyc.2.2⟩

theorem cycle₁ : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph hexNotes (tour t₁) :=
  isHamiltonianCycleSubgraph_tour t₁ rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem cycle₂ : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph hexNotes (tour t₂) :=
  isHamiltonianCycleSubgraph_tour t₂ rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem cycle₃ : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph hexNotes (tour t₃) :=
  isHamiltonianCycleSubgraph_tour t₃ rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Three tours on the hexagonal pads**: the three rows form a Hamilton decomposition of the
12 notes with steps 3, 4, 5 (PaperLib's `IsHamiltonDecomposition`). -/
theorem isHamiltonDecomposition_hexNotes :
    PaperLib.SimpleGraph.IsHamiltonDecomposition hexNotes tours := by
  rw [PaperLib.SimpleGraph.isHamiltonDecomposition_iff]
  refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
  · fin_cases i
    exacts [cycle₁, cycle₂, cycle₃]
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

/-- **Each tour has 12 edges and the graph 36**: the three tours use every edge once. -/
theorem card_edges : hexNotes.edgeFinset.card = 36 ∧ ∀ i, (tours i).edgeFinset.card = 12 := by
  refine ⟨by decide +kernel, fun i => ?_⟩
  fin_cases i <;> decide +kernel

end MusicConjectures.HexTours
