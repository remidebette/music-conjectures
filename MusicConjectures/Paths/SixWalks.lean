module

public import MusicConjectures.Paths.EvenNoteClock

/-!
# Six neighbours on a note clock, stated with closed walks

`LayerStages.exists_three_hamiltonian_cycles`: the theorem of `EvenNoteClock.lean` with Mathlib's
notions only: three Hamiltonian cycles, as closed walks, no edge on two of them, every edge on one.
PaperLib's `IsHamiltonDecomposableInto` (AI-written, agent-reviewed) is unfolded in the proof
(`exists_walks`) and does not appear in the statement. Then four examples.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph

/-- A Hamilton decomposition, as closed walks. -/
theorem exists_walks {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (h : PaperLib.SimpleGraph.IsHamiltonDecomposableInto G k) :
    ∃ (u : Fin k → V) (w : ∀ i, G.Walk (u i) (u i)), (∀ i, (w i).IsHamiltonianCycle) ∧
      (∀ i j, i ≠ j → ∀ e ∈ (w i).edges, e ∉ (w j).edges) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (w i).edges := by
  obtain ⟨H, hH⟩ := PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.1 h
  obtain ⟨h1, h2, h3⟩ := PaperLib.SimpleGraph.isHamiltonDecomposition_iff.1 hH
  choose le u p hp adj using fun i =>
    PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff.1 (h1 i)
  have mem : ∀ i e, e ∈ ((p i).mapLe (le i)).edges ↔ e ∈ (H i).edgeSet := fun i e => by
    rw [Walk.edges_mapLe_eq_edges]
    induction e with | _ x y => exact (adj i x y).symm
  refine ⟨u, fun i => (p i).mapLe (le i),
    fun i => (hp i).map (f := Hom.ofLE (le i)) Function.bijective_id, fun i j hij e he he' => ?_,
    fun e he => ?_⟩
  · rw [mem] at he he'
    exact Set.disjoint_left.1 (disjoint_edgeSet.2 (h2 hij)) he he'
  · induction e with | _ x y =>
    rw [mem_edgeSet, ← h3, iSup_adj] at he
    obtain ⟨i, hi⟩ := he
    exact ⟨i, (mem i _).2 hi⟩

/-- **Six neighbours on a note clock, with Mathlib's notions only.** Three different steps below
half of `n` that together reach every note: three Hamiltonian cycles that share out the edges. -/
theorem exists_three_hamiltonian_cycles {n a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (ha' : 2 * a < n) (hb' : 2 * b < n) (hc' : 2 * c < n) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hg : Nat.gcd (Nat.gcd a b) (Nat.gcd c n) = 1) :
    ∃ (u : Fin 3 → ZMod n)
      (w : ∀ i, (circulantGraph {(a : ZMod n), (b : ZMod n), (c : ZMod n)}).Walk (u i) (u i)),
      (∀ i, (w i).IsHamiltonianCycle) ∧
      (∀ i j, i ≠ j → ∀ e ∈ (w i).edges, e ∉ (w j).edges) ∧
      ∀ e ∈ (circulantGraph {(a : ZMod n), (b : ZMod n), (c : ZMod n)}).edgeSet,
        ∃ i, e ∈ (w i).edges :=
  exists_walks (isHamiltonDecomposableInto_of_six ha hb hc ha' hb' hc' hab hac hbc hg)

example : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
    (circulantGraph {((3 : ℕ) : ZMod 12), ((4 : ℕ) : ZMod 12), ((5 : ℕ) : ZMod 12)}) 3 := by
  apply isHamiltonDecomposableInto_of_six <;> decide

example : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
    (circulantGraph {((3 : ℕ) : ZMod 24), ((4 : ℕ) : ZMod 24), ((7 : ℕ) : ZMod 24)}) 3 := by
  apply isHamiltonDecomposableInto_of_six <;> decide

example : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
    (circulantGraph {((2 : ℕ) : ZMod 36), ((3 : ℕ) : ZMod 36), ((6 : ℕ) : ZMod 36)}) 3 := by
  apply isHamiltonDecomposableInto_of_six <;> decide

example : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
    (circulantGraph {((5 : ℕ) : ZMod 90), ((6 : ℕ) : ZMod 90), ((10 : ℕ) : ZMod 90)}) 3 := by
  apply isHamiltonDecomposableInto_of_six <;> decide

end LayerStages
