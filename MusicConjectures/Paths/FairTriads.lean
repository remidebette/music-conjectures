module

public import MusicConjectures.Paths.TriadCycles
public import MusicConjectures.Paths.FairDihedralMoves

/-!
# The 24 triads under P, L, R: a fair list of Hamiltonian paths

Gillibert's fair traversal question (Left to Solve `gillibert-fair-traversal`; L. Gillibert,
"The Fair Traversal Conjecture", note of 17 November 2026, 2 pages): does every connected
vertex-transitive graph have a nonempty list of Hamiltonian paths, repetitions allowed, using
every edge equally often? See `notes/problems/gillibert-fair-traversal.md`.

**Theorem** (`fair_plr`): yes for the graph of the 24 major and minor triads joined by P, L and R
(`BackbiteTriads.plr`), in the shape of the site's Lean target. It is the triad graph of the
offsets 0, 4, 9 (`TriadCycles.plr_eq_triad`), so this is `FairClock.fair_triad` on 12 notes, itself a
corollary of the dihedral result `fair_dihedral`. (A kernel-checked certificate of 72 paths using
each edge 46 times proved it first; it was removed as a repeat.)

Ours (no source): the statement for this graph and its proof.
-/

@[expose] public section

namespace FairTriads

open BackbiteTriads

/-- **The 24 triads under P, L, R are fair**: a nonempty list of Hamiltonian paths of `plr` using
every edge equally often, in the shape of the site's target for `gillibert-fair-traversal`. -/
theorem fair_plr :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → ZMod 12 × Bool) (P : ∀ i, plr.Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ plr.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k := by
  rw [TriadCycles.plr_eq_triad]
  exact FairClock.fair_triad _ ⟨1, 1, by decide⟩

end FairTriads
