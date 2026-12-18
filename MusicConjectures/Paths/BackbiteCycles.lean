module

public import MusicConjectures.Paths.BackbiteTriads
public import MusicConjectures.Paths.BackbiteNotes
public import MusicConjectures.Paths.HamCycles
public import KnownResults.Combinatorics.Graph.PLRHamiltonianCycles
import all Mathlib.Data.List.Defs
import all Mathlib.Data.List.Sort

/-!
# The Hamiltonian cycles of the triads under P, L, R and of the notes by thirds

**`card_hamCycles_plr`**: the 24 major and minor triads joined by P, L and R
(`BackbiteTriads.plr`) have exactly **62** Hamiltonian cycles.
**`card_hamCycles_thirds`**: the 12 notes joined by minor and major thirds
(`BackbiteNotes.thirds`) have exactly **126**. A cycle is counted once, as its
set of edges (`HamCycles.hamCycles`), whatever its start and direction.

The same counts in Mathlib's words (`card_isHamiltonianCycle_plr`, `card_isHamiltonianCycle_thirds`):
62 and 126 edge sets of closed walks `p` with `p.IsHamiltonianCycle`
(`HamCycles.hamCycles_eq`), that is Mathlib's Hamiltonian cycles up to start and
direction.

For the notes by thirds the proof is a certificate: the one already checked for the backbites
lists the 688 Hamiltonian paths ending at one vertex; the kernel (`decide +kernel`) counts the
distinct edge sets among the 252 whose ends are joined (each cycle twice, once per direction), and
`HamCycles.card_hamCycles` proves that this is the number of cycles. The count agrees with
`scripts/backbite.py --cycles`, and with the paths whose ends are joined counted in
`BackbiteNotes`: 1512 = 126 · 12 (each cycle with one of its edges left out).

For the triads the number 62 is known: G. Albini and S. Antonini, "Hamiltonian cycles in the
topological dual of the Tonnetz", in *Mathematics and Computation in Music* (MCM 2009), Springer
CCIS 38 (2009) 1–10, §3 p. 5, found the 62 cycles by computer and sorted them into eight classes
under the 24 symmetries (pp. 6–7). It is proved in the known-results library
(`KnownResults/Combinatorics/Graph/PLRHamiltonianCycles.lean`,
`NeoRiemannian.card_isHamiltonianCycle_plrGraph`), and taken from there (`plr_eq_plrGraph`); a
second certificate for it from the backbite paths was removed as a repeat.
Ours: the count 126 for the notes by thirds, the Lean statements and the proofs.
-/

@[expose] public section

namespace BackbiteCycles

open Backbite BackbiteCheck HamCycles List

section Triads

open BackbiteTriads BackbiteTriadsData

/-- `plr` is the known-results library's `NeoRiemannian.plrGraph`. -/
theorem plr_eq_plrGraph : plr = NeoRiemannian.plrGraph := by
  ext x y
  revert x y
  decide +kernel

/-- **62 Hamiltonian cycles of Mathlib** (`SimpleGraph.Walk.IsHamiltonianCycle`), up to start
and direction (counted by their edge sets): `NeoRiemannian.card_isHamiltonianCycle_plrGraph`. -/
theorem card_isHamiltonianCycle_plr :
    Nat.card {s : Finset (Sym2 (ZMod 12 × Bool)) //
      ∃ (u : ZMod 12 × Bool) (p : plr.Walk u u), p.IsHamiltonianCycle ∧ p.edges.toFinset = s} =
      62 := by
  rw [plr_eq_plrGraph]
  exact NeoRiemannian.card_isHamiltonianCycle_plrGraph

/-- **The 24 triads under P, L, R have 62 Hamiltonian cycles.** -/
theorem card_hamCycles_plr : Nat.card (hamCycles plr) = 62 := by
  rw [hamCycles_eq]
  exact card_isHamiltonianCycle_plr

end Triads

section Notes

open BackbiteNotes BackbiteNotesData

set_option maxRecDepth 100000 in
theorem keys_thirds12 :
    ((cert.paths.filter fun l => closedB cert l).map cycKey).dedup.length = 126 := by
  decide +kernel

/-- **The 12 notes joined by thirds have 126 Hamiltonian cycles.** -/
theorem card_hamCycles_thirds : Nat.card (hamCycles thirds) = 126 := by
  rw [← card_hamCycles_iso (SimpleGraph.Iso.comap encEquiv thirds)]
  exact (card_hamCycles adj_thirds12 lev_thirds12 (by norm_num)).trans keys_thirds12

/-- **126 Hamiltonian cycles of Mathlib** (`SimpleGraph.Walk.IsHamiltonianCycle`), up to start
and direction (counted by their edge sets). -/
theorem card_isHamiltonianCycle_thirds :
    Nat.card {s : Finset (Sym2 (ZMod 12)) //
      ∃ (u : ZMod 12) (p : thirds.Walk u u), p.IsHamiltonianCycle ∧ p.edges.toFinset = s} =
      126 := by
  rw [← card_hamCycles_thirds, hamCycles_eq]
  rfl

end Notes

end BackbiteCycles
