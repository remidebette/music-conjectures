module

public import MusicConjectures.Paths.BackbiteTriads
public import MusicConjectures.Paths.BackbiteNotes
public import MusicConjectures.Paths.HamCycles
import all Mathlib.Data.List.Defs
import all Mathlib.Data.List.Sort

/-!
# The Hamiltonian cycles of the triads under P, L, R and of the notes by thirds

**`card_hamCycles_plr`**: the 24 major and minor triads joined by P, L and R
(`MusicConjectures.BackbiteTriads.plr`) have exactly **62** Hamiltonian cycles.
**`card_hamCycles_thirds`**: the 12 notes joined by minor and major thirds
(`MusicConjectures.BackbiteNotes.thirds`) have exactly **126**. A cycle is counted once, as its
set of edges (`MusicConjectures.HamCycles.hamCycles`), whatever its start and direction.

The same counts in Mathlib's words (`card_isHamiltonianCycle_plr`, `card_isHamiltonianCycle_thirds`):
62 and 126 edge sets of closed walks `p` with `p.IsHamiltonianCycle`
(`MusicConjectures.HamCycles.hamCycles_eq`), that is Mathlib's Hamiltonian cycles up to start and
direction.

Proof: the certificates already checked for the backbites list the Hamiltonian paths ending at
one vertex (470 for the triads, 688 for the notes); the kernel (`decide +kernel`) counts the
distinct edge sets among those whose ends are joined (124 and 252 of them, so each cycle twice,
once per direction), and `MusicConjectures.HamCycles.card_hamCycles` proves that this is the
number of cycles. The counts agree with `scripts/backbite.py --cycles`, and with the paths whose
ends are joined counted in `BackbiteTriads` and `BackbiteNotes`: 1488 = 62 · 24 and
1512 = 126 · 12 (each cycle with one of its edges left out).

The number 62 is known: G. Albini and S. Antonini, "Hamiltonian cycles in the topological dual of
the Tonnetz", in *Mathematics and Computation in Music* (MCM 2009), Springer CCIS 38 (2009) 1–10,
§3 p. 5, found the 62 cycles by computer and sorted them into eight classes under the 24
symmetries (pp. 6–7). That count is in the known-results library, with a proof of its own on
Mathlib only (a search the kernel runs, proved complete):
`KnownResults/Combinatorics/Graph/PLRHamiltonianCycles.lean`
(`NeoRiemannian.card_isHamiltonianCycle_plrGraph`). Here it comes out of the backbite certificate.
Ours: the count 126 for the notes by thirds, the Lean statements and the proofs.
-/

@[expose] public section

namespace MusicConjectures.BackbiteCycles

open MusicConjectures.Backbite MusicConjectures.BackbiteCheck MusicConjectures.HamCycles List

section Triads

open MusicConjectures.BackbiteTriads MusicConjectures.BackbiteTriadsData

set_option maxRecDepth 100000 in
theorem keys_plr24 :
    ((cert.paths.filter fun l => closedB cert l).map cycKey).dedup.length = 62 := by
  decide +kernel

/-- **The 24 triads under P, L, R have 62 Hamiltonian cycles.** -/
theorem card_hamCycles_plr : Nat.card (hamCycles plr) = 62 := by
  rw [← card_hamCycles_iso (SimpleGraph.Iso.comap encEquiv plr)]
  exact (card_hamCycles adj_plr24 lev_plr24 (by norm_num)).trans keys_plr24

/-- **62 Hamiltonian cycles of Mathlib** (`SimpleGraph.Walk.IsHamiltonianCycle`), up to start
and direction (counted by their edge sets). -/
theorem card_isHamiltonianCycle_plr :
    Nat.card {s : Finset (Sym2 (ZMod 12 × Bool)) //
      ∃ (u : ZMod 12 × Bool) (p : plr.Walk u u), p.IsHamiltonianCycle ∧ p.edges.toFinset = s} =
      62 := by
  rw [← card_hamCycles_plr, hamCycles_eq]
  rfl

end Triads

section Notes

open MusicConjectures.BackbiteNotes MusicConjectures.BackbiteNotesData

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

end MusicConjectures.BackbiteCycles
