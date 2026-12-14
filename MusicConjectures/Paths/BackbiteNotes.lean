module

public import MusicConjectures.Paths.BackbiteNotesData
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.ZMod.Defs

/-!
# The 12 notes with steps 3 and 4: backbites link all Hamiltonian paths

The graph: the circulant graph of the 12-note clock with steps 3 and 4 (Mathlib's
`SimpleGraph.circulantGraph {3, 4}` on `ZMod 12`: a note joined to the notes a minor third or a
major third above or below), the folded graph of the note grid of square pads of
`notes/problems/mo-92966.md`.

**Theorem B** (`backbiteLinked_thirds`): backbites (Kazazi, arXiv:2610.05068, p. 1 and
Observation 2.1 p. 3; `MusicConjectures.Backbite`) link all Hamiltonian paths of this
graph: every row of the twelve notes moving by thirds reaches every other one by backbites. Not
covered by the paper's theorem (no step `a` coprime to 12 with `2a` also a step, as noted in
`notes/problems/arxiv-2610.05068.md`).

Proof: the certificate of `MusicConjectures.BackbiteNotesData` (printed by
`scripts/backbite_cert.py notes`) checked by the kernel (`decide +kernel`, no `native_decide`)
through `MusicConjectures.BackbiteCheck.linked_of_cert`. The symmetries used are the 12
transpositions and the 12 inversions; 688 Hamiltonian paths end at the note 0, linked by a tree of
depth 5.

Also the counts (`card_hamPaths_thirds`, `card_endsJoined_thirds`): 4128 Hamiltonian paths (8256
lists, each path read both ways), of which 1512 have their two ends joined; those are the 126
Hamiltonian cycles with one of their 12 edges left out, which is said here but not proved (the
count of cycles itself is not a theorem). They agree with `scripts/backbite.py --cycles`.

Ours (no source): the statement in Lean and the proof.
-/

@[expose] public section

namespace MusicConjectures.BackbiteNotes

open MusicConjectures.Backbite MusicConjectures.BackbiteCheck
  MusicConjectures.BackbiteNotesData List

/-- **The 12 notes, joined by minor and major thirds.** -/
abbrev thirds : SimpleGraph (ZMod 12) :=
  SimpleGraph.circulantGraph {3, 4}

/-- `ZMod 12` is `Fin 12`. -/
def encEquiv : Fin 12 ≃ ZMod 12 :=
  Equiv.refl _

theorem adj_thirds12 : ∀ x y, (thirds.comap encEquiv).Adj x y ↔ y ∈ adjOf cert x := by
  intro x y
  simp only [SimpleGraph.comap_adj, SimpleGraph.circulantGraph_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  revert x y
  decide +kernel

set_option maxRecDepth 100000 in
theorem lev_thirds12 : lev (adjOf cert) 0 (12 - 1) = cert.paths := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem check_thirds12 : check cert 0 = true := by
  decide +kernel

/-- **Theorem B: backbites link all Hamiltonian paths of the 12 notes joined by thirds.** -/
theorem backbiteLinked_thirds : BackbiteLinked thirds :=
  (linked_of_cert adj_thirds12 lev_thirds12 check_thirds12).iso
    (SimpleGraph.Iso.comap encEquiv thirds)


set_option maxRecDepth 100000 in
theorem nodup_paths_thirds : cert.paths.Nodup := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem length_paths_thirds : cert.paths.length = 688 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem length_closed_thirds : (cert.paths.filter fun l => closedB cert l = true).length =
    252 := by
  decide +kernel

/-- **The count of Hamiltonian paths**: 8256 as lists, each path read both ways
(`IsHamPath.reverse_ne`), so 4128 paths. -/
theorem card_hamPaths_thirds : Nat.card {l // IsHamPath thirds l} = 2 * 4128 := by
  rw [← (card_hamPaths_iso (SimpleGraph.Iso.comap encEquiv thirds)).1]
  have := card_hamPaths adj_thirds12 lev_thirds12 check_thirds12 nodup_paths_thirds (fun _ => True)
    (fun _ _ _ => Iff.rfl)
  simp only [decide_true, filter_true, length_paths_thirds] at this
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun l =>
    (Iff.of_eq (and_true (IsHamPath (thirds.comap encEquiv) l))).symm)).trans ?_
  exact this.trans (by norm_num)

/-- **Paths whose ends are joined**: 3024 as lists, so 1512 paths, which are the
126 Hamiltonian cycles with one of their 12 edges left out (that last step is not proved
here). -/
theorem card_endsJoined_thirds :
    Nat.card {l // IsHamPath thirds l ∧ EndsJoined thirds l} = 2 * 1512 := by
  rw [← (card_hamPaths_iso (SimpleGraph.Iso.comap encEquiv thirds)).2]
  have := card_hamPaths adj_thirds12 lev_thirds12 check_thirds12 nodup_paths_thirds
    (fun l => closedB cert l = true) (closedB_map adj_thirds12 check_thirds12)
  rw [length_closed_thirds] at this
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun l =>
    and_congr_right' (closedB_iff (G := (thirds.comap encEquiv)) adj_thirds12 l).symm)).trans ?_
  exact this.trans (by norm_num)

end MusicConjectures.BackbiteNotes
