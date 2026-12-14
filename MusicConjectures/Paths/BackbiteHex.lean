module

public import MusicConjectures.Paths.BackbiteHexChecks0
public import MusicConjectures.Paths.BackbiteHexChecks1
public import MusicConjectures.Paths.BackbiteHexChecks2
public import MusicConjectures.Paths.HexTours

/-!
# The 12 notes on hexagonal pads: backbites link all Hamiltonian paths

The graph: `MusicConjectures.HexTours.hexNotes`, the 12-note clock with steps 3, 4 and 5 (the
folded graph of the hexagonal pads; each note has six neighbours, half the note clock, the exact
boundary of Kazazi's Conjecture 7.8).

**`backbiteLinked_hex`**: backbites (Kazazi, arXiv:2610.05068, p. 1 and Observation 2.1 p. 3;
`MusicConjectures.Backbite`) link all Hamiltonian paths of this graph: every
twelve-tone row moving by thirds and fourths reaches every other one by backbites. There are
311 592 such paths (`scripts/backbite.py`; computed, not proved here); 51 932 of them end at the
note 0.

Proof: the keyed certificate of `MusicConjectures.BackbiteHexData` (printed by
`scripts/backbite_keys.py`), checked through `MusicConjectures.BackbiteKeys.linked_of_keys`. The
enumeration of the paths ending at 0 is split by their last three notes into 30 chunks, each
checked by the kernel (`decide +kernel`, no `native_decide`) in
`MusicConjectures.BackbiteHexChecks0` to `BackbiteHexChecks2`. The symmetries are the 12
transpositions and the 12 inversions; the witnesses have depth at most 9. Measured on the
Windows PC: each check module (ten chunks) about 3½ min and at most 7 GB; the three
side by side, 3.9 min of wall time and 21 GB together. So this module is its own target, out of
the default one (and of CI): `lake build BackbiteHex`.

The earlier certificate of `MusicConjectures.BackbiteCheck`, which lists the paths, had reached
40 GB after 38 min and was stopped.

Ours (no source): the statement in Lean and the proof.
-/

@[expose] public section

namespace MusicConjectures.BackbiteHex

open MusicConjectures.Backbite MusicConjectures.BackbiteCheck MusicConjectures.BackbiteKeys
  MusicConjectures.BackbiteHexData MusicConjectures.HexTours List

set_option maxRecDepth 100000

/-- `ZMod 12` is `Fin 12`. -/
def encEquiv : Fin 12 ≃ ZMod 12 :=
  Equiv.refl _

theorem adj_hex12 : ∀ x y, (hexNotes.comap encEquiv).Adj x y ↔ y ∈ adjOf cert.base x := by
  intro x y
  simp only [SimpleGraph.comap_adj, hexNotes, SimpleGraph.circulantGraph_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  revert x y
  decide +kernel

theorem tables_hex12 : tablesOK cert 0 = true := by
  decide +kernel

theorem seeds_hex12 : lev (adjOf cert.base) 0 2 = seedsT := by
  decide +kernel

theorem length_seeds_hex12 : seedsT.length = 30 := by
  decide +kernel

theorem chunks_hex12 : ∀ i, i < seedsT.length → chunkOK cert (seedsT.getD i []) 9 = true := by
  intro i hi
  rw [length_seeds_hex12] at hi
  interval_cases i
  exacts [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10,
    chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18, chunk19, chunk20,
    chunk21, chunk22, chunk23, chunk24, chunk25, chunk26, chunk27, chunk28, chunk29]

/-- **Backbites link all Hamiltonian paths of the 12 notes on hexagonal pads.** -/
theorem backbiteLinked_hex : BackbiteLinked hexNotes :=
  (linked_of_keys adj_hex12 tables_hex12 (k₁ := 2) (k₂ := 9) (by norm_num) seeds_hex12
    chunks_hex12).iso (SimpleGraph.Iso.comap encEquiv hexNotes)

end MusicConjectures.BackbiteHex
