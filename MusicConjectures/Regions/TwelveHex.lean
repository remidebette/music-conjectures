module

public import MusicConjectures.Regions.LevelCheck
public import MusicConjectures.Regions.TwelveHexChecks0
public import MusicConjectures.Regions.TwelveHexChecks1
public import MusicConjectures.Regions.TwelveHexChecks2
public import MusicConjectures.Regions.TwelveHexChecks3
public import MusicConjectures.Regions.TwelveHexChecks4
public import MusicConjectures.Regions.TwelveHexChecks5
public import MusicConjectures.Regions.TwelveHexChecks6
public import MusicConjectures.Regions.TwelveHexChecks7
public import MusicConjectures.Regions.TwelveHexChecks8
public import MusicConjectures.Regions.TwelveHexChecks9
public import MusicConjectures.Regions.TwelveHexChecks10

/-!
# The 12-note clock, hexagonal pads: 3487 one-octave regions up to translation

Source: MathOverflow question 92966 (D. Feldman, 2012); summary in our own words in
`notes/problems/mo-92966.md`. The note grid is the one of Hearsight's pads (the cell `(a, b)`
carries the note `4a + 3b` on the 12-note clock, `noteLattice 12 4 3`), with the six
neighbours of a hexagonal pad (`hexGrid`, defined in `MusicConjectures.NoteGrid`: the square steps
and `±(1, 1)`; on this grid the third direction is the fifth, as on the Tonnetz).

`count_twelve_hex` proves the count that `scripts/tonnetz_regions.py` and
`notes/drafts/mo-92966-evals.lean` computed: up to translation there are exactly 3487 fundamental
domains connected in `hexGrid`. The enumerator `level 12 4 3 hexDirs` lists them
(`MusicConjectures.NoteGrid.isDomain_iff_level_of`, with `adjDirs_hex`), and its levels, printed
by `scripts/gen_level_trees.py` (`MusicConjectures.TwelveHexData`), are checked by the kernel
(`decide +kernel`, no `native_decide`) in `MusicConjectures.TwelveHexChecks0` …
`TwelveHexChecks10`, generated with the data: one module per step, each level checked in parts
of at most 256 regions. The checks take about 20 minutes and up to 18 GB per module, so this
module is out of the default target: `lake build TwelveHex`.
The level sizes are 1, 3, 11, 43, 164, 579, 1778, 4470, 8557, 11373, 9261 and 3487.

Ours (no source): the statement in this form and the proof.
-/

@[expose] public section

namespace MusicConjectures.TwelveHex

open MusicConjectures MusicConjectures.NoteGrid MusicConjectures.LevelCheck
  MusicConjectures.TwelveHexData Pointwise

set_option maxHeartbeats 0

theorem dirs_ok : dirsOK hexDirs = true := by decide +kernel

theorem regions0 : regions hx0 = [[(0, 0)]] := by decide +kernel

theorem increasing11 : increasing 0 hx11.keys = true := by decide +kernel

theorem length11 : hx11.keys.length = 3487 := by decide +kernel

/-- The last level of the enumerator is the tree `hx11`. -/
theorem level11 : ∀ x, x ∈ level 12 4 3 hexDirs 11 ↔ x ∈ regions hx11 := by
  have s := fun {k tA tB} hk hvA hvB hA hB =>
    level_step (m := 12) (sa := 4) (sb := 3) (dirs := hexDirs) (k := k) (tA := tA) (tB := tB)
      hk dirs_ok hvA hvB hA hB
  exact s (s (s (s (s (s (s (s (s (s (s (level_zero regions0) valid0 valid1 grow0 parent0)
    valid1 valid2 grow1 parent1) valid2 valid3 grow2 parent2) valid3 valid4 grow3 parent3)
    valid4 valid5 grow4 parent4) valid5 valid6 grow5 parent5) valid6 valid7 grow6 parent6)
    valid7 valid8 grow7 parent7) valid8 valid9 grow8 parent8) valid9 valid10 grow9 parent9)
    valid10 valid11 grow10 parent10

/-- **The count on the 12-note clock, hexagonal pads.** Up to translation there are exactly
3487 fundamental domains of the cells carrying the note of the origin (steps 4 and 3) that are
connected in the six-neighbour grid: a set of 3487 of them such that every such domain is a
translate of exactly one. -/
theorem count_twelve_hex : ∃ F : Finset (Finset (Fin 2 → ℤ)), F.card = 3487 ∧
    (∀ E ∈ F, MusicConjectures.IsFundamentalDomain (noteLattice 12 4 3) E ∧
      (Periodic.hexGrid.induce (E : Set (Fin 2 → ℤ))).Connected) ∧
    ∀ D, MusicConjectures.IsFundamentalDomain (noteLattice 12 4 3) D ∧
      (Periodic.hexGrid.induce (D : Set (Fin 2 → ℤ))).Connected →
        ∃! E, E ∈ F ∧ ∃ a : Fin 2 → ℤ, D = a +ᵥ E := by
  rw [← length11]
  exact count_of_checks adjDirs_hex transInv_hex
    (noteHom_surjective_of (p := 1) (q := -1) (by norm_num)) level11 valid11 increasing11

end MusicConjectures.TwelveHex
