module

public import MusicConjectures.LevelCheck
public import MusicConjectures.SevenHexData

/-!
# The 7-note clock, hexagonal pads: 96 one-octave regions up to translation

Source: MathOverflow question 92966 (D. Feldman, 2012); summary in our own words in
`notes/problems/mo-92966.md`. The note grid of `MusicConjectures.SevenNotes` (the cell `(a, b)`
carries the note `2a + b` on the 7-note clock, `noteLattice 7 2 1`), with the six neighbours of
a hexagonal pad (`hexGrid`, defined in `MusicConjectures.NoteGrid`).

`count_seven_hex` proves the count that `scripts/tonnetz_regions.py` and
`notes/drafts/mo-92966-evals.lean` computed: up to translation there are exactly 96 fundamental
domains connected in `hexGrid`. Same method as `MusicConjectures.TwelveHex`: the levels of
`level 7 2 1 hexDirs`, printed by `scripts/gen_level_trees.py` (`MusicConjectures.SevenHexData`),
are checked by the kernel (`decide +kernel`, no `native_decide`) with the checks of
`MusicConjectures.LevelCheck`. The level sizes are 1, 3, 11, 35, 87, 137 and 96.

Ours (no source): the statement in this form and the proof.
-/

@[expose] public section

namespace MusicConjectures.SevenHex

open MusicConjectures MusicConjectures.NoteGrid MusicConjectures.LevelCheck
  MusicConjectures.SevenHexData Pointwise

set_option maxHeartbeats 0

theorem dirs_ok : dirsOK hexDirs = true := by decide +kernel

theorem regions0 : regions h70 = [[(0, 0)]] := by decide +kernel
theorem valid0 : validAll h70 = true := by decide +kernel
theorem valid1 : validAll h71 = true := by decide +kernel
theorem valid2 : validAll h72 = true := by decide +kernel
theorem valid3 : validAll h73 = true := by decide +kernel
theorem valid4 : validAll h74 = true := by decide +kernel
theorem valid5 : validAll h75 = true := by decide +kernel
theorem valid6 : validAll h76 = true := by decide +kernel

theorem grow0 : checkA 7 2 1 hexDirs h70 h71 = true := by decide +kernel
theorem grow1 : checkA 7 2 1 hexDirs h71 h72 = true := by decide +kernel
theorem grow2 : checkA 7 2 1 hexDirs h72 h73 = true := by decide +kernel
theorem grow3 : checkA 7 2 1 hexDirs h73 h74 = true := by decide +kernel
theorem grow4 : checkA 7 2 1 hexDirs h74 h75 = true := by decide +kernel
theorem grow5 : checkA 7 2 1 hexDirs h75 h76 = true := by decide +kernel

theorem parent0 : checkB 7 2 1 hexDirs h70 h71 = true := by decide +kernel
theorem parent1 : checkB 7 2 1 hexDirs h71 h72 = true := by decide +kernel
theorem parent2 : checkB 7 2 1 hexDirs h72 h73 = true := by decide +kernel
theorem parent3 : checkB 7 2 1 hexDirs h73 h74 = true := by decide +kernel
theorem parent4 : checkB 7 2 1 hexDirs h74 h75 = true := by decide +kernel
theorem parent5 : checkB 7 2 1 hexDirs h75 h76 = true := by decide +kernel

theorem increasing6 : increasing 0 h76.keys = true := by decide +kernel

theorem length6 : h76.keys.length = 96 := by decide +kernel

/-- The last level of the enumerator is the tree `h76`. -/
theorem level6 : ∀ x, x ∈ level 7 2 1 hexDirs 6 ↔ x ∈ regions h76 := by
  have s := fun {k tA tB} hk hvA hvB hA hB =>
    level_step (m := 7) (sa := 2) (sb := 1) (dirs := hexDirs) (k := k) (tA := tA) (tB := tB)
      hk dirs_ok hvA hvB hA hB
  exact s (s (s (s (s (s (level_zero regions0) valid0 valid1 grow0 parent0)
    valid1 valid2 grow1 parent1) valid2 valid3 grow2 parent2) valid3 valid4 grow3 parent3)
    valid4 valid5 grow4 parent4) valid5 valid6 grow5 parent5

/-- **The count on the 7-note clock, hexagonal pads.** Up to translation there are exactly 96
fundamental domains of the cells carrying the note of the origin (steps 2 and 1) that are
connected in the six-neighbour grid: a set of 96 of them such that every such domain is a
translate of exactly one. -/
theorem count_seven_hex : ∃ F : Finset (Finset (Fin 2 → ℤ)), F.card = 96 ∧
    (∀ E ∈ F, MusicConjectures.IsFundamentalDomain (noteLattice 7 2 1) E ∧
      (Periodic.hexGrid.induce (E : Set (Fin 2 → ℤ))).Connected) ∧
    ∀ D, MusicConjectures.IsFundamentalDomain (noteLattice 7 2 1) D ∧
      (Periodic.hexGrid.induce (D : Set (Fin 2 → ℤ))).Connected →
        ∃! E, E ∈ F ∧ ∃ a : Fin 2 → ℤ, D = a +ᵥ E := by
  rw [← length6]
  exact count_of_checks adjDirs_hex transInv_hex
    (noteHom_surjective_of (p := 0) (q := 1) (by norm_num)) level6 valid6 increasing6

end MusicConjectures.SevenHex
