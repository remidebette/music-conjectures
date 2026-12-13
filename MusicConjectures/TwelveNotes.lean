module

public import MusicConjectures.TwelveNotesData

/-!
# The 12-note clock, square touching: 747 one-octave regions up to translation

Source: MathOverflow question 92966 (D. Feldman, 2012); summary in our own words in
`notes/problems/mo-92966.md`. The note grid is the one of Hearsight's pads: the cell `(a, b)`
carries the note `4a + 3b` on the 12-note clock (`noteLattice 12 4 3`, as in
`MusicConjectures.PadsAndTriads`), and the cells touch along the four square directions (the
grid of the question).

`count_twelve` proves the count that `scripts/tonnetz_regions.py` and
`notes/drafts/mo-92966-evals.lean` computed: up to translation there are exactly 747 connected
fundamental domains. The proof runs the enumerator `level` of `MusicConjectures.NoteGrid`, proved
correct for every note clock, through the checks of `MusicConjectures.LevelCheck`: each level printed
by `scripts/gen_level_trees.py` (`MusicConjectures.TwelveNotesData`) is checked by the kernel
(`decide +kernel`, no `native_decide`) to be exactly what the level before grows into. The level
sizes are 1, 2, 6, 18, 53, 150, 400, 924, 1689, 2238, 1886 and 747.

Ours (no source): the statement in this form and the proof.
-/

@[expose] public section

namespace MusicConjectures.TwelveNotes

open MusicConjectures MusicConjectures.NoteGrid MusicConjectures.LevelCheck
  MusicConjectures.TwelveNotesData Pointwise

set_option maxHeartbeats 0

/-- Every note is reached: `4 - 3 = 1`. -/
theorem noteHom_surjective_12 : Function.Surjective (noteHom 12 4 3) :=
  noteHom_surjective_of (p := 1) (q := -1) (by norm_num)

theorem dirs_ok : dirsOK squareDirs = true := by decide +kernel

theorem regions0 : regions sq0 = [[(0, 0)]] := by decide +kernel

theorem valid0 : validAll sq0 = true := by decide +kernel
theorem valid1 : validAll sq1 = true := by decide +kernel
theorem valid2 : validAll sq2 = true := by decide +kernel
theorem valid3 : validAll sq3 = true := by decide +kernel
theorem valid4 : validAll sq4 = true := by decide +kernel
theorem valid5 : validAll sq5 = true := by decide +kernel
theorem valid6 : validAll sq6 = true := by decide +kernel
theorem valid7 : validAll sq7 = true := by decide +kernel
theorem valid8 : validAll sq8 = true := by decide +kernel
theorem valid9 : validAll sq9 = true := by decide +kernel
theorem valid10 : validAll sq10 = true := by decide +kernel
theorem valid11 : validAll sq11 = true := by decide +kernel

theorem grow0 : checkA 12 4 3 squareDirs sq0 sq1 = true := by decide +kernel
theorem grow1 : checkA 12 4 3 squareDirs sq1 sq2 = true := by decide +kernel
theorem grow2 : checkA 12 4 3 squareDirs sq2 sq3 = true := by decide +kernel
theorem grow3 : checkA 12 4 3 squareDirs sq3 sq4 = true := by decide +kernel
theorem grow4 : checkA 12 4 3 squareDirs sq4 sq5 = true := by decide +kernel
theorem grow5 : checkA 12 4 3 squareDirs sq5 sq6 = true := by decide +kernel
theorem grow6 : checkA 12 4 3 squareDirs sq6 sq7 = true := by decide +kernel
theorem grow7 : checkA 12 4 3 squareDirs sq7 sq8 = true := by decide +kernel
theorem grow8 : checkA 12 4 3 squareDirs sq8 sq9 = true := by decide +kernel
theorem grow9 : checkA 12 4 3 squareDirs sq9 sq10 = true := by decide +kernel
theorem grow10 : checkA 12 4 3 squareDirs sq10 sq11 = true := by decide +kernel

theorem parent0 : checkB 12 4 3 squareDirs sq0 sq1 = true := by decide +kernel
theorem parent1 : checkB 12 4 3 squareDirs sq1 sq2 = true := by decide +kernel
theorem parent2 : checkB 12 4 3 squareDirs sq2 sq3 = true := by decide +kernel
theorem parent3 : checkB 12 4 3 squareDirs sq3 sq4 = true := by decide +kernel
theorem parent4 : checkB 12 4 3 squareDirs sq4 sq5 = true := by decide +kernel
theorem parent5 : checkB 12 4 3 squareDirs sq5 sq6 = true := by decide +kernel
theorem parent6 : checkB 12 4 3 squareDirs sq6 sq7 = true := by decide +kernel
theorem parent7 : checkB 12 4 3 squareDirs sq7 sq8 = true := by decide +kernel
theorem parent8 : checkB 12 4 3 squareDirs sq8 sq9 = true := by decide +kernel
theorem parent9 : checkB 12 4 3 squareDirs sq9 sq10 = true := by decide +kernel
theorem parent10 : checkB 12 4 3 squareDirs sq10 sq11 = true := by decide +kernel

theorem increasing11 : increasing 0 sq11.keys = true := by decide +kernel

theorem length11 : sq11.keys.length = 747 := by decide +kernel

/-- The last level of the enumerator is the tree `sq11`. -/
theorem level11 : ∀ x, x ∈ level 12 4 3 squareDirs 11 ↔ x ∈ regions sq11 := by
  have s := fun {k tA tB} hk hvA hvB hA hB =>
    level_step (m := 12) (sa := 4) (sb := 3) (dirs := squareDirs) (k := k) (tA := tA) (tB := tB)
      hk dirs_ok hvA hvB hA hB
  exact s (s (s (s (s (s (s (s (s (s (s (level_zero regions0) valid0 valid1 grow0 parent0)
    valid1 valid2 grow1 parent1) valid2 valid3 grow2 parent2) valid3 valid4 grow3 parent3)
    valid4 valid5 grow4 parent4) valid5 valid6 grow5 parent5) valid6 valid7 grow6 parent6)
    valid7 valid8 grow7 parent7) valid8 valid9 grow8 parent8) valid9 valid10 grow9 parent9)
    valid10 valid11 grow10 parent10

/-- **The count on the 12-note clock, square touching.** Up to translation there are exactly
747 connected fundamental domains of the cells carrying the note of the origin (steps 4 and 3):
a set of 747 of them such that every connected fundamental domain is a translate of exactly
one. -/
theorem count_twelve : ∃ F : Finset (Finset (Fin 2 → ℤ)), F.card = 747 ∧
    (∀ E ∈ F, IsConnectedDomain (noteLattice 12 4 3) E) ∧
    ∀ D, IsConnectedDomain (noteLattice 12 4 3) D → ∃! E, E ∈ F ∧ ∃ a : Fin 2 → ℤ, D = a +ᵥ E := by
  rw [← length11]
  exact count_of_checks adjDirs_square transInv_grid noteHom_surjective_12 level11 valid11
    increasing11

end MusicConjectures.TwelveNotes
