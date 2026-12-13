module

public import MusicConjectures.GridSwaps
public import MusicConjectures.LevelCheck
public import MusicConjectures.SevenNotesData

/-!
# The 7-note clock: the swap theorem of mo-92966, and the count of 44

Source: MathOverflow question 92966 (D. Feldman, 2012) and its one answer (R. Bacher, 2012);
summary in our own words in `notes/problems/mo-92966.md`.

The cell `(a, b)` of `ℤ²` carries the note `2a + b` on the 7-note clock; `L7` is the subgroup
of cells carrying the note of `(0, 0)`, of index 7.

- `main_seven`: the statement `main` of `notes/drafts/mo-92966.lean` for this subgroup, any two
  connected fundamental domains linked by one-cell swaps: a case of the general theorem
  `MusicConjectures.Periodic.mo92966_main`. (Earlier it was proved on its own, by a
  certificate of swaps between the 44 regions checked by the kernel; the general theorem made
  that unnecessary.)
- `count_seven`: up to translation there are exactly 44 connected fundamental domains, the count
  found by `scripts/tonnetz_regions.py`. Same method as `MusicConjectures.TwelveNotes`: the
  levels of the enumerator `level 7 2 1 squareDirs` (`MusicConjectures.NoteGrid`), printed by
  `scripts/gen_level_trees.py` (`MusicConjectures.SevenNotesData`), are checked by the kernel
  (`decide +kernel`, no `native_decide`) with the checks of `MusicConjectures.LevelCheck`. The
  level sizes are 1, 2, 6, 16, 38, 62 and 44.

Ours (no source): the statements in this form and the proofs.
-/

@[expose] public section

namespace MusicConjectures.SevenNotes

open MusicConjectures MusicConjectures.NoteGrid MusicConjectures.LevelCheck
  MusicConjectures.SevenNotesData Pointwise

set_option maxHeartbeats 0

/-- The cells carrying the note of the origin on the 7-note clock with steps 2 and 1. -/
abbrev L7 : AddSubgroup (Fin 2 → ℤ) := noteLattice 7 2 1

instance finiteIndex_L7 : L7.FiniteIndex :=
  inferInstanceAs (noteHom 7 2 1).ker.FiniteIndex

/-- **The swap theorem on the 7-note clock**: `main` of `notes/drafts/mo-92966.lean` for
`n = 2` and the subgroup `L7`. -/
theorem main_seven : ∀ D E : {D : Finset (Fin 2 → ℤ) // IsConnectedDomain L7 D},
    Relation.ReflTransGen (fun A B : {D : Finset (Fin 2 → ℤ) // IsConnectedDomain L7 D} =>
      Swap A.1 B.1) D E :=
  Periodic.mo92966_main 2 L7 inferInstance

theorem dirs_ok : dirsOK squareDirs = true := by decide +kernel

theorem regions0 : regions s70 = [[(0, 0)]] := by decide +kernel
theorem valid0 : validAll s70 = true := by decide +kernel
theorem valid1 : validAll s71 = true := by decide +kernel
theorem valid2 : validAll s72 = true := by decide +kernel
theorem valid3 : validAll s73 = true := by decide +kernel
theorem valid4 : validAll s74 = true := by decide +kernel
theorem valid5 : validAll s75 = true := by decide +kernel
theorem valid6 : validAll s76 = true := by decide +kernel

theorem grow0 : checkA 7 2 1 squareDirs s70 s71 = true := by decide +kernel
theorem grow1 : checkA 7 2 1 squareDirs s71 s72 = true := by decide +kernel
theorem grow2 : checkA 7 2 1 squareDirs s72 s73 = true := by decide +kernel
theorem grow3 : checkA 7 2 1 squareDirs s73 s74 = true := by decide +kernel
theorem grow4 : checkA 7 2 1 squareDirs s74 s75 = true := by decide +kernel
theorem grow5 : checkA 7 2 1 squareDirs s75 s76 = true := by decide +kernel

theorem parent0 : checkB 7 2 1 squareDirs s70 s71 = true := by decide +kernel
theorem parent1 : checkB 7 2 1 squareDirs s71 s72 = true := by decide +kernel
theorem parent2 : checkB 7 2 1 squareDirs s72 s73 = true := by decide +kernel
theorem parent3 : checkB 7 2 1 squareDirs s73 s74 = true := by decide +kernel
theorem parent4 : checkB 7 2 1 squareDirs s74 s75 = true := by decide +kernel
theorem parent5 : checkB 7 2 1 squareDirs s75 s76 = true := by decide +kernel

theorem increasing6 : increasing 0 s76.keys = true := by decide +kernel

theorem length6 : s76.keys.length = 44 := by decide +kernel

/-- The last level of the enumerator is the tree `s76`. -/
theorem level6 : ∀ x, x ∈ level 7 2 1 squareDirs 6 ↔ x ∈ regions s76 := by
  have s := fun {k tA tB} hk hvA hvB hA hB =>
    level_step (m := 7) (sa := 2) (sb := 1) (dirs := squareDirs) (k := k) (tA := tA) (tB := tB)
      hk dirs_ok hvA hvB hA hB
  exact s (s (s (s (s (s (level_zero regions0) valid0 valid1 grow0 parent0)
    valid1 valid2 grow1 parent1) valid2 valid3 grow2 parent2) valid3 valid4 grow3 parent3)
    valid4 valid5 grow4 parent4) valid5 valid6 grow5 parent5

/-- **The count on the 7-note clock.** Up to translation there are exactly 44 connected
fundamental domains of `L7`: a set of 44 of them such that every connected fundamental domain is
a translate of exactly one. -/
theorem count_seven : ∃ F : Finset (Finset (Fin 2 → ℤ)), F.card = 44 ∧
    (∀ E ∈ F, IsConnectedDomain L7 E) ∧
    ∀ D, IsConnectedDomain L7 D → ∃! E, E ∈ F ∧ ∃ a : Fin 2 → ℤ, D = a +ᵥ E := by
  rw [← length6]
  exact count_of_checks adjDirs_square transInv_grid
    (noteHom_surjective_of (p := 0) (q := 1) (by norm_num)) level6 valid6
    increasing6

end MusicConjectures.SevenNotes
