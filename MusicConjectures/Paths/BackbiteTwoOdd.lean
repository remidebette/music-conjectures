module

public import MusicConjectures.Paths.BackbiteOddSteps

/-!
# Backbites link all rows for two odd steps

`n` notes, an even number, and two odd steps `a`, `b` that give each note four different neighbours
(`TwoOddSteps`). **Backbites link all rows** (Hamiltonian paths) of the notes with these steps
(`backbiteLinked_of_twoOddSteps`): this answers Kazazi's question (arXiv:2610.05068) for these
graphs, with the answer yes. Both steps change the colour of a note, even or odd, so this is a case
of `backbiteLinked_of_oddSteps`.

The steps need not reach all notes: if they do not, there is no row, and nothing to show. The
smallest number of notes with such steps is 8.

A proof for these steps alone is in "All rows are linked, for two odd steps" of
`notes/problems/arxiv-2610.05068.md`, with the older work on Euler tours that it is close to.
-/

@[expose] public section

namespace Backbite

open SimpleGraph

/-- An even number `n` of notes and two odd steps `a`, `b`, with four different neighbours at each
note: `a`, `-a`, `b`, `-b` are different. -/
structure TwoOddSteps (n : ℕ) (a b : ZMod n) : Prop where
  even : Even n
  odd_a : Odd a.val
  odd_b : Odd b.val
  ne : a ≠ b
  ne_neg : a ≠ -b
  two_a : a + a ≠ 0
  two_b : b + b ≠ 0

variable {n : ℕ} {a b : ZMod n}

/-- The colour of a note: `0` for the even ones. -/
def TwoOddSteps.colour (h : Even n) : ZMod n →+* ZMod 2 := ZMod.castHom h.two_dvd (ZMod 2)

theorem TwoOddSteps.colour_odd [NeZero n] (h : TwoOddSteps n a b) {x : ZMod n}
    (hx : Odd x.val) : colour h.even x = 1 := by
  rw [← ZMod.natCast_zmod_val x, map_natCast]
  exact (ZMod.natCast_eq_one_iff_odd).mpr hx

/-- Two odd steps on an even number of notes both change the colour, which is even or odd. -/
theorem TwoOddSteps.oddSteps [NeZero n] (h : TwoOddSteps n a b) :
    OddSteps (TwoOddSteps.colour h.even).toAddMonoidHom a b where
  col_a := h.colour_odd h.odd_a
  col_b := h.colour_odd h.odd_b
  ne := h.ne
  ne_neg := h.ne_neg
  two_a := h.two_a
  two_b := h.two_b

/-- **Backbites link all rows for two odd steps** `a`, `b` on an even number of notes, when each
note has four different neighbours. -/
theorem backbiteLinked_of_twoOddSteps [NeZero n] (h : TwoOddSteps n a b) :
    BackbiteLinked (circulantGraph {a, b}) :=
  backbiteLinked_of_oddSteps h.oddSteps

/-- The smallest case: 8 notes, steps 1 and 3. -/
example : BackbiteLinked (circulantGraph {(1 : ZMod 8), 3}) :=
  backbiteLinked_of_twoOddSteps (by constructor <;> decide)

/-- A larger case: 34 notes, steps 3 and 5. -/
example : BackbiteLinked (circulantGraph {(3 : ZMod 34), 5}) :=
  backbiteLinked_of_twoOddSteps (by constructor <;> decide)

end Backbite
