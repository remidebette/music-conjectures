module

public import Mathlib.Algebra.Group.Prod
public import MusicConjectures.Paths.BackbiteTileGroup
public import MusicConjectures.Paths.BackbiteTileNotes
public import MusicConjectures.Paths.BackbiteTilePairRows

/-!
# Backbites link all rows when both steps change a colour

Take a finite commutative group of notes, coloured with two colours by a homomorphism to `ZMod 2`,
and two steps `a`, `b` that both change the colour and give each note four different neighbours
(`OddSteps`). **Backbites link all rows** (Hamiltonian paths) of the notes with these steps
(`backbiteLinked_of_oddSteps`): this answers Kazazi's question (arXiv:2610.05068) for these graphs,
with the answer yes. The steps need not reach all notes: if they do not, there is no row.

* `TwoOddSteps.oddSteps`: two odd steps on an even number of notes (`BackbiteTwoOdd`) are a case.
* `backbiteLinked_grid`: a grid closed up both ways, with an even number of columns and an even
  number of lines, four or more of each.
* The examples have groups that are not cyclic, one of them with an odd number of lines.

The proof: every row is linked to a settled closed row (`Tiles.exists_settled`), and any two settled
closed rows are linked, as no two notes cut the board of tiles (`Tiles.linked_of_noGap`,
`OddSteps.noGap`). Where no tile can be turned alone, two tiles are turned together
(`BackbiteTilePair`, with the older work that this is close to). See "Grids with one-way streets:
two tiles turned together" in `notes/problems/arxiv-2610.05068.md`.
-/

@[expose] public section

namespace Backbite

open SimpleGraph Tiles

/-- **Backbites link all rows when both steps change a colour**, on a finite commutative group, when
each note has four different neighbours. -/
theorem backbiteLinked_of_oddSteps {A : Type*} [AddCommGroup A] [Finite A] {φ : A →+ ZMod 2}
    {a b : A} (h : OddSteps φ a b) : BackbiteLinked (circulantGraph {a, b}) := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite (OddSteps.EvenNote φ)
  intro l m hl hm
  obtain ⟨M, l', h1, h1'⟩ := exists_settled h.isBoard h.isGrid h.four_lt_card hl
  obtain ⟨N, m', h2, h2'⟩ := exists_settled h.isBoard h.isGrid h.four_lt_card hm
  obtain ⟨S, hS⟩ := h1.exists_sides (h.isBoard.act M)
  exact (h1'.trans (linked_of_noGap h.isBoard OddSteps.edges_le (h.noGap hS) h1 h2)).trans
    (h2'.symm hm)

/-- Two odd steps on an even number of notes both change the colour, which is even or odd. -/
theorem TwoOddSteps.oddSteps {n : ℕ} [NeZero n] {a b : ZMod n} (h : TwoOddSteps n a b) :
    OddSteps (TwoOddSteps.colour h.even).toAddMonoidHom a b where
  col_a := h.colour_odd h.odd_a
  col_b := h.colour_odd h.odd_b
  ne := h.ne
  ne_neg := h.ne_neg
  two_a := h.two_a
  two_b := h.two_b

/-- **Grids closed up both ways** with an even number of columns and an even number of lines, four
or more of each: backbites link all rows. -/
theorem backbiteLinked_grid {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    BackbiteLinked (circulantGraph {((1 : ZMod (2 * p)), (0 : ZMod (2 * q))), (0, 1)}) := by
  have : NeZero (2 * p) := ⟨by omega⟩
  have : NeZero (2 * q) := ⟨by omega⟩
  let c (r : ℕ) : ZMod (2 * r) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 r) (ZMod 2)
  have one : ∀ r, (1 : ZMod (2 * r)) ≠ 0 := fun r e => by
    have := congrArg (c r) e
    rw [map_one, map_zero] at this
    exact one_ne_zero this
  have two : ∀ r, 2 ≤ r → (1 : ZMod (2 * r)) + 1 ≠ 0 := fun r hr e => by
    have h1 : ((2 : ℕ) : ZMod (2 * r)) = 0 := by rw [← e]; norm_num
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).mp h1)
    omega
  refine backbiteLinked_of_oddSteps
    (φ := (c p).toAddMonoidHom.coprod (c q).toAddMonoidHom) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change c p 1 + c q 0 = 1
    rw [map_one, map_zero, add_zero]
  · change c p 0 + c q 1 = 1
    rw [map_one, map_zero, zero_add]
  · exact fun e => one p (congrArg Prod.fst e)
  · exact fun e => one p ((congrArg Prod.fst e).trans neg_zero)
  · exact fun e => two p hp (congrArg Prod.fst e)
  · exact fun e => two q hq (congrArg Prod.snd e)

/-- The smallest of these grids, 4 by 4. -/
example : BackbiteLinked (circulantGraph {((1 : ZMod 4), (0 : ZMod 4)), (0, 1)}) :=
  backbiteLinked_grid (p := 2) (q := 2) le_rfl le_rfl

/-- The colour of a pair of notes: that of the first one. -/
def fstColour {n m : ℕ} (h : 2 ∣ n) : ZMod n × ZMod m →+ ZMod 2 :=
  (ZMod.castHom h (ZMod 2)).toAddMonoidHom.comp (AddMonoidHom.fst _ _)

/-- Eight notes in a group that is not cyclic. -/
example : BackbiteLinked (circulantGraph {((1 : ZMod 4), (0 : ZMod 2)), (1, 1)}) :=
  backbiteLinked_of_oddSteps (φ := fstColour (by decide)) (by constructor <;> decide)

/-- Six columns and three lines, with a step of three columns and a line. -/
example : BackbiteLinked (circulantGraph {((1 : ZMod 6), (0 : ZMod 3)), (3, 1)}) :=
  backbiteLinked_of_oddSteps (φ := fstColour (by decide)) (by constructor <;> decide)

end Backbite
