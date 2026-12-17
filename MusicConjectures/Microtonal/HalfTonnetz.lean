module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

/-!
# The half Tonnetz: one torus for all 24 quarter tones, holding the 12-note Tonnetz at double size

A **Tonnetz** lays the notes on a triangular lattice: one step in one direction adds an
interval `u`, one step in a second direction adds `v`, and the small triangles are the chords
`{x, x + u, x + u + v}` and `{x, x + v, x + u + v}`. On 12 notes, with `u` the fifth and `v` the
major third, the triangles are the major and minor triads.

On 24 notes (quarter tones; fifth 14, major third 8, minor third 6, neutral third 7) the major and
minor triads only reach half of the notes each way, and give two separate tori; the neutral triad
`{x, x + 7, x + 14}` is its own mirror and gives a strip (M. J. Catanzaro, "Generalized Tonnetze",
J. Math. Music 5 (2011), 117–139, arXiv:1612.03519: Corollary 15, Theorem 16, Theorem 28).

**The construction here.** Ask for a lattice in which the 12-note Tonnetz appears at double size:
two steps in one direction make a fifth, two steps in another a major third. The steps are
then a half fifth and a half major third.

* `halves` : there are exactly four such pairs, the half fifth being 7 or 19 and the half major
  third 4 or 16; multiplying by 13 exchanges 7 and 19 and fixes the even notes (`mul_thirteen`).
  The pair with the smallest steps is `(7, 4)`: the **neutral third** and the **whole tone**; the
  third direction is their difference 3, the **neutral second** (three quarter tones), half a
  minor third.
* `card_triangles`, `card_edges`, `edge_in_two_triangles`, `reaches_all` : the three directions
  of the lattice are then 4, 3 and their sum 7, and the small triangles are `{x, x + 4, x + 7}` and
  `{x, x + 3, x + 7}` (`triangles 4 3`). The 24
  notes, 72 edges and 48 triangles form one closed surface that reaches every note; 24 − 72 + 48 =
  0 and the lattice gives it an orientation, so it is a torus (it is Catanzaro's `C(3, 4, 17)`).
* `major_corners`, `minor_corners` : every major triad and every minor triad, on an old note or
  a new one, is a triangle of side two, cut in four small triangles; its mid-edge notes are the
  whole tone, the neutral third and the note a neutral second above the major third (below, for
  minor). Both 12-note tori of major and minor triads lie in this one torus.
* `neutral_is_line` : the neutral triad is three notes in a row along the neutral thirds, as the
  augmented triad is on the major-third axis of the 12-note Tonnetz. A major triad and its parallel
  minor are the two double triangles on the same fifth, and the neutral triad is their common side
  with its midpoint: the move from major to minor through the neutral triad (I. Wyschnegradsky,
  *Manual of Quarter-Tone Harmony*, trans. R. Kaplan, Underwolf 2017, §31, p. 13) is a fold
  along that side.
* `neutralScale_is_row`, `fundamentalScale_steps` : the heptatonic neutral scale (Wyschnegradsky,
  §52, p. 22) is seven notes in a row along the neutral thirds, as the diatonic scale is seven fifths in
  a row; in the fundamental scale of Arab theory, steps 4 3 3 4 4 3 3, every step is an edge.

The construction and its statements are computed here; we did not find them in a source.
-/

@[expose] public section

namespace HalfTonnetz

open Finset

/-- The triangle pointing up at `x`. -/
def up {n : ℕ} (u v x : ZMod n) : Finset (ZMod n) := {x, x + u, x + u + v}

/-- The triangle pointing down at `x`. -/
def down {n : ℕ} (u v x : ZMod n) : Finset (ZMod n) := {x, x + v, x + u + v}

/-- The triangles of the Tonnetz with axes `u` and `v`. -/
def triangles {n : ℕ} [NeZero n] (u v : ZMod n) : Finset (Finset (ZMod n)) :=
  univ.image (up u v) ∪ univ.image (down u v)

/-- The edges of the Tonnetz with axes `u` and `v`. -/
def edges {n : ℕ} [NeZero n] (u v : ZMod n) : Finset (Finset (ZMod n)) :=
  univ.image (fun x => {x, x + u}) ∪ univ.image (fun x => {x, x + v}) ∪
    univ.image (fun x => {x, x + u + v})

/-- **The four ways to halve the fifth and the major third on 24 notes.** -/
theorem halves : ∀ h₁ h₂ : ZMod 24,
    (2 * h₁ = 14 ∧ 2 * h₂ = 8) ↔ ((h₁ = 7 ∨ h₁ = 19) ∧ (h₂ = 4 ∨ h₂ = 16)) := by
  decide +kernel

/-- Multiplying by 13 fixes the even notes and moves the odd ones by half an octave. -/
theorem mul_thirteen : ∀ x : ZMod 24, 13 * (2 * x) = 2 * x ∧ 13 * (2 * x + 1) = 2 * x + 1 + 12 := by
  decide +kernel

/-- The half minor third: the neutral second, 3 steps. -/
theorem half_minor_third : (7 : ZMod 24) - 4 = 3 ∧ 2 * (3 : ZMod 24) = 6 := by decide

/-! ### One torus on the 24 notes -/

theorem card_triangles : (triangles (4 : ZMod 24) 3).card = 48 := by decide +kernel

theorem card_edges : (edges (4 : ZMod 24) 3).card = 72 := by decide +kernel

/-- The number of triangles that hold the two notes `x` and `y`. -/
def trianglesOn (x y : ZMod 24) : ℕ :=
  (univ.filter fun z : ZMod 24 => x ∈ up 4 3 z ∧ y ∈ up 4 3 z).card +
    (univ.filter fun z : ZMod 24 => x ∈ down 4 3 z ∧ y ∈ down 4 3 z).card

/-- Every edge, in each of the three directions, lies in exactly two triangles: the surface is
closed. -/
theorem edge_in_two_triangles : ∀ x : ZMod 24,
    trianglesOn x (x + 4) = 2 ∧ trianglesOn x (x + 3) = 2 ∧ trianglesOn x (x + 7) = 2 := by
  decide +kernel

/-- Every note has six different neighbours. -/
theorem card_neighbours :
    ∀ x : ZMod 24, ({x + 7, x + 4, x - 3, x - 7, x - 4, x + 3} : Finset (ZMod 24)).card = 6 := by
  decide +kernel

/-- Every note is reached from 0 along the two axes. -/
theorem reaches_all : ∀ x : ZMod 24, ∃ a b : ZMod 24, x = a * 7 + b * 4 := by
  decide +kernel

/-- With the major and minor thirds as axes of a Tonnetz with fifth 14, only the even notes are
reached from 0. -/
theorem thirds_reach_even : ∀ a b : ZMod 24, ∃ c : ZMod 24, a * 8 + b * 6 = 2 * c := by
  decide +kernel

/-! ### The 12-note Tonnetz at double size -/

/-- The major triad on `x`: corners `x`, `x + 14` (two neutral thirds) and `x + 8` (two whole
tones); its three mid-edge notes `x + 7`, `x + 4`, `x + 11` span a triangle of
the torus, and so do each corner and its two mid-edge notes. -/
theorem major_corners : ∀ x : ZMod 24,
    ({x + 4, x + 7, x + 11} : Finset (ZMod 24)) ∈ triangles 4 3 ∧
      ({x, x + 4, x + 7} : Finset (ZMod 24)) ∈ triangles 4 3 ∧
      ({x + 7, x + 11, x + 14} : Finset (ZMod 24)) ∈ triangles 4 3 ∧
      ({x + 4, x + 8, x + 11} : Finset (ZMod 24)) ∈ triangles 4 3 := by
  decide +kernel

/-- The minor triad on `x`: corners `x`, `x + 14` and `x + 6`; mid-edge notes `x + 7`, `x + 3`,
`x + 10`. -/
theorem minor_corners : ∀ x : ZMod 24,
    ({x + 3, x + 7, x + 10} : Finset (ZMod 24)) ∈ triangles 4 3 ∧
      ({x, x + 3, x + 7} : Finset (ZMod 24)) ∈ triangles 4 3 ∧
      ({x + 7, x + 10, x + 14} : Finset (ZMod 24)) ∈ triangles 4 3 ∧
      ({x + 3, x + 6, x + 10} : Finset (ZMod 24)) ∈ triangles 4 3 := by
  decide +kernel

/-- The neutral triad is three notes in a row along the neutral thirds: no triangle holds it. -/
theorem neutral_is_line : ∀ x : ZMod 24,
    ({x, x + 7, x + 14} : Finset (ZMod 24)) = {x, x + 7, x + 7 + 7} ∧
      ({x, x + 7, x + 14} : Finset (ZMod 24)) ∉ triangles 4 3 := by
  decide +kernel

/-! ### Scales -/

/-- The heptatonic neutral scale is seven notes in a row along the neutral thirds, from two places
before the tonic to four after. -/
theorem neutralScale_is_row :
    ({0, 4, 7, 10, 14, 17, 21} : Finset (ZMod 24)) =
      (Finset.range 7).image (fun k : ℕ => ((k : ZMod 24) - 2) * 7) := by
  decide +kernel

/-- In the fundamental scale of Arab theory, notes 0 4 7 10 14 18 21, each step to the next
degree is a whole tone or a neutral second: an edge of the torus. -/
theorem fundamentalScale_steps :
    ∀ p ∈ ([(0, 4), (4, 7), (7, 10), (10, 14), (14, 18), (18, 21), (21, 0)] :
      List (ZMod 24 × ZMod 24)), p.2 = p.1 + 4 ∨ p.2 = p.1 + 3 := by
  decide +kernel

end HalfTonnetz
