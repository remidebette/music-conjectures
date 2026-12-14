module

public import MusicConjectures.Harmony.EndingsByOrder
public import Mathlib.Tactic.Ring

/-!
# Dominant and half-diminished sevenths sharing three notes, on any note clock

Gollin's three-dimensional *Tonnetz* places a dominant seventh chord on each point of a lattice
with axes of a major third, a fifth and a minor seventh (4, 7 and 10 half steps), and a
half-diminished ("Tristan") seventh chord pointing the other way; neighbouring chords share an
edge or a vertex, and on 12 notes one of the flips keeps three common notes: C⁷ and Eø⁷ share
E, G, B♭ (E. Gollin, "Some aspects of three-dimensional *Tonnetze*", *J. Music Theory* 42(2)
(1998) 195–205, pp. 197–200, Fig. 2 and 4; that this is the only one is Remark 3 in S. Cannas,
S. Antonini, L. Pernazza, "On the group of transformations of classical types of seventh
chords", *MCM 2017*, LNCS 10527, pp. 13–25).

On the chain of a generator the reason is visible: a major third and a minor seventh make two
fifths (4 + (−2) = 2 places), so the half-diminished chord on the major third of a dominant
seventh holds its third, fifth and seventh on every clock (`threeCommon`). That it is the only
such neighbour among dominant and half-diminished sevenths holds on 12, 19, 24, 31 and 53 notes
(`threeNeighbours_clocks`).
-/

@[expose] public section

namespace ProgressionClock

variable {n : ℕ}

/-- A dominant seventh chord and a half-diminished seventh chord as places above the root. -/
def dom7Places : List ℤ := [0, 4, 1, -2]
def hdimPlaces : List ℤ := [0, -3, -6, -2]

/-- A chord of the given places on the root `r`, on the clock. -/
def chordOn (g : ZMod n) (r : ZMod n) (ps : List ℤ) : List (ZMod n) := ps.map fun p => r + iv g p

/-- **On every clock**, the half-diminished seventh on the major third of a dominant seventh holds
three of its notes: the third, fifth and seventh of the dominant. -/
theorem threeCommon (g : ZMod n) :
    chordOn g (iv g 4) hdimPlaces = [iv g 4, iv g 1, iv g (-2), iv g 2] := by
  simp only [chordOn, hdimPlaces, List.map_cons, List.map_nil, iv]
  push_cast
  simp only [List.cons.injEq, and_true]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- The dominant and half-diminished sevenths (root as a step of the clock, `true` for dominant)
that share exactly three notes with the dominant seventh on 0. -/
def threeNeighbours [NeZero n] (g : ZMod n) : List (ℕ × Bool) :=
  let c7 := chordOn g 0 dom7Places
  (List.finRange n).flatMap fun x =>
    let r : ZMod n := (x : ℕ)
    [(true, chordOn g r dom7Places), (false, chordOn g r hdimPlaces)].filterMap fun p =>
      if (p.2.filter (· ∈ c7)).length = 3 then some (r.val, p.1) else none

/-- **The three-note neighbour is unique** on 12, 19, 24, 31 and 53 notes: the half-diminished
seventh on the major third. -/
theorem threeNeighbours_clocks :
    threeNeighbours (7 : ZMod 12) = [(4, false)] ∧ threeNeighbours (11 : ZMod 19) = [(6, false)] ∧
      threeNeighbours (14 : ZMod 24) = [(8, false)] ∧
      threeNeighbours (18 : ZMod 31) = [(10, false)] ∧
      threeNeighbours (31 : ZMod 53) = [(18, false)] := by
  decide +kernel

end ProgressionClock
