module

public import KnownResults.Combinatorics.Graph.CirculantDistance
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.ZMod.Basic

/-!
# How far apart two notes are in the note graphs of twelve notes

A note graph on a note clock of twelve notes joins two notes when they differ by one of a few
intervals, up or down (a circulant graph, `SimpleGraph.circulantGraph`). The distance between two
notes is the least number of such intervals that leads from one to the other, and by
`SimpleGraph.edist_circulantGraph_le_iff` it is the least number of steps adding up to their
difference. The diameter (`SimpleGraph.ediam`) is the largest distance.

* `ediam_tonnetzNotes`: in the Tonnetz's note graph (minor thirds, major thirds and fifths, the
  edges of the triangles of the Tonnetz), any two notes are at most two steps apart, and some, a
  half step apart, are exactly two (a major third up, a minor third down).
* `ediam_thirdsNotes`: with only minor and major thirds, the diameter is three: a whole step
  takes three thirds (two minor thirds up and a major third down) and no fewer.
-/

@[expose] public section

namespace NoteDistances

open SimpleGraph

/-- The steps of the Tonnetz's note graph: minor third, major third, fifth. -/
def tonnetzSteps : Finset (ZMod 12) := {3, 4, 7}

/-- The steps of the note graph by thirds. -/
def thirdsSteps : Finset (ZMod 12) := {3, 4}

/-- The note graph of the Tonnetz on twelve notes. -/
abbrev tonnetzNotes : SimpleGraph (ZMod 12) := circulantGraph (tonnetzSteps : Set (ZMod 12))

/-- The note graph by minor and major thirds on twelve notes. -/
abbrev thirdsNotes : SimpleGraph (ZMod 12) := circulantGraph (thirdsSteps : Set (ZMod 12))

/-- For each interval, a shortest list of Tonnetz steps reaching it. -/
def tonnetzPath (d : ZMod 12) : List (ZMod 12) :=
  [[], [4, 9], [7, 7], [3], [4], [5], [3, 3], [7], [8], [9], [3, 7], [4, 7]].getD d.val []

/-- For each interval, a shortest list of steps by thirds reaching it. -/
def thirdsPath (d : ZMod 12) : List (ZMod 12) :=
  [[], [4, 9], [3, 3, 8], [3], [4], [9, 8], [3, 3], [3, 4], [8], [9], [9, 9, 4], [3, 8]].getD d.val []

/-- A graph with all distances at most `k` and one pair at distance more than `k - 1` has
diameter `k`. -/
theorem ediam_eq_of {V : Type*} {H : SimpleGraph V} {k : ℕ} (hle : ∀ x y, H.edist x y ≤ k)
    {u v : V} (hgt : (k - 1 : ℕ) < H.edist u v) (hk : 0 < k) : H.ediam = k := by
  refine le_antisymm (ediam_le_iff.2 hle) ?_
  have h := lt_of_lt_of_le hgt edist_le_ediam
  have : ((k - 1 : ℕ) : ℕ∞) + 1 = k := by
    rw [← ENat.natCast_one, ← ENat.natCast_add, Nat.sub_add_cancel hk]
  rw [← this]
  exact Order.add_one_le_of_lt h

theorem edist_tonnetzNotes_le_two (x y : ZMod 12) : tonnetzNotes.edist x y ≤ 2 := by
  have key : ∀ d : ZMod 12, (tonnetzPath d).length ≤ 2 ∧
      (∀ a ∈ tonnetzPath d, a ≠ 0 ∧ (a ∈ tonnetzSteps ∨ -a ∈ tonnetzSteps)) ∧
      (tonnetzPath d).sum = d := by decide
  obtain ⟨h1, h2, h3⟩ := key (y - x)
  exact edist_circulantGraph_le_iff.2 ⟨_, h1, fun a ha => by
    simpa [IsCirculantStep] using h2 a ha, by rw [h3, add_sub_cancel]⟩

/-- **The Tonnetz's note graph has diameter two.** -/
theorem ediam_tonnetzNotes : tonnetzNotes.ediam = 2 := by
  refine ediam_eq_of edist_tonnetzNotes_le_two (u := 0) (v := 1) ?_ (by decide)
  rw [show ((2 - 1 : ℕ) : ℕ∞) = 1 by rfl, lt_iff_not_ge, edist_le_one_iff_adj_or_eq]
  decide

theorem edist_thirdsNotes_le_three (x y : ZMod 12) : thirdsNotes.edist x y ≤ 3 := by
  have key : ∀ d : ZMod 12, (thirdsPath d).length ≤ 3 ∧
      (∀ a ∈ thirdsPath d, a ≠ 0 ∧ (a ∈ thirdsSteps ∨ -a ∈ thirdsSteps)) ∧
      (thirdsPath d).sum = d := by decide
  obtain ⟨h1, h2, h3⟩ := key (y - x)
  exact edist_circulantGraph_le_iff.2 ⟨_, h1, fun a ha => by
    simpa [IsCirculantStep] using h2 a ha, by rw [h3, add_sub_cancel]⟩

/-- **The note graph by thirds has diameter three**: a whole step takes three thirds. -/
theorem ediam_thirdsNotes : thirdsNotes.ediam = 3 := by
  refine ediam_eq_of edist_thirdsNotes_le_three (u := 0) (v := 2) ?_ (by decide)
  rw [show ((3 - 1 : ℕ) : ℕ∞) = 2 by rfl, two_lt_edist_iff]
  refine ⟨by decide, by decide, ?_⟩
  ext w
  simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
  revert w
  decide

end NoteDistances
