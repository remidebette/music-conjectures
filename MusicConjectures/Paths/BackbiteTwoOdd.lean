module

public import MusicConjectures.Paths.BackbiteTileNotes

/-!
# Two odd steps: what is left to show

`n` notes and two odd steps `a`, `b` as in `TwoOddSteps`. A row (Hamiltonian path) is closed when
its two ends are joined. The theorem for these steps is cut in two named pieces:

* `SettleStatement`: every closed row is linked to a settled one, a closed row that takes two
  opposite edges in every tile;
* `ClosesStatement`: every row is linked to a closed one.

`linked_of_settle` gives from the first that any two closed rows are linked, and
`backbiteLinked_of_settle_of_closes` gives from both that backbites link all rows.

This is the plan of "All closed rows are linked, for two odd steps" in
`notes/problems/arxiv-2610.05068.md`.
-/

@[expose] public section

namespace Backbite

open SimpleGraph Tiles TwoOddSteps

variable {n : ℕ} {a b : ZMod n}

/-- Every closed row is linked to a settled one. -/
def SettleStatement (n : ℕ) (a b : ZMod n) : Prop :=
  ∀ (h : TwoOddSteps n a b) (l : List (ZMod n)), IsHamPath (circulantGraph {a, b}) l →
    EndsJoined (circulantGraph {a, b}) l →
    ∃ (M : EvenNote h.even → Bool) (m : List (ZMod n)),
      IsRow (act M (tile h.even a b)) m ∧ Linked (circulantGraph {a, b}) l m

/-- Every row is linked to a closed one. -/
def ClosesStatement (n : ℕ) (a b : ZMod n) : Prop :=
  ∀ l : List (ZMod n), IsHamPath (circulantGraph {a, b}) l →
    ∃ m, IsHamPath (circulantGraph {a, b}) m ∧ EndsJoined (circulantGraph {a, b}) m ∧
      Linked (circulantGraph {a, b}) l m

/-- The condition on the steps is met: 8 notes, steps 1 and 3. -/
example : TwoOddSteps 8 1 3 := by constructor <;> decide

/-- If every closed row settles, any two closed rows are linked. -/
theorem linked_of_settle [NeZero n] (h : TwoOddSteps n a b) (hs : SettleStatement n a b)
    {l m : List (ZMod n)} (hl : IsHamPath (circulantGraph {a, b}) l)
    (hl' : EndsJoined (circulantGraph {a, b}) l) (hm : IsHamPath (circulantGraph {a, b}) m)
    (hm' : EndsJoined (circulantGraph {a, b}) m) : Linked (circulantGraph {a, b}) l m := by
  obtain ⟨M, l', hr, h1⟩ := hs h l hl hl'
  obtain ⟨N, m', hr', h2⟩ := hs h m hm hm'
  exact (h1.trans (h.linked_of_isRow hr hr')).trans (h2.symm hm)

/-- If every row closes and every closed row settles, backbites link all rows. -/
theorem backbiteLinked_of_settle_of_closes [NeZero n] (h : TwoOddSteps n a b)
    (hs : SettleStatement n a b) (hc : ClosesStatement n a b) :
    BackbiteLinked (circulantGraph {a, b}) := by
  intro l m hl hm
  obtain ⟨l', h1, h1', h1''⟩ := hc l hl
  obtain ⟨m', h2, h2', h2''⟩ := hc m hm
  exact (h1''.trans (linked_of_settle h hs h1 h1' h2 h2')).trans (h2''.symm hm)

end Backbite
