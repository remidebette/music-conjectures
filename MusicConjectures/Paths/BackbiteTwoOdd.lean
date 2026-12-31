module

public import MusicConjectures.Paths.BackbiteTileNotes
public import MusicConjectures.Paths.BackbiteTileWalk

/-!
# Backbites link all rows for two odd steps

`n` notes, an even number, and two odd steps `a`, `b` that give each note four different neighbours
(`TwoOddSteps`). **Backbites link all rows** (Hamiltonian paths) of the notes with these steps
(`backbiteLinked_of_twoOddSteps`): this answers Kazazi's question (arXiv:2610.05068) for these
graphs, with the answer yes.

The steps need not reach all notes: if they do not, there is no row, and nothing to show.

The smallest number of notes with such steps is 8 (`TwoOddSteps.four_lt` excludes 2 and 4; on 6 notes
the odd steps are 1, 3, 5, with `3 + 3 = 0` and `5 = -1`).

The proof has two halves: every row is linked to a settled closed row (`Tiles.exists_settled`), and
any two settled closed rows are linked (`TwoOddSteps.linked_of_isRow`). It is written out in "All rows
are linked, for two odd steps" of `notes/problems/arxiv-2610.05068.md`, with the older work on Euler
tours that the second half is close to (L. Traldi, arXiv:1101.1246, Theorem 7, p. 3, and Definition 10,
p. 4; C. Chun, I. Moffatt, S. D. Noble, R. Rueckriemen, J. Combin. Theory Ser. A 167 (2019), 7-59,
Axiom 2.1, p. 4).
-/

@[expose] public section

namespace Backbite

open SimpleGraph Tiles TwoOddSteps

variable {n : ℕ} {a b : ZMod n}

/-- The steps `a` and `b` are the edges of the tiles. -/
theorem TwoOddSteps.isGrid [NeZero n] (h : TwoOddSteps n a b) :
    IsGrid (tile h.even a b) (circulantGraph {a, b}) := by
  have ca := h.colour_odd h.odd_a
  have cb := h.colour_odd h.odd_b
  have hB := h.isBoard
  -- a step up is an edge of a tile
  have up : ∀ x y, y = x + a ∨ y = x + b → ∃ t v w, Corner (tile h.even a b) t x y v w := by
    intro x y hy
    rcases zero_or_one (colour h.even x) with hx | hx
    · rcases hy with rfl | rfl
      · exact ⟨⟨x, hx⟩, _, _, false, false, by simp [tile], rfl, Or.inl ⟨by simp [tile], rfl⟩⟩
      · exact ⟨⟨x, hx⟩, _, _, false, false, by simp [tile], rfl, Or.inr ⟨by simp [tile], rfl⟩⟩
    · rcases hy with rfl | rfl
      · exact ⟨⟨x - b, by rw [map_sub, cb, hx]; rfl⟩, _, _, false, true, by simp [tile], rfl,
          Or.inl ⟨by simp [tile]; ring, rfl⟩⟩
      · exact ⟨⟨x - a, by rw [map_sub, ca, hx]; rfl⟩, _, _, true, false, by simp [tile], rfl,
          Or.inr ⟨by simp [tile], rfl⟩⟩
  intro x y
  constructor
  · intro hxy
    rw [circulantGraph, fromRel_adj] at hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, sub_eq_iff_eq_add'] at hxy
    rcases hxy.2 with e | e
    · obtain ⟨t, v, w, hc⟩ := up y x e
      exact ⟨t, _, _, hc.side⟩
    · exact up x y e
  · rintro ⟨t, v, w, hc⟩
    have hne := (hc.ne hB).1
    obtain ⟨m, k, rfl, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hc
    · exact h.edges_le (fun _ => false) ⟨hne, t, m, k, by simp [act], by simp [act]⟩
    · exact h.edges_le (fun _ => true) ⟨hne, t, k, m, by simp [act], by simp [act]⟩

theorem TwoOddSteps.four_lt [NeZero n] (h : TwoOddSteps n a b) : 4 < n := by
  have h0 := NeZero.ne n
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  by_contra! hn
  interval_cases n
  · exact h0 rfl
  · exact h6 (Subsingleton.elim _ _)
  · exact h6 ((by decide : ∀ x : ZMod 2, x + x = 0) a)
  · exact absurd h1 (by decide)
  · rw [Nat.odd_iff] at h2 h3
    have odd : ∀ x : ZMod 4, x.val % 2 = 1 → x = 1 ∨ x = 3 := fun x hx => by
      have := x.val_lt
      have e := ZMod.natCast_zmod_val x
      rcases (by omega : x.val = 1 ∨ x.val = 3) with g | g <;> rw [g] at e
      exacts [Or.inl (by simpa using e.symm), Or.inr (by simpa using e.symm)]
    rcases odd a h2 with rfl | rfl <;> rcases odd b h3 with rfl | rfl
    exacts [h4 rfl, h5 (by decide), h5 (by decide), h4 rfl]

/-- **Backbites link all rows for two odd steps** `a`, `b` on an even number of notes, when each
note has four different neighbours. -/
theorem backbiteLinked_of_twoOddSteps [NeZero n] (h : TwoOddSteps n a b) :
    BackbiteLinked (circulantGraph {a, b}) := by
  classical
  intro l m hl hm
  have h4 : 4 < Fintype.card (ZMod n) := by rw [ZMod.card]; exact h.four_lt
  obtain ⟨M, l', h1, h1'⟩ := exists_settled h.isBoard h.isGrid h4 hl
  obtain ⟨N, m', h2, h2'⟩ := exists_settled h.isBoard h.isGrid h4 hm
  exact (h1'.trans (h.linked_of_isRow h1 h2)).trans (h2'.symm hm)

/-- The smallest case: 8 notes, steps 1 and 3. -/
example : BackbiteLinked (circulantGraph {(1 : ZMod 8), 3}) :=
  backbiteLinked_of_twoOddSteps (by constructor <;> decide)

/-- A larger case: 34 notes, steps 3 and 5. -/
example : BackbiteLinked (circulantGraph {(3 : ZMod 34), 5}) :=
  backbiteLinked_of_twoOddSteps (by constructor <;> decide)

end Backbite
