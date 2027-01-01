module

public import MusicConjectures.Paths.BackbiteTilePairRows

/-!
# Backbites link all rows on a board of tiles

Take a graph whose edges are the edges of a **board**: a family of cycles of four notes, the tiles,
such that each note is in exactly two of them and two notes next to each other on a tile lie together
in no other tile (`IsBoard`, `IsGrid`). If no two notes cut the board (`NoGap`), **backbites link all
rows** (Hamiltonian paths) of the graph (`backbiteLinked_of_noGap`). No group and no colouring is
needed: this answers Kazazi's question (arXiv:2610.05068) for these graphs, with the answer yes.

Such a board is what one gets from a graph `H` with four edges at each vertex, put in a cyclic order
there: the notes are the edges of `H`, and the tile of a vertex is its four edges in this order. When
`H` is drawn in the plane, with the order of the drawing, this is the medial graph of `H`. That no
two notes cut the board says that `H` stays connected when two edges are taken out.

The case of a group is `backbiteLinked_of_oddSteps` (`BackbiteOddSteps`). The example here is the
**cuboctahedron**, with its six squares as tiles; `H` is the octahedron.
-/

@[expose] public section

namespace Backbite.Tiles

open SimpleGraph

variable {V T : Type*} {C : T → Bool → Bool → V} {G : SimpleGraph V}

/-- The edges of the tiles, turned or not, are edges of the graph. -/
theorem IsGrid.edges_le (hG : IsGrid C G) (M : T → Bool) : edges (act M C) ≤ G := by
  rintro v w ⟨-, t, m, k, rfl, rfl⟩
  rw [hG]
  cases hM : M t <;> simp only [act, hM, Bool.cond_true, Bool.cond_false]
  · exact ⟨t, _, _, m, k, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨t, _, _, k, m, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩

/-- A board has more than four notes: another tile at a corner of `t` has a neighbouring corner that
is not in `t`. -/
theorem IsBoard.four_lt_card [Fintype V] (hB : IsBoard C) (t : T) : 4 < Fintype.card V := by
  obtain ⟨u, i, j, hu, e⟩ := hB.exists_other t false false
  have hn : [C t false false, C t false true, C t true false, C t true true, C u (!i) j].Nodup := by
    have h1 : ∀ m k, C t m k ≠ C u (!i) j := fun m k h => hu (hB.once e h.symm)
    have h2 : ∀ {m k m' k'}, C t m k = C t m' k' → m = m' ∧ k = k' := hB.inj
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, h1,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro h <;> simpa using h2 h
  exact hn.length_le_card

/-- **Backbites link all rows on a board of tiles** that no two notes cut. -/
theorem backbiteLinked_of_noGap [Finite V] [Finite T] (hB : IsBoard C) (hG : IsGrid C G)
    (hgap : NoGap C) : BackbiteLinked G := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite T
  intro l m hl hm
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · rw [Subsingleton.elim l m]
    exact .refl
  have h4 := hB.four_lt_card (hB.two v).choose
  obtain ⟨M, l', h1, h1'⟩ := exists_settled hB hG h4 hl
  obtain ⟨N, m', h2, h2'⟩ := exists_settled hB hG h4 hm
  exact (h1'.trans (linked_of_noGap hB hG.edges_le hgap h1 h2)).trans (h2'.symm hm)

/-! ### The cuboctahedron -/

/-- The graph of the edges of the tiles. -/
def gridGraph (C : T → Bool → Bool → V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ t v w, Corner C t x y v w
  symm := ⟨fun _ _ ⟨h, t, _, _, hc⟩ => ⟨h.symm, t, _, _, hc.side⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem IsBoard.isGrid (hB : IsBoard C) : IsGrid C (gridGraph C) := fun _ _ =>
  ⟨fun h => h.2, fun ⟨t, v, w, hc⟩ => ⟨(hc.ne hB).1, t, v, w, hc⟩⟩

/-- The six squares of the cuboctahedron. The vertices of the octahedron are `0, …, 5`, with `t` and
`t + 3` opposite; `(t, false)` is its edge from `t` to `t + 1`, `(t, true)` that from `t` to `t + 2`.
These twelve edges are the corners of the cuboctahedron, and the square `t` has those at `t`. -/
def cuboctahedron (t : Fin 6) (m k : Bool) : Fin 6 × Bool :=
  if k then (if m then (t + 4, true) else (t + 5, false)) else (t, m)

theorem cuboctahedron_isBoard : IsBoard cuboctahedron where
  inj {t m k m' k'} := by revert t m k m' k'; decide
  two v := by
    refine ⟨v.1, v.1 + (if v.2 then 2 else 1), v.2, false, v.2, true, ?_⟩
    revert v; decide
  once {t u m k i j i' j'} := by revert t u m k i j i' j'; decide
  once' {t u m k i j i' j'} := by revert t u m k i j i' j'; decide

/-- At least three edges of the octahedron join a set of its vertices, not empty and not all, to the
others. -/
theorem octahedron_cut : ∀ a b c d e f : Bool, (a || b || c || d || e || f) = true →
    (a && b && c && d && e && f) = false →
    3 ≤ (Finset.univ.filter fun v : Fin 6 × Bool => ![a, b, c, d, e, f] v.1 ≠
      ![a, b, c, d, e, f] (v.1 + (if v.2 then 2 else 1))).card := by decide

theorem cuboctahedron_noGap : NoGap cuboctahedron := by
  classical
  intro Q ⟨t₀, h₀⟩ ⟨t₁, h₁⟩ g g'
  by_contra hc
  let q : Fin 6 → Bool := fun t => decide (Q t)
  have hq : ![q 0, q 1, q 2, q 3, q 4, q 5] = q := by
    funext t; fin_cases t <;> rfl
  have q₀ : q t₀ = true := decide_eq_true h₀
  have q₁ : q t₁ = false := decide_eq_false h₁
  have key := octahedron_cut (q 0) (q 1) (q 2) (q 3) (q 4) (q 5)
    (by revert q₀; fin_cases t₀ <;> intro h <;> simp at h <;> simp [h])
    (by revert q₁; fin_cases t₁ <;> intro h <;> simp at h <;> simp [h])
  rw [hq] at key
  refine absurd (key.trans (Finset.card_le_card (t := {g, g'}) fun v hv => ?_))
    (by have := Finset.card_le_two (a := g) (b := g'); omega)
  rw [Finset.mem_filter] at hv
  have e₁ : ∀ v : Fin 6 × Bool, cuboctahedron v.1 v.2 false = v := by decide
  have e₂ : ∀ v : Fin 6 × Bool,
      cuboctahedron (v.1 + (if v.2 then 2 else 1)) v.2 true = v := by decide
  by_contra hn
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  have hne : ¬(Q v.1 ↔ Q (v.1 + (if v.2 then 2 else 1))) := fun h =>
    hv.2 (decide_eq_decide.mpr h)
  by_cases h : Q v.1
  · exact hc ⟨_, _, _, _, _, _, (e₁ v).trans (e₂ v).symm, h, fun h' => hne ⟨fun _ => h', fun _ => h⟩,
      by rw [e₁]; exact hn.1, by rw [e₁]; exact hn.2⟩
  · exact hc ⟨_, _, _, _, _, _, (e₂ v).trans (e₁ v).symm, by tauto, h,
      by rw [e₂]; exact hn.1, by rw [e₂]; exact hn.2⟩

/-- **Backbites link all rows of the cuboctahedron.** -/
theorem backbiteLinked_cuboctahedron : BackbiteLinked (gridGraph cuboctahedron) :=
  backbiteLinked_of_noGap cuboctahedron_isBoard cuboctahedron_isBoard.isGrid cuboctahedron_noGap

end Backbite.Tiles
