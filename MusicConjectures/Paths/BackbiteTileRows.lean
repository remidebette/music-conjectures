module

public import MusicConjectures.Paths.BackbiteNear
public import MusicConjectures.Paths.BackbiteTileSides

/-!
# Closed rows on a board of tiles

A **board** (`IsBoard`) is a family of tiles, given by their corners `C t m k`, such that every note
is a corner of exactly two tiles, and two corners of a tile that are next to each other lie together
in no other tile. `edges C` is the graph of the edges `C t false k`, `C t true k` of all tiles;
every note has two neighbours in it. A closed row in this graph (`IsRow`) passes each tile by two
opposite sides: it is **settled**.

* `IsRow.exists_cut`: take the two edges of a tile out of a settled closed row; two stretches are
  left. So a settled closed row has the functions `S` of `Sides` (`IsRow.exists_sides`).
* `IsRow.linked_turn`: **a turn of a free tile is a link**: one backbite, between two openings of the
  closed rows.
* `linked_of_isRow`: if on every settled closed row some tile is free, and the tiles hang together by
  alternation, then any two settled closed rows are linked.

This is step 4 of "All closed rows are linked, for two odd steps" in
`notes/problems/arxiv-2610.05068.md`, where the older work is cited.
-/

@[expose] public section

namespace Backbite.Tiles

open List SimpleGraph HamCycles

variable {V T : Type*}

/-- Every note is a corner of exactly two tiles, and neighbouring corners of a tile are together in
this tile only. -/
structure IsBoard (C : T → Bool → Bool → V) : Prop where
  inj {t : T} {m k m' k' : Bool} : C t m k = C t m' k' → m = m' ∧ k = k'
  two (v : V) : ∃ t t' m k m' k', t ≠ t' ∧ C t m k = v ∧ C t' m' k' = v ∧ ∀ u i j, C u i j = v →
    u = t ∧ i = m ∧ j = k ∨ u = t' ∧ i = m' ∧ j = k'
  once {t u : T} {m k i j i' j' : Bool} : C t m k = C u i j → C t (!m) k = C u i' j' → t = u
  once' {t u : T} {m k i j i' j' : Bool} : C t m k = C u i j → C t m (!k) = C u i' j' → t = u

variable {C : T → Bool → Bool → V} {G : SimpleGraph V}

/-- Turning tiles of a board gives a board. -/
theorem IsBoard.act (h : IsBoard C) (M : T → Bool) : IsBoard (act M C) := by
  have flip : ∀ t m k, ∃ i j, Tiles.act M C t m k = C t i j := fun t m k => by
    cases ht : M t
    · exact ⟨m, k, by simp [Tiles.act, ht]⟩
    · exact ⟨k, m, by simp [Tiles.act, ht]⟩
  refine ⟨fun {t m k m' k'} e => ?_, fun v => ?_, fun {t u m k i j i' j'} e e' => ?_,
    fun {t u m k i j i' j'} e e' => ?_⟩
  · cases ht : M t <;> simp only [Tiles.act, ht, Bool.cond_true, Bool.cond_false] at e
    · exact h.inj e
    · exact (h.inj e).symm
  · obtain ⟨t, t', m, k, m', k', hne, e, e', hu⟩ := h.two v
    refine ⟨t, t', bif M t then k else m, bif M t then m else k, bif M t' then k' else m',
      bif M t' then m' else k', hne, ?_, ?_, fun u i j hv => ?_⟩
    · cases ht : M t <;> simpa [Tiles.act, ht] using e
    · cases ht : M t' <;> simpa [Tiles.act, ht] using e'
    · cases ht : M u <;> simp only [Tiles.act, ht, Bool.cond_true, Bool.cond_false] at hv
      · rcases hu _ _ _ hv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [ht]
      · rcases hu _ _ _ hv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [ht]
  · obtain ⟨p, q, hp⟩ := flip u i j
    obtain ⟨p', q', hp'⟩ := flip u i' j'
    rw [hp] at e; rw [hp'] at e'
    cases ht : M t <;> simp only [Tiles.act, ht, Bool.cond_true, Bool.cond_false] at e e'
    · exact h.once e e'
    · exact h.once' e e'
  · obtain ⟨p, q, hp⟩ := flip u i j
    obtain ⟨p', q', hp'⟩ := flip u i' j'
    rw [hp] at e; rw [hp'] at e'
    cases ht : M t <;> simp only [Tiles.act, ht, Bool.cond_true, Bool.cond_false] at e e'
    · exact h.once' e e'
    · exact h.once e e'

/-- On a board, each note is a corner an even number of times. -/
theorem IsBoard.paired [Fintype T] [Fintype V] (h : IsBoard C) : Paired C := by
  classical
  intro P
  have h1 : ∑ x : T × Bool × Bool, P (C x.1 x.2.1 x.2.2) = 0 := by
    rw [← Finset.sum_fiberwise (g := fun x : T × Bool × Bool => C x.1 x.2.1 x.2.2)]
    refine Finset.sum_eq_zero fun v _ => ?_
    obtain ⟨t, t', m, k, m', k', hne, e, e', hu⟩ := h.two v
    have : (Finset.univ.filter fun x : T × Bool × Bool => C x.1 x.2.1 x.2.2 = v) =
        {(t, m, k), (t', m', k')} := by
      ext ⟨u, i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨hu u i j, ?_⟩
      rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      exacts [e, e']
    rw [this, Finset.sum_pair (by simp [hne])]
    simp only [e, e']
    exact add_self _
  rw [← h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

/-- The graph of the edges of the tiles. -/
def edges (C : T → Bool → Bool → V) : SimpleGraph V where
  Adj v w := v ≠ w ∧ ∃ t m k, v = C t m k ∧ w = C t (!m) k
  symm := ⟨fun _ _ ⟨hne, t, m, k, hv, hw⟩ => ⟨hne.symm, t, !m, k, hw, by rw [Bool.not_not, hv]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem IsBoard.adj (h : IsBoard C) (t : T) (m k : Bool) :
    (edges C).Adj (C t m k) (C t (!m) k) :=
  ⟨fun e => by simpa using (h.inj e).1, t, m, k, rfl, rfl⟩

/-- A closed row along the edges of the tiles. -/
def IsRow (C : T → Bool → Bool → V) (l : List V) : Prop :=
  IsHamPath (edges C) l ∧ EndsJoined (edges C) l

theorem reachable_of_isChain {D : SimpleGraph V} : ∀ {l : List V} {a : V}, (a :: l).IsChain D.Adj →
    ∀ v ∈ a :: l, D.Reachable a v
  | [], a, _, v, hv => by rw [mem_singleton.mp hv]
  | b :: l, a, h, v, hv => by
    rcases mem_cons.mp hv with rfl | hv
    · exact Reachable.refl _
    · obtain ⟨h1, h2⟩ := isChain_cons_cons.mp h
      exact h1.reachable.trans (reachable_of_isChain h2 v hv)

/-- Every note of a board has two neighbours. -/
theorem IsBoard.ncard_neighborSet (hB : IsBoard C) (v : V) :
    ((edges C).neighborSet v).ncard = 2 := by
  obtain ⟨t, t', m, k, m', k', hne, e, e', hu⟩ := hB.two v
  refine Set.ncard_eq_two.mpr ⟨C t (!m) k, C t' (!m') k', fun h => hne ?_, ?_⟩
  · exact hB.once (e.trans e'.symm) h
  · ext w
    simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, u, i, j, h1, rfl⟩
      rcases hu u i j h1.symm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      exacts [Or.inl rfl, Or.inr rfl]
    · rintro (rfl | rfl)
      · rw [← e]; exact hB.adj t m k
      · rw [← e']; exact hB.adj t' m' k'

/-- The edges passed by a settled closed row are a loop. -/
theorem IsRow.isLoop (hB : IsBoard C) {l : List V} (hl : IsRow C l) : IsLoop (edges C) := by
  obtain ⟨hl, a, b, ha, hb, hab⟩ := hl
  obtain ⟨l, rfl⟩ := head?_eq_some_iff.mp ha
  have : Nonempty V := ⟨a⟩
  exact ⟨⟨fun v w => (reachable_of_isChain hl.2.2 v (hl.2.1 v)).symm.trans
    (reachable_of_isChain hl.2.2 w (hl.2.1 w))⟩, hB.ncard_neighborSet⟩

theorem linked_rotate {D : SimpleGraph V} {l : List V} (hl : IsHamPath D l) (hj : EndsJoined D l)
    (k : ℕ) : Linked D l (l.rotate k) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hj
  rw [rotate_eq_drop_append_take_mod]
  have e := take_append_drop (k % l.length) l
  conv_lhs => rw [← e]
  exact linked_rot (by rwa [e]) (by rwa [e]) (by rwa [e]) hxy

/-- **The cut.** Take the two edges of the tile `t` out of a settled closed row: it falls in two
stretches `X`, `Y`. The first edge joins the head of `X` and the last note of `Y`, the second one the
last note of `X` and the head of `Y`. -/
theorem IsRow.exists_cut (hB : IsBoard C) {l : List V} (hl : IsRow C l) (t : T) :
    ∃ X Y m m', IsHamPath (edges C) (X ++ Y) ∧ l ~r X ++ Y ∧
      X.head? = some (C t m false) ∧ Y.getLast? = some (C t (!m) false) ∧
      X.getLast? = some (C t m' true) ∧ Y.head? = some (C t (!m') true) := by
  have hD := hl.isLoop hB
  have h3 := hD.three_le hl.1
  -- open the row at the first edge
  obtain ⟨l', m, h1, h2, h4, h5⟩ : ∃ l' m, IsHamPath (edges C) l' ∧ l ~r l' ∧
      l'.head? = some (C t m false) ∧ l'.getLast? = some (C t (!m) false) := by
    obtain ⟨k, hk⟩ := exists_rotate_getLast (hl.1.2.1 (C t true false))
    obtain ⟨r1, r2⟩ := hl.1.rotate hl.2 (by omega) k
    have r3 : l ~r l.rotate k := ⟨k, rfl⟩
    have r4 : 3 ≤ (l.rotate k).length := by rw [length_rotate]; exact h3
    generalize l.rotate k = l₁ at *
    obtain ⟨x, y, hx, hy, hxy⟩ := id r2
    obtain rfl : C t true false = y := by rw [hk] at hy; simpa using hy
    obtain ⟨Z, rfl⟩ := getLast?_eq_some_iff.mp hk
    obtain ⟨p, hp⟩ := exists_last (l := Z) (by rintro rfl; simp at r4)
    have hyp : (edges C).Adj (C t true false) p :=
      ((isChain_append.mp r1.2.2).2.2 p hp _ (by simp)).symm
    obtain ⟨Z, rfl⟩ := getLast?_eq_some_iff.mp hp
    have hZ : Z ≠ [] := by rintro rfl; simp at r4
    have hxp : x ≠ p := by
      rintro rfl
      obtain ⟨z, Z, rfl⟩ := exists_cons_of_ne_nil hZ
      obtain rfl : z = x := by simpa using hx
      simpa using r1.1
    rcases hD.eq_or_eq hxy.symm hyp hxp (hB.adj t true false) with h | h
    · exact ⟨_, false, r1, r3, by rw [hx, ← h]; rfl, by simp⟩
    · refine ⟨[C t true false] ++ (Z ++ [p]), true, ?_⟩
      have := linked_rot (U := Z ++ [p]) (W := [C t true false]) r1 hx hy hxy
      exact ⟨this.isHamPath r1, r3.trans isRotated_append, by simp, by
        rw [getLast?_append]; simp [← h]⟩
  -- the second edge is inside
  have h6 := h1.2.1 (C t false true)
  obtain ⟨A, B, rfl⟩ := append_of_mem h6
  have hA : A ≠ [] := by
    rintro rfl
    have := hB.inj (Option.some.inj h4)
    simp at this
  have hB' : B ≠ [] := by
    rintro rfl
    rw [getLast?_append] at h5
    have := hB.inj (Option.some.inj h5)
    simp at this
  rcases hD.mem_of_interior h1.2.2 h1.1 hA hB' (hB.adj t false true) with h | h
  · refine ⟨A, C t false true :: B, m, true, h1, h2, ?_, ?_, h, rfl⟩
    · rwa [head?_append_of_ne_nil _ hA] at h4
    · rwa [getLast?_append_of_ne_nil _ (by simp)] at h5
  · refine ⟨A ++ [C t false true], B, m, false, by simpa using h1, by simpa using h2, ?_, ?_,
      by simp, h⟩
    · rw [head?_append_of_ne_nil _ hA] at h4 ⊢; exact h4
    · rwa [getLast?_append_of_ne_nil _ (by simp), getLast?_cons, getLast?_eq_getLast_of_ne_nil hB',
        Option.getD_some, ← getLast?_eq_getLast_of_ne_nil hB'] at h5

section Cut

variable {X Y : List V} {t : T} {m m' : Bool}

/-- An edge between the two stretches is one of the two edges taken out. -/
theorem cross_cut (hB : IsBoard C) (hD : IsLoop (edges C)) (h : IsHamPath (edges C) (X ++ Y))
    (hx : X.head? = some (C t m false)) (hy' : Y.getLast? = some (C t (!m) false))
    (hx' : X.getLast? = some (C t m' true)) (hy : Y.head? = some (C t (!m') true)) {a b : V}
    (ha : a ∈ X) (hb : b ∈ Y) (hab : (edges C).Adj a b) :
    a = C t m false ∧ b = C t (!m) false ∨ a = C t m' true ∧ b = C t (!m') true := by
  obtain ⟨hcX, hcY, hc⟩ := isChain_append.mp h.2.2
  have hdis : ∀ v, v ∈ X → v ∈ Y → False := fun v h1 h2 =>
    (nodup_append.mp h.1).2.2 v h1 v h2 rfl
  have hne : C t m false ≠ C t m' true := fun e => by simpa using (hB.inj e).2
  obtain ⟨A, A', rfl⟩ := append_of_mem ha
  rcases eq_or_ne A [] with rfl | hA
  · obtain rfl : a = C t m false := by simpa using hx
    have hA' : A' ≠ [] := by rintro rfl; exact hne (by simpa using hx')
    obtain ⟨c, hc'⟩ := exists_head hA'
    have hac : (edges C).Adj (C t m false) c := (isChain_cons.mp hcX).1 c hc'
    have hcX' : c ∈ [] ++ C t m false :: A' := by simp [mem_of_head? hc']
    rcases hD.eq_or_eq hac (hB.adj t m false)
      (fun e => hdis c hcX' (e ▸ mem_of_getLast? hy')) hab with rfl | rfl
    · exact (hdis _ hcX' hb).elim
    · exact Or.inl ⟨rfl, rfl⟩
  · rcases eq_or_ne A' [] with rfl | hA'
    · obtain rfl : a = C t m' true := by simpa using hx'
      obtain ⟨c, hc'⟩ := exists_last hA
      have hac : (edges C).Adj (C t m' true) c :=
        ((isChain_append.mp hcX).2.2 c hc' _ rfl).symm
      have hcX' : c ∈ A ++ [C t m' true] := by simp [mem_of_getLast? hc']
      rcases hD.eq_or_eq hac (hB.adj t m' true)
        (fun e => hdis c hcX' (e ▸ mem_of_head? hy)) hab with rfl | rfl
      · exact (hdis _ hcX' hb).elim
      · exact Or.inr ⟨rfl, rfl⟩
    · refine (hdis b ?_ hb).elim
      rcases hD.mem_of_interior hcX (nodup_append.mp h.1).1 hA hA' hab with h | h
      · simp [mem_of_getLast? h]
      · simp [mem_of_head? h]

/-- Another tile has both notes of an edge in the same stretch. -/
theorem mem_cut (hB : IsBoard C) (hD : IsLoop (edges C)) (h : IsHamPath (edges C) (X ++ Y))
    (hx : X.head? = some (C t m false)) (hy' : Y.getLast? = some (C t (!m) false))
    (hx' : X.getLast? = some (C t m' true)) (hy : Y.head? = some (C t (!m') true)) {u : T}
    (hu : u ≠ t) (i k : Bool) (hi : C u i k ∈ X) : C u (!i) k ∈ X := by
  by_contra hn
  have hb : C u (!i) k ∈ Y := (mem_append.mp (h.2.1 _)).resolve_left hn
  rcases cross_cut hB hD h hx hy' hx' hy hi hb (hB.adj u i k) with ⟨e, e'⟩ | ⟨e, e'⟩
  · exact hu (hB.once e e')
  · exact hu (hB.once e e')

end Cut

/-- **A settled closed row has the functions `S`** which tell the two arcs of each tile. -/
theorem IsRow.exists_sides [DecidableEq T] (hB : IsBoard C) {l : List V} (hl : IsRow C l) :
    ∃ S, Sides C S := by
  classical
  have hD := hl.isLoop hB
  choose X Y m m' h1 _ h3 h4 h5 h6 using hl.exists_cut hB
  refine ⟨fun t v => if v ∈ X t then 1 else 0, fun P hP v w => ?_, fun t u k => ?_⟩
  · obtain ⟨a⟩ := hD.connected.nonempty
    have key : ∀ v, v ∈ {v | P v = P a} := hD.mem_of_closed (u := a) rfl fun v hv w hvw => by
      obtain ⟨-, t, m, k, rfl, rfl⟩ := hvw
      refine Eq.trans ?_ hv
      cases m
      · exact (hP t k).symm
      · exact hP t k
    exact (key v).trans (key w).symm
  · have hdis : ∀ v, v ∈ X t → v ∈ Y t → False := fun v h h' =>
      (nodup_append.mp (h1 t).1).2.2 v h v h' rfl
    by_cases hu : u = t
    · subst hu
      have a1 := mem_of_head? (h3 u)
      have a2 : C u (!m u) false ∉ X u := fun h => hdis _ h (mem_of_getLast? (h4 u))
      have a3 := mem_of_getLast? (h5 u)
      have a4 : C u (!m' u) true ∉ X u := fun h => hdis _ h (mem_of_head? (h6 u))
      cases k
      · cases hm : m u <;> simp only [hm, Bool.not_true, Bool.not_false] at a1 a2 <;> simp [a1, a2]
      · cases hm : m' u <;> simp only [hm, Bool.not_true, Bool.not_false] at a3 a4 <;>
          simp [a3, a4]
    · have := mem_cut hB hD (h1 t) (h3 t) (h4 t) (h5 t) (h6 t) hu
      have e : C u false k ∈ X t ↔ C u true k ∈ X t := ⟨this false k, this true k⟩
      by_cases h : C u true k ∈ X t <;> simp [e, h, hu, add_self]

private theorem apart {q : Bool → Bool → Prop} {m m' : Bool} (h1 : q m false) (h2 : ¬q (!m) false)
    (h3 : q m' true) (h4 : ¬q (!m') true) (i k : Bool) (h : q i k) (h' : q (!i) k) : False := by
  cases i <;> cases k <;> cases m <;> cases m' <;> simp_all

/-- A tile is free exactly when its two edges are passed the same way. -/
theorem alt_cut [DecidableEq T] (hB : IsBoard C) (hD : IsLoop (edges C)) {S : T → V → ZMod 2}
    (hS : Sides C S) {X Y : List V} {t : T} {m m' : Bool} (h1 : IsHamPath (edges C) (X ++ Y))
    (h3 : X.head? = some (C t m false)) (h4 : Y.getLast? = some (C t (!m) false))
    (h5 : X.getLast? = some (C t m' true)) (h6 : Y.head? = some (C t (!m') true)) :
    alt C S t t = 1 ↔ m' = !m := by
  classical
  have hdis : ∀ v, v ∈ X → v ∈ Y → False := fun v h h' => (nodup_append.mp h1.1).2.2 v h v h' rfl
  have b1 := mem_of_head? h3
  have b2 := mem_of_getLast? h5
  have b3 : C t (!m) false ∉ X := fun h => hdis _ h (mem_of_getLast? h4)
  have b4 : C t (!m') true ∉ X := fun h => hdis _ h (mem_of_head? h6)
  have tX := apart (q := fun i k => C t i k ∈ X) b1 b3 b2 b4
  have key := hS.one (fun v => S t v + if v ∈ X then 1 else 0) fun u k => by
    refine eq_of_add ?_
    have h7 := hS.side t u k
    by_cases hu : u = t
    · subst hu
      rw [ite_eq_left rfl] at h7
      have a1 := tX false k
      have a2 : C u false k ∈ X ∨ C u true k ∈ X := by
        cases k <;> cases m <;> cases m' <;> simp [b1, b2]
      by_cases e1 : C u false k ∈ X <;> by_cases e2 : C u true k ∈ X
      · exact (a1 e1 e2).elim
      · simp only [e1, e2, ite_true, ite_false]; grind
      · simp only [e1, e2, ite_true, ite_false]; grind
      · exact (a2.elim e1 e2).elim
    · rw [ite_eq_right hu] at h7
      have e := mem_cut hB hD h1 h3 h4 h5 h6 hu
      have e : C u false k ∈ X ↔ C u true k ∈ X := ⟨e false k, e true k⟩
      simp only [e]
      by_cases h : C u true k ∈ X <;> simp only [h, ite_true, ite_false] <;> grind
  have h8 : S t (C t m false) + S t (C t m true) = alt C S t t := by
    cases m
    · rfl
    · exact hS.alt_true t t
  have h9 := key (C t m false) (C t m true)
  simp only [b1, ite_true] at h9
  by_cases hmm : m' = m
  · subst hmm
    simp only [b2, ite_true] at h9
    have : alt C S t t = 0 := by grind
    simp [this]
  · obtain rfl : m' = !m := by cases m <;> cases m' <;> simp_all
    rw [Bool.not_not] at b4
    simp only [b4, ite_false] at h9
    simp only [iff_true]
    grind

/-- **A turn of a free tile is a link**: one backbite, between two openings of the closed rows. -/
theorem IsRow.linked_turn [DecidableEq T] (hB : IsBoard C) {S : T → V → ZMod 2} (hS : Sides C S)
    {t : T} (ht : alt C S t t = 1) (hG : edges C ≤ G) (hG' : edges (act (single t) C) ≤ G)
    {l : List V} (hl : IsRow C l) :
    ∃ l', IsRow (act (single t) C) l' ∧ Linked G l l' := by
  have hD := hl.isLoop hB
  have hB' := hB.act (single t)
  obtain ⟨X, Y, m, m', h1, h2, h3, h4, h5, h6⟩ := hl.exists_cut hB t
  obtain ⟨hcX, hcY, hc⟩ := isChain_append.mp h1.2.2
  have hdis : ∀ v, v ∈ X → v ∈ Y → False := fun v h h' => (nodup_append.mp h1.1).2.2 v h v h' rfl
  -- both stretches keep their edges
  have keep : ∀ Z : List V, (∀ i k, C t i k ∈ Z → C t (!i) k ∈ Z → False) →
      Z.IsChain (edges C).Adj → Z.IsChain (edges (act (single t) C)).Adj := by
    intro Z hZ hch
    refine isChain_iff_forall_rel_of_append_cons_cons.mpr fun a b l₁ l₂ e => ?_
    obtain ⟨hne, u, i, k, rfl, rfl⟩ := isChain_iff_forall_rel_of_append_cons_cons.mp hch e
    have hu : u ≠ t := by
      rintro rfl
      exact hZ i k (by simp [e]) (by simp [e])
    refine ⟨hne, u, i, k, ?_, ?_⟩ <;> rw [act_single_of_ne hu]
  have tX := apart (q := fun i k => C t i k ∈ X) (mem_of_head? h3)
    (fun h => hdis _ h (mem_of_getLast? h4)) (mem_of_getLast? h5)
    fun h => hdis _ h (mem_of_head? h6)
  have tY := apart (q := fun i k => C t i k ∈ Y) (m := !m) (m' := !m') (mem_of_getLast? h4)
    (fun h => hdis _ (mem_of_head? h3) (by simpa using h)) (mem_of_head? h6)
    fun h => hdis _ (mem_of_getLast? h5) (by simpa using h)
  obtain rfl := (alt_cut hB hD hS h1 h3 h4 h5 h6).mp ht
  rw [Bool.not_not] at h6
  have hadj : (edges (act (single t) C)).Adj (C t m false) (C t m true) := by
    simpa only [act_single_self, Bool.not_false] using hB'.adj t false m
  have hadj' : (edges (act (single t) C)).Adj (C t (!m) true) (C t (!m) false) := by
    simpa only [act_single_self, Bool.not_true] using hB'.adj t true (!m)
  refine ⟨X.reverse ++ Y, ⟨⟨?_, ?_, ?_⟩, C t (!m) true, C t (!m) false, ?_, ?_, hadj'⟩, ?_⟩
  · exact ((reverse_perm X).append_right Y).nodup_iff.mpr h1.1
  · intro v; simpa using h1.2.1 v
  · refine isChain_append.mpr ⟨isChain_reverse.mpr ((keep X tX hcX).imp fun _ _ h => h.symm),
      keep Y tY hcY, fun a ha b hb => ?_⟩
    rw [getLast?_reverse, h3] at ha
    rw [h6] at hb
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj hb
    exact hadj
  · rw [head?_append, head?_reverse, h5]; rfl
  · rw [getLast?_append, h4]; rfl
  · have h9 : Linked G l (X ++ Y) := by
      obtain ⟨k, hk⟩ := h2
      have := (linked_rotate hl.1 hl.2 k).map (f := id) fun _ _ h => hG h
      rw [List.map_id, List.map_id, hk] at this
      exact this
    exact h9.trans (linked_front h3 h6 (hG' hadj))

/-- Two settled closed rows along the same edges are linked. -/
theorem IsRow.linked (hB : IsBoard C) (hG : edges C ≤ G) {l m : List V} (hl : IsRow C l)
    (hm : IsRow C m) : Linked G l m :=
  (hl.isLoop hB).linked_of_isHamPath hG hl.1 hm.1

/-- Turns at free tiles, one after the other, are links. -/
theorem IsRow.linked_turns [DecidableEq T] {C' : T → Bool → Bool → V} (hB : IsBoard C)
    (hG : ∀ M, edges (act M C) ≤ G) (h : Relation.ReflTransGen Turn C C') {l : List V}
    (hl : IsRow C l) : (∃ M, C' = act M C) ∧ ∃ l', IsRow C' l' ∧ Linked G l l' := by
  induction h with
  | refl => exact ⟨⟨_, (act_none C).symm⟩, l, hl, .refl⟩
  | tail _ hs ih =>
    obtain ⟨⟨M, rfl⟩, l₁, h1, h2⟩ := ih
    obtain ⟨S, t, hS, ht, rfl⟩ := hs
    obtain ⟨l₂, h3, h4⟩ := h1.linked_turn (hB.act M) hS ht (hG M) (by rw [act_act]; exact hG _)
    exact ⟨⟨_, act_act _ _ _⟩, l₂, h3, h2.trans h4⟩

theorem exists_lev {A : T → T → ZMod 2} {e f r : T}
    (h : Relation.ReflTransGen (fun x y => A x y = 1) e r) : ∃ k, Lev A e f k r := by
  induction h with
  | refl => exact ⟨0, Or.inl rfl⟩
  | tail _ h ih => exact ⟨ih.choose + 1, _, ih.choose_spec, h⟩

/-- **Any two settled closed rows are linked**, if on every settled closed row some tile is free and
the tiles hang together by alternation. Turn a free tile in which the rows differ; if there is none,
two such tiles alternate, and the round turns both. -/
theorem linked_of_isRow [Fintype T] [Fintype V] [DecidableEq T] (hB : IsBoard C)
    (hG : ∀ M, edges (act M C) ≤ G)
    (free : ∀ M l S, IsRow (act M C) l → Sides (act M C) S → ∃ r, alt (act M C) S r r = 1)
    (hang : ∀ M l S, IsRow (act M C) l → Sides (act M C) S → ∀ t u,
      Relation.ReflTransGen (fun x y => alt (act M C) S x y = 1) t u)
    {M N : T → Bool} {l m : List V} (hl : IsRow (act M C) l) (hm : IsRow (act N C) m) :
    Linked G l m := by
  induction hd : (Finset.univ.filter fun t => M t ≠ N t).card using Nat.strong_induction_on
    generalizing M l with
  | _ d ih =>
  by_cases h0 : M = N
  · subst h0; exact hl.linked (hB.act M) (hG M) hm
  obtain ⟨S, hS⟩ := hl.exists_sides (hB.act M)
  obtain ⟨S', hS'⟩ := hm.exists_sides (hB.act N)
  have back : act (fun t => N t ^^ M t) (act M C) = act N C := by
    rw [act_act]; congr 1; funext t; cases M t <;> cases N t <;> rfl
  -- a set of tiles, turned by turns at free tiles, in which the rows differ
  suffices key : ∃ K : T → Bool, Relation.ReflTransGen Turn (act M C) (act K (act M C)) ∧
      (∀ t, K t = true → M t ≠ N t) ∧ ∃ t, K t = true by
    obtain ⟨K, h1, h2, t, ht⟩ := key
    obtain ⟨-, l', h3, h4⟩ := hl.linked_turns (hB.act M) (G := G)
      (fun K => by rw [act_act]; exact hG _) h1
    rw [act_act] at h3
    refine h4.trans (ih _ ?_ h3 rfl)
    rw [← hd]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun u hu => ?_) |>.mpr ⟨t, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      cases hK : K u
      · simpa [hK] using hu
      · exact h2 u hK
    · simpa using h2 t ht
    · have := h2 t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ht, not_not]
      cases h5 : M t <;> cases h6 : N t <;> simp_all
  have diff : ∀ {t}, (N t ^^ M t) = true ↔ M t ≠ N t := fun {t} => by
    cases M t <;> cases N t <;> simp
  by_cases hf : ∃ t, M t ≠ N t ∧ alt (act M C) S t t = 1
  · obtain ⟨t, h1, h2⟩ := hf
    refine ⟨single t, .single ⟨S, t, hS, h2, rfl⟩, fun u hu => ?_, t, by simp⟩
    obtain rfl : u = t := by simpa using hu
    exact h1
  have hf0 : ∀ t, M t ≠ N t → alt (act M C) S t t = 0 := fun t h =>
    (zero_or_one _).resolve_right fun h' => hf ⟨t, h, h'⟩
  obtain ⟨e, he⟩ := Function.ne_iff.mp h0
  obtain ⟨f, hf1, hef⟩ := hS.exists_alt (M := fun t => N t ^^ M t) (by rw [back]; exact hS'.one)
    (diff.mpr he)
  obtain ⟨r, hr⟩ := free M l S hl hS
  obtain ⟨k, hk⟩ := exists_lev (f := f) (hang M l S hl hS e r)
  refine ⟨_, hS.round k (hB.act M).paired (hf0 e he) (hf0 f (diff.mp hf1)) hef ⟨r, hk, hr⟩, ?_, ?_⟩
  · intro t ht
    by_cases h1 : t = e
    · exact h1 ▸ he
    · have h2 : t = f := by simpa [h1] using ht
      exact h2 ▸ diff.mp hf1
  · refine ⟨e, ?_⟩
    have : e ≠ f := by rintro rfl; rw [hf0 e he] at hef; exact zero_ne_one hef
    simp [this]

end Backbite.Tiles
