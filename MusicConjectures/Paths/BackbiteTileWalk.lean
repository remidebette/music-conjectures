module

public import MusicConjectures.Paths.BackbiteTileRows

/-!
# Every row is linked to a settled closed row

A board of tiles (`IsBoard`) and the graph of all edges of its tiles. A closed row is **settled**
when it takes two opposite edges in every tile. Here every row, closed or not, is linked by
backbites to a settled closed one (`exists_settled`).

The proof is a walk. Its states are a row with its front `f`, and possibly a pending edge `f z` to
the last note or to a note `z` that has both its edges in one tile. Count the corners of tiles at
which none or both of the two edges of the tile are taken by the row or pending (`count`).

* No edge is pending: the front has no edge in one of its two tiles. Either a backbite settles this
  tile, or an edge of the tile becomes pending.
* An edge `f z` is pending, and `z` is not the last note: one or two backbites settle the tile where
  `z` has two edges, or one backbite does and an edge becomes pending.
* An edge `f z` is pending, and `z` is the last note: the row is closed. If a note has two edges in
  one tile, open the row at one of them, which settles this tile; if not, the row is settled.

The count falls each time (`count_lt`), so the walk ends, at a settled closed row.

This is step 1 of "All closed rows are linked, for two odd steps" in
`notes/problems/arxiv-2610.05068.md`, from any row in place of a closed one.
-/

@[expose] public section

namespace Backbite.Tiles

open List SimpleGraph

variable {V T : Type*}

/-! ### The steps of a row -/

/-- The edges between consecutive notes of a row. -/
def steps : List V → Set (Sym2 V)
  | [] => ∅
  | [_] => ∅
  | a :: b :: l => insert s(a, b) (steps (b :: l))

theorem mem_steps_append {e : Sym2 V} {a b : V} {Y : List V} : ∀ {X : List V},
    e ∈ steps (X ++ a :: b :: Y) ↔ e ∈ steps (X ++ [a]) ∨ e = s(a, b) ∨ e ∈ steps (b :: Y)
  | [] => by simp [steps]
  | [x] => by simp [steps]
  | x :: x' :: X => by
    have := mem_steps_append (e := e) (a := a) (b := b) (Y := Y) (X := x' :: X)
    simp only [cons_append, steps, Set.mem_insert_iff] at this ⊢
    rw [this, or_assoc]

theorem steps_reverse : ∀ l : List V, steps l.reverse = steps l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    ext e
    have h := steps_reverse (b :: l)
    rw [reverse_cons] at h
    rw [reverse_cons, reverse_cons, append_assoc, singleton_append, mem_steps_append, h]
    simp only [steps, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false]
    rw [Sym2.eq_swap, or_comm]

theorem exists_of_mem_steps {e : Sym2 V} : ∀ {l : List V}, e ∈ steps l →
    ∃ X Y p q, l = X ++ p :: q :: Y ∧ e = s(p, q)
  | [], h => h.elim
  | [_], h => h.elim
  | a :: b :: l, h => by
    rcases h with h | h
    · exact ⟨[], l, a, b, rfl, h⟩
    · obtain ⟨X, Y, p, q, e1, e2⟩ := exists_of_mem_steps h
      exact ⟨a :: X, Y, p, q, by rw [e1, cons_append], e2⟩

theorem mem_of_mem_steps {x y : V} {l : List V} (h : s(x, y) ∈ steps l) : x ∈ l ∧ y ∈ l := by
  obtain ⟨X, Y, p, q, rfl, e⟩ := exists_of_mem_steps h
  rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem mem_steps_mid (X Y : List V) (p q : V) : s(p, q) ∈ steps (X ++ p :: q :: Y) :=
  mem_steps_append.mpr (Or.inr (Or.inl rfl))

theorem isChain_of_steps {R : V → V → Prop} : ∀ {l : List V},
    (∀ p q, s(p, q) ∈ steps l → R p q) → l.IsChain R
  | [], _ => .nil
  | [_], _ => .singleton _
  | _ :: _ :: _, h => isChain_cons_cons.mpr
    ⟨h _ _ (Or.inl rfl), isChain_of_steps fun p q hp => h p q (Or.inr hp)⟩

/-- A step from a note goes to the note after or to the note before. -/
theorem next_or_prev {X Y : List V} {u w : V} (hn : (X ++ u :: Y).Nodup)
    (h : s(u, w) ∈ steps (X ++ u :: Y)) : (∃ Y', Y = w :: Y') ∨ ∃ X', X = X' ++ [w] := by
  obtain ⟨X₁, Y₁, p, q, e, e'⟩ := exists_of_mem_steps h
  have hX : u ∉ X := fun hu => (nodup_append.mp hn).2.2 u hu u (by simp) rfl
  have hY : u ∉ Y := (nodup_cons.mp (nodup_append.mp hn).2.1).1
  rcases Sym2.eq_iff.mp e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨-, -, e⟩ := (append_cons_inj_of_notMem hX hY).mp e
    exact Or.inl ⟨_, e⟩
  · rw [show X₁ ++ w :: u :: Y₁ = (X₁ ++ [w]) ++ u :: Y₁ by simp] at e
    obtain ⟨e, -, -⟩ := (append_cons_inj_of_notMem hX hY).mp e
    exact Or.inr ⟨_, e⟩

/-- A note with steps to two others is between them. -/
theorem exists_between {l : List V} {y u v : V} (hn : l.Nodup) (hu : s(y, u) ∈ steps l)
    (hv : s(y, v) ∈ steps l) (huv : u ≠ v) :
    (∃ X Y, l = X ++ u :: y :: v :: Y) ∨ ∃ X Y, l = X ++ v :: y :: u :: Y := by
  obtain ⟨X, Y, rfl⟩ := append_of_mem (mem_of_mem_steps hu).1
  rcases next_or_prev hn hu with ⟨Y', rfl⟩ | ⟨X', rfl⟩ <;>
    rcases next_or_prev hn hv with ⟨Y'', e⟩ | ⟨X'', e⟩
  · exact absurd (cons.inj e).1 huv
  · exact Or.inr ⟨X'', Y', by simp [e]⟩
  · exact Or.inl ⟨X', Y'', by simp [e]⟩
  · exact absurd (by simpa using congrArg getLast? e) huv

/-! ### Moves -/

variable {G : SimpleGraph V}

/-- A backbite from the front `f` to `y`, just after `p`: the step `p y` goes, `f y` comes, and
`p` is the front. -/
theorem bite {X Y : List V} {p y f : V} (hl : IsHamPath G (X ++ p :: y :: Y))
    (hf : (X ++ p :: y :: Y).head? = some f) (h : G.Adj f y) :
    ∃ l', l' = (X ++ [p]).reverse ++ y :: Y ∧ IsHamPath G l' ∧
      Linked G (X ++ p :: y :: Y) l' ∧ l'.head? = some p ∧
      ∀ e, e ∈ steps l' ↔ (e ∈ steps (X ++ p :: y :: Y) ∧ e ≠ s(p, y)) ∨ e = s(f, y) := by
  have e0 : X ++ p :: y :: Y = (X ++ [p]) ++ y :: Y := by simp
  obtain ⟨Z, hZ⟩ : ∃ Z, X ++ [p] = f :: Z := by
    cases X <;> simp_all
  have hL : Linked G (X ++ p :: y :: Y) ((X ++ [p]).reverse ++ y :: Y) := by
    rw [e0]
    exact linked_front (by rw [hZ]; rfl) rfl h
  refine ⟨_, rfl, Linked.isHamPath hL hl, hL, by simp, fun e => ?_⟩
  have h1 : e ∈ steps ((X ++ [p]).reverse ++ y :: Y) ↔
      e ∈ steps (X ++ [p]) ∨ e = s(f, y) ∨ e ∈ steps (y :: Y) := by
    rw [← steps_reverse (X ++ [p]), hZ, reverse_cons, append_assoc, singleton_append,
      mem_steps_append]
  rw [h1, mem_steps_append]
  have hn := hl.1
  have hp : p ∉ y :: Y := (nodup_cons.mp (nodup_append.mp hn).2.1).1
  have hy : y ∉ X ++ [p] := by
    rw [e0] at hn
    exact fun hy => (nodup_append.mp hn).2.2 y hy y (by simp) rfl
  have n1 : e ∈ steps (X ++ [p]) → e ≠ s(p, y) := by
    rintro he rfl; exact hy (mem_of_mem_steps he).2
  have n2 : e ∈ steps (y :: Y) → e ≠ s(p, y) := by
    rintro he rfl; exact hp (mem_of_mem_steps he).1
  tauto

/-- The edges of a closed row with front `f` and last note `z`. -/
def ring (l : List V) (f z : V) : Set (Sym2 V) := insert s(f, z) (steps l)

/-- A closed row can be opened at any of its edges. -/
theorem exists_open {l : List V} {f z u y : V} (hl : IsHamPath G l) (h2 : 2 < l.length)
    (hf : l.head? = some f) (hz : l.getLast? = some z) (h : G.Adj f z)
    (he : s(u, y) ∈ ring l f z) :
    ∃ l', IsHamPath G l' ∧ Linked G l l' ∧ l'.head? = some u ∧ l'.getLast? = some y ∧
      ∀ e, e ∈ steps l' ↔ e ∈ ring l f z ∧ e ≠ s(u, y) := by
  -- it is enough to open it with the two ends in either order
  suffices H : ∃ l' p q, s(u, y) = s(p, q) ∧ IsHamPath G l' ∧ Linked G l l' ∧
      l'.head? = some p ∧ l'.getLast? = some q ∧
      ∀ e, e ∈ steps l' ↔ e ∈ ring l f z ∧ e ≠ s(u, y) by
    obtain ⟨l', p, q, e, a1, a2, a3, a4, a5⟩ := H
    rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨l', a1, a2, a3, a4, a5⟩
    · exact ⟨l'.reverse, a1.reverse, a2.trans (Linked.reverse l'), by rw [head?_reverse, a4],
        by rw [getLast?_reverse, a3], fun e => by rw [steps_reverse]; exact a5 e⟩
  by_cases hfz : s(u, y) = s(f, z)
  · refine ⟨l, f, z, hfz, hl, Relation.ReflTransGen.refl, hf, hz, fun e => ?_⟩
    have : s(f, z) ∉ steps l := by
      intro hs
      obtain ⟨r, rfl⟩ : ∃ r, l = f :: r := by cases l <;> simp_all
      rcases next_or_prev (X := []) hl.1 hs with ⟨Y, rfl⟩ | ⟨X, e⟩
      · rcases eq_nil_or_concat' Y with rfl | ⟨Y', b, rfl⟩
        · simp at h2
        · have hb : b = z := by simpa [getLast?_cons_cons, getLast?_cons] using hz
          subst hb
          have := (nodup_cons.mp hl.1).2
          simp at this
      · simp at e
    rw [hfz, ring, Set.mem_insert_iff]
    constructor
    · intro h; exact ⟨Or.inr h, by rintro rfl; exact this h⟩
    · rintro ⟨h | h, h'⟩
      exacts [absurd h h', h]
  · obtain ⟨X, Y, p, q, rfl, e⟩ := exists_of_mem_steps (he.resolve_left hfz)
    have e0 : X ++ p :: q :: Y = (X ++ [p]) ++ q :: Y := by simp
    obtain ⟨P, hP⟩ : ∃ P, X ++ [p] = f :: P := by cases X <;> simp_all
    obtain ⟨Q, hQ⟩ : ∃ Q, q :: Y = Q ++ [z] := by
      rcases eq_nil_or_concat' (q :: Y) with h | ⟨Q, b, h⟩
      · simp at h
      · refine ⟨Q, ?_⟩
        rw [e0, h, ← append_assoc, getLast?_concat] at hz
        rw [h, Option.some.inj hz]
    have hL : Linked G (X ++ p :: q :: Y) ((q :: Y) ++ (X ++ [p])) := by
      rw [e0] at hl hf hz ⊢
      exact linked_rot hl hf hz h
    refine ⟨_, q, p, by rw [e, Sym2.eq_swap], Linked.isHamPath hL hl, hL, rfl,
      by rw [← append_assoc, getLast?_concat], fun e' => ?_⟩
    have h1 : e' ∈ steps ((q :: Y) ++ (X ++ [p])) ↔
        e' ∈ steps (q :: Y) ∨ e' = s(f, z) ∨ e' ∈ steps (X ++ [p]) := by
      rw [hQ, hP, append_assoc, singleton_append, mem_steps_append, Sym2.eq_swap]
    rw [h1, ring, Set.mem_insert_iff, mem_steps_append, e]
    have hn := hl.1
    have hp : p ∉ q :: Y := (nodup_cons.mp (nodup_append.mp hn).2.1).1
    have hq : q ∉ X ++ [p] := by
      rw [e0] at hn
      exact fun hy => (nodup_append.mp hn).2.2 q hy q (by simp) rfl
    have n1 : e' ∈ steps (X ++ [p]) → e' ≠ s(p, q) := by
      rintro he rfl; exact hq (mem_of_mem_steps he).2
    have n2 : e' ∈ steps (q :: Y) → e' ≠ s(p, q) := by
      rintro he rfl; exact hp (mem_of_mem_steps he).1
    have n3 : e' = s(f, z) → e' ≠ s(p, q) := by
      rintro rfl h; exact hfz (e.trans h.symm)
    tauto

/-! ### Corners -/

variable {C : T → Bool → Bool → V}

/-- `y` is a corner of the tile `t`, `u` and `v` are next to it and `w` is opposite. -/
def Corner (C : T → Bool → Bool → V) (t : T) (y u v w : V) : Prop :=
  ∃ m k, y = C t m k ∧ w = C t (!m) (!k) ∧
    ((u = C t (!m) k ∧ v = C t m (!k)) ∨ (u = C t m (!k) ∧ v = C t (!m) k))

/-- The graph of all edges of the tiles. -/
def IsGrid (C : T → Bool → Bool → V) (G : SimpleGraph V) : Prop :=
  ∀ x y, G.Adj x y ↔ ∃ t v w, Corner C t x y v w

variable {t : T} {y u v w : V}

theorem Corner.swap (h : Corner C t y u v w) : Corner C t y v u w := by
  obtain ⟨m, k, h1, h2, h⟩ := h
  exact ⟨m, k, h1, h2, h.symm.imp And.symm And.symm⟩

theorem Corner.side (h : Corner C t y u v w) : Corner C t u y w v := by
  obtain ⟨m, k, h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := h
  · exact ⟨!m, k, h3, by rw [Bool.not_not, h4], Or.inl ⟨by rw [Bool.not_not, h1], h2⟩⟩
  · exact ⟨m, !k, h3, by rw [Bool.not_not, h4], Or.inr ⟨by rw [Bool.not_not, h1], h2⟩⟩

theorem Corner.ne (hB : IsBoard C) (h : Corner C t y u v w) :
    y ≠ u ∧ y ≠ v ∧ y ≠ w ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  obtain ⟨m, k, rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> have := hB.inj e <;> simp at this

/-- An edge is in one tile only. -/
theorem Corner.unique (hB : IsBoard C) {t' : T} {v' w' : V} (h : Corner C t y u v w)
    (h' : Corner C t' y u v' w') : t = t' := by
  obtain ⟨m, k, h1, -, h⟩ := h
  obtain ⟨m', k', h1', -, h'⟩ := h'
  have e := h1.symm.trans h1'
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rcases h' with ⟨h', -⟩ | ⟨h', -⟩
  · exact hB.once e (h.symm.trans h')
  · exact hB.once e (h.symm.trans h')
  · exact hB.once' e (h.symm.trans h')
  · exact hB.once' e (h.symm.trans h')

/-- The other tile of a note, with its other neighbours. -/
theorem Corner.other (hB : IsBoard C) (hG : IsGrid C G) (h : Corner C t y u v w) :
    ∃ t' u' v' w', t' ≠ t ∧ Corner C t' y u' v' w' ∧
      ∀ x, G.Adj y x → x = u ∨ x = v ∨ x = u' ∨ x = v' := by
  obtain ⟨t₁, t₂, m₁, k₁, m₂, k₂, hne, e₁, e₂, hu⟩ := hB.two y
  obtain ⟨m, k, h1, h2, h3⟩ := h
  have key : ∀ t' m' k', t' ≠ t → C t' m' k' = y →
      (∀ s i j, C s i j = y → (s = t ∧ i = m ∧ j = k) ∨ (s = t' ∧ i = m' ∧ j = k')) →
      ∃ t' u' v' w', t' ≠ t ∧ Corner C t' y u' v' w' ∧
        ∀ x, G.Adj y x → x = u ∨ x = v ∨ x = u' ∨ x = v' := by
    intro t' m' k' hne e hs
    refine ⟨t', C t' (!m') k', C t' m' (!k'), C t' (!m') (!k'), hne,
      ⟨m', k', e.symm, rfl, Or.inl ⟨rfl, rfl⟩⟩, fun x hx => ?_⟩
    obtain ⟨s, v'', w'', i, j, g1, -, g⟩ := (hG y x).mp hx
    rcases hs s i j g1.symm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rcases g with ⟨g, -⟩ | ⟨g, -⟩ <;> rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp [g, h3, h4]
    · rcases g with ⟨g, -⟩ | ⟨g, -⟩ <;> simp [g]
  rcases hu t m k h1.symm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact key t₂ m₂ k₂ hne.symm e₂ hu
  · exact key t₁ m₁ k₁ hne e₁ fun s i j e => (hu s i j e).symm

/-! ### The count -/

/-- At this corner none or both of the two edges of the tile are in `E`. -/
def Bad (C : T → Bool → Bool → V) (E : Set (Sym2 V)) (x : T × Bool × Bool) : Prop :=
  s(C x.1 x.2.1 x.2.2, C x.1 (!x.2.1) x.2.2) ∈ E ↔ s(C x.1 x.2.1 x.2.2, C x.1 x.2.1 (!x.2.2)) ∈ E

open Classical in
/-- The number of corners at which none or both of the two edges of the tile are in `E`. -/
noncomputable def count [Fintype T] (C : T → Bool → Bool → V) (E : Set (Sym2 V)) : ℕ :=
  (Finset.univ.filter (Bad C E)).card

/-- The count falls if only edges of one tile change, a corner of it becomes good and none becomes
bad. -/
theorem count_lt [Fintype T] (hB : IsBoard C) {E E' : Set (Sym2 V)} (hc : Corner C t y u v w)
    (out : ∀ e, e ≠ s(y, u) → e ≠ s(y, v) → e ≠ s(u, w) → e ≠ s(v, w) → (e ∈ E' ↔ e ∈ E))
    (y1 : s(y, u) ∈ E ↔ s(y, v) ∈ E) (y2 : ¬(s(y, u) ∈ E' ↔ s(y, v) ∈ E'))
    (hu : (s(y, u) ∈ E' ↔ s(u, w) ∈ E') → (s(y, u) ∈ E ↔ s(u, w) ∈ E))
    (hv : (s(y, v) ∈ E' ↔ s(v, w) ∈ E') → (s(y, v) ∈ E ↔ s(v, w) ∈ E))
    (hw : (s(u, w) ∈ E' ↔ s(v, w) ∈ E') → (s(u, w) ∈ E ↔ s(v, w) ∈ E)) :
    count C E' < count C E := by
  classical
  -- an edge of another tile is not one of the four
  have far : ∀ t' x x' p q, t' ≠ t → Corner C t' x x' p q → (s(x, x') ∈ E' ↔ s(x, x') ∈ E) := by
    intro t' x x' p q hne h'
    have h1 : ∀ a b c d, Corner C t a b c d → s(x, x') ≠ s(a, b) := by
      intro a b c d h e
      rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne (h'.unique hB h)
      · exact hne (h'.unique hB h.side)
    exact out _ (h1 _ _ _ _ hc) (h1 _ _ _ _ hc.swap) (h1 _ _ _ _ hc.side.swap)
      (h1 _ _ _ _ hc.swap.side.swap)
  obtain ⟨m, k, h1, h2, h3⟩ := hc
  unfold count
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun e => ?_⟩)
  · obtain ⟨t', i, j⟩ := x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad] at hx ⊢
    by_cases ht : t' = t
    · subst ht
      clear out far
      have hi : m = i ∨ (!m) = i := by cases i <;> cases m <;> simp
      have hj : k = j ∨ (!k) = j := by cases j <;> cases k <;> simp
      rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> subst h1 h2 h3 h4 <;>
        rcases hi with hi | hi <;> rcases hj with hj | hj <;> subst hi hj <;>
        (try simp only [Bool.not_not, Sym2.eq_swap (a := C t' (!m) k) (b := C t' m k),
          Sym2.eq_swap (a := C t' m (!k)) (b := C t' m k),
          Sym2.eq_swap (a := C t' (!m) (!k)) (b := C t' (!m) k),
          Sym2.eq_swap (a := C t' (!m) (!k)) (b := C t' m (!k))] at hx y1 hu hv hw ⊢) <;>
        first
          | exact y1
          | exact y1.symm
          | exact hu hx
          | exact (hu hx.symm).symm
          | exact hv hx
          | exact (hv hx.symm).symm
          | exact hw hx
          | exact (hw hx.symm).symm
    · rwa [far t' _ _ _ _ ht ⟨i, j, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩,
        far t' _ _ _ _ ht ⟨i, j, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩] at hx
  · have h5 : (t, m, k) ∈ Finset.univ.filter (Bad C E) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad]
      rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> subst h1 h2 h3 h4
      exacts [y1, y1.symm]
    rw [← e] at h5
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad] at h5
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> subst h1 h2 h3 h4
    exacts [y2 h5, y2 h5.symm]

/-- The four edges of a tile are different, and an edge at `y` is none of the two edges at `w`. -/
theorem Corner.edges_ne (hB : IsBoard C) (h : Corner C t y u v w) :
    s(y, u) ≠ s(y, v) ∧ s(u, w) ≠ s(v, w) ∧ ∀ x, s(x, y) ≠ s(u, w) ∧ s(x, y) ≠ s(v, w) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.ne hB
  refine ⟨?_, ?_, fun x => ⟨?_, ?_⟩⟩ <;> intro e <;>
    rcases Sym2.eq_iff.mp e with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> grind

/-- The count falls when a tile with two edges at `y` keeps `y v` and `u w` only. -/
theorem count_lt_of_settled [Fintype T] (hB : IsBoard C) {E E' : Set (Sym2 V)}
    (hc : Corner C t y u v w)
    (out : ∀ e, e ≠ s(y, u) → e ≠ s(y, v) → e ≠ s(u, w) → e ≠ s(v, w) → (e ∈ E' ↔ e ∈ E))
    (y1 : s(y, u) ∈ E) (y2 : s(y, v) ∈ E) (h1 : s(y, u) ∉ E') (h2 : s(y, v) ∈ E')
    (h3 : s(u, w) ∈ E') (h4 : s(v, w) ∉ E') : count C E' < count C E :=
  count_lt hB hc out (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)

/-! ### The walk -/

theorem adj_of_steps {l : List V} (hl : IsHamPath G l) {p q : V} (h : s(p, q) ∈ steps l) :
    G.Adj p q := by
  obtain ⟨X, Y, p', q', rfl, e⟩ := exists_of_mem_steps h
  have h1 : G.Adj p' q' := (isChain_append_cons_cons.mp hl.2.2).2.1
  rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h1, h1.symm]

theorem length_eq [Fintype V] {l : List V} (hl : IsHamPath G l) : l.length = Fintype.card V := by
  classical
  rw [← toFinset_card_of_nodup hl.1, Finset.eq_univ_iff_forall.mpr fun v => mem_toFinset.mpr
    (hl.2.1 v), Finset.card_univ]

/-- An edge `f z` is pending: `f` is the front, and `z` is the last note or has both its edges in
one tile. -/
def Pending (C : T → Bool → Bool → V) (G : SimpleGraph V) (l : List V) (f z : V) : Prop :=
  l.head? = some f ∧ G.Adj f z ∧ (l.getLast? = some z ∨ ∃ t u v w, Corner C t z u v w ∧
    s(z, u) ∈ steps l ∧ s(z, v) ∈ steps l ∧ s(f, z) ∉ steps l)

/-- An edge from the front to a note without edges in the tile may become pending. -/
theorem pending_of (hB : IsBoard C) (hG : IsGrid C G) {l : List V} (hl : IsHamPath G l) {f z : V}
    (hf : l.head? = some f) (hc : Corner C t z f v w) (h1 : s(z, f) ∉ steps l)
    (h2 : s(z, v) ∉ steps l) : Pending C G l f z := by
  refine ⟨hf, (hG f z).mpr ⟨_, _, _, hc.side⟩, ?_⟩
  obtain ⟨X, Y, rfl⟩ := append_of_mem (hl.2.1 z)
  rcases Y with _ | ⟨q, Y⟩
  · left; simp
  right
  rcases eq_nil_or_concat' X with rfl | ⟨X, p, rfl⟩
  · exact absurd (by simpa using hf) (hc.ne hB).1
  obtain ⟨t', u', v', w', -, hc', hn⟩ := hc.other hB hG
  have hp : s(z, p) ∈ steps (X ++ [p] ++ z :: q :: Y) := by
    rw [Sym2.eq_swap, append_assoc, singleton_append]; exact mem_steps_mid _ _ _ _
  have hq : s(z, q) ∈ steps (X ++ [p] ++ z :: q :: Y) := mem_steps_mid _ _ _ _
  have hpq : p ≠ q := by
    rintro rfl
    have := hl.1
    simp [nodup_append] at this
  have np := hn p (adj_of_steps hl hp)
  have nq := hn q (adj_of_steps hl hq)
  refine ⟨t', u', v', w', hc', ?_, ?_, by rwa [Sym2.eq_swap]⟩ <;> grind

/-- The front has no edge in one of its two tiles. -/
theorem exists_corner_front (hB : IsBoard C) {l : List V}
    (hl : IsHamPath G l) {f : V} (hf : l.head? = some f) :
    ∃ t u v w, Corner C t f u v w ∧ s(f, u) ∉ steps l ∧ s(f, v) ∉ steps l := by
  obtain ⟨r, rfl⟩ : ∃ r, l = f :: r := by cases l <;> simp_all
  have one : ∀ x x', s(f, x) ∈ steps (f :: r) → s(f, x') ∈ steps (f :: r) → x = x' := by
    intro x x' h h'
    rcases next_or_prev (X := []) hl.1 h with ⟨Y, rfl⟩ | ⟨X, e⟩
    · rcases next_or_prev (X := []) hl.1 h' with ⟨Y', e⟩ | ⟨X, e⟩
      · exact (cons.inj e).1
      · simp at e
    · simp at e
  obtain ⟨t, t', m, k, m', k', hne, e, e', -⟩ := hB.two f
  have hc : Corner C t f (C t (!m) k) (C t m (!k)) (C t (!m) (!k)) :=
    ⟨m, k, e.symm, rfl, Or.inl ⟨rfl, rfl⟩⟩
  have hc' : Corner C t' f (C t' (!m') k') (C t' m' (!k')) (C t' (!m') (!k')) :=
    ⟨m', k', e'.symm, rfl, Or.inl ⟨rfl, rfl⟩⟩
  by_cases h1 : s(f, C t (!m) k) ∈ steps (f :: r)
  · refine ⟨t', _, _, _, hc', fun h => ?_, fun h => ?_⟩
    · have := one _ _ h1 h
      rw [this] at hc
      exact hne (hc.unique hB hc')
    · have := one _ _ h1 h
      rw [this] at hc
      exact hne (hc.unique hB hc'.swap)
  by_cases h2 : s(f, C t m (!k)) ∈ steps (f :: r)
  · refine ⟨t', _, _, _, hc', fun h => ?_, fun h => ?_⟩
    · have := one _ _ h2 h
      rw [this] at hc
      exact hne (hc.swap.unique hB hc')
    · have := one _ _ h2 h
      rw [this] at hc
      exact hne (hc.swap.unique hB hc'.swap)
  exact ⟨t, _, _, _, hc, h1, h2⟩

/-- Linked to a settled closed row. -/
def Settles (C : T → Bool → Bool → V) (G : SimpleGraph V) (l : List V) : Prop :=
  ∃ (M : T → Bool) (m : List V), IsRow (act M C) m ∧ Linked G l m

theorem Settles.of_linked {l l' : List V} (h : Linked G l l') (h' : Settles C G l') :
    Settles C G l := by
  obtain ⟨M, m, h1, h2⟩ := h'
  exact ⟨M, m, h1, h.trans h2⟩

/-- A closed row on which no note has two edges in one tile is settled. -/
theorem settles_of_closed (hB : IsBoard C) (hG : IsGrid C G) {l : List V} (hl : IsHamPath G l)
    (h2 : 2 < l.length) {f z : V} (hf : l.head? = some f) (hz : l.getLast? = some z)
    (h : G.Adj f z) (hc : ∀ t y u v w, Corner C t y u v w →
      ¬(s(y, u) ∈ ring l f z ∧ s(y, v) ∈ ring l f z)) : Settles C G l := by
  classical
  have adj : ∀ p q, s(p, q) ∈ ring l f z → G.Adj p q := by
    rintro p q (e | e)
    · rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h, h.symm]
    · exact adj_of_steps hl e
  -- each note has two edges
  have two : ∀ y, ∃ p q, p ≠ q ∧ s(y, p) ∈ ring l f z ∧ s(y, q) ∈ ring l f z := by
    intro y
    obtain ⟨X, Y, rfl⟩ := append_of_mem (hl.2.1 y)
    have hn := hl.1
    rcases eq_nil_or_concat' X with rfl | ⟨X, p, rfl⟩
    · obtain rfl : y = f := by simpa using hf
      rcases Y with _ | ⟨q, Y⟩
      · simp at h2
      · refine ⟨z, q, ?_, Or.inl rfl, Or.inr (mem_steps_mid [] _ _ _)⟩
        rintro rfl
        rcases eq_nil_or_concat' Y with rfl | ⟨Y, b, rfl⟩
        · simp at h2
        · obtain rfl : b = z := by
            simpa [getLast?_cons_cons, getLast?_cons, getLast?_append] using hz
          simp at hn
    · have hp : s(y, p) ∈ steps (X ++ [p] ++ y :: Y) := by
        rw [Sym2.eq_swap, append_assoc, singleton_append]; exact mem_steps_mid _ _ _ _
      rcases Y with _ | ⟨q, Y⟩
      · obtain rfl : y = z := by simpa using hz
        refine ⟨p, f, ?_, Or.inr hp, Or.inl Sym2.eq_swap⟩
        rintro rfl
        rcases X with _ | ⟨x, X⟩
        · simp at h2
        · obtain rfl : x = p := by simpa using hf
          simp at hn
      · refine ⟨p, q, ?_, Or.inr hp, Or.inr (mem_steps_mid _ _ _ _)⟩
        rintro rfl
        simp [nodup_append] at hn
  -- so it has one in each of its tiles
  have one : ∀ t m k, s(C t m k, C t (!m) k) ∈ ring l f z ↔
      s(C t m k, C t m (!k)) ∉ ring l f z := by
    intro t m k
    have hc₁ : Corner C t (C t m k) (C t (!m) k) (C t m (!k)) (C t (!m) (!k)) :=
      ⟨m, k, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    refine ⟨fun h1 h2 => hc _ _ _ _ _ hc₁ ⟨h1, h2⟩, fun h1 => ?_⟩
    by_contra h2
    obtain ⟨t', u', v', w', -, hc₂, hn⟩ := hc₁.other hB hG
    obtain ⟨p, q, hpq, hp, hq⟩ := two (C t m k)
    have np := hn p (adj _ _ hp)
    have nq := hn q (adj _ _ hq)
    refine hc _ _ _ _ _ hc₂ ?_
    grind
  let M : T → Bool := fun t => decide (s(C t false false, C t false true) ∈ ring l f z)
  have key : ∀ p q, s(p, q) ∈ ring l f z → (edges (act M C)).Adj p q := by
    intro p q hpq
    obtain ⟨t, v, w, m, k, h1, -, h3⟩ := (hG p q).mp (adj p q hpq)
    have a1 := one t false false
    have a2 := one t false true
    have a3 := one t true false
    have a4 := one t true true
    simp only [Bool.not_true, Bool.not_false] at a1 a2 a3 a4
    rw [Sym2.eq_swap (a := C t false true) (b := C t false false)] at a2
    rw [Sym2.eq_swap (a := C t true false) (b := C t false false)] at a3
    rw [Sym2.eq_swap (a := C t true true) (b := C t false true),
      Sym2.eq_swap (a := C t true true) (b := C t true false)] at a4
    refine ⟨(adj p q hpq).ne, ?_⟩
    rcases h3 with ⟨h3, -⟩ | ⟨h3, -⟩
    · have hM : M t = false := by
        refine decide_eq_false ?_
        rw [h1, h3] at hpq
        cases m <;> cases k <;> simp only [Bool.not_true, Bool.not_false] at hpq <;>
          first | tauto | (rw [Sym2.eq_swap] at hpq; tauto)
      exact ⟨t, m, k, by simp [act, hM, h1], by simp [act, hM, h3]⟩
    · have hM : M t = true := by
        refine decide_eq_true (by_contra fun hno => ?_)
        rw [h1, h3] at hpq
        cases m <;> cases k <;> simp only [Bool.not_true, Bool.not_false] at hpq <;>
          first | tauto | (rw [Sym2.eq_swap] at hpq; tauto)
      exact ⟨t, k, m, by simp [act, hM, h1], by simp [act, hM, h3]⟩
  exact ⟨M, l, ⟨⟨hl.1, hl.2.1, isChain_of_steps fun p q hp => key p q (Or.inr hp)⟩,
    f, z, hf, hz, key f z (Or.inl rfl)⟩, Relation.ReflTransGen.refl⟩

section Walk

variable [Fintype T] {N : ℕ}

/-- The walk, no edge pending: a backbite settles a tile with the edges `u w` and `w v`. -/
theorem walk_turn (hB : IsBoard C) (hG : IsGrid C G)
    (ih : ∀ l, IsHamPath G l → count C (steps l) < N → Settles C G l)
    {X Y : List V} (hl : IsHamPath G (X ++ [u] ++ w :: v :: Y))
    (hN : count C (steps (X ++ [u] ++ w :: v :: Y)) = N)
    (hf : (X ++ [u] ++ w :: v :: Y).head? = some y) (hc : Corner C t y u v w)
    (h1 : s(y, u) ∉ steps (X ++ [u] ++ w :: v :: Y))
    (h2 : s(y, v) ∉ steps (X ++ [u] ++ w :: v :: Y)) :
    Settles C G (X ++ [u] ++ w :: v :: Y) := by
  obtain ⟨l', -, a1, a2, -, a3⟩ := bite hl hf ((hG y v).mpr ⟨_, _, _, hc.swap⟩)
  have h3 : s(u, w) ∈ steps (X ++ [u] ++ w :: v :: Y) := by
    rw [append_assoc, singleton_append]; exact mem_steps_mid _ _ _ _
  have h4 : s(v, w) ∈ steps (X ++ [u] ++ w :: v :: Y) := by
    rw [Sym2.eq_swap]; exact mem_steps_mid _ _ _ _
  rw [Sym2.eq_swap (a := w)] at a3
  obtain ⟨n1, n2, n3⟩ := hc.edges_ne hB
  have n4 := (n3 v).2
  rw [Sym2.eq_swap] at n4
  refine Settles.of_linked a2 (ih l' a1 (hN ▸ count_lt hB hc (fun e e1 e2 e3 e4 => ?_) ?_ ?_ ?_ ?_ ?_))
    <;> try simp only [a3]
  all_goals tauto

/-- The walk, no edge pending: the edge `f v` becomes pending. -/
theorem walk_pend (hB : IsBoard C) (hG : IsGrid C G)
    (ih : ∀ l f z, IsHamPath G l → Pending C G l f z → count C (ring l f z) < N → Settles C G l)
    {l : List V} (hl : IsHamPath G l) (hN : count C (steps l) = N) (hf : l.head? = some y)
    (hc : Corner C t y u v w) (h1 : s(y, u) ∉ steps l) (h2 : s(y, v) ∉ steps l)
    (h3 : s(v, w) ∉ steps l) : Settles C G l := by
  obtain ⟨n1, n2, n3⟩ := hc.edges_ne hB
  have n4 := n3 v
  rw [Sym2.eq_swap] at n4
  refine ih l y v hl (pending_of hB hG hl hf hc.swap.side (by rwa [Sym2.eq_swap]) h3)
    (hN ▸ count_lt hB hc (fun e e1 e2 e3 e4 => ?_) ?_ ?_ ?_ ?_ ?_) <;>
    try simp only [ring, Set.mem_insert_iff]
  all_goals grind

/-- The walk, no edge pending. -/
theorem walk_none (hB : IsBoard C) (hG : IsGrid C G)
    (ih : ∀ l, IsHamPath G l → count C (steps l) < N → Settles C G l)
    (ih' : ∀ l f z, IsHamPath G l → Pending C G l f z → count C (ring l f z) < N → Settles C G l)
    {l : List V} (hl : IsHamPath G l) (hN : count C (steps l) = N) (h0 : l ≠ []) :
    Settles C G l := by
  obtain ⟨f, hf⟩ : ∃ f, l.head? = some f := by cases l <;> simp_all
  obtain ⟨t, u, v, w, hc, h1, h2⟩ := exists_corner_front hB hl hf
  by_cases h3 : s(v, w) ∈ steps l
  · by_cases h4 : s(u, w) ∈ steps l
    · rcases exists_between hl.1 (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
        (hc.ne hB).2.2.2.1 with ⟨X, Y, rfl⟩ | ⟨X, Y, rfl⟩
      · have e : X ++ u :: w :: v :: Y = X ++ [u] ++ w :: v :: Y := by simp
        rw [e] at hl hN hf h1 h2 ⊢
        exact walk_turn hB hG ih hl hN hf hc h1 h2
      · have e : X ++ v :: w :: u :: Y = X ++ [v] ++ w :: u :: Y := by simp
        rw [e] at hl hN hf h1 h2 ⊢
        exact walk_turn hB hG ih hl hN hf hc.swap h2 h1
    · exact walk_pend hB hG ih' hl hN hf hc.swap h2 h1 h4
  · exact walk_pend hB hG ih' hl hN hf hc h1 h2 h3

/-- The walk, an edge `f y` pending to a note between `u` and `v`. -/
theorem walk_mid (hB : IsBoard C) (hG : IsGrid C G)
    (ih : ∀ l, IsHamPath G l → count C (steps l) < N → Settles C G l)
    (ih' : ∀ l f z, IsHamPath G l → Pending C G l f z → count C (ring l f z) < N → Settles C G l)
    {X Y : List V} {f : V} (hl : IsHamPath G (X ++ u :: y :: v :: Y))
    (hN : count C (ring (X ++ u :: y :: v :: Y) f y) = N)
    (hf : (X ++ u :: y :: v :: Y).head? = some f) (h : G.Adj f y) (hc : Corner C t y u v w)
    (h0 : s(f, y) ∉ steps (X ++ u :: y :: v :: Y)) : Settles C G (X ++ u :: y :: v :: Y) := by
  obtain ⟨l', e', a1, a2, hu, a3⟩ := bite hl hf h
  have h1 : s(y, u) ∈ steps (X ++ u :: y :: v :: Y) := by
    rw [Sym2.eq_swap]; exact mem_steps_mid _ _ _ _
  have h2 : s(y, v) ∈ steps (X ++ u :: y :: v :: Y) := by
    rw [mem_steps_append]; exact Or.inr (Or.inr (Or.inl rfl))
  rw [Sym2.eq_swap (a := u)] at a3
  obtain ⟨n1, n2, n3⟩ := hc.edges_ne hB
  have n4 := n3 f
  have n5 := n3 u
  have n6 := n3 v
  rw [Sym2.eq_swap] at n5 n6
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hc.ne hB
  -- the row does not go round the tile
  have not4 : ¬(s(u, w) ∈ steps (X ++ u :: y :: v :: Y) ∧
      s(v, w) ∈ steps (X ++ u :: y :: v :: Y)) := by
    rintro ⟨g1, g2⟩
    have hn := hl.1
    rcases next_or_prev hn g1 with ⟨Y', e⟩ | ⟨X', rfl⟩
    · exact m3 (cons.inj e).1
    · rw [show X' ++ [w] ++ u :: y :: v :: Y = (X' ++ [w] ++ [u, y]) ++ v :: Y by simp] at hn g2
      rcases next_or_prev hn g2 with ⟨Y', rfl⟩ | ⟨X'', e⟩
      · simp [nodup_append] at hn
      · have := congrArg getLast? e
        simp at this
        exact m3 this
  refine Settles.of_linked a2 ?_
  by_cases g1 : s(u, w) ∈ steps (X ++ u :: y :: v :: Y)
  · refine ih l' a1 (hN ▸ count_lt_of_settled hB hc (fun e e1 e2 e3 e4 => ?_) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [a3, ring, Set.mem_insert_iff] <;> grind
  have g1' : s(u, w) ∉ steps l' := by rw [a3]; grind
  by_cases g2 : s(v, w) ∈ steps (X ++ u :: y :: v :: Y)
  · -- a second backbite
    have g2' : s(v, w) ∈ steps l' := by rw [a3]; grind
    have e2 : l' = ((X ++ [u]).reverse ++ [y]) ++ v :: Y := by simp [e']
    have hn := a1.1
    rw [e2] at hn g2'
    rcases next_or_prev hn g2' with ⟨Y', rfl⟩ | ⟨X'', e⟩
    · rw [e2] at a1 hu
      obtain ⟨l'', -, b1, b2, -, b3⟩ := bite a1 hu ((hG u w).mpr ⟨_, _, _, hc.side.swap⟩)
      rw [← e2] at b2 b3
      refine Settles.of_linked b2 (ih l'' b1
        (hN ▸ count_lt_of_settled hB hc (fun e e1 e2 e3 e4 => ?_) ?_ ?_ ?_ ?_ ?_ ?_)) <;>
        simp only [b3, a3, ring, Set.mem_insert_iff] <;> grind
    · exact absurd (cons.inj (append_inj' e rfl).2).1 m3
  · have g2' : s(v, w) ∉ steps l' := by rw [a3]; grind
    refine ih' l' u w a1 (pending_of hB hG a1 hu hc.side.swap.side (by rwa [Sym2.eq_swap])
      (by rwa [Sym2.eq_swap]))
      (hN ▸ count_lt_of_settled hB hc (fun e e1 e2 e3 e4 => ?_) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [a3, ring, Set.mem_insert_iff] <;> grind

/-- The walk on a closed row, opened at the edge `y u` of a tile without the edge `v w`. -/
theorem walk_open (hB : IsBoard C) (hG : IsGrid C G)
    (ih : ∀ l, IsHamPath G l → count C (steps l) < N → Settles C G l)
    (ih' : ∀ l f z, IsHamPath G l → Pending C G l f z → count C (ring l f z) < N → Settles C G l)
    {l : List V} {f z : V} (hl : IsHamPath G l) (h2 : 2 < l.length)
    (hN : count C (ring l f z) = N) (hf : l.head? = some f) (hz : l.getLast? = some z)
    (h : G.Adj f z) (hc : Corner C t y u v w) (h3 : s(y, u) ∈ ring l f z)
    (h4 : s(y, v) ∈ ring l f z) (h5 : s(v, w) ∉ ring l f z) : Settles C G l := by
  obtain ⟨l', a1, a2, hu, -, a3⟩ := exists_open hl h2 hf hz h (u := u) (y := y)
    (by rwa [Sym2.eq_swap])
  rw [Sym2.eq_swap (a := u)] at a3
  obtain ⟨n1, n2, n3⟩ := hc.edges_ne hB
  have n5 := n3 u
  have n6 := n3 v
  rw [Sym2.eq_swap] at n5 n6
  refine Settles.of_linked a2 ?_
  by_cases g1 : s(u, w) ∈ ring l f z
  · refine ih l' a1 (hN ▸ count_lt_of_settled hB hc (fun e e1 e2 e3 e4 => ?_) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      try simp only [a3]
    all_goals grind
  · have g1' : s(u, w) ∉ steps l' := by rw [a3]; grind
    have g2' : s(v, w) ∉ steps l' := by rw [a3]; grind
    have a4 : ∀ e, e ∈ ring l' u w ↔ e = s(u, w) ∨ (e ∈ ring l f z ∧ e ≠ s(y, u)) := fun e =>
      Set.mem_insert_iff.trans (or_congr Iff.rfl (a3 e))
    refine ih' l' u w a1 (pending_of hB hG a1 hu hc.side.swap.side (by rwa [Sym2.eq_swap])
      (by rwa [Sym2.eq_swap]))
      (hN ▸ count_lt_of_settled hB hc (fun e e1 e2 e3 e4 => ?_) ?_ ?_ ?_ ?_ ?_ ?_) <;>
      try simp only [a4]
    all_goals grind

omit [Fintype T] in
/-- A closed row on more than four notes does not go round a tile. -/
theorem not_round (hB : IsBoard C) {l : List V} {f z : V} (hl : IsHamPath G l)
    (h4 : 4 < l.length) (hf : l.head? = some f) (hz : l.getLast? = some z) (h : G.Adj f z)
    (hc : Corner C t y u v w) (h1 : s(y, u) ∈ ring l f z) (h2 : s(y, v) ∈ ring l f z)
    (h3 : s(u, w) ∈ ring l f z) : s(v, w) ∉ ring l f z := by
  intro h5
  obtain ⟨l', a1, a2, hu, hy, a3⟩ := exists_open hl (by omega) hf hz h (u := u) (y := y)
    (by rwa [Sym2.eq_swap])
  rw [Sym2.eq_swap (a := u)] at a3
  obtain ⟨n1, n2, n3⟩ := hc.edges_ne hB
  have n5 := n3 u
  have n6 := n3 v
  rw [Sym2.eq_swap] at n5 n6
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hc.ne hB
  have b1 : s(y, v) ∈ steps l' := (a3 _).mpr ⟨h2, n1.symm⟩
  have b2 : s(u, w) ∈ steps l' := (a3 _).mpr ⟨h3, n5.1.symm⟩
  have b3 : s(v, w) ∈ steps l' := (a3 _).mpr ⟨h5, n5.2.symm⟩
  have hlen : l'.length = l.length :=
    ((perm_ext_iff_of_nodup a1.1 hl.1).mpr fun x => by simp [a1.2.1 x, hl.2.1 x]).length_eq
  have hn := a1.1
  obtain ⟨r, rfl⟩ : ∃ r, l' = u :: r := by cases l' <;> simp_all
  rcases next_or_prev (X := []) hn b2 with ⟨r', rfl⟩ | ⟨X, e⟩
  swap
  · simp at e
  rcases eq_nil_or_concat' r' with rfl | ⟨r', b, rfl⟩
  · simp at hlen; omega
  obtain rfl : b = y := by
    simpa [getLast?_cons_cons, getLast?_cons, getLast?_append] using hy
  rw [show u :: w :: (r' ++ [b]) = (u :: w :: r') ++ b :: [] by simp] at hn b1 b3
  rcases next_or_prev hn b1 with ⟨Y, e⟩ | ⟨X, e⟩
  · simp at e
  rw [e, append_assoc, singleton_append] at hn b3
  rcases next_or_prev hn b3 with ⟨Y, e'⟩ | ⟨X', rfl⟩
  · exact m3 (cons.inj e').1
  · rcases X' with _ | ⟨x, X'⟩
    · simp at e
      exact m5 e.1
    · simp only [cons_append, cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      rcases X' with _ | ⟨x', X'⟩
      · simp at e
        subst e
        simp at hlen
        omega
      · simp only [cons_append, cons.injEq] at e
        obtain ⟨rfl, e⟩ := e
        simp [nodup_append] at hn

/-- **Every row is linked to a settled closed row**, on a board with more than four notes. -/
theorem exists_settled [Fintype V] (hB : IsBoard C) (hG : IsGrid C G) (h4 : 4 < Fintype.card V)
    {l : List V} (hl : IsHamPath G l) :
    ∃ (M : T → Bool) (m : List V), IsRow (act M C) m ∧ Linked G l m := by
  have main : ∀ N, (∀ l, IsHamPath G l → count C (steps l) = N → Settles C G l) ∧
      ∀ l f z, IsHamPath G l → Pending C G l f z → count C (ring l f z) = N → Settles C G l := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      have ih1 : ∀ l, IsHamPath G l → count C (steps l) < N → Settles C G l :=
        fun l hl h => (ih _ h).1 l hl rfl
      have ih2 : ∀ l f z, IsHamPath G l → Pending C G l f z → count C (ring l f z) < N →
          Settles C G l := fun l f z hl hp h => (ih _ h).2 l f z hl hp rfl
      refine ⟨fun l hl hN => walk_none hB hG ih1 ih2 hl hN ?_, fun l f z hl hp hN => ?_⟩
      · rintro rfl
        have := length_eq hl
        simp at this
        omega
      · obtain ⟨hf, hfz, hz | ⟨t, u, v, w, hc, h1, h2, h0⟩⟩ := hp
        · have hlen := length_eq hl
          by_cases hs : ∀ t y u v w, Corner C t y u v w →
              ¬(s(y, u) ∈ ring l f z ∧ s(y, v) ∈ ring l f z)
          · exact settles_of_closed hB hG hl (by omega) hf hz hfz hs
          · push Not at hs
            obtain ⟨t, y, u, v, w, hc, h1, h2⟩ := hs
            by_cases h3 : s(v, w) ∈ ring l f z
            · exact walk_open hB hG ih1 ih2 hl (by omega) hN hf hz hfz hc.swap h2 h1
                (not_round hB hl (by omega) hf hz hfz hc.swap h2 h1 h3)
            · exact walk_open hB hG ih1 ih2 hl (by omega) hN hf hz hfz hc h1 h2 h3
        · rcases exists_between hl.1 h1 h2 (hc.ne hB).2.2.2.1 with ⟨X, Y, rfl⟩ | ⟨X, Y, rfl⟩
          · exact walk_mid hB hG ih1 ih2 hl hN hf hfz hc h0
          · exact walk_mid hB hG ih1 ih2 hl hN hf hfz hc.swap h0
  exact (main _).1 l hl rfl

end Walk

end Backbite.Tiles
