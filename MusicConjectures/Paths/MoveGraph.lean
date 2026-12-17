module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic.Ring.RingNF

/-!
# The graph of a set of moves between major and minor triads

On the note clock `ZMod n` (a note clock: the `n` notes of an equal division of the octave,
numbered round a circle), the major triad on `r` is `(r, false)` and the minor triad on `r` is
`(r, true)`. A move `x` joins the major triad on `r` to the minor triad on `r + x`; a set `S` of
moves gives a graph (`FairMoves.graph`: on 12 notes, P, L, R are the moves `{0, 4, 9}`). The
transpositions and inversions (`FairClock.act`) are symmetries of every such graph
(`FairMoves.act_adj`), and over all `2 n` of them an edge of a move is met twice as often as a list
has edges of that move (`FairMoves.card_mem_map`).

`FairClock.lean` (three moves, `triad c = graph (image c)`, `FairClock.triad_eq`) and
`FairMoves.lean` (any set of moves) both use these facts; they were proved in each before.

Ours (no source).
-/

@[expose] public section

namespace FairClock

variable {n : ℕ}

/-- The transpositions `(a, false)` and inversions `(a, true)`. -/
def act (g : ZMod n × Bool) (x : ZMod n × Bool) : ZMod n × Bool :=
  if g.2 then (g.1 - x.1, !x.2) else (x.1 + g.1, x.2)

theorem act_injective (g : ZMod n × Bool) : Function.Injective (act g) := by
  intro x y h
  rcases g with ⟨a, _ | _⟩ <;> simp only [act, Bool.false_eq_true, ite_false, ite_true,
    Prod.mk.injEq] at h
  · exact Prod.ext (by simpa using h.1) h.2
  · exact Prod.ext (by simpa using h.1) (by simpa using h.2)

theorem sym2_map_act_injective (g : ZMod n × Bool) : Function.Injective (Sym2.map (act g)) :=
  Sym2.map.injective (act_injective g)

end FairClock

namespace FairMoves

section Graph

variable {n : ℕ} [NeZero n] (S : Finset (ZMod n))

/-- Major triad on `r` (`(r, false)`) to minor triad on `r + x` (`(r + x, true)`), `x ∈ S`. -/
def rel (u v : ZMod n × Bool) : Prop := u.2 = false ∧ v.2 = true ∧ v.1 - u.1 ∈ S

/-- The graph of the moves `S` on the major and minor triads of the note clock `ZMod n`. -/
def graph : SimpleGraph (ZMod n × Bool) := SimpleGraph.fromRel (rel S)

/-- The edge of move `x` at the major triad on `r`. -/
def edge (x r : ZMod n) : Sym2 (ZMod n × Bool) := s((r, false), (r + x, true))

omit [NeZero n] in
theorem adj_edge {x r : ZMod n} (hx : x ∈ S) {u v : ZMod n × Bool} (h : s(u, v) = edge x r) :
    (graph S).Adj u v := by
  rw [← SimpleGraph.mem_edgeSet, h, edge, SimpleGraph.mem_edgeSet, graph,
    SimpleGraph.fromRel_adj]
  exact ⟨by simp, Or.inl ⟨rfl, rfl, by simpa using hx⟩⟩

omit [NeZero n] in
theorem edge_inj {x y r r' : ZMod n} (h : edge x r = edge y r') : x = y ∧ r = r' := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [Prod.mk.injEq, and_true] at h1 h2
    subst h1
    exact ⟨add_left_cancel h2, rfl⟩
  · simp at h1

omit [NeZero n] in
theorem edge_of_adj {u v : ZMod n × Bool} (h : (graph S).Adj u v) :
    ∃ x ∈ S, ∃ r, s(u, v) = edge x r := by
  rw [graph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨hu, hv, hx⟩ | ⟨hv, hu, hx⟩
  · refine ⟨_, hx, u.1, ?_⟩
    rw [edge, add_sub_cancel, ← hu, ← hv]
  · refine ⟨_, hx, v.1, ?_⟩
    rw [edge, add_sub_cancel, Sym2.eq_swap, ← hu, ← hv]

omit [NeZero n] in
theorem walk_edges_form {u v : ZMod n × Bool} (p : (graph S).Walk u v) :
    ∀ e ∈ p.edges, ∃ x r, e = edge x r := by
  intro e he
  have := p.edges_subset_edgeSet he
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨z, _, r, h⟩ := edge_of_adj S ((SimpleGraph.mem_edgeSet _).1 this)
    exact ⟨z, r, h⟩

omit [NeZero n] in
theorem act_adj (g : ZMod n × Bool) {u v : ZMod n × Bool} (h : (graph S).Adj u v) :
    (graph S).Adj (FairClock.act g u) (FairClock.act g v) := by
  have key : ∀ u v, rel S u v →
      rel S (FairClock.act g u) (FairClock.act g v) ∨ rel S (FairClock.act g v) (FairClock.act g u) := by
    rintro ⟨r, b⟩ ⟨r', b'⟩ ⟨hb, hb', hx⟩
    simp only at hb hb' hx; subst hb hb'
    rcases g with ⟨a, _ | _⟩
    · left; refine ⟨rfl, rfl, ?_⟩; simpa [FairClock.act] using hx
    · right; refine ⟨rfl, rfl, ?_⟩; simpa [FairClock.act] using hx
  rw [graph, SimpleGraph.fromRel_adj] at h ⊢
  refine ⟨(FairClock.act_injective g).ne h.1, ?_⟩
  rcases h.2 with h | h
  · exact key _ _ h
  · exact (key _ _ h).symm

/-- A transposition or inversion as a graph map. -/
def actHom (g : ZMod n × Bool) : graph S →g graph S where
  toFun := FairClock.act g
  map_rel' h := act_adj S g h

omit [NeZero n] in
theorem act_edge (g : ZMod n × Bool) (x r : ZMod n) :
    Sym2.map (FairClock.act g) (edge x r) = edge x (if g.2 then g.1 - r - x else r + g.1) := by
  rcases g with ⟨a, _ | _⟩
  · simp [edge, FairClock.act]; ring
  · simp [edge, FairClock.act, Sym2.eq_swap]; ring

/-- Exactly two symmetries take an edge to another edge of the same move. -/
theorem card_act_edge (x y r r' : ZMod n) :
    (Finset.univ.filter fun g => Sym2.map (FairClock.act g) (edge y r') = edge x r).card =
      if y = x then 2 else 0 := by
  simp only [act_edge]
  split_ifs with hxy
  · subst hxy
    have : (Finset.univ.filter fun g : ZMod n × Bool =>
        edge y (if g.2 then g.1 - r' - y else r' + g.1) = edge y r) =
        {(r - r', false), (r + r' + y, true)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro h
        have := (edge_inj h).2
        cases b
        · left; simp at this; exact ⟨by rw [← this]; ring, rfl⟩
        · right; simp at this; exact ⟨by rw [← this]; ring, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · simp
        · simp; ring_nf
    rw [this, Finset.card_pair]
    simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro g _ h
    exact hxy (edge_inj h).1

/-- The number of edges of move `x` in a list of edges. -/
def countMove (x : ZMod n) (l : List (Sym2 (ZMod n × Bool))) : ℕ :=
  l.countP fun e => ∃ r, e = edge x r

/-- **Averaging**: over the `2n` transpositions and inversions, an edge of move `x` is met twice
as often as the list has edges of move `x`. -/
theorem card_mem_map (x r : ZMod n) :
    ∀ L : List (Sym2 (ZMod n × Bool)), L.Nodup → (∀ e ∈ L, ∃ y r', e = edge y r') →
      (Finset.univ.filter fun g => edge x r ∈ L.map (Sym2.map (FairClock.act g))).card =
        2 * countMove x L
  | [], _, _ => by simp [countMove]
  | e' :: L, hnd, hL => by
    obtain ⟨y, r', rfl⟩ := hL _ List.mem_cons_self
    have ih := card_mem_map x r L (List.nodup_cons.1 hnd).2
      (fun e he => hL e (List.mem_cons_of_mem _ he))
    have hsplit : (Finset.univ.filter fun g =>
        edge x r ∈ (edge y r' :: L).map (Sym2.map (FairClock.act g))) =
        (Finset.univ.filter fun g => Sym2.map (FairClock.act g) (edge y r') = edge x r) ∪
        (Finset.univ.filter fun g => edge x r ∈ L.map (Sym2.map (FairClock.act g))) := by
      ext g; simp only [List.map_cons, List.mem_cons, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_union, eq_comm]
    have hdisj : Disjoint
        (Finset.univ.filter fun g => Sym2.map (FairClock.act g) (edge y r') = edge x r)
        (Finset.univ.filter fun g => edge x r ∈ L.map (Sym2.map (FairClock.act g))) := by
      rw [Finset.disjoint_filter]
      intro g _ h1 h2
      obtain ⟨e'', he'', h3⟩ := List.mem_map.1 h2
      have := FairClock.sym2_map_act_injective g (h3.trans h1.symm)
      subst this
      exact (List.nodup_cons.1 hnd).1 he''
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, card_act_edge]
    have hcl : (∃ r'', edge y r' = edge x r'') ↔ y = x :=
      ⟨fun ⟨_, h⟩ => (edge_inj h).1, fun h => ⟨r', h ▸ rfl⟩⟩
    have hcm : countMove x (edge y r' :: L) = countMove x L + if y = x then 1 else 0 := by
      simp only [countMove, List.countP_cons, hcl, decide_eq_true_eq]
    rw [hcm]
    split_ifs <;> omega

end Graph

end FairMoves
