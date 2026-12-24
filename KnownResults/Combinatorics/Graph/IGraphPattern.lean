module

public import KnownResults.Combinatorics.Graph.IGraphStrip
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Logic.Relation

/-!
# Hamilton cycles of I-graphs from patterns on a small window

Lay the notes `c • a + l • b` of an I-graph on a grid: column `c`, row `l`. A Hamilton cycle is known once we know which
edges of the outer copy (`O c l`: from column `c` to `c + 1`) and of the inner copy (`I c l`: from row `l` to `l + 1`)
it leaves out; the spokes it uses are then forced. A **pattern** gives these on a window of `W` columns and `T` rows,
and says where a line that leaves the window comes back: from the last column of row `l` to the first one of row `τ l`,
from the last row of column `c` to the first one of column `ρ c`.

The proof does not follow the cycle: a set of edges in which every vertex has two neighbours and which is connected is a
Hamilton cycle.

* **`SimpleGraph.GridPattern.Good`**: every vertex has two neighbours, and all are linked.
* **`SimpleGraph.GridPattern.good_of_check`**: the finite check, for the kernel.
* **`SimpleGraph.GridPattern.Good.isHamiltonian`**: a good pattern gives a Hamilton cycle in every I-graph on which the
  window fits.

**Source.** Ours.
-/

@[expose] public section

namespace SimpleGraph

/-! ### Two neighbours each, and connected -/

theorem isHamiltonian_of_isCycles {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V} (hle : H ≤ G)
    (hc : ∀ v, (H.neighborSet v).ncard = 2) {v : V} (hconn : ∀ w, H.Reachable w v) : G.IsHamiltonian := by
  have h1 : H.IsCycles := fun w _ => hc w
  have h2 : (H.neighborSet v).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hc v]; omega)
  obtain ⟨p, hp, hs⟩ := h1.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (c
      := H.connectedComponentMk v) rfl h2
  have h3 : p.IsHamiltonianCycle := by
    rw [Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
    refine ⟨hp, fun w => ?_⟩
    rw [← Walk.mem_verts_toSubgraph, hs]
    exact ConnectedComponent.sound (hconn w)
  refine fun _ => ⟨v, p.mapLe hle, ?_⟩
  exact h3.map (f := Hom.ofLE hle) Function.bijective_id

/-! ### Patterns -/

/-- Left-out edges on a window of `W` columns and `T` rows, with the returns `ρ`, `τ` of the lines and their inverses.
-/
structure GridPattern where
  W : ℕ
  T : ℕ
  ρ : ℕ → ℕ
  ρ' : ℕ → ℕ
  τ : ℕ → ℕ
  τ' : ℕ → ℕ
  O : ℕ → ℕ → Bool
  I : ℕ → ℕ → Bool

namespace GridPattern

variable (P : GridPattern)

/-- Whether the outer edge that arrives at a place from the left is left out. -/
def Ol (c l : ℕ) : Bool := if c = 0 then P.O (P.W - 1) (P.τ' l) else P.O (c - 1) l

/-- Whether the inner edge that arrives at a place from below is left out. -/
def Id (c l : ℕ) : Bool := if l = 0 then P.I (P.ρ' c) (P.T - 1) else P.I c (l - 1)

/-- The next column. -/
def right (c l : ℕ) : ℕ × ℕ := if c + 1 < P.W then (c + 1, l) else (0, P.τ l)

/-- The next row. -/
def up (c l : ℕ) : ℕ × ℕ := if l + 1 < P.T then (c, l + 1) else (P.ρ c, 0)

/-- The edges that are kept. -/
inductive Link : Bool × ℕ × ℕ → Bool × ℕ × ℕ → Prop
  | outer {c l : ℕ} : c < P.W → l < P.T → P.O c l = false → Link (false, c, l) (false, P.right c l)
  | inner {c l : ℕ} : c < P.W → l < P.T → P.I c l = false → Link (true, c, l) (true, P.up c l)
  | spoke {c l : ℕ} : c < P.W → l < P.T → (P.O c l || P.Ol c l) = true → Link (false, c, l) (true, c, l)

/-- Joined by kept edges. -/
abbrev Linked : Bool × ℕ × ℕ → Bool × ℕ × ℕ → Prop := Relation.EqvGen P.Link

/-- Every vertex has two neighbours, and all are linked. -/
structure Good : Prop where
  posW : 0 < P.W
  posT : 0 < P.T
  ρ_lt : ∀ c < P.W, P.ρ c < P.W
  τ_lt : ∀ l < P.T, P.τ l < P.T
  two : ∀ c < P.W, ∀ l < P.T, (P.O c l && P.Ol c l) = false ∧ (P.I c l && P.Id c l) = false ∧
    (P.O c l || P.Ol c l) = (P.I c l || P.Id c l)
  linked : ∀ e, ∀ c < P.W, ∀ l < P.T, P.Linked (e, c, l) (false, 0, 0)

variable {P}

theorem Linked.trans {x y z : Bool × ℕ × ℕ} (h : P.Linked x y) (h' : P.Linked y z) : P.Linked x z :=
  Relation.EqvGen.trans _ _ _ h h'

theorem Linked.symm {x y : Bool × ℕ × ℕ} (h : P.Linked x y) : P.Linked y x := Relation.EqvGen.symm _ _ h

theorem Linked.refl (x : Bool × ℕ × ℕ) : P.Linked x x := Relation.EqvGen.refl _

theorem linked_outer {c l : ℕ} (hc : c + 1 < P.W) (hl : l < P.T) (h : P.O c l = false) :
    P.Linked (false, c, l) (false, c + 1, l) := by
  have := Link.outer (P := P) (by omega : c < P.W) hl h
  rw [right, ite_eq_left hc] at this
  exact .rel _ _ this

theorem linked_inner {c l : ℕ} (hc : c < P.W) (hl : l + 1 < P.T) (h : P.I c l = false) :
    P.Linked (true, c, l) (true, c, l + 1) := by
  have := Link.inner (P := P) hc (by omega : l < P.T) h
  rw [up, ite_eq_left hl] at this
  exact .rel _ _ this

theorem linked_spoke {c l : ℕ} (hc : c < P.W) (hl : l < P.T) (h : (P.O c l || P.Ol c l) = true) :
    P.Linked (false, c, l) (true, c, l) := .rel _ _ (.spoke hc hl h)

/-- A row that comes back to itself and has one edge left out is linked. -/
theorem linked_row {l z : ℕ} (hl : l < P.T) (hτ : P.τ l = l) (h : ∀ c < P.W, P.O c l = true → c = z) {c c' : ℕ}
    (hc : c < P.W) (hc' : c' < P.W) : P.Linked (false, c, l) (false, c', l) := by
  have run : ∀ m c, c + m < P.W → (z < c ∨ c + m ≤ z) → P.Linked (false, c, l) (false, c + m, l) := fun m => by
    induction m with
    | zero => exact fun c _ _ => .refl _
    | succ m ih =>
      intro c h1 h2
      refine (ih c (by omega) (by omega)).trans (linked_outer (by omega) hl ?_)
      by_contra h3
      have := h (c + m) (by omega) (by simpa using h3)
      omega
  have low : ∀ c < P.W, c ≤ z → P.Linked (false, 0, l) (false, c, l) := fun c h1 h2 => by
    simpa using run c 0 (by omega) (.inr (by omega))
  have wrap : z < P.W - 1 → P.Linked (false, P.W - 1, l) (false, 0, l) := fun h1 => by
    have h2 : P.O (P.W - 1) l = false := by
      by_contra h3
      have := h (P.W - 1) (by omega) (by simpa using h3)
      omega
    have := Link.outer (P := P) (by omega : P.W - 1 < P.W) hl h2
    rw [right, ite_eq_right (by omega), hτ] at this
    exact .rel _ _ this
  have all : ∀ c < P.W, P.Linked (false, 0, l) (false, c, l) := fun c h1 => by
    rcases le_or_gt c z with h2 | h2
    · exact low c h1 h2
    · have h3 := run (P.W - 1 - c) c (by omega) (.inl h2)
      rw [show c + (P.W - 1 - c) = P.W - 1 by omega] at h3
      exact ((h3.trans (wrap (by omega)))).symm
  exact (all c hc).symm.trans (all c' hc')

/-! ### The finite check -/

/-- The neighbours of a vertex along kept edges. -/
def nbrs (P : GridPattern) (x : Bool × ℕ × ℕ) : List (Bool × ℕ × ℕ) :=
  bif x.1 then
    (bif P.I x.2.1 x.2.2 then [] else [(true, P.up x.2.1 x.2.2)]) ++
    (bif P.Id x.2.1 x.2.2 then [(false, x.2)] else
      [(true, if x.2.2 = 0 then (P.ρ' x.2.1, P.T - 1) else (x.2.1, x.2.2 - 1))]) ++
    (bif P.I x.2.1 x.2.2 then [(false, x.2)] else [])
  else
    (bif P.O x.2.1 x.2.2 then [] else [(false, P.right x.2.1 x.2.2)]) ++
    (bif P.Ol x.2.1 x.2.2 then [(true, x.2)] else
      [(false, if x.2.1 = 0 then (P.W - 1, P.τ' x.2.2) else (x.2.1 - 1, x.2.2))]) ++
    (bif P.O x.2.1 x.2.2 then [(true, x.2)] else [])

/-- The vertices met from `x`, coming from `y`. -/
def trace (P : GridPattern) : ℕ → Bool × ℕ × ℕ → Bool × ℕ × ℕ → List (Bool × ℕ × ℕ)
  | 0, _, x => [x]
  | m + 1, y, x => x :: trace P m x (((P.nbrs x).filter (· ≠ y)).headD x)

/-- Both vertices at a place are met. -/
def Met (P : GridPattern) (c l : ℕ) : Prop :=
  (false, c, l) ∈ P.trace (2 * (P.W * P.T)) (true, 0, 0) (false, 0, 0) ∧
    (true, c, l) ∈ P.trace (2 * (P.W * P.T)) (true, 0, 0) (false, 0, 0)

instance (P : GridPattern) (c l : ℕ) : Decidable (P.Met c l) := by unfold Met; infer_instance

/-- The conditions the kernel checks. -/
def Check (P : GridPattern) : Prop :=
  0 < P.W ∧ 0 < P.T ∧ (∀ c < P.W, P.ρ c < P.W ∧ P.ρ' c < P.W ∧ P.ρ (P.ρ' c) = c) ∧
  (∀ l < P.T, P.τ l < P.T ∧ P.τ' l < P.T ∧ P.τ (P.τ' l) = l) ∧
  (∀ c < P.W, ∀ l < P.T, (P.O c l && P.Ol c l) = false ∧ (P.I c l && P.Id c l) = false ∧
    (P.O c l || P.Ol c l) = (P.I c l || P.Id c l)) ∧
  ∀ c < P.W, ∀ l < P.T, P.Met c l

instance (P : GridPattern) : Decidable P.Check := by
  unfold Check
  refine @instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_
    (@instDecidableAnd _ _ ?_ ?_)))) <;> infer_instance

theorem good_of_check (h : P.Check) : P.Good := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  -- a neighbour of a place in the window is in the window, and linked
  have key : ∀ x : Bool × ℕ × ℕ, x.2.1 < P.W → x.2.2 < P.T → ∀ y ∈ P.nbrs x,
      (y.2.1 < P.W ∧ y.2.2 < P.T) ∧ P.Linked x y := by
    rintro ⟨e, c, l⟩ (hc : c < P.W) (hl : l < P.T) y hy
    have hrc : (P.right c l).1 < P.W ∧ (P.right c l).2 < P.T := by
      unfold right; split_ifs with h
      · exact ⟨h, hl⟩
      · exact ⟨h1, (h4 l hl).1⟩
    have hup : (P.up c l).1 < P.W ∧ (P.up c l).2 < P.T := by
      unfold up; split_ifs with h
      · exact ⟨hc, h⟩
      · exact ⟨(h3 c hc).1, h2⟩
    cases e
    · simp only [nbrs, Bool.cond_false, List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · cases h : P.O c l <;> simp only [h, Bool.cond_true, Bool.cond_false, List.not_mem_nil, List.mem_singleton] at hy
        subst hy
        exact ⟨hrc, .rel _ _ (.outer hc hl h)⟩
      · cases h : P.Ol c l <;> simp only [h, Bool.cond_true, Bool.cond_false, List.mem_singleton] at hy
        · subst hy
          rcases Nat.eq_zero_or_pos c with rfl | h0
          · rw [ite_eq_left rfl]
            have h7 : P.O (P.W - 1) (P.τ' l) = false := by simpa [Ol] using h
            refine ⟨⟨by change P.W - 1 < P.W; omega, (h4 l hl).2.1⟩, Linked.symm (.rel _ _ ?_)⟩
            have := Link.outer (P := P) (by omega : P.W - 1 < P.W) (h4 l hl).2.1 h7
            rwa [right, ite_eq_right (by omega), (h4 l hl).2.2] at this
          · rw [ite_eq_right h0.ne']
            have h7 : P.O (c - 1) l = false := by simpa [Ol, h0.ne'] using h
            refine ⟨⟨by change c - 1 < P.W; omega, hl⟩, ?_⟩
            have := linked_outer (P := P) (by omega : c - 1 + 1 < P.W) hl h7
            rw [Nat.sub_add_cancel h0] at this
            exact this.symm
        · subst hy
          exact ⟨⟨hc, hl⟩, linked_spoke hc hl (by simp [h])⟩
      · cases h : P.O c l <;> simp only [h, Bool.cond_true, Bool.cond_false, List.not_mem_nil, List.mem_singleton] at hy
        subst hy
        exact ⟨⟨hc, hl⟩, linked_spoke hc hl (by simp [h])⟩
    · have hsp := (h5 c hc l hl).2.2
      simp only [nbrs, Bool.cond_true, List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · cases h : P.I c l <;> simp only [h, Bool.cond_true, Bool.cond_false, List.not_mem_nil, List.mem_singleton] at hy
        subst hy
        exact ⟨hup, .rel _ _ (.inner hc hl h)⟩
      · cases h : P.Id c l <;> simp only [h, Bool.cond_true, Bool.cond_false, List.mem_singleton] at hy
        · subst hy
          rcases Nat.eq_zero_or_pos l with rfl | h0
          · rw [ite_eq_left rfl]
            have h7 : P.I (P.ρ' c) (P.T - 1) = false := by simpa [Id] using h
            refine ⟨⟨(h3 c hc).2.1, by change P.T - 1 < P.T; omega⟩, Linked.symm (.rel _ _ ?_)⟩
            have := Link.inner (P := P) (h3 c hc).2.1 (by omega : P.T - 1 < P.T) h7
            rwa [up, ite_eq_right (by omega), (h3 c hc).2.2] at this
          · rw [ite_eq_right h0.ne']
            have h7 : P.I c (l - 1) = false := by simpa [Id, h0.ne'] using h
            refine ⟨⟨hc, by change l - 1 < P.T; omega⟩, ?_⟩
            have := linked_inner (P := P) hc (by omega : l - 1 + 1 < P.T) h7
            rw [Nat.sub_add_cancel h0] at this
            exact this.symm
        · subst hy
          exact ⟨⟨hc, hl⟩, (linked_spoke hc hl (by rw [hsp, h, Bool.or_true])).symm⟩
      · cases h : P.I c l <;> simp only [h, Bool.cond_true, Bool.cond_false, List.not_mem_nil, List.mem_singleton] at hy
        subst hy
        exact ⟨⟨hc, hl⟩, (linked_spoke hc hl (by rw [hsp, h, Bool.true_or])).symm⟩
  have tr : ∀ m (y x : Bool × ℕ × ℕ), x.2.1 < P.W → x.2.2 < P.T → ∀ z ∈ P.trace m y x, P.Linked x z := fun m => by
    induction m with
    | zero => intro y x _ _ z hz; rw [trace, List.mem_singleton] at hz; subst hz; exact .refl _
    | succ m ih =>
      intro y x hx hx' z hz
      rw [trace, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact .refl _
      cases h : (P.nbrs x).filter (· ≠ y) with
      | nil => rw [h] at hz; exact ih _ _ hx hx' z hz
      | cons w t =>
        rw [h] at hz
        have h7 : w ∈ P.nbrs x := (List.mem_filter.1 (h ▸ List.mem_cons_self)).1
        obtain ⟨⟨h8, h9⟩, h10⟩ := key x hx hx' w h7
        exact h10.trans (ih _ _ h8 h9 z hz)
  exact ⟨h1, h2, fun c hc => (h3 c hc).1, fun l hl => (h4 l hl).1, h5, fun e c hc l hl =>
    (tr _ _ _ (show 0 < P.W from h1) (show 0 < P.T from h2) _ (by
        cases e; exacts [(h6 c hc l hl).1, (h6 c hc l hl).2])).symm⟩

end GridPattern

/-! ### On an I-graph -/

section Lift

variable {n : ℕ} {a b : ZMod n}

/-- The edges kept in an I-graph, when `O x` and `I x` say that the edge from `x` to `x + a`, `x + b` is left out. -/
def keptGraph (a b : ZMod n) (O I : ZMod n → Prop) : SimpleGraph (ZMod n ⊕ ZMod n) where
  Adj
    | .inl x, .inl y => x ≠ y ∧ ((y = x + a ∧ ¬ O x) ∨ (x = y + a ∧ ¬ O y))
    | .inr x, .inr y => x ≠ y ∧ ((y = x + b ∧ ¬ I x) ∨ (x = y + b ∧ ¬ I y))
    | .inl x, .inr y => x = y ∧ (O x ∨ O (x - a))
    | .inr x, .inl y => x = y ∧ (O x ∨ O (x - a))
  symm := ⟨by
    rintro (x | x) (y | y) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · obtain ⟨rfl, h⟩ := h; exact ⟨rfl, h⟩
    · obtain ⟨rfl, h⟩ := h; exact ⟨rfl, h⟩
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (x | x) h <;> exact h.1 rfl⟩

theorem keptGraph_le (O I : ZMod n → Prop) : keptGraph a b O I ≤ bicirculant {a} {0} {b} := by
  rintro (x | x) (y | y) h
  · refine ⟨h.1, h.2.imp (fun h => ?_) fun h => ?_⟩ <;> simp [h.1]
  · obtain ⟨rfl, -⟩ := h; exact sub_self x
  · obtain ⟨rfl, -⟩ := h; exact sub_self x
  · refine ⟨h.1, h.2.imp (fun h => ?_) fun h => ?_⟩ <;> simp [h.1]

theorem ncard_neighborSet_keptGraph {O I : ZMod n → Prop} (ha : a ≠ -a) (hb : b ≠ -b)
    (h : ∀ x, ¬ (O x ∧ O (x - a)) ∧ ¬ (I x ∧ I (x - b)) ∧ (O x ∨ O (x - a) ↔ I x ∨ I (x - b))) (v : ZMod n ⊕ ZMod n) :
    ((keptGraph a b O I).neighborSet v).ncard = 2 := by
  have ha0 : a ≠ 0 := by rintro rfl; exact ha neg_zero.symm
  have hb0 : b ≠ 0 := by rintro rfl; exact hb neg_zero.symm
  have ha2 : ∀ x : ZMod n, x + a ≠ x - a := fun x h => ha (by rw [sub_eq_add_neg] at h; exact add_left_cancel h)
  have hb2 : ∀ x : ZMod n, x + b ≠ x - b := fun x h => hb (by rw [sub_eq_add_neg] at h; exact add_left_cancel h)
  rcases v with x | x
  · obtain ⟨h1, -, -⟩ := h x
    by_cases h3 : O x
    · have h4 : ¬ O (x - a) := fun h => h1 ⟨h3, h⟩
      have : (keptGraph a b O I).neighborSet (.inl x) = {.inl (x - a), .inr x} := by
        ext (y | y)
        · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq, or_false]
          constructor
          · rintro ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
            · exact absurd h3 h
            · rw [h]; abel
          · rintro rfl
            exact ⟨fun h => ha0 (sub_eq_self.1 h.symm), .inr ⟨by abel, h4⟩⟩
        · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq, reduceCtorEq, false_or]
          exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, .inl h3⟩⟩
      rw [this, Set.ncard_pair (by simp)]
    · by_cases h4 : O (x - a)
      · have : (keptGraph a b O I).neighborSet (.inl x) = {.inl (x + a), .inr x} := by
          ext (y | y)
          · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq,
              or_false]
            constructor
            · rintro ⟨-, ⟨h, -⟩ | ⟨h, h5⟩⟩
              · exact h
              · exact absurd (by rwa [show x - a = y by rw [h]; abel] at h4) h5
            · rintro rfl
              exact ⟨by simpa [eq_comm] using ha0, .inl ⟨rfl, h3⟩⟩
          · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq, reduceCtorEq,
              false_or]
            exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, .inr h4⟩⟩
        rw [this, Set.ncard_pair (by simp)]
      · have : (keptGraph a b O I).neighborSet (.inl x) = {.inl (x + a), .inl (x - a)} := by
          ext (y | y)
          · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq]
            constructor
            · rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
              · exact .inl h
              · right; rw [h]; abel
            · rintro (rfl | rfl)
              · exact ⟨by simpa [eq_comm] using ha0, .inl ⟨rfl, h3⟩⟩
              · exact ⟨fun h => ha0 (sub_eq_self.1 h.symm), .inr ⟨by abel, h4⟩⟩
          · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self, iff_false]
            exact fun h => h.2.elim h3 h4
        rw [this, Set.ncard_pair (by simpa using ha2 x)]
  · obtain ⟨-, h1, h2⟩ := h x
    by_cases h3 : I x
    · have h4 : ¬ I (x - b) := fun h => h1 ⟨h3, h⟩
      have : (keptGraph a b O I).neighborSet (.inr x) = {.inr (x - b), .inl x} := by
        ext (y | y)
        · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq, false_or]
          exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, h2.2 (.inl h3)⟩⟩
        · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq, reduceCtorEq, or_false]
          constructor
          · rintro ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
            · exact absurd h3 h
            · rw [h]; abel
          · rintro rfl
            exact ⟨fun h => hb0 (sub_eq_self.1 h.symm), .inr ⟨by abel, h4⟩⟩
      rw [this, Set.ncard_pair (by simp)]
    · by_cases h4 : I (x - b)
      · have : (keptGraph a b O I).neighborSet (.inr x) = {.inr (x + b), .inl x} := by
          ext (y | y)
          · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq,
              false_or]
            exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, h2.2 (.inr h4)⟩⟩
          · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq, reduceCtorEq,
              or_false]
            constructor
            · rintro ⟨-, ⟨h, -⟩ | ⟨h, h5⟩⟩
              · exact h
              · exact absurd (by rwa [show x - b = y by rw [h]; abel] at h4) h5
            · rintro rfl
              exact ⟨by simpa [eq_comm] using hb0, .inl ⟨rfl, h3⟩⟩
        rw [this, Set.ncard_pair (by simp)]
      · have : (keptGraph a b O I).neighborSet (.inr x) = {.inr (x + b), .inr (x - b)} := by
          ext (y | y)
          · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self, iff_false]
            exact fun h => (h2.1 h.2).elim h3 h4
          · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq]
            constructor
            · rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
              · exact .inl h
              · right; rw [h]; abel
            · rintro (rfl | rfl)
              · exact ⟨by simpa [eq_comm] using hb0, .inl ⟨rfl, h3⟩⟩
              · exact ⟨fun h => hb0 (sub_eq_self.1 h.symm), .inr ⟨by abel, h4⟩⟩
        rw [this, Set.ncard_pair (by simpa using hb2 x)]

/-- The note at a column and a row. -/
def gridNote (a b : ZMod n) (c l : ℕ) : ZMod n := c • a + l • b

/-- **How a window fits on an I-graph**: its places are different notes; a line that leaves it comes back where `τ`, `ρ`
say, without meeting it before; and every line of the graph meets it. -/
structure GridPattern.Fits (P : GridPattern) (a b : ZMod n) : Prop where
  inj : ∀ c < P.W, ∀ l < P.T, ∀ c' < P.W, ∀ l' < P.T, gridNote a b c l = gridNote a b c' l' → c = c' ∧ l = l'
  row : ∀ l < P.T, ∃ j : ℕ, gridNote a b (P.W - 1) l + (j + 1) • a = gridNote a b 0 (P.τ l) ∧
    ∀ i < j, ∀ c < P.W, ∀ l' < P.T, gridNote a b (P.W - 1) l + (i + 1) • a ≠ gridNote a b c l'
  col : ∀ c < P.W, ∃ j : ℕ, gridNote a b c (P.T - 1) + (j + 1) • b = gridNote a b (P.ρ c) 0 ∧
    ∀ i < j, ∀ c' < P.W, ∀ l < P.T, gridNote a b c (P.T - 1) + (i + 1) • b ≠ gridNote a b c' l
  meetRow : ∀ x : ZMod n, ∃ i : ℕ, ∃ c < P.W, ∃ l < P.T, x + i • a = gridNote a b c l
  meetCol : ∀ x : ZMod n, ∃ i : ℕ, ∃ c < P.W, ∃ l < P.T, x + i • b = gridNote a b c l
  /-- No edge that leaves the window sideways is left out, or the row closes up at once. -/
  wrapRow : (∀ l < P.T, P.O (P.W - 1) l = false ∧ P.O (P.W - 1) (P.τ' l) = false) ∨
    ∀ l < P.T, P.τ' l < P.T ∧ gridNote a b (P.W - 1) (P.τ' l) + a = gridNote a b 0 l
  /-- The same upwards. -/
  wrapCol : (∀ c < P.W, P.I c (P.T - 1) = false ∧ P.I (P.ρ' c) (P.T - 1) = false) ∨
    ∀ c < P.W, P.ρ' c < P.W ∧ gridNote a b (P.ρ' c) (P.T - 1) + b = gridNote a b c 0

theorem GridPattern.Good.isHamiltonian [NeZero n] {P : GridPattern} (hP : P.Good) (ha : a ≠ -a) (hb : b ≠ -b)
    (hF : P.Fits a b) :
    (bicirculant {a} {0} {b}).IsHamiltonian := by
  have hW := hP.posW
  have hT := hP.posT
  let O : ZMod n → Prop := fun x => ∃ c < P.W, ∃ l < P.T, x = gridNote a b c l ∧ P.O c l = true
  let I : ZMod n → Prop := fun x => ∃ c < P.W, ∃ l < P.T, x = gridNote a b c l ∧ P.I c l = true
  have hO : ∀ c < P.W, ∀ l < P.T, (O (gridNote a b c l) ↔ P.O c l = true) := fun c hc l hl =>
    ⟨fun ⟨c', hc', l', hl', h, h'⟩ => by obtain ⟨rfl, rfl⟩ := hF.inj _ hc _ hl _ hc' _ hl' h; exact h',
      fun h => ⟨c, hc, l, hl, rfl, h⟩⟩
  have hI : ∀ c < P.W, ∀ l < P.T, (I (gridNote a b c l) ↔ P.I c l = true) := fun c hc l hl =>
    ⟨fun ⟨c', hc', l', hl', h, h'⟩ => by obtain ⟨rfl, rfl⟩ := hF.inj _ hc _ hl _ hc' _ hl' h; exact h',
      fun h => ⟨c, hc, l, hl, rfl, h⟩⟩
  have hr : ∀ c l, gridNote a b (c + 1) l = gridNote a b c l + a := fun c l => by
    unfold gridNote; rw [succ_nsmul]; abel
  have hu : ∀ c l, gridNote a b c (l + 1) = gridNote a b c l + b := fun c l => by
    unfold gridNote; rw [succ_nsmul]; abel
  -- the edges that arrive at a place
  have hOl : ∀ c < P.W, ∀ l < P.T, (O (gridNote a b c l - a) ↔ P.Ol c l = true) := fun c hc l hl => by
    rcases Nat.eq_zero_or_pos c with rfl | h0
    · rw [GridPattern.Ol, ite_eq_left rfl]
      rcases hF.wrapRow with h | h
      · rw [(h l hl).2]
        refine iff_of_false ?_ (by simp)
        rintro ⟨c', hc', l', hl', h1, h2⟩
        rw [sub_eq_iff_eq_add, ← hr] at h1
        rcases Nat.lt_or_ge (c' + 1) P.W with h3 | h3
        · have := (hF.inj _ hc _ hl _ h3 _ hl' h1).1; omega
        · obtain rfl : c' = P.W - 1 := by omega
          rw [(h l' hl').1] at h2; exact absurd h2 (by simp)
      · obtain ⟨h1, h2⟩ := h l hl
        rw [← h2, add_sub_cancel_right, hO _ (by omega) _ h1]
    · obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      rw [hr, add_sub_cancel_right, hO _ (by omega) _ hl, GridPattern.Ol, ite_eq_right (by omega), Nat.add_sub_cancel]
  have hId : ∀ c < P.W, ∀ l < P.T, (I (gridNote a b c l - b) ↔ P.Id c l = true) := fun c hc l hl => by
    rcases Nat.eq_zero_or_pos l with rfl | h0
    · rw [GridPattern.Id, ite_eq_left rfl]
      rcases hF.wrapCol with h | h
      · rw [(h c hc).2]
        refine iff_of_false ?_ (by simp)
        rintro ⟨c', hc', l', hl', h1, h2⟩
        rw [sub_eq_iff_eq_add, ← hu] at h1
        rcases Nat.lt_or_ge (l' + 1) P.T with h3 | h3
        · have := (hF.inj _ hc _ hl _ hc' _ h3 h1).2; omega
        · obtain rfl : l' = P.T - 1 := by omega
          rw [(h c' hc').1] at h2; exact absurd h2 (by simp)
      · obtain ⟨h1, h2⟩ := h c hc
        rw [← h2, add_sub_cancel_right, hI _ h1 _ (by omega)]
    · obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      rw [hu, add_sub_cancel_right, hI _ hc _ (by omega), GridPattern.Id, ite_eq_right (by omega), Nat.add_sub_cancel]
  -- two neighbours each
  have htwo : ∀ x, ¬ (O x ∧ O (x - a)) ∧ ¬ (I x ∧ I (x - b)) ∧ (O x ∨ O (x - a) ↔ I x ∨ I (x - b)) := fun x => by
    by_cases hx : ∃ c < P.W, ∃ l < P.T, x = gridNote a b c l
    · obtain ⟨c, hc, l, hl, rfl⟩ := hx
      rw [hO c hc l hl, hI c hc l hl, hOl c hc l hl, hId c hc l hl]
      have := hP.two c hc l hl
      revert this
      cases P.O c l <;> cases P.Ol c l <;> cases P.I c l <;> cases P.Id c l <;> simp
    · have h1 : ¬ O x := fun ⟨c, hc, l, hl, h, _⟩ => hx ⟨c, hc, l, hl, h⟩
      have h2 : ¬ I x := fun ⟨c, hc, l, hl, h, _⟩ => hx ⟨c, hc, l, hl, h⟩
      have h3 : ¬ O (x - a) := by
        rintro ⟨c, hc, l, hl, h, h'⟩
        rw [sub_eq_iff_eq_add, ← hr] at h
        rcases Nat.lt_or_ge (c + 1) P.W with h4 | h4
        · exact hx ⟨_, h4, l, hl, h⟩
        obtain rfl : c = P.W - 1 := by omega
        obtain ⟨j, hj, hj'⟩ := hF.row l hl
        rcases hF.wrapRow with h5 | h5
        · rw [(h5 l hl).1] at h'; exact absurd h' (by simp)
        · -- the row closes up at once
          rcases Nat.eq_zero_or_pos j with rfl | h6
          · refine hx ⟨0, hW, P.τ l, hP.τ_lt l hl, ?_⟩
            rw [h, hr, ← hj, zero_add, one_smul]
          · have h7 : ∀ l₁ < P.T, ∃ l₂ < P.T, P.τ' l₂ = l₁ := by
              have hinj : Set.InjOn P.τ' (Finset.range P.T : Set ℕ) := fun l₁ h1 l₂ h2 h3 => by
                have h4 := (h5 l₁ (by simpa using h1)).2
                rw [h3, (h5 l₂ (by simpa using h2)).2] at h4
                exact ((hF.inj 0 hW _ (by simpa using h2) 0 hW _ (by simpa using h1) h4).2).symm
              have hmaps : ∀ l₁ ∈ Finset.range P.T, P.τ' l₁ ∈ Finset.range P.T := fun l₁ h1 => by
                simpa using (h5 l₁ (by simpa using h1)).1
              have := Finset.surjOn_of_injOn_of_card_le P.τ' hmaps hinj le_rfl
              intro l₁ h1
              obtain ⟨l₂, h2, h3⟩ := this (by simpa using h1 : l₁ ∈ (Finset.range P.T : Set ℕ))
              exact ⟨l₂, by simpa using h2, h3⟩
            obtain ⟨l₂, h8, rfl⟩ := h7 l hl
            exact hx ⟨0, hW, l₂, h8, by rw [h, hr, (h5 l₂ h8).2]⟩
      have h4 : ¬ I (x - b) := by
        rintro ⟨c, hc, l, hl, h, h'⟩
        rw [sub_eq_iff_eq_add, ← hu] at h
        rcases Nat.lt_or_ge (l + 1) P.T with h4 | h4
        · exact hx ⟨c, hc, _, h4, h⟩
        obtain rfl : l = P.T - 1 := by omega
        rcases hF.wrapCol with h5 | h5
        · rw [(h5 c hc).1] at h'; exact absurd h' (by simp)
        · have h7 : ∀ c₁ < P.W, ∃ c₂ < P.W, P.ρ' c₂ = c₁ := by
            have hinj : Set.InjOn P.ρ' (Finset.range P.W : Set ℕ) := fun c₁ h1 c₂ h2 h3 => by
              have h4 := (h5 c₁ (by simpa using h1)).2
              rw [h3, (h5 c₂ (by simpa using h2)).2] at h4
              exact ((hF.inj _ (by simpa using h2) 0 hT _ (by simpa using h1) 0 hT h4).1).symm
            have hmaps : ∀ c₁ ∈ Finset.range P.W, P.ρ' c₁ ∈ Finset.range P.W := fun c₁ h1 => by
              simpa using (h5 c₁ (by simpa using h1)).1
            have := Finset.surjOn_of_injOn_of_card_le P.ρ' hmaps hinj le_rfl
            intro c₁ h1
            obtain ⟨c₂, h2, h3⟩ := this (by simpa using h1 : c₁ ∈ (Finset.range P.W : Set ℕ))
            exact ⟨c₂, by simpa using h2, h3⟩
          obtain ⟨c₂, h8, rfl⟩ := h7 c hc
          exact hx ⟨c₂, h8, 0, hT, by rw [h, hu, (h5 c₂ h8).2]⟩
      exact ⟨fun h => h1 h.1, fun h => h2 h.1, iff_of_false (fun h => h.elim h1 h3) fun h => h.elim h2 h4⟩
  have ha0 : a ≠ 0 := by rintro rfl; exact ha neg_zero.symm
  have hb0 : b ≠ 0 := by rintro rfl; exact hb neg_zero.symm
  -- links of the pattern are walks along kept edges
  let G := keptGraph a b O I
  let v : Bool × ℕ × ℕ → ZMod n ⊕ ZMod n := fun x => bif x.1 then .inr (gridNote a b x.2.1 x.2.2) else
    .inl (gridNote a b x.2.1 x.2.2)
  have stepO : ∀ x, ¬ O x → G.Reachable (.inl x) (.inl (x + a)) := fun x hx =>
    Adj.reachable ⟨by simpa using ha0, .inl ⟨rfl, hx⟩⟩
  have stepI : ∀ x, ¬ I x → G.Reachable (.inr x) (.inr (x + b)) := fun x hx =>
    Adj.reachable ⟨by simpa using hb0, .inl ⟨rfl, hx⟩⟩
  have runO : ∀ x (j : ℕ), (∀ i < j, ¬ O (x + i • a)) → G.Reachable (.inl x) (.inl (x + j • a)) := fun x j => by
    induction j with
    | zero => intro _; rw [zero_smul, add_zero]
    | succ j ih =>
      intro h
      refine (ih fun i hi => h i (by omega)).trans ?_
      have := stepO _ (h j (by omega))
      rwa [add_assoc, ← succ_nsmul] at this
  have runI : ∀ x (j : ℕ), (∀ i < j, ¬ I (x + i • b)) → G.Reachable (.inr x) (.inr (x + j • b)) := fun x j => by
    induction j with
    | zero => intro _; rw [zero_smul, add_zero]
    | succ j ih =>
      intro h
      refine (ih fun i hi => h i (by omega)).trans ?_
      have := stepI _ (h j (by omega))
      rwa [add_assoc, ← succ_nsmul] at this
  have hlink : ∀ x y, P.Link x y → G.Reachable (v x) (v y) := by
    rintro _ _ (@⟨c, l, hc, hl, h⟩ | @⟨c, l, hc, hl, h⟩ | @⟨c, l, hc, hl, h⟩)
    · have h' : ¬ O (gridNote a b c l) := by rw [hO c hc l hl, h]; simp
      unfold GridPattern.right
      split_ifs with h1
      · have := stepO _ h'
        rwa [← hr] at this
      · obtain rfl : c = P.W - 1 := by omega
        obtain ⟨j, hj, hj'⟩ := hF.row l hl
        change G.Reachable (.inl _) (.inl (gridNote a b 0 (P.τ l)))
        rw [← hj]
        refine runO _ _ fun i hi => ?_
        rcases Nat.eq_zero_or_pos i with rfl | h2
        · rwa [zero_smul, add_zero]
        · rintro ⟨c', hc', l', hl', h3, -⟩
          refine hj' (i - 1) (by omega) c' hc' l' hl' ?_
          rwa [Nat.sub_add_cancel h2]
    · have h' : ¬ I (gridNote a b c l) := by rw [hI c hc l hl, h]; simp
      unfold GridPattern.up
      split_ifs with h1
      · have := stepI _ h'
        rwa [← hu] at this
      · obtain rfl : l = P.T - 1 := by omega
        obtain ⟨j, hj, hj'⟩ := hF.col c hc
        change G.Reachable (.inr _) (.inr (gridNote a b (P.ρ c) 0))
        rw [← hj]
        refine runI _ _ fun i hi => ?_
        rcases Nat.eq_zero_or_pos i with rfl | h2
        · rwa [zero_smul, add_zero]
        · rintro ⟨c', hc', l', hl', h3, -⟩
          refine hj' (i - 1) (by omega) c' hc' l' hl' ?_
          rwa [Nat.sub_add_cancel h2]
    · refine Adj.reachable ⟨rfl, ?_⟩
      rw [hO c hc l hl, hOl c hc l hl]
      simpa using h
  have hlinked : ∀ x y, P.Linked x y → G.Reachable (v x) (v y) := fun x y h => by
    induction h with
    | rel x y h => exact hlink x y h
    | refl x => exact .refl _
    | symm x y _ h => exact h.symm
    | trans x y z _ _ h h' => exact h.trans h'
  -- everything is reached
  refine isHamiltonian_of_isCycles (keptGraph_le O I) (ncard_neighborSet_keptGraph ha hb htwo) (v := v (false, 0, 0)) ?_
  classical
  rintro (x | x)
  · have h1 := hF.meetRow x
    obtain ⟨c, hc, l, hl, h⟩ := Nat.find_spec h1
    have h2 : G.Reachable (.inl x) (.inl (x + Nat.find h1 • a)) := runO _ _ fun i hi ⟨c', hc', l', hl', h3, _⟩ =>
      Nat.find_min h1 hi ⟨c', hc', l', hl', h3⟩
    rw [h] at h2
    exact h2.trans (hlinked (false, c, l) _ (hP.linked false c hc l hl))
  · have h1 := hF.meetCol x
    obtain ⟨c, hc, l, hl, h⟩ := Nat.find_spec h1
    have h2 : G.Reachable (.inr x) (.inr (x + Nat.find h1 • b)) := runI _ _ fun i hi ⟨c', hc', l', hl', h3, _⟩ =>
      Nat.find_min h1 hi ⟨c', hc', l', hl', h3⟩
    rw [h] at h2
    exact h2.trans (hlinked (true, c, l) _ (hP.linked true c hc l hl))

end Lift

end SimpleGraph
