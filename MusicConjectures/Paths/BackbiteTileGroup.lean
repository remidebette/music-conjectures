module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Abel
public import MusicConjectures.Paths.BackbiteTilePair
public import MusicConjectures.Paths.BackbiteTileWalk

/-!
# The tiles of two steps that change a colour

Colour the notes with two colours, by a homomorphism `φ` from a commutative group `A` to `ZMod 2`,
and take two steps `a`, `b` that both change the colour, such that every note has four different
neighbours (`OddSteps`). The **tile** of a note `t` of colour `0` has the corners `t`, `t + a`,
`t + a + b`, `t + b` (`OddSteps.tile`).

* `OddSteps.isBoard`, `OddSteps.isGrid`: these tiles are a board, and their edges are the steps.
* `OddSteps.noGap`: no two notes cut the board, if some choice of opposite sides makes one closed
  row. A set of tiles, not empty and not all, has at least three notes in common with the others:
  the steps `a + b` and `a - b` from tile to tile leave and enter it.

Two odd steps on an even number of notes are a case (`BackbiteTwoOdd`). This is part of step 3 of
"All closed rows are linked, for two odd steps" in `notes/problems/arxiv-2610.05068.md`.
-/

@[expose] public section

namespace Backbite

open SimpleGraph Tiles

/-- Two steps of a commutative group that both change a colour `φ`, with four different neighbours
at each note: `a`, `-a`, `b`, `-b` are different. -/
structure OddSteps {A : Type*} [AddCommGroup A] (φ : A →+ ZMod 2) (a b : A) : Prop where
  col_a : φ a = 1
  col_b : φ b = 1
  ne : a ≠ b
  ne_neg : a ≠ -b
  two_a : a + a ≠ 0
  two_b : b + b ≠ 0

namespace OddSteps

variable {A : Type*} [AddCommGroup A] {φ : A →+ ZMod 2} {a b : A}

/-- The notes of colour `0`, one for each tile. -/
abbrev EvenNote (φ : A →+ ZMod 2) : Type _ := {x : A // φ x = 0}

/-- The tile of a note of colour `0`: its corners `t`, `t + a`, `t + b`, `t + a + b`. -/
def tile (φ : A →+ ZMod 2) (a b : A) (t : EvenNote φ) (m k : Bool) : A :=
  t.1 + (if m then a else 0) + (if k then b else 0)

theorem tile_ff (t : EvenNote φ) : tile φ a b t false false = t.1 := by simp [tile]
theorem tile_tf (t : EvenNote φ) : tile φ a b t true false = t.1 + a := by simp [tile]
theorem tile_ft (t : EvenNote φ) : tile φ a b t false true = t.1 + b := by simp [tile]
theorem tile_tt (t : EvenNote φ) : tile φ a b t true true = t.1 + a + b := by simp [tile]

variable (h : OddSteps φ a b)

include h

theorem a_ne : a ≠ 0 := fun e => h.two_a (by rw [e, add_zero])

theorem b_ne : b ≠ 0 := fun e => h.two_b (by rw [e, add_zero])

theorem add_ne : a + b ≠ 0 := fun e => h.ne_neg (eq_neg_of_add_eq_zero_left e)

theorem sub_ne : a - b ≠ 0 := sub_ne_zero.mpr h.ne

/-- The four corners of a tile are different. -/
theorem tile_inj {t : EvenNote φ} {m k m' k' : Bool} (e : tile φ a b t m k = tile φ a b t m' k') :
    m = m' ∧ k = k' := by
  have a0 := h.a_ne
  have b0 := h.b_ne
  have p0 := h.add_ne
  have q0 := h.sub_ne
  cases m <;> cases k <;> cases m' <;> cases k' <;>
    first
      | exact ⟨rfl, rfl⟩
      | simp only [tile_ff, tile_tf, tile_ft, tile_tt] at e
        exfalso
        first
          | exact a0 (by linear_combination (norm := abel1) e)
          | exact a0 (by linear_combination (norm := abel1) -e)
          | exact b0 (by linear_combination (norm := abel1) e)
          | exact b0 (by linear_combination (norm := abel1) -e)
          | exact p0 (by linear_combination (norm := abel1) e)
          | exact p0 (by linear_combination (norm := abel1) -e)
          | exact q0 (by linear_combination (norm := abel1) e)
          | exact q0 (by linear_combination (norm := abel1) -e)

/-- Two tiles that share a note have it at opposite places. -/
theorem opposite {t u : EvenNote φ} (hne : t ≠ u) {i j i' j' : Bool}
    (e : tile φ a b t i j = tile φ a b u i' j') : i' = !i ∧ j' = !j := by
  have ca := h.col_a
  have cb := h.col_b
  have hne' : t.1 ≠ u.1 := fun e => hne (Subtype.ext e)
  have hc := congrArg φ e
  have ht := t.2
  have hu := u.2
  unfold tile at e hc
  cases i <;> cases j <;> cases i' <;> cases j' <;>
    simp [ca, cb, ht, hu] at hc e ⊢ <;> exact hne' e

theorem isBoard : IsBoard (tile φ a b) := by
  have ca := h.col_a
  have cb := h.col_b
  have adj : ∀ {t u : EvenNote φ} {m k i j i' j' : Bool},
      tile φ a b t m k = tile φ a b u i j →
      (tile φ a b t (!m) k = tile φ a b u i' j' ∨ tile φ a b t m (!k) = tile φ a b u i' j') →
      t = u := by
    intro t u m k i j i' j' e e'
    by_contra hne
    obtain ⟨rfl, rfl⟩ := h.opposite hne e
    rcases e' with e' | e' <;> obtain ⟨rfl, rfl⟩ := h.opposite hne e' <;>
      cases m <;> cases k <;>
      simp only [Bool.not_true, Bool.not_false, tile_ff, tile_tf, tile_ft, tile_tt] at e e' <;>
      first
        | exact h.two_a (by linear_combination (norm := abel1) e - e')
        | exact h.two_a (by linear_combination (norm := abel1) e' - e)
        | exact h.two_b (by linear_combination (norm := abel1) e - e')
        | exact h.two_b (by linear_combination (norm := abel1) e' - e)
  refine ⟨fun e => h.tile_inj e, fun v => ?_, fun e e' => adj e (Or.inl e'),
    fun e e' => adj e (Or.inr e')⟩
  rcases zero_or_one (φ v) with hv | hv
  · have hv' : φ (v - a - b) = 0 := by rw [map_sub, map_sub, ca, cb, hv]; rfl
    have e1 : tile φ a b ⟨v, hv⟩ false false = v := tile_ff _
    have e2 : tile φ a b ⟨v - a - b, hv'⟩ true true = v := by rw [tile_tt]; dsimp only; abel
    refine ⟨⟨v, hv⟩, ⟨v - a - b, hv'⟩, false, false, true, true, fun e => ?_, e1, e2,
      fun u i j e => ?_⟩
    · have e' : v = v - a - b := congrArg Subtype.val e
      exact h.add_ne (by linear_combination (norm := abel1) e')
    · by_cases hu : u = ⟨v, hv⟩
      · rw [hu] at e
        exact Or.inl ⟨hu, h.tile_inj (e.trans e1.symm)⟩
      · obtain ⟨rfl, rfl⟩ := h.opposite (Ne.symm hu) (e1.trans e.symm)
        have e' : u.1 + a + b = v := (tile_tt u).symm.trans e
        exact Or.inr ⟨Subtype.ext (show u.1 = v - a - b by
          linear_combination (norm := abel1) e'), rfl, rfl⟩
  · have hv1 : φ (v - a) = 0 := by rw [map_sub, ca, hv]; rfl
    have hv2 : φ (v - b) = 0 := by rw [map_sub, cb, hv]; rfl
    have e1 : tile φ a b ⟨v - a, hv1⟩ true false = v := by rw [tile_tf]; dsimp only; abel
    have e2 : tile φ a b ⟨v - b, hv2⟩ false true = v := by rw [tile_ft]; dsimp only; abel
    refine ⟨⟨v - a, hv1⟩, ⟨v - b, hv2⟩, true, false, false, true, fun e => ?_, e1, e2,
      fun u i j e => ?_⟩
    · have e' : v - a = v - b := congrArg Subtype.val e
      exact h.sub_ne (by linear_combination (norm := abel1) -e')
    · by_cases hu : u = ⟨v - a, hv1⟩
      · rw [hu] at e
        exact Or.inl ⟨hu, h.tile_inj (e.trans e1.symm)⟩
      · obtain ⟨rfl, rfl⟩ := h.opposite (Ne.symm hu) (e1.trans e.symm)
        have e' : u.1 + b = v := (tile_ft u).symm.trans e
        exact Or.inr ⟨Subtype.ext (show u.1 = v - b by
          linear_combination (norm := abel1) e'), rfl, rfl⟩

omit h in
/-- The edges of the tiles, turned or not, are steps `a` and `b`. -/
theorem edges_le (M : EvenNote φ → Bool) :
    edges (act M (tile φ a b)) ≤ circulantGraph {a, b} := by
  rintro v w ⟨hne, t, m, k, rfl, rfl⟩
  rw [circulantGraph, fromRel_adj]
  refine ⟨hne, ?_⟩
  cases hM : M t <;> cases m <;> cases k <;> simp [act, hM, tile]

/-- The steps `a` and `b` are the edges of the tiles. -/
theorem isGrid : IsGrid (tile φ a b) (circulantGraph {a, b}) := by
  have ca := h.col_a
  have cb := h.col_b
  have hB := h.isBoard
  -- a step up is an edge of a tile
  have up : ∀ x y, y = x + a ∨ y = x + b → ∃ t v w, Corner (tile φ a b) t x y v w := by
    intro x y hy
    rcases zero_or_one (φ x) with hx | hx
    · rcases hy with rfl | rfl
      · exact ⟨⟨x, hx⟩, _, _, false, false, by simp [tile], rfl, Or.inl ⟨by simp [tile], rfl⟩⟩
      · exact ⟨⟨x, hx⟩, _, _, false, false, by simp [tile], rfl, Or.inr ⟨by simp [tile], rfl⟩⟩
    · rcases hy with rfl | rfl
      · have hx' : φ (x - b) = 0 := by rw [map_sub, cb, hx]; rfl
        have e1 : x = tile φ a b ⟨x - b, hx'⟩ false true := by rw [tile_ft]; dsimp only; abel
        have e2 : x + a = tile φ a b ⟨x - b, hx'⟩ true true := by rw [tile_tt]; dsimp only; abel
        exact ⟨⟨x - b, hx'⟩, _, _, false, true, e1, rfl, Or.inl ⟨e2, rfl⟩⟩
      · have hx' : φ (x - a) = 0 := by rw [map_sub, ca, hx]; rfl
        have e1 : x = tile φ a b ⟨x - a, hx'⟩ true false := by rw [tile_tf]; dsimp only; abel
        have e2 : x + b = tile φ a b ⟨x - a, hx'⟩ true true := by rw [tile_tt]; dsimp only; abel
        exact ⟨⟨x - a, hx'⟩, _, _, true, false, e1, rfl, Or.inr ⟨e2, rfl⟩⟩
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
    · exact edges_le (fun _ => false) ⟨hne, t, m, k, by simp [act], by simp [act]⟩
    · exact edges_le (fun _ => true) ⟨hne, t, k, m, by simp [act], by simp [act]⟩

theorem four_lt_card [Fintype A] : 4 < Fintype.card A := by
  have a0 := h.a_ne
  have b0 := h.b_ne
  have e1 : a ≠ -a := fun e => h.two_a (eq_neg_iff_add_eq_zero.mp e)
  have e2 : b ≠ -b := fun e => h.two_b (eq_neg_iff_add_eq_zero.mp e)
  have e3 : -a ≠ b := fun e => h.ne_neg (neg_eq_iff_eq_neg.mp e)
  have e4 : -a ≠ -b := fun e => h.ne (neg_injective e)
  have hn : [0, a, -a, b, -b].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨a0.symm, (neg_ne_zero.mpr a0).symm, b0.symm, (neg_ne_zero.mpr b0).symm⟩,
      ⟨e1, h.ne, h.ne_neg⟩, ⟨e3, e4⟩, e2⟩
  exact hn.length_le_card

/-! ### No two notes cut the board -/

omit h in
/-- On a round of steps `p`, one leaves a set as often as one enters it. -/
theorem exists_leave_enter [Finite A] {f : A → Prop} {x p : A} (hf : ¬(f x ↔ f (x - p))) :
    ∃ k k' : ℕ, (f (x + k • p) ∧ ¬f (x + k • p - p)) ∧
      ¬f (x + k' • p) ∧ f (x + k' • p - p) := by
  have go : ∀ f : A → Prop, f x → ¬f (x - p) →
      ∃ k : ℕ, ¬f (x + k • p) ∧ f (x + k • p - p) := by
    intro f h1 h2
    by_contra! hc
    have all : ∀ k : ℕ, f (x + k • p) := fun k => by
      induction k with
      | zero => rwa [zero_nsmul, add_zero]
      | succ k ih =>
        by_contra h3
        refine hc (k + 1) h3 ?_
        rwa [succ_nsmul, ← add_assoc, add_sub_cancel_right]
    have : Nonempty A := ⟨x⟩
    obtain ⟨n, hn⟩ : ∃ n, Nat.card A = n + 1 := ⟨_, (Nat.sub_add_cancel Nat.card_pos).symm⟩
    have e : Nat.card A • p = 0 := card_nsmul_eq_zero'
    rw [hn, succ_nsmul] at e
    refine h2 ?_
    have h4 := all n
    rwa [show x + n • p = x - p from eq_sub_of_add_eq (by rw [add_assoc, e, add_zero])] at h4
  by_cases h1 : f x
  · have h2 : ¬f (x - p) := by tauto
    obtain ⟨k, hk⟩ := go f h1 h2
    exact ⟨0, k, by rw [zero_nsmul, add_zero]; exact ⟨h1, h2⟩, hk⟩
  · have h2 : f (x - p) := by tauto
    obtain ⟨k, hk1, hk2⟩ := go (fun y => ¬f y) h1 (not_not.mpr h2)
    exact ⟨k, 0, ⟨not_not.mp hk1, hk2⟩, by rw [zero_nsmul, add_zero]; exact ⟨h1, h2⟩⟩

omit [AddCommGroup A] h in
/-- Three different notes are not all among two. -/
theorem three {x y z g g' : A} (hx : x = g ∨ x = g') (hy : y = g ∨ y = g') (hz : z = g ∨ z = g')
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  grind

/-- **No two notes cut the board**, if some settled choice of sides makes one closed row. -/
theorem noGap [Finite A] [DecidableEq (EvenNote φ)] {M : EvenNote φ → Bool}
    {S : EvenNote φ → A → ZMod 2} (hS : Sides (act M (tile φ a b)) S) : NoGap (tile φ a b) := by
  intro Q ⟨t₀, ht₀⟩ ⟨t₁, ht₁⟩ g g'
  by_contra hc
  have ca := h.col_a
  have cb := h.col_b
  have border : ∀ t t' i j i' j', tile φ a b t i j = tile φ a b t' i' j' →
      ¬(Q t ↔ Q t') → tile φ a b t i j = g ∨ tile φ a b t i j = g' := by
    intro t t' i j i' j' e hne
    by_contra hn
    obtain ⟨n1, n2⟩ := not_or.mp hn
    by_cases ht : Q t
    · exact hc ⟨t, t', i, j, i', j', e, ht, fun h' => hne ⟨fun _ => h', fun _ => ht⟩, n1, n2⟩
    · have ht' : Q t' := by
        by_contra h'
        exact hne ⟨fun h'' => (ht h'').elim, fun h'' => (h' h'').elim⟩
      exact hc ⟨t', t, i', j', i, j, e.symm, ht', ht, by rwa [← e], by rwa [← e]⟩
  obtain ⟨f, hf⟩ : ∃ f : A → Prop, ∀ x (hx : φ x = 0), f x ↔ Q ⟨x, hx⟩ :=
    ⟨fun x => ∃ hx, Q ⟨x, hx⟩, fun x hx => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hx, h⟩⟩⟩
  have cp : ∀ x, φ x = 0 → φ (x - (a + b)) = 0 := fun x hx => by
    rw [map_sub, map_add, ca, cb, hx]; rfl
  have cq : ∀ x, φ x = 0 → φ (x - (a - b)) = 0 := fun x hx => by
    rw [map_sub, map_sub, ca, cb, hx]; rfl
  have cp1 : ∀ x, φ x = 0 → φ (x + (a + b)) = 0 := fun x hx => by
    rw [map_add, map_add, ca, cb, hx]; rfl
  have cq1 : ∀ x, φ x = 0 → φ (x + (a - b)) = 0 := fun x hx => by
    rw [map_add, map_sub, ca, cb, hx]; rfl
  have cp' : ∀ x, φ x = 0 → ∀ k : ℕ, φ (x + k • (a + b)) = 0 := fun x hx k => by
    rw [map_add, map_nsmul, map_add, ca, cb, hx, show (1 : ZMod 2) + 1 = 0 from rfl, smul_zero,
      add_zero]
  have cq' : ∀ x, φ x = 0 → ∀ k : ℕ, φ (x + k • (a - b)) = 0 := fun x hx k => by
    rw [map_add, map_nsmul, map_sub, ca, cb, hx, sub_self, smul_zero, add_zero]
  -- a note of colour 0 joins `x` and `x - (a + b)`, one of colour 1 joins `x` and `x - (a - b)`
  have bp : ∀ x, φ x = 0 → ¬(f x ↔ f (x - (a + b))) → x = g ∨ x = g' := by
    intro x hx hne
    rw [hf x hx, hf _ (cp x hx)] at hne
    have := border ⟨x, hx⟩ ⟨_, cp x hx⟩ false false true true (by
      simp only [tile_ff, tile_tt]; abel) hne
    simpa only [tile_ff] using this
  have bq : ∀ x, φ x = 0 → ¬(f x ↔ f (x - (a - b))) → x + b = g ∨ x + b = g' := by
    intro x hx hne
    rw [hf x hx, hf _ (cq x hx)] at hne
    have := border ⟨x, hx⟩ ⟨_, cq x hx⟩ false true true false (by
      simp only [tile_ft, tile_tf]; abel) hne
    simpa only [tile_ft] using this
  have p0 := h.add_ne
  have q0 := h.sub_ne
  by_cases hp : ∀ x, φ x = 0 → (f x ↔ f (x - (a + b)))
  · by_cases hq : ∀ x, φ x = 0 → (f x ↔ f (x - (a - b)))
    · -- no note joins the two sets: the row does not go from one to the other
      classical
      let P : A → Prop := fun v => if φ v = 0 then f v else f (v - b)
      have hP : ∀ t i j, P (tile φ a b t i j) ↔ Q t := by
        intro t i j
        have e1 : φ (t.1 + a + b) = 0 := by rw [map_add, map_add, ca, cb, t.2]; rfl
        have e2 : φ (t.1 + a - b) = 0 := by rw [map_sub, map_add, ca, cb, t.2]; rfl
        have e3 : φ (t.1 + a) = 1 := by rw [map_add, ca, t.2]; rfl
        have e4 : φ (t.1 + b) = 1 := by rw [map_add, cb, t.2]; rfl
        have h1 := hp _ e1
        have h2 := hq _ e2
        rw [show t.1 + a + b - (a + b) = t.1 by abel, hf _ t.2] at h1
        rw [show t.1 + a - b - (a - b) = t.1 by abel, hf _ t.2] at h2
        cases i <;> cases j <;>
          simp only [P, tile_ff, tile_tf, tile_ft, tile_tt, t.2, e1, e3, e4, ite_true, ite_false,
            one_ne_zero, h1, h2, add_sub_cancel_right, hf _ t.2]
      have key := hS.one (fun v => if P v then 1 else 0) (fun t k => by
        obtain ⟨i, j, e⟩ : ∃ i j, act M (tile φ a b) t false k = tile φ a b t i j := by
          cases hM : M t
          · exact ⟨false, k, by simp [act, hM]⟩
          · exact ⟨k, false, by simp [act, hM]⟩
        obtain ⟨i', j', e'⟩ : ∃ i j, act M (tile φ a b) t true k = tile φ a b t i j := by
          cases hM : M t
          · exact ⟨true, k, by simp [act, hM]⟩
          · exact ⟨k, true, by simp [act, hM]⟩
        simp only [e, e', hP])
      have := key (tile φ a b t₀ false false) (tile φ a b t₁ false false)
      simp only [hP, ht₀, ht₁, ite_true, ite_false] at this
      exact one_ne_zero this
    · simp only [not_forall] at hq
      obtain ⟨x, hx, hxf⟩ := hq
      obtain ⟨k, k', ⟨h1, h2⟩, h3, h4⟩ := exists_leave_enter (f := f) (p := a - b) hxf
      have c1 := cq' x hx k
      have c2 := cq' x hx k'
      generalize x + k • (a - b) = y at h1 h2 c1
      generalize x + k' • (a - b) = z at h3 h4 c2
      have c3 := cp1 y c1
      have h5 := hp _ c3
      have h6 := hp _ (cq _ c3)
      rw [add_sub_cancel_right] at h5
      rw [show y + (a + b) - (a - b) - (a + b) = y - (a - b) by abel] at h6
      have n1 : y ≠ z := by rintro rfl; exact h3 h1
      have n2 : y + (a + b) ≠ z := by intro e; rw [e] at h5; exact h3 (h5.mpr h1)
      have n3 : y + (a + b) ≠ y := fun e => p0 (by simpa using e)
      exact three (bq y c1 fun i => h2 (i.mp h1)) (bq z c2 fun i => h3 (i.mpr h4))
        (bq _ c3 fun i => h2 (h6.mp (i.mp (h5.mpr h1)))) (fun e => n1 (add_right_cancel e))
        (fun e => n3 (add_right_cancel e).symm) (fun e => n2 (add_right_cancel e).symm)
  · simp only [not_forall] at hp
    obtain ⟨x, hx, hxf⟩ := hp
    obtain ⟨k, k', ⟨h1, h2⟩, h3, h4⟩ := exists_leave_enter (f := f) (p := a + b) hxf
    have c1 := cp' x hx k
    have c2 := cp' x hx k'
    generalize x + k • (a + b) = y at h1 h2 c1
    generalize x + k' • (a + b) = z at h3 h4 c2
    have n1 : y ≠ z := by rintro rfl; exact h3 h1
    have r1 := bp y c1 fun i => h2 (i.mp h1)
    have r2 := bp z c2 fun i => h3 (i.mpr h4)
    by_cases hq : ∀ x, φ x = 0 → (f x ↔ f (x - (a - b)))
    · have c3 := cq1 y c1
      have h5 := hq _ c3
      have h6 := hq _ (cp _ c3)
      rw [add_sub_cancel_right] at h5
      rw [show y + (a - b) - (a + b) - (a - b) = y - (a + b) by abel] at h6
      have n2 : y + (a - b) ≠ z := by intro e; rw [e] at h5; exact h3 (h5.mpr h1)
      have n3 : y + (a - b) ≠ y := fun e => q0 (by simpa using e)
      exact three r1 r2 (bp _ c3 fun i => h2 (h6.mp (i.mp (h5.mpr h1)))) n1 n3.symm n2.symm
    · simp only [not_forall] at hq
      obtain ⟨w, hw, hwf⟩ := hq
      have c3 : φ (w + b) = 1 := by rw [map_add, cb, hw]; rfl
      have n2 : y ≠ w + b := by intro e; rw [← e, c1] at c3; exact zero_ne_one c3
      have n3 : z ≠ w + b := by intro e; rw [← e, c2] at c3; exact zero_ne_one c3
      exact three r1 r2 (bq w hw hwf) n1 n2 n3

end OddSteps

end Backbite
