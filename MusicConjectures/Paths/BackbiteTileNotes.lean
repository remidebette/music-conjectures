module

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import MusicConjectures.Paths.BackbiteTileGaps

/-!
# The tiles of two odd steps

Take an even number `n` of notes and two odd steps `a`, `b` such that every note has four different
neighbours (`TwoOddSteps`). The **tile** of an even note `t` has the corners `t`, `t + a`,
`t + a + b`, `t + b` (`tile`). These tiles are a board (`TwoOddSteps.isBoard`), and

* `TwoOddSteps.exists_free`: on every settled closed row some tile is free. If none is, a step `a`
  keeps the direction in which a note is passed and a step `b` changes it; go from a note to the
  one `a * b` further by `b` steps `a`, then by `a` steps `b`.
* `TwoOddSteps.hang`: any two tiles are joined by a chain of tiles that alternate. If not, there is
  a set of tiles with at most two notes in common with the others (`IsRow.exists_gap`); but the
  steps `a + b` and `b - a` from tile to tile leave and enter such a set at three notes at least.
* `TwoOddSteps.linked_of_isRow`: so any two settled closed rows are linked.

These are steps 2 to 4 of "All closed rows are linked, for two odd steps" in
`notes/problems/arxiv-2610.05068.md`.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph Tiles

/-- An even number `n` of notes and two odd steps `a`, `b`, with four different neighbours at each
note: `a`, `-a`, `b`, `-b` are different. -/
structure TwoOddSteps (n : ℕ) (a b : ZMod n) : Prop where
  even : Even n
  odd_a : Odd a.val
  odd_b : Odd b.val
  ne : a ≠ b
  ne_neg : a ≠ -b
  two_a : a + a ≠ 0
  two_b : b + b ≠ 0

namespace TwoOddSteps

variable {n : ℕ} {a b : ZMod n}

/-- The colour of a note: `0` for the even ones. -/
def colour (h : Even n) : ZMod n →+* ZMod 2 := ZMod.castHom h.two_dvd (ZMod 2)

/-- The even notes, one for each tile. -/
abbrev EvenNote (h : Even n) : Type := {x : ZMod n // colour h x = 0}

/-- The tile of an even note: its corners `t`, `t + a`, `t + b`, `t + a + b`. -/
def tile (h : Even n) (a b : ZMod n) (t : EvenNote h) (m k : Bool) : ZMod n :=
  t.1 + (if m then a else 0) + (if k then b else 0)

variable (h : TwoOddSteps n a b)

include h

theorem colour_odd [NeZero n] {x : ZMod n} (hx : Odd x.val) : colour h.even x = 1 := by
  rw [← ZMod.natCast_zmod_val x, map_natCast]
  exact (ZMod.natCast_eq_one_iff_odd).mpr hx

/-- Two tiles that share a note have it at opposite places. -/
theorem opposite [NeZero n] {t u : EvenNote h.even} (hne : t ≠ u) {i j i' j' : Bool}
    (e : tile h.even a b t i j = tile h.even a b u i' j') : i' = !i ∧ j' = !j := by
  have ca := h.colour_odd h.odd_a
  have cb := h.colour_odd h.odd_b
  have hne' : t.1 ≠ u.1 := fun e => hne (Subtype.ext e)
  have hc := congrArg (colour h.even) e
  have ht := t.2
  have hu := u.2
  unfold tile at e hc
  cases i <;> cases j <;> cases i' <;> cases j' <;>
    simp [ca, cb, ht, hu] at hc e ⊢ <;> exact hne' e

theorem isBoard [NeZero n] : IsBoard (tile h.even a b) := by
  have ca := h.colour_odd h.odd_a
  have cb := h.colour_odd h.odd_b
  have h1 := h.ne
  have h2 := h.ne_neg
  have h3 := h.two_a
  have h4 := h.two_b
  have a0 : a ≠ 0 := by rintro rfl; simp at h3
  have b0 : b ≠ 0 := by rintro rfl; simp at h4
  have c2 : (1 : ZMod 2) + 1 = 0 := rfl
  have adj : ∀ {t u : EvenNote h.even} {m k i j i' j' : Bool},
      tile h.even a b t m k = tile h.even a b u i j →
      (tile h.even a b t (!m) k = tile h.even a b u i' j' ∨
        tile h.even a b t m (!k) = tile h.even a b u i' j') → t = u := by
    intro t u m k i j i' j' e e'
    by_contra hne
    obtain ⟨rfl, rfl⟩ := h.opposite hne e
    rcases e' with e' | e' <;> obtain ⟨rfl, rfl⟩ := h.opposite hne e' <;> unfold tile at e e' <;>
      cases m <;> cases k <;> simp at e e' <;> grind
  refine ⟨fun {t m k m' k'} e => ?_, fun v => ?_, fun e e' => adj e (Or.inl e'),
    fun e e' => adj e (Or.inr e')⟩
  · unfold tile at e
    cases m <;> cases k <;> cases m' <;> cases k' <;> simp at e ⊢ <;> grind
  · rcases zero_or_one (colour h.even v) with hv | hv
    · have hv' : colour h.even (v - a - b) = 0 := by
        rw [map_sub, map_sub, ca, cb, hv]; rfl
      refine ⟨⟨v, hv⟩, ⟨v - a - b, hv'⟩, false, false, true, true, ?_, ?_, ?_, ?_⟩
      · intro e
        have := congrArg Subtype.val e
        simp only at this
        grind
      · simp [tile]
      · simp only [tile, ite_true]; ring
      · intro u i j e
        by_cases hu : u = ⟨v, hv⟩
        · subst hu
          left
          unfold tile at e
          cases i <;> cases j <;> simp at e ⊢ <;> grind
        · right
          obtain ⟨rfl, rfl⟩ := h.opposite (t := ⟨v, hv⟩) (u := u) (i := false) (j := false)
            (Ne.symm hu) (by rw [e]; simp [tile])
          refine ⟨Subtype.ext ?_, rfl, rfl⟩
          unfold tile at e
          simp at e ⊢
          grind
    · have hv1 : colour h.even (v - a) = 0 := by rw [map_sub, ca, hv]; rfl
      have hv2 : colour h.even (v - b) = 0 := by rw [map_sub, cb, hv]; rfl
      refine ⟨⟨v - a, hv1⟩, ⟨v - b, hv2⟩, true, false, false, true, ?_, ?_, ?_, ?_⟩
      · intro e
        have := congrArg Subtype.val e
        simp only at this
        grind
      · simp [tile]
      · simp [tile]
      · intro u i j e
        by_cases hu : u = ⟨v - a, hv1⟩
        · subst hu
          left
          unfold tile at e
          cases i <;> cases j <;> simp at e ⊢ <;> grind
        · right
          obtain ⟨rfl, rfl⟩ := h.opposite (t := ⟨v - a, hv1⟩) (u := u) (i := true) (j := false)
            (Ne.symm hu) (by rw [e]; simp [tile])
          refine ⟨Subtype.ext ?_, rfl, rfl⟩
          unfold tile at e
          simp at e ⊢
          grind

/-- The edges of the tiles, turned or not, are steps `a` and `b`. -/
theorem edges_le [NeZero n] (M : EvenNote h.even → Bool) :
    edges (act M (tile h.even a b)) ≤ circulantGraph {a, b} := by
  rintro v w ⟨hne, t, m, k, rfl, rfl⟩
  rw [circulantGraph, fromRel_adj]
  refine ⟨hne, ?_⟩
  cases hM : M t <;> cases m <;> cases k <;> simp [act, hM, tile]

/-! ### Some tile is free -/

/-- **Some tile is free** on every settled closed row. -/
theorem exists_free [NeZero n] {M : EvenNote h.even → Bool} {l : List (ZMod n)}
    {S : EvenNote h.even → ZMod n → ZMod 2} (hl : IsRow (act M (tile h.even a b)) l)
    (hS : Sides (act M (tile h.even a b)) S) :
    ∃ r, alt (act M (tile h.even a b)) S r r = 1 := by
  by_contra! hc
  have ca := h.colour_odd h.odd_a
  have cb := h.colour_odd h.odd_b
  have hB := h.isBoard
  have hB' := hB.act M
  obtain ⟨σ, s1, s2, -, s4⟩ := hl.exists_next hB'
  -- `d v`: the note `v` is left by its tile in which it has the edge `+a`
  let d : ZMod n → Prop := fun v => ∃ t j i' j', v = tile h.even a b t false j ∧
    σ v = tile h.even a b t i' j'
  -- the places of an edge of `act M` in the tile itself
  have leave : ∀ t m k i j i' j', σ (act M (tile h.even a b) t m k) =
      act M (tile h.even a b) t (!m) k →
      act M (tile h.even a b) t m k = tile h.even a b t i j →
      act M (tile h.even a b) t (!m) k = tile h.even a b t i' j' →
      (d (tile h.even a b t i j) ↔ i = false) := by
    intro t m k i j i' j' hσ e e'
    constructor
    · rintro ⟨u, j₁, i₂, j₂, h1, h2⟩
      have hut : t = u := by
        rw [← e, hσ] at h2
        rw [← e] at h1
        cases hM : M t <;> simp only [act, hM, Bool.cond_true, Bool.cond_false] at h1 h2
        · exact hB.once h1 h2
        · exact hB.once' h1 h2
      subst hut
      exact (hB.inj h1).1
    · rintro rfl
      exact ⟨t, j, i', j', rfl, by rw [← e, hσ, e']⟩
  have place : ∀ t m k, ∃ i j, act M (tile h.even a b) t m k = tile h.even a b t i j :=
    fun t m k => by
      cases hM : M t
      · exact ⟨m, k, by simp [act, hM]⟩
      · exact ⟨k, m, by simp [act, hM]⟩
  have enter : ∀ t m k i j, σ (act M (tile h.even a b) t m k) = act M (tile h.even a b) t (!m) k →
      act M (tile h.even a b) t (!m) k = tile h.even a b t i j →
      (d (tile h.even a b t i j) ↔ i = true) := by
    intro t m k i j hσ e
    obtain ⟨-, u, m₁, k₁, h1, h2⟩ := s1 (act M (tile h.even a b) t (!m) k)
    have hne : t ≠ u := by
      rintro rfl
      obtain ⟨rfl, rfl⟩ := hB'.inj h1
      rw [Bool.not_not] at h2
      exact s2 _ (by rw [hσ, h2])
    obtain ⟨i₁, j₁, h3⟩ := place u m₁ k₁
    obtain ⟨i₂, j₂, h4⟩ := place u (!m₁) k₁
    have h5 : tile h.even a b t i j = tile h.even a b u i₁ j₁ := by rw [← e, h1, h3]
    obtain ⟨h6, -⟩ := h.opposite hne h5
    rw [h5, leave u m₁ k₁ i₁ j₁ i₂ j₂ (by rw [← h1, h2]) h3 h4, h6]
    cases i <;> simp
  -- in a tile, `d` depends on the side only
  have both : ∀ t, ∃ c : Bool, ∀ i j, d (tile h.even a b t i j) ↔ j = c := by
    intro t
    obtain ⟨m, m', h1, h2, h3⟩ := s4 S hS t
    obtain rfl : m' = m := by
      by_contra hne
      exact hc t (h3.mpr (Bool.eq_not_of_ne hne))
    have h1' : σ (act M (tile h.even a b) t (!m') false) =
        act M (tile h.even a b) t (!!m') false := by rw [h1, Bool.not_not]
    cases hM : M t
    · have e : ∀ x y, act M (tile h.even a b) t x y = tile h.even a b t x y := fun x y => by
        simp [act, hM]
      refine ⟨!m', fun i j => ?_⟩
      have a1 := leave t (!m') false _ _ _ _ h1' (e _ _) (e _ _)
      have a2 := enter t (!m') false _ _ h1' (e _ _)
      have a3 := leave t m' true _ _ _ _ h2 (e _ _) (e _ _)
      have a4 := enter t m' true _ _ h2 (e _ _)
      cases m' <;> cases i <;> cases j <;> simp_all only [Bool.not_true, Bool.not_false] <;> simp
    · have e : ∀ x y, act M (tile h.even a b) t x y = tile h.even a b t y x := fun x y => by
        simp [act, hM]
      refine ⟨!m', fun i j => ?_⟩
      have a1 := leave t (!m') false _ _ _ _ h1' (e _ _) (e _ _)
      have a2 := enter t (!m') false _ _ h1' (e _ _)
      have a3 := leave t m' true _ _ _ _ h2 (e _ _) (e _ _)
      have a4 := enter t m' true _ _ h2 (e _ _)
      cases m' <;> cases i <;> cases j <;> simp_all only [Bool.not_true, Bool.not_false] <;> simp
  -- a step `a` keeps `d`, a step `b` changes it
  have da : ∀ v, d (v + a) ↔ d v := by
    intro v
    rcases zero_or_one (colour h.even v) with hv | hv
    · obtain ⟨c, hc⟩ := both ⟨v, hv⟩
      have h1 := hc false false
      have h2 := hc true false
      simp only [tile, ite_true, ite_false, add_zero, Bool.false_eq_true] at h1 h2
      rw [h1, h2]
    · obtain ⟨c, hc⟩ := both ⟨v - b, by rw [map_sub, cb, hv]; rfl⟩
      have h1 := hc false true
      have h2 := hc true true
      simp only [tile, ite_true, ite_false, add_zero, Bool.false_eq_true] at h1 h2
      rw [sub_add_cancel] at h1
      rw [show v - b + a + b = v + a by ring] at h2
      rw [h1, h2]
  have db : ∀ v, d (v + b) ↔ ¬d v := by
    intro v
    rcases zero_or_one (colour h.even v) with hv | hv
    · obtain ⟨c, hc⟩ := both ⟨v, hv⟩
      have h1 := hc false false
      have h2 := hc false true
      simp only [tile, ite_true, ite_false, add_zero, Bool.false_eq_true] at h1 h2
      rw [h1, h2]
      cases c <;> simp
    · obtain ⟨c, hc⟩ := both ⟨v - a, by rw [map_sub, ca, hv]; rfl⟩
      have h1 := hc true false
      have h2 := hc true true
      simp only [tile, ite_true, ite_false, add_zero, Bool.false_eq_true] at h1 h2
      rw [sub_add_cancel] at h1 h2
      rw [h1, h2]
      cases c <;> simp
  have dka : ∀ k : ℕ, d (k * a) ↔ d 0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, da, ih]
  have dkb : ∀ k : ℕ, d (k * b) ↔ (d 0 ↔ Even k) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, db, ih, Nat.even_add_one]
      by_cases h0 : d 0 <;> simp only [h0, true_iff, false_iff, not_not]
  have h1 := dka b.val
  have h2 := dkb a.val
  rw [ZMod.natCast_zmod_val] at h1 h2
  rw [mul_comm, h1] at h2
  have h3 := Nat.not_even_iff_odd.mpr h.odd_a
  by_cases h0 : d 0 <;> simp only [h0, h3, true_iff, false_iff, not_true] at h2

/-! ### The tiles hang together -/

omit h in
/-- On a round of steps `p`, one leaves a set as often as one enters it. -/
theorem exists_leave_enter [NeZero n] {f : ZMod n → Prop} {x p : ZMod n}
    (hf : ¬(f x ↔ f (x - p))) : ∃ k k' : ℕ, (f (x + k * p) ∧ ¬f (x + k * p - p)) ∧
      ¬f (x + k' * p) ∧ f (x + k' * p - p) := by
  have go : ∀ f : ZMod n → Prop, f x → ¬f (x - p) →
      ∃ k : ℕ, ¬f (x + k * p) ∧ f (x + k * p - p) := by
    intro f h1 h2
    by_contra! hc
    have : ∀ k : ℕ, f (x + k * p) := fun k => by
      induction k with
      | zero => simpa using h1
      | succ k ih =>
        by_contra h3
        refine hc (k + 1) h3 ?_
        rwa [show x + ((k + 1 : ℕ) : ZMod n) * p - p = x + k * p by push_cast; ring]
    refine h2 ?_
    have h4 := this (n - 1)
    rwa [Nat.cast_sub (Nat.pos_of_neZero n), ZMod.natCast_self,
      show x + ((0 : ZMod n) - (1 : ℕ)) * p = x - p by push_cast; ring] at h4
  by_cases h1 : f x
  · have h2 : ¬f (x - p) := by tauto
    obtain ⟨k, hk⟩ := go f h1 h2
    exact ⟨0, k, by simpa using ⟨h1, h2⟩, hk⟩
  · have h2 : f (x - p) := by tauto
    obtain ⟨k, hk1, hk2⟩ := go (fun y => ¬f y) h1 (not_not.mpr h2)
    exact ⟨k, 0, ⟨not_not.mp hk1, hk2⟩, by simpa using ⟨h1, h2⟩⟩

/-- **The tiles hang together**: on a settled closed row, any two tiles are joined by a chain of
tiles that alternate. -/
theorem hang [NeZero n] {M : EvenNote h.even → Bool} {l : List (ZMod n)}
    {S : EvenNote h.even → ZMod n → ZMod 2} (hl : IsRow (act M (tile h.even a b)) l)
    (hS : Sides (act M (tile h.even a b)) S) (t u : EvenNote h.even) :
    Relation.ReflTransGen (fun x y => alt (act M (tile h.even a b)) S x y = 1) t u := by
  by_contra hc
  have ca := h.colour_odd h.odd_a
  have cb := h.colour_odd h.odd_b
  have hB := h.isBoard
  obtain ⟨Q, ⟨t₀, ht₀⟩, ⟨t₁, ht₁⟩, g, g', hQ⟩ := hl.exists_gap (hB.act M) hS hc
  have corner : ∀ t i j, ∃ m k, act M (tile h.even a b) t m k = tile h.even a b t i j :=
    fun t i j => by
      cases hM : M t
      · exact ⟨i, j, by simp [act, hM]⟩
      · exact ⟨j, i, by simp [act, hM]⟩
  have border : ∀ t t' i j i' j', tile h.even a b t i j = tile h.even a b t' i' j' →
      ¬(Q t ↔ Q t') → tile h.even a b t i j = g ∨ tile h.even a b t i j = g' := by
    intro t t' i j i' j' e hne
    obtain ⟨m, k, h1⟩ := corner t i j
    obtain ⟨m', k', h2⟩ := corner t' i' j'
    by_cases ht : Q t
    · rw [← h1]
      exact hQ t t' m k m' k' (by rw [h1, h2, e]) ht (by tauto)
    · rw [e, ← h2]
      exact hQ t' t m' k' m k (by rw [h1, h2, e]) (by tauto) ht
  obtain ⟨f, hf⟩ : ∃ f : ZMod n → Prop, ∀ x (hx : colour h.even x = 0), f x ↔ Q ⟨x, hx⟩ :=
    ⟨fun x => ∃ hx, Q ⟨x, hx⟩, fun x hx => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hx, h⟩⟩⟩
  have cp : ∀ x, colour h.even x = 0 → colour h.even (x - (a + b)) = 0 := fun x hx => by
    rw [map_sub, map_add, ca, cb, hx]; rfl
  have cq : ∀ x, colour h.even x = 0 → colour h.even (x - (a - b)) = 0 := fun x hx => by
    rw [map_sub, map_sub, ca, cb, hx]; rfl
  have cp' : ∀ x, colour h.even x = 0 → ∀ k : ℕ, colour h.even (x + k * (a + b)) = 0 :=
    fun x hx k => by
      rw [map_add, map_mul, map_add, ca, cb, hx, show (1 : ZMod 2) + 1 = 0 from rfl]; simp
  have cq' : ∀ x, colour h.even x = 0 → ∀ k : ℕ, colour h.even (x + k * (a - b)) = 0 :=
    fun x hx k => by rw [map_add, map_mul, map_sub, ca, cb, hx]; simp
  -- an even note joins `x` and `x - (a + b)`, an odd one `x` and `x - (a - b)`
  have bp : ∀ x, colour h.even x = 0 → ¬(f x ↔ f (x - (a + b))) → x = g ∨ x = g' := by
    intro x hx hne
    rw [hf x hx, hf _ (cp x hx)] at hne
    have := border ⟨x, hx⟩ ⟨_, cp x hx⟩ false false true true (by
      simp only [tile, ite_true, ite_false, Bool.false_eq_true]; ring) hne
    simpa [tile] using this
  have bq : ∀ x, colour h.even x = 0 → ¬(f x ↔ f (x - (a - b))) → x + b = g ∨ x + b = g' := by
    intro x hx hne
    rw [hf x hx, hf _ (cq x hx)] at hne
    have := border ⟨x, hx⟩ ⟨_, cq x hx⟩ false true true false (by
      simp only [tile, ite_true, ite_false, Bool.false_eq_true]; ring) hne
    simpa [tile] using this
  have p0 : a + b ≠ 0 := fun e => h.ne_neg (eq_neg_of_add_eq_zero_left e)
  have q0 : a - b ≠ 0 := sub_ne_zero.mpr h.ne
  by_cases hp : ∀ x, colour h.even x = 0 → (f x ↔ f (x - (a + b)))
  · by_cases hq : ∀ x, colour h.even x = 0 → (f x ↔ f (x - (a - b)))
    · -- no note joins the two sets: the row does not go from one to the other
      classical
      let P : ZMod n → Prop := fun v => if colour h.even v = 0 then f v else f (v - b)
      have hP : ∀ t i j, P (tile h.even a b t i j) ↔ Q t := by
        intro t i j
        have e1 : colour h.even (t.1 + a + b) = 0 := by rw [map_add, map_add, ca, cb, t.2]; rfl
        have e2 : colour h.even (t.1 + a - b) = 0 := by rw [map_sub, map_add, ca, cb, t.2]; rfl
        have e3 : colour h.even (t.1 + a) = 1 := by rw [map_add, ca, t.2]; rfl
        have e4 : colour h.even (t.1 + b) = 1 := by rw [map_add, cb, t.2]; rfl
        have h1 := hp _ e1
        have h2 := hq _ e2
        rw [show t.1 + a + b - (a + b) = t.1 by ring, hf _ t.2] at h1
        rw [show t.1 + a - b - (a - b) = t.1 by ring, hf _ t.2] at h2
        cases i <;> cases j <;>
          simp only [P, tile, ite_true, ite_false, Bool.false_eq_true, add_zero, t.2, e1, e3, e4,
            one_ne_zero, h1, h2, add_sub_cancel_right, hf _ t.2]
      have key := hS.one (fun v => if P v then 1 else 0) (fun t k => by
        obtain ⟨i, j, e⟩ : ∃ i j, act M (tile h.even a b) t false k = tile h.even a b t i j := by
          cases hM : M t
          · exact ⟨false, k, by simp [act, hM]⟩
          · exact ⟨k, false, by simp [act, hM]⟩
        obtain ⟨i', j', e'⟩ : ∃ i j, act M (tile h.even a b) t true k = tile h.even a b t i j := by
          cases hM : M t
          · exact ⟨true, k, by simp [act, hM]⟩
          · exact ⟨k, true, by simp [act, hM]⟩
        simp only [e, e', hP])
      have := key (tile h.even a b t₀ false false) (tile h.even a b t₁ false false)
      simp only [hP, ht₀, ht₁, ite_true, ite_false] at this
      exact one_ne_zero this
    · simp only [not_forall] at hq
      obtain ⟨x, hx, hxf⟩ := hq
      obtain ⟨k, k', ⟨h1, h2⟩, h3, h4⟩ := exists_leave_enter (f := f) (p := a - b) hxf
      have c1 := cq' x hx k
      have c2 := cq' x hx k'
      generalize x + k * (a - b) = y at h1 h2 c1
      generalize x + k' * (a - b) = z at h3 h4 c2
      have c3 : colour h.even (y + (a + b)) = 0 := by simpa using cp' y c1 1
      have h5 := hp _ c3
      have h6 := hp _ (cq _ c3)
      rw [add_sub_cancel_right] at h5
      rw [show y + (a + b) - (a - b) - (a + b) = y - (a - b) by ring] at h6
      have n1 : y ≠ z := by rintro rfl; exact h3 h1
      have n2 : y + (a + b) ≠ z := by intro e; rw [e] at h5; exact h3 (h5.mpr h1)
      have n3 : y + (a + b) ≠ y := fun e => p0 (by simpa using e)
      have r1 := bq y c1 fun i => h2 (i.mp h1)
      have r2 := bq z c2 fun i => h3 (i.mpr h4)
      have r3 := bq _ c3 fun i => h2 (h6.mp (i.mp (h5.mpr h1)))
      grind
  · simp only [not_forall] at hp
    obtain ⟨x, hx, hxf⟩ := hp
    obtain ⟨k, k', ⟨h1, h2⟩, h3, h4⟩ := exists_leave_enter (f := f) (p := a + b) hxf
    have c1 := cp' x hx k
    have c2 := cp' x hx k'
    generalize x + k * (a + b) = y at h1 h2 c1
    generalize x + k' * (a + b) = z at h3 h4 c2
    have n1 : y ≠ z := by rintro rfl; exact h3 h1
    have r1 := bp y c1 fun i => h2 (i.mp h1)
    have r2 := bp z c2 fun i => h3 (i.mpr h4)
    by_cases hq : ∀ x, colour h.even x = 0 → (f x ↔ f (x - (a - b)))
    · have c3 : colour h.even (y + (a - b)) = 0 := by simpa using cq' y c1 1
      have h5 := hq _ c3
      have h6 := hq _ (cp _ c3)
      rw [add_sub_cancel_right] at h5
      rw [show y + (a - b) - (a + b) - (a - b) = y - (a + b) by ring] at h6
      have n2 : y + (a - b) ≠ z := by intro e; rw [e] at h5; exact h3 (h5.mpr h1)
      have n3 : y + (a - b) ≠ y := fun e => q0 (by simpa using e)
      have r3 := bp _ c3 fun i => h2 (h6.mp (i.mp (h5.mpr h1)))
      grind
    · simp only [not_forall] at hq
      obtain ⟨w, hw, hwf⟩ := hq
      have r3 := bq w hw hwf
      have c3 : colour h.even (w + b) = 1 := by rw [map_add, cb, hw]; rfl
      have n2 : w + b ≠ y := by intro e; rw [e, c1] at c3; exact zero_ne_one c3
      have n3 : w + b ≠ z := by intro e; rw [e, c2] at c3; exact zero_ne_one c3
      grind

/-- **Any two settled closed rows are linked** for two odd steps. -/
theorem linked_of_isRow [NeZero n] {M N : EvenNote h.even → Bool} {l m : List (ZMod n)}
    (hl : IsRow (act M (tile h.even a b)) l) (hm : IsRow (act N (tile h.even a b)) m) :
    Linked (circulantGraph {a, b}) l m := by
  classical
  exact Tiles.linked_of_isRow h.isBoard (fun M => h.edges_le M)
    (fun _ _ _ hl hS => h.exists_free hl hS) (fun _ _ _ hl hS t u => h.hang hl hS t u) hl hm

end TwoOddSteps

end Backbite
