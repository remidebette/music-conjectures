/-
Copyright the contributors to lefttosolve2/open-math-agents.
Released under the Apache License, Version 2.0, as described in the file LICENSE.

Modified for this repository: restated on triangles for any number of them, with a new count of
the boundary, a single strip lemma and a new construction of the largest clusters.
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import TauCeti.Data.Finset.Card

/-!
# Clusters of the honeycomb lattice with the most edges

Among `N` vertices of the honeycomb lattice, at most `2 N - ⌈(N + √(6 N)) / 2⌉` pairs are joined
by an edge, and some `N` vertices reach that number
(`Honeycomb.isGreatest_ncard_edgeSet_induce`). For `2 n` vertices this is `3 n - ⌈√(3 n)⌉`
(`Honeycomb.isGreatest_ncard_edgeSet_induce_two_mul`).

A vertex of the honeycomb lattice is a triangle of the triangular lattice, and an edge is a side
shared by two triangles. So the theorem also gives the least perimeter of `N` triangles,
`2 ⌈(N + √(6 N)) / 2⌉ - N`.

## The proof

A triangle lies in one strip of each of the three directions. Its three strip numbers `x`, `y`,
`z` add to `0` (when it points up) or to `1` (when it points down).

* **Strips.** Inside a strip the triangles follow one another in a line, so a set of `N` triangles
  that meets `a` strips of a direction has at most `N - a` shared sides there. Every shared side
  lies in strips of two directions, so `a + b + c ≤ 3 N - 2 e`.
* **Peeling.** Conversely `6 N ≤ (a + b + c) ^ 2`. By induction: take off the first and the last
  strip of each direction. Among the triangles with a given sum, at most `a + b + c - 3` lie in
  those six strips: going round, a height (`height`, built from the ranks of the strips) rises
  by at least two from each triangle to the next, and by `2 (a + b + c - 3)` over a full turn.
* **Growing.** Hexagons with sides as equal as possible reach the bound, and so do all the
  clusters met while one more row is laid along a side, a triangle at a time. A turn of the
  lattice (`turn`) brings the next side to lay a row on back to the same place.

PaperLib has the same lattice in other coordinates (`SimpleGraph.hexagonalLatticeGraph`,
`PaperLib/Combinatorics/Grid/HexagonalLattice.lean`) and the theorem of Harary and Harborth for
squares (`PaperLib/Combinatorics/Grid/HararyHarborth.lean`), not for triangles.

## Sources

* F. Harary, H. Harborth, "Extremal animals", *J. Combin. Inform. System Sci.* 1 (1976), no. 1,
  1–8: Theorem 4, p. 4, the least number of sides of `N` triangles joined along sides,
  `N + ⌈(N + √(6 N)) / 2⌉`, each side counted once; so the most shared sides is the number here
  (equations (4), p. 2, and (21), p. 4).
* G. Malen, É. Roldán, R. Toalá-Enríquez, "Extremal {p, q}-animals", *Ann. Comb.* 27 (2023),
  169–209, doi:10.1007/s00026-022-00631-1; arXiv:2109.05331v1, Corollary 1.8, p. 6 (numbering of
  arXiv v1): the formula for `N` triangles, credited there to Harary and Harborth.
* The On-Line Encyclopedia of Integer Sequences, A263135 (the largest number of edges among `N`
  vertices of the honeycomb lattice), with a conjecture recorded by P. Kagey that amounts to the
  value at `2 n`.
* The strips and the peeling come from the Lean proof of that conjecture for Left to Solve,
  problem `oeis-a263135` (statement by Sudharsan Rajendiran),
  https://github.com/lefttosolve2/open-math-agents, Apache-2.0.

What differs: the sets here need not be connected, and `N` may be odd. The boundary count by one
height function, the single strip lemma and the growth by rows replace the longer steps of that
Lean proof.
-/

@[expose] public section

open Finset

namespace Honeycomb

/-- A vertex of the honeycomb lattice: the triangle of the triangular lattice at the place `(x, y)`,
pointing up (`false`) or down (`true`). -/
abbrev Vertex : Type := (ℤ × ℤ) × Bool

/-- The up triangle `p` shares a side with the down triangle `q`. -/
def Rel (p q : Vertex) : Prop :=
  p.2 = false ∧ q.2 = true ∧
    (q.1 = p.1 ∨ q.1 = (p.1.1 + 1, p.1.2) ∨ q.1 = (p.1.1, p.1.2 + 1))

instance : DecidableRel Rel := fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The honeycomb lattice, as the graph of triangles sharing a side. -/
def graph : SimpleGraph Vertex where
  Adj p q := Rel p q ∨ Rel q p
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun p h => by
    rcases h with h | h <;> exact absurd (h.1.symm.trans h.2.1) (by decide)⟩

/-- The number of edges of the honeycomb lattice inside `S`. -/
def contacts (S : Finset Vertex) : ℕ := #{e ∈ S ×ˢ S | Rel e.1 e.2}

/-! ### Upper bound -/

section Upper

variable {α : Type*}

/-- The rank of `x` in `X`: how many elements of `X` are smaller. -/
private def rk (X : Finset ℤ) (x : ℤ) : ℤ := #{y ∈ X | y < x}

private lemma rk_nonneg (X : Finset ℤ) (x : ℤ) : 0 ≤ rk X x := Int.natCast_nonneg _

private lemma rk_lt {X : Finset ℤ} {x y : ℤ} (hx : x ∈ X) (h : x < y) : rk X x < rk X y := by
  unfold rk
  exact_mod_cast card_filter_lt_lt_of_lt (f := OrderDual.toDual) hx (OrderDual.toDual_lt_toDual.2 h)

private lemma rk_lt_card {X : Finset ℤ} {x : ℤ} (hx : x ∈ X) : rk X x < #X := by
  unfold rk
  exact_mod_cast card_lt_card ((filter_ssubset (p := (· < x))).2 ⟨x, hx, lt_irrefl x⟩)

private lemma rk_trichotomy {X : Finset ℤ} {x y : ℤ} (hx : x ∈ X) (hy : y ∈ X) :
    (x < y ∧ rk X x < rk X y) ∨ (x = y ∧ rk X x = rk X y) ∨ (y < x ∧ rk X y < rk X x) := by
  rcases lt_trichotomy x y with h | h | h
  · exact .inl ⟨h, rk_lt hx h⟩
  · exact .inr (.inl ⟨h, h ▸ rfl⟩)
  · exact .inr (.inr ⟨h, rk_lt hy h⟩)

/-- A set on which `f` rises only when `g` does not has fewer elements than `f` and `g` have
values together. -/
private lemma card_chain_le [DecidableEq α] {T : Finset α} {Y Z : Finset ℤ} (f g : α → ℤ)
    (hf : ∀ p ∈ T, f p ∈ Y) (hg : ∀ p ∈ T, g p ∈ Z) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (h : ∀ p ∈ T, ∀ q ∈ T, (f p < f q → g q ≤ g p) ∧ (f p = f q → g p = g q → p = q)) :
    #T + 1 ≤ #Y + #Z := by
  have hY := hY.card_pos
  have hZ := hZ.card_pos
  have : #T ≤ #(Ioo (-(#Z : ℤ)) #Y) := by
    refine card_le_card_of_injOn (fun p => rk Y (f p) - rk Z (g p)) (fun p hp => ?_)
      fun p hp q hq hpq => ?_
    · have := rk_lt_card (hf p hp); have := rk_lt_card (hg p hp)
      have := rk_nonneg Y (f p); have := rk_nonneg Z (g p)
      simp only [coe_Ioo, Set.mem_Ioo]; omega
    · have h1 := h p hp q hq
      have h2 := h q hq p hp
      have h3 := rk_trichotomy (hf p hp) (hf q hq)
      have h4 := rk_trichotomy (hg p hp) (hg q hq)
      dsimp only at hpq
      exact h1.2 (by omega) (by omega)
  rw [Int.card_Ioo] at this
  omega

/-- The height of a boundary point whose three ranks are `i`, `j`, `k`, going round the hexagon. -/
private def height (a b c i j k : ℤ) : ℤ :=
  if i = 0 ∧ j < b then j + c - k
  else if j = b ∧ 0 < k then b + c - k + i
  else if k = 0 ∧ i < a then 2 * b + c + i - j
  else if i = a ∧ 0 < j then 2 * b + c + a - j + k
  else if j = 0 ∧ k < c then 2 * b + c + 2 * a + k - i
  else if j < i then 2 * (a + b + c) + j - i else j - i

/-- The ranks `i`, `j`, `k` (at most `a`, `b`, `c`) are those of a boundary point. -/
private def OnBoundary (a b c i j k : ℤ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 ≤ i ∧ i ≤ a ∧ 0 ≤ j ∧ j ≤ b ∧ 0 ≤ k ∧ k ≤ c ∧
    (i = 0 ∨ i = a ∨ j = 0 ∨ j = b ∨ k = 0 ∨ k = c)

private lemma height_ne_fst {a b c i j k i' j' k' : ℤ} (hp : OnBoundary a b c i j k)
    (hq : OnBoundary a b c i' j' k')
    (h : height a b c i j k / 2 = height a b c i' j' k' / 2) :
    ¬ (i < i' ∧ j' ≤ j ∧ k' ≤ k ∧ (j' < j ∨ k' < k)) := by
  revert h
  unfold OnBoundary at hp hq
  unfold height
  split_ifs <;> omega

private lemma height_ne_snd {a b c i j k i' j' k' : ℤ} (hp : OnBoundary a b c i j k)
    (hq : OnBoundary a b c i' j' k')
    (h : height a b c i j k / 2 = height a b c i' j' k' / 2) :
    ¬ (j < j' ∧ i' ≤ i ∧ k' ≤ k ∧ (i' < i ∨ k' < k)) := by
  revert h
  unfold OnBoundary at hp hq
  unfold height
  split_ifs <;> omega

private lemma height_ne_trd {a b c i j k i' j' k' : ℤ} (hp : OnBoundary a b c i j k)
    (hq : OnBoundary a b c i' j' k')
    (h : height a b c i j k / 2 = height a b c i' j' k' / 2) :
    ¬ (k < k' ∧ i' ≤ i ∧ j' ≤ j ∧ (i' < i ∨ j' < j)) := by
  revert h
  unfold OnBoundary at hp hq
  unfold height
  split_ifs <;> omega

/-- At most `#X + #Y + #Z - 3` points with a given sum have a first or last coordinate. -/
private lemma card_boundary_le {T : Finset (ℤ × ℤ × ℤ)} {X Y Z : Finset ℤ} (s : ℤ)
    (hX : 2 ≤ #X) (hY : 2 ≤ #Y) (hZ : 2 ≤ #Z)
    (hT : ∀ p ∈ T, p.1 ∈ X ∧ p.2.1 ∈ Y ∧ p.2.2 ∈ Z ∧ p.1 + p.2.1 + p.2.2 = s)
    (hb : ∀ p ∈ T, rk X p.1 = 0 ∨ rk X p.1 = #X - 1 ∨ rk Y p.2.1 = 0 ∨ rk Y p.2.1 = #Y - 1 ∨
      rk Z p.2.2 = 0 ∨ rk Z p.2.2 = #Z - 1) :
    #T + 3 ≤ #X + #Y + #Z := by
  have key : ∀ p ∈ T, OnBoundary (#X - 1) (#Y - 1) (#Z - 1)
      (rk X p.1) (rk Y p.2.1) (rk Z p.2.2) := fun p hp => by
    obtain ⟨h1, h2, h3, -⟩ := hT p hp
    have := hb p hp
    have := rk_lt_card h1; have := rk_lt_card h2; have := rk_lt_card h3
    have := rk_nonneg X p.1; have := rk_nonneg Y p.2.1; have := rk_nonneg Z p.2.2
    unfold OnBoundary
    omega
  have : #T ≤ #(Ico (0 : ℤ) (#X + #Y + #Z - 3)) := by
    refine card_le_card_of_injOn (fun p => height (#X - 1) (#Y - 1) (#Z - 1)
      (rk X p.1) (rk Y p.2.1) (rk Z p.2.2) / 2) (fun p hp => ?_) fun p hp q hq hpq => ?_
    · have := key p hp
      unfold OnBoundary at this
      simp only [coe_Ico, Set.mem_Ico, height]
      split_ifs <;> omega
    · obtain ⟨p1, p2, p3, ps⟩ := hT p hp
      obtain ⟨q1, q2, q3, qs⟩ := hT q hq
      have kp := key p hp
      have kq := key q hq
      dsimp only at hpq
      have h1 := height_ne_fst kp kq hpq
      have h2 := height_ne_snd kp kq hpq
      have h3 := height_ne_trd kp kq hpq
      have h4 := height_ne_fst kq kp hpq.symm
      have h5 := height_ne_snd kq kp hpq.symm
      have h6 := height_ne_trd kq kp hpq.symm
      clear kp kq hpq
      have : p.1 = q.1 ∧ p.2.1 = q.2.1 := by
        rcases rk_trichotomy p1 q1 with t1 | t1 | t1 <;>
          rcases rk_trichotomy p2 q2 with t2 | t2 | t2 <;>
          rcases rk_trichotomy p3 q3 with t3 | t3 | t3 <;> omega
      exact Prod.ext this.1 (Prod.ext this.2 (by omega))
  rw [Int.card_Ico] at this
  omega

/-- `X` without its first and last element. -/
private def inner (X : Finset ℤ) : Finset ℤ := {x ∈ X | 0 < rk X x ∧ rk X x < #X - 1}

private lemma card_inner_le {X : Finset ℤ} (hX : 2 ≤ #X) : #(inner X) + 2 ≤ #X := by
  have : #(inner X) ≤ #(Ioo (0 : ℤ) (#X - 1)) := by
    refine card_le_card_of_injOn (rk X) (fun x hx => ?_) fun x hx y hy hxy => ?_
    · simpa using (mem_filter.1 hx).2
    · have := rk_trichotomy (mem_filter.1 hx).1 (mem_filter.1 hy).1
      omega
  rw [Int.card_Ioo] at this
  omega

/-- **Peeling.** In `X × Y × Z`, at most `(#X + #Y + #Z) ^ 2 / 6` triples have sum `0` or `1`. -/
private lemma six_mul_card_le (N : ℕ) : ∀ (T : Finset (ℤ × ℤ × ℤ)) (X Y Z : Finset ℤ),
    #X + #Y + #Z ≤ N →
    (∀ p ∈ T, p.1 ∈ X ∧ p.2.1 ∈ Y ∧ p.2.2 ∈ Z ∧
      (p.1 + p.2.1 + p.2.2 = 0 ∨ p.1 + p.2.1 + p.2.2 = 1)) →
    6 * #T ≤ N ^ 2 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
  intro T X Y Z hN hT
  rcases T.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  have hX : X.Nonempty := ⟨_, (hT _ hp₀).1⟩
  have hY : Y.Nonempty := ⟨_, (hT _ hp₀).2.1⟩
  have hZ : Z.Nonempty := ⟨_, (hT _ hp₀).2.2.1⟩
  have small : #T + 2 ≤ N → 6 * #T ≤ N ^ 2 := fun h => by
    zify at h ⊢; nlinarith [sq_nonneg ((N : ℤ) - 3)]
  by_cases h1 : #X ≤ 1
  · have hx := card_le_one.1 h1
    have := card_chain_le (T := T) (fun p => p.2.1) (fun p => p.2.2) (fun p hp => (hT p hp).2.1)
      (fun p hp => (hT p hp).2.2.1) hY hZ fun p hp q hq => by
        have := hx _ (hT p hp).1 _ (hT q hq).1
        have := (hT p hp).2.2.2; have := (hT q hq).2.2.2
        exact ⟨fun _ => by omega, fun h h' => Prod.ext (by omega) (Prod.ext h h')⟩
    exact small (by have := hX.card_pos; omega)
  by_cases h2 : #Y ≤ 1
  · have hx := card_le_one.1 h2
    have := card_chain_le (T := T) (fun p => p.1) (fun p => p.2.2) (fun p hp => (hT p hp).1)
      (fun p hp => (hT p hp).2.2.1) hX hZ fun p hp q hq => by
        have := hx _ (hT p hp).2.1 _ (hT q hq).2.1
        have := (hT p hp).2.2.2; have := (hT q hq).2.2.2
        exact ⟨fun _ => by omega, fun h h' => Prod.ext h (Prod.ext (by omega) h')⟩
    exact small (by have := hY.card_pos; omega)
  by_cases h3 : #Z ≤ 1
  · have hx := card_le_one.1 h3
    have := card_chain_le (T := T) (fun p => p.1) (fun p => p.2.1) (fun p hp => (hT p hp).1)
      (fun p hp => (hT p hp).2.1) hX hY fun p hp q hq => by
        have := hx _ (hT p hp).2.2.1 _ (hT q hq).2.2.1
        have := (hT p hp).2.2.2; have := (hT q hq).2.2.2
        exact ⟨fun _ => by omega, fun h h' => Prod.ext h (Prod.ext h' (by omega))⟩
    exact small (by have := hZ.card_pos; omega)
  push Not at h1 h2 h3
  let I : ℤ × ℤ × ℤ → Prop := fun p => p.1 ∈ inner X ∧ p.2.1 ∈ inner Y ∧ p.2.2 ∈ inner Z
  classical
  have hcard : #T ≤ #{p ∈ T | I p} + #{p ∈ T | ¬ I p ∧ p.1 + p.2.1 + p.2.2 = 0} +
      #{p ∈ T | ¬ I p ∧ p.1 + p.2.1 + p.2.2 = 1} := by
    refine (card_le_card fun p hp => ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have := (hT p hp).2.2.2
    simp only [mem_union, mem_filter, hp, true_and]
    tauto
  have hbd : ∀ s : ℤ, #{p ∈ T | ¬ I p ∧ p.1 + p.2.1 + p.2.2 = s} + 3 ≤ #X + #Y + #Z := fun s => by
    refine card_boundary_le s h1 h2 h3 (fun p hp => ?_) fun p hp => ?_
    · obtain ⟨hp, -, hs⟩ := mem_filter.1 hp
      exact ⟨(hT p hp).1, (hT p hp).2.1, (hT p hp).2.2.1, hs⟩
    · obtain ⟨hp, hI, -⟩ := mem_filter.1 hp
      obtain ⟨hx, hy, hz, -⟩ := hT p hp
      simp only [I, inner, mem_filter, hx, hy, hz, true_and] at hI
      have := rk_lt_card hx; have := rk_lt_card hy; have := rk_lt_card hz
      have := rk_nonneg X p.1; have := rk_nonneg Y p.2.1; have := rk_nonneg Z p.2.2
      omega
  have hin := ih (N - 6) (by omega) {p ∈ T | I p} (inner X) (inner Y) (inner Z)
    (by have := card_inner_le h1; have := card_inner_le h2; have := card_inner_le h3; omega)
    fun p hp => by
      obtain ⟨hp, hI⟩ := mem_filter.1 hp
      exact ⟨hI.1, hI.2.1, hI.2.2, (hT p hp).2.2.2⟩
  have h0 := hbd 0
  have h1 := hbd 1
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 6 := ⟨N - 6, by omega⟩
  simp only [Nat.add_sub_cancel] at hin
  nlinarith

/-- The number of up triangles of `S` whose neighbour at offset `v` is in `S`. -/
private def offsetCount (v : ℤ × ℤ) (S : Finset Vertex) : ℕ :=
  #{p ∈ S | p.2 = false ∧ (p.1 + v, true) ∈ S}

private lemma contacts_le (S : Finset Vertex) :
    contacts S ≤ offsetCount (0, 0) S + offsetCount (1, 0) S + offsetCount (0, 1) S := by
  let P (v : ℤ × ℤ) : Finset (Vertex × Vertex) :=
    {p ∈ S | p.2 = false ∧ (p.1 + v, true) ∈ S}.image fun p => (p, (p.1 + v, true))
  have hP (v) : #(P v) ≤ offsetCount v S := card_image_le
  have : contacts S ≤ #(P (0, 0) ∪ P (1, 0) ∪ P (0, 1)) := by
    refine card_le_card fun ⟨p, ⟨q, b⟩⟩ h => ?_
    obtain ⟨hpq, h1, h, h2⟩ := mem_filter.1 h
    obtain ⟨hp, hq⟩ := mem_product.1 hpq
    obtain rfl : b = true := h
    dsimp only at h1 h2 hp hq
    simp only [P, mem_union, mem_image, mem_filter]
    rcases h2 with rfl | rfl | rfl
    · exact .inl (.inl ⟨p, ⟨hp, h1, by simpa [Prod.add_def] using hq⟩, by simp [Prod.add_def]⟩)
    · exact .inl (.inr ⟨p, ⟨hp, h1, by simpa [Prod.add_def] using hq⟩, by simp [Prod.add_def]⟩)
    · exact .inr ⟨p, ⟨hp, h1, by simpa [Prod.add_def] using hq⟩, by simp [Prod.add_def]⟩
  have h1 := card_union_le (P (0, 0) ∪ P (1, 0)) (P (0, 1))
  have h2 := card_union_le (P (0, 0)) (P (1, 0))
  have := hP (0, 0); have := hP (1, 0); have := hP (0, 1)
  omega

/-- **Strips.** If the offsets `v` and `w` keep the strip `k` and move by one along it, `S` has at
most `#S` minus the number of strips it meets edges of these two kinds. -/
private lemma offsetCount_add_card_image_le (S : Finset Vertex) (v w : ℤ × ℤ) (k t : Vertex → ℤ)
    (hv : ∀ u, k (u + v, true) = k (u, false) ∧ t (u + v, true) = t (u, false) + 1)
    (hw : ∀ u, k (u + w, true) = k (u, false) ∧ t (u, false) = t (u + w, true) + 1) :
    offsetCount v S + offsetCount w S + #(S.image k) ≤ #S := by
  let F : Finset Vertex := {p ∈ S | ∃ q ∈ S, k q = k p ∧ t q = t p + 1}
  have h1 : #(S.image k) ≤ #{p ∈ S | ¬ ∃ q ∈ S, k q = k p ∧ t q = t p + 1} := by
    refine (card_le_card fun y hy => ?_).trans (card_image_le (f := k))
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
    obtain ⟨m, hm, hmax⟩ := exists_max_image {q ∈ S | k q = k p} t ⟨p, by simp [hp]⟩
    obtain ⟨hmS, hmk⟩ := mem_filter.1 hm
    refine mem_image.2 ⟨m, mem_filter.2 ⟨hmS, ?_⟩, hmk⟩
    rintro ⟨q, hq, hqk, hqt⟩
    have := hmax q (mem_filter.2 ⟨hq, hqk.trans hmk⟩)
    omega
  have h2 : offsetCount v S + offsetCount w S ≤ #F := by
    have hinj : Function.Injective fun p : Vertex => (p.1 + w, !p.2) := fun p q h => by
      simp only [Prod.mk.injEq, add_left_inj, Bool.not_inj_iff] at h
      exact Prod.ext h.1 h.2
    unfold offsetCount
    rw [← card_image_of_injective {p ∈ S | p.2 = false ∧ (p.1 + w, true) ∈ S} hinj,
      ← card_union_of_disjoint]
    · refine card_le_card fun p hp => ?_
      simp only [mem_union, mem_image, mem_filter] at hp
      rcases hp with ⟨hp, hb, h⟩ | ⟨⟨u, b⟩, ⟨hp, rfl, h⟩, rfl⟩
      · obtain ⟨u, b⟩ := p
        obtain rfl : b = false := hb
        exact mem_filter.2 ⟨hp, _, h, hv u⟩
      · exact mem_filter.2 ⟨h, _, hp, (hw u).1.symm, (hw u).2⟩
    · refine disjoint_left.2 fun p hp hq => ?_
      obtain ⟨q, hq', rfl⟩ := mem_image.1 hq
      have h1 := (mem_filter.1 hp).2.1
      have h2 := (mem_filter.1 hq').2.1
      simp [h2] at h1
  have := card_filter_add_card_filter_not (s := S) fun p => ∃ q ∈ S, k q = k p ∧ t q = t p + 1
  simp only [F] at h2
  omega

/-- The third strip number of a triangle. -/
private def third (p : Vertex) : ℤ := (if p.2 then 1 else 0) - p.1.1 - p.1.2

/-- The edge-isoperimetric inequality of the honeycomb lattice: the perimeter `3 N - 2 e` of `N`
triangles with `e` shared sides has a square of at least `6 N`. -/
theorem six_mul_card_le_sq (S : Finset Vertex) :
    2 * contacts S ≤ 3 * #S ∧ 6 * #S ≤ (3 * #S - 2 * contacts S) ^ 2 := by
  have h0 := contacts_le S
  have h1 := offsetCount_add_card_image_le S (0, 1) (0, 0) (fun p => p.1.1)
    (fun p => 2 * p.1.2 - if p.2 then 1 else 0) (fun u => by simp; ring) (fun u => by simp)
  have h2 := offsetCount_add_card_image_le S (1, 0) (0, 0) (fun p => p.1.2)
    (fun p => 2 * p.1.1 - if p.2 then 1 else 0) (fun u => by simp; ring) (fun u => by simp)
  have h3 := offsetCount_add_card_image_le S (1, 0) (0, 1) third
    (fun p => p.1.1 - p.1.2) (fun u => ⟨by simp [third], by simp; ring⟩)
    (fun u => ⟨by simp [third]; ring, by simp; ring⟩)
  have h4 := six_mul_card_le _ (S.image fun p => (p.1.1, p.1.2, third p)) _ _ _ le_rfl
    fun p hp => by
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      refine ⟨mem_image_of_mem (fun p : Vertex => p.1.1) hq,
        mem_image_of_mem (fun p : Vertex => p.1.2) hq, mem_image_of_mem third hq, ?_⟩
      dsimp only [third]
      split_ifs <;> omega
  rw [card_image_of_injective _ fun p q h => by
    simp only [Prod.mk.injEq, third] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine Prod.ext (Prod.ext h1 h2) ?_
    rcases p with ⟨p, _ | _⟩ <;> rcases q with ⟨q, _ | _⟩ <;> simp at h1 h2 h3 ⊢ <;> omega] at h4
  exact ⟨by omega, h4.trans (Nat.pow_le_pow_left (by omega) 2)⟩

end Upper

/-! ### Lower bound -/

section Lower

private lemma contacts_insert {S : Finset Vertex} {p : Vertex} (hp : p ∉ S) (N : Finset Vertex)
    (hN : ∀ q ∈ N, q ∈ S ∧ graph.Adj p q) : contacts S + #N ≤ contacts (insert p S) := by
  let g : Vertex → Vertex × Vertex := fun q => if p.2 then (q, p) else (p, q)
  have hg : Function.Injective g := fun a b h => by
    simp only [g] at h
    split_ifs at h <;> simp_all
  unfold contacts
  rw [← card_image_of_injective N hg, ← card_union_of_disjoint]
  · refine card_le_card (union_subset (filter_subset_filter _ ?_) fun e he => ?_)
    · exact product_subset_product (subset_insert _ _) (subset_insert _ _)
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 he
      obtain ⟨hqS, h | h⟩ := hN q hq
      · simp [g, h.1, h, hqS]
      · simp [g, h.2.1, h, hqS]
  · refine disjoint_left.2 fun e he he' => ?_
    obtain ⟨q, hq, rfl⟩ := mem_image.1 he'
    simp only [mem_filter, mem_product, g] at he
    split_ifs at he <;> simp_all

/-- The hexagon whose three widths add to `s`. -/
private def box (s : ℤ) : Finset Vertex :=
  {p ∈ (Icc (-((s - 1) / 6)) ((s + 2) / 6) ×ˢ Icc (-((s + 1) / 6)) ((s - 2) / 6)) ×ˢ univ |
    -((s - 3) / 6) ≤ third p ∧ third p ≤ s / 6}

private lemma mem_box {s : ℤ} {p : Vertex} : p ∈ box s ↔
    (-((s - 1) / 6) ≤ p.1.1 ∧ p.1.1 ≤ (s + 2) / 6) ∧
    (-((s + 1) / 6) ≤ p.1.2 ∧ p.1.2 ≤ (s - 2) / 6) ∧
    -((s - 3) / 6) ≤ third p ∧ third p ≤ s / 6 := by
  simp [box, and_assoc]

/-- The `j`-th triangle of the row laid along the side `z = s / 6 + 1` of `box s`. -/
private def row (s : ℤ) (j : ℕ) : Vertex :=
  ((-((s - 1) / 6) + (j / 2 : ℕ), (s - 1) / 6 - s / 6 - (j / 2 : ℕ) - (j % 2 : ℕ)), j % 2 = 0)

private lemma third_row (s : ℤ) (j : ℕ) : third (row s j) = s / 6 + 1 := by
  unfold third row
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h] <;> ring

private lemma row_injective (s : ℤ) : Function.Injective (row s) := fun i j h => by
  simp only [row, Prod.mk.injEq, decide_eq_decide] at h
  omega

/-- The hexagon `box s` with the first `j` triangles of the next row. -/
private def patch (s : ℤ) (j : ℕ) : Finset Vertex := box s ∪ (range j).image (row s)

private lemma row_notMem_patch (s : ℤ) (j : ℕ) : row s j ∉ patch s j := by
  simp only [patch, mem_union, mem_image, mem_range, not_or, not_exists, not_and]
  refine ⟨fun h => ?_, fun i hi h => ?_⟩
  · have := (mem_box.1 h).2.2.2
    rw [third_row] at this
    omega
  · exact hi.ne (row_injective s h)

private lemma patch_succ (s : ℤ) (j : ℕ) : patch s (j + 1) = insert (row s j) (patch s j) := by
  simp [patch, range_add_one, image_insert]

private lemma card_patch (s : ℤ) (j : ℕ) : #(patch s j) = #(box s) + j := by
  induction j with
  | zero => simp [patch]
  | succ j ih => rw [patch_succ, card_insert_of_notMem (row_notMem_patch s j), ih]; ring

/-- The length of the row that turns `box s` into the next hexagon. -/
private def rowLength (s : ℤ) : ℕ := (1 + 2 * ((s - 1) / 6 + (s + 1) / 6 - s / 6)).toNat

private lemma row_inner {s : ℤ} (hs : 3 ≤ s) {j : ℕ} (hj : j < rowLength s) (h : j % 2 = 0) :
    ((row s j).1, false) ∈ box s ∧ graph.Adj (row s j) ((row s j).1, false) := by
  refine ⟨mem_box.2 ?_, .inr ⟨rfl, by simp [row, h], .inl rfl⟩⟩
  unfold rowLength at hj
  simp only [row, third, h, Bool.false_eq_true, ite_false]
  omega

private lemma row_adj (s : ℤ) (j : ℕ) : graph.Adj (row s (j + 1)) (row s j) := by
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · refine .inl ⟨by simp [row]; omega, by simp [row, h], .inr (.inr ?_)⟩
    simp only [row, Prod.mk.injEq]
    omega
  · refine .inr ⟨by simp [row, h], by simp [row]; omega, .inr (.inl ?_)⟩
    simp only [row, Prod.mk.injEq]
    omega

private lemma contacts_patch {s : ℤ} (hs : 3 ≤ s) (hbox : 3 * #(box s) ≤ 2 * contacts (box s) + s)
    (j : ℕ) (hj : j ≤ rowLength s) : 3 * #(patch s j) ≤ 2 * contacts (patch s j) + s +
      (if j = 0 then 0 else if j % 2 = 0 then 2 else 1 : ℤ) := by
  induction j with
  | zero => simpa [patch] using hbox
  | succ j ih =>
    have ih := ih (by omega)
    have hcard := card_patch s j
    have hcard' := card_patch s (j + 1)
    have hbase : box s ⊆ patch s j := subset_union_left
    have hprev : j ≠ 0 → row s (j - 1) ∈ patch s j ∧ graph.Adj (row s j) (row s (j - 1)) :=
      fun h => ⟨mem_union_right _ (mem_image_of_mem _ (mem_range.2 (by omega))), by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
        exact row_adj s i⟩
    rw [ite_eq_right (Nat.succ_ne_zero j), patch_succ]
    rw [patch_succ] at hcard'
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · obtain ⟨hin, hadj⟩ := row_inner hs hj h
      by_cases h0 : j = 0
      · have := contacts_insert (row_notMem_patch s j) {((row s j).1, false)}
          (by simpa using ⟨hbase hin, hadj⟩)
        rw [card_singleton] at this
        split_ifs at ih ⊢ <;> omega
      · have := contacts_insert (row_notMem_patch s j) {((row s j).1, false), row s (j - 1)}
          (by simpa using ⟨⟨hbase hin, hadj⟩, hprev h0⟩)
        rw [card_pair fun h => by
          have := (mem_box.1 (h ▸ hin)).2.2.2
          rw [third_row] at this
          omega] at this
        split_ifs at ih ⊢ <;> omega
    · have := contacts_insert (row_notMem_patch s j) {row s (j - 1)}
        (by simpa using hprev (by omega))
      rw [card_singleton] at this
      split_ifs at ih ⊢ <;> omega

/-- A symmetry of the honeycomb lattice: it takes `box s` and its full row to `box (s + 1)`. -/
private def turn (p : Vertex) : Vertex := ((1 - third p, -p.1.1), !p.2)

private lemma turn_injective : Function.Injective turn := fun p q h => by
  rcases p with ⟨p, _ | _⟩ <;> rcases q with ⟨q, _ | _⟩ <;>
    simp [turn, third] at h ⊢ <;> exact Prod.ext (by omega) (by omega)

private lemma contacts_le_image_turn (S : Finset Vertex) :
    contacts S ≤ contacts (S.image turn) := by
  refine card_le_card_of_injOn (fun e => (turn e.2, turn e.1)) (fun e he => ?_)
    fun e _ f _ h => ?_
  · obtain ⟨h, h1, h2, h3⟩ := mem_filter.1 he
    obtain ⟨hp, hq⟩ := mem_product.1 h
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_image_of_mem _ hq, mem_image_of_mem _ hp⟩, ?_⟩
    simp only [Rel, turn, third, h1, h2]
    refine ⟨rfl, rfl, ?_⟩
    rcases h3 with h3 | h3 | h3 <;> simp [h3] <;> omega
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (turn_injective h.2) (turn_injective h.1)

private lemma image_turn_patch {s : ℤ} (hs : 3 ≤ s) :
    (patch s (rowLength s)).image turn = box (s + 1) := by
  ext ⟨⟨x, y⟩, b⟩
  simp only [mem_image, patch, mem_union, mem_range]
  constructor
  · rintro ⟨⟨⟨u, v⟩, c⟩, h | ⟨j, hj, h⟩, hp⟩
    · have := mem_box.1 h
      rw [← hp, mem_box]
      cases c <;> simp [turn, third] at this ⊢ <;> omega
    · rw [← hp, ← h, mem_box]
      unfold rowLength at hj
      rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [turn, third, row, h] <;> omega
  · intro h
    have := mem_box.1 h
    refine ⟨((-y, x + y - if b then 1 else 0), !b), ?_, ?_⟩
    · by_cases hz : x = -(s / 6)
      · refine .inr ⟨2 * (-y + (s - 1) / 6).toNat + if b then 1 else 0, ?_, ?_⟩
        · unfold rowLength
          cases b <;> simp [third] at this ⊢ <;> omega
        · cases b <;> simp [third, row] at this ⊢ <;> omega
      · refine .inl (mem_box.2 ?_)
        cases b <;> simp [third] at this ⊢ <;> omega
    · cases b <;> simp [turn, third]; ring

/-- The number that `6 * #(box s)` lacks to be `s ^ 2`. -/
private def defect (s : ℤ) : ℤ :=
  if s % 6 = 0 then 0 else if s % 6 = 3 then 3 else if s % 2 = 0 then 4 else 7

private lemma box_spec (n : ℕ) : 3 * #(box (n + 3)) ≤ 2 * contacts (box (n + 3)) + (n + 3 : ℤ) ∧
    6 * (#(box (n + 3)) : ℤ) + defect (n + 3) = (n + 3 : ℤ) ^ 2 := by
  induction n with
  | zero =>
    have : #(box ((0 : ℕ) + 3)) = 1 := by decide
    rw [this]
    norm_num [defect]
  | succ n ih =>
    have hs : (3 : ℤ) ≤ n + 3 := by omega
    have h1 := contacts_patch hs ih.1 _ le_rfl
    have h2 := card_patch (n + 3) (rowLength (n + 3))
    have h3 := contacts_le_image_turn (patch (n + 3) (rowLength (n + 3)))
    have h4 := card_image_of_injective (patch (n + 3) (rowLength (n + 3))) turn_injective
    rw [image_turn_patch hs] at h3 h4
    have h5 : ((n + 1 : ℕ) + 3 : ℤ) = n + 3 + 1 := by push_cast; ring
    rw [h5]
    have h6 : 6 * (rowLength (n + 3) : ℤ) = 2 * (n + 3) + 1 + defect (n + 3) -
        defect (n + 3 + 1) := by
      unfold rowLength defect
      split_ifs <;> omega
    refine ⟨?_, by rw [h4, h2]; push_cast; linarith [ih.2]⟩
    have : rowLength (n + 3) % 2 = 1 := by unfold rowLength; omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h1
    omega

private lemma exists_cluster (n N : ℕ) (hN : 1 ≤ N) (hn : N ≤ #(box (n + 3))) :
    ∃ (S : Finset Vertex) (p : ℤ), #S = N ∧ 2 ≤ p ∧ 3 * N ≤ 2 * contacts S + p ∧
      (p - 2) ^ 2 < 6 * N := by
  induction n with
  | zero =>
    obtain ⟨h1, h2⟩ := box_spec 0
    have : #(box ((0 : ℕ) + 3)) = 1 := by decide
    refine ⟨_, 3, this.trans (by omega), by norm_num, ?_, ?_⟩
    · push_cast at h1 ⊢; omega
    · push_cast; omega
  | succ n ih =>
    by_cases h : N ≤ #(box (n + 3))
    · exact ih h
    have hs : (3 : ℤ) ≤ n + 3 := by omega
    obtain ⟨h1, h2⟩ := box_spec n
    have h4 := card_image_of_injective (patch (n + 3) (rowLength (n + 3))) turn_injective
    rw [image_turn_patch hs, card_patch] at h4
    rw [show ((n + 1 : ℕ) + 3 : ℤ) = n + 3 + 1 by push_cast; ring] at hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le h)
    have h5 := contacts_patch hs h1 j (by omega)
    rw [card_patch] at h5
    have hd : defect (n + 3) ≤ 7 := by unfold defect; split_ifs <;> omega
    refine ⟨patch (n + 3) j, n + 3 + if j % 2 = 0 then 2 else 1, card_patch _ _, ?_, ?_, ?_⟩
    · split_ifs <;> omega
    · rw [ite_eq_right (by omega)] at h5
      omega
    · push_cast
      split_ifs
      · nlinarith [show (2 : ℤ) ≤ j by omega]
      · nlinarith [show (1 : ℤ) ≤ j by omega]

end Lower

/-- `contacts S` counts the edges of the graph induced on `S`. -/
theorem contacts_eq_ncard (S : Finset Vertex) :
    contacts S = (graph.induce (S : Set Vertex)).edgeSet.ncard := by
  rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  have : Sym2.map Subtype.val '' (graph.induce (S : Set Vertex)).edgeSet =
      ({e ∈ S ×ˢ S | Rel e.1 e.2}.image fun e => s(e.1, e.2) : Finset (Sym2 Vertex)) := by
    ext e
    simp only [Set.mem_image, coe_image, coe_filter, mem_product, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨e, he, rfl⟩
      induction e with
      | mk p q =>
      rcases he with h | h
      · exact ⟨(p, q), ⟨⟨p.2, q.2⟩, h⟩, rfl⟩
      · exact ⟨(q, p), ⟨⟨q.2, p.2⟩, h⟩, Sym2.eq_swap⟩
    · rintro ⟨⟨p, q⟩, ⟨⟨hp, hq⟩, h⟩, rfl⟩
      exact ⟨s(⟨p, hp⟩, ⟨q, hq⟩), .inl h, rfl⟩
  rw [this, Set.ncard_coe_finset, card_image_of_injOn, contacts]
  rintro ⟨p, q⟩ h ⟨p', q'⟩ h' he
  have h1 := (mem_filter.1 h).2
  have h2 := (mem_filter.1 h').2
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd (h1.1.symm.trans h2.2.1) (by decide)

/-- **The largest number of edges among `N` vertices of the honeycomb lattice** is
`2 N - ⌈(N + √(6 N)) / 2⌉` (F. Harary, H. Harborth, 1976, Theorem 4, p. 4, for
connected sets). -/
theorem isGreatest_ncard_edgeSet_induce (N : ℕ) :
    IsGreatest {e | ∃ S : Finset Vertex, #S = N ∧
      (graph.induce (S : Set Vertex)).edgeSet.ncard = e}
      (2 * N - ⌈(N + √(6 * N)) / 2⌉₊) := by
  have upper : ∀ S : Finset Vertex, #S = N → contacts S ≤ 2 * N - ⌈(N + √(6 * N)) / 2⌉₊ := by
    rintro S rfl
    obtain ⟨h1, h2⟩ := six_mul_card_le_sq S
    have h3 : √(6 * #S) ≤ 3 * #S - 2 * contacts S := by
      refine Real.sqrt_le_iff.2 ⟨sub_nonneg.2 (by exact_mod_cast h1), ?_⟩
      zify [h1] at h2
      exact_mod_cast h2
    have : ⌈(#S + √(6 * #S)) / 2⌉₊ ≤ 2 * #S - contacts S :=
      Nat.ceil_le.2 (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)
    omega
  refine ⟨?_, by rintro _ ⟨S, hS, rfl⟩; exact contacts_eq_ncard S ▸ upper S hS⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨∅, rfl, by rw [← contacts_eq_ncard]; simp [contacts]⟩
  obtain ⟨S, p, hS, hp, h1, h2⟩ := exists_cluster (6 * N) N hN (by
    have := (box_spec (6 * N)).2
    have hd : defect ((6 * N : ℕ) + 3) ≤ 7 := by unfold defect; split_ifs <;> omega
    zify; push_cast at *; nlinarith)
  refine ⟨S, hS, contacts_eq_ncard S ▸ (upper S hS).antisymm ?_⟩
  have h3 : (p - 2 : ℝ) < √(6 * N) :=
    (Real.lt_sqrt (by exact_mod_cast (by omega : (0 : ℤ) ≤ p - 2))).2 (by exact_mod_cast h2)
  have h4 := (six_mul_card_le_sq S).1
  have : 2 * N - contacts S ≤ ⌈(N + √(6 * N)) / 2⌉₊ := by
    have h5 : ((2 * N - contacts S - 1 : ℤ) : ℝ) < ⌈(N + √(6 * N)) / 2⌉₊ := by
      refine lt_of_lt_of_le ?_ (Nat.le_ceil _)
      have : (3 * N : ℝ) ≤ 2 * contacts S + p := by exact_mod_cast h1
      push_cast
      linarith
    have h6 : (2 * N - contacts S - 1 : ℤ) < ⌈(N + √(6 * N)) / 2⌉₊ := by exact_mod_cast h5
    omega
  omega

/-- **The largest number of edges among `2 n` vertices of the honeycomb lattice** is
`3 n - ⌈√(3 n)⌉`. -/
theorem isGreatest_ncard_edgeSet_induce_two_mul (n : ℕ) :
    IsGreatest {e | ∃ S : Finset Vertex, #S = 2 * n ∧
      (graph.induce (S : Set Vertex)).edgeSet.ncard = e} (3 * n - ⌈√(3 * n)⌉₊) := by
  have h : ((2 * n : ℕ) + √(6 * (2 * n : ℕ))) / 2 = √(3 * n) + n := by
    rw [show (6 * (2 * n : ℕ) : ℝ) = 2 ^ 2 * (3 * n) by push_cast; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    push_cast
    ring
  have := isGreatest_ncard_edgeSet_induce (2 * n)
  rwa [h, Nat.ceil_add_natCast (by positivity),
    show 2 * (2 * n) - (⌈√(3 * n)⌉₊ + n) = 3 * n - ⌈√(3 * n)⌉₊ by omega] at this

end Honeycomb
