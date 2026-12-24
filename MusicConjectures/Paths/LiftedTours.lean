module

public import MusicConjectures.Paths.WrapLayers
public import Mathlib.Tactic.Module

/-!
# Tours modulo a step, and exchanges with that step

Let `s` be an element of order `m` in a commutative group. A closed walk of `d` places modulo the
multiples of `s` that meets every class once is a `Tour`: a sequence `p` with
`p (i + d) = p i + c s`. The places `p i + y s` (`pt`) form a grid of `d` columns of `m` places, and
the tour, moved by all multiples of `s`, is a bundle of `gcd c m` closed tours (`graph`).

An exchange on the square of the columns `i, i + 1` and the heights `y, y + 1` gives two edges of
the bundle for two edges of `s`. `Cut` says when a set of squares can be used together.

* `Cut.encard_eq`: every place gives as many edges as it takes.
* **`isHamiltonDecomposableInto_of_cuts`**: two bundles, each with its exchanges; if what results is
  connected three times, there are three Hamilton cycles.

The lifting of Hamilton cycles of a quotient is that of C. Fan, D. R. Lick and J. Liu, Discrete
Math. 158 (1996) 49–62, Section 3 pp. 55–61, who call the graph of a bundle and the step `s` a
pseudo-Cartesian product, and of J. Liu, Discrete Math. 131 (1994) 163–171.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers

variable {A : Type*} [AddCommGroup A] {s : A} {m d : ℕ} {c : ℤ} {p : ℤ → A}

/-- The place at height `y` in the column `i`. -/
def pt (s : A) (p : ℤ → A) (i y : ℤ) : A := p i + y • s

/-- A closed walk modulo the multiples of `s` that meets every class once. -/
structure Tour (s : A) (m d : ℕ) (p : ℤ → A) (c : ℤ) : Prop where
  order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y
  shift : ∀ i, p (i + d) = p i + c • s
  surj : ∀ x, ∃ i y, x = pt s p i y
  inj : ∀ {i y i' y'}, pt s p i y = pt s p i' y' → (d : ℤ) ∣ i - i'

theorem pt_add (i y : ℤ) : pt s p i y + s = pt s p i (y + 1) := by
  simp only [pt, add_smul, one_smul, add_assoc]

theorem pt_sub (i y : ℤ) : pt s p i y - s = pt s p i (y - 1) := by
  simp only [pt, sub_smul, one_smul, add_sub_assoc]

namespace Tour

variable (T : Tour s m d p c)
include T

theorem shift_nat (n : ℕ) (i : ℤ) : p (i + n * d) = p i + (n * c) • s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show i + ((n + 1 : ℕ) : ℤ) * d = i + n * d + d by push_cast; ring, T.shift, ih, add_assoc,
      ← add_smul]
    congr 2; push_cast; ring

theorem shift_int (n i : ℤ) : p (i + n * d) = p i + (n * c) • s := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact T.shift_nat k i
  · have h := T.shift_nat k (i + -(k : ℤ) * d)
    rw [show i + -(k : ℤ) * d + k * d = i by ring] at h
    rw [h, add_assoc, ← add_smul]; simp

theorem pt_shift (n i y : ℤ) : pt s p (i + n * d) y = pt s p i (y + n * c) := by
  rw [pt, T.shift_int, pt, add_assoc, ← add_smul, add_comm (n * c)]

theorem pt_eq {i y y' : ℤ} : pt s p i y = pt s p i y' ↔ (m : ℤ) ∣ y - y' := by
  rw [pt, pt, add_right_inj, ← sub_eq_zero, ← sub_smul, T.order]

theorem pt_move {i y i' y' : ℤ} (h : pt s p i y = pt s p i' y') (k : ℤ) :
    pt s p (i + k) y = pt s p (i' + k) y' := by
  obtain ⟨n, hn⟩ := T.inj h
  obtain rfl : i = i' + n * d := by linarith
  rw [T.pt_shift, T.pt_eq] at h
  rw [show i' + n * d + k = i' + k + n * d by ring, T.pt_shift, T.pt_eq]
  exact h

theorem pt_ne (hd : 3 ≤ d) (i y y' : ℤ) {k : ℤ} (hk : k ≠ 0) (h1 : -2 ≤ k) (h2 : k ≤ 2) :
    pt s p (i + k) y ≠ pt s p i y' := fun h => by
  have h := T.inj h
  rw [add_sub_cancel_left] at h
  rcases lt_or_gt_of_ne hk with h' | h'
  · have := Int.le_of_dvd (by omega) ((Int.dvd_neg).2 h); omega
  · have := Int.le_of_dvd h' h; omega

theorem move (a : ℤ) : Tour s m d (fun i => p (i + a)) c where
  order := T.order
  shift i := by rw [← T.shift]; congr 1; ring
  surj x := by
    obtain ⟨i, y, rfl⟩ := T.surj x
    exact ⟨i - a, y, by simp [pt]⟩
  inj {i y i' y'} h := by simpa using T.inj (i := i + a) (i' := i' + a) h

theorem lift (h : ℤ) : Tour s m d (fun i => p i + h • s) c where
  order := T.order
  shift i := by rw [T.shift, add_right_comm]
  surj x := by
    obtain ⟨i, y, rfl⟩ := T.surj x
    exact ⟨i, y - h, by simp only [pt]; module⟩
  inj {i y i' y'} h' := T.inj (y := h + y) (y' := h + y') (by
    simpa only [pt, add_smul, add_assoc] using h')

theorem flip : Tour s m d (fun i => p (-i)) (-c) where
  order := T.order
  shift i := by
    have := T.shift (-(i + d))
    rw [show -(i + (d : ℤ)) + d = -i by ring] at this
    rw [this]; module
  surj x := by
    obtain ⟨i, y, rfl⟩ := T.surj x
    exact ⟨-i, y, by simp [pt]⟩
  inj {i y i' y'} h := by
    have := T.inj (i := -i) (i' := -i') h
    rw [← Int.dvd_neg]; convert this using 1; ring

end Tour

/-- The edges of the tour, moved by all multiples of `s`. -/
def graph (s : A) (p : ℤ → A) : SimpleGraph A :=
  fromRel fun x x' => ∃ i y, x = pt s p i y ∧ x' = pt s p (i + 1) y

/-- The edges of the tour on the squares `S`. -/
def rungs (s : A) (p : ℤ → A) (S : ℤ → ℤ → Prop) : SimpleGraph A :=
  fromRel fun x x' => ∃ i y, (S i y ∨ S i (y - 1)) ∧ x = pt s p i y ∧ x' = pt s p (i + 1) y

/-- The edges of the step `s` on the squares `S`. -/
def posts (s : A) (p : ℤ → A) (S : ℤ → ℤ → Prop) : SimpleGraph A :=
  fromRel fun x x' => ∃ i y, (S i y ∨ S (i - 1) y) ∧ x = pt s p i y ∧ x' = pt s p i (y + 1)

theorem graph_move (a : ℤ) : graph s (fun i => p (i + a)) = graph s p := by
  have : ∀ x x', (∃ i y, x = pt s (fun i => p (i + a)) i y ∧ x' = pt s (fun i => p (i + a)) (i + 1)
      y)
      ↔ ∃ i y, x = pt s p i y ∧ x' = pt s p (i + 1) y := fun x x' => by
    constructor
    · rintro ⟨i, y, rfl, rfl⟩
      exact ⟨i + a, y, rfl, by simp only [pt]; congr 2; ring⟩
    · rintro ⟨i, y, rfl, rfl⟩
      exact ⟨i - a, y, by simp [pt], by simp only [pt]; congr 2; ring⟩
  simp only [graph, this]

theorem graph_lift (h : ℤ) : graph s (fun i => p i + h • s) = graph s p := by
  have : ∀ x x', (∃ i y, x = pt s (fun i => p i + h • s) i y ∧
      x' = pt s (fun i => p i + h • s) (i + 1) y)
      ↔ ∃ i y, x = pt s p i y ∧ x' = pt s p (i + 1) y := fun x x' => by
    constructor
    · rintro ⟨i, y, rfl, rfl⟩
      exact ⟨i, h + y, by simp only [pt]; module, by simp only [pt]; module⟩
    · rintro ⟨i, y, rfl, rfl⟩
      exact ⟨i, y - h, by simp only [pt]; module, by simp only [pt]; module⟩
  simp only [graph, this]

theorem graph_flip : graph s (fun i => p (-i)) = graph s p := by
  have : ∀ x x', (∃ i y, x = pt s (fun i => p (-i)) i y ∧ x' = pt s (fun i => p (-i)) (i + 1) y)
      ↔ ∃ i y, x' = pt s p i y ∧ x = pt s p (i + 1) y := fun x x' => by
    constructor
    · rintro ⟨i, y, rfl, rfl⟩
      exact ⟨-(i + 1), y, rfl, by simp only [pt]; congr 2; ring⟩
    · rintro ⟨i, y, rfl, rfl⟩
      exact ⟨-(i + 1), y, by simp [pt], by simp only [pt]; congr 2; ring⟩
  ext x x'
  simp only [graph, fromRel_adj, this]
  rw [or_comm]

/-- The squares `S` can be used together: `S` does not depend on how a place is written, and no two
squares share an edge. -/
structure Cut (s : A) (p : ℤ → A) (S : ℤ → ℤ → Prop) : Prop where
  sat : ∀ {i y i' y'}, pt s p i y = pt s p i' y' → S i y → S i' y'
  up : ∀ i y, S i y → ¬ S i (y + 1)
  side : ∀ i y, S i y → ¬ S (i + 1) y

section adj

variable (T : Tour s m d p c) (hd : 3 ≤ d) (hm : 3 ≤ m) {S : ℤ → ℤ → Prop} (H : Cut s p S)

include T hd in
theorem graph_adj {i y : ℤ} {w : A} : (graph s p).Adj (pt s p i y) w ↔
    w = pt s p (i + 1) y ∨ w = pt s p (i - 1) y := by
  rw [graph, fromRel_adj]
  constructor
  · rintro ⟨-, ⟨j, z, h, rfl⟩ | ⟨j, z, rfl, h⟩⟩
    · exact Or.inl (T.pt_move h 1).symm
    · have := T.pt_move h (-1)
      rw [add_neg_cancel_right] at this
      exact Or.inr this.symm
  · rintro (rfl | rfl)
    · exact ⟨(T.pt_ne hd i y y one_ne_zero (by omega) (by omega)).symm, Or.inl ⟨i, y, rfl, rfl⟩⟩
    · exact ⟨(T.pt_ne hd i y y (k := -1) (by omega) (by omega) (by omega)).symm,
        Or.inr ⟨i - 1, y, rfl, by rw [sub_add_cancel]⟩⟩

include T hd H in
theorem rungs_adj {i y : ℤ} {w : A} : (rungs s p S).Adj (pt s p i y) w ↔
    (S i y ∨ S i (y - 1)) ∧ w = pt s p (i + 1) y ∨
      (S (i - 1) y ∨ S (i - 1) (y - 1)) ∧ w = pt s p (i - 1) y := by
  have low : ∀ {i y i' y'}, pt s p i y = pt s p i' y' → pt s p i (y - 1) = pt s p i' (y' - 1) :=
    fun h => by rw [← pt_sub, ← pt_sub, h]
  rw [rungs, fromRel_adj]
  constructor
  · rintro ⟨-, ⟨j, z, h', h, rfl⟩ | ⟨j, z, h', rfl, h⟩⟩
    · exact Or.inl ⟨h'.imp (H.sat h.symm) (H.sat (low h.symm)), (T.pt_move h 1).symm⟩
    · have := T.pt_move h (-1)
      rw [add_neg_cancel_right] at this
      exact Or.inr ⟨h'.imp (H.sat this.symm) (H.sat (low this.symm)), this.symm⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨(T.pt_ne hd i y y one_ne_zero (by omega) (by omega)).symm, Or.inl ⟨i, y, h, rfl, rfl⟩⟩
    · exact ⟨(T.pt_ne hd i y y (k := -1) (by omega) (by omega) (by omega)).symm,
        Or.inr ⟨i - 1, y, h, rfl, by rw [sub_add_cancel]⟩⟩

include T hm in
theorem pt_up_ne (i y : ℤ) {k : ℤ} (hk : k ≠ 0) (h1 : -2 ≤ k) (h2 : k ≤ 2) :
    pt s p i (y + k) ≠ pt s p i y := fun h => by
  rw [T.pt_eq, add_sub_cancel_left] at h
  rcases lt_or_gt_of_ne hk with h' | h'
  · have := Int.le_of_dvd (by omega) ((Int.dvd_neg).2 h); omega
  · have := Int.le_of_dvd h' h; omega

include T hm H in
theorem posts_adj {i y : ℤ} {w : A} : (posts s p S).Adj (pt s p i y) w ↔
    (S i y ∨ S (i - 1) y) ∧ w = pt s p i (y + 1) ∨
      (S i (y - 1) ∨ S (i - 1) (y - 1)) ∧ w = pt s p i (y - 1) := by
  rw [posts, fromRel_adj]
  constructor
  · rintro ⟨-, ⟨j, z, h', h, rfl⟩ | ⟨j, z, h', rfl, h⟩⟩
    · exact Or.inl ⟨h'.imp (H.sat h.symm) (H.sat (T.pt_move h.symm (-1))),
        by rw [← pt_add, ← pt_add, h]⟩
    · have : pt s p j z = pt s p i (y - 1) := by rw [← pt_sub, h, pt_sub, add_sub_cancel_right]
      exact Or.inr ⟨h'.imp (H.sat this) (H.sat (T.pt_move this (-1))), this⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨(pt_up_ne T hm i y one_ne_zero (by omega) (by omega)).symm,
        Or.inl ⟨i, y, h, rfl, rfl⟩⟩
    · exact ⟨(pt_up_ne T hm i y (k := -1) (by omega) (by omega) (by omega)).symm,
        Or.inr ⟨i, y - 1, h, rfl, by rw [sub_add_cancel]⟩⟩

include T hd hm H in
/-- Every place gives as many edges of the tour as it takes of the step `s`. -/
theorem Cut.encard_eq (v : A) :
    ((rungs s p S).neighborSet v).encard = ((posts s p S).neighborSet v).encard := by
  obtain ⟨i, y, rfl⟩ := T.surj v
  have a1 := fun w => rungs_adj T hd H (i := i) (y := y) (w := w)
  have a2 := fun w => posts_adj T hm H (i := i) (y := y) (w := w)
  have e1 : pt s p (i + 1) y ≠ pt s p (i - 1) y := by
    have := T.pt_ne hd (i - 1) y y (k := 2) (by omega) (by omega) (by omega)
    rwa [show i - 1 + 2 = i + 1 by ring] at this
  have e2 : pt s p i (y + 1) ≠ pt s p i (y - 1) := by
    have := pt_up_ne T hm i (y - 1) (k := 2) (by omega) (by omega) (by omega)
    rwa [show y - 1 + 2 = y + 1 by ring] at this
  have u1 := H.up i (y - 1)
  have u2 := H.up (i - 1) (y - 1)
  have u3 := H.side (i - 1) y
  have u4 := H.side (i - 1) (y - 1)
  rw [sub_add_cancel] at u1 u2 u3 u4
  have key : ∀ {G : SimpleGraph A} {v u w : A} {P Q : Prop}, u ≠ w →
      (∀ x, G.Adj v x ↔ P ∧ x = u ∨ Q ∧ x = w) → (G.neighborSet v).encard =
        (open Classical in (if P then 1 else 0) + if Q then 1 else 0) := by
    intro G v u w P Q huw h
    by_cases hP : P <;> by_cases hQ : Q <;> simp only [hP, hQ, true_and, false_and, or_false,
      false_or, or_self, ite_true, ite_false] at h ⊢
    · rw [show G.neighborSet v = {u, w} from Set.ext h, Set.encard_pair huw]; rfl
    · rw [show G.neighborSet v = {u} from Set.ext h, Set.encard_singleton]; rfl
    · rw [show G.neighborSet v = {w} from Set.ext h, Set.encard_singleton]; rfl
    · rw [show G.neighborSet v = ∅ from Set.ext h, Set.encard_empty]; rfl
  rw [key e1 a1, key e2 a2]
  by_cases h1 : S i y <;> by_cases h2 : S i (y - 1) <;> by_cases h3 : S (i - 1) y <;>
    by_cases h4 : S (i - 1) (y - 1) <;> simp_all

theorem rungs_le : rungs s p S ≤ graph s p := by
  intro x x' h
  rw [rungs, fromRel_adj] at h
  rw [graph, fromRel_adj]
  refine ⟨h.1, h.2.imp ?_ ?_⟩ <;> rintro ⟨i, y, -, h⟩ <;> exact ⟨i, y, h⟩

theorem step_adj {x y : A} (hs : s ≠ 0) :
    (circulantGraph {s}).Adj x y ↔ y = x + s ∨ y = x - s := by
  rw [circulantGraph_adj]
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, h | h⟩
    · right; rw [← h]; abel
    · left; rw [← h]; abel
  · rintro (rfl | rfl)
    · exact ⟨by simpa using hs, Or.inr (by abel)⟩
    · exact ⟨fun h => hs (sub_eq_self.1 h.symm), Or.inl (by abel)⟩

include T hm in
theorem Tour.step_ne : s ≠ 0 := by
  rintro rfl
  have := Int.le_of_dvd one_pos ((T.order 1).1 (by simp))
  omega

include T hm in
theorem posts_le : posts s p S ≤ circulantGraph {s} := by
  intro x x' h
  rw [posts, fromRel_adj] at h
  rw [step_adj (T.step_ne hm)]
  rcases h with ⟨-, ⟨i, y, -, rfl, rfl⟩ | ⟨i, y, -, rfl, rfl⟩⟩
  · left; rw [pt_add]
  · right; rw [pt_sub, add_sub_cancel_right]

include T hd hm in
theorem disjoint_step : Disjoint (graph s p) (circulantGraph {s}) := by
  rw [disjoint_left]
  intro x x' h h'
  obtain ⟨i, y, rfl⟩ := T.surj x
  rw [graph_adj T hd] at h
  rw [step_adj (T.step_ne hm), pt_add, pt_sub] at h'
  rcases h with rfl | rfl <;> rcases h' with h' | h'
  · exact T.pt_ne hd _ _ _ one_ne_zero (by omega) (by omega) h'
  · exact T.pt_ne hd _ _ _ one_ne_zero (by omega) (by omega) h'
  · exact T.pt_ne hd i _ _ (k := -1) (by omega) (by omega) (by omega) h'
  · exact T.pt_ne hd i _ _ (k := -1) (by omega) (by omega) (by omega) h'

include T hd in
theorem encard_graph (v : A) : ((graph s p).neighborSet v).encard = 2 := by
  obtain ⟨i, y, rfl⟩ := T.surj v
  have := T.pt_ne hd (i - 1) y y (k := 2) (by omega) (by omega) (by omega)
  rw [show i - 1 + 2 = i + 1 by ring] at this
  rw [show (graph s p).neighborSet (pt s p i y) = {pt s p (i + 1) y, pt s p (i - 1) y} from
    Set.ext fun w => graph_adj T hd, Set.encard_pair this]

include T hm in
theorem encard_step (v : A) : ((circulantGraph {s}).neighborSet v).encard = 2 := by
  obtain ⟨i, y, rfl⟩ := T.surj v
  have := pt_up_ne T hm i (y - 1) (k := 2) (by omega) (by omega) (by omega)
  rw [show y - 1 + 2 = y + 1 by ring] at this
  rw [show (circulantGraph {s}).neighborSet (pt s p i y) = {pt s p i (y + 1), pt s p i (y - 1)} from
    Set.ext fun w => by
      rw [mem_neighborSet, step_adj (T.step_ne hm), pt_add, pt_sub]; rfl, Set.encard_pair this]

end adj

/-- **Two bundles and their exchanges.** -/
theorem isHamiltonDecomposableInto_of_cuts [Finite A] {q : ℤ → A} {c' : ℤ}
    (T : Tour s m d p c) (T' : Tour s m d q c') (hd : 3 ≤ d) (hm : 3 ≤ m) {S S' : ℤ → ℤ → Prop}
    (H : Cut s p S) (H' : Cut s q S') {G : SimpleGraph A} (D : Disjoint (graph s p) (graph s q))
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) (D' : Disjoint (posts s p S) (posts s q
        S'))
    (c₁ : (graph s p \ rungs s p S ⊔ posts s p S).Connected)
    (c₂ : (graph s q \ rungs s q S' ⊔ posts s q S').Connected)
    (c₃ : ((circulantGraph {s} \ posts s p S ⊔ rungs s p S) \ posts s q S' ⊔ rungs s q
        S').Connected) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  set F : SimpleGraph A := circulantGraph {s}
  set F' := F \ posts s p S ⊔ rungs s p S
  have dF := disjoint_step T hd hm
  have dF' := disjoint_step T' hd hm
  have l1 : rungs s p S ≤ graph s p := rungs_le
  have l1' : rungs s q S' ≤ graph s q := rungs_le
  have l2 : posts s p S ≤ F := posts_le T hm
  have l2' : posts s q S' ≤ F := posts_le T' hm
  have l3 : posts s q S' ≤ F' := fun x y h => Or.inl ⟨l2' h, fun h' => (disjoint_left.1 D') _ _ h'
      h⟩
  have dq : Disjoint (graph s q) F' := by
    rw [disjoint_left] at D dF' ⊢
    rintro x y h (h' | h')
    · exact dF' _ _ h h'.1
    · exact D _ _ (l1 h') h
  have e1 := sup_exchange l1 l2
  have e2 := sup_exchange l1' l3
  have dp := disjoint_exchange dF l1 l2
  have dK : Disjoint (graph s p \ rungs s p S ⊔ posts s p S) (graph s q ⊔ F') := by
    rw [disjoint_left] at D dF' dp ⊢
    rintro x y h (h' | h')
    · rcases h with h | h
      · exact D _ _ h.1 h'
      · exact dF' _ _ h' (l2 h)
    · exact dp _ _ h h'
  refine isHamiltonDecomposableInto_three
    (fun v => (encard_exchange dF l1 l2 v (H.encard_eq T hd hm v)).trans (encard_graph T hd v))
    (fun v => (encard_exchange dq l1' l3 v (H'.encard_eq T' hd hm v)).trans (encard_graph T' hd v))
    (fun v => (encard_exchange dq.symm l3 l1' v (H'.encard_eq T' hd hm v).symm).trans
      ((encard_exchange dF.symm l2 l1 v (H.encard_eq T hd hm v).symm).trans (encard_step T hm v)))
    (dK.mono_right (e2 ▸ le_sup_left)) (dK.mono_right (e2 ▸ le_sup_right))
    (disjoint_exchange dq l1' l3) (fun x y => ?_) c₁ c₂ c₃
  have h1 : (graph s p \ rungs s p S ⊔ posts s p S).Adj x y ∨ F'.Adj x y ↔
      (graph s p).Adj x y ∨ F.Adj x y := by rw [← sup_adj, ← sup_adj, e1]
  have h2 : (graph s q \ rungs s q S' ⊔ posts s q S').Adj x y ∨
      (F' \ posts s q S' ⊔ rungs s q S').Adj x y ↔ (graph s q).Adj x y ∨ F'.Adj x y := by
    rw [← sup_adj, ← sup_adj, e2]
  rw [← hG, h2, or_left_comm, h1, sup_adj, sup_adj, or_left_comm, or_assoc]

end LiftedTours
