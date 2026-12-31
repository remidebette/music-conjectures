module

public import MusicConjectures.Paths.JoinedSheet

/-!
# Squares on a sheet with an odd number of rows

The pattern for `JoinedSheet.lean` when the number `g` of rows is odd, 3 or more, and the number `h`
of circles of `a` is 5 or more. `RowSheet.oddB` gives the squares of `b` and `RowSheet.oddC` those
of `c`. The first join the rows in a stack of `g - 1` squares, and so do the second. The two stacks
leave the circles of `a` in the columns from 5 on apart; the other squares of `c` join them, one
after the other.

The pattern was found by a computer search over small `g` and `h`; the proof is for all of them.
-/

@[expose] public section

namespace LiftedTours.RowSheet

variable {g h q t : ℕ}

/-- The squares of `b`: one between each row and the next, in the columns 0 and 1 in turn. -/
def oddB (g : ℕ) (j k : ℕ) : Prop := j + 1 < g ∧ k = j % 2

/-- The squares of `c`: one between each row and the next, in the columns 2 and 3 in turn, then in
the columns from 4 to `h - 2`, in turn between the last row and the first and between the last
two. -/
def oddC (g h : ℕ) (j k : ℕ) : Prop :=
  j + 1 < g ∧ k = 2 + j % 2 ∨ 4 ≤ k ∧ k + 2 ≤ h ∧ (j + 1 = g ∧ k % 2 = 0 ∨ j + 2 = g ∧ k % 2 = 1)

theorem odd_apart (g3 : 3 ≤ g) (odd : g % 2 = 1) (h5 : 5 ≤ h) (hq : h ∣ q) (ht : h ∣ t)
    (q0 : 0 < q) : Apart g (q := q) t (On (oddB g)) (On (oddC g h)) ∧
      Apart g (q := q) t (On (oddC g h)) (On (oddB g)) := by
  constructor <;> refine apart_of (h := h) (fun j k => ?_) (fun j k => ?_) hq ht q0
    fun j hj k => ?_ <;> simp only [oddB, oddC, after]
  all_goals (try split_ifs) <;> omega

section

variable {R : ℕ × ℕ → ℕ × ℕ → Prop} (eq : Equivalence R)
include eq

/-- Steps in a row, one after the other. -/
theorem arc {j u v : ℕ} (le : u ≤ v) (H : ∀ k, u ≤ k → k < v → R (j, k) (j, k + 1)) :
    R (j, u) (j, v) := by
  induction v, le using Nat.le_induction with
  | base => exact eq.refl _
  | succ v le ih => exact eq.trans (ih fun k h h' => H k h (by omega)) (H v le (by omega))

/-- Steps up a column, one after the other. -/
theorem climb {k u v : ℕ} (le : u ≤ v) (H : ∀ j, u ≤ j → j < v → R (j, k) (j + 1, k)) :
    R (u, k) (v, k) := by
  induction v, le using Nat.le_induction with
  | base => exact eq.refl _
  | succ v le ih => exact eq.trans (ih fun k h h' => H k h (by omega)) (H v le (by omega))

end

theorem odd_joins_b [NeZero q] (g3 : 3 ≤ g) (h5 : 5 ≤ h) (hq : t + h ≤ q) :
    JoinsRows g (q := q) t (On (oddB g)) := by
  refine joinsRows_of (h := h) (fun j k => by unfold oddB; omega) hq
    fun R eq turn along up last => ?_
  have tr := @eq.trans
  have sy := @eq.symm
  unfold oddB at along up last
  -- each row from 2 on, back to 0
  have row : ∀ j < g, R (j, 2) (j, 0) := fun j hj =>
    tr (arc eq (v := q) (by omega) fun k h1 h2 => along j hj k h2 (by omega) (by omega) (by omega))
      (turn j)
  have one : ∀ j < g, R (0, 1) (j, 1) := fun j hj => climb eq (by omega) fun i _ hi => by
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · exact (up i 0 (by omega) (by omega)).2
    · exact (up i 1 (by omega) (by omega)).1
  have zero : ∀ j < g, R (0, 0) (j, 0) := by
    intro j hj
    refine climb eq (by omega) fun i _ hi => ?_
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · exact (up i 0 (by omega) (by omega)).1
    · exact tr (sy (row i (by omega))) (tr (up i 1 (by omega) (by omega)).2 (row _ (by omega)))
  have first : R (0, 1) (0, 2) := along 0 (by omega) 1 (by omega) (by omega) (by omega) (by omega)
  have all1 : R (0, 0) (0, 1) := tr (sy (row 0 (by omega))) (sy first)
  intro j hj k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | h2
  · exact zero j hj
  · exact tr all1 (one j hj)
  · refine tr (zero j hj) (sy (tr (arc eq (v := q) (by omega) fun k' h1 h2 =>
      along j hj k' h2 (by omega) (by omega) (by omega)) (turn j)))

theorem odd_joins_c [NeZero q] (g3 : 3 ≤ g) (odd : g % 2 = 1) (h5 : 5 ≤ h) (hq : t + h ≤ q) :
    JoinsRows g (q := q) t (On (oddC g h)) := by
  refine joinsRows_of (h := h) (fun j k => by unfold oddC; omega) hq
    fun R eq turn along up last => ?_
  have tr := @eq.trans
  have sy := @eq.symm
  unfold oddC at along up last
  have low : ∀ j < g, R (j, 0) (j, 2) := fun j hj =>
    arc eq (by omega) fun k h1 h2 => along j hj k (by omega) (by omega) (by omega) (by omega)
  have three : ∀ j < g, R (0, 3) (j, 3) := fun j hj => climb eq (by omega) fun i _ hi => by
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · exact (up i 2 (by omega) (by omega)).2
    · exact (up i 3 (by omega) (by omega)).1
  -- the rows between, from 4 on
  have high : ∀ j < g, 1 ≤ j → j + 2 < g → R (j, 4) (j, 0) := fun j hj h1 h2 =>
    tr (arc eq (v := q) (by omega) fun k h3 h4 => along j hj k h4 (by omega) (by omega) (by omega))
      (turn j)
  have two : ∀ j, j + 1 < g → R (0, 2) (j, 2) := fun j hj => climb eq (by omega) fun i _ hi => by
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · exact (up i 2 (by omega) (by omega)).1
    · exact tr (sy (low i (by omega))) (tr (sy (high i (by omega) (by omega) (by omega)))
        (tr (up i 3 (by omega) (by omega)).2 (tr (high _ (by omega) (by omega) (by omega))
          (low _ (by omega)))))
  -- the ends of the last rows
  have end1 : ∀ j, g ≤ j + 2 → j < g → R (j, h - 1) (j, 0) := fun j h1 h2 =>
    tr (arc eq (v := q) (by omega) fun k h3 h4 => along j h2 k h4 (by omega) (by omega) (by omega))
      (turn j)
  have end0 : R (0, t + h - 1) (0, 0) :=
    tr (arc eq (v := q) (by omega) fun k h3 h4 =>
      along 0 (by omega) k h4 (by omega) (by omega) (by omega)) (turn 0)
  obtain ⟨i, rfl⟩ : ∃ i, g = i + 2 := ⟨g - 2, by omega⟩
  -- the columns between, up through three rows
  have strand : ∀ k, 4 ≤ k → k + 2 ≤ h → R (i, k) (i + 1, k) ∧ R (i + 1, k) (0, t + k) := by
    intro k h1 h2
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · have h3 := (up i (k - 1) (by omega) (by omega)).2
      rw [Nat.sub_add_cancel (by omega)] at h3
      exact ⟨h3, (last (i + 1) k (by omega) (by omega)).1⟩
    · have h3 := (last (i + 1) (k - 1) (by omega) (by omega)).2
      rw [show t + (k - 1) + 1 = t + k by omega, Nat.sub_add_cancel (by omega)] at h3
      exact ⟨(up i k (by omega) (by omega)).1, h3⟩
  have beside : ∀ k, 4 ≤ k → k + 2 ≤ h → k % 2 = 0 → R (i, k) (i, k + 1) := fun k h1 h2 e =>
    along i (by omega) k (by omega) (by omega) (by omega) (by omega)
  have beside' : ∀ k, 4 ≤ k → k + 2 ≤ h → k % 2 = 1 → R (0, t + k) (0, t + k + 1) :=
    fun k h1 h2 e => along 0 (by omega) (t + k) (by omega) (by omega) (by omega) (by omega)
  have snake : ∀ k, 4 ≤ k → k + 2 ≤ h → R (0, t + 4) (0, t + k) := by
    intro k h1
    induction k, h1 using Nat.le_induction with
    | base => exact fun _ => eq.refl _
    | succ k h1 ih =>
      intro h2
      refine tr (ih (by omega)) ?_
      rcases Nat.mod_two_eq_zero_or_one k with e | e
      · obtain ⟨a1, a2⟩ := strand k h1 (by omega)
        obtain ⟨b1, b2⟩ := strand (k + 1) (by omega) (by omega)
        exact tr (sy (tr a1 a2)) (tr (beside k h1 (by omega) e) (tr b1 b2))
      · exact beside' k h1 (by omega) e
  have z2 : R (0, 0) (0, 2) := low 0 (by omega)
  -- column 3
  have z3 : R (0, 0) (0, 3) := by
    rcases Nat.lt_or_ge h 6 with h6 | h6
    · exact sy (tr (arc eq (v := q) (by omega) fun k h3 h4 =>
        along 0 (by omega) k h4 (by omega) (by omega) (by omega)) (turn 0))
    · have s := snake (h - 2) (by omega) (by omega)
      refine sy (tr (arc eq (v := t + 4) (by omega) fun k h3 h4 =>
        along 0 (by omega) k (by omega) (by omega) (by omega) (by omega)) (tr s ?_))
      rcases Nat.mod_two_eq_zero_or_one h with e | e
      · obtain ⟨a1, a2⟩ := strand (h - 2) (by omega) (by omega)
        have b := beside (h - 2) (by omega) (by omega) (by omega)
        rw [show h - 2 + 1 = h - 1 by omega] at b
        exact tr (sy (tr a1 a2)) (tr b (tr (end1 i (by omega) (by omega))
          (tr (low i (by omega)) (tr (sy (two i (by omega))) (sy z2)))))
      · have b := beside' (h - 2) (by omega) (by omega) (by omega)
        rw [show t + (h - 2) + 1 = t + h - 1 by omega] at b
        exact tr b end0
  have zs : ∀ k, 4 ≤ k → k + 2 ≤ h → R (0, 0) (0, t + k) := fun k h1 h2 =>
    tr z3 (tr (arc eq (v := t + 4) (by omega) fun k h3 h4 =>
      along 0 (by omega) k (by omega) (by omega) (by omega) (by omega)) (snake k h1 h2))
  have z0 : ∀ j < i + 2, R (0, 0) (j, 0) := by
    intro j hj
    rcases (by omega : j + 1 < i + 2 ∨ j = i + 1) with h1 | rfl
    · exact tr z2 (tr (two j h1) (sy (low j hj)))
    · exact tr z3 (tr (three _ hj) (sy (arc eq (by omega) fun k h1 h2 =>
        along _ hj k (by omega) (by omega) (by omega) (by omega))))
  intro j hj k hk
  rcases (by omega : k ≤ 2 ∨ k = 3 ∨ 4 ≤ k) with h1 | rfl | h1
  · exact tr (z0 j hj) (arc eq (by omega) fun k h1 h2 =>
      along j hj k (by omega) (by omega) (by omega) (by omega))
  · exact tr z3 (three j hj)
  rcases (by omega : j = 0 ∨ 1 ≤ j ∧ j < i ∨ j = i ∨ j = i + 1) with rfl | h2 | h2
  · rcases (by omega : k ≤ t + 4 ∧ 6 ≤ h ∨ t + 4 ≤ k ∧ k + 2 ≤ t + h ∨ h = 5 ∨ t + h ≤ k + 1) with
      h3 | h3 | h3 | h3
    · exact tr z3 (arc eq (by omega) fun k h1 h2 =>
        along 0 hj k (by omega) (by omega) (by omega) (by omega))
    · have := zs (k - t) (by omega) (by omega)
      rwa [show t + (k - t) = k by omega] at this
    · exact sy (tr (arc eq (v := q) (by omega) fun k h1 h2 =>
        along 0 hj k (by omega) (by omega) (by omega) (by omega)) (turn 0))
    · exact sy (tr (arc eq (v := q) (by omega) fun k h1 h2 =>
        along 0 hj k (by omega) (by omega) (by omega) (by omega)) (turn 0))
  · exact tr (z0 j hj) (sy (tr (arc eq (v := q) (by omega) fun k h1 h2 =>
      along j hj k (by omega) (by omega) (by omega) (by omega)) (turn j)))
  · rcases Nat.lt_or_ge (k + 1) h with h3 | h3
    · obtain ⟨a1, a2⟩ := strand k h1 h3
      have := zs k h1 h3
      rcases h2 with rfl | rfl
      · exact tr this (sy (tr a1 a2))
      · exact tr this (sy a2)
    · exact tr (z0 j hj) (sy (tr (arc eq (v := q) (by omega) fun k h1 h2 =>
        along j hj k (by omega) (by omega) (by omega) (by omega)) (turn j)))

theorem odd_joins_a [NeZero q] (g3 : 3 ≤ g) (odd : g % 2 = 1) (h5 : 5 ≤ h)
    (hh : h = Nat.gcd t q) :
    JoinsColumns g (q := q) t (On (oddB g)) (On (oddC g h)) := by
  refine joinsColumns_of (h := h) (fun j k => by unfold oddB; omega)
    (fun j k => by unfold oddC; omega) hh fun R eq up link => ?_
  have tr := @eq.trans
  have sy := @eq.symm
  unfold oddB oddC at up link
  -- up inside a layer, and the edges of the squares
  have up1 : ∀ j k, j + 1 < g → k < h → (j % 2 = 0 → 4 ≤ k) → (j % 2 = 1 → k = 0 ∨ 5 ≤ k) →
      (j + 2 = g → k = 0) → R (j, k) (j + 1, k) := by
    intro j k h1 h2 h3 h4 h5
    have := up j k (by omega) h2 (by omega) (by omega) (by omega)
    rwa [after, ite_eq_left h1] at this
  have top : ∀ j k, j + 1 = g → k ≤ 3 → R (j, k) (0, k) := by
    intro j k h1 h2
    have := up j k (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [after, ite_eq_right (by omega)] at this
  have li : ∀ j k, j + 1 < g → (k = j % 2 ∨ k = 2 + j % 2 ∨
      4 ≤ k ∧ k + 2 ≤ h ∧ j + 2 = g ∧ k % 2 = 1) →
      R (j, k) (j, k + 1) ∧ R (j + 1, k) (j + 1, k + 1) := by
    intro j k h1 h2
    have := link j k (by omega) (by omega)
    rwa [after, ite_eq_left h1] at this
  have li' : ∀ j k, j + 1 = g → 4 ≤ k → k + 2 ≤ h → k % 2 = 0 →
      R (j, k) (j, k + 1) ∧ R (0, k) (0, k + 1) := by
    intro j k h1 h2 h3 h4
    have := link j k (by omega) (by omega)
    rwa [after, ite_eq_right (by omega)] at this
  -- the rows between
  have mid : ∀ j, 1 ≤ j → j + 1 < g → ∀ k ≤ 4, R (j, 0) (j, k) := by
    intro j h1 h2 k hk
    refine arc eq (by omega) fun k' _ h3 => ?_
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rcases (by omega : k' = (i + 1) % 2 ∨ k' = 2 + (i + 1) % 2 ∨ k' = i % 2 ∨ k' = 2 + i % 2) with
      h | h | h | h
    exacts [(li (i + 1) k' h2 (by omega)).1, (li (i + 1) k' h2 (by omega)).1,
      (li i k' (by omega) (by omega)).2, (li i k' (by omega) (by omega)).2]
  have mids : ∀ j, 1 ≤ j → j + 1 < g → R (1, 0) (j, 0) := fun j h1 h2 =>
    climb eq h1 fun i h3 h4 => by
      rcases Nat.mod_two_eq_zero_or_one i with e | e
      · exact tr (mid i h3 (by omega) 4 le_rfl) (tr (up1 i 4 (by omega) (by omega) (by omega)
          (by omega) (by omega)) (sy (mid _ (by omega) (by omega) 4 le_rfl)))
      · exact up1 i 0 (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨i, rfl⟩ : ∃ i, g = i + 2 := ⟨g - 2, by omega⟩
  have l0 : R (1, 0) (i + 1, 0) := tr (mids i (by omega) (by omega))
    (up1 i 0 (by omega) (by omega) (by omega) (by omega) (by omega))
  have z0 : R (1, 0) (0, 0) := tr l0 (top _ 0 rfl (by omega))
  have z1 : R (0, 0) (0, 1) := (li 0 0 (by omega) (by omega)).1
  have l1 : R (0, 1) (i + 1, 1) := sy (top _ 1 rfl (by omega))
  have l2 : R (i + 1, 1) (i + 1, 2) := (li i 1 (by omega) (by omega)).2
  have z2 : R (i + 1, 2) (0, 2) := top _ 2 rfl (by omega)
  have z3 : R (0, 2) (0, 3) := (li 0 2 (by omega) (by omega)).1
  have l3 : R (0, 3) (i + 1, 3) := sy (top _ 3 rfl (by omega))
  have l4 : R (i + 1, 3) (i + 1, 4) := (li i 3 (by omega) (by omega)).2
  have z4 : R (0, 0) (0, 4) := tr (sy z0) (tr (mid 1 le_rfl (by omega) 4 le_rfl)
    (sy (up1 0 4 (by omega) (by omega) (by omega) (by omega) (by omega))))
  have a1 := tr z1 l1
  have a2 := tr a1 (tr l2 z2)
  have a3 := tr a2 z3
  have b4 := tr a3 (tr l3 l4)
  -- the columns from 5 on
  have high : ∀ k, 5 ≤ k → k < h → ∀ j < i + 1, R (0, k) (j, k) := fun k h1 h2 j h3 =>
    climb eq (by omega) fun j' _ h4 => up1 j' k (by omega) h2 (by omega) (by omega) (by omega)
  have zk : ∀ k, 4 ≤ k → k < h → R (0, 0) (0, k) := by
    intro k h1
    induction k, h1 using Nat.le_induction with
    | base => exact fun _ => z4
    | succ k h1 ih =>
      intro h2
      refine tr (ih (by omega)) ?_
      rcases Nat.mod_two_eq_zero_or_one k with e | e
      · exact (li' (i + 1) k rfl h1 (by omega) e).2
      · exact tr (high k (by omega) (by omega) i (by omega))
          (tr (li i k (by omega) (by omega)).1 (sy (high _ (by omega) h2 i (by omega))))
  have lk : ∀ k, 4 ≤ k → k < h → R (0, 0) (i + 1, k) := by
    intro k h1
    induction k, h1 using Nat.le_induction with
    | base => exact fun _ => b4
    | succ k h1 ih =>
      intro h2
      refine tr (ih (by omega)) ?_
      rcases Nat.mod_two_eq_zero_or_one k with e | e
      · exact (li' (i + 1) k rfl h1 (by omega) e).1
      · exact (li i k (by omega) (by omega)).2
  intro j hj k hk
  rcases (by omega : j = 0 ∨ j = i + 1 ∨ 1 ≤ j ∧ j < i + 1) with rfl | rfl | h1
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | rfl | h2
    exacts [eq.refl _, z1, a2, a3, zk k h2 hk]
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | rfl | h2
    exacts [tr (sy z0) l0, a1, tr a1 l2, tr a3 l3, lk k h2 hk]
  · rcases (by omega : k ≤ 4 ∨ 5 ≤ k) with h2 | h2
    · exact tr (sy z0) (tr (mids j h1.1 (by omega)) (mid j h1.1 (by omega) k h2))
    · exact tr (zk k (by omega) hk) (high k h2 hk j h1.2)

end LiftedTours.RowSheet
