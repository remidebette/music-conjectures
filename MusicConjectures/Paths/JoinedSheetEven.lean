module

public import MusicConjectures.Paths.JoinedSheetOdd

/-!
# Squares on a sheet with an even number of rows

The patterns for `JoinedSheet.lean` when the number `g` of rows is even and the number `h` of
circles of `a` is odd.

* `RowSheet.evenB` and `RowSheet.evenC`: `g = i + 4` is 4 or more, and `h` is 5 or more.
* `RowSheet.twoB` and `RowSheet.twoC`: `g = 2`, and `h` is 3 or more.

The case where `g` and `h` are both even is not treated; it does not occur on a note clock. The
patterns were found by a computer search over small `g` and `h`; the proofs are for all of them.
-/

@[expose] public section

namespace LiftedTours.RowSheet

variable {i g h q t : ℕ}

/-- The squares of `b`: with `g = i + 4` rows, one between each of the rows 0 to `i` and the next,
in the columns 0 and 1 in turn, and two more, below and above the last row. -/
def evenB (i : ℕ) (j k : ℕ) : Prop :=
  j ≤ i ∧ k = j % 2 ∨ j = i + 2 ∧ k = 0 ∨ j = i + 3 ∧ k = 1

/-- The squares of `c`: one between each of the rows 0 to `i` and the next, in the columns 2 and 3
in turn, one in the column 1 above the row `i + 1`, then in the columns from 3 to `h - 2`, in turn
below and above the last row. -/
def evenC (i h : ℕ) (j k : ℕ) : Prop :=
  j ≤ i ∧ k = 2 + j % 2 ∨ j = i + 1 ∧ k = 1 ∨
    3 ≤ k ∧ k + 2 ≤ h ∧ (j = i + 2 ∧ k % 2 = 1 ∨ j = i + 3 ∧ k % 2 = 0)

theorem even_apart (even : i % 2 = 0) (h5 : 5 ≤ h) (hq : h ∣ q) (ht : h ∣ t) (q0 : 0 < q) :
    Apart (i + 4) (q := q) t (On (evenB i)) (On (evenC i h)) ∧
      Apart (i + 4) (q := q) t (On (evenC i h)) (On (evenB i)) := by
  constructor <;> refine apart_of (h := h) (fun j k => ?_) (fun j k => ?_) hq ht q0
    fun j hj k => ?_ <;> simp only [evenB, evenC, after]
  all_goals (try split_ifs) <;> try omega
  all_goals simp only [and_false, false_and, false_or, or_false]; omega

theorem even_joins_b [NeZero q] (even : i % 2 = 0) (h5 : 5 ≤ h) (hq : t + h ≤ q) :
    JoinsRows (i + 4) (q := q) t (On (evenB i)) := by
  refine joinsRows_of (h := h) (fun j k => by unfold evenB; omega) hq
    fun R eq turn along up last => ?_
  have tr := @eq.trans
  have sy := @eq.symm
  unfold evenB at along up last
  -- the rows from 1 on, from 2 back to 0
  have row : ∀ j < i + 4, 1 ≤ j → ∀ k, 2 ≤ k → k ≤ q → R (j, k) (j, 0) := fun j hj h1 k h2 h3 =>
    tr (arc eq (v := q) h3 fun k h1 h2 => along j hj k h2 (by omega) (by omega) (by omega))
      (turn j)
  have one : ∀ j ≤ i + 1, R (0, 1) (j, 1) := fun j hj => climb eq (by omega) fun j' _ hi => by
    rcases Nat.mod_two_eq_zero_or_one j' with e | e
    · exact (up j' 0 (by omega) (by omega)).2
    · exact (up j' 1 (by omega) (by omega)).1
  have zero : ∀ j ≤ i + 1, R (0, 0) (j, 0) := by
    intro j hj
    refine climb eq (by omega) fun j' _ hi => ?_
    rcases Nat.mod_two_eq_zero_or_one j' with e | e
    · exact (up j' 0 (by omega) (by omega)).1
    · exact tr (sy (row j' (by omega) (by omega) 2 le_rfl (by omega)))
        (tr (up j' 1 (by omega) (by omega)).2 (row _ (by omega) (by omega) 2 le_rfl (by omega)))
  have o0 : R (0, 0) (0, 1) := tr (zero (i + 1) le_rfl) (sy (tr (one (i + 1) le_rfl)
    (tr (along (i + 1) (by omega) 1 (by omega) (by omega) (by omega) (by omega))
      (row _ (by omega) (by omega) 2 le_rfl (by omega)))))
  have far : ∀ k, t + 2 ≤ k → k ≤ q → R (0, k) (0, 0) := fun k h1 h2 =>
    tr (arc eq (v := q) h2 fun k h1 h2 =>
      along 0 (by omega) k h2 (by omega) (by omega) (by omega)) (turn 0)
  -- the last two rows
  obtain ⟨a1, a2⟩ := last (i + 3) 1 rfl (by omega)
  have b0 : R (0, 0) (i + 3, 0) :=
    tr (sy (far (t + 1 + 1) (by omega) (by omega))) (tr (sy a2)
      (row _ (by omega) (by omega) 2 le_rfl (by omega)))
  obtain ⟨c1, c2⟩ := up (i + 2) 0 (by omega) (by omega)
  have d0 : R (0, 0) (i + 2, 0) := tr b0 (sy c1)
  have d1 : R (0, 0) (i + 2, 1) := tr d0 (sy (tr
    (along (i + 2) (by omega) 1 (by omega) (by omega) (by omega) (by omega))
      (row _ (by omega) (by omega) 2 le_rfl (by omega))))
  have z : ∀ j < i + 4, R (0, 0) (j, 0) := fun j hj => by
    rcases (by omega : j ≤ i + 1 ∨ j = i + 2 ∨ j = i + 3) with h1 | rfl | rfl
    exacts [zero j h1, d0, b0]
  intro j hj k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | h2
  · exact z j hj
  · rcases (by omega : j ≤ i + 1 ∨ j = i + 2 ∨ j = i + 3) with h1 | rfl | rfl
    exacts [tr o0 (one j h1), d1, tr d1 c2]
  · rcases (by omega : 1 ≤ j ∨ j = 0) with h1 | rfl
    · exact tr (z j hj) (sy (row j hj h1 k h2 (by omega)))
    · rcases (by omega : t + 2 ≤ k ∨ k ≤ t + 1) with h1 | h1
      · exact sy (far k h1 (by omega))
      · exact tr o0 (arc eq (by omega) fun k h1 h2 =>
          along 0 hj k (by omega) (by omega) (by omega) (by omega))

theorem even_joins_c [NeZero q] (even : i % 2 = 0) (h5 : 5 ≤ h) (odd : h % 2 = 1)
    (hq : t + h ≤ q) : JoinsRows (i + 4) (q := q) t (On (evenC i h)) := by
  refine joinsRows_of (h := h) (fun j k => by unfold evenC; omega) hq
    fun R eq turn along up last => ?_
  have tr := @eq.trans
  have sy := @eq.symm
  unfold evenC at along up last
  have low : ∀ j ≤ i, R (j, 0) (j, 2) := fun j hj =>
    arc eq (by omega) fun k h1 h2 =>
      along j (by omega) k (by omega) (by omega) (by omega) (by omega)
  have three : ∀ j ≤ i + 1, R (0, 3) (j, 3) := fun j hj => climb eq (by omega) fun j' _ hi => by
    rcases Nat.mod_two_eq_zero_or_one j' with e | e
    · exact (up j' 2 (by omega) (by omega)).2
    · exact (up j' 3 (by omega) (by omega)).1
  have high : ∀ j ≤ i, 1 ≤ j → ∀ k, 4 ≤ k → k ≤ q → R (j, k) (j, 0) := fun j hj h1 k h2 h3 =>
    tr (arc eq (v := q) h3 fun k h3 h4 =>
      along j (by omega) k h4 (by omega) (by omega) (by omega)) (turn j)
  have two : ∀ j ≤ i + 1, R (0, 2) (j, 2) := fun j hj => climb eq (by omega) fun j' _ hi => by
    rcases Nat.mod_two_eq_zero_or_one j' with e | e
    · exact (up j' 2 (by omega) (by omega)).1
    · exact tr (sy (low j' (by omega))) (tr (sy (high j' (by omega) (by omega) 4 le_rfl
        (by omega))) (tr (up j' 3 (by omega) (by omega)).2 (tr (high _ (by omega) (by omega) 4
          le_rfl (by omega)) (low _ (by omega)))))
  have end0 : ∀ k, t + h ≤ k + 1 → k ≤ q → 3 ≤ k → R (0, k) (0, 0) := fun k h1 h2 h0 =>
    tr (arc eq (v := q) h2 fun k h3 h4 =>
      along 0 (by omega) k h4 (by omega) (by omega) (by omega)) (turn 0)
  -- the columns between, up through three rows
  have strand : ∀ k, 4 ≤ k → k + 2 ≤ h → R (i + 2, k) (i + 3, k) ∧ R (i + 3, k) (0, t + k) := by
    intro k h1 h2
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · have h3 := (up (i + 2) (k - 1) (by omega) (by omega)).2
      rw [Nat.sub_add_cancel (by omega)] at h3
      exact ⟨h3, (last (i + 3) k (by omega) (by omega)).1⟩
    · have h3 := (last (i + 3) (k - 1) (by omega) (by omega)).2
      rw [show t + (k - 1) + 1 = t + k by omega, Nat.sub_add_cancel (by omega)] at h3
      exact ⟨(up (i + 2) k (by omega) (by omega)).1, h3⟩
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
        exact tr (sy (tr a1 a2)) (tr (along (i + 2) (by omega) k (by omega) (by omega) (by omega)
          (by omega)) (tr b1 b2))
      · exact along 0 (by omega) (t + k) (by omega) (by omega) (by omega) (by omega)
  have z2 : R (0, 0) (0, 2) := low 0 (by omega)
  have zs' : 7 ≤ h → R (0, 0) (0, t + 4) := fun h7 => by
    have b := along 0 (by omega) (t + (h - 2)) (by omega) (by omega) (by omega) (by omega)
    exact sy (tr (snake (h - 2) (by omega) (by omega)) (tr b (end0 _ (by omega) (by omega)
      (by omega))))
  have zs : ∀ k, 4 ≤ k → k + 2 ≤ h → R (0, 0) (0, t + k) := fun k h1 h2 =>
    tr (zs' (by omega)) (snake k h1 h2)
  have mid0 : ∀ k, 3 ≤ k → k ≤ t + 4 → R (0, 3) (0, k) := fun k h1 h2 =>
    arc eq h1 fun k h3 h4 => along 0 (by omega) k (by omega) (by omega) (by omega) (by omega)
  have z3 : R (0, 0) (0, 3) := by
    rcases (by omega : h = 5 ∨ 7 ≤ h) with h6 | h6
    · exact sy (tr (mid0 (t + 4) (by omega) le_rfl) (end0 _ (by omega) (by omega) (by omega)))
    · exact tr (zs' h6) (sy (mid0 _ (by omega) le_rfl))
  -- the row `i + 1` from 3 on, back to 1
  have r1 : ∀ k, 3 ≤ k → k ≤ q → R (i + 1, k) (i + 1, 0) := fun k h1 h2 =>
    tr (arc eq (v := q) h2 fun k h3 h4 =>
      along _ (by omega) k h4 (by omega) (by omega) (by omega)) (turn _)
  have s0 : R (0, 0) (i + 1, 0) := tr z3 (tr (three _ le_rfl) (r1 3 le_rfl (by omega)))
  have first : ∀ j, i + 1 ≤ j → j < i + 4 → R (j, 0) (j, 1) := fun j h1 h2 =>
    along j h2 0 (by omega) (by omega) (by omega) (by omega)
  obtain ⟨a1, a2⟩ := up (i + 1) 1 (by omega) (by omega)
  obtain ⟨b1, b2⟩ := up (i + 2) 3 (by omega) (by omega)
  have s2 : R (0, 0) (i + 2, 0) :=
    tr s0 (tr (first _ le_rfl (by omega)) (tr a1 (sy (first _ (by omega) (by omega)))))
  have u2 : R (0, 0) (i + 2, 2) := tr z2 (tr (two _ le_rfl) a2)
  have u3 : R (0, 0) (i + 2, 3) :=
    tr u2 (along (i + 2) (by omega) 2 (by omega) (by omega) (by omega) (by omega))
  have v3 := tr u3 b1
  have w : ∀ k ≤ 3, R (i + 3, k) (i + 3, 3) := fun k h1 => arc eq h1 fun k h3 h4 =>
    along _ (by omega) k (by omega) (by omega) (by omega) (by omega)
  have s3 : R (0, 0) (i + 3, 0) := tr v3 (sy (w 0 (by omega)))
  have ends : ∀ j, i + 1 < j → j < i + 4 → ∀ k, h ≤ k + 1 → k ≤ q → R (j, k) (j, 0) :=
    fun j h1 h2 k h3 h4 => tr (arc eq (v := q) h4 fun k h5 h6 =>
      along j h2 k h6 (by omega) (by omega) (by omega)) (turn j)
  intro j hj k hk
  rcases (by omega : j = 0 ∨ 1 ≤ j ∧ j ≤ i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3) with
    rfl | h1 | rfl | rfl | rfl
  · rcases (by omega : k ≤ 2 ∨ 3 ≤ k ∧ k ≤ t + 4 ∨ t + 4 ≤ k ∧ k + 2 ≤ t + h ∨
      t + h ≤ k + 1 ∧ 3 ≤ k) with h1 | h1 | h1 | h1
    · exact arc eq (by omega) fun k h1 h2 =>
        along 0 hj k (by omega) (by omega) (by omega) (by omega)
    · exact tr z3 (mid0 k h1.1 h1.2)
    · have := zs (k - t) (by omega) (by omega)
      rwa [show t + (k - t) = k by omega] at this
    · exact sy (end0 k h1.1 (by omega) h1.2)
  · have z : R (0, 0) (j, 0) := tr z2 (tr (two j (by omega)) (sy (low j h1.2)))
    rcases (by omega : k ≤ 2 ∨ k = 3 ∨ 4 ≤ k) with h2 | rfl | h2
    · exact tr z (arc eq (by omega) fun k h1 h2 =>
        along j hj k (by omega) (by omega) (by omega) (by omega))
    · exact tr z3 (three j (by omega))
    · exact tr z (sy (high j h1.2 h1.1 k h2 (by omega)))
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | h2
    exacts [s0, tr s0 (first _ le_rfl hj), tr z2 (two _ le_rfl), tr s0 (sy (r1 k h2 (by omega)))]
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k ∧ k + 2 ≤ h ∨ h ≤ k + 1) with
      rfl | rfl | rfl | rfl | h2 | h2
    · exact s2
    · exact tr s2 (first _ (by omega) hj)
    · exact u2
    · exact u3
    · obtain ⟨c1, c2⟩ := strand k h2.1 h2.2
      exact tr (zs k h2.1 h2.2) (sy (tr c1 c2))
    · exact tr s2 (sy (ends _ (by omega) hj k h2 (by omega)))
  · rcases (by omega : k ≤ 3 ∨ 4 ≤ k ∧ k + 2 ≤ h ∨ h ≤ k + 1) with h2 | h2 | h2
    · exact tr v3 (sy (w k h2))
    · exact tr (zs k h2.1 h2.2) (sy (strand k h2.1 h2.2).2)
    · exact tr s3 (sy (ends _ (by omega) hj k h2 (by omega)))

theorem even_joins_a [NeZero q] (even : i % 2 = 0) (h5 : 5 ≤ h) (odd : h % 2 = 1)
    (hh : h = Nat.gcd t q) :
    JoinsColumns (i + 4) (q := q) t (On (evenB i)) (On (evenC i h)) := by
  refine joinsColumns_of (h := h) (fun j k => by unfold evenB; omega)
    (fun j k => by unfold evenC; omega) hh fun R eq up link => ?_
  have tr := @eq.trans
  have sy := @eq.symm
  unfold evenB evenC at up link
  have up1 : ∀ j k, j ≤ i + 2 → k < h → (j ≤ i → j % 2 = 0 → 4 ≤ k) →
      (j ≤ i → j % 2 = 1 → k = 0 ∨ 5 ≤ k) → (j = i + 1 → k = 0 ∨ 3 ≤ k) → (j = i + 2 → k = 2) →
      R (j, k) (j + 1, k) := by
    intro j k h1 h2 h3 h4 h5 h6
    have := up j k (by omega) h2 (by omega) (by omega) (by omega)
    rwa [after, ite_eq_left (by omega)] at this
  have top : ∀ k < h, k = 0 ∨ k = 3 ∨ k + 1 = h → R (i + 3, k) (0, k) := by
    intro k h1 h2
    have := up (i + 3) k (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [after, ite_eq_right (by omega)] at this
  have li : ∀ j k, j ≤ i + 2 → (j ≤ i ∧ k = j % 2 ∨ j = i + 2 ∧ k = 0 ∨ j ≤ i ∧ k = 2 + j % 2 ∨
      j = i + 1 ∧ k = 1 ∨ 3 ≤ k ∧ k + 2 ≤ h ∧ j = i + 2 ∧ k % 2 = 1) →
      R (j, k) (j, k + 1) ∧ R (j + 1, k) (j + 1, k + 1) := by
    intro j k h1 h2
    have := link j k (by omega) (by omega)
    rwa [after, ite_eq_left (by omega)] at this
  have li' : ∀ k, k = 1 ∨ 3 ≤ k ∧ k + 2 ≤ h ∧ k % 2 = 0 →
      R (i + 3, k) (i + 3, k + 1) ∧ R (0, k) (0, k + 1) := by
    intro k h1
    have := link (i + 3) k (by omega) (by omega)
    rwa [after, ite_eq_right (by omega)] at this
  -- the first row, and the last
  have a1 : R (0, 0) (0, 1) := (li 0 0 (by omega) (by omega)).1
  have a2 := tr a1 (li' 1 (by omega)).2
  have a3 := tr a2 (li 0 2 (by omega) (by omega)).1
  have b0 : R (0, 0) (i + 3, 0) := sy (top 0 (by omega) (by omega))
  have b1 := tr b0 (li (i + 2) 0 (by omega) (by omega)).2
  have b2 := tr b1 (li' 1 (by omega)).1
  have b3 : R (0, 0) (i + 3, 3) := tr a3 (sy (top 3 (by omega) (by omega)))
  have bk : ∀ k, 3 ≤ k → k < h → R (0, 0) (i + 3, k) := by
    intro k h1
    induction k, h1 using Nat.le_induction with
    | base => exact fun _ => b3
    | succ k h1 ih =>
      intro h2
      refine tr (ih (by omega)) ?_
      rcases Nat.mod_two_eq_zero_or_one k with e | e
      · exact (li' k (by omega)).1
      · exact (li (i + 2) k (by omega) (by omega)).2
  -- the two rows before
  have c2 : R (0, 0) (i + 2, 2) :=
    tr b2 (sy (up1 (i + 2) 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
  have c1 : R (0, 0) (i + 2, 1) := tr c2 (sy (li (i + 1) 1 (by omega) (by omega)).2)
  have c0 : R (0, 0) (i + 2, 0) := tr c1 (sy (li (i + 2) 0 (by omega) (by omega)).1)
  have d0 : R (0, 0) (i + 1, 0) :=
    tr c0 (sy (up1 (i + 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
  have d1 := tr d0 (li i 0 (by omega) (by omega)).2
  have d2 := tr d1 (li (i + 1) 1 (by omega) (by omega)).1
  have d3 := tr d2 (li i 2 (by omega) (by omega)).2
  have c3 := tr d3
    (up1 (i + 1) 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  -- the columns from 5 on, up to the row `i + 2`
  have high : ∀ k, 5 ≤ k → k < h → ∀ j ≤ i + 2, R (0, k) (j, k) := fun k h1 h2 j h3 =>
    climb eq (by omega) fun j' _ h4 =>
      up1 j' k (by omega) h2 (by omega) (by omega) (by omega) (by omega)
  have zk : ∀ n k, k + n + 1 = h → 4 ≤ k → R (0, 0) (0, k) := by
    intro n
    induction n with
    | zero => exact fun k h1 h2 => tr (bk k (by omega) (by omega)) (top k (by omega) (by omega))
    | succ n ih =>
      intro k h1 h2
      refine tr (ih (k + 1) (by omega) (by omega)) (sy ?_)
      rcases Nat.mod_two_eq_zero_or_one k with e | e
      · exact (li' k (by omega)).2
      · exact tr (high k (by omega) (by omega) (i + 2) le_rfl)
          (tr (li (i + 2) k le_rfl (by omega)).1 (sy (high _ (by omega) (by omega) _ le_rfl)))
  have z4 : R (0, 0) (0, 4) := zk (h - 5) 4 (by omega) le_rfl
  have c4 : R (0, 0) (i + 2, 4) := tr c3 (li (i + 2) 3 le_rfl (by omega)).1
  have d4 : R (0, 0) (i + 1, 4) := tr c4
    (sy (up1 (i + 1) 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
  -- the rows between
  have mid : ∀ j, 1 ≤ j → j ≤ i → ∀ k ≤ 4, R (j, 0) (j, k) := by
    intro j h1 h2 k hk
    refine arc eq (by omega) fun k' _ h3 => ?_
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rcases (by omega : k' = (j + 1) % 2 ∨ k' = 2 + (j + 1) % 2 ∨ k' = j % 2 ∨ k' = 2 + j % 2) with
      h | h | h | h
    exacts [(li (j + 1) k' (by omega) (by omega)).1, (li (j + 1) k' (by omega) (by omega)).1,
      (li j k' (by omega) (by omega)).2, (li j k' (by omega) (by omega)).2]
  have m0 : ∀ j, 1 ≤ j → j ≤ i → R (0, 0) (j, 0) := by
    intro j h1
    induction j, h1 using Nat.le_induction with
    | base => exact fun h2 => tr z4 (tr (up1 0 4 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) (sy (mid 1 le_rfl h2 4 le_rfl)))
    | succ j h1 ih =>
      intro h2
      refine tr (ih (by omega)) ?_
      rcases Nat.mod_two_eq_zero_or_one j with e | e
      · exact tr (mid j h1 (by omega) 4 le_rfl) (tr (up1 j 4 (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)) (sy (mid _ (by omega) h2 4 le_rfl)))
      · exact up1 j 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  intro j hj k hk
  rcases (by omega : k ≤ 4 ∨ 5 ≤ k) with h1 | h1
  · rcases (by omega : j = 0 ∨ 1 ≤ j ∧ j ≤ i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3) with
      rfl | h2 | rfl | rfl | rfl
    · interval_cases k
      exacts [eq.refl _, a1, a2, a3, z4]
    · exact tr (m0 j h2.1 h2.2) (mid j h2.1 h2.2 k h1)
    · interval_cases k
      exacts [d0, d1, d2, d3, d4]
    · interval_cases k
      exacts [c0, c1, c2, c3, c4]
    · interval_cases k
      exacts [b0, b1, b2, b3, bk 4 (by omega) hk]
  · rcases (by omega : j ≤ i + 2 ∨ j = i + 3) with h2 | rfl
    · exact tr (zk (h - k - 1) k (by omega) (by omega)) (high k h1 hk j h2)
    · exact bk k (by omega) hk

/-! ### Two rows -/

/-- Two rows: one square of `b`, from the last row to the first. -/
def twoB (h : ℕ) (j k : ℕ) : Prop := j = 1 ∧ k + 2 = h

/-- Two rows: the squares of `c` are in the columns 0 to `h - 3`, in turn below and above the last
row. -/
def twoC (h : ℕ) (j k : ℕ) : Prop := j < 2 ∧ k % 2 = j ∧ k + 3 ≤ h

theorem two_apart (odd : h % 2 = 1) (hq : h ∣ q) (ht : h ∣ t) (q0 : 0 < q) :
    Apart 2 (q := q) t (On (twoB h)) (On (twoC h)) ∧
      Apart 2 (q := q) t (On (twoC h)) (On (twoB h)) := by
  constructor <;> refine apart_of (h := h) (fun j k => ?_) (fun j k => ?_) hq ht q0
    fun j hj k => ?_ <;> simp only [twoB, twoC, after]
  all_goals (try split_ifs) <;> try omega
  simp only [false_and, not_false_eq_true, true_and]; omega

theorem two_joins_b [NeZero q] (h3 : 3 ≤ h) (hq : t + h ≤ q) :
    JoinsRows 2 (q := q) t (On (twoB h)) := by
  refine joinsRows_of (h := h) (fun j k => by unfold twoB; omega) hq
    fun R eq turn along up last => ?_
  have tr := @eq.trans
  have sy := @eq.symm
  unfold twoB at along up last
  obtain ⟨a1, a2⟩ := last 1 (h - 2) rfl (by omega)
  have low : ∀ j < 2, ∀ k ≤ h - 2 + (1 - j) * t, R (j, 0) (j, k) := fun j hj k h1 =>
    arc eq (by omega) fun k h2 h3 => by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
        exact along _ hj k (by omega) (by omega) (by omega) (by omega)
  have high : ∀ j < 2, ∀ k, h - 1 + (1 - j) * t ≤ k → k ≤ q → R (j, k) (j, 0) :=
    fun j hj k h1 h2 => tr (arc eq (v := q) h2 fun k h2 h3 => by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
        exact along _ hj k (by omega) (by omega) (by omega) (by omega)) (turn j)
  have z1 : R (0, 0) (1, 0) :=
    tr (low 0 (by omega) (t + (h - 2)) (by omega)) (tr (sy a1) (sy (low 1 (by omega) _ (by omega))))
  intro j hj k hk
  have z : R (0, 0) (j, 0) := by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    exacts [eq.refl _, z1]
  rcases Nat.lt_or_ge (h - 2 + (1 - j) * t) k with h1 | h1
  · exact tr z (sy (high j hj k (by omega) (by omega)))
  · exact tr z (low j hj k h1)

theorem two_joins_c [NeZero q] (h3 : 3 ≤ h) (odd : h % 2 = 1) (ht : h ≤ t) (hq : t + h ≤ q) :
    JoinsRows 2 (q := q) t (On (twoC h)) := by
  refine joinsRows_of (h := h) (fun j k => by unfold twoC; omega) hq
    fun R eq turn along up last => ?_
  have tr := @eq.trans
  have sy := @eq.symm
  unfold twoC at along up last
  obtain ⟨a1, -⟩ := up 0 0 (by omega) (by omega)
  have a2 := (up 0 (h - 3) (by omega) (by omega)).2
  rw [show h - 3 + 1 = h - 2 by omega] at a2
  have r1 : ∀ k, h - 2 ≤ k → k ≤ q → R (1, k) (1, 0) := fun k h1 h2 =>
    tr (arc eq (v := q) h2 fun k h2 h3 =>
      along 1 (by omega) k h3 (by omega) (by omega) (by omega)) (turn 1)
  have strand : ∀ k, 1 ≤ k → k + 3 ≤ h → R (0, k) (1, k) ∧ R (1, k) (0, t + k) := by
    intro k h1 h2
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · have h3 := (last 1 (k - 1) (by omega) (by omega)).2
      rw [show t + (k - 1) + 1 = t + k by omega, Nat.sub_add_cancel (by omega)] at h3
      exact ⟨(up 0 k (by omega) (by omega)).1, h3⟩
    · have h3 := (up 0 (k - 1) (by omega) (by omega)).2
      rw [Nat.sub_add_cancel (by omega)] at h3
      exact ⟨h3, (last 1 k (by omega) (by omega)).1⟩
  have snake : ∀ k, 1 ≤ k → k + 3 ≤ h → R (0, t + 1) (0, t + k) := by
    intro k h1
    induction k, h1 using Nat.le_induction with
    | base => exact fun _ => eq.refl _
    | succ k h1 ih =>
      intro h2
      refine tr (ih (by omega)) ?_
      rcases Nat.mod_two_eq_zero_or_one k with e | e
      · exact along 0 (by omega) (t + k) (by omega) (by omega) (by omega) (by omega)
      · obtain ⟨a1, a2⟩ := strand k h1 (by omega)
        obtain ⟨b1, b2⟩ := strand (k + 1) (by omega) (by omega)
        exact tr (sy (tr a1 a2)) (tr (along 0 (by omega) k (by omega) (by omega) (by omega)
          (by omega)) (tr b1 b2))
  have mid : ∀ k, h - 2 ≤ k → k ≤ t + 1 → R (0, h - 2) (0, k) := fun k h1 h2 =>
    arc eq h1 fun k h3 h4 => along 0 (by omega) k (by omega) (by omega) (by omega) (by omega)
  have end0 : ∀ k, t + h ≤ k + 3 → k ≤ q → R (0, k) (0, 0) := fun k h1 h2 =>
    tr (arc eq (v := q) h2 fun k h3 h4 =>
      along 0 (by omega) k h4 (by omega) (by omega) (by omega)) (turn 0)
  have zm : R (0, 0) (0, h - 2) := tr a1 (tr (sy (r1 (h - 2) le_rfl (by omega))) (sy a2))
  have z1 : R (0, 0) (0, t + 1) := tr zm (mid _ (by omega) le_rfl)
  have zs : ∀ k, 1 ≤ k → k + 3 ≤ h → R (0, 0) (0, t + k) := fun k h1 h2 => tr z1 (snake k h1 h2)
  intro j hj k hk
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · rcases (by omega : k = 0 ∨ 1 ≤ k ∧ k + 3 ≤ h ∨ h - 2 ≤ k ∧ k ≤ t + 1 ∨
      t + 1 ≤ k ∧ k + 3 ≤ t + h ∨ t + h ≤ k + 3) with rfl | h1 | h1 | h1 | h1
    · exact eq.refl _
    · obtain ⟨b1, b2⟩ := strand k h1.1 h1.2
      exact tr (zs k h1.1 h1.2) (sy (tr b1 b2))
    · exact tr zm (mid k h1.1 h1.2)
    · have := zs (k - t) (by omega) (by omega)
      rwa [show t + (k - t) = k by omega] at this
    · exact sy (end0 k h1 (by omega))
  · rcases (by omega : k = 0 ∨ 1 ≤ k ∧ k + 3 ≤ h ∨ h - 2 ≤ k) with rfl | h1 | h1
    · exact a1
    · exact tr (zs k h1.1 h1.2) (sy (strand k h1.1 h1.2).2)
    · exact tr a1 (sy (r1 k h1 (by omega)))

theorem two_joins_a [NeZero q] (h3 : 3 ≤ h) (odd : h % 2 = 1) (hh : h = Nat.gcd t q) :
    JoinsColumns 2 (q := q) t (On (twoB h)) (On (twoC h)) := by
  refine joinsColumns_of (h := h) (fun j k => by unfold twoB; omega)
    (fun j k => by unfold twoC; omega) hh fun R eq up link => ?_
  unfold twoB twoC at up link
  have rows : ∀ k, k + 1 < h → R (0, k) (0, k + 1) ∧ R (1, k) (1, k + 1) := by
    intro k h1
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with e | e
    · have := link 0 k (by omega) (by omega)
      simpa [after] using this
    · have := link 1 k (by omega) (by omega)
      simpa [after] using this.symm
  have z1 : R (0, 0) (1, 0) := by
    have := up 1 0 (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [after] using eq.symm this
  intro j hj k hk
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact arc eq (by omega) fun k h1 h2 => (rows k (by omega)).1
  · exact eq.trans z1 (arc eq (by omega) fun k h1 h2 => (rows k (by omega)).2)

end LiftedTours.RowSheet
