module

public import MusicConjectures.Paths.JoinedSheetStrip

/-!
# Squares on a sheet with few circles

The patterns for `JoinedSheet.lean` when there are four circles of `a` or fewer. The sheet has `g`
rows of `q` places, and `a` goes from the last row to the first, `t` places on. The number of
circles is the greatest common divisor of `t` and `q`. All squares are in the first 5 or 6 columns.
A *stack* has one square between each row and the next, in two columns in turn (`RowSheet.stack`);
it joins the rows (`RowSheet.stack_joins`).

* `RowSheet.evenCircles_joins_a`: 2 or 4 circles, an odd number of rows. Two stacks, and one more
  square above the last row.
* `RowSheet.odd_joins_few`, `RowSheet.even_joins_few`: 3 circles, or a shift by one place. Two
  stacks.
* `RowSheet.odd_joins_two`, `RowSheet.skipped_joins_a`, `RowSheet.lastOne_joins_a`: a shift by two
  places, and an odd `q`. Two stacks for an odd number of rows; for an even number, the second stack
  leaves out the square below the last row and has one above it.

The patterns were found by a computer search over small `g` and `q`; the proofs are for all of them.
-/

@[expose] public section

namespace LiftedTours.RowSheet

variable {g q t : ℕ}

section
variable {X : Type} {f : ℕ → ℕ → X}

theorem along_eq {j u v : ℕ} (le : u ≤ v) (H : ∀ k, u ≤ k → k < v → f j k = f j (k + 1)) :
    f j u = f j v := by
  induction v, le using Nat.le_induction with
  | base => rfl
  | succ v le ih => exact (ih fun k h h' => H k h (by omega)).trans (H v le (by omega))

theorem up_eq {k u v : ℕ} (le : u ≤ v) (H : ∀ j, u ≤ j → j < v → f j k = f (j + 1) k) :
    f u k = f v k := by
  induction v, le using Nat.le_induction with
  | base => rfl
  | succ v le ih => exact (ih fun k h h' => H k h (by omega)).trans (H v le (by omega))

end

/-- A stack of squares, one between each row and the next, in the columns `U` and `U + 1` in turn.
-/
def stack (g v U : ℕ) (j k : ℕ) : Prop := j + 1 < g ∧ k = U + (j + v) % 2

/-- A stack joins the rows. -/
theorem stack_joins [NeZero q] (g2 : 2 ≤ g) (v U : ℕ) (hq : U + 3 ≤ q) :
    JoinsRows g (q := q) t (On (stack g v U)) := by
  refine joinsRows_strip (w := U + 3) (fun j k => by unfold stack; omega) hq
    (fun j k h => by unfold stack; omega) fun X f turn along up last => ?_
  unfold stack at along up last
  -- a row without the place `U + 1`
  have low : ∀ j < g, ∀ k ≤ U, f j 0 = f j k := fun j hj k hk => along_eq (by omega) fun k h1 h2 =>
    along j hj k (by omega) (by omega) (by omega) (by omega)
  have high : ∀ j < g, ∀ k, U + 2 ≤ k → k ≤ q → f j k = f j 0 := fun j hj k h1 h2 =>
    (along_eq h2 fun k h3 h4 => along j hj k h4 (by omega) (by omega) (by omega)).trans (turn j)
  have one : ∀ j < g, f 0 (U + 1) = f j (U + 1) := fun j hj => up_eq (by omega) fun i _ hi => by
    rcases Nat.mod_two_eq_zero_or_one (i + v) with e | e
    · exact (up i U (by omega) (by omega)).2
    · exact (up i (U + 1) (by omega) (by omega)).1
  have zero : ∀ j < g, f 0 0 = f j 0 := fun j hj => up_eq (by omega) fun i _ hi => by
    rcases Nat.mod_two_eq_zero_or_one (i + v) with e | e
    · rw [low i (by omega) U le_rfl, low (i + 1) (by omega) U le_rfl]
      exact (up i U (by omega) (by omega)).1
    · rw [← high i (by omega) (U + 2) le_rfl (by omega),
        ← high (i + 1) (by omega) (U + 2) le_rfl (by omega)]
      exact (up i (U + 1) (by omega) (by omega)).2
  have first : f 0 0 = f 0 (U + 1) := by
    rcases Nat.mod_two_eq_zero_or_one v with e | e
    · rw [← high 0 (by omega) (U + 2) le_rfl (by omega)]
      exact (along 0 (by omega) (U + 1) (by omega) (by omega) (by omega) (by omega)).symm
    · rw [low 0 (by omega) U le_rfl]
      exact along 0 (by omega) U (by omega) (by omega) (by omega) (by omega)
  intro j hj k hk
  rcases (by omega : k ≤ U ∨ k = U + 1 ∨ U + 2 ≤ k) with h | rfl | h
  · exact (zero j hj).trans (low j hj k h)
  · exact first.trans (one j hj)
  · exact (zero j hj).trans (high j hj k h (by omega)).symm

/-! ### Two or four circles, an odd number of rows -/

/-- The squares of `c`: a stack, and one more square, above the last row. -/
def evenCircles (g : ℕ) (j k : ℕ) : Prop := stack g 0 3 j k ∨ j + 1 = g ∧ k = 2

theorem evenCircles_apart (odd : g % 2 = 1) (g3 : 3 ≤ g) (hq : 6 ≤ q) (q2 : q % 2 = 0)
    (t2 : t % 2 = 0) (ht : t < q) :
    Apart g (q := q) t (On (stack g 1 0)) (On (evenCircles g)) ∧
      Apart g (q := q) t (On (evenCircles g)) (On (stack g 1 0)) := by
  constructor <;> refine apart_strip (w := 6) ?_ ?_ hq ht fun j hj k => ?_ <;>
    simp only [stack, evenCircles]
  all_goals first
    | omega
    | exact fun h => ⟨by omega, by omega, by omega, fun h' => by omega,
        fun h' k' h'' => by omega⟩

theorem evenCircles_joins [NeZero q] (odd : g % 2 = 1) (g3 : 3 ≤ g) (hq : 6 ≤ q)
    (t2 : t % 2 = 0) (t0 : 0 < t) (ht : t + 3 ≤ q) :
    JoinsRows g (q := q) t (On (evenCircles g)) := by
  refine joinsRows_strip (w := 6) (fun j k => by unfold evenCircles stack; omega) hq
    (fun j k h => by unfold evenCircles stack; omega) fun X f turn along up last => ?_
  unfold evenCircles stack at along up last
  obtain ⟨i, rfl⟩ : ∃ i, g = i + 3 := ⟨g - 3, by omega⟩
  have arc : ∀ j < i + 3, ∀ u v, u ≤ v → v ≤ q →
      (∀ k, u ≤ k → k < v → ¬ (k = 3 + j % 2 ∧ j ≤ i + 1) ∧ ¬ (1 ≤ j ∧ k = 3 + (j + 1) % 2) ∧
        ¬ (j = 0 ∧ k = t + 2) ∧ ¬ (j = i + 2 ∧ k = 2)) → f j u = f j v :=
    fun j hj u v h1 h2 h => along_eq h1 fun k h3 h4 => by
      have := h k h3 h4
      exact along j hj k (by omega) (by omega) (by omega) (by omega)
  have mid : ∀ j, 1 ≤ j → j ≤ i + 1 → ∀ k ≤ q, k ≠ 4 → f j k = f j 0 := fun j h1 h2 k h3 h4 => by
    rcases (by omega : k ≤ 3 ∨ 5 ≤ k) with h | h
    · exact (arc j (by omega) 0 k (by omega) h3 (by omega)).symm
    · exact (arc j (by omega) k q h3 le_rfl (by omega)).trans (turn j)
  have one : ∀ j < i + 3, f 0 4 = f j 4 := fun j hj => up_eq (by omega) fun i' _ hi => by
    rcases Nat.mod_two_eq_zero_or_one i' with e | e
    · exact (up i' 3 (by omega) (by omega)).2
    · exact (up i' 4 (by omega) (by omega)).1
  have zero : ∀ j, 1 ≤ j → j ≤ i + 1 → f 1 0 = f j 0 := fun j h1 hj => up_eq h1 fun i' h2 hi => by
    rcases Nat.mod_two_eq_zero_or_one i' with e | e
    · rw [← mid i' (by omega) (by omega) 3 (by omega) (by omega),
        ← mid (i' + 1) (by omega) (by omega) 3 (by omega) (by omega)]
      exact (up i' 3 (by omega) (by omega)).1
    · rw [← mid i' (by omega) (by omega) 5 (by omega) (by omega),
        ← mid (i' + 1) (by omega) (by omega) 5 (by omega) (by omega)]
      exact (up i' 4 (by omega) (by omega)).2
  have a1 := (up 0 3 (by omega) (by omega)).1
  have a2 := (up (i + 1) 4 (by omega) (by omega)).2
  rw [zero_add, mid 1 (by omega) (by omega) 3 (by omega) (by omega)] at a1
  rw [mid (i + 1) (by omega) (by omega) 5 (by omega) (by omega), ← zero (i + 1) (by omega) le_rfl]
    at a2
  have a3 := arc 0 (by omega) 0 3 (by omega) (by omega) (by omega)
  have b0 : f 0 4 = f 0 (t + 2) := arc 0 (by omega) 4 (t + 2) (by omega) (by omega) (by omega)
  have b1 := (last (i + 2) 2 (by omega) (by omega)).1
  have b2 : f (i + 2) 0 = f (i + 2) 2 := arc _ (by omega) 0 2 (by omega) (by omega) (by omega)
  have b3 : ∀ k, 5 ≤ k → k ≤ q → f (i + 2) k = f (i + 2) 0 := fun k h1 h2 =>
    (arc _ (by omega) k q h2 le_rfl (by omega)).trans (turn _)
  have b4 : f (i + 2) 3 = f (i + 2) 4 := arc _ (by omega) 3 4 (by omega) (by omega) (by omega)
  have b5 := one (i + 2) (by omega)
  have b6 := b3 5 le_rfl (by omega)
  -- the two places
  have m : f 0 0 = f 0 4 := by
    rw [a3, a1, a2, show i + 1 + 1 = i + 2 from rfl, b6, b2, b1, b0]
  intro j hj k hk
  rcases (by omega : j = 0 ∨ 1 ≤ j ∧ j ≤ i + 1 ∨ j = i + 2) with rfl | h | rfl
  · rcases (by omega : k ≤ 3 ∨ 4 ≤ k ∧ k ≤ t + 2 ∨ t + 3 ≤ k) with h | h | h
    · exact arc 0 hj 0 k (by omega) (by omega) (by omega)
    · exact m.trans (arc 0 hj 4 k h.1 (by omega) (by omega))
    · exact ((arc 0 hj k q (by omega) le_rfl (by omega)).trans (turn 0)).symm
  · rcases eq_or_ne k 4 with rfl | h4
    · exact m.trans (one j hj)
    · rw [mid j h.1 h.2 k (by omega) h4, ← zero j h.1 h.2, ← a1, ← a3]
  · rcases (by omega : k ≤ 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with h | rfl | rfl | h
    · rw [← arc _ hj 0 k (by omega) (by omega) (by omega), b2, b1, ← b0, m]
    · rw [b4, ← b5, m]
    · rw [← b5, m]
    · rw [b3 k h (by omega), b2, b1, ← b0, m]

theorem evenCircles_joins_a [NeZero q] (odd : g % 2 = 1) (g3 : 3 ≤ g) (hq : 6 ≤ q)
    (hh : Nat.gcd t q = 2 ∨ Nat.gcd t q = 4) :
    JoinsColumns g (q := q) t (On (stack g 1 0)) (On (evenCircles g)) := by
  refine joinsColumns_strip (w := 6) (fun j k => by unfold stack; omega)
    (fun j k => by unfold evenCircles stack; omega) hq (by omega)
    fun X f σ hσ up top link last => ?_
  unfold evenCircles stack at up top link last
  obtain ⟨i, rfl⟩ : ∃ i, g = i + 3 := ⟨g - 3, by omega⟩
  -- the rows between
  have even : ∀ j ≤ i + 1, j % 2 = 0 → f j 0 = f (j + 1) 0 ∧ f j 5 = f (j + 1) 5 ∧
      f j 1 = f j 2 ∧ f (j + 1) 1 = f (j + 1) 2 ∧ f j 3 = f j 4 ∧ f (j + 1) 3 = f (j + 1) 4 :=
    fun j h1 h2 => ⟨up j 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      up j 5 (by omega) (by omega) (by omega) (by omega) (by omega),
      (link j 1 (by omega) (by omega)).1, (link j 1 (by omega) (by omega)).2,
      (link j 3 (by omega) (by omega)).1, (link j 3 (by omega) (by omega)).2⟩
  have odds : ∀ j ≤ i + 1, j % 2 = 1 → f j 2 = f (j + 1) 2 ∧ f j 3 = f (j + 1) 3 ∧
      f j 0 = f j 1 ∧ f (j + 1) 0 = f (j + 1) 1 ∧ f j 4 = f j 5 ∧ f (j + 1) 4 = f (j + 1) 5 :=
    fun j h1 h2 => ⟨up j 2 (by omega) (by omega) (by omega) (by omega) (by omega),
      up j 3 (by omega) (by omega) (by omega) (by omega) (by omega),
      (link j 0 (by omega) (by omega)).1, (link j 0 (by omega) (by omega)).2,
      (link j 4 (by omega) (by omega)).1, (link j 4 (by omega) (by omega)).2⟩
  have rows : ∀ j, 1 ≤ j → j ≤ i + 1 → (∀ k ≤ 2, f j k = f 0 0) ∧ ∀ k, 3 ≤ k → k ≤ 5 →
      f j k = f 0 5 := by
    intro j h1
    induction j, h1 using Nat.le_induction with
    | base =>
      intro _
      have a := even 0 (by omega) (by omega)
      have b := odds 1 (by omega) (by omega)
      constructor
      · intro k hk; interval_cases k <;> grind
      · intro k hk hk'; interval_cases k <;> grind
    | succ j h1 ih =>
      intro h2
      obtain ⟨c1, c2⟩ := ih (by omega)
      have := c1 0 (by omega)
      have := c1 2 (by omega)
      have := c2 3 (by omega) (by omega)
      have := c2 5 (by omega) (by omega)
      rcases Nat.mod_two_eq_zero_or_one j with e | e
      · have a := even j (by omega) e
        have b := odds (j + 1) h2 (by omega)
        constructor
        · intro k hk; interval_cases k <;> grind
        · intro k hk hk'; interval_cases k <;> grind
      · have a := odds j (by omega) e
        have b := even (j + 1) h2 (by omega)
        constructor
        · intro k hk; interval_cases k <;> grind
        · intro k hk hk'; interval_cases k <;> grind
  obtain ⟨c1, c2⟩ := rows (i + 1) (by omega) le_rfl
  have c1 := c1 2 (by omega)
  have c2 := c2 3 (by omega) (by omega)
  have a := even 0 (by omega) (by omega)
  have b := odds (i + 1) le_rfl (by omega)
  have l := last (i + 2) 2 (by omega) (by omega)
  have t0 := top (i + 2) 0 (by omega) (by omega) (by omega) (by omega) (by omega)
  have t1 := top (i + 2) 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  have t4 := top (i + 2) 4 (by omega) (by omega) (by omega) (by omega) (by omega)
  have t5 := top (i + 2) 5 (by omega) (by omega) (by omega) (by omega) (by omega)
  have ends : f 0 0 = f 0 5 ∧ f 0 1 = f 0 0 ∧ f 0 3 = f 0 0 ∧ f (i + 2) 0 = f 0 0 ∧
      f (i + 2) 4 = f 0 0 := by
    rcases hσ.evens hh with h | h | h <;> obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h <;>
      simp only [h0, h1, h2, h3, h4, h5] at l t0 t1 t4 t5 <;> grind
  intro j hj k hk
  rcases (by omega : j = 0 ∨ 1 ≤ j ∧ j ≤ i + 1 ∨ j = i + 2) with rfl | h | rfl
  · interval_cases k <;> grind
  · obtain ⟨d1, d2⟩ := rows j h.1 h.2
    rcases (by omega : k ≤ 2 ∨ 3 ≤ k) with h3 | h3
    · exact (d1 k h3).symm
    · rw [d2 k h3 (by omega), ← ends.1]
  · interval_cases k <;> grind

/-! ### Three circles, or a shift by one place -/

theorem stacks_apart {g q t v v' W w : ℕ} (hW : 2 ≤ W) (hw : W + 3 ≤ w) (hq : w ≤ q) (ht : t < q)
    (same : W = 2 → v = v') :
    Apart g (q := q) t (On (stack g v 0)) (On (stack g v' W)) ∧
      Apart g (q := q) t (On (stack g v' W)) (On (stack g v 0)) := by
  constructor <;> refine apart_strip (w := w) ?_ ?_ hq ht fun j hj k => ?_ <;>
    simp only [stack] <;> omega

theorem odd_joins_few [NeZero q] (odd : g % 2 = 1) (g3 : 3 ≤ g) (hq : 6 ≤ q)
    (hh : Nat.gcd t q = 3 ∨ t = 1) :
    JoinsColumns g (q := q) t (On (stack g 0 0)) (On (stack g 0 3)) := by
  refine joinsColumns_strip (w := 6) (fun j k => by unfold stack; omega)
    (fun j k => by unfold stack; omega) hq (by rcases hh with h | rfl <;> simp_all)
    fun X f σ hσ up top link last => ?_
  unfold stack at up top link last
  obtain ⟨i, rfl⟩ : ∃ i, g = i + 3 := ⟨g - 3, by omega⟩
  have even : ∀ j ≤ i + 1, j % 2 = 0 → f j 2 = f (j + 1) 2 ∧ f j 5 = f (j + 1) 5 ∧
      f j 0 = f j 1 ∧ f (j + 1) 0 = f (j + 1) 1 ∧ f j 3 = f j 4 ∧ f (j + 1) 3 = f (j + 1) 4 :=
    fun j h1 h2 => ⟨up j 2 (by omega) (by omega) (by omega) (by omega) (by omega),
      up j 5 (by omega) (by omega) (by omega) (by omega) (by omega),
      (link j 0 (by omega) (by omega)).1, (link j 0 (by omega) (by omega)).2,
      (link j 3 (by omega) (by omega)).1, (link j 3 (by omega) (by omega)).2⟩
  have odds : ∀ j ≤ i + 1, j % 2 = 1 → f j 0 = f (j + 1) 0 ∧ f j 3 = f (j + 1) 3 ∧
      f j 1 = f j 2 ∧ f (j + 1) 1 = f (j + 1) 2 ∧ f j 4 = f j 5 ∧ f (j + 1) 4 = f (j + 1) 5 :=
    fun j h1 h2 => ⟨up j 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      up j 3 (by omega) (by omega) (by omega) (by omega) (by omega),
      (link j 1 (by omega) (by omega)).1, (link j 1 (by omega) (by omega)).2,
      (link j 4 (by omega) (by omega)).1, (link j 4 (by omega) (by omega)).2⟩
  have rows : ∀ j, 1 ≤ j → j ≤ i + 1 → (∀ k ≤ 2, f j k = f 0 2) ∧ ∀ k, 3 ≤ k → k ≤ 5 →
      f j k = f 0 5 := by
    intro j h1
    induction j, h1 using Nat.le_induction with
    | base =>
      intro _
      have a := even 0 (by omega) (by omega)
      have b := odds 1 (by omega) (by omega)
      constructor
      · intro k hk; interval_cases k <;> grind
      · intro k hk hk'; interval_cases k <;> grind
    | succ j h1 ih =>
      intro h2
      obtain ⟨c1, c2⟩ := ih (by omega)
      have := c1 0 (by omega)
      have := c1 2 (by omega)
      have := c2 3 (by omega) (by omega)
      have := c2 5 (by omega) (by omega)
      rcases Nat.mod_two_eq_zero_or_one j with e | e
      · have a := even j (by omega) e
        have b := odds (j + 1) h2 (by omega)
        constructor
        · intro k hk; interval_cases k <;> grind
        · intro k hk hk'; interval_cases k <;> grind
      · have a := odds j (by omega) e
        have b := even (j + 1) h2 (by omega)
        constructor
        · intro k hk; interval_cases k <;> grind
        · intro k hk hk'; interval_cases k <;> grind
  obtain ⟨c1, c2⟩ := rows (i + 1) (by omega) le_rfl
  have c1 := c1 0 (by omega)
  have c2 := c2 3 (by omega) (by omega)
  have a := even 0 (by omega) (by omega)
  have b := odds (i + 1) le_rfl (by omega)
  have t : ∀ k < 6, f (i + 2) k = f 0 (σ k) := fun k hk =>
    top (i + 2) k (by omega) hk (by omega) (by omega) (by omega)
  have t0 := t 0 (by omega)
  have t1 := t 1 (by omega)
  have t2 := t 2 (by omega)
  have t3 := t 3 (by omega)
  have t4 := t 4 (by omega)
  have t5 := t 5 (by omega)
  have ends : f 0 2 = f 0 0 ∧ f 0 5 = f 0 0 ∧ f 0 3 = f 0 0 ∧ f (i + 2) 1 = f 0 0 ∧
      f (i + 2) 4 = f 0 0 := by
    rcases hσ.six hh with h | h <;> obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h <;>
      simp only [h0, h1, h2, h3, h4, h5] at t0 t1 t2 t3 t4 t5 <;> grind
  intro j hj k hk
  rcases (by omega : j = 0 ∨ 1 ≤ j ∧ j ≤ i + 1 ∨ j = i + 2) with rfl | h | rfl
  · interval_cases k <;> grind
  · obtain ⟨d1, d2⟩ := rows j h.1 h.2
    rcases (by omega : k ≤ 2 ∨ 3 ≤ k) with h3 | h3
    · rw [d1 k h3, ends.1]
    · rw [d2 k h3 (by omega), ends.2.1]
  · interval_cases k <;> grind

/-- The rows between the first and the last, for five columns: each is in one piece, and they are
all joined. -/
theorem rows_eq {X : Type} {f : ℕ → ℕ → X} {n v : ℕ} (n1 : 1 ≤ n)
    (up : ∀ j ≤ n, f j (4 * ((j + v + 1) % 2)) = f (j + 1) (4 * ((j + v + 1) % 2)))
    (link : ∀ j ≤ n, ∀ k, k % 2 = (j + v) % 2 → k ≤ 3 →
      f j k = f j (k + 1) ∧ f (j + 1) k = f (j + 1) (k + 1)) :
    (∀ j, 1 ≤ j → j ≤ n → ∀ k ≤ 4, f j k = f 0 (4 * ((v + 1) % 2))) ∧
      f (n + 1) (4 * ((n + v + 1) % 2)) = f 0 (4 * ((v + 1) % 2)) := by
  have piece : ∀ j, 1 ≤ j → j ≤ n → ∀ k ≤ 4, f j 0 = f j k := fun j h1 h2 k hk =>
    along_eq (by omega) fun k' _ h3 => by
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rcases (by omega : k' % 2 = (j + 1 + v) % 2 ∨ k' % 2 = (j + v) % 2) with e | e
      · exact (link (j + 1) h2 k' e (by omega)).1
      · exact (link j (by omega) k' e (by omega)).2
  have rows : ∀ j, 1 ≤ j → j ≤ n → f j 0 = f 0 (4 * ((v + 1) % 2)) := by
    intro j h1
    induction j, h1 using Nat.le_induction with
    | base =>
      intro h
      have := up 0 (by omega)
      rw [zero_add] at this
      rw [this]
      exact piece 1 le_rfl h _ (by omega)
    | succ j h1 ih =>
      intro h
      rw [← ih (by omega), piece j h1 (by omega) _ (by omega : 4 * ((j + v + 1) % 2) ≤ 4),
        up j (by omega)]
      exact piece (j + 1) (by omega) h _ (by omega)
  refine ⟨fun j h1 h2 k hk => (piece j h1 h2 k hk).symm.trans (rows j h1 h2), ?_⟩
  rw [← up n le_rfl, ← piece n n1 le_rfl _ (by omega), rows n n1 le_rfl]

theorem even_joins_few [NeZero q] (even : g % 2 = 0) (g2 : 2 ≤ g) (hq : 5 ≤ q)
    (hh : Nat.gcd t q = 3 ∨ t = 1) :
    JoinsColumns g (q := q) t (On (stack g 0 0)) (On (stack g 0 2)) := by
  refine joinsColumns_strip (w := 5) (fun j k => by unfold stack; omega)
    (fun j k => by unfold stack; omega) hq (by rcases hh with h | rfl <;> simp_all)
    fun X f σ hσ up top link last => ?_
  unfold stack at up top link last
  obtain ⟨i, rfl⟩ : ∃ i, g = i + 2 := ⟨g - 2, by omega⟩
  have l1 := link 0 0 (by omega) (by omega)
  have l2 := link 0 2 (by omega) (by omega)
  have m1 := link i 0 (by omega) (by omega)
  have m2 := link i 2 (by omega) (by omega)
  have main : f (i + 1) 4 = f 0 4 ∧ ∀ j, 1 ≤ j → j ≤ i → ∀ k ≤ 4, f j k = f 0 4 := by
    rcases (by omega : i = 0 ∨ 1 ≤ i) with rfl | i1
    · exact ⟨(up 0 4 (by omega) (by omega) (by omega) (by omega) (by omega)).symm,
        fun j h1 h2 => by omega⟩
    · obtain ⟨h1, h2⟩ := rows_eq (f := f) (v := 0) i1
        (fun j hj => up j _ (by omega) (by omega) (by omega) (by omega) (by omega))
        fun j hj k h1 h2 => link j k (by omega) (by omega)
      rw [show (i + 0 + 1) % 2 = 1 by omega] at h2
      exact ⟨h2, h1⟩
  obtain ⟨c, rows⟩ := main
  have t : ∀ k < 5, f (i + 1) k = f 0 (σ k) := fun k hk =>
    top (i + 1) k (by omega) hk (by omega) (by omega) (by omega)
  have t0 := t 0 (by omega)
  have t1 := t 1 (by omega)
  have t2 := t 2 (by omega)
  have t3 := t 3 (by omega)
  have t4 := t 4 (by omega)
  have ends : f 0 4 = f 0 0 ∧ f 0 2 = f 0 0 ∧ f (i + 1) 0 = f 0 0 ∧ f (i + 1) 2 = f 0 0 := by
    rcases hσ.five hh with h | h <;> obtain ⟨h0, h1, h2, h3, h4⟩ := h <;>
      simp only [h0, h1, h2, h3, h4] at t0 t1 t2 t3 t4 <;> grind
  intro j hj k hk
  rcases (by omega : j = 0 ∨ 1 ≤ j ∧ j ≤ i ∨ j = i + 1) with rfl | h | rfl
  · interval_cases k <;> grind
  · rw [rows j h.1 h.2 k (by omega), ends.1]
  · interval_cases k <;> grind

/-! ### One circle, with a shift by two places -/

theorem odd_joins_two [NeZero q] (odd : g % 2 = 1) (g3 : 3 ≤ g) (hq : 5 ≤ q)
    (hh : Nat.gcd 2 q = 1) :
    JoinsColumns g (q := q) (2 : ℕ) (On (stack g 1 0)) (On (stack g 1 2)) := by
  refine joinsColumns_strip (w := 5) (fun j k => by unfold stack; omega)
    (fun j k => by unfold stack; omega) hq (by omega) fun X f σ hσ up top link last => ?_
  unfold stack at up top link last
  obtain ⟨i, rfl⟩ : ∃ i, g = i + 3 := ⟨g - 3, by omega⟩
  have l1 := link 0 1 (by omega) (by omega)
  have l2 := link 0 3 (by omega) (by omega)
  have m1 := link (i + 1) 0 (by omega) (by omega)
  have m2 := link (i + 1) 2 (by omega) (by omega)
  obtain ⟨rows, c⟩ := rows_eq (f := f) (v := 1) (n := i + 1) (by omega)
    (fun j hj => up j _ (by omega) (by omega) (by omega) (by omega) (by omega))
    fun j hj k h1 h2 => link j k (by omega) (by omega)
  rw [show (i + 1 + 1 + 1) % 2 = 1 by omega] at c
  simp only [Nat.reduceAdd, Nat.reduceMod, mul_zero, mul_one] at rows c
  have t : ∀ k < 5, f (i + 2) k = f 0 (σ k) := fun k hk =>
    top (i + 2) k (by omega) hk (by omega) (by omega) (by omega)
  have t0 := t 0 (by omega)
  have t1 := t 1 (by omega)
  have t2 := t 2 (by omega)
  have t3 := t 3 (by omega)
  have t4 := t 4 (by omega)
  obtain ⟨h0, h1, h2, h3, h4⟩ := hσ.two hh
  simp only [h0, h1, h2, h3, h4] at t0 t1 t2 t3 t4
  intro j hj k hk
  rcases (by omega : j = 0 ∨ 1 ≤ j ∧ j ≤ i + 1 ∨ j = i + 2) with rfl | h | rfl
  · interval_cases k <;> grind
  · exact (rows j h.1 h.2 k (by omega)).symm
  · interval_cases k <;> grind

/-- The squares of `c`: a stack without its square below the last row, but with one above it. -/
def skipped (g : ℕ) (j k : ℕ) : Prop := j < g ∧ j + 2 ≠ g ∧ k = 2 + (j + 1) % 2

theorem skipped_apart (even : g % 2 = 0) (hq : 6 ≤ q) :
    Apart g (q := q) (2 : ℕ) (On (stack g 1 0)) (On (skipped g)) ∧
      Apart g (q := q) (2 : ℕ) (On (skipped g)) (On (stack g 1 0)) := by
  constructor <;> refine apart_strip (w := 5) ?_ ?_ (by omega) (by omega) fun j hj k => ?_ <;>
    simp only [stack, skipped]
  all_goals first
    | omega
    | exact fun h => ⟨by omega, by omega, by omega, fun h' => by omega,
        fun h' k' h'' => by omega⟩

theorem skipped_joins [NeZero q] (even : g % 2 = 0) (g4 : 4 ≤ g) (hq : 6 ≤ q) :
    JoinsRows g (q := q) (2 : ℕ) (On (skipped g)) := by
  refine joinsRows_strip (w := 5) (fun j k => by unfold skipped; omega) (by omega)
    (fun j k h => by unfold skipped; omega) fun X f turn along up last => ?_
  unfold skipped at along up last
  obtain ⟨i, rfl⟩ : ∃ i, g = i + 4 := ⟨g - 4, by omega⟩
  have arc : ∀ j < i + 4, ∀ u v, u ≤ v → v ≤ q →
      (∀ k, u ≤ k → k < v → ¬ (k = 2 + (j + 1) % 2 ∧ j ≠ i + 2) ∧
        ¬ (1 ≤ j ∧ j ≤ i + 2 ∧ k = 2 + j % 2) ∧ ¬ (j = 0 ∧ k = 4)) → f j u = f j v :=
    fun j hj u v h1 h2 h => along_eq h1 fun k h3 h4 => by
      have := h k h3 h4
      exact along j hj k (by omega) (by omega) (by omega) (by omega)
  have mid : ∀ j, 1 ≤ j → j ≤ i + 3 → ∀ k ≤ q, k ≠ 3 → f j k = f j 0 := fun j h1 h2 k h3 h4 => by
    rcases (by omega : k ≤ 2 ∨ 4 ≤ k) with h | h
    · exact (arc j (by omega) 0 k (by omega) h3 (by omega)).symm
    · exact (arc j (by omega) k q h3 le_rfl (by omega)).trans (turn j)
  have one : ∀ j ≤ i + 2, f 0 3 = f j 3 := fun j hj => up_eq (by omega) fun i' _ hi => by
    rcases Nat.mod_two_eq_zero_or_one i' with e | e
    · exact (up i' 3 (by omega) (by omega)).1
    · exact (up i' 2 (by omega) (by omega)).2
  have zero : ∀ j, 1 ≤ j → j ≤ i + 2 → f 1 0 = f j 0 := fun j h1 hj => up_eq h1 fun i' h2 hi => by
    rcases Nat.mod_two_eq_zero_or_one i' with e | e
    · rw [← mid i' (by omega) (by omega) 4 (by omega) (by omega),
        ← mid (i' + 1) (by omega) (by omega) 4 (by omega) (by omega)]
      exact (up i' 3 (by omega) (by omega)).2
    · rw [← mid i' (by omega) (by omega) 2 (by omega) (by omega),
        ← mid (i' + 1) (by omega) (by omega) 2 (by omega) (by omega)]
      exact (up i' 2 (by omega) (by omega)).1
  have a0 : f 0 0 = f 0 3 := arc 0 (by omega) 0 3 (by omega) (by omega) (by omega)
  have a1 := one (i + 2) le_rfl
  have a2 : f (i + 2) 2 = f (i + 2) 0 := mid _ (by omega) (by omega) 2 (by omega) (by omega)
  have a3 : f (i + 2) 3 = f (i + 2) 4 := arc _ (by omega) 3 4 (by omega) (by omega) (by omega)
  have a4 : f (i + 2) 4 = f (i + 2) 0 := mid _ (by omega) (by omega) 4 (by omega) (by omega)
  have a5 := zero (i + 2) (by omega) le_rfl
  have b1 := (up 0 3 (by omega) (by omega)).2
  have b2 : f 1 4 = f 1 0 := mid 1 le_rfl (by omega) 4 (by omega) (by omega)
  obtain ⟨l1, l2⟩ := last (i + 3) 2 (by omega) (by omega)
  have l3 : f (i + 3) 2 = f (i + 3) 0 := mid _ (by omega) (by omega) 2 (by omega) (by omega)
  have l4 : f (i + 3) 3 = f (i + 3) 4 := arc _ (by omega) 3 4 (by omega) (by omega) (by omega)
  have l5 : f (i + 3) 4 = f (i + 3) 0 := mid _ (by omega) (by omega) 4 (by omega) (by omega)
  simp only [zero_add, Nat.reduceAdd] at b1 l1 l2
  have z : f 1 0 = f 0 0 ∧ f 0 4 = f 0 0 ∧ f (i + 3) 0 = f 0 0 ∧ f (i + 3) 3 = f 0 0 := by grind
  intro j hj k hk
  rcases (by omega : j = 0 ∨ 1 ≤ j ∧ j ≤ i + 2 ∨ j = i + 3) with rfl | h | rfl
  · rcases (by omega : k ≤ 3 ∨ k = 4 ∨ 5 ≤ k) with h | rfl | h
    · exact arc 0 hj 0 k (by omega) (by omega) (by omega)
    · exact z.2.1.symm
    · exact ((arc 0 hj k q (by omega) le_rfl (by omega)).trans (turn 0)).symm
  · rcases eq_or_ne k 3 with rfl | h4
    · exact a0.trans (one j h.2)
    · rw [mid j h.1 (by omega) k (by omega) h4, ← zero j h.1 h.2, z.1]
  · rcases eq_or_ne k 3 with rfl | h4
    · exact z.2.2.2.symm
    · rw [mid _ (by omega) le_rfl k (by omega) h4, z.2.2.1]

theorem skipped_joins_a [NeZero q] (even : g % 2 = 0) (g4 : 4 ≤ g) (hq : 5 ≤ q)
    (hh : Nat.gcd 2 q = 1) :
    JoinsColumns g (q := q) (2 : ℕ) (On (stack g 1 0)) (On (skipped g)) := by
  refine joinsColumns_strip (w := 5) (fun j k => by unfold stack; omega)
    (fun j k => by unfold skipped; omega) hq (by omega) fun X f σ hσ up top link last => ?_
  unfold stack skipped at up top link last
  obtain ⟨i, rfl⟩ : ∃ i, g = i + 4 := ⟨g - 4, by omega⟩
  have l1 := link 0 1 (by omega) (by omega)
  have l2 := link 0 3 (by omega) (by omega)
  have m1 := link (i + 1) 0 (by omega) (by omega)
  have m2 := link (i + 1) 2 (by omega) (by omega)
  have n1 := link (i + 2) 1 (by omega) (by omega)
  have u0 := up (i + 2) 0 (by omega) (by omega) (by omega) (by omega) (by omega)
  have u3 := up (i + 2) 3 (by omega) (by omega) (by omega) (by omega) (by omega)
  have u4 := up (i + 2) 4 (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨rows, c⟩ := rows_eq (f := f) (v := 1) (n := i + 1) (by omega)
    (fun j hj => up j _ (by omega) (by omega) (by omega) (by omega) (by omega))
    fun j hj k h1 h2 => link j k (by omega) (by omega)
  rw [show (i + 1 + 1 + 1) % 2 = 1 by omega] at c
  simp only [Nat.reduceAdd, Nat.reduceMod, mul_zero, mul_one] at rows c
  have t : ∀ k < 5, k ≠ 2 → k ≠ 3 → f (i + 3) k = f 0 (σ k) := fun k hk h2 h3 =>
    top (i + 3) k (by omega) hk (by omega) (by omega) (by omega)
  have t0 := t 0 (by omega) (by omega) (by omega)
  have t1 := t 1 (by omega) (by omega) (by omega)
  have t4 := t 4 (by omega) (by omega) (by omega)
  have t2 := last (i + 3) 2 (by omega) (by omega)
  obtain ⟨h0, h1, h2, h3, h4⟩ := hσ.two hh
  simp only [Nat.reduceAdd, h0, h1, h2, h3, h4] at t0 t1 t2 t4
  intro j hj k hk
  rcases (by omega : j = 0 ∨ 1 ≤ j ∧ j ≤ i + 1 ∨ j = i + 2 ∨ j = i + 3) with rfl | h | rfl | rfl
  · interval_cases k <;> grind
  · exact (rows j h.1 h.2 k (by omega)).symm
  · interval_cases k <;> grind
  · interval_cases k <;> grind

/-- Two rows: one square of `c`, above the last row. -/
def lastOne (j k : ℕ) : Prop := j = 1 ∧ k = 0

theorem lastOne_apart (hq : 5 ≤ q) :
    Apart 2 (q := q) (2 : ℕ) (On (stack 2 1 0)) (On lastOne) ∧
      Apart 2 (q := q) (2 : ℕ) (On lastOne) (On (stack 2 1 0)) := by
  constructor <;> refine apart_strip (w := 5) ?_ ?_ hq (by omega) fun j hj k => ?_ <;>
    simp only [stack, lastOne]
  all_goals first
    | omega
    | exact fun h => ⟨by omega, by omega, by omega, fun h' => by omega,
        fun h' k' h'' => by omega⟩

theorem lastOne_joins [NeZero q] (hq : 5 ≤ q) :
    JoinsRows 2 (q := q) (2 : ℕ) (On lastOne) := by
  refine joinsRows_strip (w := 5) (fun j k => by unfold lastOne; omega) hq
    (fun j k h => by unfold lastOne; omega) fun X f turn along up last => ?_
  unfold lastOne at along up last
  have a1 : ∀ k ≤ 2, f 0 0 = f 0 k := fun k hk => along_eq (by omega) fun k' _ h =>
    along 0 (by omega) k' (by omega) (by omega) (by omega) (by omega)
  have a2 : ∀ k, 3 ≤ k → k ≤ q → f 0 k = f 0 0 := fun k hk hk' =>
    (along_eq hk' fun k' _ h =>
      along 0 (by omega) k' (by omega) (by omega) (by omega) (by omega)).trans (turn 0)
  have a3 : ∀ k, 1 ≤ k → k ≤ q → f 1 k = f 1 0 := fun k hk hk' =>
    (along_eq hk' fun k' _ h =>
      along 1 (by omega) k' (by omega) (by omega) (by omega) (by omega)).trans (turn 1)
  have l := (last 1 0 rfl (by omega)).1
  have z : f 1 0 = f 0 0 := l.trans (a1 2 le_rfl).symm
  intro j hj k hk
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · rcases (by omega : k ≤ 2 ∨ 3 ≤ k) with h | h
    exacts [a1 k h, (a2 k h (by omega)).symm]
  · rcases (by omega : k = 0 ∨ 1 ≤ k) with rfl | h
    exacts [z.symm, z.symm.trans (a3 k h (by omega)).symm]

theorem lastOne_joins_a [NeZero q] (hq : 5 ≤ q) (hh : Nat.gcd 2 q = 1) :
    JoinsColumns 2 (q := q) (2 : ℕ) (On (stack 2 1 0)) (On lastOne) := by
  refine joinsColumns_strip (w := 5) (fun j k => by unfold stack; omega)
    (fun j k => by unfold lastOne; omega) hq (by omega) fun X f σ hσ up top link last => ?_
  unfold stack lastOne at up top link last
  have l1 := link 0 1 (by omega) (by omega)
  have u0 := up 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
  have u3 := up 0 3 (by omega) (by omega) (by omega) (by omega) (by omega)
  have u4 := up 0 4 (by omega) (by omega) (by omega) (by omega) (by omega)
  have t0 := last 1 0 rfl (by omega)
  have t2 := top 1 2 rfl (by omega) (by omega) (by omega) (by omega)
  have t3 := top 1 3 rfl (by omega) (by omega) (by omega) (by omega)
  have t4 := top 1 4 rfl (by omega) (by omega) (by omega) (by omega)
  obtain ⟨h0, h1, h2, h3, h4⟩ := hσ.two hh
  simp only [zero_add, Nat.reduceAdd, h0, h1, h2, h3, h4] at l1 u0 u3 u4 t0 t2 t3 t4
  intro j hj k hk
  interval_cases j <;> interval_cases k <;> grind

end LiftedTours.RowSheet
