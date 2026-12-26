module

public import MusicConjectures.Paths.ZigzagRows
public import Mathlib.Tactic.LinearCombination

/-!
# A gap given away whole, and one exchange more: rows and columns

The grid of a bundle of tours (`LiftedTours.lean`), `m` heights, `m ≥ 6` even, and the columns `0`
to `N`, `N` odd. As in `ZigzagRows.lean`, the last gap is given away whole. Now every other gap but
the first has a single exchange, so their number `N - 1` is even.

* `heights`: the heights 0 and 1 in turn, but 0, 2, 1, 3 in four gaps in a row. Two neighbours among
  these four then have the same parity.
* `ring_rows`: the rows are one tour.
* `ring_columns`: what is left of the step `s`. The columns `X` to `N` and the column 0 are joined
  in a ring, with an odd number of columns. Each exchange cuts the column beside it, so a column is
  two arcs; from one column to the next the arcs trade places, an odd number of times round the
  ring, so the two are one.
-/

@[expose] public section

namespace LiftedTours

variable {α : Type*}

/-- The height of the exchange in the gap `g`: 0, 2, 1, 3 from the gap `a` on, 0 and 1 in turn
elsewhere. -/
def heights (a g : ℕ) : ℤ :=
  if g = a + 1 then 2 else if g = a + 2 then 1 else if g = a + 3 then 3 else
    if g % 2 = 1 then 0 else 1

theorem heights_nonneg (a g : ℕ) : 0 ≤ heights a g := by unfold heights; split_ifs <;> omega

theorem heights_le (a g : ℕ) : heights a g ≤ 3 := by unfold heights; split_ifs <;> omega

/-- **One gap given away and an exchange in every other gap but the first, the rows.** -/
theorem ring_rows {β : ℕ → ℤ → α} {m N a : ℕ} (hm : m % 2 = 0) (h6 : 6 ≤ m) (oN : N % 2 = 1)
    (oa : a % 2 = 1) (aN : a + 4 ≤ N) (per : ∀ g y y', (m : ℤ) ∣ y - y' → β g y = β g y')
    (straight : ∀ g < N, ∀ y, (1 ≤ g → ¬ (m : ℤ) ∣ y - heights a g ∧
      ¬ (m : ℤ) ∣ y - 1 - heights a g) → β g y = β (g + 1) y)
    (turn : ∀ g, 1 ≤ g → g < N → β g (heights a g) = β g (heights a g + 1) ∧
      β (g + 1) (heights a g) = β (g + 1) (heights a g + 1))
    (left : ∀ y : ℤ, y % 2 = 1 → β 0 y = β 0 (y + 1))
    (right : ∀ y : ℤ, y % 2 = 0 → β N y = β N (y + 1)) :
    ∀ g ≤ N, ∀ y, β g y = β 0 0 := by
  set M := β 0 0 with hM
  have row : ∀ g < N, ∀ y : ℤ, 0 ≤ y → y < m →
      (1 ≤ g → y ≠ heights a g ∧ y ≠ heights a g + 1) → β g y = β (g + 1) y := by
    intro g hg y h1 h2 h3
    have b1 := heights_nonneg a g
    have b2 := heights_le a g
    refine straight g hg y fun hg1 => ⟨fun h => ?_, fun h => ?_⟩
    · have := small h (by omega) (by omega); exact (h3 hg1).1 (by omega)
    · have := small h (by omega) (by omega); exact (h3 hg1).2 (by omega)
  -- the rows from 5 up have no exchange
  have free : ∀ y : ℤ, 5 ≤ y → y < m → ∀ g ≤ N, β g y = β 0 y := by
    intro y h1 h2 g
    induction g with
    | zero => intro _; rfl
    | succ g ih =>
      intro hg
      have b2 := heights_le a g
      rw [← row g (by omega) y (by omega) h2 fun _ => by omega, ih (by omega)]
  have down : ∀ n : ℕ, 5 ≤ (m : ℤ) - 1 - n → β 0 (m - 1 - n) = M := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [left _ (by omega)]
      exact per _ _ _ (by simp)
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      have e : (m : ℤ) - 1 - (n + 1) + 1 = m - 1 - n := by ring
      rcases Int.emod_two_eq_zero_or_one ((m : ℤ) - 1 - (n + 1)) with h | h
      · rw [← free _ hn (by omega) N le_rfl, right _ h, e, free _ (by omega) (by omega) N le_rfl,
          ih (by omega)]
      · rw [left _ h, e, ih (by omega)]
  have high : ∀ y : ℤ, 5 ≤ y → y < m → ∀ g ≤ N, β g y = M := by
    intro y h1 h2 g hg
    rw [free y h1 h2 g hg]
    have := down (m - 1 - y).toNat (by omega)
    rwa [show (m : ℤ) - 1 - ((m - 1 - y).toNat : ℕ) = y by omega] at this
  -- what is known of a column before a pair, and what it gives once the next columns are known
  let Full : ℕ → Prop := fun g => β g 0 = M ∧ β g 1 = M ∧ β g 2 = M ∧ β g 3 = M ∧ β g 4 = M
  let W : ℕ → Prop := fun g => (β g 0 = M ∧ β g 1 = β g 2 ∧ β g 3 = β g 4) ∧
    (Full g → ∀ g' ≤ g, Full g')
  have w1 : W 1 := by
    have h := fun y h1 h2 => row 0 (by omega) y h1 h2 (by omega)
    have h0 := h 0 le_rfl (by omega)
    have h1 := h 1 (by omega) (by omega)
    have h2 := h 2 (by omega) (by omega)
    have h3 := h 3 (by omega) (by omega)
    have h4 := h 4 (by omega) (by omega)
    have l1 := left 1 (by omega)
    have l3 := left 3 (by omega)
    norm_num at h0 h1 h2 h3 h4 l1 l3
    refine ⟨⟨h0.symm, by rw [← h1, ← h2, l1], by rw [← h3, ← h4, l3]⟩, ?_⟩
    rintro ⟨a0, a1, a2, a3, a4⟩ g' hg'
    obtain rfl | rfl : g' = 0 ∨ g' = 1 := by omega
    · exact ⟨rfl, h1.trans a1, h2.trans a2, h3.trans a3, h4.trans a4⟩
    · exact ⟨a0, a1, a2, a3, a4⟩
  have pair : ∀ g, 1 ≤ g → g + 2 ≤ N → heights a g = 0 → heights a (g + 1) = 1 → W g →
      W (g + 2) := by
    rintro g g1 gN e1 e2 ⟨⟨p0, p1, p3⟩, back⟩
    have r1 := row g (by omega)
    have r2 := row (g + 1) (by omega)
    obtain ⟨t1, t2⟩ := turn g g1 (by omega)
    obtain ⟨t3, t4⟩ := turn (g + 1) (by omega) (by omega)
    rw [e1] at r1 t1 t2
    rw [e2] at r2 t3 t4
    have x2 := r1 2 (by omega) (by omega) (by omega)
    have x3 := r1 3 (by omega) (by omega) (by omega)
    have x4 := r1 4 (by omega) (by omega) (by omega)
    have y0 := r2 0 (by omega) (by omega) (by omega)
    have y3 := r2 3 (by omega) (by omega) (by omega)
    have y4 := r2 4 (by omega) (by omega) (by omega)
    norm_num at t1 t2 t3 t4
    have a1 : β g 1 = M := t1.symm.trans p0
    have a2 : β g 2 = M := p1.symm.trans a1
    have b2 : β (g + 1) 2 = M := x2.symm.trans a2
    have b1 : β (g + 1) 1 = M := t3.trans b2
    have b0 : β (g + 1) 0 = M := t2.trans b1
    refine ⟨⟨y0.symm.trans b0, t4, ?_⟩, ?_⟩
    · exact (x3.trans y3).symm.trans (p3.trans (x4.trans y4))
    · rintro f g' hg'
      have f' := f
      obtain ⟨-, -, -, f3, f4⟩ := f'
      have F1 : Full (g + 1) := ⟨b0, b1, b2, y3.trans f3, y4.trans f4⟩
      obtain h | rfl | rfl : g' ≤ g ∨ g' = g + 1 ∨ g' = g + 2 := by omega
      exacts [back ⟨p0, a1, a2, x3.trans F1.2.2.2.1, x4.trans F1.2.2.2.2⟩ g' h, F1, f]
  have four : W a → W (a + 4) := by
    rintro ⟨⟨p0, p1, p3⟩, back⟩
    have r1 := row a (by omega)
    have r2 := row (a + 1) (by omega)
    have r3 := row (a + 2) (by omega)
    have r4 := row (a + 3) (by omega)
    obtain ⟨t1, t1'⟩ := turn a (by omega) (by omega)
    obtain ⟨t2, t2'⟩ := turn (a + 1) (by omega) (by omega)
    obtain ⟨t3, t3'⟩ := turn (a + 2) (by omega) (by omega)
    obtain ⟨t4, t4'⟩ := turn (a + 3) (by omega) (by omega)
    rw [show heights a a = 0 by unfold heights; split_ifs <;> omega] at r1 t1 t1'
    rw [show heights a (a + 1) = 2 by unfold heights; split_ifs <;> omega] at r2 t2 t2'
    rw [show heights a (a + 2) = 1 by unfold heights; split_ifs <;> omega] at r3 t3 t3'
    rw [show heights a (a + 3) = 3 by unfold heights; split_ifs <;> omega] at r4 t4 t4'
    have x2 := r1 2 (by omega) (by omega) (by omega)
    have x3 := r1 3 (by omega) (by omega) (by omega)
    have x4 := r1 4 (by omega) (by omega) (by omega)
    have y0 := r2 0 (by omega) (by omega) (by omega)
    have y1 := r2 1 (by omega) (by omega) (by omega)
    have y4 := r2 4 (by omega) (by omega) (by omega)
    have z0 := r3 0 (by omega) (by omega) (by omega)
    have z3 := r3 3 (by omega) (by omega) (by omega)
    have z4 := r3 4 (by omega) (by omega) (by omega)
    have w0 := r4 0 (by omega) (by omega) (by omega)
    have w1 := r4 1 (by omega) (by omega) (by omega)
    have w2 := r4 2 (by omega) (by omega) (by omega)
    norm_num [add_assoc] at t1 t1' t2 t2' t3 t3' t4 t4' x2 x3 x4 y0 y1 y4 z0 z3 z4 w0 w1 w2
    have a1 : β a 1 = M := t1.symm.trans p0
    have a2 : β a 2 = M := p1.symm.trans a1
    have b2 : β (a + 1) 2 = M := x2.symm.trans a2
    have b3 : β (a + 1) 3 = M := t2.symm.trans b2
    have a3 : β a 3 = M := x3.trans b3
    have a4 : β a 4 = M := p3.symm.trans a3
    have b4 : β (a + 1) 4 = M := x4.symm.trans a4
    have c4 : β (a + 2) 4 = M := y4.symm.trans b4
    have d4 : β (a + 3) 4 = M := z4.symm.trans c4
    have d3 : β (a + 3) 3 = M := t4.trans d4
    have c3 : β (a + 2) 3 = M := z3.trans d3
    have c2 : β (a + 2) 2 = M := t2'.trans c3
    have c1 : β (a + 2) 1 = M := t3.trans c2
    have b1 : β (a + 1) 1 = M := y1.trans c1
    have b0 : β (a + 1) 0 = M := t1'.trans b1
    have c0 : β (a + 2) 0 = M := y0.symm.trans b0
    have d0 : β (a + 3) 0 = M := z0.symm.trans c0
    refine ⟨⟨w0.symm.trans d0, w1.symm.trans (t3'.trans w2), t4'⟩, ?_⟩
    rintro f g' hg'
    obtain h | rfl | rfl | rfl | rfl :
      g' ≤ a ∨ g' = a + 1 ∨ g' = a + 2 ∨ g' = a + 3 ∨ g' = a + 4 := by omega
    exacts [back ⟨p0, a1, a2, a3, a4⟩ g' h, ⟨b0, b1, b2, b3, b4⟩, ⟨c0, c1, c2, c3, c4⟩,
      ⟨d0, w1.trans f.2.1, w2.trans f.2.2.1, d3, d4⟩, f]
  have calm : ∀ g, g % 2 = 1 → g + 2 ≤ a ∨ a + 4 ≤ g →
      heights a g = 0 ∧ heights a (g + 1) = 1 := by
    intro g h1 h2
    constructor <;> unfold heights <;> split_ifs <;> omega
  have before : ∀ j, 1 + 2 * j ≤ a → W (1 + 2 * j) := by
    intro j
    induction j with
    | zero => intro _; exact w1
    | succ j ih =>
      intro hj
      exact pair (1 + 2 * j) (by omega) (by omega) (calm _ (by omega) (by omega)).1
        (calm _ (by omega) (by omega)).2 (ih (by omega))
  have after : ∀ j, a + 4 + 2 * j ≤ N → W (a + 4 + 2 * j) := by
    intro j
    induction j with
    | zero =>
      intro _
      have := before (a / 2) (by omega)
      rw [show 1 + 2 * (a / 2) = a by omega] at this
      exact four this
    | succ j ih =>
      intro hj
      exact pair (a + 4 + 2 * j) (by omega) (by omega) (calm _ (by omega) (by omega)).1
        (calm _ (by omega) (by omega)).2 (ih (by omega))
  obtain ⟨⟨p0, p1, p3⟩, back⟩ := after ((N - a - 4) / 2) (by omega)
  rw [show a + 4 + 2 * ((N - a - 4) / 2) = N by omega] at p0 p1 p3 back
  have q0 := right 0 (by omega)
  have q2 := right 2 (by omega)
  norm_num at q0 q2
  have n1 : β N 1 = M := q0.symm.trans p0
  have n2 : β N 2 = M := p1.symm.trans n1
  have n3 : β N 3 = M := q2.symm.trans n2
  have all := back ⟨p0, n1, n2, n3, p3.symm.trans n3⟩
  intro g hg
  refine Block.round (by omega) (per g) fun y h1 h2 => ?_
  rcases lt_or_ge y 5 with h3 | h3
  · obtain ⟨f0, f1, f2, f3, f4⟩ := all g hg
    obtain rfl | rfl | rfl | rfl | rfl : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
    exacts [f0, f1, f2, f3, f4]
  · exact high y h3 h2 g hg

/-- A column cut at the heights `u` and `v`: the arc from above `u` ends at `v`. -/
theorem arc {m : ℕ} (hm : 0 < m) {f : ℤ → α} (per : ∀ y y', (m : ℤ) ∣ y - y' → f y = f y')
    {u v : ℤ} (h : ∀ y, ¬ (m : ℤ) ∣ y - u → ¬ (m : ℤ) ∣ y - v → f y = f (y + 1)) :
    f (u + 1) = f v := by
  have a0 := Int.emod_nonneg (v - u - 1) (show (m : ℤ) ≠ 0 by omega)
  have a1 := Int.emod_lt_of_pos (v - u - 1) (show (0 : ℤ) < m by omega)
  have a2 := Int.emod_add_mul_ediv (v - u - 1) m
  set n := (v - u - 1) % (m : ℤ)
  have key : ∀ k : ℕ, (k : ℤ) ≤ n → f (u + 1) = f (u + 1 + k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      push_cast at hk
      rw [ih (by omega), h (u + 1 + k) (fun h' => ?_) fun h' => ?_]
      · congr 1; push_cast; ring
      · have := small (z := (k : ℤ) + 1) (by convert h' using 1; ring) (by omega) (by omega)
        omega
      · have h2 := Int.dvd_add h' (Int.dvd_mul_right (m : ℤ) ((v - u - 1) / m))
        rw [show u + 1 + (k : ℤ) - v + m * ((v - u - 1) / m) = k - n by
          linear_combination a2] at h2
        have := small h2 (by omega) (by omega)
        omega
  rw [key n.toNat (by omega), Int.toNat_of_nonneg a0]
  exact per _ _ ⟨-((v - u - 1) / m), by linear_combination a2⟩

/-- **Two gaps given away and an exchange in every other gap but the first, the columns.** The
column 0 has no edge of `s` left; it is joined whole to the column `N`, and by the other tour to the
column `X`. -/
theorem ring_columns {ρ : ℕ → ℤ → α} {m N X : ℕ} {r : ℕ → ℤ} {c w : ℤ} (hm : 0 < m)
    (X2 : 2 ≤ X) (XN : X < N) (eX : X % 2 = 0) (oN : N % 2 = 1)
    (per : ∀ g y y', (m : ℤ) ∣ y - y' → ρ g y = ρ g y')
    (link : ∀ g, 1 ≤ g → g < N →
      ρ g (r g) = ρ (g + 1) (r g) ∧ ρ g (r g + 1) = ρ (g + 1) (r g + 1))
    (v : ∀ g, 1 ≤ g → g < N → g ≠ X → ∀ y, ¬ (m : ℤ) ∣ y - r g →
      (1 < g → ¬ (m : ℤ) ∣ y - r (g - 1)) → ρ g y = ρ g (y + 1))
    (zN : ∀ y, ρ N y = ρ 0 (y + c)) (zX : ∀ y, ρ 0 y = ρ X (y + w))
    (vN : ∀ y : ℤ, y % 2 = 1 → ¬ (m : ℤ) ∣ y - r (N - 1) → ρ N y = ρ N (y + 1))
    (vX : ∀ y : ℤ, (y - (c + w)) % 2 = 0 → ¬ (m : ℤ) ∣ y - r (X - 1) → ¬ (m : ℤ) ∣ y - r X →
      ρ X y = ρ X (y + 1)) :
    ∀ g ≤ N, ∀ y, ρ g y = ρ 0 0 := by
  obtain ⟨a1, a2⟩ := chain_up hm per (r := r) (lo := 1) (hi := X)
    (fun g h1 h2 => link g h1 (by omega))
    (fun g h1 h2 y h3 h4 => v g h1 (by omega) (by omega) y h3 h4)
  have NX : ∀ y, ρ N y = ρ X (y + (c + w)) := fun y => by rw [zN, zX, add_assoc]
  -- the last column is cut at two heights only
  have cut : ∀ y, ¬ (m : ℤ) ∣ y - r (N - 1) → ¬ (m : ℤ) ∣ y - (r X - (c + w)) →
      ρ N y = ρ N (y + 1) := by
    intro y h1 h2
    rcases Int.emod_two_eq_zero_or_one y with h | h
    · rw [NX, NX, add_right_comm]
      by_cases h3 : (m : ℤ) ∣ y + (c + w) - r (X - 1)
      · exact a1 (by omega) _ h3
      · exact vX _ (by omega) h3 fun h4 => h2 (by convert h4 using 1; ring)
    · exact vN y h h1
  set P := ρ N (r (N - 1) + 1) with hP
  set Q := ρ N (r (N - 1)) with hQ
  -- the two arcs trade places from one column to the next
  have trade : ∀ j, X + 1 + j ≤ N →
      (j % 2 = 0 → ρ (N - j) (r (N - j - 1) + 1) = P ∧ ρ (N - j) (r (N - j - 1)) = Q) ∧
        (j % 2 = 1 → ρ (N - j) (r (N - j - 1) + 1) = Q ∧ ρ (N - j) (r (N - j - 1)) = P) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨fun _ => ⟨rfl, rfl⟩, by omega⟩
    | succ j ih =>
      intro hj
      obtain ⟨l1, l2⟩ := link (N - j - 1) (by omega) (by omega)
      have h1 := v (N - j - 1) (by omega) (by omega) (by omega)
      have u1 := arc hm (per (N - j - 1)) (u := r (N - j - 1)) (v := r (N - j - 1 - 1))
        fun y h2 h3 => h1 y h2 fun _ => h3
      have u2 := arc hm (per (N - j - 1)) (u := r (N - j - 1 - 1)) (v := r (N - j - 1))
        fun y h2 h3 => h1 y h3 fun _ => h2
      rw [show N - j - 1 + 1 = N - j by omega] at l1 l2
      rw [show N - (j + 1) = N - j - 1 by omega, u2, ← u1, l1, l2]
      obtain ⟨i1, i2⟩ := ih (by omega)
      exact ⟨fun h => (i2 (by omega)).symm, fun h => (i1 (by omega)).symm⟩
  have PQ : P = Q := by
    have h1 := ((trade (N - (X + 1)) (by omega)).1 (by omega)).2
    rw [show N - (N - (X + 1)) = X + 1 by omega, Nat.add_sub_cancel] at h1
    have h2 := arc hm (per N) cut
    rw [NX (r X - (c + w)), sub_add_cancel, (link X (by omega) XN).1, h1] at h2
    exact h2
  have cN : ∀ y, ρ N y = Q := by
    refine fun y => column_const hm (per N) (x := r X - (c + w)) (fun y h => ?_) y _
    by_cases h1 : (m : ℤ) ∣ y - r (N - 1)
    · rw [per _ _ _ h1, per _ (y + 1) (r (N - 1) + 1) (by convert h1 using 1; ring)]
      exact PQ.symm
    · exact cut y h1 h
  have c0 : ∀ y, ρ 0 y = Q := fun y => by rw [← cN (y - c), zN, sub_add_cancel]
  have cX : ∀ y, ρ X y = Q := fun y => by rw [← c0 (y - w), zX, sub_add_cancel]
  intro g hg y
  rw [c0 0]
  rcases Nat.eq_zero_or_pos g with rfl | h1
  · exact c0 y
  rcases Nat.lt_or_ge X g with h2 | h2
  · rcases Nat.eq_or_lt_of_le hg with rfl | h3
    · exact cN y
    have t := trade (N - g) (by omega)
    rw [show N - (N - g) = g by omega, PQ] at t
    have t' : ρ g (r (g - 1) + 1) = Q ∧ ρ g (r (g - 1)) = Q := by
      rcases Nat.mod_two_eq_zero_or_one (N - g) with h | h
      exacts [t.1 h, t.2 h]
    rw [← t'.2]
    refine column_const hm (per g) (x := r g) (fun y h => ?_) y _
    by_cases h4 : (m : ℤ) ∣ y - r (g - 1)
    · rw [per _ _ _ h4, per _ (y + 1) (r (g - 1) + 1) (by convert h4 using 1; ring), t'.1, t'.2]
    · exact v g h1 h3 (by omega) y h fun _ => h4
  · exact a2 _ cX g h1 h2 y

end LiftedTours
