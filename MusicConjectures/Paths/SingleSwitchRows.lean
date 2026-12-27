module

public import MusicConjectures.Paths.ZigzagRows

/-!
# One square switched at a single height: the rows

Two bundles of tours modulo a step `s` (`LiftedTours.lean`), on the columns `0` to `N` and `m`
heights, `m` even. In the last gap each gives all its edges away, as in `ZigzagRows.lean`. Then the
two bundles exchange the edges of **one** square, at one height only.

* `switch_rows`: the first bundle. Beside its first gap it makes an exchange that cuts off a closed
  tour of four places; the switched square joins this tour to the rest. The other exchanges go by
  pairs, so they are those of `zigzag_rows`.
* `switch_snake`: the second bundle, with no other exchange. It is one tour that runs through the
  rows in turn, up and down; it stays one if it passes the two edges the same way.
-/

@[expose] public section

namespace LiftedTours

variable {α : Type*}

/-- The height of the exchange in the gap `g`: just under 0 in the gap 1; then `h` and `h + 1` in
turn, without the gap `X`. -/
def sideHeight (X : ℕ) (h : ℤ) (g : ℕ) : ℤ :=
  if g = 1 then -1 else if g < X ∧ g % 2 = 0 ∨ X < g ∧ g % 2 = 1 then h else h + 1

/-- A single exchange in every gap from 1 to `N - 1` but `X`. -/
def beside (m N X : ℕ) (h : ℤ) (g : ℕ) (y : ℤ) : Prop :=
  (1 ≤ g ∧ g < N ∧ g ≠ X) ∧ (m : ℤ) ∣ y - sideHeight X h g

/-- **The first bundle.** The edges at the height 0 of the gap 0 and at the height `ζ` of the gap
`j` are taken out, and their ends are joined crosswise. -/
theorem switch_rows {β : ℕ → ℤ → α} {m N X j : ℕ} {h ζ : ℤ} (hm : m % 2 = 0) (h4 : 4 ≤ m)
    (eh : h % 2 = 0) (oN : N % 2 = 1) (X2 : 2 ≤ X) (XN : X < N) (j2 : 2 ≤ j) (jN : j < N)
    (per : ∀ g y y', (m : ℤ) ∣ y - y' → β g y = β g y')
    (straight : ∀ g < N, ∀ y, ¬ beside m N X h g y → ¬ beside m N X h g (y - 1) →
      ¬ (g = 0 ∧ (m : ℤ) ∣ y ∨ g = j ∧ (m : ℤ) ∣ y - ζ) → β g y = β (g + 1) y)
    (turn : ∀ g < N, ∀ y, beside m N X h g y →
      β g y = β g (y + 1) ∧ β (g + 1) y = β (g + 1) (y + 1))
    (left : ∀ y : ℤ, y % 2 = 1 → β 0 y = β 0 (y + 1))
    (right : ∀ y : ℤ, y % 2 = 0 → β N y = β N (y + 1))
    (link : β 0 0 = β j ζ ∧ β 1 0 = β (j + 1) ζ ∨ β 0 0 = β (j + 1) ζ ∧ β 1 0 = β j ζ) :
    ∀ g ≤ N, ∀ y, β g y = β 0 0 := by
  have h2m : (2 : ℤ) ∣ m := by exact_mod_cast Nat.dvd_of_mod_eq_zero hm
  have none0 : ∀ y, ¬ beside m N X h 0 y := fun y h' => by have := h'.1.1; omega
  have one : ∀ y, beside m N X h 1 y ↔ (m : ℤ) ∣ y + 1 := fun y => by
    simp only [beside, sideHeight, ite_true, sub_neg_eq_add]
    exact ⟨fun h' => h'.2, fun h' => ⟨⟨le_rfl, by omega, by omega⟩, h'⟩⟩
  -- the closed tour of four places
  have t1 := turn 1 (by omega) (-1) ((one _).2 (by simp))
  have l0 := left (-1) (by omega)
  have s0 := straight 0 (by omega) (-1) (none0 _) (none0 _) (by
    rintro (⟨-, h'⟩ | ⟨h', -⟩)
    · have := h2m.trans h'; omega
    · omega)
  norm_num at t1 l0 s0
  have e10 : β 1 0 = β 0 0 := by rw [← t1.1, ← s0, l0]
  have ej : β j ζ = β 0 0 ∧ β (j + 1) ζ = β 0 0 := by
    rcases link with ⟨a, b⟩ | ⟨a, b⟩
    exacts [⟨a.symm, b.symm.trans e10⟩, ⟨b.symm.trans e10, a.symm⟩]
  have str : ∀ g, 1 ≤ g → g < N → ∀ y, ¬ beside m N X h g y → ¬ beside m N X h g (y - 1) →
      β g y = β (g + 1) y := by
    intro g g1 gN y a b
    by_cases c : g = j ∧ (m : ℤ) ∣ y - ζ
    · obtain ⟨rfl, c⟩ := c
      rw [per _ _ _ c, per (g + 1) _ _ c, ej.1, ej.2]
    · exact straight g gN y a b (by omega)
  have str1 : ∀ y, ¬ (m : ℤ) ∣ y + 1 → ¬ (m : ℤ) ∣ y → β 1 y = β 2 y := fun y a b =>
    str 1 le_rfl (by omega) y (by rwa [one]) (by rwa [one, sub_add_cancel])
  have str0 : ∀ y, ¬ (m : ℤ) ∣ y → β 0 y = β 1 y := fun y a =>
    straight 0 (by omega) y (none0 _) (none0 _) (by
      rintro (⟨-, h'⟩ | ⟨h', -⟩)
      exacts [a h', by omega])
  -- from the column 2 on
  have key := zigzag_rows (β := fun g y => β (g + 2) (y + h)) (m := m) (N := N - 2)
    (S := fun g y => beside m N X h (g + 2) (y + h))
    (st := fun g => if g + 2 ≤ X ∧ g % 2 = 1 ∨ X < g + 2 ∧ g % 2 = 0 then some 0 else none) hm h4
    (fun g y y' h' => per _ _ _ (by convert h' using 1; ring)) (ite_eq_right (by omega))
    (ite_eq_right (by omega)) (fun g hg => ?tr)
    (fun g hg y a b => str (g + 2) (by omega) (by omega) _ a (by
      rwa [show y + h - 1 = y - 1 + h by ring]))
    (fun g hg y a => by
      rw [show y + 1 + h = y + h + 1 by ring]
      exact turn (g + 2) (by omega) _ a)
    (fun y oy => ?left) (fun y oy => ?right)
  case left =>
    simp only [zero_add]
    rw [show y + 1 + h = y + h + 1 by ring]
    generalize ez : y + h = z
    have oz : z % 2 = 1 := by omega
    have z0 : ¬ (m : ℤ) ∣ z := fun h' => by have := h2m.trans h'; omega
    by_cases a : (m : ℤ) ∣ z + 1
    · rw [per 2 z (-1) (by simpa using a), per 2 (z + 1) 0 (by simpa using a)]
      exact t1.2
    · have a' : ¬ (m : ℤ) ∣ z + 1 + 1 := fun h' => by have := h2m.trans h'; omega
      rw [← str1 z a z0, ← str1 (z + 1) a' a, ← str0 z z0, ← str0 (z + 1) a]
      exact left z oz
  case right =>
    simp only [show N - 2 + 2 = N by omega]
    rw [show y + 1 + h = y + h + 1 by ring]
    exact right _ (by omega)
  case tr =>
    by_cases hU : g + 2 ≠ X
    · by_cases h1 : g + 2 ≤ X ∧ g % 2 = 1 ∨ X < g + 2 ∧ g % 2 = 0
      · rw [ite_eq_left h1, ite_eq_right (by omega)]
        refine Trans.second 0 (by omega) fun y => ?_
        have : sideHeight X h (g + 2) = h + 1 := by unfold sideHeight; split_ifs <;> omega
        simp only [beside, this]
        rw [show y + h - (h + 1) = y - (0 + 2 * ((0 : ℕ) : ℤ) + 1) by push_cast; ring]
        exact ⟨fun h' => h'.2, fun h' => ⟨by omega, h'⟩⟩
      · rw [ite_eq_right h1, ite_eq_left (by omega)]
        refine Trans.first 0 (by omega) fun y => ?_
        have : sideHeight X h (g + 2) = h := by unfold sideHeight; split_ifs <;> omega
        simp only [beside, this]
        rw [show y + h - h = y - (0 + 2 * ((0 : ℕ) : ℤ)) by push_cast; ring]
        exact ⟨fun h' => h'.2, fun h' => ⟨by omega, h'⟩⟩
    · have h3 : (if g + 1 + 2 ≤ X ∧ (g + 1) % 2 = 1 ∨ X < g + 1 + 2 ∧ (g + 1) % 2 = 0 then
          some 0 else none) =
          if g + 2 ≤ X ∧ g % 2 = 1 ∨ X < g + 2 ∧ g % 2 = 0 then some 0 else none := by
        split_ifs <;> first | rfl | omega
      rw [h3]
      exact Trans.idle _ fun y h' => hU h'.1.2.2
  have high : ∀ g, 2 ≤ g → g ≤ N → ∀ y, β g y = β 0 0 := by
    have all : ∀ g, 2 ≤ g → g ≤ N → ∀ y, β g y = β 2 h := fun g g1 g2 y => by
      have := key (g - 2) (by omega) (y - h)
      simpa [show g - 2 + 2 = g by omega] using this
    intro g g1 g2 y
    rw [all g g1 g2, ← all j j2 (by omega) ζ, ej.1]
  have row1 : ∀ y, β 1 y = β 0 0 := by
    intro y
    by_cases a : (m : ℤ) ∣ y + 1
    · rw [per 1 y (-1) (by simpa using a), t1.1, e10]
    by_cases b : (m : ℤ) ∣ y
    · rw [per 1 y 0 (by simpa using b), e10]
    rw [str1 y a b, high 2 le_rfl (by omega)]
  intro g hg y
  rcases Nat.lt_or_ge 1 g with g1 | g1
  · exact high g g1 hg y
  · obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
    · by_cases b : (m : ℤ) ∣ y
      · exact per 0 y 0 (by simpa using b)
      · rw [str0 y b, row1]
    · exact row1 y

/-- **The second bundle.** The edges at the height 0 of the gap `N - 1` and at the height `η` of the
gap `k` are taken out, and their ends are joined crosswise. The parity of `η` says that they were
passed the same way. -/
theorem switch_snake {β : ℕ → ℤ → α} {m N k : ℕ} {η : ℤ} (hm : m % 2 = 0) (h4 : 4 ≤ m)
    (kN : k + 1 < N) (per : ∀ g y y', (m : ℤ) ∣ y - y' → β g y = β g y')
    (straight : ∀ g < N, ∀ y, ¬ (g + 1 = N ∧ (m : ℤ) ∣ y ∨ g = k ∧ (m : ℤ) ∣ y - η) →
      β g y = β (g + 1) y)
    (left : ∀ y : ℤ, y % 2 = 1 → β 0 y = β 0 (y + 1))
    (right : ∀ y : ℤ, y % 2 = 0 → β N y = β N (y + 1))
    (link : η % 2 = 0 ∧ β N 0 = β (k + 1) η ∧ β (N - 1) 0 = β k η ∨
      η % 2 = 1 ∧ β N 0 = β k η ∧ β (N - 1) 0 = β (k + 1) η) :
    ∀ g ≤ N, ∀ y, β g y = β 0 0 := by
  have h2m : (2 : ℤ) ∣ m := by exact_mod_cast Nat.dvd_of_mod_eq_zero hm
  -- a height between 0 and `m`
  obtain ⟨e, e0, em, he⟩ : ∃ e : ℤ, 0 ≤ e ∧ e < m ∧ (m : ℤ) ∣ η - e :=
    ⟨η % m, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega), Int.dvd_self_sub_emod⟩
  have pe : η % 2 = e % 2 := by have := h2m.trans he; omega
  rw [per (k + 1) η e he, per k η e he, pe] at link
  have low : ∀ y, ∀ g ≤ k, β g y = β 0 y := by
    intro y g
    induction g with
    | zero => intro _; rfl
    | succ g ih => intro hg; rw [← straight g (by omega) y (by omega), ih (by omega)]
  have high : ∀ y, ∀ n, k + 1 + n ≤ N - 1 → β (k + 1 + n) y = β (k + 1) y := by
    intro y n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [← ih (by omega)]
      exact (straight (k + 1 + n) (by omega) y (by omega)).symm
  have high' : ∀ y, β (N - 1) y = β (k + 1) y := fun y => by
    have := high y (N - 1 - (k + 1)) (by omega)
    rwa [show k + 1 + (N - 1 - (k + 1)) = N - 1 by omega] at this
  have top : ∀ y, ¬ (m : ℤ) ∣ y → β N y = β (k + 1) y := fun y h => by
    have := straight (N - 1) (by omega) y (by
      rintro (⟨-, h'⟩ | ⟨h', -⟩)
      exacts [h h', by omega])
    rw [show N - 1 + 1 = N by omega] at this
    rw [← this, high']
  have mid : ∀ y, ¬ (m : ℤ) ∣ y - e → β 0 y = β (k + 1) y := fun y h => by
    rw [← low y k le_rfl]
    refine straight k (by omega) y ?_
    rintro (⟨h', -⟩ | ⟨-, h'⟩)
    · omega
    · exact h (by convert Int.dvd_add h' he using 1; ring)
  -- it is enough that the two ends of each row agree
  have fin : (∀ y : ℤ, 0 ≤ y → y < m → β 0 y = β 0 0 ∧ β N y = β 0 0 ∧ β (k + 1) y = β 0 0) →
      ∀ g ≤ N, ∀ y, β g y = β 0 0 := by
    intro H g hg
    refine Block.round (by omega) (per g) fun y y0 ym => ?_
    obtain ⟨a, b, c⟩ := H y y0 ym
    rcases Nat.lt_or_ge k g with h1 | h1
    · rcases Nat.eq_or_lt_of_le hg with rfl | h2
      · exact b
      · have := high y (g - (k + 1)) (by omega)
        rw [show k + 1 + (g - (k + 1)) = g by omega] at this
        rw [this, c]
    · rw [low y g h1, a]
  have ne : ∀ y : ℤ, 0 < y → y < m → ¬ (m : ℤ) ∣ y := fun y a b h => by
    have := small h (by omega) b; omega
  rcases e0.eq_or_lt with rfl | e1
  · -- both edges in the row 0
    have h0 : β N 0 = β 0 0 ∧ β (k + 1) 0 = β 0 0 := by
      rcases link with ⟨-, a, b⟩ | ⟨h, -⟩
      · rw [high', low 0 k le_rfl] at b
        exact ⟨a.trans b, b⟩
      · omega
    have up : ∀ n : ℕ, (n : ℤ) < m → β 0 n = β 0 0 ∧ β N n = β 0 0 := by
      intro n
      induction n with
      | zero => intro _; exact ⟨rfl, h0.1⟩
      | succ n ih =>
        intro hn
        push_cast at hn ⊢
        obtain ⟨a, b⟩ := ih (by omega)
        have w : β N ((n : ℤ) + 1) = β 0 (n + 1) := by
          rw [top _ (ne _ (by omega) hn), mid _ (by simpa using ne _ (by omega) hn)]
        rcases Int.emod_two_eq_zero_or_one (n : ℤ) with h | h
        · have := right n h
          exact ⟨by rw [← w, ← this, b], by rw [← this, b]⟩
        · have := left n h
          exact ⟨by rw [← this, a], by rw [w, ← this, a]⟩
    refine fin fun y y0 ym => ?_
    obtain ⟨a, b⟩ := up y.toNat (by omega)
    rw [Int.toNat_of_nonneg y0] at a b
    refine ⟨a, b, ?_⟩
    rcases y0.eq_or_lt with rfl | y1
    · exact h0.2
    · rw [← top y (ne y y1 ym), b]
  · -- the rows from 1 to `e - 1`, and those from `e + 1` to `m - 1`
    have whole : ∀ y : ℤ, 0 < y → y < m → y ≠ e → β N y = β 0 y := fun y a b c => by
      rw [top y (ne y a b), mid y fun h => c (by have := small h (by omega) (by omega); omega)]
    have up : ∀ n : ℕ, (n : ℤ) < e → β N n = β N 0 ∧ (0 < n → β 0 n = β N 0) := by
      intro n
      induction n with
      | zero => intro _; exact ⟨rfl, by omega⟩
      | succ n ih =>
        intro hn
        push_cast at hn ⊢
        obtain ⟨a, b⟩ := ih (by omega)
        have w := whole ((n : ℤ) + 1) (by omega) (by omega) (by omega)
        rcases Int.emod_two_eq_zero_or_one (n : ℤ) with h | h
        · have := right n h
          exact ⟨by rw [← this, a], fun _ => by rw [← w, ← this, a]⟩
        · have := left n h
          have b := b (by omega)
          exact ⟨by rw [w, ← this, b], fun _ => by rw [← this, b]⟩
    have down : ∀ n : ℕ, e < m - 1 - n → β 0 (m - 1 - n) = β 0 0 ∧ β N (m - 1 - n) = β 0 0 := by
      intro n
      induction n with
      | zero =>
        intro hn
        have a : β 0 ((m : ℤ) - 1 - (0 : ℕ)) = β 0 0 := by
          rw [left _ (by omega)]; exact per _ _ _ (by simp)
        exact ⟨a, by rw [whole _ (by omega) (by omega) (by omega), a]⟩
      | succ n ih =>
        intro hn
        push_cast at hn ⊢
        obtain ⟨a, b⟩ := ih (by omega)
        have w := whole ((m : ℤ) - 1 - (n + 1)) (by omega) (by omega) (by omega)
        have e' : (m : ℤ) - 1 - (n + 1) + 1 = m - 1 - n := by ring
        rcases Int.emod_two_eq_zero_or_one ((m : ℤ) - 1 - (n + 1)) with h | h
        · have := right _ h
          rw [e'] at this
          exact ⟨by rw [← w, this, b], by rw [this, b]⟩
        · have := left _ h
          rw [e'] at this
          exact ⟨by rw [this, a], by rw [w, this, a]⟩
    have down' : ∀ y : ℤ, e < y → y < m → β 0 y = β 0 0 ∧ β N y = β 0 0 := fun y a b => by
      have := down (m - 1 - y).toNat (by omega)
      rwa [show (m : ℤ) - 1 - ((m - 1 - y).toNat : ℕ) = y by omega] at this
    have up' : ∀ y : ℤ, 0 ≤ y → y < e → β N y = β N 0 ∧ (0 < y → β 0 y = β N 0) := fun y a b => by
      have := up y.toNat (by omega)
      rw [Int.toNat_of_nonneg a] at this
      exact ⟨this.1, fun h => this.2 (by omega)⟩
    -- the row `e` is in two pieces, one on each side
    have te := top e (ne e e1 em)
    have both : β 0 e = β 0 0 ∧ β N e = β 0 0 ∧ β N 0 = β 0 0 := by
      rcases link with ⟨h, a, -⟩ | ⟨h, a, -⟩
      · have l := left (e - 1) (by omega)
        rw [sub_add_cancel, (up' (e - 1) (by omega) (by omega)).2 (by omega)] at l
        have r := right e h
        rw [(down' (e + 1) (by omega) (by omega)).2] at r
        rw [← te, r] at a
        exact ⟨l.symm.trans a, r, a⟩
      · have r := right (e - 1) (by omega)
        rw [sub_add_cancel, (up' (e - 1) (by omega) (by omega)).1] at r
        have l := left e h
        have l' : β 0 (e + 1) = β 0 0 := by
          rcases (show e + 1 ≤ m by omega).eq_or_lt with h' | h'
          · exact per _ _ _ (by rw [h']; simp)
          · exact (down' (e + 1) (by omega) h').1
        rw [l'] at l
        rw [low e k le_rfl, l] at a
        exact ⟨l, r.symm.trans a, a⟩
    refine fin fun y y0 ym => ?_
    have ends : β 0 y = β 0 0 ∧ β N y = β 0 0 := by
      rcases lt_trichotomy y e with h | rfl | h
      · obtain ⟨a, b⟩ := up' y y0 h
        rw [both.2.2] at a b
        rcases y0.eq_or_lt with rfl | y1
        exacts [⟨rfl, a⟩, ⟨b y1, a⟩]
      · exact ⟨both.1, both.2.1⟩
      · exact down' y h ym
    refine ⟨ends.1, ends.2, ?_⟩
    rcases y0.eq_or_lt with rfl | y1
    · rw [← mid 0 fun h => ne e e1 em (by simpa using h)]
    · rw [← top y (ne y y1 ym), ends.2]

end LiftedTours
