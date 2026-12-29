module

public import MusicConjectures.Paths.LiftedColumns
public import MusicConjectures.Paths.LiftedRows

/-!
# A gap given away whole: rows and columns

The grid of a bundle of tours (`LiftedTours.lean`), `m` heights, `m` even. In the last gap the tour
gives all its edges, and takes from the step `s` every second edge of the first column (from the odd
heights up) and every second edge of the last column (from the even heights up). The rows are then
one tour, whatever the shift. This exchange is that of J. Liu, J. Combin. Theory Ser. B 88 (2003),
quoted by E. E. Westlund, Discrete Math. 331 (2014) 117–132, Theorem 4.9 p. 121.

* `zigzag_rows`: single exchanges in the other gaps, at the heights 0 and 1 in turn, leave one tour.
* `zigzag_columns`: what is left of the step `s` when two tours each give a gap away, with the first
  column in common, and the other columns are joined by single exchanges in two chains.
-/

@[expose] public section

namespace LiftedTours

variable {α : Type*}

/-- **One gap given away, the rows.** -/
theorem zigzag_rows {β : ℕ → ℤ → α} {m N : ℕ} (hm : m % 2 = 0) (h4 : 4 ≤ m)
    (per : ∀ g y y', (m : ℤ) ∣ y - y' → β g y = β g y') {S : ℕ → ℤ → Prop} {st : ℕ → Option ℕ}
    (st0 : st 0 = none) (stN : st N = none)
    (tr : ∀ g < N, Trans m 1 0 (S g) (st g) (st (g + 1)))
    (straight : ∀ g < N, ∀ y, ¬ S g y → ¬ S g (y - 1) → β g y = β (g + 1) y)
    (turn : ∀ g < N, ∀ y, S g y → β g y = β g (y + 1) ∧ β (g + 1) y = β (g + 1) (y + 1))
    (left : ∀ y : ℤ, y % 2 = 1 → β 0 y = β 0 (y + 1))
    (right : ∀ y : ℤ, y % 2 = 0 → β N y = β N (y + 1)) :
    ∀ g ≤ N, ∀ y, β g y = β 0 0 := by
  set M := β 0 0
  -- the rows from 3 up to `m - 1` have no exchange
  have free : ∀ g < N, ∀ y : ℤ, 3 ≤ y → y < m → β g y = β (g + 1) y := by
    intro g hg y h1 h2
    have key : ¬ S g y ∧ ¬ S g (y - 1) := by
      have t := tr g hg
      generalize S g = Sg at t
      generalize st g = o, st (g + 1) = o' at t
      cases t with
      | idle o h3 => exact ⟨h3 _, h3 _⟩
      | first e he h3 =>
        rw [h3, h3]
        constructor <;> intro h' <;> have := small h' (by omega) (by omega) <;> omega
      | second e he h3 =>
        rw [h3, h3]
        constructor <;> intro h' <;> have := small h' (by omega) (by omega) <;> omega
      | second' e e1 he h3 => omega
    exact straight g hg y key.1 key.2
  have across : ∀ y : ℤ, 3 ≤ y → y < m → ∀ g ≤ N, β g y = β 0 y := by
    intro y h1 h2 g
    induction g with
    | zero => intro _; rfl
    | succ g ih => intro hg; rw [← free g (by omega) y h1 h2, ih (by omega)]
  have down : ∀ n : ℕ, 3 ≤ (m : ℤ) - 1 - n → β 0 (m - 1 - n) = M := by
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
      · rw [← across _ hn (by omega) N le_rfl, right _ h, e, across _ (by omega) (by omega) N
          le_rfl,
          ih (by omega)]
      · rw [left _ h, e, ih (by omega)]
  have mid : ∀ y : ℤ, 3 ≤ y → y < m → ∀ g ≤ N, β g y = M := by
    intro y h1 h2 g hg
    rw [across y h1 h2 g hg]
    have := down (m - 1 - y).toNat (by omega)
    rwa [show (m : ℤ) - 1 - ((m - 1 - y).toNat : ℕ) = y by omega] at this
  have rs : ∀ g < N, ∀ ρ : ℤ, ¬ S g (0 + ρ) → ¬ S g (0 + ρ - 1) → β g ρ = β (g + 1) ρ := by
    intro g hg ρ h1 h2
    rw [zero_add] at h1 h2
    exact straight g hg ρ h1 h2
  have rt : ∀ g < N, ∀ ρ : ℤ, S g (0 + ρ) → β g ρ = β g (ρ + 1) ∧ β (g + 1) ρ = β (g + 1) (ρ + 1) :=
    fun g hg ρ h1 => turn g hg ρ (by rwa [zero_add] at h1)
  have ph : ∀ g ≤ N, Phase 1 M (β g) (st g) := by
    intro g
    induction g with
    | zero =>
      intro _
      rw [st0]
      refine ⟨rfl, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      simpa using left 1 (by omega)
    | succ g ih =>
      intro hg
      exact (ih (by omega)).next (by omega) (tr g (by omega)) (rs g (by omega)) (rt g (by omega))
  have last : ∀ ρ : ℤ, 0 ≤ ρ → ρ ≤ 2 * (1 : ℕ) → β N ρ = M := by
    have h1 := ph N le_rfl
    rw [stN] at h1
    obtain ⟨p0, p1⟩ := h1
    have e1 := p1 0 (by omega)
    simp only [Nat.cast_zero, mul_zero, zero_add] at e1
    have e2 : β N 2 = M := by
      rw [right 2 (by omega)]; exact mid 3 (by omega) (by omega) N le_rfl
    intro ρ h1 h2
    obtain rfl | rfl | rfl : ρ = 0 ∨ ρ = 1 ∨ ρ = 2 := by omega
    exacts [p0, e1.trans e2, e2]
  have all : ∀ j ≤ N, ∀ ρ : ℤ, 0 ≤ ρ → ρ ≤ 2 * (1 : ℕ) → β (N - j) ρ = M := by
    intro j
    induction j with
    | zero => intro _; exact last
    | succ j ih =>
      intro hj
      have e : N - (j + 1) + 1 = N - j := by omega
      have t := tr (N - (j + 1)) (by omega)
      have r1 := rs (N - (j + 1)) (by omega)
      have r2 := rt (N - (j + 1)) (by omega)
      rw [e] at t r1 r2
      exact (ph (N - (j + 1)) (by omega)).back (by omega) t r1 r2 (ih (by omega))
  intro g hg
  refine Block.round (by omega) (per g) fun y h1 h2 => ?_
  rcases lt_or_ge y 3 with h3 | h3
  · have := all (N - g) (by omega) y h1 (by omega)
    rwa [show N - (N - g) = g by omega] at this
  · exact mid y h3 h2 g hg

/-- **Two gaps given away, the columns.** The column 0 has no edge of `s` left; it is joined whole
to the column `N`, and by the other tour to the column `X`. -/
theorem zigzag_columns {ρ : ℕ → ℤ → α} {m N X : ℕ} {r : ℕ → ℤ} {c w : ℤ} (hm : 0 < m)
    (X1 : 1 ≤ X) (XN : X < N) (per : ∀ g y y', (m : ℤ) ∣ y - y' → ρ g y = ρ g y')
    (link : ∀ g, 1 ≤ g → g < N → g ≠ X →
      ρ g (r g) = ρ (g + 1) (r g) ∧ ρ g (r g + 1) = ρ (g + 1) (r g + 1))
    (v : ∀ g, 1 ≤ g → g < N → g ≠ X → ∀ y, ¬ (m : ℤ) ∣ y - r g →
      (1 < g → g ≠ X + 1 → ¬ (m : ℤ) ∣ y - r (g - 1)) → ρ g y = ρ g (y + 1))
    (zN : ∀ y, ρ N y = ρ 0 (y + c)) (zX : ∀ y, ρ 0 y = ρ X (y + w))
    (vN : ∀ y : ℤ, y % 2 = 1 → (X + 1 < N → ¬ (m : ℤ) ∣ y - r (N - 1)) → ρ N y = ρ N (y + 1))
    (vX : ∀ y : ℤ, (y - (c + w)) % 2 = 0 → (1 < X → ¬ (m : ℤ) ∣ y - r (X - 1)) →
      ρ X y = ρ X (y + 1)) :
    ∀ g ≤ N, ∀ y, ρ g y = ρ 0 0 := by
  obtain ⟨a1, a2⟩ := chain_up hm per (r := r) (lo := 1) (hi := X)
    (fun g h1 h2 => link g h1 (by omega) (by omega))
    (fun g h1 h2 y h3 h4 => v g h1 (by omega) (by omega) y h3 fun h5 _ => h4 h5)
  obtain ⟨b1, b2⟩ := chain_up hm per (r := r) (lo := X + 1) (hi := N)
    (fun g h1 h2 => link g (by omega) h2 (by omega))
    (fun g h1 h2 y h3 h4 => v g (by omega) h2 (by omega) y h3 fun h5 h6 => h4 (by omega))
  have NX : ∀ y, ρ N y = ρ X (y + (c + w)) := fun y => by rw [zN, zX, add_assoc]
  have step : ∀ y, ρ N y = ρ N (y + 1) := by
    intro y
    rcases Int.emod_two_eq_zero_or_one y with h | h
    · rw [NX, NX, add_right_comm]
      by_cases h1 : 1 < X ∧ (m : ℤ) ∣ y + (c + w) - r (X - 1)
      · exact a1 h1.1 _ h1.2
      · exact vX _ (by omega) (by tauto)
    · by_cases h1 : X + 1 < N ∧ (m : ℤ) ∣ y - r (N - 1)
      · exact b1 h1.1 _ h1.2
      · exact vN _ h (by tauto)
  have cN : ∀ y, ρ N y = ρ N 0 := fun y =>
    column_const hm (per N) (x := 0) (fun y _ => step y) y 0
  have c0 : ∀ y, ρ 0 y = ρ N 0 := fun y => by
    rw [← cN (y - c), zN, sub_add_cancel]
  have cX : ∀ y, ρ X y = ρ N 0 := fun y => by
    rw [← c0 (y - w), zX, sub_add_cancel]
  intro g hg y
  rw [c0 0]
  rcases Nat.eq_zero_or_pos g with rfl | h1
  · exact c0 y
  rcases Nat.lt_or_ge X g with h2 | h2
  · exact b2 _ cN g h2 hg y
  · exact a2 _ cX g h1 h2 y

end LiftedTours
