module

public import MusicConjectures.Paths.ExtraRow

/-!
# One more exchange before the pairs

The mirror image of `ExtraRow.lean`: a block in the gaps 0 and 1, then in the gap `g₀` one exchange
at the heights `h - 1` and `h`, then pairs of exchanges.

* `rows_extra_first`: the rows are one tour. Read the columns `2, 1, 0, -1, …` and the heights
  downwards; the block goes to the block, and the exchange comes last.
-/

@[expose] public section

namespace LiftedTours

variable {α : Type*}

/-- **A block, one more exchange, and pairs.** The pairs are given in the mirror. -/
theorem rows_extra_first (β : ℕ → ℤ → α) (S : ℕ → ℤ → Prop) {m d k g₀ : ℕ} {c h : ℤ}
    (hk : 1 ≤ k) (hm : 0 < m) (hg : Int.gcd c m = 2 * k + 1)
    (per : ∀ g y y', (m : ℤ) ∣ y - y' → β g y = β g y')
    (wrap : ∀ y, β d y = β 0 (y + c))
    (straight : ∀ g < d, ∀ y, ¬ S g y → ¬ S g (y - 1) → β g y = β (g + 1) y)
    (turn : ∀ g < d, ∀ y, S g y → β g y = β g (y + 1) ∧ β (g + 1) y = β (g + 1) (y + 1))
    (s0 : ∀ y, S 0 y ↔ ∃ i : ℕ, i < k ∧ (m : ℤ) ∣ y - 2 * i)
    (s1 : ∀ y, S 1 y ↔ ∃ i : ℕ, i < k ∧ (m : ℤ) ∣ y - (2 * i + 1))
    (hh : ((2 * k + 1 : ℕ) : ℤ) ∣ h) (g2 : 2 ≤ g₀) (gd : g₀ < d)
    (sg : ∀ y, S g₀ y ↔ (m : ℤ) ∣ y - (h - 1)) (early : ∀ g, 2 ≤ g → g < g₀ → ∀ y, ¬ S g y)
    (st : ℕ → Option ℕ) (std : st d = none) (stg : st (g₀ + 1) = none)
    (tr : ∀ g, g₀ < g → g < d →
      Trans m k (-c - h) (fun y => S g (2 * k - 1 - y - c)) (st (g + 1)) (st g)) :
    ∀ g ≤ d, ∀ y, β g y = β 1 (2 * k) := by
  have dc : ((2 * k + 1 : ℕ) : ℤ) ∣ c := by rw [← hg]; exact Int.gcd_dvd_left c m
  -- the mirror
  let β' : ℕ → ℤ → α := fun g y =>
    if g ≤ 2 then β (2 - g) (2 * k - y) else β (d + 2 - g) (2 * k - y - c)
  let S' : ℕ → ℤ → Prop := fun g y =>
    if g ≤ 1 then S (1 - g) (2 * k - 1 - y) else S (d + 1 - g) (2 * k - 1 - y - c)
  -- the columns from 2 on, in one formula
  have b2 : ∀ g, 2 ≤ g → g ≤ d → ∀ y, β' (g + 1) y = β (d + 1 - g) (2 * k - y - c) := by
    intro g h1 h2 y
    simp only [β', ite_eq_right (show ¬ g + 1 ≤ 2 by omega)]
    rw [show d + 2 - (g + 1) = d + 1 - g by omega]
  have b1 : ∀ g, 3 ≤ g → ∀ y, β' g y = β (d + 2 - g) (2 * k - y - c) := by
    intro g h1 y
    simp only [β', ite_eq_right (show ¬ g ≤ 2 by omega)]
  have key := rows_extra β' S' (m := m) (d := d) (k := k) (c := c) (h := -c - h)
    (g₀ := d + 1 - g₀) hk hm hg ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) (by omega) ?_ ?_
    (fun g => st (d + 2 - g)) (by simpa using std) (by
      show st (d + 2 - (d + 1 - g₀)) = none
      rw [show d + 2 - (d + 1 - g₀) = g₀ + 1 by omega, stg]) ?_
  · have e0 : β' 1 0 = β 1 (2 * k) := by simp [β']
    rw [e0] at key
    intro g hgd y
    rcases Nat.lt_or_ge g 3 with h1 | h1
    · have := key (2 - g) (by omega) (2 * k - y)
      simp only [β', ite_eq_left (show 2 - g ≤ 2 by omega)] at this
      rw [← this]; congr 1
      · omega
      · ring
    · have := key (d + 2 - g) (by omega) (2 * k - y - c)
      by_cases h2 : d + 2 - g ≤ 2
      · obtain rfl : g = d := by omega
        simp only [β', ite_eq_left h2] at this
        rw [wrap, ← this]; congr 1
        · omega
        · ring
      · simp only [β', ite_eq_right h2] at this
        rw [← this]; congr 1
        · omega
        · ring
  · intro g y y' h'
    have : (m : ℤ) ∣ 2 * k - y - (2 * k - y') := by
      rw [← Int.dvd_neg]; convert h' using 1; ring
    simp only [β']
    split
    · exact per _ _ _ this
    · exact per _ _ _ (by convert this using 1; ring)
  · intro y
    rw [b1 d (by omega)]
    simp only [β', ite_eq_left (show 0 ≤ 2 by omega)]
    congr 1
    · omega
    · ring
  · intro g hgd y h1 h2
    rcases Nat.lt_or_ge g 2 with h3 | h3
    · simp only [S', ite_eq_left (show g ≤ 1 by omega)] at h1 h2
      simp only [β', ite_eq_left (show g ≤ 2 by omega), ite_eq_left (show g + 1 ≤ 2 by omega)]
      have := straight (1 - g) (by omega) (2 * k - y) (by convert h2 using 2; ring)
        (by convert h1 using 2; ring)
      rw [show 2 - g = 1 - g + 1 by omega, ← this]; congr 1
      omega
    · simp only [S', ite_eq_right (show ¬ g ≤ 1 by omega)] at h1 h2
      rw [b2 g h3 hgd.le]
      have := straight (d + 1 - g) (by omega) (2 * k - y - c) (by convert h2 using 2; ring)
        (by convert h1 using 2; ring)
      rw [this]
      rcases Nat.lt_or_ge g 3 with h4 | h4
      · obtain rfl : g = 2 := by omega
        simp only [β', ite_eq_left le_rfl]
        rw [show d + 1 - 2 + 1 = d by omega, wrap, sub_add_cancel]
      · rw [b1 g h4]; congr 1; omega
  · intro g hgd y h1
    rcases Nat.lt_or_ge g 2 with h3 | h3
    · simp only [S', ite_eq_left (show g ≤ 1 by omega)] at h1
      simp only [β', ite_eq_left (show g ≤ 2 by omega), ite_eq_left (show g + 1 ≤ 2 by omega)]
      obtain ⟨t1, t2⟩ := turn (1 - g) (by omega) _ h1
      rw [show 2 * (k : ℤ) - 1 - y + 1 = 2 * k - y by ring] at t1 t2
      rw [show 2 - g = 1 - g + 1 by omega, show 2 - (g + 1) = 1 - g by omega,
        show 2 * (k : ℤ) - (y + 1) = 2 * k - 1 - y by ring]
      exact ⟨t2.symm, t1.symm⟩
    · simp only [S', ite_eq_right (show ¬ g ≤ 1 by omega)] at h1
      rw [b2 g h3 hgd.le, b2 g h3 hgd.le]
      obtain ⟨t1, t2⟩ := turn (d + 1 - g) (by omega) _ h1
      rw [show 2 * (k : ℤ) - 1 - y - c + 1 = 2 * k - y - c by ring] at t1 t2
      rw [show 2 * (k : ℤ) - (y + 1) - c = 2 * k - 1 - y - c by ring]
      refine ⟨?_, t1.symm⟩
      rcases Nat.lt_or_ge g 3 with h4 | h4
      · obtain rfl : g = 2 := by omega
        simp only [β', ite_eq_left le_rfl]
        rw [show d + 1 - 2 + 1 = d by omega, wrap, wrap, sub_add_cancel, sub_add_cancel] at t2
        rw [show 2 * (k : ℤ) - (y + 1) = 2 * k - 1 - y by ring]
        exact t2.symm
      · rw [b1 g h4, b1 g h4, show 2 * (k : ℤ) - (y + 1) - c = 2 * k - 1 - y - c by ring,
          show d + 2 - g = d + 1 - g + 1 by omega]
        exact t2.symm
  · intro y
    simp only [S', ite_eq_left (show 0 ≤ 1 by omega)]
    rw [show 1 - 0 = 1 from rfl, s1]
    constructor <;> rintro ⟨i, hi, h'⟩ <;> refine ⟨k - 1 - i, by omega, ?_⟩ <;>
      rw [← Int.dvd_neg] <;> convert h' using 1 <;> push_cast [show i ≤ k - 1 by omega, hk] <;> ring
  · intro y
    simp only [S', ite_eq_left (show 1 ≤ 1 by omega)]
    rw [show 1 - 1 = 0 from rfl, s0]
    constructor <;> rintro ⟨i, hi, h'⟩ <;> refine ⟨k - 1 - i, by omega, ?_⟩ <;>
      rw [← Int.dvd_neg] <;> convert h' using 1 <;> push_cast [show i ≤ k - 1 by omega, hk] <;> ring
  · exact Int.dvd_sub ((Int.dvd_neg).2 dc) hh
  · intro y
    simp only [S', ite_eq_right (show ¬ d + 1 - g₀ ≤ 1 by omega)]
    rw [show d + 1 - (d + 1 - g₀) = g₀ by omega, sg, ← Int.dvd_neg]
    apply iff_of_eq; congr 1; ring
  · intro g h1 h2 y
    simp only [S', ite_eq_right (show ¬ g ≤ 1 by omega)]
    exact early _ (by omega) (by omega) _
  · intro g h1 h2
    have := tr (d + 1 - g) (by omega) (by omega)
    rw [show d + 1 - g + 1 = d + 2 - g by omega] at this
    have e : S' g = fun y => S (d + 1 - g) (2 * k - 1 - y - c) := by
      funext y; simp only [S', ite_eq_right (show ¬ g ≤ 1 by omega)]
    rw [e, show d + 2 - (g + 1) = d + 1 - g by omega]
    exact this

end LiftedTours
