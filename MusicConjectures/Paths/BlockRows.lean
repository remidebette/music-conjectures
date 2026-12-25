module

public import MusicConjectures.Paths.LiftedColumns
public import MusicConjectures.Paths.LiftedRows

/-!
# An odd number of single exchanges after a block

The rows of a bundle of `2 k + 1 ≥ 3` closed tours (`LiftedTours.lean`), on `d` columns with `m`
heights, `m ≥ 2 (2 k + 1)`. The block of `LiftedRows.lean` joins the tours in the gaps 0 and 1. Then
come single exchanges at the heights `2 k` and `2 k + 1` in turn, an odd number of them: the first
one is between the last tour of the block and the first one again, run in the same direction, so it
turns a part around and leaves one tour; the others go two by two.

* `rows_odd_const`: the rows are one tour.

The exchange between the last tour and the first is that of J. Liu, J. Combin. Theory Ser. B 88
(2003) 305–321, quoted by E. E. Westlund, Discrete Math. 331 (2014) 117–132, Theorem 4.8 p. 121.
-/

@[expose] public section

namespace LiftedTours

variable {α : Type*}

/-- **A block and an odd number of single exchanges.** The gap `g₀` has the first of them. -/
theorem rows_odd_const (β : ℕ → ℤ → α) (S : ℕ → ℤ → Prop) {m d k g₀ : ℕ} {c : ℤ}
    (hk : 1 ≤ k) (hg : Int.gcd c m = 2 * k + 1) (hm2 : 2 * (2 * k + 1) ≤ m)
    (per : ∀ g y y', (m : ℤ) ∣ y - y' → β g y = β g y')
    (wrap : ∀ y, β d y = β 0 (y + c))
    (straight : ∀ g < d, ∀ y, ¬ S g y → ¬ S g (y - 1) → β g y = β (g + 1) y)
    (turn : ∀ g < d, ∀ y, S g y → β g y = β g (y + 1) ∧ β (g + 1) y = β (g + 1) (y + 1))
    (s0 : ∀ y, S 0 y ↔ Ev m k y) (s1 : ∀ y, S 1 y ↔ Od m k y) (g2 : 2 ≤ g₀) (gd : g₀ < d)
    (idle : ∀ g, 2 ≤ g → g < g₀ → ∀ y, ¬ S g y) (first : ∀ y, S g₀ y ↔ (m : ℤ) ∣ y - 2 * k)
    {st : ℕ → Option ℕ} (st1 : st (g₀ + 1) = some 0) (std : st d = some 0)
    (tr : ∀ g, g₀ < g → g < d → Trans m 1 (2 * k) (S g) (st g) (st (g + 1))) :
    ∀ g ≤ d, ∀ y, β g y = β 1 0 := by
  set M := β 1 0
  have dm : ((2 * k + 1 : ℕ) : ℤ) ∣ m := by rw [← hg]; exact Int.gcd_dvd_right c m
  have dc : ((2 * k + 1 : ℕ) : ℤ) ∣ c := by rw [← hg]; exact Int.gcd_dvd_left c m
  -- where the exchanges are
  have n0 : ∀ y : ℤ, 2 * k ≤ y → y < m → ¬ S 0 y ∧ ¬ S 0 (y - 1) := by
    intro y h1 h2
    rw [s0, s0]
    constructor <;> rintro ⟨i, hi, h⟩ <;> have := small h (by omega) (by omega) <;> omega
  have n1 : ∀ y : ℤ, (y = 0 ∨ 2 * k + 1 ≤ y) → y < m → ¬ S 1 y ∧ ¬ S 1 (y - 1) := by
    intro y h1 h2
    rw [s1, s1]
    constructor <;> rintro ⟨i, hi, h⟩ <;> have := small h (by omega) (by omega) <;> omega
  have n2 : ∀ g, 2 ≤ g → g < d → ∀ y : ℤ, 0 ≤ y → y < m → (y < 2 * k ∨ 2 * k + 2 < y) →
      ¬ S g y ∧ ¬ S g (y - 1) := by
    intro g h1 h2 y h3 h4 h5
    rcases lt_trichotomy g g₀ with h6 | rfl | h6
    · exact ⟨idle g h1 h6 _, idle g h1 h6 _⟩
    · rw [first, first]
      constructor <;> intro h <;> have := small h (by omega) (by omega) <;> omega
    · have t := tr g h6 h2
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
  have a0 : ∀ y : ℤ, 2 * k + 1 ≤ y → y < m → β 0 y = β 1 y ∧ β 1 y = β 2 y := fun y h1 h2 =>
    ⟨straight 0 (by omega) y (n0 y (by omega) h2).1 (n0 y (by omega) h2).2,
      straight 1 (by omega) y (n1 y (Or.inr h1) h2).1 (n1 y (Or.inr h1) h2).2⟩
  have a2 : ∀ y : ℤ, 0 ≤ y → y < m → (y < 2 * k ∨ 2 * k + 2 < y) → ∀ g, 2 ≤ g → g ≤ d →
      β 2 y = β g y := by
    intro y h1 h2 h3 g h4
    induction g, h4 using Nat.le_induction with
    | base => intro _; rfl
    | succ g h4 ih =>
      intro h5
      obtain ⟨h6, h7⟩ := n2 g h4 (by omega) y h1 h2 h3
      rw [ih (by omega), straight g (by omega) y h6 h7]
  -- a row with no exchange
  have pass : ∀ y : ℤ, (∀ ρ : ℤ, 0 ≤ ρ → ρ ≤ 2 * k + 2 → ¬ (m : ℤ) ∣ y - ρ) →
      β 0 y = β 0 (y + c) ∧ ∀ g ≤ d, β g y = β 0 y := by
    intro y hy
    have r0 := Int.emod_nonneg y (show (m : ℤ) ≠ 0 by omega)
    have r1 := Int.emod_lt_of_pos y (show (0 : ℤ) < m by omega)
    have r2 : (m : ℤ) ∣ y - y % m := Int.dvd_self_sub_emod
    have r3 : 2 * (k : ℤ) + 2 < y % m := by
      by_contra h; exact hy _ r0 (by omega) r2
    obtain ⟨h1, h2⟩ := a0 (y % m) (by omega) r1
    have h3 := a2 (y % m) r0 r1 (Or.inr r3)
    have all : ∀ g ≤ d, β g y = β 0 y := by
      intro g hg
      rw [per g _ _ r2, per 0 _ _ r2]
      rcases Nat.lt_or_ge g 2 with h4 | h4
      · interval_cases g
        exacts [rfl, h1.symm]
      · rw [← h3 g h4 hg, ← h2, ← h1]
    exact ⟨by rw [← wrap, all d le_rfl], all⟩
  -- from `y` round to `z`
  have arc : ∀ (y z : ℤ), ((2 * k + 1 : ℕ) : ℤ) ∣ z - y → (∀ ρ : ℤ, 0 ≤ ρ → ρ ≤ 2 * k + 2 →
      ((2 * k + 1 : ℕ) : ℤ) ∣ ρ - y → ρ = y ∨ ρ = z) → β d y = β 0 z := by
    intro y z h1 h2
    have ex := exists_turns (show 0 < m by omega) (c := c) (y := y) (z := z) (by rw [hg]; exact h1)
    classical
    obtain ⟨n0, n1⟩ := Nat.find_spec ex
    set n := Nat.find ex
    have mn : ∀ l < n, 0 < l → ¬ (m : ℤ) ∣ y + l * c - z := fun l hl h0 h' =>
      Nat.find_min ex hl ⟨h0, h'⟩
    have go : ∀ l : ℕ, 1 ≤ l → l ≤ n → β d y = β 0 (y + l * c) := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base => intro _; rw [wrap]; simp
      | succ l hl ih =>
        intro hln
        have nz := mn l (by omega) (by omega)
        have ny : ¬ (m : ℤ) ∣ y + l * c - y := fun h' => mn (n - l) (by omega) (by omega) (by
          have := Int.dvd_sub n1 h'
          push_cast [show l ≤ n by omega]
          convert this using 1; ring)
        rw [ih (by omega), (pass _ fun ρ h3 h4 h5 => ?_).1]
        · congr 1; push_cast; ring
        · have h6 : ((2 * k + 1 : ℕ) : ℤ) ∣ ρ - y := by
            have := Int.dvd_sub (Dvd.dvd.mul_left dc (l : ℤ)) (dm.trans h5)
            convert this using 1; ring
          rcases h2 ρ h3 h4 h6 with rfl | rfl
          exacts [ny h5, nz h5]
    rw [go n n0 le_rfl]
    exact per _ _ _ n1
  have cls : ∀ ρ y : ℤ, 0 ≤ ρ → ρ ≤ 2 * k + 2 → 0 ≤ y → y ≤ 2 * k + 2 →
      ((2 * k + 1 : ℕ) : ℤ) ∣ ρ - y → ρ = y ∨ ρ - y = 2 * k + 1 ∨ y - ρ = 2 * k + 1 := by
    intro ρ y h1 h2 h3 h4 ⟨w, hw⟩
    have w1 : w < 2 := by by_contra h; push_cast at hw; nlinarith
    have w2 : -2 < w := by by_contra h; push_cast at hw; nlinarith
    obtain rfl | rfl | rfl : w = -1 ∨ w = 0 ∨ w = 1 := by omega
    all_goals push_cast at hw; omega
  have one : ∀ y : ℤ, 2 ≤ y → y ≤ 2 * k → β d y = β 0 y := fun y h1 h2 =>
    arc y y (by simp) fun ρ h3 h4 h5 => by have := cls ρ y h3 h4 (by omega) (by omega) h5; omega
  have two : ∀ y : ℤ, y = 0 ∨ y = 1 → β d y = β 0 (y + (2 * k + 1)) ∧
      β d (y + (2 * k + 1)) = β 0 y := by
    intro y hy
    constructor
    · exact arc _ _ (by push_cast; simp) fun ρ h3 h4 h5 => by
        have := cls ρ y h3 h4 (by omega) (by omega) h5; omega
    · refine arc _ _ (by push_cast; rw [sub_add_cancel_left, Int.dvd_neg]) fun ρ h3 h4 h5 => ?_
      have := cls ρ _ h3 h4 (by omega) (by omega) h5; omega
  -- the block
  have t0 : ∀ i : ℕ, i < k → β 0 (2 * i) = β 0 (2 * i + 1) ∧ β 1 (2 * i) = β 1 (2 * i + 1) :=
    fun i hi => turn 0 (by omega) _ ((s0 _).2 ⟨i, hi, by simp⟩)
  have t1 : ∀ i : ℕ, i < k → β 1 (2 * i + 1) = β 1 (2 * i + 2) ∧
      β 2 (2 * i + 1) = β 2 (2 * i + 2) := fun i hi => by
    have := turn 1 (by omega) _ ((s1 (2 * i + 1)).2 ⟨i, hi, by simp⟩)
    rwa [show 2 * (i : ℤ) + 1 + 1 = 2 * i + 2 by ring] at this
  have c1 : ∀ i : ℕ, i ≤ k → β 1 (2 * i) = M := by
    intro i
    induction i with
    | zero => intro _; simp [M]
    | succ i ih =>
      intro hi
      rw [← ih (by omega), (t0 i hi).2, (t1 i hi).1]
      congr 1
  have c1' : ∀ ρ : ℤ, 0 ≤ ρ → ρ ≤ 2 * k → β 1 ρ = M := by
    intro ρ h1 h2
    obtain ⟨i, rfl | rfl⟩ : ∃ i : ℕ, ρ = 2 * i ∨ ρ = 2 * i + 1 := ⟨(ρ / 2).toNat, by omega⟩
    · exact c1 i (by omega)
    · rw [← (t0 i (by omega)).2, c1 i (by omega)]
  have top : β 0 (2 * k) = M := by
    rw [straight 0 (by omega) _ (n0 _ le_rfl (by omega)).1 (n0 _ le_rfl (by omega)).2, c1 k le_rfl]
  have bot : β 2 0 = M :=
    (straight 1 (by omega) 0 (n1 0 (Or.inl rfl) (by omega)).1 (n1 0 (Or.inl rfl) (by omega)).2).symm
  -- the window of the single exchanges
  let R : ℕ → ℤ → α := fun g ρ => β g (2 * k + ρ)
  have rs : ∀ g < d, ∀ ρ : ℤ, ¬ S g (2 * k + ρ) → ¬ S g (2 * k + ρ - 1) → R g ρ = R (g + 1) ρ :=
    fun g hg ρ => straight g hg _
  have rt : ∀ g < d, ∀ ρ : ℤ, S g (2 * k + ρ) →
      R g ρ = R g (ρ + 1) ∧ R (g + 1) ρ = R (g + 1) (ρ + 1) :=
    fun g hg ρ h' => by simpa only [R, add_assoc] using turn g hg _ h'
  have low : ∀ y : ℤ, 0 ≤ y → y < 2 * k → β 2 y = β d y := fun y h1 h2 =>
    a2 y h1 (by omega) (Or.inl h2) d (by omega) le_rfl
  have A1 : R 2 1 = M := by
    have h1 := (two 0 (Or.inl rfl)).1
    have h2 := a0 (2 * k + 1) le_rfl (by omega)
    rw [zero_add, h2.1, h2.2, ← low 0 le_rfl (by omega), bot] at h1
    exact h1.symm
  have A2 : ∀ i : ℕ, i < k → β 2 (2 * i + 2) = R 2 2 := by
    intro i
    induction i with
    | zero =>
      intro h
      have h1 := (two 1 (Or.inr rfl)).1
      have h2 := a0 (2 * k + 2) (by omega) (by omega)
      rw [show (1 : ℤ) + (2 * k + 1) = 2 * k + 2 by ring, h2.1, h2.2,
        ← low 1 (by omega) (by omega)] at h1
      have h3 := (t1 0 h).2
      simp only [Nat.cast_zero, mul_zero, zero_add] at h3 ⊢
      rw [← h3, h1]
    | succ i ih =>
      intro h
      have h1 := (t0 (i + 1) h).1
      have h2 := (t1 (i + 1) h).2
      rw [← ih (by omega), ← h2, low _ (by omega) (by push_cast; omega),
        one _ (by push_cast; omega) (by push_cast; omega), ← h1,
        ← one _ (by push_cast; omega) (by push_cast; omega),
          ← low _ (by omega) (by push_cast; omega)]
      congr 1
  have A0 : R 2 0 = R 2 2 := by
    rw [← A2 (k - 1) (by omega)]
    simp only [R]
    congr 1; push_cast [hk]; ring
  have still : ∀ g, 2 ≤ g → g ≤ g₀ → ∀ ρ, R g ρ = R 2 ρ := by
    intro g h1
    induction g, h1 using Nat.le_induction with
    | base => intro _ _; rfl
    | succ g h1 ih =>
      intro h2 ρ
      rw [← ih (by omega), rs g (by omega) ρ (idle g h1 (by omega) _) (idle g h1 (by omega) _)]
  obtain ⟨f1, f2⟩ := rt g₀ gd 0 ((first _).2 (by simp))
  rw [zero_add] at f1 f2
  have A2M : R 2 2 = M := by rw [← A0, ← still g₀ g2 le_rfl, f1, still g₀ g2 le_rfl, A1]
  have atw : ∀ g, 2 ≤ g → g ≤ g₀ → ∀ ρ : ℤ, 0 ≤ ρ → ρ ≤ 2 → R g ρ = M := by
    intro g h1 h2 ρ h3 h4
    rw [still g h1 h2]
    obtain rfl | rfl | rfl : ρ = 0 ∨ ρ = 1 ∨ ρ = 2 := by omega
    exacts [A0.trans A2M, A1, A2M]
  have ph0 : Phase 1 M (R (g₀ + 1)) (st (g₀ + 1)) := by
    rw [st1]
    refine ⟨by omega, by simpa using f2, fun _ => ?_, by omega, by omega⟩
    rw [← rs g₀ gd 2, atw g₀ g2 le_rfl 2 (by omega) le_rfl] <;> rw [first] <;> intro h' <;>
      have := small h' (by omega) (by omega) <;> omega
  have ph : ∀ g, g₀ + 1 ≤ g → g ≤ d → Phase 1 M (R g) (st g) := by
    intro g h1
    induction g, h1 using Nat.le_induction with
    | base => intro _; exact ph0
    | succ g h1 ih =>
      intro h2
      exact (ih (by omega)).next (by omega) (tr g (by omega) (by omega)) (rs g (by omega))
        (rt g (by omega))
  have last : ∀ ρ : ℤ, 0 ≤ ρ → ρ ≤ 2 * (1 : ℕ) → R d ρ = M := by
    have h1 := ph d (by omega) le_rfl
    rw [std] at h1
    obtain ⟨-, p0, p1, -⟩ := h1
    have p2 := p1 rfl
    simp only [Nat.cast_zero, mul_zero, zero_add] at p0
    have p3 : R d 0 = M := by
      have := one (2 * k) (by omega) le_rfl
      simp only [R, add_zero]
      rw [this, top]
    intro ρ h1 h2
    obtain rfl | rfl | rfl : ρ = 0 ∨ ρ = 1 ∨ ρ = 2 := by omega
    exacts [p3, p0.symm.trans p3, p2]
  have all : ∀ j ≤ d - (g₀ + 1), ∀ ρ : ℤ, 0 ≤ ρ → ρ ≤ 2 * (1 : ℕ) → R (d - j) ρ = M := by
    intro j
    induction j with
    | zero => intro _; exact last
    | succ j ih =>
      intro hj
      have e : d - (j + 1) + 1 = d - j := by omega
      have t := tr (d - (j + 1)) (by omega) (by omega)
      have r1 := rs (d - (j + 1)) (by omega)
      have r2 := rt (d - (j + 1)) (by omega)
      rw [e] at t r1 r2
      exact (ph (d - (j + 1)) (by omega) (by omega)).back (by omega) t r1 r2 (ih (by omega))
  have win : ∀ g, 2 ≤ g → g ≤ d → ∀ y : ℤ, 2 * k ≤ y → y ≤ 2 * k + 2 → β g y = M := by
    intro g h1 h2 y h3 h4
    have e : β g y = R g (y - 2 * k) := by simp only [R]; congr 1; ring
    rw [e]
    rcases Nat.lt_or_ge g₀ g with h5 | h5
    · have := all (d - g) (by omega) (y - 2 * k) (by omega) (by push_cast; omega)
      rwa [show d - (d - g) = g by omega] at this
    · exact atw g h1 h5 _ (by omega) (by omega)
  -- the window of the block
  have b2 : ∀ y : ℤ, 0 ≤ y → y ≤ 2 * k → β 2 y = M := by
    intro y h1 h2
    obtain ⟨i, rfl | rfl⟩ : ∃ i : ℕ, y = 2 * i ∨ y = 2 * i + 1 := ⟨(y / 2).toNat, by omega⟩
    · rcases Nat.eq_zero_or_pos i with rfl | h3
      · simpa using bot
      · have := A2 (i - 1) (by omega)
        push_cast [h3] at this
        rw [show 2 * ((i : ℤ) - 1) + 2 = 2 * i by ring] at this
        rw [this, A2M]
    · rw [(t1 i (by omega)).2, A2 i (by omega), A2M]
  have b0 : ∀ y : ℤ, 0 ≤ y → y ≤ 2 * k + 2 → β 0 y = M ∧ β 1 y = M := by
    intro y h1 h2
    rcases lt_or_ge (2 * k : ℤ) y with h3 | h3
    · obtain ⟨h4, h5⟩ := a0 y (by omega) (by omega)
      have := win 2 le_rfl (by omega) y (by omega) h2
      exact ⟨by rw [h4, h5, this], by rw [h5, this]⟩
    · refine ⟨?_, c1' y h1 h3⟩
      rcases lt_or_ge y 2 with h4 | h4
      · rw [← (two y (by omega)).2]
        exact win d (by omega) le_rfl _ (by omega) (by omega)
      · rw [← one y h4 h3]
        rcases eq_or_lt_of_le h3 with rfl | h5
        · exact win d (by omega) le_rfl _ (by omega) (by omega)
        · rw [← low y h1 h5, b2 y h1 h3]
  have special : ∀ g ≤ d, ∀ y : ℤ, 0 ≤ y → y ≤ 2 * k + 2 → β g y = M := by
    intro g hg y h1 h2
    rcases Nat.lt_or_ge g 2 with h3 | h3
    · interval_cases g
      exacts [(b0 y h1 h2).1, (b0 y h1 h2).2]
    · rcases lt_or_ge y (2 * k) with h4 | h4
      · rw [← a2 y h1 (by omega) (Or.inl h4) g h3 hg, b2 y h1 h4.le]
      · exact win g h3 hg y h4 h2
  -- every row
  have every : ∀ y, β 0 y = M := by
    intro y
    obtain ⟨n, -, hn⟩ := exists_turns (show 0 < m by omega) (c := c) (y := y)
      (z := y % (2 * k + 1 : ℕ)) (by
        rw [hg, ← Int.dvd_neg, neg_sub]; exact Int.dvd_self_sub_emod)
    have r1 := Int.emod_nonneg y (show ((2 * k + 1 : ℕ) : ℤ) ≠ 0 by omega)
    have r2 := Int.emod_lt_of_pos y (show (0 : ℤ) < (2 * k + 1 : ℕ) by omega)
    have back : ∀ j ≤ n, β 0 (y + ((n - j : ℕ) : ℤ) * c) = M := by
      intro j
      induction j with
      | zero => intro _; rw [Nat.sub_zero, per 0 _ _ hn]; exact special 0 (by omega) _ r1 (by omega)
      | succ j ih =>
        intro hj
        by_cases h1 : ∃ ρ : ℤ, 0 ≤ ρ ∧ ρ ≤ 2 * k + 2 ∧
            (m : ℤ) ∣ y + ((n - (j + 1) : ℕ) : ℤ) * c - ρ
        · obtain ⟨ρ, h2, h3, h4⟩ := h1
          rw [per 0 _ _ h4, special 0 (by omega) ρ h2 h3]
        · rw [(pass _ fun ρ h2 h3 h4 => h1 ⟨ρ, h2, h3, h4⟩).1, ← ih (by omega)]
          congr 1
          rw [show n - j = n - (j + 1) + 1 by omega]; push_cast; ring
    simpa using back n le_rfl
  intro g hgd y
  by_cases h1 : ∃ ρ : ℤ, 0 ≤ ρ ∧ ρ ≤ 2 * k + 2 ∧ (m : ℤ) ∣ y - ρ
  · obtain ⟨ρ, h2, h3, h4⟩ := h1
    rw [per g _ _ h4, special g hgd ρ h2 h3]
  · rw [(pass _ fun ρ h2 h3 h4 => h1 ⟨ρ, h2, h3, h4⟩).2 g hgd, every]

end LiftedTours
