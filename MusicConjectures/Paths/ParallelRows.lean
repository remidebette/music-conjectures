module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.PrincipalIdealDomain
public import MusicConjectures.Paths.LiftedColumns

/-!
# Exchanges in pairs, in a chain, and one between columns that run the same way

Three statements on labellings of a grid, for `LiftedParallel.lean`. A labelling that agrees with
all edges of a graph and must be constant shows that the graph is connected.

* `pairs_rows`: a bundle that gives away its last gap whole (`ZigzagRows.lean`), with pairs of
  exchanges in neighbouring gaps, one square apart in height: one tour. The heights of the pairs
  are free.
* `chain_rows`: a bundle of `G` tours with one exchange between the tours `j` and `j + 1`, for each
  `j < G - 1`, in any gap: one tour. The changes of a labelling along the tour `j` add up to 0, and
  the tour 0 has one change only, so it has none; then the tour 1 has none, and so on.
* `balance`: the columns, when every step changes the parity of the column. The changes along each
  column add up to 0. With signs by the parity of the column, the two ends of an exchange cancel,
  but for the exchange beside the gap given away, whose change is counted twice. So it is 0.
-/

@[expose] public section

namespace LiftedTours

/-! ### Sums of a function with a period -/

/-- The sum over a period does not depend on where it starts. -/
theorem sum_shift {m : ℕ} {f : ℤ → ℤ} (per : ∀ y, f (y + m) = f y) (t : ℤ) :
    ∑ i ∈ Finset.range m, f (t + i) = ∑ i ∈ Finset.range m, f i := by
  have one : ∀ t : ℤ, ∑ i ∈ Finset.range m, f (t + 1 + i) = ∑ i ∈ Finset.range m, f (t + i) := by
    intro t
    have h1 := Finset.sum_range_succ (fun i : ℕ => f (t + i)) m
    have h2 := Finset.sum_range_succ' (fun i : ℕ => f (t + i)) m
    have h3 : ∑ i ∈ Finset.range m, f (t + ((i + 1 : ℕ) : ℤ)) =
        ∑ i ∈ Finset.range m, f (t + 1 + i) :=
      Finset.sum_congr rfl fun i _ => by congr 1; push_cast; ring
    rw [per t] at h1
    rw [h3, Nat.cast_zero, add_zero] at h2
    linarith
  induction t using Int.induction_on with
  | zero => simp
  | succ n ih => rw [one, ih]
  | pred n ih => rw [← ih, ← one, sub_add_cancel]

/-- The changes over a period add up to 0. -/
theorem sum_change {m : ℕ} {f : ℤ → ℤ} (per : ∀ y, f (y + m) = f y) (t : ℤ) :
    ∑ i ∈ Finset.range m, (f (i + t) - f i) = 0 := by
  rw [Finset.sum_sub_distrib, ← sum_shift per t, sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => by rw [add_comm]

theorem per_of_dvd {α : Type*} {m : ℕ} {f : ℤ → α} (per : ∀ y y', (m : ℤ) ∣ y - y' → f y = f y')
    (y : ℤ) : f (y + m) = f y := per _ _ (by simp)

/-! ### Pairs of exchanges -/

section pair

variable {α : Type*} {m : ℕ} {a b : ℤ} {R₀ R₁ R₂ : ℤ → α}

theorem not_dvd_of_lt {z : ℤ} (h1 : 0 < z) (h2 : z < m) : ¬ (m : ℤ) ∣ z := fun h => by
  have := Int.le_of_dvd h1 h; omega

/-- Two exchanges, the second one higher. -/
theorem pair_up (hm : m % 2 = 0) (h4 : 4 ≤ m) (ha : a % 2 = 0)
    (p₀ : ∀ y y', (m : ℤ) ∣ y - y' → R₀ y = R₀ y') (p₁ : ∀ y y', (m : ℤ) ∣ y - y' → R₁ y = R₁ y')
    (p₂ : ∀ y y', (m : ℤ) ∣ y - y' → R₂ y = R₂ y')
    (s₀ : ∀ y, ¬ (m : ℤ) ∣ y - a → ¬ (m : ℤ) ∣ y - 1 - a → R₀ y = R₁ y)
    (t₀ : R₀ a = R₀ (a + 1)) (t₀' : R₁ a = R₁ (a + 1))
    (s₁ : ∀ y, ¬ (m : ℤ) ∣ y - (a + 1) → ¬ (m : ℤ) ∣ y - 1 - (a + 1) → R₁ y = R₂ y)
    (t₁ : R₁ (a + 1) = R₁ (a + 1 + 1)) (t₁' : R₂ (a + 1) = R₂ (a + 1 + 1))
    (L : ∀ y : ℤ, y % 2 = 1 → R₀ y = R₀ (y + 1)) :
    (∀ y : ℤ, y % 2 = 1 → R₂ y = R₂ (y + 1)) ∧
      ∀ M, (∀ y, R₂ y = M) → (∀ y, R₁ y = M) ∧ ∀ y, R₀ y = M := by
  have h2m : (2 : ℤ) ∣ m := by exact_mod_cast Nat.dvd_of_mod_eq_zero hm
  have nd : ∀ z : ℤ, 0 < z → z < 4 → ¬ (m : ℤ) ∣ z := fun z h1 h2 =>
    not_dvd_of_lt h1 (by omega)
  have ndn : ∀ z : ℤ, z < 0 → -4 < z → ¬ (m : ℤ) ∣ z := fun z h1 h2 h =>
    nd (-z) (by omega) (by omega) ((Int.dvd_neg).2 h)
  have odd : ∀ z : ℤ, z % 2 = 1 → ¬ (m : ℤ) ∣ z := fun z h h' => by have := h2m.trans h'; omega
  have e02 : R₀ (a + 2) = R₁ (a + 2) :=
    s₀ _ (by rw [show a + 2 - a = 2 by ring]; exact nd 2 (by omega) (by omega))
      (by rw [show a + 2 - 1 - a = 1 by ring]; exact nd 1 (by omega) (by omega))
  have e2 : a + 1 + 1 = a + 2 := by ring
  rw [e2] at t₁ t₁'
  have L1 := L (a + 1) (by omega)
  rw [e2] at L1
  have e12 : R₁ a = R₂ a := s₁ _
    (by rw [show a - (a + 1) = -1 by ring]; exact ndn _ (by omega) (by omega))
    (by rw [show a - 1 - (a + 1) = -2 by ring]; exact ndn _ (by omega) (by omega))
  constructor
  · intro y hy
    by_cases c1 : (m : ℤ) ∣ y - (a + 1)
    · rw [p₂ y _ c1, p₂ (y + 1) (a + 2) (by convert c1 using 1; ring), t₁']
    by_cases c2 : (m : ℤ) ∣ y + 1 - a
    · have f1 : R₂ y = R₂ (a - 1) := p₂ _ _ (by convert c2 using 1; ring)
      have f2 : R₂ (y + 1) = R₂ a := p₂ _ _ c2
      have f3 : R₁ (a - 1) = R₂ (a - 1) := s₁ _
        (by rw [show a - 1 - (a + 1) = -2 by ring]; exact ndn _ (by omega) (by omega))
        (by rw [show a - 1 - 1 - (a + 1) = -3 by ring]; exact ndn _ (by omega) (by omega))
      have f4 : R₀ (a - 1) = R₁ (a - 1) := s₀ _
        (by rw [show a - 1 - a = -1 by ring]; exact ndn _ (by omega) (by omega))
        (by rw [show a - 1 - 1 - a = -2 by ring]; exact ndn _ (by omega) (by omega))
      have f5 := L (a - 1) (by omega)
      rw [sub_add_cancel] at f5
      rw [f1, f2, ← f3, ← f4, f5, t₀, L1, e02, ← t₁, ← t₀', e12]
    · have g1 : R₀ y = R₁ y := s₀ _ (odd _ (by omega)) (by
        rwa [show y - 1 - a = y - (a + 1) by ring])
      have g2 : R₁ y = R₂ y := s₁ _ c1 (odd _ (by omega))
      have g3 : R₀ (y + 1) = R₁ (y + 1) := s₀ _ c2 (by
        rw [add_sub_cancel_right]; exact odd _ (by omega))
      have g4 : R₁ (y + 1) = R₂ (y + 1) := s₁ _ (odd _ (by omega)) (by rwa [add_sub_cancel_right])
      rw [← g2, ← g1, L y hy, g3, g4]
  · intro M hM
    have m1 : ∀ y, R₁ y = M := fun y => by
      by_cases c1 : (m : ℤ) ∣ y - (a + 1)
      · rw [p₁ y _ c1, ← t₀', e12, hM]
      by_cases c2 : (m : ℤ) ∣ y - 1 - (a + 1)
      · rw [p₁ y (a + 2) (by convert c2 using 1; ring), ← t₁, ← t₀', e12, hM]
      · rw [s₁ y c1 c2, hM]
    refine ⟨m1, fun y => ?_⟩
    by_cases c1 : (m : ℤ) ∣ y - a
    · rw [p₀ y _ c1, t₀, L1, e02, m1]
    by_cases c2 : (m : ℤ) ∣ y - 1 - a
    · rw [p₀ y (a + 1) (by convert c2 using 1; ring), L1, e02, m1]
    · rw [s₀ y c1 c2, m1]

/-- Two exchanges, one square apart in height: the rows stay joined in the same way. -/
theorem pair_step (hm : m % 2 = 0) (h4 : 4 ≤ m) (ha : a % 2 = 0) (hb : b = a + 1 ∨ b = a - 1)
    (p₀ : ∀ y y', (m : ℤ) ∣ y - y' → R₀ y = R₀ y') (p₁ : ∀ y y', (m : ℤ) ∣ y - y' → R₁ y = R₁ y')
    (p₂ : ∀ y y', (m : ℤ) ∣ y - y' → R₂ y = R₂ y')
    (s₀ : ∀ y, ¬ (m : ℤ) ∣ y - a → ¬ (m : ℤ) ∣ y - 1 - a → R₀ y = R₁ y)
    (t₀ : R₀ a = R₀ (a + 1)) (t₀' : R₁ a = R₁ (a + 1))
    (s₁ : ∀ y, ¬ (m : ℤ) ∣ y - b → ¬ (m : ℤ) ∣ y - 1 - b → R₁ y = R₂ y)
    (t₁ : R₁ b = R₁ (b + 1)) (t₁' : R₂ b = R₂ (b + 1))
    (L : ∀ y : ℤ, y % 2 = 1 → R₀ y = R₀ (y + 1)) :
    (∀ y : ℤ, y % 2 = 1 → R₂ y = R₂ (y + 1)) ∧
      ∀ M, (∀ y, R₂ y = M) → (∀ y, R₁ y = M) ∧ ∀ y, R₀ y = M := by
  rcases hb with rfl | rfl
  · exact pair_up hm h4 ha p₀ p₁ p₂ s₀ t₀ t₀' s₁ t₁ t₁' L
  -- read the heights downwards
  have mir : ∀ {R : ℤ → α}, (∀ y y', (m : ℤ) ∣ y - y' → R y = R y') →
      ∀ y y', (m : ℤ) ∣ y - y' → R (1 - y) = R (1 - y') := fun p y y' h =>
    p _ _ (by rw [show 1 - y - (1 - y') = -(y - y') by ring]; exact (Int.dvd_neg).2 h)
  have neg : ∀ {z z' : ℤ}, z' = -z → ¬ (m : ℤ) ∣ z → ¬ (m : ℤ) ∣ z' := fun e h h' =>
    h ((Int.dvd_neg).1 (e ▸ h'))
  obtain ⟨h1, h2⟩ := pair_up (R₀ := fun y => R₀ (1 - y)) (R₁ := fun y => R₁ (1 - y))
    (R₂ := fun y => R₂ (1 - y)) (a := -a) hm h4 (by omega) (mir p₀) (mir p₁) (mir p₂)
    (fun y h h' => s₀ _ (neg (by ring) h') (neg (by ring) h))
    (by rw [show 1 - -a = a + 1 by ring, show 1 - (-a + 1) = a by ring]; exact t₀.symm)
    (by rw [show 1 - -a = a + 1 by ring, show 1 - (-a + 1) = a by ring]; exact t₀'.symm)
    (fun y h h' => s₁ _ (neg (by ring) h') (neg (by ring) h))
    (by
      rw [show 1 - (-a + 1) = a - 1 + 1 by ring, show 1 - (-a + 1 + 1) = a - 1 by ring]
      exact t₁.symm)
    (by
      rw [show 1 - (-a + 1) = a - 1 + 1 by ring, show 1 - (-a + 1 + 1) = a - 1 by ring]
      exact t₁'.symm)
    (fun y hy => by
      have := L (-y) (by omega)
      rw [show 1 - (y + 1) = -y by ring, this]; congr 1; ring)
  refine ⟨fun y hy => ?_, fun M hM => ?_⟩
  · have := h1 (-y) (by omega)
    rw [show 1 - (-y + 1) = y by ring, show 1 - -y = y + 1 by ring] at this
    exact this.symm
  · obtain ⟨h3, h4⟩ := h2 M fun y => hM _
    refine ⟨fun y => ?_, fun y => ?_⟩
    · have := h3 (1 - y); rwa [sub_sub_cancel] at this
    · have := h4 (1 - y); rwa [sub_sub_cancel] at this

end pair

/-- The exchanges `B` in the gaps `j` and `j + 1`: none, or one in each, one square apart. -/
def Paired (m : ℕ) (B : ℕ → ℤ → Prop) (j : ℕ) : Prop :=
  (∀ y, ¬ B j y ∧ ¬ B (j + 1) y) ∨ ∃ a b : ℤ, a % 2 = 0 ∧ (b = a + 1 ∨ b = a - 1) ∧
    (∀ y, B j y ↔ (m : ℤ) ∣ y - a) ∧ ∀ y, B (j + 1) y ↔ (m : ℤ) ∣ y - b

/-- **One gap given away, the others with exchanges in pairs: the rows.** -/
theorem pairs_rows {α : Type*} {β : ℕ → ℤ → α} {m N : ℕ} (hm : m % 2 = 0) (h4 : 4 ≤ m)
    (oN : N % 2 = 1) (per : ∀ g y y', (m : ℤ) ∣ y - y' → β g y = β g y') {B : ℕ → ℤ → Prop}
    (B0 : ∀ y, ¬ B 0 y) (pairs : ∀ j, j % 2 = 1 → j + 2 ≤ N → Paired m B j)
    (straight : ∀ g < N, ∀ y, ¬ B g y → ¬ B g (y - 1) → β g y = β (g + 1) y)
    (turn : ∀ g < N, ∀ y, B g y → β g y = β g (y + 1) ∧ β (g + 1) y = β (g + 1) (y + 1))
    (left : ∀ y : ℤ, y % 2 = 1 → β 0 y = β 0 (y + 1))
    (right : ∀ y : ℤ, y % 2 = 0 → β N y = β N (y + 1)) :
    ∀ g ≤ N, ∀ y, β g y = β 0 0 := by
  have s0 : ∀ y, β 0 y = β 1 y := fun y => straight 0 (by omega) y (B0 _) (B0 _)
  have step : ∀ j, j % 2 = 1 → j + 2 ≤ N → (∀ y : ℤ, y % 2 = 1 → β j y = β j (y + 1)) →
      (∀ y : ℤ, y % 2 = 1 → β (j + 2) y = β (j + 2) (y + 1)) ∧
        ∀ M, (∀ y, β (j + 2) y = M) → (∀ y, β (j + 1) y = M) ∧ ∀ y, β j y = M := by
    intro j h1 h2 L
    rcases pairs j h1 h2 with h | ⟨a, b, ha, hb, Ba, Bb⟩
    · have e : ∀ y, β j y = β (j + 1) y := fun y => straight j (by omega) y (h _).1 (h _).1
      have e' : ∀ y, β (j + 1) y = β (j + 2) y := fun y =>
        straight (j + 1) (by omega) y (h _).2 (h _).2
      exact ⟨fun y hy => by rw [← e', ← e, L y hy, e, e'],
        fun M hM => ⟨fun y => by rw [e', hM], fun y => by rw [e, e', hM]⟩⟩
    · obtain ⟨t₀, t₀'⟩ := turn j (by omega) a ((Ba a).2 (by simp))
      obtain ⟨t₁, t₁'⟩ := turn (j + 1) (by omega) b ((Bb b).2 (by simp))
      exact pair_step hm h4 ha hb (per _) (per _) (per _)
        (fun y h h' => straight j (by omega) y (mt (Ba _).1 h) (mt (Ba _).1 h')) t₀ t₀'
        (fun y h h' => straight (j + 1) (by omega) y (mt (Bb _).1 h) (mt (Bb _).1 h')) t₁ t₁' L
  have up : ∀ i, 2 * i + 1 ≤ N → ∀ y : ℤ, y % 2 = 1 → β (2 * i + 1) y = β (2 * i + 1) (y + 1) := by
    intro i
    induction i with
    | zero => intro _ y hy; rw [← s0, ← s0, left y hy]
    | succ i ih => intro h; exact (step (2 * i + 1) (by omega) (by omega) (ih (by omega))).1
  have last : ∀ y, β N y = β N (y + 1) := fun y => by
    rcases Int.emod_two_eq_zero_or_one y with h | h
    · exact right y h
    · have := up (N / 2) (by omega) y h
      rwa [show 2 * (N / 2) + 1 = N by omega] at this
  have const : ∀ y, β N y = β N 0 := by
    intro y
    induction y using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [← last, ih]
    | pred n ih => rw [last, sub_add_cancel, ih]
  have down : ∀ i, 2 * i + 1 ≤ N → (∀ y, β (N - 2 * i) y = β N 0) ∧
      (1 ≤ i → ∀ y, β (N - 2 * i + 1) y = β N 0) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨const, by omega⟩
    | succ i ih =>
      intro h
      have h1 := (ih (by omega)).1
      have h2 := up ((N - 2 * (i + 1)) / 2) (by omega)
      rw [show 2 * ((N - 2 * (i + 1)) / 2) + 1 = N - 2 * (i + 1) by omega] at h2
      have h3 := (step (N - 2 * (i + 1)) (by omega) (by omega) h2).2 (β N 0)
        (by rwa [show N - 2 * (i + 1) + 2 = N - 2 * i by omega])
      exact ⟨h3.2, fun _ => h3.1⟩
  have all : ∀ g ≤ N, ∀ y, β g y = β N 0 := by
    intro g hg y
    rcases Nat.eq_zero_or_pos g with rfl | h0
    · rw [s0]
      have := (down (N / 2) (by omega)).1 y
      rwa [show N - 2 * (N / 2) = 1 by omega] at this
    rcases Nat.mod_two_eq_zero_or_one g with h | h
    · have := (down ((N + 1 - g) / 2) (by omega)).2 (by omega) y
      rwa [show N - 2 * ((N + 1 - g) / 2) + 1 = g by omega] at this
    · have := (down ((N - g) / 2) (by omega)).1 y
      rwa [show N - 2 * ((N - g) / 2) = g by omega] at this
  exact fun g hg y => (all g hg y).trans (all 0 (by omega) 0).symm

/-! ### A chain of exchanges -/

/-- **One exchange between the tours `j` and `j + 1`, for each `j`: the rows.** -/
theorem chain_rows {α : Type*} {β : ℕ → ℤ → α} {m d G : ℕ} {c : ℤ} (hm : 0 < m)
    (hG : Int.gcd c m = G) (per : ∀ g y y', (m : ℤ) ∣ y - y' → β g y = β g y')
    (wrap : ∀ y, β d y = β 0 (y + c)) {B : ℕ → ℤ → Prop} {gp : ℕ → ℕ}
    (hB : ∀ g y, B g y ↔ ∃ j : ℕ, j + 1 < G ∧ gp j = g ∧ (m : ℤ) ∣ y - j)
    (hgp : ∀ j, j + 1 < G → gp j < d)
    (straight : ∀ g < d, ∀ y, ¬ B g y → ¬ B g (y - 1) → β g y = β (g + 1) y)
    (turn : ∀ g < d, ∀ y, B g y → β g y = β g (y + 1) ∧ β (g + 1) y = β (g + 1) (y + 1)) :
    ∀ g ≤ d, ∀ y, β g y = β 0 0 := by
  have Gc : (G : ℤ) ∣ c := hG ▸ Int.gcd_dvd_left c m
  have Gm : (G : ℤ) ∣ m := hG ▸ Int.gcd_dvd_right c m
  have G0 : 0 < G := by
    rcases Nat.eq_zero_or_pos G with h | h
    · rw [h] at Gm; have := Int.zero_dvd.1 Gm; omega
    · exact h
  obtain ⟨m', hm'⟩ : G ∣ m := by exact_mod_cast Gm
  obtain ⟨c', rfl⟩ := Gc
  have m0 : 0 < m' := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have mm : (m : ℤ) = G * m' := by rw [hm']; push_cast; rfl
  have G1 : (G : ℤ) ≠ 0 := by omega
  have co : IsCoprime (m' : ℤ) c' := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    have h := Int.gcd_mul_left (G : ℤ) c' m'
    rw [← mm, hG, Int.natAbs_natCast] at h
    exact (Nat.eq_of_mul_eq_mul_left G0 (by rw [mul_one]; exact h)).symm
  have same : ∀ {y : ℤ} {j j' : ℕ}, j < G → j' < G → (G : ℤ) ∣ y - j → (G : ℤ) ∣ y - j' →
      j = j' := fun h1 h2 h3 h4 => by
    have := Int.eq_zero_of_abs_lt_dvd (Int.dvd_sub h4 h3) (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  -- a labelling of the first column that goes round the tour of `j`
  have round : ∀ j : ℕ, (∀ y : ℤ, (G : ℤ) ∣ y - j → ¬ (m : ℤ) ∣ y - j →
      β 0 (y + G * c') = β 0 y) → ∀ n n' : ℤ, β 0 (j + G * c' * n) = β 0 (j + G * c' * n') := by
    intro j h
    refine column_const m0 (f := fun n : ℤ => β 0 (j + G * c' * n)) (fun n n' ⟨e, he⟩ =>
      per _ _ _ ⟨c' * e, ?_⟩) (x := 0) fun n hn => ?_
    · rw [mm]; linear_combination (G * c' : ℤ) * he
    · refine (h _ ⟨c' * n, by ring⟩ fun h' => hn ?_).symm.trans (by ring_nf)
      rw [add_sub_cancel_left, mm, mul_assoc] at h'
      rw [sub_zero]
      exact co.dvd_of_dvd_mul_left (Int.dvd_of_mul_dvd_mul_left G1 h')
  have aux : ∀ j < G, (∀ i, i + 1 = j → β (gp i) j = β (gp i + 1) j) →
      ∀ y : ℤ, (G : ℤ) ∣ y - j → ∀ g < d, β g y = β (g + 1) y := by
    intro j hj before
    have st : ∀ y : ℤ, (G : ℤ) ∣ y - j → ∀ g < d, ¬ ((m : ℤ) ∣ y - j ∧ j + 1 < G ∧ gp j = g) →
        β g y = β (g + 1) y := by
      intro y hy g hg no
      by_cases h1 : B g y
      · obtain ⟨i, hi, hgi, h2⟩ := (hB g y).1 h1
        obtain rfl := same (by omega) hj (Gm.trans h2) hy
        exact absurd ⟨h2, hi, hgi⟩ no
      by_cases h2 : B g (y - 1)
      · obtain ⟨i, hi, hgi, h3⟩ := (hB g _).1 h2
        have h4 : (m : ℤ) ∣ y - (i + 1 : ℕ) := by convert h3 using 1; push_cast; ring
        obtain rfl := same hi hj (Gm.trans h4) hy
        rw [per g _ _ h4, per (g + 1) _ _ h4, ← hgi]
        exact before i rfl
      · exact straight g hg y h1 h2
    have up : ∀ y : ℤ, (G : ℤ) ∣ y - j → ∀ g ≤ d,
        (∀ g' < g, ¬ ((m : ℤ) ∣ y - j ∧ j + 1 < G ∧ gp j = g')) → β g y = β 0 y := by
      intro y hy g
      induction g with
      | zero => exact fun _ _ => rfl
      | succ g ih =>
        intro hg no
        rw [← st y hy g (by omega) (no g (by omega)), ih (by omega) fun g' h => no g' (by omega)]
    have r := round j (fun y hy hn => by rw [← wrap, up y hy d le_rfl fun _ _ h => hn h.1]) 1 0
    rw [mul_one, mul_zero, add_zero, ← wrap] at r
    intro y hy g hg
    by_cases no : (m : ℤ) ∣ y - j ∧ j + 1 < G ∧ gp j = g
    · obtain ⟨h1, h2, h3⟩ := no
      have j0 : (G : ℤ) ∣ (j : ℤ) - j := by simp
      rw [per g _ _ h1, per (g + 1) _ _ h1, up j j0 g hg.le fun g' h h' => by omega, ← r]
      have down : ∀ i, g + 1 + i ≤ d → β (g + 1 + i) j = β (g + 1) j := by
        intro i
        induction i with
        | zero => exact fun _ => rfl
        | succ i ih =>
          intro hi
          rw [← ih (by omega)]
          exact (st j j0 (g + 1 + i) (by omega) fun h => by omega).symm
      have := down (d - (g + 1)) (by omega)
      rwa [show g + 1 + (d - (g + 1)) = d by omega] at this
    · exact st y hy g hg no
  have key : ∀ j < G, ∀ y : ℤ, (G : ℤ) ∣ y - j → ∀ g < d, β g y = β (g + 1) y := by
    intro j
    induction j with
    | zero => exact fun h0 => aux 0 h0 fun _ h => absurd h (by omega)
    | succ j ih =>
      intro hj
      refine aux (j + 1) hj fun i hi => ?_
      obtain rfl : i = j := by omega
      have h1 := hgp i hj
      obtain ⟨t1, t2⟩ := turn (gp i) h1 i ((hB _ _).2 ⟨i, hj, rfl, by simp⟩)
      push_cast
      rw [← t1, ← t2]
      exact ih (by omega) i (by simp) _ h1
  have cls : ∀ y : ℤ, (y % G).toNat < G ∧ (G : ℤ) ∣ y - (y % G).toNat := fun y => by
    have h1 := Int.emod_nonneg y G1
    have h2 := Int.emod_lt_of_pos y (show (0 : ℤ) < G by omega)
    refine ⟨by omega, ?_⟩
    rw [Int.toNat_of_nonneg h1]
    exact Int.dvd_self_sub_emod
  have flat : ∀ y, ∀ g ≤ d, β g y = β 0 y := by
    intro y g
    induction g with
    | zero => exact fun _ => rfl
    | succ g ih =>
      intro hg
      rw [← key _ (cls y).1 y (cls y).2 g (by omega), ih (by omega)]
  have first : ∀ j < G, β 0 j = β 0 0 := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro hj
      have h1 := hgp j hj
      obtain ⟨t1, -⟩ := turn (gp j) h1 j ((hB _ _).2 ⟨j, hj, rfl, by simp⟩)
      rw [flat _ _ h1.le, flat _ _ h1.le, ih (by omega)] at t1
      push_cast
      exact t1.symm
  intro g hg y
  rw [flat y g hg]
  obtain ⟨h1, t, ht⟩ := cls y
  obtain ⟨u, v, huv⟩ := co
  have h2 := round (y % G).toNat (fun y _ _ => by rw [← wrap, flat y d le_rfl]) (t * v) 0
  rw [mul_zero, add_zero, first _ h1] at h2
  rw [← h2]
  refine per 0 _ _ ⟨t * u, ?_⟩
  rw [mm]
  linear_combination ht + (G * t : ℤ) * (-huv)

end LiftedTours
