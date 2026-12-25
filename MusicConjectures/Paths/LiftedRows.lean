module

public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.IntervalCases

/-!
# The tours of a bundle become one

The rows of a bundle of `2 k + 1` closed tours (`LiftedTours.lean`), on `d` columns with `m`
heights, as an abstract grid: `β g y` is the piece of the place at height `y` in the column `g`.
After the last column the row `y` goes on as the row `y + c`, and `gcd c m = 2 k + 1`.

Exchanges between the columns 0, 1 at the heights `0, 2, …, 2 k - 2` and between the columns 1, 2 at
the heights `1, 3, …, 2 k - 1` join the `2 k + 1` tours. Further exchanges come in pairs, at the
heights `h + 2 e` and `h + 2 e + 1` in two later gaps, with `h` a multiple of `2 k + 1`; they leave
one tour: `rows_const`. The state `some e` says that the first of a pair has been met and not the
second.

Pairs of exchanges that leave a tour in one piece are used by C. Fan, D. R. Lick and J. Liu,
Discrete Math. 158 (1996) 49–62, Section 2; the statement with any heights `e` is ours.
-/

@[expose] public section

namespace LiftedTours

theorem small {m : ℕ} {z : ℤ} (h : (m : ℤ) ∣ z) (h1 : -m < z) (h2 : z < m) : z = 0 := by
  rcases lt_trichotomy z 0 with h' | h' | h'
  · have := Int.le_of_dvd (by omega) ((Int.dvd_neg).2 h); omega
  · exact h'
  · have := Int.le_of_dvd h' h; omega

variable {α : Type*}

/-- What the pieces `R 0, …, R (2 k)` of a column satisfy, by the state. -/
def Phase (k : ℕ) (M : α) (R : ℤ → α) : Option ℕ → Prop
  | none => R 0 = M ∧ ∀ i : ℕ, i < k → R (2 * i + 1) = R (2 * i + 2)
  | some e => e < k ∧ R (2 * e) = R (2 * e + 1) ∧ (e = 0 → R 2 = M) ∧
      (0 < e → R 0 = M ∧ R (2 * e - 1) = R (2 * e + 2)) ∧
        ∀ i : ℕ, i < k → i ≠ e → i + 1 ≠ e → R (2 * i + 1) = R (2 * i + 2)

/-- How the state changes in a gap where the squares `S` are used. -/
inductive Trans (m k : ℕ) (h : ℤ) (S : ℤ → Prop) : Option ℕ → Option ℕ → Prop
  | idle (o : Option ℕ) : (∀ y, ¬ S y) → Trans m k h S o o
  | first (e : ℕ) : e < k → (∀ y, S y ↔ (m : ℤ) ∣ y - (h + 2 * e)) → Trans m k h S none (some e)
  | second (e : ℕ) : e < k → (∀ y, S y ↔ (m : ℤ) ∣ y - (h + 2 * e + 1)) →
      Trans m k h S (some e) none
  | second' (e : ℕ) : 1 ≤ e → e < k → (∀ y, S y ↔ (m : ℤ) ∣ y - (h + 2 * e - 1)) →
      Trans m k h S (some e) none

section gap

variable {m k : ℕ} {h : ℤ} {S : ℤ → Prop} {o o' : Option ℕ} {M : α} {R R' : ℤ → α}
  (hk : 2 * k < m) (t : Trans m k h S o o')
  (hs : ∀ ρ : ℤ, ¬ S (h + ρ) → ¬ S (h + ρ - 1) → R ρ = R' ρ)
  (ht : ∀ ρ : ℤ, S (h + ρ) → R ρ = R (ρ + 1) ∧ R' ρ = R' (ρ + 1))
include hk t hs ht

theorem Phase.next (H : Phase k M R o) : Phase k M R' o' := by
  cases t with
  | idle o hS =>
    have : R = R' := funext fun ρ => hs ρ (hS _) (hS _)
    rwa [← this]
  | first e he hS =>
    have o1 : ∀ ρ : ℤ, 0 ≤ ρ → ρ ≤ 2 * k → ρ ≠ 2 * e → ρ ≠ 2 * e + 1 → R ρ = R' ρ :=
      fun ρ h1 h2 h3 h4 => hs ρ
        (fun h' => h3 (by have := small ((hS _).1 h') (by omega) (by omega); omega))
        (fun h' => h4 (by have := small ((hS _).1 h') (by omega) (by omega); omega))
    obtain ⟨t1, t2⟩ := ht (2 * e) ((hS _).2 (by simp))
    obtain ⟨H0, H1⟩ := H
    have e1 := H1 e he
    refine ⟨he, t2, ?_, ?_, ?_⟩
    · rintro rfl
      rw [← o1 2 (by omega) (by omega) (by omega) (by omega), ← H0]
      simp only [Nat.cast_zero, mul_zero, zero_add] at t1 e1
      rw [t1, e1]
    · intro h0
      refine ⟨by rw [← o1 0 le_rfl (by omega) (by omega) (by omega), H0], ?_⟩
      rw [← o1 (2 * e - 1) (by omega) (by omega) (by omega) (by omega),
        ← o1 (2 * e + 2) (by omega) (by omega) (by omega) (by omega), ← e1, ← t1]
      have := H1 (e - 1) (by omega)
      push_cast [h0] at this
      rw [show 2 * (e : ℤ) - 1 = 2 * (e - 1) + 1 by ring, this]
      congr 1; ring
    · intro i hi h1 h2
      rw [← o1 _ (by omega) (by omega) (by omega) (by omega),
        ← o1 _ (by omega) (by omega) (by omega) (by omega), H1 i hi]
  | second e he hS =>
    have o1 : ∀ ρ : ℤ, 0 ≤ ρ → ρ ≤ 2 * k → ρ ≠ 2 * e + 1 → ρ ≠ 2 * e + 2 → R ρ = R' ρ :=
      fun ρ h1 h2 h3 h4 => hs ρ
        (fun h' => h3 (by have := small ((hS _).1 h') (by omega) (by omega); omega))
        (fun h' => h4 (by have := small ((hS _).1 h') (by omega) (by omega); omega))
    obtain ⟨t1, t2⟩ := ht (2 * e + 1) ((hS _).2 (by simp [add_assoc]))
    rw [show 2 * (e : ℤ) + 1 + 1 = 2 * e + 2 by ring] at t1 t2
    obtain ⟨-, H0, H1, H2, H3⟩ := H
    have low := o1 (2 * e) (by omega) (by omega) (by omega) (by omega)
    constructor
    · rcases Nat.eq_zero_or_pos e with rfl | h0
      · simp only [Nat.cast_zero, mul_zero, zero_add] at low H0 t1
        rw [← low, H0, t1, H1 rfl]
      · rw [← o1 0 le_rfl (by omega) (by omega) (by omega), (H2 h0).1]
    · intro i hi
      by_cases h1 : i = e
      · rw [h1, t2]
      by_cases h2 : i + 1 = e
      · subst h2
        have h3 := (H2 (by omega)).2
        push_cast at h3 low H0 t1
        rw [← o1 (2 * i + 1) (by omega) (by omega) (by omega) (by omega),
          show 2 * (i : ℤ) + 2 = 2 * (i + 1) by ring, ← low, H0, t1, ← h3]
        congr 1; ring
      · rw [← o1 _ (by omega) (by omega) (by omega) (by omega),
          ← o1 _ (by omega) (by omega) (by omega) (by omega), H3 i hi h1 h2]
  | second' e e1 he hS =>
    have o1 : ∀ ρ : ℤ, 0 ≤ ρ → ρ ≤ 2 * k → ρ ≠ 2 * e - 1 → ρ ≠ 2 * e → R ρ = R' ρ :=
      fun ρ h1 h2 h3 h4 => hs ρ
        (fun h' => h3 (by have := small ((hS _).1 h') (by omega) (by omega); omega))
        (fun h' => h4 (by have := small ((hS _).1 h') (by omega) (by omega); omega))
    obtain ⟨t1, t2⟩ := ht (2 * e - 1) ((hS _).2 (by simp [add_sub_assoc]))
    rw [sub_add_cancel] at t1 t2
    obtain ⟨-, H0, -, H2, H3⟩ := H
    obtain ⟨H4, H5⟩ := H2 (by omega)
    refine ⟨by rw [← o1 0 le_rfl (by omega) (by omega) (by omega), H4], fun i hi => ?_⟩
    by_cases h1 : i = e
    · rw [h1, ← o1 _ (by omega) (by omega) (by omega) (by omega),
        ← o1 _ (by omega) (by omega) (by omega) (by omega), ← H0, ← t1, H5]
    by_cases h2 : i + 1 = e
    · subst h2
      push_cast at t2
      rw [show 2 * (i : ℤ) + 1 = 2 * (i + 1) - 1 by ring, t2,
        show 2 * ((i : ℤ) + 1) = 2 * i + 2 by ring]
    · rw [← o1 _ (by omega) (by omega) (by omega) (by omega),
        ← o1 _ (by omega) (by omega) (by omega) (by omega), H3 i hi h1 h2]

theorem Phase.back (H : Phase k M R o) (h' : ∀ ρ : ℤ, 0 ≤ ρ → ρ ≤ 2 * k → R' ρ = M) (ρ : ℤ)
    (h1 : 0 ≤ ρ) (h2 : ρ ≤ 2 * k) : R ρ = M := by
  cases t with
  | idle o hS => rw [hs ρ (hS _) (hS _), h' ρ h1 h2]
  | first e he hS =>
    have o1 : ∀ ρ : ℤ, 0 ≤ ρ → ρ ≤ 2 * k → ρ ≠ 2 * e → ρ ≠ 2 * e + 1 → R ρ = M :=
      fun ρ h1 h2 h3 h4 => (hs ρ
        (fun h' => h3 (by have := small ((hS _).1 h') (by omega) (by omega); omega))
        (fun h' => h4 (by have := small ((hS _).1 h') (by omega) (by omega); omega))).trans
          (h' ρ h1 h2)
    obtain ⟨t1, -⟩ := ht (2 * e) ((hS _).2 (by simp))
    have e1 := (H.2 e he).trans (o1 _ (by omega) (by omega) (by omega) (by omega))
    by_cases h3 : ρ = 2 * e
    · rw [h3, t1, e1]
    by_cases h4 : ρ = 2 * e + 1
    · rw [h4, e1]
    exact o1 ρ h1 h2 h3 h4
  | second e he hS =>
    have o1 : ∀ ρ : ℤ, 0 ≤ ρ → ρ ≤ 2 * k → ρ ≠ 2 * e + 1 → ρ ≠ 2 * e + 2 → R ρ = M :=
      fun ρ h1 h2 h3 h4 => (hs ρ
        (fun h' => h3 (by have := small ((hS _).1 h') (by omega) (by omega); omega))
        (fun h' => h4 (by have := small ((hS _).1 h') (by omega) (by omega); omega))).trans
          (h' ρ h1 h2)
    obtain ⟨t1, -⟩ := ht (2 * e + 1) ((hS _).2 (by simp [add_assoc]))
    rw [show 2 * (e : ℤ) + 1 + 1 = 2 * e + 2 by ring] at t1
    have e1 := H.2.1.symm.trans (o1 _ (by omega) (by omega) (by omega) (by omega))
    by_cases h3 : ρ = 2 * e + 1
    · rw [h3, e1]
    by_cases h4 : ρ = 2 * e + 2
    · rw [h4, ← t1, e1]
    exact o1 ρ h1 h2 h3 h4
  | second' e e1 he hS =>
    have o1 : ∀ ρ : ℤ, 0 ≤ ρ → ρ ≤ 2 * k → ρ ≠ 2 * e - 1 → ρ ≠ 2 * e → R ρ = M :=
      fun ρ h1 h2 h3 h4 => (hs ρ
        (fun h' => h3 (by have := small ((hS _).1 h') (by omega) (by omega); omega))
        (fun h' => h4 (by have := small ((hS _).1 h') (by omega) (by omega); omega))).trans
          (h' ρ h1 h2)
    obtain ⟨t1, -⟩ := ht (2 * e - 1) ((hS _).2 (by simp [add_sub_assoc]))
    rw [sub_add_cancel] at t1
    have e2 := H.2.1.trans (o1 _ (by omega) (by omega) (by omega) (by omega))
    by_cases h3 : ρ = 2 * e - 1
    · rw [h3, t1, e2]
    by_cases h4 : ρ = 2 * e
    · rw [h4, e2]
    exact o1 ρ h1 h2 h3 h4

end gap

/-- Going round by `c`, one comes from `y` to every `z` that differs by a multiple of `gcd c m`. -/
theorem exists_turns {m : ℕ} (hm : 0 < m) {c y z : ℤ} (h : (Int.gcd c m : ℤ) ∣ z - y) :
    ∃ n : ℕ, 0 < n ∧ (m : ℤ) ∣ y + n * c - z := by
  obtain ⟨w, hw⟩ := h
  have bz := Int.gcd_eq_gcd_ab c m
  set a := Int.gcdA c m * w
  refine ⟨((a % m) + m).toNat, by have := Int.emod_nonneg a (show (m : ℤ) ≠ 0 by omega); omega, ?_⟩
  rw [Int.toNat_of_nonneg (by have := Int.emod_nonneg a (show (m : ℤ) ≠ 0 by omega); omega)]
  have e := Int.emod_add_mul_ediv a m
  refine ⟨c - (a / m) * c - Int.gcdB c m * w, ?_⟩
  have : z = y + (c * Int.gcdA c m + m * Int.gcdB c m) * w := by rw [← bz]; linarith
  rw [this, show a % m = a - m * (a / m) by linarith]
  simp only [a]; ring

/-- **The rows of the bundle become one tour.** -/
theorem rows_const (β : ℕ → ℤ → α) (S : ℕ → ℤ → Prop) {m d k : ℕ} {c h : ℤ} (hd : 2 ≤ d)
    (hk : 1 ≤ k) (hm : 0 < m) (hg : Int.gcd c m = 2 * k + 1)
    (per : ∀ g y y', (m : ℤ) ∣ y - y' → β g y = β g y')
    (wrap : ∀ y, β d y = β 0 (y + c))
    (straight : ∀ g < d, ∀ y, ¬ S g y → ¬ S g (y - 1) → β g y = β (g + 1) y)
    (turn : ∀ g < d, ∀ y, S g y → β g y = β g (y + 1) ∧ β (g + 1) y = β (g + 1) (y + 1))
    (s0 : ∀ y, S 0 y ↔ ∃ i : ℕ, i < k ∧ (m : ℤ) ∣ y - 2 * i)
    (s1 : ∀ y, S 1 y ↔ ∃ i : ℕ, i < k ∧ (m : ℤ) ∣ y - (2 * i + 1))
    (hh : ((2 * k + 1 : ℕ) : ℤ) ∣ h) (st : ℕ → Option ℕ) (st2 : st 2 = none) (std : st d = none)
    (tr : ∀ g, 2 ≤ g → g < d → Trans m k h (S g) (st g) (st (g + 1))) :
    ∀ g ≤ d, ∀ y, β g y = β 1 0 := by
  set M := β 1 0
  have dm : ((2 * k + 1 : ℕ) : ℤ) ∣ m := by rw [← hg]; exact Int.gcd_dvd_right c m
  have dc : ((2 * k + 1 : ℕ) : ℤ) ∣ c := by rw [← hg]; exact Int.gcd_dvd_left c m
  have hkm : 2 * k < m := by have := Int.le_of_dvd (by omega) dm; omega
  -- the two windows
  let W : ℤ → Prop := fun y => ∃ ρ : ℤ, 0 ≤ ρ ∧ ρ ≤ 2 * k ∧ (m : ℤ) ∣ y - ρ
  have no0 : ∀ y, ¬ W y → ¬ S 0 y ∧ ¬ S 0 (y - 1) ∧ ¬ S 1 y ∧ ¬ S 1 (y - 1) := by
    intro y hy
    simp only [s0, s1]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨i, hi, h'⟩ <;> apply hy
    · exact ⟨2 * i, by omega, by omega, h'⟩
    · exact ⟨2 * i + 1, by omega, by omega, by convert h' using 1; ring⟩
    · exact ⟨2 * i + 1, by omega, by omega, h'⟩
    · exact ⟨2 * i + 2, by omega, by omega, by convert h' using 1; ring⟩
  have no2 : ∀ g, 2 ≤ g → g < d → ∀ y, ¬ W (y - h) → ¬ S g y ∧ ¬ S g (y - 1) := by
    intro g h1 h2 y hy
    have key : ∀ e : ℕ, e < k → ¬ (m : ℤ) ∣ y - (h + 2 * e) ∧ ¬ (m : ℤ) ∣ y - 1 - (h + 2 * e) ∧
        ¬ (m : ℤ) ∣ y - 1 - (h + 2 * e + 1) := fun e he =>
      ⟨fun h' => hy ⟨2 * e, by omega, by omega, by convert h' using 1; ring⟩,
        fun h' => hy ⟨2 * e + 1, by omega, by omega, by convert h' using 1; ring⟩,
        fun h' => hy ⟨2 * e + 2, by omega, by omega, by convert h' using 1; ring⟩⟩
    generalize hS : S g = Sg
    have t := tr g h1 h2
    rw [hS] at t
    generalize st g = o, st (g + 1) = o' at t
    cases t with
    | idle o h3 => exact ⟨h3 _, h3 _⟩
    | first e he h3 => rw [h3, h3]; exact ⟨(key e he).1, (key e he).2.1⟩
    | second e he h3 =>
      rw [h3, h3]
      exact ⟨fun h' => (key e he).2.1 (by convert h' using 1; ring), (key e he).2.2⟩
    | second' e e1 he h3 =>
      rw [h3, h3]
      exact ⟨fun h' => hy ⟨2 * e - 1, by omega, by omega, by convert h' using 1; ring⟩,
        fun h' => hy ⟨2 * e, by omega, by omega, by convert h' using 1; ring⟩⟩
  have a0 : ∀ y, ¬ W y → β 0 y = β 1 y ∧ β 1 y = β 2 y := fun y hy => by
    obtain ⟨h1, h2, h3, h4⟩ := no0 y hy
    exact ⟨straight 0 (by omega) y h1 h2, straight 1 (by omega) y h3 h4⟩
  have a2 : ∀ y, ¬ W (y - h) → ∀ g, 2 ≤ g → g ≤ d → β 2 y = β g y := by
    intro y hy g h1
    induction g, h1 using Nat.le_induction with
    | base => intro _; rfl
    | succ g h1 ih =>
      intro h2
      obtain ⟨h3, h4⟩ := no2 g h1 (by omega) y hy
      rw [ih (by omega), straight g (by omega) y h3 h4]
  -- one row in each class
  have cls : ∀ ρ ρ' : ℤ, 0 ≤ ρ → ρ ≤ 2 * k → 0 ≤ ρ' → ρ' ≤ 2 * k →
      ((2 * k + 1 : ℕ) : ℤ) ∣ ρ - ρ' → ρ = ρ' := fun ρ ρ' h1 h2 h3 h4 h5 => by
    have := small h5 (by push_cast; omega) (by push_cast; omega); omega
  have hit : ∀ (y ρ : ℤ), 0 ≤ ρ → ρ ≤ 2 * k → ((2 * k + 1 : ℕ) : ℤ) ∣ y - ρ →
      (W y → (m : ℤ) ∣ y - ρ) ∧ (W (y - h) → (m : ℤ) ∣ y - (h + ρ)) := by
    intro y ρ h1 h2 h3
    constructor <;> rintro ⟨ρ', h4, h5, h6⟩
    · rwa [cls ρ ρ' h1 h2 h4 h5 (by
        have := Int.dvd_sub (dm.trans h6) h3
        convert this using 1; ring)]
    · rw [cls ρ ρ' h1 h2 h4 h5 (by
        have := Int.dvd_add (Int.dvd_sub (dm.trans h6) h3) hh
        convert this using 1; ring)]
      convert h6 using 1; ring
  -- from `y` round to `z`
  have arc : ∀ (y z ρ : ℤ), 0 ≤ ρ → ρ ≤ 2 * k → ((2 * k + 1 : ℕ) : ℤ) ∣ y - ρ →
      ((2 * k + 1 : ℕ) : ℤ) ∣ z - ρ →
      (∀ x, (m : ℤ) ∣ x - ρ ∨ (m : ℤ) ∣ x - (h + ρ) → (m : ℤ) ∣ x - y ∨ (m : ℤ) ∣ x - z) →
      β 0 (y + c) = β 0 z := by
    intro y z ρ h1 h2 h3 h4 h5
    have ex := exists_turns hm (c := c) (y := y) (z := z) (by
      rw [hg]; have := Int.dvd_sub h4 h3; convert this using 1; ring)
    classical
    obtain ⟨n0, n1⟩ := Nat.find_spec ex
    set n := Nat.find ex
    have mn : ∀ l < n, 0 < l → ¬ (m : ℤ) ∣ y + l * c - z := fun l hl h0 h' =>
      Nat.find_min ex hl ⟨h0, h'⟩
    have go : ∀ l : ℕ, 1 ≤ l → l ≤ n → β 0 (y + c) = β 0 (y + l * c) := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base => intro _; simp
      | succ l hl ih =>
        intro hln
        have nz := mn l (by omega) (by omega)
        have ny : ¬ (m : ℤ) ∣ y + l * c - y := fun h' => mn (n - l) (by omega) (by omega) (by
          have := Int.dvd_sub n1 h'
          push_cast [show l ≤ n by omega]
          convert this using 1; ring)
        have cl : ((2 * k + 1 : ℕ) : ℤ) ∣ y + l * c - ρ := by
          have := Int.dvd_add h3 (Dvd.dvd.mul_left dc (l : ℤ))
          convert this using 1; ring
        obtain ⟨c1, c2⟩ := hit _ ρ h1 h2 cl
        have w1 : ¬ W (y + l * c) := fun h' => (h5 _ (Or.inl (c1 h'))).elim ny nz
        have w2 : ¬ W (y + l * c - h) := fun h' => (h5 _ (Or.inr (c2 h'))).elim ny nz
        rw [ih (by omega), (a0 _ w1).1, (a0 _ w1).2, a2 _ w2 d hd le_rfl, wrap]
        congr 1; push_cast; ring
    rw [go n n0 le_rfl]
    exact per _ _ _ n1
  -- the first two gaps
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
    rw [straight 0 (by omega), c1 k le_rfl] <;> rw [s0] <;> rintro ⟨i, hi, h'⟩
    · have := small h' (by omega) (by omega); omega
    · have := small h' (by omega) (by omega); omega
  have bot : β 2 0 = M := by
    refine (straight 1 (by omega) 0 ?_ ?_).symm <;> rw [s1] <;> rintro ⟨i, hi, h'⟩
    · have := small h' (by omega) (by omega); omega
    · have := small ((Int.dvd_neg).2 h') (by omega) (by omega); omega
  -- the later gaps
  let R : ℕ → ℤ → α := fun g ρ => β g (h + ρ)
  have rs : ∀ g < d, ∀ ρ : ℤ, ¬ S g (h + ρ) → ¬ S g (h + ρ - 1) → R g ρ = R (g + 1) ρ :=
    fun g hg ρ => straight g hg _
  have rt : ∀ g < d, ∀ ρ : ℤ, S g (h + ρ) → R g ρ = R g (ρ + 1) ∧ R (g + 1) ρ = R (g + 1) (ρ + 1) :=
    fun g hg ρ h' => by simpa only [R, add_assoc] using turn g hg _ h'
  have cong : ∀ ρ : ℤ, ((2 * k + 1 : ℕ) : ℤ) ∣ h + ρ - ρ := fun ρ => by simpa using hh
  have A : ∀ ρ : ℤ, 0 ≤ ρ → ρ ≤ 2 * k → β 2 ρ = R 2 ρ := by
    intro ρ h1 h2
    by_cases h0 : (m : ℤ) ∣ h
    · exact per _ _ _ (by rw [show ρ - (h + ρ) = -h by ring]; exact (Int.dvd_neg).2 h0)
    have w1 : ¬ W (h + ρ) := fun h' => h0 (by
      have := (hit _ ρ h1 h2 (cong ρ)).1 h'; simpa using this)
    have w2 : ¬ W (ρ - h) := fun h' => h0 (by
      have := (hit ρ ρ h1 h2 (by simp)).2 h'
      rw [show ρ - (h + ρ) = -h by ring] at this
      exact (Int.dvd_neg).1 this)
    show _ = β 2 (h + ρ)
    rw [a2 _ w2 d hd le_rfl, wrap, ← (a0 _ w1).2, ← (a0 _ w1).1]
    exact arc _ _ ρ h1 h2 (by simp) (cong ρ) fun x hx => hx
  have B : ∀ ρ : ℤ, 0 ≤ ρ → ρ ≤ 2 * k → R d ρ = β 0 ρ := by
    intro ρ h1 h2
    show β d (h + ρ) = _
    rw [wrap]
    exact arc _ _ ρ h1 h2 (cong ρ) (by simp) fun x hx => hx.symm
  have ph : ∀ g, 2 ≤ g → g ≤ d → Phase k M (R g) (st g) := by
    intro g h1
    induction g, h1 using Nat.le_induction with
    | base =>
      intro _
      rw [st2]
      refine ⟨by rw [← A 0 le_rfl (by omega), bot], fun i hi => ?_⟩
      rw [← A _ (by omega) (by omega), ← A _ (by omega) (by omega), (t1 i hi).2]
    | succ g h1 ih =>
      intro h2
      exact (ih (by omega)).next hkm (tr g h1 (by omega)) (rs g (by omega)) (rt g (by omega))
  have last : ∀ ρ : ℤ, 0 ≤ ρ → ρ ≤ 2 * k → R d ρ = M := by
    have h1 := ph d hd le_rfl
    rw [std] at h1
    obtain ⟨p0, p1⟩ := h1
    have ev : ∀ i : ℕ, i ≤ k → R d (2 * i) = M := by
      intro i
      induction i with
      | zero => intro _; simpa using p0
      | succ i ih =>
        intro hi
        have h3 := p1 i hi
        rw [show 2 * ((i + 1 : ℕ) : ℤ) = 2 * i + 2 by push_cast; ring, ← h3,
          B _ (by omega) (by omega), ← (t0 i hi).1, ← B _ (by omega) (by omega), ih (by omega)]
    intro ρ h1 h2
    obtain ⟨i, rfl | rfl⟩ : ∃ i : ℕ, ρ = 2 * i ∨ ρ = 2 * i + 1 := ⟨(ρ / 2).toNat, by omega⟩
    · exact ev i (by omega)
    · rw [B _ h1 h2, ← (t0 i (by omega)).1, ← B _ (by omega) (by omega), ev i (by omega)]
  have all : ∀ j ≤ d - 2, ∀ ρ : ℤ, 0 ≤ ρ → ρ ≤ 2 * k → R (d - j) ρ = M := by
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
      exact (ph (d - (j + 1)) (by omega) (by omega)).back hkm t r1 r2 (ih (by omega))
  have win : ∀ g, 2 ≤ g → g ≤ d → ∀ ρ : ℤ, 0 ≤ ρ → ρ ≤ 2 * k → R g ρ = M := fun g h1 h2 => by
    have := all (d - g) (by omega)
    rwa [show d - (d - g) = g by omega] at this
  -- every row
  have w0 : ∀ y, W y → β 0 y = M ∧ β 1 y = M ∧ β 2 y = M := by
    rintro y ⟨ρ, h1, h2, h3⟩
    rw [per 0 _ _ h3, per 1 _ _ h3, per 2 _ _ h3]
    exact ⟨by rw [← B ρ h1 h2, last ρ h1 h2], c1' ρ h1 h2,
      by rw [A ρ h1 h2, win 2 le_rfl hd ρ h1 h2]⟩
  have w2 : ∀ y, W (y - h) → ∀ g, 2 ≤ g → g ≤ d → β g y = M := by
    rintro y ⟨ρ, h1, h2, h3⟩ g h4 h5
    rw [per g y (h + ρ) (by convert h3 using 1; ring)]
    exact win g h4 h5 ρ h1 h2
  have b0 : ∀ y, β 0 y = M := by
    intro y
    obtain ⟨n, -, hn⟩ := exists_turns hm (c := c) (y := y) (z := y % (2 * k + 1 : ℕ)) (by
      rw [hg, ← Int.dvd_neg, neg_sub]; exact Int.dvd_self_sub_emod)
    have r1 := Int.emod_nonneg y (show ((2 * k + 1 : ℕ) : ℤ) ≠ 0 by omega)
    have r2 : y % (2 * k + 1 : ℕ) ≤ 2 * k := by
      have := Int.emod_lt_of_pos y (show (0 : ℤ) < (2 * k + 1 : ℕ) by omega)
      omega
    have back : ∀ j ≤ n, β 0 (y + ((n - j : ℕ) : ℤ) * c) = M := by
      intro j
      induction j with
      | zero => intro _; exact (w0 _ ⟨_, r1, r2, hn⟩).1
      | succ j ih =>
        intro hj
        set x := y + ((n - (j + 1) : ℕ) : ℤ) * c with hx
        have e : x + c = y + ((n - j : ℕ) : ℤ) * c := by
          rw [hx, show n - j = n - (j + 1) + 1 by omega]; push_cast; ring
        by_cases h1 : W x
        · exact (w0 x h1).1
        rw [(a0 _ h1).1, (a0 _ h1).2]
        by_cases h2 : W (x - h)
        · exact w2 x h2 2 le_rfl hd
        rw [a2 _ h2 d hd le_rfl, wrap, e, ih (by omega)]
    simpa using back n le_rfl
  intro g hgd y
  rcases Nat.lt_or_ge g 2 with h1 | h1
  · by_cases h2 : W y
    · obtain ⟨h3, h4, -⟩ := w0 y h2
      interval_cases g
      exacts [h3, h4]
    · interval_cases g
      exacts [b0 y, by rw [← (a0 y h2).1, b0]]
  · by_cases h2 : W (y - h)
    · exact w2 y h2 g h1 hgd
    rw [← a2 y h2 g h1 hgd]
    by_cases h3 : W y
    · exact (w0 y h3).2.2
    · rw [← (a0 y h3).2, ← (a0 y h3).1, b0]

end LiftedTours
