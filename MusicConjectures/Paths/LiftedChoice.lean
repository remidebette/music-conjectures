module

public import MusicConjectures.Paths.LiftedColumns
public import Mathlib.Tactic.LinearCombination

/-!
# Where to exchange: three columns in a row, and free heights

* `exists_path`: two closed orders of `d ≥ 7` places, `d` odd. Three places in a row in one of them
  lie, in the other, at a first place, `X` and `Y` steps from it, with `Y` odd and `Y < X ≤ d - 3`,
  or at 1 and 2 steps. The proof counts parities: the steps of the second order, read as numbers
  from 1 to `d - 1`, cannot be even and odd in turn all the way round, since `d` is odd.
* `exists_heights`: the exchanges of the second bundle can avoid those of the first.

C. Fan, D. R. Lick and J. Liu, Discrete Math. 158 (1996) 49–62, use for `d ≥ 9` a path of five
edges, three in one cycle and two in the other (Proposition 3.13 p. 60). The two edges and three
places used here are fewer, so that `d = 7` needs nothing apart.
-/

@[expose] public section

namespace LiftedTours

theorem small2 {m : ℕ} {z : ℤ} (h : (m : ℤ) ∣ z) (h1 : -(2 * m) < z) (h2 : z < 2 * m) :
    z = 0 ∨ z = m ∨ z = -m := by
  rcases lt_trichotomy z 0 with h' | h' | h'
  · rcases lt_or_ge (-(m : ℤ)) z with h3 | h3
    · exact Or.inl (small h h3 (by omega))
    · have := small (z := z + m) (Int.dvd_add h (dvd_refl _)) (by omega) (by omega); omega
  · exact Or.inl h'
  · rcases lt_or_ge z (m : ℤ) with h3 | h3
    · exact Or.inl (small h (by omega) h3)
    · have := small (z := z - m) (Int.dvd_sub h (dvd_refl _)) (by omega) (by omega); omega

/-- Three places in a row for the second order, well placed for the first. -/
def Path (d : ℕ) (τ : ℤ → ℤ) : Prop :=
  ∃ i ε ε' X Y : ℤ, (ε = 1 ∨ ε = -1) ∧ (ε' = 1 ∨ ε' = -1) ∧
    (d : ℤ) ∣ ε * (τ (i + ε') - τ i) - X ∧ (d : ℤ) ∣ ε * (τ (i + 2 * ε') - τ i) - Y ∧
      ((1 ≤ Y ∧ Y < X ∧ X ≤ d - 3 ∧ Y % 2 = 1) ∨ X = 1 ∧ Y = 2)

theorem exists_even {d : ℕ} (hd : d % 2 = 1) {a : ℤ → ℤ} (per : a d = a 0) :
    ∃ i, (a i + a (i + 1)) % 2 = 0 := by
  by_contra! h
  have key : ∀ n : ℕ, (a n + a 0 + n) % 2 = 0 := by
    intro n
    induction n with
    | zero => simp; omega
    | succ n ih => have := h n; push_cast; omega
  have := key d
  rw [per] at this
  omega

theorem path_or_double {d : ℕ} (hd : d % 2 = 1) (h5 : 5 ≤ d) {τ : ℤ → ℤ}
    (per : ∀ i, (d : ℤ) ∣ τ (i + d) - τ i) (h1 : ∀ i, ¬ (d : ℤ) ∣ τ (i + 1) - τ i) :
    Path d τ ∨ ∃ i ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (d : ℤ) ∣ τ (i + 1) - τ i - 2 * ε ∧
      (d : ℤ) ∣ τ (i + 2) - τ i - 4 * ε := by
  have d0 : (0 : ℤ) < d := by omega
  let a : ℤ → ℤ := fun i => (τ (i + 1) - τ i) % d
  have ha : ∀ i, (d : ℤ) ∣ τ (i + 1) - τ i - a i := fun i => Int.dvd_self_sub_emod
  have a1 : ∀ i, 1 ≤ a i ∧ a i < d := fun i => by
    have h2 := Int.emod_nonneg (τ (i + 1) - τ i) d0.ne'
    have h3 : a i ≠ 0 := fun h => h1 i (Int.dvd_of_emod_eq_zero h)
    exact ⟨by have : a i = (τ (i + 1) - τ i) % d := rfl
              omega, Int.emod_lt_of_pos _ d0⟩
  obtain ⟨i, hi⟩ := exists_even hd (a := a) (by
    refine Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd ?_)
    have h2 := Int.dvd_sub (per 1) (per 0)
    rw [add_comm (1 : ℤ), zero_add] at h2
    convert h2 using 1; ring_nf)
  obtain ⟨A1, A2⟩ := a1 i
  obtain ⟨B1, B2⟩ := a1 (i + 1)
  obtain ⟨p, hp⟩ := ha i
  obtain ⟨q, hq⟩ := ha (i + 1)
  rw [add_assoc, one_add_one_eq_two] at hq
  generalize a i = A at *
  generalize a (i + 1) = B at *
  have e1 : τ (i + 1) = τ i + A + d * p := by linarith
  have e2 : τ (i + 2) = τ i + A + B + d * (p + q) := by linarith
  have n1 : i + 2 + -1 = i + 1 := by ring
  have n2 : i + 2 + 2 * -1 = i := by ring
  have n3 : i + 2 * 1 = i + 2 := by ring
  rcases lt_or_ge (A + B) (d : ℤ) with h | h
  · by_cases h3 : 3 ≤ A
    · refine Or.inl ⟨i, -1, 1, d - A, d - A - B, Or.inr rfl, Or.inl rfl, ⟨-p - 1, ?_⟩,
        ⟨-p - q - 1, ?_⟩, Or.inl ⟨by omega, by omega, by omega, by omega⟩⟩
      · rw [e1]; ring
      · rw [n3, e2]; ring
    by_cases h4 : 3 ≤ B
    · refine Or.inl ⟨i + 2, 1, -1, d - B, d - A - B, Or.inl rfl, Or.inr rfl, ⟨-q - 1, ?_⟩,
        ⟨-p - q - 1, ?_⟩, Or.inl ⟨by omega, by omega, by omega, by omega⟩⟩
      · rw [n1, e1, e2]; ring
      · rw [n2, e2]; ring
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (A = 1 ∧ B = 1) ∨ (A = 2 ∧ B = 2) := by omega
    · refine Or.inl ⟨i, 1, 1, 1, 2, Or.inl rfl, Or.inl rfl, ⟨p, ?_⟩, ⟨p + q, ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
      · rw [e1]; ring
      · rw [n3, e2]; ring
    · refine Or.inr ⟨i, 1, Or.inl rfl, ⟨p, ?_⟩, ⟨p + q, ?_⟩⟩
      · rw [e1]; ring
      · rw [e2]; ring
  · by_cases h3 : A ≤ d - 3
    · refine Or.inl ⟨i, 1, 1, A, A + B - d, Or.inl rfl, Or.inl rfl, ⟨p, ?_⟩,
        ⟨p + q + 1, ?_⟩, Or.inl ⟨by omega, by omega, by omega, by omega⟩⟩
      · rw [e1]; ring
      · rw [n3, e2]; ring
    by_cases h4 : B ≤ d - 3
    · refine Or.inl ⟨i + 2, -1, -1, B, A + B - d, Or.inr rfl, Or.inr rfl, ⟨q, ?_⟩,
        ⟨p + q + 1, ?_⟩, Or.inl ⟨by omega, by omega, by omega, by omega⟩⟩
      · rw [n1, e1, e2]; ring
      · rw [n2, e2]; ring
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (A = d - 1 ∧ B = d - 1) ∨ (A = d - 2 ∧ B = d - 2) := by omega
    · refine Or.inl ⟨i, -1, 1, 1, 2, Or.inr rfl, Or.inl rfl, ⟨-p - 1, ?_⟩, ⟨-p - q - 2, ?_⟩,
        Or.inr ⟨rfl, rfl⟩⟩
      · rw [e1]; ring
      · rw [n3, e2]; ring
    · refine Or.inr ⟨i, -1, Or.inr rfl, ⟨p + 1, ?_⟩, ⟨p + q + 2, ?_⟩⟩
      · rw [e1]; ring
      · rw [e2]; ring

/-- In one of the two orders, three places in a row lie well for the other. -/
theorem exists_path {d : ℕ} (hd : d % 2 = 1) (h7 : 7 ≤ d) {τ κ : ℤ → ℤ}
    (per : ∀ i, (d : ℤ) ∣ τ (i + d) - τ i) (h1 : ∀ i, ¬ (d : ℤ) ∣ τ (i + 1) - τ i)
    (inv : ∀ i j, (d : ℤ) ∣ τ i - j ↔ (d : ℤ) ∣ i - κ j) : Path d τ ∨ Path d κ := by
  refine (path_or_double hd (by omega) per h1).imp_right ?_
  rintro ⟨i, ε, hε, h2, h4⟩
  have k0 : (d : ℤ) ∣ i - κ (τ i) := (inv _ _).1 (by simp)
  have k2 : (d : ℤ) ∣ i + 1 - κ (τ i + 2 * ε) := (inv _ _).1 (by convert h2 using 1; ring)
  have k4 : (d : ℤ) ∣ i + 2 - κ (τ i + 4 * ε) := (inv _ _).1 (by convert h4 using 1; ring)
  have d0 : (0 : ℤ) < d := by omega
  set P := (κ (τ i + ε) - i) % d with hP
  have P0 := Int.emod_nonneg (κ (τ i + ε) - i) d0.ne'
  have P1 := Int.emod_lt_of_pos (κ (τ i + ε) - i) d0
  have kP : (d : ℤ) ∣ κ (τ i + ε) - i - P := Int.dvd_self_sub_emod
  -- the middle place is not one of the three
  have ne : ∀ l e : ℤ, (d : ℤ) ∣ τ (i + l) - τ i - e * ε → e = 0 ∨ e = 2 ∨ e = 4 → P ≠ l := by
    intro l e hl he h
    rw [h] at kP
    have h3 := (inv (i + l) (τ i + ε)).2 (by
      rw [← Int.dvd_neg]; convert kP using 1; ring)
    have h5 := Int.dvd_sub hl h3
    rw [show τ (i + l) - τ i - e * ε - (τ (i + l) - (τ i + ε)) = (1 - e) * ε by ring] at h5
    have := small h5 (by rcases hε with rfl | rfl <;> omega) (by rcases hε with rfl | rfl <;> omega)
    rcases hε with rfl | rfl <;> omega
  have p0 := ne 0 0 (by simp) (Or.inl rfl)
  have p1 := ne 1 2 h2 (Or.inr (Or.inl rfl))
  have p2 := ne 2 4 h4 (Or.inr (Or.inr rfl))
  rcases le_or_gt P (d - 3) with h | h
  · refine ⟨τ i, 1, ε, P, 1, Or.inl rfl, hε, ?_, ?_, Or.inl ⟨le_rfl, by omega, h, rfl⟩⟩
    · convert Int.dvd_add kP k0 using 1; ring
    · convert Int.dvd_sub k0 k2 using 1; ring
  · refine ⟨τ i + 2 * ε, -1, -ε, d + 1 - P, 1, Or.inr rfl, by omega, ?_, ?_,
      Or.inl ⟨le_rfl, by omega, by omega, rfl⟩⟩
    · rw [show τ i + 2 * ε + -ε = τ i + ε by ring]
      have h5 := Int.dvd_sub (Int.dvd_sub ((Int.dvd_neg).2 kP) k2) (dvd_refl (d : ℤ))
      convert h5 using 1; ring
    · rw [show τ i + 2 * ε + 2 * -ε = τ i by ring]
      convert Int.dvd_sub k0 k2 using 1; ring

/-! ### Free heights -/

/-- Two heights of the first bundle, odd and even, that `j` heights in steps of 2 avoid. -/
theorem exists_pair {m k j : ℕ} (hm : m = 2 * k + 1) (hj : 2 * j < m) {v : ℤ} (h2 : 2 ≤ v)
    (hv : v < m) : ∃ e e' : ℕ, e < k ∧ e' < k ∧ ∀ i : ℕ, i < j →
      ¬ (m : ℤ) ∣ v + 2 * i - (2 * e + 1) ∧ ¬ (m : ℤ) ∣ v + 2 * i - 2 * e' := by
  rcases Int.emod_two_eq_zero_or_one v with h | h
  · refine ⟨((v - 2) / 2).toNat, 0, by omega, by omega, fun i hi => ⟨fun h' => ?_, fun h' => ?_⟩⟩
      <;>
    · have := small2 h' (by omega) (by omega); omega
  · refine ⟨0, ((v - 1) / 2).toNat, by omega, by omega, fun i hi => ⟨fun h' => ?_, fun h' => ?_⟩⟩
      <;>
    · have := small2 h' (by omega) (by omega); omega

/-- **Free heights.** The first bundle has the heights `1, 3, …, 2 k - 1` in the column 2, and
`h + 2 e + 1` and `h + 2 e'` in the column of `Y`. The second, moved by `z`, avoids them, read in
one direction or the other. -/
theorem exists_heights {m k j : ℕ} (hm : m % 2 = 1) (hk : 1 ≤ k) (hkm : (2 * k + 1) ∣ m)
    (hj : 1 ≤ j) (hjm : 2 * j < m) (a b : ℤ) :
    ∃ (z h : ℤ) (e e' : ℕ), ((2 * k + 1 : ℕ) : ℤ) ∣ h ∧ e < k ∧ e' < k ∧
      (((∀ y, Od m k y → ¬ Ev m j (y - (a + z))) ∧ ∀ y, Od m j (y - (b + z)) →
          ¬ (m : ℤ) ∣ y - (h + 2 * e + 1) ∧ ¬ (m : ℤ) ∣ y - (h + 2 * e')) ∨
        ((∀ y, Od m k y → ¬ Od m j (y - (a + z))) ∧ ∀ y, Ev m j (y - (b + z)) →
          ¬ (m : ℤ) ∣ y - (h + 2 * e + 1) ∧ ¬ (m : ℤ) ∣ y - (h + 2 * e'))) := by
  obtain ⟨t, ht⟩ := hkm
  rcases Nat.lt_or_ge 1 t with h1 | h1
  · -- several rows in each class
    have h3 : 3 * (2 * k + 1) ≤ m := by
      have : t ≠ 2 := by rintro rfl; omega
      rw [ht, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    set i₀ := ((a - b + 1) * (k + 1)) % (2 * k + 1 : ℕ) with hi
    have i0 := Int.emod_nonneg ((a - b + 1) * (k + 1)) (show ((2 * k + 1 : ℕ) : ℤ) ≠ 0 by omega)
    have i1 := Int.emod_lt_of_pos ((a - b + 1) * (k + 1)) (show (0 : ℤ) < (2 * k + 1 : ℕ) by omega)
    have i2 : ((2 * k + 1 : ℕ) : ℤ) ∣ (a - b + 1) * (k + 1) - i₀ := Int.dvd_self_sub_emod
    rw [← hi] at i0 i1
    refine ⟨2 * k + 1 + 2 * i₀ - a, b - a + (2 * k + 1 + 2 * i₀) - 1, 0, 0, ?_, hk, hk,
      Or.inl ⟨?_, ?_⟩⟩
    · obtain ⟨w, hw⟩ := i2
      refine ⟨-2 * w + (a - b + 1) + 1, ?_⟩
      push_cast at hw ⊢
      linear_combination (-2) * hw
    · rintro y ⟨i, hi, h4⟩ ⟨i', hi', h5⟩
      have h6 := Int.dvd_sub h4 h5
      have := small2 h6 (by omega) (by omega)
      omega
    · rintro y ⟨i, hi, h4⟩
      constructor <;> intro h5 <;> have h6 := Int.dvd_sub h5 h4
      · have := small h6 (by omega) (by omega); omega
      · have := small h6 (by omega) (by omega); omega
  · -- one row in each class
    obtain rfl : t = 1 := by
      rcases Nat.eq_zero_or_pos t with rfl | h; · omega
      · omega
    rw [mul_one] at ht
    have m0 : (0 : ℤ) < m := by omega
    have use0 : ∀ u₀ v : ℤ, (u₀ = 0 ∨ u₀ = 2) → 2 ≤ v → v < m →
        (m : ℤ) ∣ b - a + u₀ + 1 - v → ∃ (z h : ℤ) (e e' : ℕ), ((2 * k + 1 : ℕ) : ℤ) ∣ h ∧ e < k ∧
          e' < k ∧ ((∀ y, Od m k y → ¬ Ev m j (y - (a + z))) ∧ ∀ y, Od m j (y - (b + z)) →
            ¬ (m : ℤ) ∣ y - (h + 2 * e + 1) ∧ ¬ (m : ℤ) ∣ y - (h + 2 * e')) := by
      intro u₀ v hu v1 v2 hv
      obtain ⟨e, e', he, he', h4⟩ := exists_pair ht hjm v1 v2
      refine ⟨u₀ - a, 0, e, e', by simp, he, he', ?_, ?_⟩
      · rintro y ⟨i, hi, h4⟩ ⟨i', hi', h5⟩
        have := small2 (Int.dvd_sub h4 h5) (by omega) (by omega)
        omega
      · rintro y ⟨i, hi, h5⟩
        refine ⟨fun h6 => (h4 i hi).1 ?_, fun h6 => (h4 i hi).2 ?_⟩
        · convert Int.dvd_sub (Int.dvd_sub h6 h5) hv using 1; ring
        · convert Int.dvd_sub (Int.dvd_sub h6 h5) hv using 1; ring
    set ε := (b - a - 1) % (m : ℤ) with hε
    have e0 := Int.emod_nonneg (b - a - 1) m0.ne'
    have e1 := Int.emod_lt_of_pos (b - a - 1) m0
    have e2 : (m : ℤ) ∣ b - a - 1 - ε := Int.dvd_self_sub_emod
    rw [← hε] at e0 e1
    rcases le_or_gt 2 ε with h | h
    · obtain ⟨e, e', he, he', h4⟩ := exists_pair ht hjm h e1
      refine ⟨-1 - a, 0, e, e', by simp, he, he', Or.inr ⟨?_, ?_⟩⟩
      · rintro y ⟨i, hi, h4⟩ ⟨i', hi', h5⟩
        have := small2 (Int.dvd_sub h4 h5) (by omega) (by omega)
        omega
      · rintro y ⟨i, hi, h5⟩
        refine ⟨fun h6 => (h4 i hi).1 ?_, fun h6 => (h4 i hi).2 ?_⟩
        · convert Int.dvd_sub (Int.dvd_sub h6 h5) e2 using 1; ring
        · convert Int.dvd_sub (Int.dvd_sub h6 h5) e2 using 1; ring
    · have pick : ∃ u₀ v : ℤ, (u₀ = 0 ∨ u₀ = 2) ∧ 2 ≤ v ∧ v < m ∧
          (m : ℤ) ∣ b - a + u₀ + 1 - v := by
        rcases (show ε = 0 ∨ ε = 1 by omega) with h5 | h5 <;> rw [h5] at e2
        · exact ⟨0, 2, Or.inl rfl, le_rfl, by omega, by convert e2 using 1; ring⟩
        · rcases Nat.lt_or_ge m 5 with h6 | h6
          · refine ⟨2, 2, Or.inr rfl, le_rfl, by omega, ?_⟩
            obtain rfl : m = 3 := by omega
            convert Int.dvd_add e2 (dvd_refl _) using 1; push_cast; ring
          · exact ⟨0, 3, Or.inl rfl, by omega, by omega, by convert e2 using 1; ring⟩
      obtain ⟨u₀, v, h5, h6, h7, h8⟩ := pick
      obtain ⟨z, h, e, e', r1, r2, r3, r4⟩ := use0 u₀ v h5 h6 h7 h8
      exact ⟨z, h, e, e', r1, r2, r3, Or.inl r4⟩

/-- Free heights, `m` even: the second bundle has even heights where the first has odd ones. -/
theorem exists_heights_even {m k j : ℕ} (hm : m % 2 = 0) (m0 : 0 < m) (hk : 1 ≤ k)
    (hkm : (2 * k + 1) ∣ m) (hjm : (2 * j + 1) ∣ m) (a b : ℤ) :
    ∃ (z h : ℤ) (e e' : ℕ), ((2 * k + 1 : ℕ) : ℤ) ∣ h ∧ e < k ∧ e' < k ∧
      (((∀ y, Od m k y → ¬ Ev m j (y - (a + z))) ∧ ∀ y, Od m j (y - (b + z)) →
          ¬ (m : ℤ) ∣ y - (h + 2 * e + 1) ∧ ¬ (m : ℤ) ∣ y - (h + 2 * e')) ∨
        ((∀ y, Od m k y → ¬ Od m j (y - (a + z))) ∧ ∀ y, Ev m j (y - (b + z)) →
          ¬ (m : ℤ) ∣ y - (h + 2 * e + 1) ∧ ¬ (m : ℤ) ∣ y - (h + 2 * e'))) := by
  have twice : ∀ {l : ℕ}, (2 * l + 1) ∣ m → 2 * (2 * l + 1) ≤ m := by
    rintro l ⟨w, hw⟩
    have h1 : w ≠ 0 := by rintro rfl; omega
    have h2 : w ≠ 1 := by rintro rfl; omega
    rw [hw, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have k1 := twice hkm
  have j1 := twice hjm
  have h2m : (2 : ℤ) ∣ m := by exact_mod_cast Nat.dvd_of_mod_eq_zero hm
  refine ⟨(b - a) % 2 - b, -((2 * k + 1 : ℕ) : ℤ), 0, 0, (Int.dvd_neg).2 (dvd_refl _), hk, hk,
    Or.inl ⟨?_, ?_⟩⟩
  · rintro y ⟨i, -, h4⟩ ⟨i', -, h5⟩
    have h6 := h2m.trans h4
    have h7 := h2m.trans h5
    omega
  · rintro y ⟨i, hi, h4⟩
    constructor <;> intro h5 <;> have h6 := Int.dvd_sub h5 h4 <;>
      have := small h6 (by push_cast; omega) (by push_cast; omega) <;> push_cast at this <;> omega

end LiftedTours
