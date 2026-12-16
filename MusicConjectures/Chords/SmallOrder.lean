module

public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination

/-!
# Intervals of small order on a note clock

On a note clock an interval of order `N` has only its own multiples for intervals killed by `N`
(`exists_mul_of_addOrderOf`): there is one interval of order two, half the note clock, two of order
three, the thirds, and two of order four, the quarters.
-/

@[expose] public section

namespace OrbitCover

variable {n : ℕ} [NeZero n]

/-- An interval killed by `N` is a multiple of any interval of order `N`. -/
theorem exists_mul_of_addOrderOf {N : ℕ} {x y : ZMod n} (hy : addOrderOf y = N)
    (hx : (N : ZMod n) * x = 0) : ∃ j < N, x = j * y := by
  have hd : addOrderOf x ∣ addOrderOf y := by
    rw [hy]; exact addOrderOf_dvd_of_nsmul_eq_zero (by rw [nsmul_eq_mul]; exact hx)
  have hle : AddSubgroup.zmultiples x ≤ AddSubgroup.zmultiples y := by
    rw [IsAddCyclic.addSubgroup_le_iff_card_dvd, Nat.card_zmultiples, Nat.card_zmultiples]
    exact hd
  have hmem := hle (AddSubgroup.mem_zmultiples x)
  rw [mem_zmultiples_iff_mem_range_addOrderOf, Finset.mem_image] at hmem
  obtain ⟨j, hj, rfl⟩ := hmem
  exact ⟨j, hy ▸ Finset.mem_range.mp hj, nsmul_eq_mul _ _⟩

/-- Only one interval other than zero vanishes when doubled. -/
theorem eq_of_double_eq_zero {x y : ZMod n} (hx : 2 * x = 0) (hy : 2 * y = 0) (hx0 : x ≠ 0)
    (hy0 : y ≠ 0) : x = y := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨j, hj, rfl⟩ := exists_mul_of_addOrderOf (N := 2)
    (addOrderOf_eq_prime (by rw [nsmul_eq_mul]; exact_mod_cast hy) hy0) (by exact_mod_cast hx)
  interval_cases j
  · simp at hx0
  · simp

/-- Two intervals of order three are equal or opposite. -/
theorem eq_or_neg_of_triple {x y : ZMod n} (hx : 3 * x = 0) (hy : 3 * y = 0) (hx0 : x ≠ 0)
    (hy0 : y ≠ 0) : x = y ∨ x = -y := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨j, hj, rfl⟩ := exists_mul_of_addOrderOf (N := 3)
    (addOrderOf_eq_prime (by rw [nsmul_eq_mul]; exact_mod_cast hy) hy0) (by exact_mod_cast hx)
  interval_cases j
  · simp at hx0
  · exact .inl (by simp)
  · exact .inr (by push_cast; linear_combination hy)

omit [NeZero n] in
/-- The order of an interval killed by `2 ^ (k + 1)` and not by `2 ^ k`. -/
theorem addOrderOf_two_pow {k : ℕ} {x : ZMod n} (h₁ : (2 ^ k : ZMod n) * x ≠ 0)
    (h₂ : (2 ^ (k + 1) : ZMod n) * x = 0) : addOrderOf x = 2 ^ (k + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine addOrderOf_eq_prime_pow (p := 2) (n := k) ?_ ?_
  · rw [nsmul_eq_mul]; push_cast; exact h₁
  · rw [nsmul_eq_mul]; push_cast; exact h₂

/-- Two intervals of order four are equal or opposite. -/
theorem eq_or_neg_of_quadruple {x y : ZMod n} (hx : 4 * x = 0) (hy : 4 * y = 0) (hx0 : 2 * x ≠ 0)
    (hy0 : 2 * y ≠ 0) : x = y ∨ x = -y := by
  obtain ⟨j, hj, rfl⟩ := exists_mul_of_addOrderOf (N := 2 ^ (1 + 1))
    (addOrderOf_two_pow (k := 1) (by rw [pow_one]; exact hy0) (by linear_combination hy))
    (by push_cast; linear_combination hx)
  norm_num at hj
  interval_cases j
  · simp at hx0
  · exact .inl (by simp)
  · exact absurd (by push_cast; linear_combination hy) hx0
  · exact .inr (by push_cast; linear_combination hy)

/-- When 8 does not divide the number of degrees, there is no interval of order eight. -/
theorem four_mul_eq_zero (h8 : ¬ 8 ∣ n) {x : ZMod n} (hx : 8 * x = 0) : 4 * x = 0 := by
  by_contra h
  have := addOrderOf_dvd_card (x := x)
  rw [addOrderOf_two_pow (k := 2) (fun e => h (by linear_combination e))
    (by linear_combination hx), ZMod.card] at this
  exact h8 this

end OrbitCover
