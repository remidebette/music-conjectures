module

public import MusicConjectures.Paths.GroupLists.Group2x2
public import MusicConjectures.Paths.GroupLists.Group2x2x2
public import MusicConjectures.Paths.GroupLists.Group2x4
public import MusicConjectures.Paths.GroupLists.Group3x3
public import MusicConjectures.Paths.GroupLists.Group2x2x3
public import MusicConjectures.Paths.GroupLists.Group2x2x2x2
public import MusicConjectures.Paths.GroupLists.Group2x2x4
public import MusicConjectures.Paths.GroupLists.Group2x8
public import MusicConjectures.Paths.GroupLists.Group4x4
public import MusicConjectures.Paths.GroupLists.Group2x3x3
public import MusicConjectures.Paths.GroupLists.Group2x2x5
public import MusicConjectures.Paths.GroupLists.Group2x2x2x3
public import MusicConjectures.Paths.GroupLists.Group2x3x4
public import MusicConjectures.Paths.GroupLists.Group5x5
public import MusicConjectures.Paths.GroupLists.Group3x3x3
public import MusicConjectures.Paths.GroupLists.Group3x9
public import MusicConjectures.Paths.GroupLists.Group2x2x7
public import MusicConjectures.Paths.GroupLists.Group2x2x2x2x2
public import MusicConjectures.Paths.GroupLists.Group2x2x2x4
public import MusicConjectures.Paths.GroupLists.Group2x2x8
public import MusicConjectures.Paths.GroupLists.Group2x4x4
public import MusicConjectures.Paths.GroupLists.Group2x16
public import MusicConjectures.Paths.GroupLists.Group4x8
public import MusicConjectures.Paths.GroupLists.Group2x2x3x3
public import MusicConjectures.Paths.GroupLists.Group2x2x9
public import MusicConjectures.Paths.GroupLists.Group3x3x4
public import MusicConjectures.Paths.GroupLists.Group2x2x2x5
public import MusicConjectures.Paths.GroupLists.Group2x4x5
public import MusicConjectures.Paths.GroupLists.Group2x2x11
public import MusicConjectures.Paths.GroupLists.Group3x3x5
public import MusicConjectures.Paths.GroupLists.Group2x2x2x2x3
public import MusicConjectures.Paths.GroupLists.Group2x2x3x4
public import MusicConjectures.Paths.GroupLists.Group2x3x8
public import MusicConjectures.Paths.GroupLists.Group3x4x4
public import MusicConjectures.Paths.GroupLists.Group7x7
public import MusicConjectures.Paths.GroupLists.Group2x5x5
public import MusicConjectures.Paths.GroupLists.Group2x2x13
public import MusicConjectures.Paths.GroupLists.Group2x3x3x3
public import MusicConjectures.Paths.GroupLists.Group2x3x9
public import MusicConjectures.Paths.GroupLists.Group2x2x2x7
public import MusicConjectures.Paths.GroupLists.Group2x4x7
public import MusicConjectures.Paths.GroupLists.Group2x2x3x5
public import MusicConjectures.Paths.GroupLists.Group3x3x7
public import MusicConjectures.Paths.GroupLists.Group2x2x2x2x2x2
public import MusicConjectures.Paths.GroupLists.Group2x2x2x2x4
public import MusicConjectures.Paths.GroupLists.Group2x2x2x8
public import MusicConjectures.Paths.GroupLists.Group2x2x4x4
public import MusicConjectures.Paths.GroupLists.Group2x2x16
public import MusicConjectures.Paths.GroupLists.Group2x4x8
public import MusicConjectures.Paths.GroupLists.Group2x32
public import MusicConjectures.Paths.GroupLists.Group4x4x4
public import MusicConjectures.Paths.GroupLists.Group4x16
public import MusicConjectures.Paths.GroupLists.Group8x8
public import MusicConjectures.Paths.GroupProducts

/-!
# Eight neighbours in the products of note clocks of at most 64 elements

Written by `scripts/alspach_small_groups.js`; do not edit by hand. The kernel checks each list
(`GroupSquares.lean`).
-/

public section

namespace GroupSquares

open LayerStages

theorem settlesEight_prod2 {a b : ℕ} (h2 : 2 ≤ a) (hab : a ≤ b) (pa : OnePrime a) (pb : OnePrime b)
    (le : a * b ≤ 64) :
    SettlesEight (ZMod a × ZMod b) := by
  have ta : a ≤ 8 := by
    by_contra h
    have := (Nat.mul_le_mul (show 9 ≤ a by omega) (show 9 ≤ b by omega))
    omega
  have tb : b ≤ 32 := by
    by_contra h
    have := (Nat.mul_le_mul (show 2 ≤ a by omega) (show 33 ≤ b by omega))
    omega
  interval_cases a <;> interval_cases b <;> first
    | exact absurd le (by decide)
    | exact settlesEight_2_2
    | exact settlesEight_2_4
    | exact settlesEight_2_8
    | exact settlesEight_2_16
    | exact settlesEight_2_32
    | exact settlesEight_3_3
    | exact settlesEight_3_9
    | exact settlesEight_4_4
    | exact settlesEight_4_8
    | exact settlesEight_4_16
    | exact settlesEight_5_5
    | exact settlesEight_7_7
    | exact settlesEight_8_8
    | exact settlesEight_prod_of_coprime (by decide) (by decide)
    | exact absurd pb (by decide +kernel)
    | exact absurd pa (by decide +kernel)

theorem settlesEight_prod3 {a b c : ℕ} (h2 : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (pa : OnePrime a)
    (pb : OnePrime b) (pc : OnePrime c) (le : a * (b * c) ≤ 64) :
    SettlesEight (ZMod a × ZMod b × ZMod c) := by
  have ta : a ≤ 4 := by
    by_contra h
    have := (Nat.mul_le_mul (show 5 ≤ a by omega) (Nat.mul_le_mul (show 5 ≤ b by omega) (show 5 ≤
      c by omega)))
    omega
  have tb : b ≤ 5 := by
    by_contra h
    have := (Nat.mul_le_mul (show 2 ≤ a by omega) (Nat.mul_le_mul (show 6 ≤ b by omega) (show 6 ≤
      c by omega)))
    omega
  have tc : c ≤ 16 := by
    by_contra h
    have := (Nat.mul_le_mul (show 2 ≤ a by omega) (Nat.mul_le_mul (show 2 ≤ b by omega) (show 17 ≤
      c by omega)))
    omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> first
    | exact absurd le (by decide)
    | exact settlesEight_2_2_2
    | exact settlesEight_2_2_3
    | exact settlesEight_2_2_4
    | exact settlesEight_2_2_5
    | exact settlesEight_2_2_7
    | exact settlesEight_2_2_8
    | exact settlesEight_2_2_9
    | exact settlesEight_2_2_11
    | exact settlesEight_2_2_13
    | exact settlesEight_2_2_16
    | exact settlesEight_2_3_3
    | exact settlesEight_2_3_4
    | exact settlesEight_2_3_8
    | exact settlesEight_2_3_9
    | exact settlesEight_2_4_4
    | exact settlesEight_2_4_5
    | exact settlesEight_2_4_7
    | exact settlesEight_2_4_8
    | exact settlesEight_2_5_5
    | exact settlesEight_3_3_3
    | exact settlesEight_3_3_4
    | exact settlesEight_3_3_5
    | exact settlesEight_3_3_7
    | exact settlesEight_3_4_4
    | exact settlesEight_4_4_4
    | exact settlesEight_prod_of_coprime₃ (by decide) (by decide) (by decide)
    | exact absurd pc (by decide +kernel)

theorem settlesEight_prod4 {a b c d : ℕ} (h2 : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (pa : OnePrime a) (pb : OnePrime b) (pc : OnePrime c) (pd : OnePrime d)
    (le : a * (b * (c * d)) ≤ 64) :
    SettlesEight (ZMod a × ZMod b × ZMod c × ZMod d) := by
  have ta : a ≤ 2 := by
    by_contra h
    have := (Nat.mul_le_mul (show 3 ≤ a by omega) (Nat.mul_le_mul (show 3 ≤ b by omega)
      (Nat.mul_le_mul (show 3 ≤ c by omega) (show 3 ≤ d by omega))))
    omega
  have tb : b ≤ 3 := by
    by_contra h
    have := (Nat.mul_le_mul (show 2 ≤ a by omega) (Nat.mul_le_mul (show 4 ≤ b by omega)
      (Nat.mul_le_mul (show 4 ≤ c by omega) (show 4 ≤ d by omega))))
    omega
  have tc : c ≤ 4 := by
    by_contra h
    have := (Nat.mul_le_mul (show 2 ≤ a by omega) (Nat.mul_le_mul (show 2 ≤ b by omega)
      (Nat.mul_le_mul (show 5 ≤ c by omega) (show 5 ≤ d by omega))))
    omega
  have td : d ≤ 8 := by
    by_contra h
    have := (Nat.mul_le_mul (show 2 ≤ a by omega) (Nat.mul_le_mul (show 2 ≤ b by omega)
      (Nat.mul_le_mul (show 2 ≤ c by omega) (show 9 ≤ d by omega))))
    omega
  obtain rfl : a = 2 := by omega
  interval_cases b <;> interval_cases c <;> interval_cases d <;> first
    | exact absurd le (by decide)
    | exact settlesEight_2_2_2_2
    | exact settlesEight_2_2_2_3
    | exact settlesEight_2_2_2_4
    | exact settlesEight_2_2_2_5
    | exact settlesEight_2_2_2_7
    | exact settlesEight_2_2_2_8
    | exact settlesEight_2_2_3_3
    | exact settlesEight_2_2_3_4
    | exact settlesEight_2_2_3_5
    | exact settlesEight_2_2_4_4
    | exact settlesEight_2_3_3_3
    | exact absurd pd (by decide +kernel)

theorem settlesEight_prod5 {a b c d e : ℕ} (h2 : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hde : d ≤ e) (pa : OnePrime a) (pb : OnePrime b) (pc : OnePrime c) (pd : OnePrime d)
    (pe : OnePrime e) (le : a * (b * (c * (d * e))) ≤ 64) :
    SettlesEight (ZMod a × ZMod b × ZMod c × ZMod d × ZMod e) := by
  have ta : a ≤ 2 := by
    by_contra h
    have := (Nat.mul_le_mul (show 3 ≤ a by omega) (Nat.mul_le_mul (show 3 ≤ b by omega)
      (Nat.mul_le_mul (show 3 ≤ c by omega) (Nat.mul_le_mul (show 3 ≤ d by omega) (show 3 ≤
      e by omega)))))
    omega
  have tb : b ≤ 2 := by
    by_contra h
    have := (Nat.mul_le_mul (show 2 ≤ a by omega) (Nat.mul_le_mul (show 3 ≤ b by omega)
      (Nat.mul_le_mul (show 3 ≤ c by omega) (Nat.mul_le_mul (show 3 ≤ d by omega) (show 3 ≤
      e by omega)))))
    omega
  have tc : c ≤ 2 := by
    by_contra h
    have := (Nat.mul_le_mul (show 2 ≤ a by omega) (Nat.mul_le_mul (show 2 ≤ b by omega)
      (Nat.mul_le_mul (show 3 ≤ c by omega) (Nat.mul_le_mul (show 3 ≤ d by omega) (show 3 ≤
      e by omega)))))
    omega
  have td : d ≤ 2 := by
    by_contra h
    have := (Nat.mul_le_mul (show 2 ≤ a by omega) (Nat.mul_le_mul (show 2 ≤ b by omega)
      (Nat.mul_le_mul (show 2 ≤ c by omega) (Nat.mul_le_mul (show 3 ≤ d by omega) (show 3 ≤
      e by omega)))))
    omega
  have te : e ≤ 4 := by
    by_contra h
    have := (Nat.mul_le_mul (show 2 ≤ a by omega) (Nat.mul_le_mul (show 2 ≤ b by omega)
      (Nat.mul_le_mul (show 2 ≤ c by omega) (Nat.mul_le_mul (show 2 ≤ d by omega) (show 5 ≤
      e by omega)))))
    omega
  obtain rfl : a = 2 := by omega
  obtain rfl : b = 2 := by omega
  obtain rfl : c = 2 := by omega
  obtain rfl : d = 2 := by omega
  interval_cases e <;> first
    | exact settlesEight_2_2_2_2_2
    | exact settlesEight_2_2_2_2_3
    | exact settlesEight_2_2_2_2_4

theorem settlesEight_prod6 {a b c d e f : ℕ} (h2 : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hde : d ≤ e) (hef : e ≤ f) (pa : OnePrime a) (pb : OnePrime b) (pc : OnePrime c)
    (pd : OnePrime d) (pe : OnePrime e) (pf : OnePrime f)
    (le : a * (b * (c * (d * (e * f)))) ≤ 64) :
    SettlesEight (ZMod a × ZMod b × ZMod c × ZMod d × ZMod e × ZMod f) := by
  have ta : a ≤ 2 := by
    by_contra h
    have := (Nat.mul_le_mul (show 3 ≤ a by omega) (Nat.mul_le_mul (show 3 ≤ b by omega)
      (Nat.mul_le_mul (show 3 ≤ c by omega) (Nat.mul_le_mul (show 3 ≤ d by omega) (Nat.mul_le_mul
      (show 3 ≤ e by omega) (show 3 ≤ f by omega))))))
    omega
  have tb : b ≤ 2 := by
    by_contra h
    have := (Nat.mul_le_mul (show 2 ≤ a by omega) (Nat.mul_le_mul (show 3 ≤ b by omega)
      (Nat.mul_le_mul (show 3 ≤ c by omega) (Nat.mul_le_mul (show 3 ≤ d by omega) (Nat.mul_le_mul
      (show 3 ≤ e by omega) (show 3 ≤ f by omega))))))
    omega
  have tc : c ≤ 2 := by
    by_contra h
    have := (Nat.mul_le_mul (show 2 ≤ a by omega) (Nat.mul_le_mul (show 2 ≤ b by omega)
      (Nat.mul_le_mul (show 3 ≤ c by omega) (Nat.mul_le_mul (show 3 ≤ d by omega) (Nat.mul_le_mul
      (show 3 ≤ e by omega) (show 3 ≤ f by omega))))))
    omega
  have td : d ≤ 2 := by
    by_contra h
    have := (Nat.mul_le_mul (show 2 ≤ a by omega) (Nat.mul_le_mul (show 2 ≤ b by omega)
      (Nat.mul_le_mul (show 2 ≤ c by omega) (Nat.mul_le_mul (show 3 ≤ d by omega) (Nat.mul_le_mul
      (show 3 ≤ e by omega) (show 3 ≤ f by omega))))))
    omega
  have te : e ≤ 2 := by
    by_contra h
    have := (Nat.mul_le_mul (show 2 ≤ a by omega) (Nat.mul_le_mul (show 2 ≤ b by omega)
      (Nat.mul_le_mul (show 2 ≤ c by omega) (Nat.mul_le_mul (show 2 ≤ d by omega) (Nat.mul_le_mul
      (show 3 ≤ e by omega) (show 3 ≤ f by omega))))))
    omega
  have tf : f ≤ 2 := by
    by_contra h
    have := (Nat.mul_le_mul (show 2 ≤ a by omega) (Nat.mul_le_mul (show 2 ≤ b by omega)
      (Nat.mul_le_mul (show 2 ≤ c by omega) (Nat.mul_le_mul (show 2 ≤ d by omega) (Nat.mul_le_mul
      (show 2 ≤ e by omega) (show 3 ≤ f by omega))))))
    omega
  obtain rfl : a = 2 := by omega
  obtain rfl : b = 2 := by omega
  obtain rfl : c = 2 := by omega
  obtain rfl : d = 2 := by omega
  obtain rfl : e = 2 := by omega
  obtain rfl : f = 2 := by omega
  exact settlesEight_2_2_2_2_2_2

end GroupSquares
