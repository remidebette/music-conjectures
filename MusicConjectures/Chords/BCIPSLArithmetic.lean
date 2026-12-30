module

public import MusicConjectures.Chords.BCIOfCyclicStep
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum.BigOperators

/-!
# The arithmetic for `PSL(d, q)`

A 2-transitive group on `n` points with a full cycle and with `PSL(d, q)` as normal subgroup, for
`d ≥ 3`, has an order that divides `aut d q f`, for `q = p ^ f`. So `n (n - 1)` divides this number.
If `l ^ 2` divides the order of the group for each prime `l` of `n`, then it divides `aut d q f`:
these conditions are `OrderConditions`. They are played against `q ^ (d - 1) ≤ n` and the upper
bounds for the order of an automorphism with inverse transpose (`BCIPSLOrders.lean`). Those bounds
are smaller than `q ^ (d - 1)` but for a finite list of pairs `(d, q)`, with `q` among 2, 3, 4 and
9, where the numbers `n` are tried one by one (`tryAll`).
-/

@[expose] public section

namespace OrbitCover.Squarefree

/-- Twice the order of `SL(d, q)`, times `f`: a multiple of the order of the group of automorphisms
of `PSL(d, q)`, for `q = p ^ f` and `d ≥ 3`. -/
def aut (d q f : ℕ) : ℕ := 2 * ((∏ i ∈ Finset.range d, (q ^ d - q ^ i)) / (q - 1)) * f

/-- The conditions on `n` that come from a number `m` that the order of the group divides. -/
structure OrderConditions (m n : ℕ) : Prop where
  four_lt : 4 < n
  almost : AlmostSquarefree n
  sq_dvd : ∀ l : ℕ, l.Prime → l ∣ n → l ^ 2 ∣ m
  mul_dvd : n * (n - 1) ∣ m

/-- No number from `a` to `b` satisfies the conditions, tried with the primes of a short list. -/
def tryAll (m a b : ℕ) : Bool :=
  (List.range (b + 1 - a)).all fun i =>
    m % ((a + i) * (a + i - 1)) != 0 || (a + i) % 8 == 0 || a + i ≤ 4 ||
      [3, 5, 7, 11, 13, 17, 31, 73].any fun l =>
        (a + i) % (l * l) == 0 || ((a + i) % l == 0 && m % (l * l) != 0)

theorem OrderConditions.false_of_tryAll {m n a b : ℕ} (h : OrderConditions m n)
    (ht : tryAll m a b = true) (ha : a ≤ n) (hb : n ≤ b) : False := by
  have h1 := List.all_eq_true.1 ht (n - a) (List.mem_range.2 (by omega))
  rw [Nat.add_sub_cancel' ha] at h1
  simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true] at h1
  rcases h1 with ((h1 | h1) | h1) | ⟨l, hl, h1⟩
  · exact h1 (Nat.mod_eq_zero_of_dvd h.mul_dvd)
  · exact h.almost.1 (Nat.dvd_of_mod_eq_zero h1)
  · exact absurd h.four_lt (by omega)
  · have hp : l.Prime ∧ l ≠ 2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    rcases h1 with h1 | ⟨h1, h2⟩
    · exact h.almost.2 l hp.1 hp.2 (Nat.dvd_of_mod_eq_zero h1)
    · exact h2 (Nat.mod_eq_zero_of_dvd (sq l ▸ h.sq_dvd l hp.1 (Nat.dvd_of_mod_eq_zero h1)))

/-- An inequality between powers that holds from its first case on. -/
theorem mul_pow_lt_of_le {a b c D h₀ h : ℕ} (hab : a ≤ b) (hb : 0 < b)
    (h0 : c * a ^ h₀ < D * b ^ h₀) (hh : h₀ ≤ h) : c * a ^ h < D * b ^ h := by
  induction h, hh using Nat.le_induction with
  | base => exact h0
  | succ h _ ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact (Nat.mul_le_mul_left _ hab).trans_lt (Nat.mul_lt_mul_of_pos_right ih hb)

/-- An automorphism that acts on the field with order `e ≥ 2` has a small order. -/
theorem arith_field {k e d c M n : ℕ} (hk : 0 < k) (he : 2 ≤ e) (hd : 3 ≤ d)
    (hc : c ≤ k ^ (2 * e - 3)) (hc0 : 0 < c) (hM : M < k ^ d) (hn : n ≤ c * M)
    (hlow : (k ^ e) ^ (d - 1) ≤ n) : False := by
  have h1 : c * M < c * k ^ d := Nat.mul_lt_mul_of_pos_left hM hc0
  have h2 : c * k ^ d ≤ k ^ (2 * e - 3 + d) := by
    rw [pow_add]; exact Nat.mul_le_mul_right _ hc
  have h3 : k ^ (2 * e - 3 + d) ≤ k ^ (e * (d - 1)) := by
    refine Nat.pow_le_pow_right hk ?_
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le he
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [show 3 + b - 1 = b + 2 by omega]
    have : (2 + a) * (b + 2) = a * b + 2 * a + 2 * b + 4 := by ring
    omega
  rw [← pow_mul] at hlow
  omega

/-- The case `(d, q) = (6, 2)`, with no inverse transpose. -/
theorem arith_six_two {n : ℕ} (h : OrderConditions (aut 6 2 1) n) (hlow : 2 ^ 5 ≤ n)
    (hn : n < 2 ^ 6) : False := by
  exact h.false_of_tryAll (a := 32) (b := 63) (by decide +kernel) hlow (by omega)

/-- The isometries of a bilinear form, for `q` a power of 2. -/
theorem arith_bilinear_two {d q f n h : ℕ} (hf : 0 < f) (hq : q = 2 ^ f) (hd : 3 ≤ d)
    (hO : OrderConditions (aut d q f) n) (hlow : q ^ (d - 1) ≤ n) (hh : 2 * h ≤ d)
    (hn : n ≤ 4 * (q + 1) ^ h) : False := by
  have hd' : q ^ d = q * q ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
  have hq0 : 0 < q := hq ▸ pow_pos two_pos f
  have hle : (q ^ 2) ^ h ≤ q ^ d := by rw [← pow_mul]; exact Nat.pow_le_pow_right hq0 hh
  have hup : q ^ (d - 1) ≤ 4 * (q + 1) ^ h := hlow.trans hn
  have hup' : (q ^ 2) ^ h ≤ 4 * q * (q + 1) ^ h := by
    calc _ ≤ q * q ^ (d - 1) := hle.trans hd'.le
      _ ≤ q * (4 * (q + 1) ^ h) := Nat.mul_le_mul_left _ hup
      _ = _ := by ring
  have hn' : n ≤ 4 * (q + 1) ^ (d / 2) :=
    hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain rfl | rfl | hf3 : f = 1 ∨ f = 2 ∨ 3 ≤ f := by omega
  · -- two elements
    obtain rfl : q = 2 := hq
    have h8 : h < 8 := by
      by_contra! hc
      have := mul_pow_lt_of_le (a := 3) (b := 4) (c := 8) (D := 1) (h₀ := 8) (by norm_num)
        (by norm_num) (by norm_num) hc
      norm_num at hup'
      omega
    have h3 : 3 ^ h ≤ 3 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hd15 : d < 15 := by
      by_contra! hc
      have : 2 ^ 14 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right two_pos (by omega)
      norm_num at this h3 hup
      omega
    clear h3 h8 hup' hup hle hd' hn hh
    interval_cases d <;> exact hO.false_of_tryAll (by decide +kernel) hlow hn'
  · -- four elements
    obtain rfl : q = 4 := hq
    have h8 : h < 3 := by
      by_contra! hc
      have := mul_pow_lt_of_le (a := 5) (b := 16) (c := 16) (D := 1) (h₀ := 3) (by norm_num)
        (by norm_num) (by norm_num) hc
      norm_num at hup'
      omega
    have h3 : 5 ^ h ≤ 5 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hd15 : d < 5 := by
      by_contra! hc
      have : 4 ^ 4 ≤ 4 ^ (d - 1) := Nat.pow_le_pow_right four_pos (by omega)
      norm_num at this h3 hup
      omega
    clear h3 h8 hup' hup hle hd' hn hh
    interval_cases d <;> exact hO.false_of_tryAll (by decide +kernel) hlow hn'
  · -- eight elements or more
    have hq8 : 8 ≤ q := hq ▸ Nat.pow_le_pow_right (n := 2) two_pos hf3
    have h2 : h < 2 := by
      by_contra! hc
      have h1 := mul_pow_lt_of_le (a := q + 1) (b := q ^ 2) (c := 4 * q) (D := 1) (h₀ := 2)
        (by nlinarith) (by positivity) ?_ hc
      · omega
      · have : 4 * (q + 1) ^ 2 < q ^ 3 := by nlinarith [Nat.mul_le_mul hq8 hq8, sq_nonneg q]
        calc 4 * q * (q + 1) ^ 2 = q * (4 * (q + 1) ^ 2) := by ring
          _ < q * q ^ 3 := Nat.mul_lt_mul_of_pos_left this hq0
          _ = _ := by ring
    have h3 : (q + 1) ^ h ≤ (q + 1) ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : q ^ 2 ≤ q ^ (d - 1) := Nat.pow_le_pow_right hq0 (by omega)
    nlinarith

/-- The isometries of a bilinear form, for `q` odd. -/
theorem arith_bilinear_odd {p d q f n h : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hf : 0 < f)
    (hq : q = p ^ f) (hd : 3 ≤ d) (hO : OrderConditions (aut d q f) n) (hlow : q ^ (d - 1) ≤ n)
    (hh : 2 * h + 2 ≤ d) (hn : n ≤ 4 * p * (q + 1) ^ h) : False := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpq : p ≤ q := hq ▸ Nat.le_self_pow hf.ne' p
  have hq0 : 0 < q := by omega
  have hup : q ^ (d - 1) ≤ 4 * q * (q + 1) ^ h :=
    hlow.trans (hn.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpq)))
  have hup' : (q ^ 2) ^ h ≤ 4 * (q + 1) ^ h := by
    refine Nat.le_of_mul_le_mul_left (c := q) ?_ hq0
    calc q * (q ^ 2) ^ h = q ^ (2 * h + 1) := by rw [← pow_mul, pow_succ']
      _ ≤ q ^ (d - 1) := Nat.pow_le_pow_right hq0 (by omega)
      _ ≤ _ := hup.trans (by rw [mul_comm 4 q, mul_assoc])
  have h2 : q ^ 2 ≤ q ^ (d - 1) := Nat.pow_le_pow_right hq0 (by omega)
  obtain hq5 | rfl : 5 ≤ q ∨ q = 3 := by
    by_contra! hc
    obtain rfl : q = 4 := by omega
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
      (hp.dvd_of_dvd_pow (n := 2) (by
        rw [show 2 ^ 2 = p ^ f from hq]; exact dvd_pow_self p hf.ne'))
    omega
  · have h1 : h < 1 := by
      by_contra! hc
      have h1 := mul_pow_lt_of_le (a := q + 1) (b := q ^ 2) (c := 4) (D := 1) (h₀ := 1)
        (by nlinarith) (by positivity) (by nlinarith) hc
      omega
    obtain rfl : h = 0 := by omega
    nlinarith
  · obtain rfl : p = 3 := by omega
    obtain rfl : f = 1 := (Nat.pow_right_injective (le_refl 3 |>.trans' (by norm_num)) (by
      simpa using hq)).symm
    have h1 : h < 2 := by
      by_contra! hc
      have h1 := mul_pow_lt_of_le (a := 4) (b := 9) (c := 4) (D := 1) (h₀ := 2)
        (by norm_num) (by norm_num) (by norm_num) hc
      norm_num at hup'
      omega
    have h3 : (3 + 1) ^ h ≤ (3 + 1) ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
    have hd5 : d < 5 := by
      by_contra! hc
      have : 3 ^ 4 ≤ 3 ^ (d - 1) := Nat.pow_le_pow_right three_pos (by omega)
      norm_num at this h3 hup
      omega
    have hn' : n ≤ 4 * 3 * (3 + 1) ^ ((d - 2) / 2) :=
      hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    clear h3 h1 hup' hup hn hh h2
    interval_cases d <;> exact hO.false_of_tryAll (by decide +kernel) hlow hn'

/-- The isometries of a hermitian form, for `q = k ^ 2` a power of 2. -/
theorem arith_hermitian_two {a d k f n h : ℕ} (hk : k = 2 ^ a) (hk1 : 1 < k) (hkf : k ^ 2 = 2 ^ f)
    (hd : 3 ≤ d) (hO : OrderConditions (aut d (k ^ 2) f) n) (hlow : (k ^ 2) ^ (d - 1) ≤ n)
    (hn : (n ≤ 2 * (k + 1) ^ h ∧ h ≤ d) ∨ (n ≤ 4 * (k + 1) ^ h ∧ h + 1 ≤ d)) : False := by
  have hd' : (k + 1) ^ d = (k + 1) ^ (d - 1) * (k + 1) := by rw [← pow_succ]; congr 1; omega
  have hn' : n ≤ 2 * (k + 1) ^ d := by
    rcases hn with ⟨hn, hh⟩ | ⟨hn, hh⟩
    · exact hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hh))
    · have : (k + 1) ^ h ≤ (k + 1) ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 := Nat.mul_le_mul_left ((k + 1) ^ (d - 1)) (by omega : 2 ≤ k + 1)
      omega
  have hup : (k ^ 2) ^ (d - 1) ≤ 2 * (k + 1) * (k + 1) ^ (d - 1) :=
    (hlow.trans hn').trans (by rw [hd']; exact (by ring : _ = _).le)
  obtain rfl | ha : a = 1 ∨ 2 ≤ a := by
    rcases a with - | a
    · omega
    · omega
  · obtain rfl : k = 2 := hk
    obtain rfl : f = 2 := (Nat.pow_right_injective le_rfl hkf).symm
    have hd8 : d < 8 := by
      by_contra! hc
      have := mul_pow_lt_of_le (a := 3) (b := 4) (c := 6) (D := 1) (h₀ := 7) (by norm_num)
        (by norm_num) (by norm_num) (by omega : 7 ≤ d - 1)
      norm_num at hup
      omega
    clear hup hn hd'
    interval_cases d <;> exact hO.false_of_tryAll (by decide +kernel) hlow hn'
  · have hk4 : 4 ≤ k := hk ▸ Nat.pow_le_pow_right (n := 2) two_pos ha
    have := mul_pow_lt_of_le (a := k + 1) (b := k ^ 2) (c := 2 * (k + 1)) (D := 1) (h₀ := 2)
      (by nlinarith) (by positivity) ?_ (by omega : 2 ≤ d - 1)
    · omega
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk4
      ring_nf
      nlinarith [sq_nonneg m, pow_pos (Nat.succ_pos m) 3, Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)]

/-- The isometries of a hermitian form, for `q = k ^ 2` odd. -/
theorem arith_hermitian_odd {p a d k f n h : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : k = p ^ a)
    (hk1 : 1 < k) (hkf : k ^ 2 = p ^ f) (hd : 3 ≤ d) (hO : OrderConditions (aut d (k ^ 2) f) n)
    (hlow : (k ^ 2) ^ (d - 1) ≤ n) (hh : h + 1 ≤ d) (hn : n ≤ 2 * p * (k + 1) ^ h) : False := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha : a ≠ 0 := by rintro rfl; rw [hk, pow_zero] at hk1; omega
  have hpk : p ≤ k := hk ▸ Nat.le_self_pow ha p
  have hn' : n ≤ 2 * k * (k + 1) ^ (d - 1) :=
    hn.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpk)
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have hup := hlow.trans hn'
  obtain hk4 | rfl : 4 ≤ k ∨ k = 3 := by omega
  · have := mul_pow_lt_of_le (a := k + 1) (b := k ^ 2) (c := 2 * k) (D := 1) (h₀ := 2)
      (by nlinarith) (by positivity) ?_ (by omega : 2 ≤ d - 1)
    · omega
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk4
      ring_nf
      nlinarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)]
  · obtain rfl : p = 3 := by omega
    obtain rfl : f = 2 := (Nat.pow_right_injective (by norm_num : 2 ≤ 3) hkf).symm
    have hd4 : d < 4 := by
      by_contra! hc
      have := mul_pow_lt_of_le (a := 4) (b := 9) (c := 6) (D := 1) (h₀ := 3) (by norm_num)
        (by norm_num) (by norm_num) (by omega : 3 ≤ d - 1)
      norm_num at hup
      omega
    obtain rfl : d = 3 := by omega
    exact hO.false_of_tryAll (by decide +kernel) hlow hn'

end OrbitCover.Squarefree
