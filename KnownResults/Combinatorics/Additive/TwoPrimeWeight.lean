module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Weights on a pulse cycle of `p ^ K * q ^ H` pulses, as tables

A set of the cycle is written as a finite set `S` of pairs: the first entry counts modulo `p ^ K`,
the second modulo `q ^ H`. This file has no cycle and no polynomial in it.

* `Div p q S i j` stands for "`Φ_{p^i q^j}` divides the mask of `S`": the sums of `S` against a
  product of two kernels `ker` vanish.
* A weight is a table `f i j`, `i ≤ K`, `j ≤ H`, of nonnegative numbers, the size of a
  positive-definite weight at the frequencies of order `p^i q^j`; `tr` is its transform, that
  depends on how far two points agree modulo the powers of `p` and of `q`. `IsWeight` says that the
  weight tiles with `S`.
* `IsWeight.tr_eq_zero`: the transform vanishes at the differences of `S`.
* `IsWeight.card_le`: a set with the divisors that the weight asks for is at least as large as `S`.

**Source.** S. Fan, G. Kiss, *pd-tilings of cyclic groups with two prime divisors*,
arXiv:2612.15147v1, section 2 (Lemmas 2.1 to 2.4), rewritten with tables.
-/

@[expose] public section

namespace TilingCanons.TwoPrime

/-! ### Transforms in one variable -/

section OneVariable

/-- The sum of the characters of order `p ^ i` at a number divisible by `p` exactly `a` times. -/
noncomputable def ram (p : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | i + 1, a => (if i + 1 ≤ a then (p : ℝ) ^ (i + 1) else 0) - if i ≤ a then (p : ℝ) ^ i else 0

/-- The transform of a table `g 0, …, g n`. -/
noncomputable def tr1 (p n : ℕ) (g : ℕ → ℝ) (a : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), g i * ram p i a

/-- The mean of the transform over the multiples of `p ^ d`. -/
noncomputable def avg (p : ℕ) (g : ℕ → ℝ) (d : ℕ) : ℝ := tr1 p d g d

variable {p n d a : ℕ} {g : ℕ → ℝ}

@[simp] theorem ram_zero : ram p 0 a = 1 := rfl

theorem ram_succ (p i a : ℕ) : ram p (i + 1) a =
    (if i + 1 ≤ a then (p : ℝ) ^ (i + 1) else 0) - if i ≤ a then (p : ℝ) ^ i else 0 := rfl

theorem ram_of_le {i : ℕ} (hia : i ≤ a) (hid : i ≤ d) : ram p i a = ram p i d := by
  cases i with
  | zero => rfl
  | succ i => simp [ram_succ, hia, hid, (Nat.le_succ i).trans hia, (Nat.le_succ i).trans hid]

@[simp] theorem avg_zero : avg p g 0 = g 0 := by simp [avg, tr1]

theorem avg_succ : avg p g (d + 1) = avg p g d + ((p : ℝ) ^ (d + 1) - (p : ℝ) ^ d) * g (d + 1) := by
  unfold avg tr1
  rw [Finset.sum_range_succ _ (d + 1)]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by
      have := Finset.mem_range.1 hi
      rw [ram_of_le (a := d + 1) (d := d) (by lia) (by lia)]
  · simp [ram_succ, mul_comm]

theorem tr1_self : tr1 p n g n = avg p g n := rfl

theorem tr1_of_lt (h : a < n) : tr1 p n g a = avg p g a - (p : ℝ) ^ a * g (a + 1) := by
  unfold avg tr1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show a + m + 1 + 1 = (a + 1) + (m + 1) by ring, Finset.sum_range_add,
    Finset.sum_range_succ' _ m]
  have h0 : ∀ x ∈ Finset.range m, g (a + 1 + (x + 1)) * ram p (a + 1 + (x + 1)) a = 0 := by
    intro x _
    rw [show a + 1 + (x + 1) = (a + 1 + x) + 1 by ring, ram_succ, ite_eq_right (by lia),
      ite_eq_right (by lia)]
    simp
  rw [Finset.sum_eq_zero h0]
  simp [ram_succ]
  ring

theorem mul_avg (h : d < n) :
    (p : ℝ) * avg p g d = ((p : ℝ) - 1) * tr1 p n g d + avg p g (d + 1) := by
  rw [tr1_of_lt h, avg_succ]
  ring

theorem avg_nonneg (hp : 1 < p) (h : ∀ a ≤ n, 0 ≤ tr1 p n g a) (hd : d ≤ n) :
    0 ≤ avg p g d := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  induction hd using Nat.decreasingInduction with
  | self => exact h n le_rfl
  | of_succ k hk ih =>
    have h1 := mul_avg (p := p) (g := g) hk
    have h2 := mul_nonneg (sub_nonneg.2 hp'.le) (h k hk.le)
    exact nonneg_of_mul_nonneg_right (by linarith) (by linarith : (0 : ℝ) < p)

/-- A mean that vanishes makes the transform and the later means vanish. -/
theorem avg_eq_zero_of_le (hp : 1 < p) (h : ∀ a ≤ n, 0 ≤ tr1 p n g a) (h0 : avg p g d = 0)
    (hda : d ≤ a) (ha : a ≤ n) : avg p g a = 0 := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  induction a, hda using Nat.le_induction with
  | base => exact h0
  | succ k hk ih =>
    have h1 := mul_avg (p := p) (g := g) (show k < n by lia)
    rw [ih (by lia)] at h1
    have h2 := mul_nonneg (sub_nonneg.2 hp'.le) (h k (by lia))
    have h3 := avg_nonneg hp h ha
    linarith

theorem tr1_eq_zero_of_avg (hp : 1 < p) (h : ∀ a ≤ n, 0 ≤ tr1 p n g a) (h0 : avg p g d = 0)
    (hda : d ≤ a) (ha : a ≤ n) : tr1 p n g a = 0 := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  rcases ha.eq_or_lt with rfl | hlt
  · exact avg_eq_zero_of_le hp h h0 hda le_rfl
  · have h1 := mul_avg (p := p) (g := g) hlt
    rw [avg_eq_zero_of_le hp h h0 hda ha, avg_eq_zero_of_le hp h h0 (hda.trans (Nat.le_succ a)) hlt,
      mul_zero, add_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (by linarith)

/-- After a mean that vanishes, the table vanishes. -/
theorem eq_zero_of_avg (hp : 1 < p) (h : ∀ a ≤ n, 0 ≤ tr1 p n g a) (h0 : avg p g d = 0)
    (hda : d ≤ a) (ha : a < n) : g (a + 1) = 0 := by
  have h1 := tr1_eq_zero_of_avg hp h h0 hda ha.le
  rw [tr1_of_lt ha, avg_eq_zero_of_le hp h h0 hda ha.le, zero_sub, neg_eq_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (by exact_mod_cast (by lia : p ≠ 0)))

theorem avg_pos_of_pos (hp : 1 < p) (h : ∀ a ≤ n, 0 ≤ tr1 p n g a) (hda : d ≤ a) (ha : a ≤ n)
    (hpos : 0 < tr1 p n g a) : 0 < avg p g d :=
  lt_of_le_of_ne (avg_nonneg hp h (hda.trans ha)) fun h0 =>
    hpos.ne' (tr1_eq_zero_of_avg hp h h0.symm hda ha)

theorem avg_mono (hp : 0 < p) (hg : ∀ i, 0 ≤ g i) {d' : ℕ} (h : d ≤ d') :
    avg p g d ≤ avg p g d' := by
  induction d', h using Nat.le_induction with
  | base => exact le_rfl
  | succ d' _ ih =>
    rw [avg_succ]
    have h1 : (p : ℝ) ^ d' ≤ (p : ℝ) ^ (d' + 1) :=
      pow_le_pow_right₀ (by exact_mod_cast hp) (Nat.le_succ d')
    have h2 := mul_nonneg (sub_nonneg.2 h1) (hg (d' + 1))
    linarith

/-- If the transform vanishes from `d` on, so does the mean at `d`. -/
theorem avg_eq_zero_of_tr1 (hp : p ≠ 0) (h : ∀ a ≤ n, d ≤ a → tr1 p n g a = 0) (hd : d ≤ n) :
    avg p g d = 0 := by
  induction hd using Nat.decreasingInduction with
  | self => exact h n le_rfl le_rfl
  | of_succ k hk ih =>
    have h1 := mul_avg (p := p) (g := g) hk
    rw [ih fun a ha hka => h a ha (by lia), h k hk.le le_rfl, mul_zero, add_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hp)

end OneVariable

/-! ### Agreement of two numbers modulo the powers of `p` -/

section Agree

variable {p K : ℕ}

/-- The largest `a ≤ K` such that `x` and `y` agree modulo `p ^ a`. -/
def agree (p K x y : ℕ) : ℕ := Nat.findGreatest (fun a => x ≡ y [MOD p ^ a]) K

theorem agree_le (p K x y : ℕ) : agree p K x y ≤ K := Nat.findGreatest_le K

theorem le_agree_iff {i x y : ℕ} (hi : i ≤ K) : i ≤ agree p K x y ↔ x ≡ y [MOD p ^ i] := by
  refine ⟨fun h => ?_, fun h => Nat.le_findGreatest hi h⟩
  have h0 : x ≡ y [MOD p ^ agree p K x y] :=
    Nat.findGreatest_spec (P := fun a => x ≡ y [MOD p ^ a]) (Nat.zero_le K)
      (by simp [Nat.modEq_one])
  exact h0.of_dvd (pow_dvd_pow p h)

@[simp] theorem agree_self (x : ℕ) : agree p K x x = K :=
  le_antisymm (agree_le _ _ _ _) ((le_agree_iff le_rfl).2 rfl)

theorem agree_eq {a x y : ℕ} (ha : a < K) (h : x ≡ y [MOD p ^ a]) (h' : ¬ x ≡ y [MOD p ^ (a + 1)]) :
    agree p K x y = a := by
  have h1 := (le_agree_iff (p := p) ha.le).2 h
  have h2 := mt (le_agree_iff (p := p) (Nat.succ_le_of_lt ha)).1 h'
  lia

/-- The kernel of order `p ^ i`. -/
noncomputable def ker (p i x y : ℕ) : ℝ := ram p i (agree p i x y)

@[simp] theorem ker_zero (x y : ℕ) : ker p 0 x y = 1 := rfl

theorem ker_succ (p i x y : ℕ) : ker p (i + 1) x y =
    (if x ≡ y [MOD p ^ (i + 1)] then (p : ℝ) ^ (i + 1) else 0) -
      if x ≡ y [MOD p ^ i] then (p : ℝ) ^ i else 0 := by
  rw [ker, ram_succ]
  simp only [le_agree_iff le_rfl, le_agree_iff (Nat.le_succ i)]

theorem ram_agree {i : ℕ} (hi : i ≤ K) (x y : ℕ) : ram p i (agree p K x y) = ker p i x y := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [ker_succ, ram_succ]
    simp only [le_agree_iff hi, le_agree_iff ((Nat.le_succ i).trans hi)]

theorem ker_congr {i x x' y y' : ℕ} (hx : x ≡ x' [MOD p ^ i]) (hy : y ≡ y' [MOD p ^ i]) :
    ker p i x y = ker p i x' y' := by
  cases i with
  | zero => rfl
  | succ i =>
    have hx' := hx.of_dvd (pow_dvd_pow p (Nat.le_succ i))
    have hy' := hy.of_dvd (pow_dvd_pow p (Nat.le_succ i))
    have h1 : x ≡ y [MOD p ^ (i + 1)] ↔ x' ≡ y' [MOD p ^ (i + 1)] :=
      ⟨fun h => (hx.symm.trans h).trans hy, fun h => (hx.trans h).trans hy.symm⟩
    have h2 : x ≡ y [MOD p ^ i] ↔ x' ≡ y' [MOD p ^ i] :=
      ⟨fun h => (hx'.symm.trans h).trans hy', fun h => (hx'.trans h).trans hy'.symm⟩
    simp only [ker_succ, h1, h2]

end Agree

/-! ### Divisors and weights -/

variable {p q K H : ℕ} {S : Finset (ℕ × ℕ)} {f : ℕ → ℕ → ℝ}

/-- "`Φ_{p^i q^j}` divides the mask of `S`". -/
def Div (p q : ℕ) (S : Finset (ℕ × ℕ)) (i j : ℕ) : Prop :=
  ∀ x y, ∑ s ∈ S, ker p i x s.1 * ker q j y s.2 = 0

/-- The transform of a table with two entries. -/
noncomputable def tr (p q K H : ℕ) (f : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  tr1 p K (fun i => tr1 q H (f i) b) a

theorem tr_eq_sum (a b : ℕ) : tr p q K H f a b =
    ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (H + 1), f i j * (ram p i a * ram q j b) := by
  unfold tr tr1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem tr_swap (a b : ℕ) : tr p q K H f a b = tr q p H K (fun j i => f i j) b a := by
  rw [tr_eq_sum, tr_eq_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- The table `f` is a positive-definite weight that tiles with `S`. -/
structure IsWeight (p q K H : ℕ) (S : Finset (ℕ × ℕ)) (f : ℕ → ℕ → ℝ) : Prop where
  zero : f 0 0 = 1
  nonneg : ∀ i j, 0 ≤ f i j
  div : ∀ i ≤ K, ∀ j ≤ H, i + j ≠ 0 → f i j ≠ 0 → Div p q S i j
  tr_nonneg : ∀ a ≤ K, ∀ b ≤ H, 0 ≤ tr p q K H f a b
  tr_card : tr p q K H f K H = S.card

/-- Summing the transform over a set with the divisors that the table asks for. -/
theorem sum_tr (h0 : f 0 0 = 1) {E : Finset (ℕ × ℕ)}
    (hE : ∀ i ≤ K, ∀ j ≤ H, i + j ≠ 0 → f i j ≠ 0 → Div p q E i j) (x y : ℕ) :
    ∑ s ∈ E, tr p q K H f (agree p K x s.1) (agree q H y s.2) = E.card := by
  simp only [tr_eq_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ i ∈ Finset.range (K + 1), ∑ s ∈ E, ∑ j ∈ Finset.range (H + 1),
      f i j * (ram p i (agree p K x s.1) * ram q j (agree q H y s.2)) =
      if i = 0 then (E.card : ℝ) else 0 := by
    intro i hi
    have hi' : i ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [Finset.sum_comm]
    have h2 : ∀ j ∈ Finset.range (H + 1), ∑ s ∈ E,
        f i j * (ram p i (agree p K x s.1) * ram q j (agree q H y s.2)) =
        if j = 0 then (if i = 0 then (E.card : ℝ) else 0) else 0 := by
      intro j hj
      have hj' : j ≤ H := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      simp only [ram_agree hi', ram_agree hj', ← Finset.mul_sum]
      by_cases hij : i + j = 0
      · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 hij
        simp [h0]
      · have h3 : (if j = 0 then (if i = 0 then (E.card : ℝ) else 0) else 0) = 0 := by
          split_ifs <;> first | rfl | lia
        rw [h3]
        by_cases hf : f i j = 0
        · rw [hf, zero_mul]
        · rw [hE i hi' j hj' hij hf x y, mul_zero]
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' _ 0, ite_eq_left (by simp)]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' _ 0, ite_eq_left (by simp)]

namespace IsWeight

/-- The transform vanishes at the difference of two points of `S`. -/
theorem tr_eq_zero (h : IsWeight p q K H S f) {s s' : ℕ × ℕ} (hs : s ∈ S) (hs' : s' ∈ S)
    (hne : s ≠ s') : tr p q K H f (agree p K s.1 s'.1) (agree q H s.2 s'.2) = 0 := by
  have h1 := sum_tr h.zero h.div s.1 s.2
  rw [← Finset.add_sum_erase _ _ hs, agree_self, agree_self, h.tr_card, add_eq_left] at h1
  exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
    h.tr_nonneg _ (agree_le _ _ _ _) _ (agree_le _ _ _ _)).1 h1 s'
      (Finset.mem_erase.2 ⟨hne.symm, hs'⟩)

/-- A set with the divisors that the weight asks for is at least as large as `S`. -/
theorem card_le (h : IsWeight p q K H S f) {E : Finset (ℕ × ℕ)} (hE0 : E.Nonempty)
    (hE : ∀ i ≤ K, ∀ j ≤ H, i + j ≠ 0 → f i j ≠ 0 → Div p q E i j) : S.card ≤ E.card := by
  obtain ⟨e, he⟩ := hE0
  have h1 := sum_tr h.zero hE e.1 e.2
  rw [← Finset.add_sum_erase _ _ he, agree_self, agree_self, h.tr_card] at h1
  have h2 : 0 ≤ ∑ s ∈ E.erase e, tr p q K H f (agree p K e.1 s.1) (agree q H e.2 s.2) :=
    Finset.sum_nonneg fun u _ => h.tr_nonneg _ (agree_le _ _ _ _) _ (agree_le _ _ _ _)
  exact_mod_cast (by linarith : (S.card : ℝ) ≤ E.card)

/-- The means of a row are nonnegative. -/
theorem avg_row_nonneg (h : IsWeight p q K H S f) (hq : 0 < q) (i t : ℕ) : 0 ≤ avg q (f i) t :=
  (h.nonneg i 0).trans (avg_zero.symm.le.trans (avg_mono hq (h.nonneg i) (Nat.zero_le t)))

theorem nonempty (hp : 0 < p) (hq : 0 < q) (h : IsWeight p q K H S f) : S.Nonempty := by
  have h1 : (1 : ℝ) ≤ S.card := by
    rw [← h.tr_card, ← h.zero]
    calc f 0 0 = avg q (f 0) 0 := avg_zero.symm
      _ ≤ avg q (f 0) H := avg_mono hq (h.nonneg 0) (Nat.zero_le H)
      _ = avg p (fun i => avg q (f i) H) 0 :=
        (avg_zero (p := p) (g := fun i => avg q (f i) H)).symm
      _ ≤ avg p (fun i => avg q (f i) H) K := avg_mono hp (fun i => h.avg_row_nonneg hq i H) (Nat.zero_le K)
  exact Finset.card_pos.1 (by exact_mod_cast zero_lt_one.trans_le h1)

end IsWeight

end TilingCanons.TwoPrime
