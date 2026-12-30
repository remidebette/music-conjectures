module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPairTree

/-!
# Forms on the classes of a rhythm

Let `A` be a rhythm on `n` pulses and let `w` give an integer weight to each pulse. For a divisor `q` of
`n`, the sum over the frequencies `ξ` of order `q` of `|∑ w(a) χ(a ξ)|²` is a combination of the numbers
of pairs of `A`, sorted by the order of their difference and by their weights: `classForm A q w w`.

* `TilingCanons.classForm_self_nonneg`: it is not negative.
* `TilingCanons.classForm_eq_zero`: if it is zero for `w`, then `classForm A q w w' = 0` for all `w'`.
* `TilingCanons.classForm_sum_eq_zero`: the same when a sum of such forms is zero.

With `w` constant on the classes modulo `9` of `ℤ/720`, this gives more inequalities than the power sums
of `A` alone (`TilingCanons.power`, the case `w = 1`: `TilingCanons.classForm_one`).
-/

@[expose] public section

namespace TilingCanons

open ZMod

variable {n : ℕ} [NeZero n]

/-- The sum over `ξ` of order `q` of the products of the two weighted sums over `A`, written with the
Ramanujan sums of the differences. -/
def classForm (A : Finset (ZMod n)) (q : ℕ) (w w' : ZMod n → ℤ) : ℤ :=
  ∑ a ∈ A, ∑ a' ∈ A, w a * w' a' * ramanujanSum q (Nat.gcd (a - a').val n)

/-- The frequencies of order `q`. -/
def freq (n q : ℕ) [NeZero n] : Finset (ZMod n) := {ξ | n / Nat.gcd ξ.val n = q}

/-- The weighted sum over `A` at the frequency `ξ`. -/
noncomputable def weighted (A : Finset (ZMod n)) (w : ZMod n → ℤ) (ξ : ZMod n) : ℂ :=
  ∑ a ∈ A, (w a : ℂ) * stdAddChar (a * ξ)

theorem sum_pairsGcd (A : Finset (ZMod n)) (f : ℕ → ℝ) :
    ∑ g ∈ n.divisors, f g * pairsGcd A g = ∑ x ∈ A ×ˢ A, f (Nat.gcd (x.1 - x.2).val n) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := A ×ˢ A) (t := n.divisors)
    (g := fun x => Nat.gcd (x.1 - x.2).val n)
    fun x _ => Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, NeZero.ne n⟩]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const,
    nsmul_eq_mul, mul_comm]
  rfl

/-- **The Ramanujan sum** is the sum of `χ(x ξ)` over the frequencies `ξ` of order `q`. -/
theorem sum_freq_re {q : ℕ} (hq : q ∣ n) (x : ZMod n) :
    ∑ ξ ∈ freq n q, (stdAddChar (x * ξ) : ℂ).re = ramanujanSum q (Nat.gcd x.val n) := by
  classical
  have h0 : ((freq n q).card : ℝ) = ramanujanSum q n := by
    have h := power_eq_sum ({0} : Finset (ZMod n)) hq
    rw [sum_pairsGcd] at h
    simpa [power, freq] using h
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using h0
  have h := power_eq_sum ({0, x} : Finset (ZMod n)) hq
  rw [sum_pairsGcd, Finset.sum_product, Finset.sum_pair hx.symm, Finset.sum_pair hx.symm,
    Finset.sum_pair hx.symm] at h
  have hg : Nat.gcd (0 - x).val n = Nat.gcd x.val n := by
    rw [zero_sub, ZMod.neg_val, ite_eq_right hx]
    rw [Nat.gcd_comm, Nat.gcd_self_sub_right x.val_lt.le, Nat.gcd_comm]
  have h2 : power ({0, x} : Finset (ZMod n)) q =
      2 * (freq n q).card + 2 * ∑ ξ ∈ freq n q, (stdAddChar (x * ξ) : ℂ).re := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.sum_pair hx.symm, AddChar.map_neg_eq_conj, AddChar.map_neg_eq_conj, ← map_add,
      Complex.normSq_conj, zero_mul, AddChar.map_zero_eq_one, Complex.normSq_add]
    have h3 : Complex.normSq (stdAddChar (x * ξ) : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, AddChar.norm_apply, one_pow]
    simp [h3]
    ring
  rw [h2, h0, hg] at h
  simp only [sub_self, sub_zero, ZMod.val_zero, Nat.gcd_zero_left] at h
  linarith

theorem classForm_eq_sum {A : Finset (ZMod n)} {q : ℕ} (hq : q ∣ n) (w w' : ZMod n → ℤ) :
    (classForm A q w w' : ℝ) =
      ∑ ξ ∈ freq n q, (weighted A w ξ * starRingEnd ℂ (weighted A w' ξ)).re := by
  have h1 : ∀ ξ, (weighted A w ξ * starRingEnd ℂ (weighted A w' ξ)).re =
      ∑ a ∈ A, ∑ a' ∈ A, (w a * w' a' : ℝ) * (stdAddChar ((a - a') * ξ) : ℂ).re := fun ξ => by
    rw [weighted, weighted, map_sum, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [map_mul (starRingEnd ℂ), ← AddChar.map_neg_eq_conj, sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul,
      map_intCast]
    rw [show (w a : ℂ) * stdAddChar (a * ξ) * ((w' a' : ℂ) * stdAddChar (-(a' * ξ))) =
      ((w a * w' a' : ℝ) : ℂ) * (stdAddChar (a * ξ) * stdAddChar (-(a' * ξ))) by push_cast; ring,
      Complex.re_ofReal_mul]
  rw [Finset.sum_congr rfl fun ξ _ => h1 ξ, Finset.sum_comm, classForm]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [← Finset.mul_sum, sum_freq_re hq]

theorem re_mul_conj_self (z : ℂ) : (z * starRingEnd ℂ z).re = Complex.normSq z := by
  rw [Complex.mul_conj, Complex.ofReal_re]

/-- **A square is not negative.** -/
theorem classForm_self_nonneg {q : ℕ} (hq : q ∣ n) (A : Finset (ZMod n)) (w : ZMod n → ℤ) :
    0 ≤ classForm A q w w := by
  have h := classForm_eq_sum (A := A) hq w w
  have h1 : (0 : ℝ) ≤ classForm A q w w := by
    rw [h]
    exact Finset.sum_nonneg fun ξ _ => by rw [re_mul_conj_self]; exact Complex.normSq_nonneg _
  exact_mod_cast h1

/-- **A square that is zero** makes the weighted sums zero. -/
theorem weighted_eq_zero {A : Finset (ZMod n)} {q : ℕ} (hq : q ∣ n) {w : ZMod n → ℤ}
    (h : classForm A q w w = 0) {ξ : ZMod n} (hξ : ξ ∈ freq n q) : weighted A w ξ = 0 := by
  have h1 := classForm_eq_sum (A := A) hq w w
  rw [h, Int.cast_zero, eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun ξ _ => by
    rw [re_mul_conj_self]; exact Complex.normSq_nonneg _] at h1
  have h3 := h1 ξ hξ
  rwa [re_mul_conj_self, Complex.normSq_eq_zero] at h3

/-- **A square that is zero** makes all the products zero. -/
theorem classForm_eq_zero {A : Finset (ZMod n)} {q : ℕ} (hq : q ∣ n) {w : ZMod n → ℤ}
    (h : classForm A q w w = 0) (w' : ZMod n → ℤ) : classForm A q w w' = 0 := by
  have h2 : (classForm A q w w' : ℝ) = 0 := by
    rw [classForm_eq_sum hq]
    refine Finset.sum_eq_zero fun ξ hξ => ?_
    rw [weighted_eq_zero hq h hξ, zero_mul, Complex.zero_re]
  exact_mod_cast h2

/-- The same when a sum of squares is zero. -/
theorem classForm_sum_eq_zero {A : Finset (ZMod n)} {q : ℕ} (hq : q ∣ n) {l : List (ZMod n → ℤ)}
    (h : (l.map fun w => classForm A q w w).sum = 0) :
    ∀ w ∈ l, ∀ w', classForm A q w w' = 0 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.map_cons, List.sum_cons] at h
    have h1 := classForm_self_nonneg hq A v
    have h2 : 0 ≤ (l.map fun w => classForm A q w w).sum := List.sum_nonneg fun x hx => by
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
      exact classForm_self_nonneg hq A w
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact classForm_eq_zero hq (by lia)
    · exact ih (by lia) w hw

/-- The power sums are the forms of the constant weight. -/
theorem classForm_one {q : ℕ} (hq : q ∣ n) (A : Finset (ZMod n)) :
    (classForm A q (fun _ => 1) (fun _ => 1) : ℝ) = power A q := by
  rw [power_eq_sum A hq, sum_pairsGcd, Finset.sum_product, classForm]
  push_cast
  simp

end TilingCanons
