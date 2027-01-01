module

public import Cui.A11.Prefix

/-!
# First differences and prefix inversion in any admissible field

All primitive substitutions at one axis are independent of the weights
from the other axes. The modulation root is constructed from the ratio
itself, so no choice of a compatible tower of roots is necessary.
-/

@[expose] public section

namespace A11.Prefix
open Finset

variable {K I J : Type*} [Field K] {p r h t n : ℕ} {a : K}

/-- Ratio of two character values on one axis. -/
def ratio (a : K) (x z : ℕ) : K := a ^ x * a⁻¹ ^ z

theorem ratio_pow (a : K) (x z k : ℕ) :
    (ratio a x z) ^ k = ratio (a ^ k) x z := by
  rw [ratio, ratio, mul_pow, pow_right_comm a, pow_right_comm a⁻¹, inv_pow a k]

theorem ratio_eq_one (ha : IsPrimitiveRoot a n) (hn : 0 < n) (x z : ℕ) :
    ratio a x z = 1 ↔ x % n = z % n := by
  rw [ratio, inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ (ha.ne_zero hn.ne')),
    ← pow_mod ha.pow_eq_one x, ← pow_mod ha.pow_eq_one z]
  exact ⟨ha.pow_inj (Nat.mod_lt _ hn) (Nat.mod_lt _ hn), fun e => by rw [e]⟩

/-- Exact order exponent, including all coincident-prefix tests. -/
theorem ratio_order (hp : p.Prime) (ha : IsPrimitiveRoot a (p ^ r)) (x z : ℕ) :
    ∃ d ≤ r, IsPrimitiveRoot (ratio a x z) (p ^ d) ∧
      ∀ i ≤ r, (x % p^i = z % p^i ↔ d ≤ r - i) := by
  have hpow : ratio a x z ^ (p ^ r) = 1 := by
    rw [ratio_pow, ha.pow_eq_one]
    simp [ratio]
  obtain ⟨d, hd, e⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hpow)
  have hprim := IsPrimitiveRoot.iff_orderOf.mpr e
  refine ⟨d, hd, hprim, ?_⟩
  intro i hi
  have hi' := ha.pow (pow_pos hp.pos r) (Nat.pow_sub_mul_pow p hi).symm
  rw [← ratio_eq_one hi' (pow_pos hp.pos i), ← ratio_pow,
    hprim.pow_eq_one_iff_dvd, Nat.pow_dvd_pow_iff_le_right hp.one_lt]

theorem ratio_first (hp : p.Prime) (ha : IsPrimitiveRoot a (p ^ r))
    {x z : ℕ} (hr : h < r) (hlo : x % p^h = z % p^h)
    (hhi : x % p^(h+1) ≠ z % p^(h+1)) :
    IsPrimitiveRoot (ratio a x z) (p ^ (r - h)) := by
  obtain ⟨d, _, hd, ho⟩ := ratio_order hp ha x z
  have h₁ := (ho h hr.le).mp hlo
  have h₂ := (ho (h+1) hr).not.mp hhi
  rwa [← show d = r - h by omega]

/-- Recover an arbitrary ratio of the same order by varying one root alone. -/
theorem ratio_orbit (hp : p.Prime) (ha : IsPrimitiveRoot a (p ^ r))
    {x z d : ℕ} {w : K} (hr : IsPrimitiveRoot (ratio a x z) (p ^ d))
    (hw : IsPrimitiveRoot w (p ^ d)) :
    ∃ u, IsPrimitiveRoot u (p ^ r) ∧ ratio u x z = w := by
  by_cases hd : d = 0
  · subst d
    have e := hr.pow_eq_one.trans hw.pow_eq_one.symm
    exact ⟨a, ha, by simpa using e⟩
  let _ : NeZero (p ^ d) := ⟨(pow_pos hp.pos d).ne'⟩
  obtain ⟨k, _, hk⟩ := hr.eq_pow_of_pow_eq_one hw.pow_eq_one
  have hco := (hr.pow_iff_coprime (pow_pos hp.pos d) k).mp (hk.symm ▸ hw)
  have hdv : p ∣ p ^ d := by
    simpa only [pow_one] using pow_dvd_pow p (show 1 ≤ d by omega)
  exact ⟨a ^ k, ha.pow_of_coprime k ((hco.of_dvd_right hdv).pow_right r),
    (ratio_pow a x z k).symm.trans hk⟩

theorem matrix_pair (X : I → ℕ) (Y : J → ℕ) (a b : K) (x z : I) (y : J) :
    matrix X Y a b x y * matrix Y X a⁻¹ b⁻¹ y z =
      (ratio a (X x) (X z)) ^ Y y * (ratio b (X x) (X z)) ^ Y y := by
  simp only [matrix_apply, wave, ratio, mul_pow, ← pow_mul, Nat.mul_comm (Y y) (X z)]
  exact mul_mul_mul_comm _ _ _ _

theorem geometric_indicator (ha : IsPrimitiveRoot a n) (hn : 0 < n) (x z : ℕ) :
    (∑ k ∈ range n, ratio a x z ^ k) = if x % n = z % n then (n : K) else 0 := by
  by_cases he : x % n = z % n
  · simp [he, (ratio_eq_one ha hn x z).mpr he]
  rw [ite_eq_right he]
  have e := geom_sum_mul (ratio a x z) n
  rw [ratio_pow, ha.pow_eq_one] at e
  have hne := sub_ne_zero.mpr ((ratio_eq_one ha hn x z).not.mpr he)
  exact (mul_eq_zero.mp (by simpa [ratio] using e :
    (∑ k ∈ range n, ratio a x z ^ k) * (ratio a x z - 1) = 0)).resolve_right hne

variable [Fintype J]

/-- If a row difference crosses the h-prefix, every test of depth t with
h+t ≤ r can be imposed on the summation variable. The weight f is arbitrary
and stays fixed as the primitive root u varies. -/
theorem restrict_axis (hp : p.Prime) (hn : (p : K) ≠ 0) (ha : IsPrimitiveRoot a (p ^ r))
    {x z : ℕ} (hx : x % p^h ≠ z % p^h) (ht : h + t ≤ r)
    (Y : J → ℕ) (f : J → K) (v : ℕ)
    (hz : ∀ u, IsPrimitiveRoot u (p ^ r) → (∑ j, ratio u x z ^ Y j * f j) = 0) :
    (∑ j, if Y j % p^t = v % p^t then ratio a x z ^ Y j * f j else 0) = 0 := by
  obtain ⟨d, _, hd, ho⟩ := ratio_order hp ha x z
  have ht' := (ho h (by omega)).not.mp hx
  have htd : t < d := by omega
  let θ := ratio a x z
  let w := θ ^ (p ^ (d - t))
  have hw : IsPrimitiveRoot w (p ^ t) :=
    hd.pow (pow_pos hp.pos _) (Nat.pow_sub_mul_pow p htd.le).symm
  have hshift (k : ℕ) :
      (∑ j, ratio w (Y j) v ^ k * (θ ^ Y j * f j)) = 0 := by
    let e := 1 + p ^ (d - t) * k
    have hdiv : p ∣ p ^ (d - t) := by
      simpa only [pow_one] using pow_dvd_pow p (show 1 ≤ d - t by omega)
    have hcop : e.Coprime p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      exact fun h => hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hdiv k)).mpr h)
    have he : ratio (a ^ e) x z = θ * w ^ k := by
      rw [← ratio_pow]
      change θ ^ (1 + p ^ (d - t) * k) = _
      rw [pow_add, pow_one, pow_mul]
    calc
      _ = (w⁻¹ ^ v) ^ k * ∑ j, ratio (a ^ e) x z ^ Y j * f j := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [he, mul_pow, ratio, mul_pow, pow_right_comm w (Y j)]
        simp only [mul_assoc, mul_comm]
      _ = 0 := by rw [hz _ (ha.pow_of_coprime e (hcop.pow_right r)), mul_zero]
  apply mul_left_cancel₀ (show ((p ^ t : ℕ) : K) ≠ 0 by rw [Nat.cast_pow]; exact pow_ne_zero _ hn)
  rw [mul_zero, Finset.mul_sum]
  have e := sum_eq_zero (s := range (p ^ t)) (fun k _ => hshift k)
  rw [Finset.sum_comm] at e
  simpa only [θ, ← Finset.sum_mul, geometric_indicator hw (pow_pos hp.pos t), ite_mul, zero_mul,
    mul_ite, mul_zero] using e

end A11.Prefix
