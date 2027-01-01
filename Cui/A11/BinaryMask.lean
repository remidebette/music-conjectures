module

public import Cui.Triple.ShiftTransfer
public import Cui.Triple.FibreEndpoints

/-!
# Actual complex spectral pairs and binary mother sums

The unit 2^D + M separates the character into its odd and binary factors.
Use the original mask on each mother before changing the character by
this unit. The binary factor becomes a sign only at the true first
difference, where its value on the reflected step has exact order two.
-/

@[expose] public section

namespace A11.Binary

open Finset ZMod AddChar TriplePriority

variable {N D M s i : ℕ} [NeZero N] {B : Finset (ZMod N)}

omit [NeZero N] in
private theorem multiplier (hN : N = 2^D * M) (hm : Odd M) : (2^D + M).Coprime N := by
  have h : (2^D).Coprime M := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h ↦ Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr h))).pow_left _
  rw [hN, Nat.coprime_mul_iff_right, Nat.coprime_self_add_left, Nat.coprime_add_self_left]
  exact ⟨h.symm, h⟩

/-- If the rows have the same binary label, the transformed binary part
is trivial. The row difference may still be nonzero on the odd axes. -/
theorem same_mask (hN : N = 2^D * M) (hm : Odd M) (u : ZMod N)
    (hz : mask B u = 0) (hu : 2^D ∣ u.val) :
    mask B ((↑(2^D : ℕ) : ZMod N) * u) = 0 := by
  have h := mask_eq_zero_of_order B hz (shift_unit_order _ (multiplier hN hm) u)
  rwa [Nat.cast_add, add_mul, (step_mul_eq_zero_iff hN u).mpr hu, add_zero] at h

private theorem reflected_sign (hN : N = 2^D * M) (hi : D = i + (s + 1))
    (u : ZMod N) (hlo : 2^s ∣ u.val) (hhi : ¬2^(s+1) ∣ u.val) :
    stdAddChar ((2^i : ℕ) • ((M : ZMod N) * u)) = -1 := by
  let v := (2^i : ℕ) • ((M : ZMod N) * u)
  have hne : v ≠ 0 := by
    have he : N = 2^(s+1) * (2^i * M) := by rw [hN, hi, pow_add, mul_left_comm, mul_assoc]
    unfold v
    rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, Ne, step_mul_eq_zero_iff he]
    exact hhi
  have hz : (2 : ℕ) • v = 0 := by
    have he : N = 2^s * ((2 * 2^i) * M) := by
      rw [hN, hi, pow_add, pow_succ]
      ring
    unfold v
    rw [smul_smul, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, step_mul_eq_zero_iff he]
    exact hlo
  have hp : stdAddChar v ^ 2 = 1 := by rw [← map_nsmul_eq_pow, hz, map_zero_eq_one]
  exact (sq_eq_one_iff.mp hp).resolve_left fun h ↦
    hne (ZMod.injective_stdAddChar (h.trans (map_zero_eq_one _).symm))

private theorem mother_phase (hN : N = 2^D * M) (hi : D = i + (s + 1))
    (u : ZMod N) (hlo : 2^s ∣ u.val) (hhi : ¬2^(s+1) ∣ u.val)
    (y : ZMod N) {a : ℕ} (ha : y.val % 2^i = a) :
    stdAddChar (y * ((M : ZMod N) * u)) =
      stdAddChar ((a : ZMod N) * ((M : ZMod N) * u)) *
        (1 - 2 * (if digit 2 i y = 1 then (1 : ℂ) else 0)) := by
  have hy : y.val = a + (y.val / 2^i) * 2^i := by
    rw [← ha, mul_comm _ (2^i), Nat.mod_add_div]
  have h := reflected_sign hN hi u hlo hhi
  conv_lhs => rw [← ZMod.natCast_zmod_val y, hy]
  rw [Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc, ← nsmul_eq_mul (2^i : ℕ),
      ← nsmul_eq_mul (y.val / 2^i), map_add_eq_mul, map_nsmul_eq_pow, h, neg_one_pow_eq_pow_mod_two]
  unfold digit
  rcases Nat.mod_two_eq_zero_or_one (y.val / 2^i) with hd | hd
  · simp [hd]
  · rw [hd, pow_one, ite_eq_left rfl, mul_one]
    ring

/-- Exact equality of the odd character sums of the two children of
each binary mother. Only the original mask is assumed to vanish. -/
theorem mother_mask (hN : N = 2^D * M) (hm : Odd M) (hi : D = i + (s + 1))
    (u : ZMod N) (hz : mask B u = 0) (hlo : 2^s ∣ u.val) (hhi : ¬2^(s+1) ∣ u.val)
    {a : ℕ} (ha : a < 2^i) :
    (∑ y ∈ prefixSet B (2^i) a,
      stdAddChar (y * ((↑(2^D : ℕ) : ZMod N) * u)) *
        (1 - 2 * (if digit 2 i y = 1 then (1 : ℂ) else 0))) = 0 := by
  have he : N = 2^i * (2^(s+1) * M) := by rw [hN, hi, pow_add, mul_assoc]
  have h := mask_complementary Nat.prime_two he (fun h ↦ Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr h)) u hz hhi a ha
  have hw := mask_eq_zero_of_order _ h (shift_unit_order _ (multiplier hN hm) u)
  let c := stdAddChar ((a : ZMod N) * ((M : ZMod N) * u))
  have hc : c ≠ 0 := (primitive_value _).ne_zero (addOrderOf_pos _).ne'
  apply mul_right_cancel₀ hc
  rw [zero_mul, Finset.sum_mul]
  refine Eq.trans ?_ hw
  rw [mask]
  refine sum_congr rfl fun y hy ↦ ?_
  rw [Nat.cast_add, add_mul, mul_add, map_add_eq_mul,
    mother_phase hN hi u hlo hhi y (mem_filter.mp hy).2]
  unfold c
  ac_rfl

end A11.Binary
