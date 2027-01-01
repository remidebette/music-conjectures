module

public import Cui.Triple.Counts
public import Mathlib.Tactic.Ring
public import Cui.Triple.Reflected

/-! Residue masks by Fourier averaging on the original cyclic group. -/

@[expose] public section

namespace TriplePriority
open Finset ZMod AddChar Polynomial
variable {N D U : ℕ} [NeZero N]

theorem mask_eq_zero_of_order (B : Finset (ZMod N)) {u v : ZMod N}
    (hu : mask B u = 0) (he : addOrderOf v = addOrderOf u) : mask B v = 0 := by
  have hr : (cyclotomic (addOrderOf u) ℂ).IsRoot (stdAddChar v) := by
    rw [← he]
    exact (primitive_value v).isRoot_cyclotomic (addOrderOf_pos v)
  have hv := integral_mask_at_root hu hr
  simpa only [mask, intMask, map_sum, map_pow, aeval_X, ← map_nsmul_eq_pow,
    nsmul_eq_mul, ZMod.natCast_zmod_val] using hv

theorem residue_dvd_iff (hd : D ∣ N) (x y : ZMod N) :
    D ∣ (x-y).val ↔ x.val % D = y.val % D := by
  let π := ZMod.castHom hd (ZMod D)
  have h (z : ZMod N) : (↑z.val : ZMod D) = π z := by
    rw [← map_natCast π, natCast_zmod_val]
  rw [← natCast_eq_zero_iff, h, map_sub, sub_eq_zero, ← h, ← h]
  exact ZMod.natCast_eq_natCast_iff _ _ _

theorem step_mul_eq_zero_iff (hN : N = D * U) (x : ZMod N) :
    (U : ZMod N) * x = 0 ↔ D ∣ x.val := by
  have hd := (dvd_mul_right D U).trans hN.symm.dvd
  have hz := step_zero hd x.val
  have he : N / D = U := by
    have hD : D ≠ 0 := fun h ↦ NeZero.ne N (by rw [hN, h, zero_mul])
    rw [hN, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hD)]
  rwa [he, ZMod.natCast_zmod_val] at hz

theorem shift_orthogonality (hN : N = D * U) (x : ZMod N) (a : ℕ) (ha : a < D) :
    (∑ k ∈ range D, stdAddChar ((x - (a : ZMod N)) * (↑(k*U) : ZMod N))) =
      if x.val % D = a then (D : ℂ) else 0 := by
  let z := (U : ZMod N) * (x - ↑a)
  have hd := (dvd_mul_right D U).trans hN.symm.dvd
  have he : z = 0 ↔ x.val % D = a := by
    have haN : a < N := ha.trans_le (Nat.le_of_dvd (NeZero.pos N) hd)
    unfold z
    rw [step_mul_eq_zero_iff hN, residue_dvd_iff hd,
      ZMod.val_cast_of_lt haN, Nat.mod_eq_of_lt ha]
  have hk (k : ℕ) : (x - (a : ZMod N)) * (↑(k*U) : ZMod N) = k • z := by
    rw [Nat.cast_mul, nsmul_eq_mul]
    unfold z
    ring
  simp only [hk, map_nsmul_eq_pow]
  by_cases hz : z = 0
  · simp [hz, he.mp hz]
  rw [ite_eq_right (he.not.mp hz)]
  have hg := geom_sum_mul (stdAddChar z) D
  have hDz : D • z = 0 := by
    unfold z
    rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, ← hN, natCast_self, zero_mul]
  rw [← map_nsmul_eq_pow, hDz, map_zero_eq_one, sub_self] at hg
  apply (mul_eq_zero.mp hg).resolve_right
  apply sub_ne_zero.mpr
  rw [← (stdAddChar (N := N)).map_zero_eq_one]
  exact fun h ↦ hz (ZMod.injective_stdAddChar h)

/-- An exact character identity, without taking a quotient of the pair. -/
theorem residue_mask (hN : N = D * U) (B : Finset (ZMod N)) (u : ZMod N)
    (a : ℕ) (ha : a < D) :
    (D : ℂ) * mask (B.filter fun b ↦ b.val % D = a) u =
      ∑ k ∈ range D, stdAddChar (-(a : ZMod N) * (↑(k*U) : ZMod N)) *
        mask B (u + (↑(k*U) : ZMod N)) := by
  unfold mask
  simp only [Finset.mul_sum]
  rw [sum_comm (s := range D), Finset.sum_filter]
  apply sum_congr rfl
  intro b _
  have hk (k : ℕ) :
      stdAddChar (-(a : ZMod N) * (↑(k*U) : ZMod N)) * stdAddChar (b * (u + (↑(k*U) : ZMod N))) =
        stdAddChar ((b - (a : ZMod N)) * (↑(k*U) : ZMod N)) * stdAddChar (b*u) := by
    rw [← map_add_eq_mul, ← map_add_eq_mul, mul_add, sub_mul, sub_eq_add_neg, neg_mul]
    congr 1
    ring
  simp only [hk, ← Finset.sum_mul, shift_orthogonality hN b a ha, ite_mul, zero_mul]

end TriplePriority
