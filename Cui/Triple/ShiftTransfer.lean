module

public import Cui.Triple.PrefixPhase

/-!
# Prefix cancellation and quotient frequencies

The argument is over the complex numbers. A unit shift keeps the order
of the original frequency, and the extra character is constant on each
prefix. This also covers a trivial deleted factor.
-/

@[expose] public section

namespace TriplePriority

open Finset ZMod AddChar

variable {N M p d : ℕ} [NeZero N]

omit [NeZero N] in
/-- Multiplication by a unit preserves the order of every frequency. -/
theorem shift_unit_order (k : ℕ) (hk : k.Coprime N) (u : ZMod N) :
    addOrderOf ((k : ZMod N) * u) = addOrderOf u := by
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    have he := addOrderOf_nsmul_eq_zero u
    rw [nsmul_eq_mul] at he
    rw [nsmul_eq_mul, mul_left_comm, he, mul_zero]
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    apply ((ZMod.isUnit_iff_coprime k N).mpr hk).mul_right_inj.mp
    rw [mul_zero, nsmul_eq_mul, mul_left_comm, ← nsmul_eq_mul, addOrderOf_nsmul_eq_zero]

/-- A vanishing character sum on one prefix remains zero after a
frequency shift killed by the prefix modulus. -/
theorem prefix_unshift (A : Finset (ZMod N)) (D a : ℕ) (v w : ZMod N)
    (hw : (D : ZMod N) * w = 0) (hz : mask (prefixSet A D a) (v+w) = 0) :
    mask (prefixSet A D a) v = 0 := by
  have he : mask (prefixSet A D a) (v+w) =
      mask (prefixSet A D a) v * stdAddChar ((a : ZMod N) * w) := by
    unfold mask
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro x hx
    have hmod := (mem_filter.mp hx).2
    have hv : x.val = a + D * (x.val / D) := by
      rw [← hmod, Nat.mod_add_div]
    have hphase : x * w = (a : ZMod N) * w := by
      conv_lhs => lhs; rw [← ZMod.natCast_zmod_val x, hv]
      rw [Nat.cast_add, Nat.cast_mul, add_mul, mul_comm (D : ZMod N), mul_assoc,
        hw, mul_zero, add_zero]
    rw [mul_add, hphase, map_add_eq_mul]
  rw [he] at hz
  exact (mul_eq_zero.mp hz).resolve_right ((primitive_value _).ne_zero (addOrderOf_pos _).ne')

theorem quotient_mask_of_prefix (hp : p.Prime) (hN : N = p^d*M) (hM : ¬ p ∣ M)
    (A : Finset (ZMod N)) (u : ZMod N) (t : ℕ) (_ht : t ≤ d)
    (hu : p^d ∣ p^t*u.val)
    (hz : ∀ a, a < p^t → mask (prefixSet A (p^t) a) u = 0) :
    mask A ((↑(p^d) : ZMod N)*u) = 0 := by
  have hcop : (p^d).Coprime M := (hp.coprime_iff_not_dvd.mpr hM).pow_left d
  have hunit : (p^d+M).Coprime N := by
    rw [hN, Nat.coprime_mul_iff_right, Nat.coprime_self_add_left, Nat.coprime_add_self_left]
    exact ⟨hcop.symm,hcop⟩
  have hk : (↑(p^t) : ZMod N) * ((M : ZMod N) * u) = 0 := by
    rw [mul_left_comm]
    conv_lhs => rhs; rhs; rw [← ZMod.natCast_zmod_val u]
    rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact (hN.trans (mul_comm ..)).dvd.trans (Nat.mul_dvd_mul_left M hu)
  have hz' (a : ℕ) (ha : a < p^t) :
      mask (prefixSet A (p^t) a) ((↑(p^d) : ZMod N) * u) = 0 := by
    have h := mask_eq_zero_of_order _ (hz a ha) (shift_unit_order _ hunit u)
    rw [Nat.cast_add, add_mul] at h
    exact prefix_unshift _ _ _ _ _ hk h
  have hmem : ∀ x ∈ A, x.val % p^t ∈ range (p^t) :=
    fun x _ => mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos t))
  unfold mask
  rw [← sum_fiberwise_of_maps_to (g := fun x : ZMod N => x.val % p^t) hmem]
  exact sum_eq_zero (fun a ha => hz' a (mem_range.mp ha))

end TriplePriority
