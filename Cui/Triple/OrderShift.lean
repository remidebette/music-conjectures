module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Orders under a single digit shift

Adding any multiple of a step killed by p^t preserves the additive order
if the two endpoints both have order divisible by p^t.  A digit condition
on the original element suffices away from the distinguished prefix.
-/

@[expose] public section

namespace TriplePriority

private theorem pow_dvd_other_factor {p s t a u : ℕ} (hp : p.Prime)
    (hu : ¬ p^(s+1) ∣ u) (h : p^t * p^s ∣ a * u) : p^t ∣ a := by
  induction t generalizing a with
  | zero => simp
  | succ t ih =>
    have ha : p ∣ a := by
      by_contra hn
      have hd : p^(s+1) ∣ p^(t+1) * p^s := by
        rw [pow_succ p t, pow_succ' p s, mul_assoc]
        exact dvd_mul_left _ _
      exact hu (((hp.coprime_iff_not_dvd.mpr hn).pow_left (s+1)).dvd_of_dvd_mul_left
        (hd.trans h))
    obtain ⟨b,rfl⟩ := ha
    rw [pow_succ', mul_assoc, mul_assoc] at h
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left p (ih (Nat.dvd_of_mul_dvd_mul_left hp.pos h))

/-- The order of a frequency includes the indicated prime power. -/
theorem pow_dvd_order_of_val {N p s t : ℕ} [NeZero N]
    (hp : p.Prime) (hd : p^t * p^s ∣ N) (x : ZMod N) (hx : ¬ p^(s+1) ∣ x.val) :
    p^t ∣ addOrderOf x := by
  apply pow_dvd_other_factor hp hx
  apply hd.trans
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
  exact addOrderOf_nsmul_eq_zero x

/-- Both endpoints miss the same level of divisibility. The conventional
coprime-cofactor hypothesis is redundant in this implication. -/
theorem order_shift {N p s t M : ℕ} [NeZero N] (hp : p.Prime)
    (hN : N = p^t * (p^s * M)) (_hM : ¬ p ∣ M) (x : ZMod N) (k : ℕ)
    (hx : ¬ p^(s+1) ∣ x.val)
    (hy : ¬ p^(s+1) ∣ (x + (↑(k*(p^s*M)) : ZMod N)).val) :
    addOrderOf (x + (↑(k*(p^s*M)) : ZMod N)) = addOrderOf x := by
  let z : ZMod N := ↑(k * (p^s*M))
  have hd : p^t * p^s ∣ N := ⟨M, hN.trans (mul_assoc ..).symm⟩
  have hz : p^t • z = 0 := by
    change p^t • (↑(k * (p^s*M)) : ZMod N) = 0
    rw [nsmul_eq_mul, ← Nat.cast_mul, mul_left_comm, ← hN, Nat.cast_mul,
      ZMod.natCast_self, mul_zero]
  have kill (a : ℕ) (ha : p^t ∣ a) : a • z = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz).trans ha)
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    change addOrderOf x • (x + z) = 0
    rw [smul_add, addOrderOf_nsmul_eq_zero, kill _ (pow_dvd_order_of_val hp hd x hx), add_zero]
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    have he := addOrderOf_nsmul_eq_zero (x + z)
    rw [smul_add, kill _ (pow_dvd_order_of_val hp hd (x + z) hy), add_zero] at he
    exact he

/-- Outside the zero prefix the shifted point automatically stays outside. -/
theorem order_shift_complement {N p s t M : ℕ} [NeZero N] (hp : p.Prime)
    (hN : N = p^t * (p^s * M)) (hM : ¬ p ∣ M) (x : ZMod N) (k : ℕ)
    (hx : ¬ p^s ∣ x.val) :
    addOrderOf (x + (↑(k*(p^s*M)) : ZMod N)) = addOrderOf x := by
  have hlow : p^s ∣ p^(s+1) := by rw [pow_succ]; exact dvd_mul_right _ _
  apply order_shift hp hN hM x k (fun h => hx (hlow.trans h))
  intro hy
  have hd : p^s ∣ N := hN.symm ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  let π := ZMod.castHom hd (ZMod (p^s))
  have hz : (↑(k * (p^s * M)) : ZMod (p^s)) = 0 :=
    (ZMod.natCast_eq_zero_iff ..).mpr (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have he := (ZMod.natCast_eq_zero_iff ..).mpr (hlow.trans hy)
  rw [← map_natCast π, ZMod.natCast_zmod_val, map_add, map_natCast, hz, add_zero] at he
  apply hx
  rw [← ZMod.natCast_eq_zero_iff, ← map_natCast π, ZMod.natCast_zmod_val]
  exact he

end TriplePriority
