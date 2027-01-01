module

public import Cui.Triple.Filter
public import Cui.Triple.OrderShift

/-! Vanishing on complementary prefixes and invariance of the off-block
products at reflected prefixes. The two proofs use the original complex mask. -/

@[expose] public section

namespace TriplePriority
open Finset ZMod AddChar

variable {N p s t M : ℕ} [NeZero N] {B : Finset (ZMod N)}

def prefixSet (B : Finset (ZMod N)) (D a : ℕ) := B.filter fun b ↦ b.val % D = a

theorem mask_complementary (hp : p.Prime) (hN : N = p^t * (p^s*M)) (hM : ¬ p ∣ M)
    (u : ZMod N) (hu : mask B u = 0) (hx : ¬ p^s ∣ u.val)
    (a : ℕ) (ha : a < p^t) : mask (prefixSet B (p^t) a) u = 0 := by
  apply mul_left_cancel₀ (show (↑(p^t) : ℂ) ≠ 0 by exact_mod_cast (pow_pos hp.pos t).ne')
  unfold prefixSet
  rw [residue_mask hN B u a ha, mul_zero]
  apply sum_eq_zero
  intro k _
  rw [mask_eq_zero_of_order B hu (order_shift_complement hp hN hM u k hx), mul_zero]

omit [NeZero N] in
theorem reflected_step_dvd (hN : N = p^(t+1) * (p^s*M)) : p^(s+1) ∣ N := by
  refine ⟨p^t*M, ?_⟩
  rw [hN, pow_succ, pow_succ]
  ring

theorem child_lt {a : ℕ} (ha : a < p^t) (i : Fin p) :
    a + i.val*p^t < p^(t+1) := by
  calc
    _ < p^t + i.val*p^t := Nat.add_lt_add_right ha _
    _ = (i.val+1)*p^t := by rw [Nat.succ_mul, add_comm]
    _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_right _ i.isLt

/-- If a shifted coefficient is nonzero, the shifted frequency has
to be in the deeper prefix. -/
theorem shift_supported (hp : p.Prime) (hN : N = p^(t+1)*(p^s*M)) (hM : ¬ p ∣ M)
    {u : ZMod N} (hu : mask B u = 0) (hx : ¬ p^(s+1) ∣ u.val) (k : ℕ)
    (hn : mask B (u + (↑(k*(p^s*M)) : ZMod N)) ≠ 0) :
    p^(s+1) ∣ (u + (↑(k*(p^s*M)) : ZMod N)).val := by
  by_contra h
  exact hn (mask_eq_zero_of_order B hu (order_shift hp hN hM u k hx h))

theorem two_shifts_cancel (hp : p.Prime) (hN : N = p^(t+1)*(p^s*M)) (hM : ¬ p ∣ M)
    {u v : ZMod N} (he : p^(s+1) ∣ (u+v).val) {k l : ℕ}
    (h1 : p^(s+1) ∣ (u + (↑(k*(p^s*M)) : ZMod N)).val)
    (h2 : p^(s+1) ∣ (v + (↑(l*(p^s*M)) : ZMod N)).val) : p ∣ k+l := by
  let π := ZMod.castHom (reflected_step_dvd hN) (ZMod (p^(s+1)))
  have h (w : ZMod N) (hw : p^(s+1) ∣ w.val) : π w = 0 := by
    rw [← natCast_eq_zero_iff, ← map_natCast π, natCast_zmod_val] at hw
    exact hw
  have z := congrArg₂ (· + ·) (h _ h1) (h _ h2)
  rw [← map_add, add_add_add_comm, map_add, h _ he, zero_add, add_zero,
      ← Nat.cast_add, ← add_mul, map_natCast, natCast_eq_zero_iff, pow_succ,
      mul_left_comm, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos s)] at z
  exact (hp.dvd_mul.mp z).resolve_right hM

theorem child_phase (hN : N = p^(t+1)*(p^s*M)) {k l : ℕ} (hkl : p ∣ k+l)
    (a i : ℕ) :
    stdAddChar (-(↑(a+i*p^t) : ZMod N) * (↑(k*(p^s*M)) : ZMod N)) *
    stdAddChar (-(↑(a+i*p^t) : ZMod N) * (↑(l*(p^s*M)) : ZMod N)) =
    stdAddChar (-(a : ZMod N) * (↑(k*(p^s*M)) : ZMod N)) *
    stdAddChar (-(a : ZMod N) * (↑(l*(p^s*M)) : ZMod N)) := by
  simp only [← map_add_eq_mul, ← mul_add, ← Nat.cast_add, ← add_mul]
  have hz : (↑(i*p^t) : ZMod N) * (↑((k+l)*(p^s*M)) : ZMod N) = 0 := by
    rw [← Nat.cast_mul, natCast_eq_zero_iff]
    obtain ⟨d, hd⟩ := hkl
    refine ⟨i*d, ?_⟩
    rw [hN, pow_succ, hd]
    ring
  rw [Nat.cast_add a, neg_add, add_mul, neg_mul (↑(i*p^t) : ZMod N), hz, neg_zero, add_zero]

/-- Actual products, with no independently assumed phase or rank conditions.
Both differences cross the row cut, and their sum remains within it. -/
theorem mask_reflected_product (hp : p.Prime) (hN : N = p^(t+1)*(p^s*M))
    (hM : ¬ p ∣ M) {u v : ZMod N} (hu : mask B u = 0) (hv : mask B v = 0)
    (hx : ¬ p^(s+1) ∣ u.val) (hy : ¬ p^(s+1) ∣ v.val)
    (he : p^(s+1) ∣ (u+v).val) {a : ℕ} (ha : a < p^t) (i j : Fin p) :
    let C (z : Fin p) := prefixSet B (p^(t+1)) (a+z.val*p^t)
    mask (C i) u * mask (C i) v = mask (C j) u * mask (C j) v := by
  intro C
  have hd : (↑(p^(t+1)) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos (t+1)).ne'
  apply mul_left_cancel₀ (mul_ne_zero hd hd)
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ _ (mask (C j) u)]
  unfold C prefixSet
  rw [residue_mask hN B u _ (child_lt ha i), residue_mask hN B v _ (child_lt ha i),
      residue_mask hN B u _ (child_lt ha j), residue_mask hN B v _ (child_lt ha j)]
  rw [Finset.sum_mul, Finset.sum_mul]
  apply sum_congr rfl
  intro k _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro l _
  by_cases h1 : mask B (u + (↑(k*(p^s*M)) : ZMod N)) = 0
  · simp only [h1, mul_zero, zero_mul]
  by_cases h2 : mask B (v + (↑(l*(p^s*M)) : ZMod N)) = 0
  · simp only [h2, mul_zero]
  have hkl := two_shifts_cancel hp hN hM he (shift_supported hp hN hM hu hx k h1)
    (shift_supported hp hN hM hv hy l h2)
  conv_lhs => rw [mul_mul_mul_comm, child_phase hN hkl a i.val]
  conv_rhs => rw [mul_mul_mul_comm, child_phase hN hkl a j.val]
  
end TriplePriority
