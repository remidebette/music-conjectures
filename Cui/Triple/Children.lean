module

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Equal child weights from all primitive roots

The field can have positive characteristic. The proof uses orthogonality in
the field itself, so no irreducibility of a reduced cyclotomic polynomial
is needed.
-/

@[expose] public section

namespace TriplePriority.Children

open Finset AddChar

variable {K : Type*} [Field K] {N : ℕ} [NeZero N]

/-- Fourier inversion without denominators. -/
theorem inversion (χ : AddChar (ZMod N) K) (hχ : χ.IsPrimitive)
    (f : ZMod N → K) (x : ZMod N) :
    (∑ k, (∑ t, f t * χ (t * k)) * χ ((-x) * k)) = f x * (N : K) := by
  have hor (t : ZMod N) :
      (∑ k, χ ((t + -x) * k)) = if t = x then (N : K) else 0 := by
    by_cases h : t = x
    · simp [h, ZMod.card]
    rw [ite_eq_right h]
    have hne : t + -x ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr h
    exact sum_eq_zero_of_ne_one (hχ hne)
  simp only [sum_mul, mul_assoc, ← map_add_eq_mul, ← add_mul]
  rw [sum_comm]
  simp only [← mul_sum, hor, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]

/-- Vanishing at every primitive root of prime-power order makes the
coefficient function invariant under a last-digit step. -/
theorem equal_children {ℓ s : ℕ} (hℓ : ℓ.Prime) (hN : N = ℓ^(s+1))
    (hK : (N : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    (f : ZMod N → K)
    (hz : ∀ ξ : K, IsPrimitiveRoot ξ N → ∑ t, f t * ξ ^ t.val = 0)
    (x : ZMod N) : f (x + (↑(ℓ^s : ℕ) : ZMod N)) = f x := by
  let χ : AddChar (ZMod N) K := zmodChar N hζ.pow_eq_one
  have hχ : χ.IsPrimitive := zmodChar_primitive_of_primitive_root N hζ
  apply mul_right_cancel₀ hK
  rw [← inversion χ hχ, ← inversion χ hχ]
  refine sum_congr rfl fun k _ => ?_
  by_cases hd : ℓ ∣ k.val
  · obtain ⟨b, hb⟩ := hd
    have hstep : (↑(ℓ^s : ℕ) : ZMod N) * k = 0 := by
      calc
        _ = (↑(ℓ^s : ℕ) : ZMod N) * ↑k.val := by rw [ZMod.natCast_zmod_val]
        _ = 0 := by
          rw [hb, ← Nat.cast_mul, ← mul_assoc, ← pow_succ, ← hN, Nat.cast_mul,
            ZMod.natCast_self, zero_mul]
    rw [neg_add, add_mul, neg_mul (↑(ℓ^s : ℕ) : ZMod N), hstep, neg_zero, add_zero]
  · have hcop : k.val.Coprime N := by
      have hc := (hℓ.coprime_iff_not_dvd.mpr hd).symm.pow_right (s + 1)
      rw [← hN] at hc
      exact hc
    have hzero := hz (ζ ^ k.val) (hζ.pow_of_coprime k.val hcop)
    have hpow (t : ZMod N) : χ (t * k) = (ζ ^ k.val) ^ t.val := by
      calc
        _ = χ (t.val • k) := by rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
        _ = _ := by rw [map_nsmul_eq_pow]; rfl
    simp only [hpow, hzero, zero_mul]

/-- Invariance under a single step suffices for simultaneous vanishing. -/
theorem vanishing_of_equal_children {ℓ s : ℕ} (hℓ : ℓ.Prime) (hN : N = ℓ^(s+1))
    (f : ZMod N → K) (hf : ∀ x, f (x + (↑(ℓ^s : ℕ) : ZMod N)) = f x)
    (ξ : K) (hξ : IsPrimitiveRoot ξ N) :
    ∑ t, f t * ξ ^ t.val = 0 := by
  have hne : ξ ^ (ℓ^s) ≠ 1 := by
    intro hh
    have hle := Nat.le_of_dvd (pow_pos hℓ.pos s) ((hξ.pow_eq_one_iff_dvd _).mp hh)
    rw [hN] at hle
    exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right hℓ.one_lt (Nat.lt_succ_self s))) hle
  let χ := zmodChar N hξ.pow_eq_one
  have hs := Equiv.sum_comp (Equiv.addRight (↑(ℓ^s : ℕ) : ZMod N)) (fun t => f t * χ t)
  change (∑ t, f (t + ↑(ℓ^s : ℕ)) * χ (t + ↑(ℓ^s : ℕ))) = ∑ t, f t * χ t at hs
  have hstep : χ (↑(ℓ^s : ℕ) : ZMod N) = ξ ^ (ℓ^s) :=
    zmodChar_apply' hξ.pow_eq_one _
  simp only [hf, map_add_eq_mul, hstep, ← mul_assoc, ← sum_mul] at hs
  have hz : (∑ t, f t * χ t) * (ξ ^ (ℓ^s) - 1) = 0 := by
    rw [mul_sub, mul_one, hs, sub_self]
  exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hne)

/-- All children of a single parent agree, for all nonnegative
child indices. -/
theorem siblings {ℓ s : ℕ} (hℓ : ℓ.Prime) (hN : N = ℓ^(s+1))
    (hK : (N : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    (f : ZMod N → K)
    (hz : ∀ ξ : K, IsPrimitiveRoot ξ N → ∑ t, f t * ξ ^ t.val = 0)
    (x : ZMod N) (i j : ℕ) :
    f (x + ↑(i * ℓ^s)) = f (x + ↑(j * ℓ^s)) := by
  have h (k : ℕ) : f (x + ↑(k * ℓ^s)) = f x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, equal_children hℓ hN hK hζ f hz]
      exact ih
  exact (h i).trans (h j).symm

/-- In characteristic two, the corresponding integral counts have equal
parities. The casts are made only after choosing the integer counts. -/
theorem sibling_parity [CharP K 2] {ℓ s : ℕ} (hℓ : ℓ.Prime) (hN : N = ℓ^(s+1))
    (hK : (N : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    (c : ZMod N → ℕ)
    (hz : ∀ ξ : K, IsPrimitiveRoot ξ N → ∑ t, (c t : K) * ξ ^ t.val = 0)
    (x : ZMod N) (i j : ℕ) :
    c (x + ↑(i * ℓ^s)) % 2 = c (x + ↑(j * ℓ^s)) % 2 := by
  let ψ := ZMod.castHom (dvd_refl 2) K
  apply (ZMod.natCast_eq_natCast_iff _ _ 2).mp
  apply ψ.injective
  rw [map_natCast, map_natCast]
  exact siblings hℓ hN hK hζ (fun t => (c t : K)) hz x i j

end TriplePriority.Children
