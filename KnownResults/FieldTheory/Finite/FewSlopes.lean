module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Maps of a prime field with few slopes are affine

Let `p` be a prime and `0 < m ≤ (p - 1) / 2`. If a map `f` from `ZMod p` to itself satisfies
`(f x - f y) ^ m = (x - y) ^ m` for all `x` and `y`, then `f x = a * x + b`
(`ZMod.exists_eq_mul_add_of_sub_pow_eq`). The hypothesis holds when all the slopes
`(f x - f y) / (x - y)` lie in one proper subgroup of the units, of order `m`.

The proof writes `f` as a polynomial. Summing over the field the powers of `f` times powers of `x`
gives `0` as long as the degrees stay small, and this bounds the degree of `f` by `1`.

**Sources.** The statement is the prime field case of L. Carlitz, "A theorem on permutations in a
finite field", Proc. Amer. Math. Soc. 11 (1960) 456–459 (for `m = (p - 1) / 2`), and of R. McConnel,
"Pseudo-ordered polynomials over a finite field", Acta Arith. 8 (1963) 127–151. It is the main step
of W. Burnside's theorem on transitive groups of prime degree. The proof by sums of powers is close
to P. Müller, "Permutation groups of prime degree, a quick proof of Burnside's theorem", Arch. Math.
85 (2005) 15–17.
-/

@[expose] public section

open Finset Polynomial

namespace ZMod

variable {p : ℕ} [Fact p.Prime]

/-- A polynomial of degree less than `p - 1` sums to `0` over `ZMod p`. -/
theorem sum_eval_eq_zero {Q : (ZMod p)[X]} (hQ : Q.natDegree < p - 1) :
    ∑ x : ZMod p, Q.eval x = 0 := by
  simp_rw [eval_eq_sum_range]
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  rw [← mul_sum, FiniteField.sum_pow_lt_card_sub_one, mul_zero]
  rw [ZMod.card]
  have := mem_range.mp hi
  omega

/-- A polynomial of degree `p - 1` sums to the opposite of its leading coefficient over `ZMod p`. -/
theorem sum_eval_eq_neg_leadingCoeff {Q : (ZMod p)[X]} (hQ : Q.natDegree = p - 1) :
    ∑ x : ZMod p, Q.eval x = -Q.leadingCoeff := by
  have hp := (Fact.out : p.Prime).two_le
  simp_rw [eval_eq_sum_range]
  rw [sum_comm, sum_range_succ, sum_eq_zero, zero_add, ← mul_sum, hQ]
  · have h : ∑ x : ZMod p, x ^ (p - 1) = -1 := by
      rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)), zero_pow (by omega), zero_add,
        sum_congr rfl fun x hx => ZMod.pow_card_sub_one_eq_one (ne_of_mem_erase hx)]
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_one,
        Nat.cast_sub (by omega), ZMod.natCast_self]
      simp
    rw [h, leadingCoeff, hQ, mul_neg_one]
  · intro i hi
    rw [← mul_sum, FiniteField.sum_pow_lt_card_sub_one, mul_zero]
    rw [ZMod.card]
    have := mem_range.mp hi
    omega

/-- A map of `ZMod p` whose slopes have `m`-th power `1`, with `0 < m ≤ (p - 1) / 2`, is affine. -/
theorem exists_eq_mul_add_of_sub_pow_eq {m : ℕ} (hm : 0 < m) (hmp : 2 * m ≤ p - 1)
    {f : ZMod p → ZMod p} (hf : ∀ x y, (f x - f y) ^ m = (x - y) ^ m) :
    ∃ a b, ∀ x, f x = a * x + b := by
  have hp := (Fact.out : p.Prime).two_le
  have hinj : Function.Injective f := fun x y hxy => by
    have h := hf x y
    rw [hxy, sub_self, zero_pow hm.ne'] at h
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h.symm)
  have hsurj := Finite.surjective_of_injective hinj
  -- the sums of powers that vanish
  have key : ∀ i ≤ m, ∀ j, m + j < p - 1 → ∑ x, f x ^ i * x ^ j = 0 := by
    intro i hi j hj
    let P : (ZMod p)[X] := ∑ x : ZMod p, C (x ^ j) * (X + C (f x)) ^ m
    have hP : P = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero P neg_injective (fun c => ?_) ?_
      · obtain ⟨y, rfl⟩ := hsurj c
        have h := sum_eval_eq_zero (Q := X ^ j * (X - C y) ^ m) (p := p) (by
          rw [natDegree_mul (by simp) (pow_ne_zero _ (X_sub_C_ne_zero y)), natDegree_X_pow,
            natDegree_pow, natDegree_X_sub_C]
          omega)
        rw [← h, eval_finsetSum]
        refine sum_congr rfl fun x _ => ?_
        simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_sub]
        rw [← hf x y, neg_add_eq_sub]
      · rw [ZMod.card]
        refine (natDegree_sum_le_of_forall_le (n := m) _ _ fun x _ => ?_).trans_lt (by omega)
        refine (natDegree_C_mul_le _ _).trans ?_
        rw [natDegree_pow, natDegree_X_add_C, mul_one]
    have h := congrArg (fun Q : (ZMod p)[X] => Q.coeff (m - i)) hP
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow, coeff_zero] at h
    have hc : ((m.choose (m - i) : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h1
      have h2 : p ∣ m.factorial := by
        rw [← Nat.choose_mul_factorial_mul_factorial (Nat.sub_le m i), mul_assoc]
        exact h1.mul_right _
      have := (Nat.Prime.dvd_factorial Fact.out).mp h2
      omega
    refine (mul_eq_zero.mp ?_).resolve_right hc
    rw [← h, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [Nat.sub_sub_self hi]
    ring
  -- the polynomial of `f`
  let F : (ZMod p)[X] := Lagrange.interpolate univ id f
  have hF : ∀ x, F.eval x = f x := fun x =>
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (mem_univ x)
  have hd : F.natDegree ≤ p - 1 := by
    have h := Lagrange.degree_interpolate_lt (s := univ) (v := id) f (Set.injOn_id _)
    rw [card_univ, ZMod.card] at h
    rcases eq_or_ne F 0 with hF0 | hF0
    · simp [hF0]
    · have := (natDegree_lt_iff_degree_lt hF0).mpr h
      omega
  by_cases h1 : F.natDegree ≤ 1
  · obtain ⟨a, b, hab⟩ := exists_eq_X_add_C_of_natDegree_le_one h1
    exact ⟨a, b, fun x => by rw [← hF, hab]; simp⟩
  push Not at h1
  exfalso
  set d := F.natDegree with hdef
  have hF0 : F ≠ 0 := by
    rintro h
    simp [hdef, h] at h1
  -- the first power of `f` whose degree exceeds `m`
  let i := m / d + 1
  have hdiv := Nat.div_add_mod m d
  have hmod := Nat.mod_lt m (show 0 < d by omega)
  have hdi : d * i = d * (m / d) + d := by ring
  have hi : i ≤ m := by
    rcases Nat.lt_or_ge m d with h | h
    · have : m / d = 0 := Nat.div_eq_of_lt h
      omega
    · have : 2 * (m / d) ≤ d * (m / d) := Nat.mul_le_mul_right _ h1
      omega
  have hdi1 : m < d * i := by omega
  have hdi2 : d * i ≤ p - 1 := by
    rcases Nat.lt_or_ge m d with h | h
    · have : m / d = 0 := Nat.div_eq_of_lt h
      rw [hdi, this]
      omega
    · omega
  have h3 := sum_eval_eq_neg_leadingCoeff (Q := F ^ i * X ^ (p - 1 - d * i)) (by
    rw [natDegree_mul (pow_ne_zero _ hF0) (by simp), natDegree_pow, natDegree_X_pow, mul_comm i,
      ← hdef]
    omega)
  simp only [eval_mul, eval_pow, hF, eval_X] at h3
  rw [key i hi _ (by omega), leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_X_pow, mul_one] at h3
  exact pow_ne_zero i (leadingCoeff_ne_zero.mpr hF0) (neg_eq_zero.mp h3.symm)

end ZMod
