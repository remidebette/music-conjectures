module

public import Cui.Triple.NoMix
public import Cui.Triple.DetFactor
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Determinant budget

Local factors act on the left in list order. The two rectangular endpoint
matrices may have different row and column index types. Only their square
row Gram matrices enter the determinant calculation.
-/

@[expose] public section

namespace TriplePriority

open Matrix Finset

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    {m p a : ℕ}

/-- The row Gram determinant of an integral matrix is an algebraic integer. -/
theorem integral_gram_det (L : Matrix A B ℂ)
    (hint : ∀ x y, IsIntegral ℤ (L x y)) : IsIntegral ℤ (L * Lᴴ).det := by
  apply IsIntegral.det
  intro i j
  rw [Matrix.mul_apply]
  apply IsIntegral.sum
  intro k _
  rw [conjTranspose_apply]
  exact (hint i k).mul ((hint j k).map (starRingEnd ℂ).toIntAlgHom)

/-- Multiplicativity requires no determinant for the rectangular L. -/
theorem gram_det_step (G : Matrix A A ℂ) (L : Matrix A B ℂ) :
    (G * L * (G * L)ᴴ).det = (G * Gᴴ).det * (L * Lᴴ).det := by
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc G L Lᴴ,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
  ac_rfl

theorem gram_det_list (G : Fin a → Matrix A A ℂ) (L : Matrix A B ℂ) :
    ((List.ofFn G).prod * L * ((List.ofFn G).prod * L)ᴴ).det =
      (∏ i, (G i * (G i)ᴴ).det) * (L * Lᴴ).det := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_assoc (G 0), gram_det_step, ih,
      Fin.prod_univ_succ, mul_assoc]

/-- Cancel the prime-free numerator, then bound the remaining valuation
without assigning any valuation to a complex number. -/
theorem self_power_budget (hp : p.Prime) (_hm : 0 < m) (hpm : ¬p^2 ∣ m)
    {d v : ℕ} (hv : ¬ p ∣ v) (hd : p^d ∣ v * m^m) : d ≤ m := by
  have hd' : p^d ∣ m^m :=
    ((hp.coprime_iff_not_dvd.mpr hv).pow_left d).dvd_of_dvd_mul_left hd
  by_contra! h
  have hd'' := (pow_dvd_pow p (show m+1 ≤ d from h)).trans hd'
  obtain ⟨k,hk⟩ := hp.dvd_of_dvd_pow
    ((dvd_pow_self p (Nat.succ_ne_zero m)).trans hd'')
  have hmk : m^m = p^m * k^m := by
    calc
      m^m = (p*k)^m := congrArg (fun t : ℕ => t^m) hk
      _ = _ := mul_pow ..
  rw [hmk, pow_succ] at hd''
  have hdv := hp.dvd_of_dvd_pow (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hd'')
  exact hpm (by rw [hk, pow_two]; exact Nat.mul_dvd_mul_left _ hdv)

/-- An integral Gram determinant bounds the total number of p-denominators.
No primality restriction on other factors of m is needed. -/
theorem det_budget (hp : p.Prime) (_ho : 2 < p) (hm : 0 < m) (hpm : ¬ p^2 ∣ m)
    (hA : Fintype.card A = m) (L L' : Matrix A B ℂ)
    (hL : L * Lᴴ = (m : ℂ) • 1) (hint : ∀ x y, IsIntegral ℤ (L' x y))
    (G : Fin a → Matrix A A ℂ) (he : L' = (List.ofFn G).prod * L)
    (D : Fin a → ℕ)
    (hd : ∀ i, ∃ u : ℕ, ¬p ∣ u ∧ (p:ℂ)^(D i) * (G i * (G i)ᴴ).det = u) :
    ∑ i, D i ≤ m := by
  choose u hu hu' using hd
  let v := ∏ i, u i
  have hv : ¬ p ∣ v := by
    intro h
    obtain ⟨i,_,hi⟩ := (hp.prime.dvd_finsetProd_iff u).mp h
    exact hu i hi
  let d := ∑ i, D i
  have hprod : (p:ℂ)^d * (∏ i, (G i * (G i)ᴴ).det) = (v:ℂ) := by
    unfold d v
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, Nat.cast_prod]
    exact prod_congr rfl (fun i _ => hu' i)
  have hdet : ((p^d : ℕ) : ℂ) * (L' * L'ᴴ).det = ((v * m^m : ℕ) : ℂ) := by
    rw [Nat.cast_pow, he, gram_det_list, hL, Matrix.det_smul, hA, Matrix.det_one,
      mul_one, ← mul_assoc, hprod, Nat.cast_mul, Nat.cast_pow]
  have hpos : 0 < p^d := pow_pos hp.pos _
  have hn : ((p^d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hquot : ((v * m^m : ℕ) : ℂ) / ((p^d : ℕ) : ℂ) = (L' * L'ᴴ).det := by
    rw [← hdet, mul_div_cancel_left₀ _ hn]
  have hi : IsIntegral ℤ (((v * m^m : ℕ) : ℂ) / ((p^d : ℕ) : ℂ)) := by
    rw [hquot]
    exact integral_gram_det L' hint
  exact self_power_budget hp hm hpm hv (dvd_of_integral_quotient hpos hi)

/-- The polynomial test on each Hermitian Gram factor supplies exactly
the rank deficit used in the budget. -/
theorem det_rank_budget (hp : p.Prime) (ho : 2 < p) (hm : 0 < m) (hpm : ¬ p^2 ∣ m)
    (hA : Fintype.card A = m) (L L' : Matrix A B ℂ)
    (hL : L * Lᴴ = (m : ℂ) • 1) (hint : ∀ x y, IsIntegral ℤ (L' x y))
    (G : Fin a → Matrix A A ℂ) (he : L' = (List.ofFn G).prod * L)
    (hpoly : ∀ i, let T := G i * (G i)ᴴ
      (T-1) * ((p:ℂ) • T - (4:ℂ) • 1) * ((p:ℂ) • T - (((p:ℂ)-2)^2) • 1) = 0) :
    ∑ i, (G i * (G i)ᴴ - 1).rank ≤ m := by
  refine det_budget hp ho hm hpm hA L L' hL hint G he _ ?_
  intro i
  exact det_factor hp ho _ (Matrix.isHermitian_mul_conjTranspose_self (G i)) (hpoly i)

end TriplePriority
