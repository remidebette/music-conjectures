module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralUnusedPrimePower
public import Mathlib.Algebra.Order.Chebyshev
public import PaperLib.Analysis.Fourier.CyclicPlancherel

/-!
# Matching the levels of a spectral pair: the tools

Tools for Uyar's matching of the two lists of levels:

* the norm bound on a part of the Fourier matrix of `ℤ/b`, with rows and columns repeated: for
  `M_A` and `M_B` bounds on how often a value repeats among the rows and the columns,
  `∑_a |∑_β χ(x_a y_β) u_β|² ≤ b M_A M_B ∑_β |u_β|²` (`sum_norm_sq_le`);
* the weighted child test at every level: for two rows whose difference has order `p ^ j`, the
  sums over the classes of columns modulo `p ^ j` are equal within a class modulo `p ^ (j - 1)`
  (`mul_Qj_eq`), and the sum with the phase over a class modulo `p ^ (j - 1)` vanishes
  (`sum_phase_eq_zero`).

**Source.** A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*,
preprint, doi:10.5281/zenodo.25109611, proof of Lemma 3 p. 5 (the full Fourier matrix on `C_b`
has squared norm `b`, and a selection with repetitions has squared norm its largest
multiplicity); the weighted child test, §2.1 p. 3. Here they are written with sums. Parseval's
identity on `ℤ/b` is `ZMod.sum_norm_dft_sq_eq` of PaperLib
(`PaperLib/Analysis/Fourier/CyclicPlancherel.lean`, commit c7d2ccac; AI-written, agent-reviewed),
and the child test is `mul_sum_filter_eq_of_twist` of `SpectralUnusedPrimePower.lean`.
-/

@[expose] public section

namespace TilingCanons

open ZMod

namespace LevelMatching

variable {ι κ : Type*} {b : ℕ} [NeZero b]

/-- **Parseval** on `ℤ/b`, from PaperLib. -/
theorem sum_norm_sq_fourier (U : ZMod b → ℂ) :
    ∑ t : ZMod b, ‖∑ s : ZMod b, stdAddChar (t * s) * U s‖ ^ 2 = b * ∑ s : ZMod b, ‖U s‖ ^ 2 := by
  rw [← sum_norm_dft_sq_eq, ← Equiv.sum_comp (Equiv.neg (ZMod b))]
  simp [dft_apply, mul_comm]

/-- **The Fourier bound.** A part of the Fourier matrix of `ℤ/b`, with rows repeated at most
`M_A` times and columns at most `M_B` times, has squared norm at most `b M_A M_B`. -/
theorem sum_norm_sq_le (A : Finset ι) (Bs : Finset κ) (x : ι → ZMod b) (y : κ → ZMod b)
    {MA MB : ℕ} (hA : ∀ t, (A.filter fun a => x a = t).card ≤ MA)
    (hB : ∀ s, (Bs.filter fun β => y β = s).card ≤ MB) (u : κ → ℂ) :
    ∑ a ∈ A, ‖∑ β ∈ Bs, stdAddChar (x a * y β) * u β‖ ^ 2 ≤
      b * MA * MB * ∑ β ∈ Bs, ‖u β‖ ^ 2 := by
  classical
  set U : ZMod b → ℂ := fun s => ∑ β ∈ Bs.filter (fun β => y β = s), u β
  set F : ZMod b → ℂ := fun t => ∑ s : ZMod b, stdAddChar (t * s) * U s
  have h1 : ∀ a, ∑ β ∈ Bs, stdAddChar (x a * y β) * u β = F (x a) := by
    intro a
    rw [← Finset.sum_fiberwise Bs y]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun β hβ => by rw [(Finset.mem_filter.1 hβ).2]
  have h2 : ∑ a ∈ A, ‖F (x a)‖ ^ 2 ≤ MA * ∑ t : ZMod b, ‖F t‖ ^ 2 := by
    rw [← Finset.sum_fiberwise A x, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2], Finset.sum_const,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA t) (sq_nonneg _)
  have h3 : ∀ s, ‖U s‖ ^ 2 ≤ MB * ∑ β ∈ Bs.filter (fun β => y β = s), ‖u β‖ ^ 2 := by
    intro s
    calc ‖U s‖ ^ 2 ≤ (∑ β ∈ Bs.filter (fun β => y β = s), ‖u β‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (Bs.filter (fun β => y β = s)).card *
            ∑ β ∈ Bs.filter (fun β => y β = s), ‖u β‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ MB * ∑ β ∈ Bs.filter (fun β => y β = s), ‖u β‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hB s)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc ∑ a ∈ A, ‖∑ β ∈ Bs, stdAddChar (x a * y β) * u β‖ ^ 2
      = ∑ a ∈ A, ‖F (x a)‖ ^ 2 := Finset.sum_congr rfl fun a _ => by rw [h1]
    _ ≤ MA * ∑ t : ZMod b, ‖F t‖ ^ 2 := h2
    _ = MA * (b * ∑ s : ZMod b, ‖U s‖ ^ 2) := by rw [sum_norm_sq_fourier]
    _ ≤ MA * (b * ∑ s : ZMod b, MB * ∑ β ∈ Bs.filter (fun β => y β = s), ‖u β‖ ^ 2) := by
        gcongr with s
        exact h3 s
    _ = b * MA * MB * ∑ β ∈ Bs, ‖u β‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise Bs y]
        ring

/-! ### The weighted child test at any level -/

section Child

open UnusedPrimePow UnusedPrime

variable {ι κ : Type*} {p b n : ℕ} [hp : Fact p.Prime] [NeZero b] {A : Finset ι}
  {B : Finset κ} {x : ι → ZMod b} {y : κ → ZMod b} {z : ι → ZMod (p ^ (n + 1))}
  {w : κ → ZMod (p ^ (n + 1))}

/-- A difference of exact valuation `n + 1 - j` kills exactly the multiples of `p ^ j`. -/
theorem mul_eq_zero_iff_of_val {j d : ℕ} (hjn : j ≤ n + 1) {δ : ZMod (p ^ (n + 1))}
    (hδ : δ.val = p ^ (n + 1 - j) * d) (hdp : ¬ p ∣ d) (t : ZMod (p ^ (n + 1))) :
    δ * t = 0 ↔ p ^ j ∣ t.val := by
  have hcop : (p ^ j).Coprime d := Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hdp)
  have key : δ * t = ((δ.val * t.val : ℕ) : ZMod (p ^ (n + 1))) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [key, ZMod.natCast_eq_zero_iff, hδ]
  generalize t.val = v
  rw [show p ^ (n + 1) = p ^ (n + 1 - j) * p ^ j by
      rw [← pow_add, Nat.sub_add_cancel hjn], mul_assoc,
    Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos _)]
  exact hcop.dvd_mul_left

theorem natCast_mul_mul_eq_zero_iff_of_val {j d : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n + 1)
    {δ : ZMod (p ^ (n + 1))} (hδ : δ.val = p ^ (n + 1 - j) * d) (hdp : ¬ p ∣ d)
    (t : ZMod (p ^ (n + 1))) : (p : ZMod (p ^ (n + 1))) * (δ * t) = 0 ↔ p ^ (j - 1) ∣ t.val := by
  have hcop : (p ^ (j - 1)).Coprime d :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hdp)
  have key : (p : ZMod (p ^ (n + 1))) * (δ * t) =
      ((p * p ^ (n + 1 - j) * (d * t.val) : ℕ) : ZMod (p ^ (n + 1))) := by
    rw [← ZMod.natCast_zmod_val δ, hδ, ← ZMod.natCast_zmod_val t]
    push_cast [ZMod.natCast_zmod_val]
    ring
  rw [key, ZMod.natCast_eq_zero_iff]
  generalize t.val = v
  rw [show p ^ (n + 1) = p * p ^ (n + 1 - j) * p ^ (j - 1) by
      rw [← pow_succ', ← pow_add]; congr 1; lia,
    Nat.mul_dvd_mul_iff_left (Nat.mul_pos hp.out.pos (pow_pos hp.out.pos _))]
  exact hcop.dvd_mul_left

variable (B x y w) in
/-- The sum of `C(a, a', β)` over the columns with `w ≡ w₀` modulo `p ^ j`. -/
noncomputable def Qj (j : ℕ) (w₀ : ZMod (p ^ (n + 1))) (a a' : ι) : ℂ :=
  ∑ β ∈ B.filter (fun β => (w β).val % p ^ j = w₀.val % p ^ j), cc x y a a' β

/-- **The child test at level `j`.** For two rows whose difference has order `p ^ j`, the
sums over the classes modulo `p ^ j` of the columns are equal within a class modulo
`p ^ (j - 1)`. -/
theorem mul_Qj_eq (hrow : RowOrth A B x y (n + 1) z w) {a a' : ι} (ha : a ∈ A) (ha' : a' ∈ A)
    (haa : a ≠ a') {j d : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n + 1)
    (hd : (z a - z a').val = p ^ (n + 1 - j) * d) (hdp : ¬ p ∣ d) (w₀ : ZMod (p ^ (n + 1))) :
    (p : ℂ) * Qj B x y w j w₀ a a' = Qj B x y w (j - 1) w₀ a a' := by
  have h := mul_sum_filter_eq_of_twist (hrow.twist ha ha' haa) ((z a - z a') * w₀)
  simp only [← sub_eq_zero (a := _ * w _), ← mul_sub, mul_eq_zero_iff_of_val hjn hd hdp,
    natCast_mul_mul_eq_zero_iff_of_val hj1 hjn hd hdp, dvd_val_sub_iff (pow_dvd_pow p hjn),
    dvd_val_sub_iff (pow_dvd_pow p (show j - 1 ≤ n + 1 by lia))] at h
  exact h

/-- **The weighted child test, with the phase.** For two rows whose difference has order
`p ^ j`, the sum over a class of columns modulo `p ^ (j - 1)` vanishes. -/
theorem sum_phase_eq_zero (hrow : RowOrth A B x y (n + 1) z w) {a a' : ι} (ha : a ∈ A)
    (ha' : a' ∈ A) (haa : a ≠ a') {j d : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n + 1)
    (hd : (z a - z a').val = p ^ (n + 1 - j) * d) (hdp : ¬ p ∣ d) (w₀ : ZMod (p ^ (n + 1))) :
    ∑ β ∈ B.filter (fun β => (w β).val % p ^ (j - 1) = w₀.val % p ^ (j - 1)),
      stdAddChar ((z a - z a') * w β) * cc x y a a' β = 0 := by
  have h := sum_filter_twist_eq_zero (hrow.twist ha ha' haa) ((z a - z a') * w₀)
    hp.out.not_dvd_one
  simp only [← mul_sub, natCast_mul_mul_eq_zero_iff_of_val hj1 hjn hd hdp, Nat.cast_one, one_mul,
    dvd_val_sub_iff (pow_dvd_pow p (show j - 1 ≤ n + 1 by lia))] at h
  exact h

end Child

end LevelMatching

end TilingCanons
