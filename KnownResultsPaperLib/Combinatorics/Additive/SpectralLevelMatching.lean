module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralUnusedPrimePower
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Matching the levels of a spectral pair: the Fourier bound

Work in progress towards Uyar's matching of the two lists of levels. This file holds the norm
bound on a part of the Fourier matrix of `ℤ/b`, with rows and columns repeated: for `M_A` and
`M_B` bounds on how often a value repeats among the rows and the columns,
`∑_a |∑_β χ(x_a y_β) u_β|² ≤ b M_A M_B ∑_β |u_β|²` (`sum_norm_sq_le`).

**Source.** A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*,
preprint, doi:10.5281/zenodo.25109611, proof of Lemma 3 p. 5 (the full Fourier matrix on `C_b`
has squared norm `b`, and a selection with repetitions has squared norm its largest
multiplicity). Here it is written with sums and Parseval's identity.
-/

@[expose] public section

namespace TilingCanons

open ZMod

namespace LevelMatching

variable {ι κ : Type*} {b : ℕ} [NeZero b]

/-- **Parseval** on `ℤ/b`. -/
theorem sum_norm_sq_fourier (U : ZMod b → ℂ) :
    ∑ t : ZMod b, ‖∑ s : ZMod b, stdAddChar (t * s) * U s‖ ^ 2 = b * ∑ s : ZMod b, ‖U s‖ ^ 2 := by
  classical
  have h1 : ∀ t : ZMod b, ((‖∑ s : ZMod b, stdAddChar (t * s) * U s‖ : ℝ) : ℂ) ^ 2 =
      ∑ s : ZMod b, ∑ s' : ZMod b, U s * starRingEnd ℂ (U s') * stdAddChar (t * (s - s')) := by
    intro t
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    rw [map_mul (starRingEnd ℂ), ← AddChar.map_neg_eq_conj,
      show t * (s - s') = t * s + -(t * s') by ring,
      AddChar.map_add_eq_mul]
    ring
  have h2 : ∀ s s' : ZMod b, ∑ t : ZMod b, stdAddChar (t * (s - s')) =
      if s = s' then (b : ℂ) else 0 := by
    intro s s'
    rw [AddChar.sum_mulShift _ (isPrimitive_stdAddChar b), ZMod.card]
    simp [sub_eq_zero]
  apply Complex.ofReal_injective
  push_cast
  calc ∑ t : ZMod b, ((‖∑ s : ZMod b, stdAddChar (t * s) * U s‖ : ℝ) : ℂ) ^ 2
      = ∑ t : ZMod b, ∑ s : ZMod b, ∑ s' : ZMod b,
          U s * starRingEnd ℂ (U s') * stdAddChar (t * (s - s')) :=
        Finset.sum_congr rfl fun t _ => h1 t
    _ = ∑ s : ZMod b, ∑ s' : ZMod b, ∑ t : ZMod b,
          U s * starRingEnd ℂ (U s') * stdAddChar (t * (s - s')) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ s : ZMod b, ∑ s' : ZMod b,
          U s * starRingEnd ℂ (U s') * (if s = s' then (b : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
        rw [← Finset.mul_sum, h2]
    _ = ∑ s : ZMod b, U s * starRingEnd ℂ (U s) * b := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_eq_single s (fun s' _ h => by rw [ite_eq_right (Ne.symm h), mul_zero])
          (by simp), ite_eq_left rfl]
    _ = (b : ℂ) * ∑ s : ZMod b, ((‖U s‖ : ℝ) : ℂ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Complex.mul_conj']
        ring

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

end LevelMatching

end TilingCanons
