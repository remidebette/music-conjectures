module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralLargePrime
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPrimePowMulSquarefree
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSharedComplement
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralTwoPowOddPrimeSq
public import Mathlib.Tactic.NormNum.Prime

/-!
# Fuglede's conjecture on every pulse cycle of at most 300 pulses

On `ℤ/M`, `1 ≤ M ≤ 300`, a nonempty set tiles exactly when it is spectral
(`TilingCanons.fugledeOnClock_of_le_300`). The second half, with the exponentials written out, is
`exists_complement_of_le_300`.

This puts together the theorems of this folder: `M` has at most two prime factors, or is a prime power times a
square-free number prime to it, or is 180, 252 or 300 (`sort300`). Their sources are named in those files.

The statement with exponentials is step `R1.H4.R1.H2.R1.H1.R1.H1` of `Fuglede.FugledeConjecture.variants.dim_1` on
Left to Solve.
-/

public section

open Finset ZMod

namespace TilingCanons

/-- The lengths up to 300, sorted by the theorem that covers them. -/
private theorem sort300 : ∀ M ∈ range 301, M ≠ 0 → M.primeFactors.card ≤ 2 ∨
    (∃ p ∈ M.primeFactors, Squarefree (M / p ^ M.factorization p)) ∨ M = 180 ∨ M = 252 ∨ M = 300 := by
  decide +kernel

/-- **Fuglede's conjecture on every pulse cycle of at most 300 pulses.** -/
theorem fugledeOnClock_of_le_300 {M : ℕ} [NeZero M] (hM : M ≤ 300) : FugledeOnClock M := by
  rcases sort300 M (mem_range.2 (by lia)) (NeZero.ne M) with h | ⟨p, hp, h⟩ | rfl | rfl | rfl
  · exact HasCommonComplements.fugledeOnClock (hasCommonComplements_of_card_primeFactors_le_two h)
      ((card_filter_le _ _).trans h)
  · have hpr := Nat.prime_of_mem_primeFactors hp
    have he := Nat.ordProj_mul_ordCompl_eq_self M p
    have : NeZero (p ^ M.factorization p * (M / p ^ M.factorization p)) := ⟨by rw [he]; exact NeZero.ne M⟩
    exact (fugledeOnClock_prime_pow_mul_of_squarefree hpr _ h
      (Nat.coprime_ordCompl hpr (NeZero.ne M))).of_eq he
  · have : NeZero (180 * 1) := ⟨by norm_num⟩
    exact (fugledeOnClock_oneHundredEighty_mul_of_squarefree (m := 1) squarefree_one
      (fun r hr h1 => absurd (Nat.dvd_one.1 h1) hr.ne_one)).of_eq (by norm_num)
  · have : NeZero (36 * 7 * 1) := ⟨by norm_num⟩
    exact (fugledeOnClock_thirtySix_mul_prime_mul_of_squarefree (p := 7) (m := 1) (by norm_num) (by norm_num)
      squarefree_one (by norm_num) (fun r hr h1 => absurd (Nat.dvd_one.1 h1) hr.ne_one)).of_eq (by norm_num)
  · have : NeZero (2 ^ 2 * 3 * 5 ^ 2) := ⟨by norm_num⟩
    exact (fugledeOnClock_pow_two_mul_prime_mul_prime_sq (a := 2) (p := 3) (q := 5) Nat.prime_three
      Nat.prime_five (by norm_num) (by norm_num) (by norm_num) (by norm_num)).of_eq (by norm_num)

/-- **A spectral set of `ℤ/M`, `M ≤ 300`, has a complement**, with the exponentials written out. -/
theorem exists_complement_of_le_300 {M : ℕ} [NeZero M] (hM : M ≤ 300) {W K : Finset (ZMod M)} (hW : 0 < W.card)
    (hK : K.card = W.card)
    (h : ∀ ξ₁ ∈ K, ∀ ξ₂ ∈ K, ξ₁ ≠ ξ₂ →
      ∑ w ∈ W, Complex.exp (2 * Real.pi * Complex.I *
        (((ξ₁.val : ℝ) - (ξ₂.val : ℝ)) * (w.val : ℝ) / (M : ℝ))) = 0) :
    ∃ C : Finset (ZMod M), ∀ m : ZMod M, ∃! q : {w // w ∈ W} × {c // c ∈ C}, q.1.1 + q.2.1 = m := by
  have hs : IsSpectralPair W K := by
    refine isSpectralPair_iff.2 ⟨hK.symm, fun x hx y hy hxy => ?_⟩
    rw [← h x hx y hy hxy]
    refine sum_congr rfl fun b _ => ?_
    have := stdAddChar_coe (N := M) ((b.val : ℤ) * ((x.val : ℤ) - (y.val : ℤ)))
    push_cast at this
    simp only [natCast_zmod_val] at this
    rw [this]
    congr 1
    push_cast
    ring
  obtain ⟨C, hC⟩ := (fugledeOnClock_of_le_300 hM W (card_pos.1 hW)).2
    ((isSpectral_iff_zmod_isSpectral W).2 (ZMod.isSpectral_iff.2 ⟨K, hs⟩))
  refine ⟨C, ?_⟩
  rw [isTiling_iff_isComplement, AddSubgroup.isComplement_iff_existsUnique] at hC
  exact hC

end TilingCanons
