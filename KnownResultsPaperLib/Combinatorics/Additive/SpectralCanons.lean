module

public import KnownResultsPaperLib.Combinatorics.Additive.TilingCanons

/-!
# Both voices of a canon are spectral when at most two primes divide both sizes

A rhythmic tiling canon on a pulse cycle of `n` pulses is a pair of sets `A ⊕ B = ℤ/n`: the
rhythm `A` and the entries `B`. A set is *spectral* (`TilingCanons.IsSpectral`) when as many
frequencies as it has elements are pairwise orthogonal on it. Tile ⇒ spectral is one half of
Fuglede's conjecture on `ℤ/n`.

* `isSpectral_of_isTiling_of_card_primeFactors_gcd_le_two`: if at most two primes divide both
  `|A|` and `|B|`, then `A` and `B` are both spectral. This is the most general statement here.
* `isSpectral_of_isTiling_of_card_sq_primeFactors_le_two`: so tile ⇒ spectral holds on every
  pulse cycle `n` that has at most two primes `p` with `p² ∣ n`. A prime dividing both sizes
  divides `n = |A| |B|` twice. This covers square-free `n` (6, 10, 30, …), `n` with two prime
  factors (every `p^k`, 12, 72, …), and 60, 180, 360, … (two squared primes). Coprime sizes,
  and sizes with at most two prime factors, are the special cases of the first item.

Pulse cycles with three squared primes, from `2²·3²·5² = 900` on, are not covered by the results
cited here. `CovenMeyerowitzConjecture.lean` proves tile ⇒ spectral for every `n`, by the argument of
two preprints of 2026; this file keeps the case that rests on published theorems.

The proofs are PaperLib's (AI-written and agent-reviewed): the condition (T2) of Coven and
Meyerowitz for both voices (`ZMod.IsTiling.satisfiesT2_of_card_primeFactors_gcd_le_two`,
`PaperLib/Combinatorics/IntegerTiling/Tijdeman.lean`, by induction on the primes of `n` through
Tijdeman's dilation theorem and the subgroup reduction), then a spectrum from (T1) and (T2)
(`ZMod.IsTiling.isSpectral_of_satisfiesT2`), used through
`TilingCanons.isSpectral_of_isTiling_of_satisfiesT2`.

## Sources

* I. Łaba, I. Londner, *Combinatorial and harmonic-analytic methods for integer tilings*, Forum
  Math. Pi 10 (2022), https://doi.org/10.1017/fmp.2022.3, Cor. 6.2, p. 26 of
  https://arxiv.org/abs/2106.14042v3 (at most two primes dividing both `|A|` and `|B|` give (T2)
  for both), by Thm 6.1 p. 25 (subgroup reduction). The base case is E. M. Coven and
  A. Meyerowitz, *Tiling the integers with translates of one finite set*,
  https://arxiv.org/abs/math/9802122, Thm B1 and B2 p. 2.
* (T1) and (T2) give a spectrum: I. Łaba, *The spectral set conjecture and multiplicative
  properties of roots of polynomials*, J. London Math. Soc. 65 (2002) 661–671,
  https://doi.org/10.1112/S0024610702003149, Thm 1.5(i) p. 3 of https://arxiv.org/abs/math/0010169,
  the origin; stated in `ℤ/n` itself: R. D. Malikiosis, *On the structure of spectral and tiling
  subsets of cyclic groups*, Forum Math. Sigma 10 (2022) e23,
  https://doi.org/10.1017/fms.2022.14, Thm 3.5(II) p. 7. Malikiosis's Thm 1.5 p. 3
  (`n = p^a q₁ ⋯ q_k`) is a special case of the first item.
* Only tile ⇒ spectral is proved here. The converse on square-free `n` is claimed by Tan and
  Zhang in the preprint https://arxiv.org/abs/2610.02218v1, Thm 1.1 p. 3.
-/

@[expose] public section

namespace TilingCanons

open ZMod

variable {n : ℕ} [NeZero n]

/-- **Two common primes.** In a canon `A ⊕ B = ℤ/n` where at most two primes divide both `|A|`
and `|B|`, the rhythm and the entries are both spectral. -/
theorem isSpectral_of_isTiling_of_card_primeFactors_gcd_le_two {A B : Finset (ZMod n)}
    (h : IsTiling A B) (hgcd : (Nat.gcd A.card B.card).primeFactors.card ≤ 2) :
    TilingCanons.IsSpectral A ∧ TilingCanons.IsSpectral B := by
  obtain ⟨hA, hB⟩ := h.satisfiesT2_of_card_primeFactors_gcd_le_two hgcd
  exact ⟨isSpectral_of_isTiling_of_satisfiesT2 h hA, isSpectral_of_isTiling_of_satisfiesT2 h.symm hB⟩

/-- A prime that divides the sizes of both voices of a canon has its square in the length. -/
theorem primeFactors_gcd_subset_of_isTiling {A B : Finset (ZMod n)} (h : IsTiling A B) :
    (Nat.gcd A.card B.card).primeFactors ⊆ n.primeFactors.filter fun p => p ^ 2 ∣ n := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdA := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left _ _)
  have hdB := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right _ _)
  have hmul : A.card * B.card = n := h.card_mul_card
  refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hpp, hmul ▸ dvd_mul_of_dvd_left hdA _,
    NeZero.ne n⟩, ?_⟩
  rw [← hmul, sq]
  exact mul_dvd_mul hdA hdB

/-- **Pulse cycles with at most two squared primes.** If at most two primes `p` have `p² ∣ n`
(square-free `n`, `n` with two prime factors, 60, 180, 360, …), every rhythm that tiles the
pulse cycle is spectral, and so are its entries. -/
theorem isSpectral_of_isTiling_of_card_sq_primeFactors_le_two
    (hn : (n.primeFactors.filter fun p => p ^ 2 ∣ n).card ≤ 2) {A B : Finset (ZMod n)}
    (h : IsTiling A B) : TilingCanons.IsSpectral A ∧ TilingCanons.IsSpectral B := by
  exact isSpectral_of_isTiling_of_card_primeFactors_gcd_le_two h
    ((Finset.card_le_card (primeFactors_gcd_subset_of_isTiling h)).trans hn)

end TilingCanons
