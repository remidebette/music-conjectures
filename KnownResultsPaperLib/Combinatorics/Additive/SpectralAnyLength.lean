module

public import Cui.A11.Finite
public import Cui.Triple.Theorem
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSharedComplement

/-!
# A common complement by the size of the spectrum, on every number of pulses

On `n` pulses, for any `n`, the rhythms that share a spectrum `Λ` have one tiling complement in
common (`TilingCanons.HasCommonComplement`) as soon as the size of `Λ`

* has at most two distinct prime divisors
  (`TilingCanons.hasCommonComplement_of_card_primeFactors_card_le_two`), or
* is `p * q * r` for primes `p < q < r`
  (`TilingCanons.hasCommonComplement_of_card_eq_three_primes`).

So every spectral rhythm of such a size tiles. The theorems by length in this folder need
hypotheses on `n`; here there are none.

**Sources.** F. Cui, *Projection to odd order and common tiling complements for cyclic spectra of
size p^a q^b*, preprint (not refereed), v1.0.0, doi:10.5281/zenodo.25177122, Theorem 1 p. 1; F. Cui,
*Common tiling complements for cyclic spectra of size pqr*, preprint (not refereed), v1.1.0,
doi:10.5281/zenodo.25142880, "Finite theorem" p. 1. The proofs are the author's Lean files
(`Cui/`, MIT License); this file only translates the definitions.
-/

@[expose] public section

namespace TilingCanons

open ZMod

variable {n : ℕ} [NeZero n]

/-- Cui's form of a common complement gives ours. -/
theorem hasCommonComplement_of_commonAt {Λ : Finset (ZMod n)}
    (h : Λ.Nonempty → TriplePriority.CommonAt n Λ.card) : HasCommonComplement Λ := by
  rcases Λ.eq_empty_or_nonempty with rfl | hΛ
  · exact ⟨∅, fun A hA hs => absurd (isSpectralPair_iff.1 hs).1 (Finset.card_ne_zero.2 hA)⟩
  · obtain ⟨T, hT⟩ := A11.common_iff_explicit.1 (h hΛ) Λ rfl
    refine ⟨T, fun A _ hs => (isTiling_iff_isComplement A T).2 ?_⟩
    obtain ⟨hcard, horth⟩ := isSpectralPair_iff.1 hs
    refine (hT A hcard ?_).1
    simpa only [IndependentCheck.character_of_lifts] using horth

/-- **At most two primes in the size**: one complement, on every length. -/
theorem hasCommonComplement_of_card_primeFactors_card_le_two {Λ : Finset (ZMod n)}
    (h : Λ.card.primeFactors.card ≤ 2) : HasCommonComplement Λ :=
  hasCommonComplement_of_commonAt fun hΛ => A11.common n _ hΛ.card_pos h

/-- **Size `p q r`**: one complement, on every length. -/
theorem hasCommonComplement_of_card_eq_three_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p < q) (hqr : q < r) {Λ : Finset (ZMod n)} (h : Λ.card = p * q * r) :
    HasCommonComplement Λ :=
  hasCommonComplement_of_commonAt fun _ => h ▸ TriplePriority.triple p q r hp hq hr hpq hqr n

end TilingCanons
