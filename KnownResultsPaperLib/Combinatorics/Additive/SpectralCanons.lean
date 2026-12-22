module

public import KnownResultsPaperLib.Combinatorics.Additive.TilingCanons
public import PaperLibDropped.Combinatorics.Additive.SpectralSet.Squarefree

/-!
# Every canon rhythm is spectral on square-free pulse cycles and on cycles with two primes

A rhythm `A` of a rhythmic tiling canon on a pulse cycle of `n` pulses (`A ⊕ B = ℤ/n`) is
*spectral* (`TilingCanons.IsSpectral`) when `|A|` frequencies are pairwise orthogonal on it. This
is one half of Fuglede's conjecture on `ℤ/n` (tile implies spectral), here for two families of
pulse cycles:

* `isSpectral_of_isTiling_of_squarefree`: `n` square-free (6, 10, 15, 30, …). The tile then has a
  subgroup of `ℤ/n` as a second voice, whose annihilator is a spectrum. The proof is PaperLib's
  `ZMod.tileToSpectral_of_squarefree` (`PaperLibDropped/…/SpectralSet/Squarefree.lean`, a copy
  of a module PaperLib dropped at v4.37; AI-written and agent-reviewed), which names Łaba and
  Meyerowitz, and Shi (2019).
* `isSpectral_of_isTiling_of_card_primeFactors_le_two'`: `n` with at most two prime factors
  (every `p^k`, and 12, 24, 36, 72, …). The number of onsets divides `n`, so it has at most two
  prime factors, and Łaba's corollary applies (`TilingCanons`, from Coven–Meyerowitz B2).
* `tileToSpectral_of_squarefree_or`: the two together, as a property of the pulse cycle.

The smallest pulse cycle covered by neither is 60 = 2²·3·5; the pulse cycle of 72 of the
Vuza canons has two prime factors, so its tiles are all spectral.

## Sources

Cited as the PaperLib module and `TilingCanons` name them; theorem and page to be added from the
bibliography: I. Łaba, *The spectral set conjecture and multiplicative properties of roots of
polynomials*, J. London Math. Soc. 65 (2002), Cor 1.6(i) p. 3; R. Shi, *Fuglede's conjecture
holds on cyclic groups `ℤ_{pqr}`*, Discrete Analysis (2019).
-/

@[expose] public section

namespace TilingCanons

open ZMod

variable {n : ℕ}

/-- PaperLib's tiles: a rhythm that tiles the pulse cycle with some set of entries is a
translational tile of `ZMod n`. -/
theorem isTranslationalTile_of_isTiling {A B : Finset (ZMod n)} (h : IsTiling A B) :
    PaperLib.AddCommGroup.IsTranslationalTile A :=
  ⟨B, (isTiling_iff_isComplement A B).mp h⟩

variable [NeZero n]

/-- PaperLib's spectral sets of `ZMod n` are spectral rhythms in the sense of `TilingCanons`. -/
theorem isSpectral_of_isSpectralSet {A : Finset (ZMod n)}
    (h : PaperLib.AddCommGroup.IsSpectralSet A) : TilingCanons.IsSpectral A := by
  obtain ⟨Λ, -, hc, hΛ⟩ := PaperLib.ZMod.isSpectralSet_iff_exists_isCyclicSpectrum.mp h
  refine ⟨Λ, hc.symm, fun l hl l' hl' hne => ?_⟩
  simpa only [mul_comm] using hΛ l hl l' hl' hne

/-- **Canons on a square-free pulse cycle.** Every rhythm that tiles a pulse cycle of square-free
length is spectral. -/
theorem isSpectral_of_isTiling_of_squarefree (hn : Squarefree n) {A B : Finset (ZMod n)}
    (h : IsTiling A B) : TilingCanons.IsSpectral A :=
  isSpectral_of_isSpectralSet <|
    (PaperLib.ZMod.tileToSpectral_of_squarefree hn) A (isTranslationalTile_of_isTiling h)

/-- **Canons on a pulse cycle with at most two prime factors** (every prime power among them).
Every rhythm that tiles it is spectral. -/
theorem isSpectral_of_isTiling_of_card_primeFactors_le_two' (hn : n.primeFactors.card ≤ 2)
    {A B : Finset (ZMod n)} (h : IsTiling A B) : TilingCanons.IsSpectral A := by
  refine isSpectral_of_isTiling_of_card_primeFactors_le_two h ?_
  have hdvd : A.card ∣ n := by
    simpa [ZMod.card] using (isTranslationalTile_of_isTiling h).card_dvd
  exact (Finset.card_le_card (Nat.primeFactors_mono hdvd (NeZero.ne n))).trans hn

/-- Tile implies spectral on `ℤ/n` when `n` is square-free or has at most two prime factors. -/
theorem tileToSpectral_of_squarefree_or (hn : Squarefree n ∨ n.primeFactors.card ≤ 2)
    {A B : Finset (ZMod n)} (h : IsTiling A B) : TilingCanons.IsSpectral A :=
  hn.elim (isSpectral_of_isTiling_of_squarefree · h)
    (isSpectral_of_isTiling_of_card_primeFactors_le_two' · h)

end TilingCanons
