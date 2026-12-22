module

public import KnownResultsPaperLib.Combinatorics.Additive.TilingCanons
public import PaperLibDropped.Combinatorics.Additive.SpectralSet.Squarefree

/-!
# Every canon rhythm is spectral on square-free pulse cycles and on cycles with two primes

A rhythm `A` of a rhythmic tiling canon on a pulse cycle of `n` pulses (`A ⊕ B = ℤ/n`) is
*spectral* (`TilingCanons.IsSpectral`) when `|A|` frequencies are pairwise orthogonal on it. This
is one half of Fuglede's conjecture on `ℤ/n` (tile implies spectral), here for two families of
pulse cycles:

* `isSpectral_of_isTiling_of_squarefree`: `n` square-free (6, 10, 15, 30, …). A tile then has the
  subgroup `|A| ℤ/n` as a second voice, and the annihilator of that subgroup is a spectrum. The
  proof is PaperLib's `ZMod.tileToSpectral_of_squarefree` (`PaperLibDropped/…/SpectralSet/
  Squarefree.lean`, a copy of a module PaperLib dropped at v4.37; AI-written and
  agent-reviewed).
* `isSpectral_of_isTiling_of_card_primeFactors_le_two'`: `n` with at most two prime factors
  (every `p^k`, and 12, 24, 36, 72, …). The number of onsets divides `n`, so it has at most two
  prime factors, and `TilingCanons.isSpectral_of_isTiling_of_card_primeFactors_le_two` applies.
* `tileToSpectral_of_squarefree_or`: the two together, as a property of the pulse cycle.

The smallest length covered by neither is 60 = 2²·3·5. It is not open: Malikiosis (below),
Thm 1.5 p. 3, covers `n = p₁^a p₂ ⋯ p_k`, which includes 60; it is only not proved here. The pulse cycle of 72 of the Vuza canons has two prime
factors, so its tiles are all spectral.

Only tile ⇒ spectral is proved here. The converse on square-free `n` is claimed by Tan and Zhang
in the preprint https://arxiv.org/abs/2610.02218v1, Thm 1.1 p. 3.

## Sources

* Two prime factors: E. M. Coven and A. Meyerowitz, *Tiling the integers with translates of one
  finite set*, https://arxiv.org/abs/math/9802122, Thm B1 and B2 p. 2 (a tile meets (T1), and
  (T2) when its size has at most two prime factors); I. Łaba, *The spectral set conjecture and
  multiplicative properties of roots of polynomials*, J. London Math. Soc. 65 (2002) 661–671,
  https://doi.org/10.1112/S0024610702003149, Thm 1.5(i) p. 3 of https://arxiv.org/abs/math/0010169
  ((T1) and (T2) give a spectrum), the origin. The step "(T1) and (T2) give a spectrum" stated in
  `ℤ/n` itself: R. D. Malikiosis, *On the structure of spectral and tiling subsets of cyclic
  groups*, Forum Math. Sigma 10 (2022) e23, https://doi.org/10.1017/fms.2022.14, Thm 3.5(II)
  p. 7. The Lean forms on `ℤ/n` are PaperLib's
  (`ZMod.IsTiling.satisfiesT2_of_card_primeFactors_le_two`,
  `ZMod.IsTiling.isSpectral_of_satisfiesT2`), used through `TilingCanons`.
* Square-free: R. Shi, *Fuglede's conjecture holds on cyclic groups `ℤ_{pqr}`*, Discrete
  Analysis 2019:14, https://arxiv.org/abs/1805.11261, Prop. 4.1 pp. 7–8 (on square-free `ℤ/n` a
  set tiles exactly when it meets (T1) and (T2)), with Łaba 2002, Thm 1.5(i). Shi's Thm 1.3, the
  full conjecture, is for `n = pqr` only.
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
