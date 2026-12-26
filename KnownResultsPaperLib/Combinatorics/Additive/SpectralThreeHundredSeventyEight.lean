module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralThreeHundredSeventyEightTree
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralTwoHundredSeventy

/-!
# Fuglede's conjecture on 378 pulses

A nonempty rhythm of the cycle of `378 = 2 · 3³ · 7` pulses tiles it if and only if it is spectral
(`TilingCanons.fugledeOnClock_threeHundredSeventyEight`).

**Sources.** 378 has the form `p ^ n q r`: T. Zhang, *A group ring approach to Fuglede's conjecture
in cyclic groups*, Combinatorica 44 (2024) 393-416, Theorem 1.2, p. 2 of arXiv:2210.15174v2; also
A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*, preprint,
doi:10.5281/zenodo.25109611, Theorem A p. 1. The proof here is another one.

**The proof.** `fugledeOnClock_fiftyFour_mul_prime` settles every size but 21; the 21 onsets are
settled by the numbers of pairs of each order, in 166 cases (`SpectralPairTree.lean`, with the tree
of `SpectralThreeHundredSeventyEightTree.lean`).
-/

@[expose] public section

namespace TilingCanons

open ZMod

/-- **21 onsets on 378 pulses.** A spectral rhythm of 21 onsets on 378 pulses tiles. -/
theorem exists_isTiling_of_card_eq_twentyOne {A B : Finset (ZMod 378)} (h : ZMod.IsSpectralPair A B)
    (hA : A.card = 21) : ∃ C, IsTiling A C :=
  have : NeZero ThreeHundredSeventyEight.cycle.n := ⟨by decide⟩
  ThreeHundredSeventyEight.cycle.exists_isTiling_of_check ThreeHundredSeventyEight.cycle_valid ThreeHundredSeventyEight.data_compiled
    ThreeHundredSeventyEight.tree_check h hA

/-- **Fuglede's conjecture on 378 pulses.** -/
theorem fugledeOnClock_threeHundredSeventyEight : FugledeOnClock 378 :=
  fugledeOnClock_fiftyFour_mul_prime (q := 7) (by norm_num) (by decide) (by norm_num) exists_isTiling_of_card_eq_twentyOne

end TilingCanons
