module

public import PaperLib.Combinatorics.DifferenceSet.Supplementary
public import KnownResults.Combinatorics.Additive.HexachordTheorem

/-!
# The hexachord theorem and PaperLib's difference counts

The complement theorem of `KnownResults/Combinatorics/Additive/HexachordTheorem.lean`
(`Finset.addConvolution_neg_compl_add`: the interval functions of a set and of its complement
differ by `|G| - 2|s|`, in every finite group) is also in PaperLib, as
`Finset.addDiffCount_compl_self_add_two_mul_card`
([`Supplementary.lean`](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Combinatorics/DifferenceSet/Supplementary.lean)),
for difference families, on PaperLib's own count of differences `Finset.addDiffCount`
([`Defs.lean`](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Combinatorics/DifferenceSet/Defs.lean)).
The `KnownResults` version is the Mathlib-only one (on Mathlib's `Finset.addConvolution`) and
cannot import PaperLib; this file shows that the two say the same thing.

* `Finset.addDiffCount_eq_addConvolution_neg`: PaperLib's `addDiffCount A B x` (the pairs of
  `A × B` with difference `x`) is Mathlib's `A.addConvolution (-B) x`.
* `Finset.addDiffCount_compl_add_of_addConvolution`: PaperLib's identity follows from ours, and
  `Finset.addConvolution_neg_compl_add_of_addDiffCount` ours from PaperLib's.

Sources: as in `HexachordTheorem.lean` (E. Amiot, *Music Through Fourier Space*, Springer 2016,
Thm 2.27 p. 41, and the others listed there). PaperLib is AI-written and agent-reviewed only: the
statements used were read for this file.
-/

@[expose] public section

open scoped Pointwise

namespace Finset

variable {G : Type*} [AddGroup G] [DecidableEq G]

/-- PaperLib's count of the differences `x` between `A` and `B` is Mathlib's convolution of `A`
with `-B`. -/
theorem addDiffCount_eq_addConvolution_neg (A B : Finset G) (x : G) :
    addDiffCount A B x = A.addConvolution (-B) x := by
  rw [addDiffCount_def]
  exact card_add_neg_eq_addConvolution_neg A B x

variable [Fintype G]

/-- PaperLib's `addDiffCount_compl_self_add_two_mul_card`, from the Mathlib-only
`addConvolution_neg_compl_add`. -/
theorem addDiffCount_compl_add_of_addConvolution (s : Finset G) (x : G) :
    addDiffCount sᶜ sᶜ x + 2 * s.card = Fintype.card G + addDiffCount s s x := by
  simpa only [addDiffCount_eq_addConvolution_neg] using addConvolution_neg_compl_add s x

/-- The Mathlib-only `addConvolution_neg_compl_add`, from PaperLib's
`addDiffCount_compl_self_add_two_mul_card`. -/
theorem addConvolution_neg_compl_add_of_addDiffCount (s : Finset G) (x : G) :
    sᶜ.addConvolution (-sᶜ) x + 2 * s.card = Fintype.card G + s.addConvolution (-s) x := by
  simpa only [addDiffCount_eq_addConvolution_neg] using addDiffCount_compl_self_add_two_mul_card s x

end Finset
