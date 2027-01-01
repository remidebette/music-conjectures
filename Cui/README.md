# Cui (vendored)

Fangge Cui's Lean proofs of two theorems on spectral sets of `ℤ/N`, under the MIT License
(`LICENSE` here, copyright Fangge Cui), Mathlib imports only:

- `Cui/A11/`: *Projection to odd order and common tiling complements for cyclic spectra of size
  p^a q^b*, preprint (not refereed), v1.0.0, doi:10.5281/zenodo.25177122, Theorems 1 and 2 p. 1.
  A spectrum in `ℤ/N`, any `N`, whose size has at most two distinct prime divisors,
  has one tiling complement common to all its partners (`A11.finite`, `A11.Check.gram`); the
  projection to the odd part is `A11.Ambient.projected`.
- `Cui/Triple/`: *Common tiling complements for cyclic spectra of size pqr*, preprint (not
  refereed), v1.1.0, doi:10.5281/zenodo.25142880, "Finite theorem" p. 1. The same for the sizes
  `p q r`, `p < q < r` primes (`TriplePriority.triple`, `IndependentCheck.exponential_common`).

The author states that AI tools helped to write and test the Lean code.

**Changed here:** ported from Lean 4.33 to Lean 4.37 (module headers, renamed Mathlib lemmas and
case names); `Triple/Reduction.lean`: the proof of `reduce_sum` is split in three private lemmas.
The module paths have the prefix `Cui`. The statements are those of the original. `Cui/A11/` uses
the `Triple` files of the second archive; the first archive's copies, which are excerpts, are left out.
