# One prime that occurs once in the length: what is left to prove

A pulse cycle of `N = p M` pulses, `p` an odd prime that does not divide `M`. A rhythm `A` with a spectrum `L`, both of
size `p c`. `A_i` and `L_j` are their classes modulo `p`, read modulo `M`. If every `A_i` and every `L_j` are a spectral
pair, the step from `M` to `p M` pulses is done (`SpectralSinglePrime.lean`). So far this is known only through other
steps, length by length. For `M = q^a r^b` the hypothesis on `M` is a theorem here
(`hasCommonComplements_of_card_primeFactors_le_two`), so the statement below would settle all the lengths `p q^a r^b`,
1440 among them.

## Proved in Lean

`MusicConjectures/Metre/BlockProjections.lean` (matrices) and `SpectralSinglePrimeBlocks.lean` (rhythms):

1. There are one number `m` and numbers `r_ij ≥ 0` with `|A_i| |L_j| = c m + p c r_ij`.
2. All the `r_ij` are 0 exactly when every `A_i` and every `L_j` are a spectral pair.
3. If `m = 0`, the whole of `A` and of `L`, read modulo `M`, are a spectral pair of size `p c` on `M` pulses. When the
   spectral rhythms of `M` pulses tile this is impossible, so `m ≥ 1` and no class is empty.
4. If two frequencies of `L` agree modulo `M`, the classes of `A` have equal sizes. So have they when `p c > M`.
5. If `M < p c ≤ p²`, all the `r_ij` are 0 (with the hypothesis on `M`).

**What is left**: to exclude `r_ij ≥ 1`. The number `r_ij` counts the independent functions on `A_i` whose transform is
0 on every `L_j'` with `j' ≠ j`.

## On paper only

* Summing (1): `|A_i| = m + Σ_j r_ij` and `|L_j| = m + Σ_i r_ij`, so `m` is the same number when `A` and `L` are exchanged.
* If the row `i` of `r` is 0, all the `L_j` have `c` elements. So if the `L_j` have different sizes, each `A_i` has some
  `r_ij ≥ 1`.
* If the classes have equal sizes on both sides, `r_ij = r` for all `i`, `j` and `c = m + p r`.
* Let `S` be the sum of the `r_ij`. The matrix of the sums of `e((a - a') l / M)` over all of `L`, divided by `p c`, has the
  eigenvalues 1 (`S` times), `p` (`m` times) and 0 (`(p - 1) m` times).

## Ideas that do not suffice

* **Sizes alone.** The equations (1) with `m ≥ 1` have many solutions with some `r_ij ≥ 1`. Unordered pairs of size
  patterns, counted by computer: 314 for 60 onsets on 720 pulses at `p = 5`, 402 for 84 on 1008 at `p = 7`, 3,260 for 120
  on 1440 at `p = 5`.
* **A bound of uncertainty type.** A function on `A_i` with its transform on `L_j` needs `|A_i| |L_j| ≥ p c`. This is what (1)
  says already.
* **Matrices without the cycle.** In `ℤ/3 × (ℤ/2)^12` a real Hadamard matrix of order 12 gives a pair with all its elements
  in one class: `m = 0`, and `r ≠ 0`. So the proof must use the cycle of `M` pulses, as step 3 does through the
  hypothesis on `M`.
* **`m ≥ 1` alone.** Glue two pairs of `ℤ/3 × (ℤ/2)^n`: `X`, 12 by 12, with all its classes of 4 and `r = 0`; `Y`, the pair
  of the item above with its two sides exchanged, so rows in classes of 4 and all the columns in one class. The matrix
  with the rows `(X, Y)` and `(X, -Y)` is a pair of size 24 with classes (8, 8, 8) and (16, 4, 4), `m = 4`, and `r_ij = 4` in
  one column of `r` (checked by computer). For size 12 with real matrices, a solver finds no pair with `m ≥ 1` and some
  `r_ij ≥ 1`.
* **Other spectra from the same pair.** Multiplying `L` by a unit modulo `p M` gives back the equations we had.

## A step that would use the cycle (on paper only)

The glued example has a counterpart on a cycle: a rhythm that repeats after `N / q` pulses, `q` a prime that divides `M`.
Then `A` is a rhythm `A'` of `N / q` pulses repeated `q` times, and the frequencies of `L` with one remainder modulo `q`
give a spectrum of `A'`, for each of the `q` remainders. If all the `r_ij` are 0 on `p M / q` pulses, they are 0 for each
of these `q` pairs, and so for `(A, L)`. The same holds when `L` repeats. So in a smallest counterexample neither `A` nor `L`
repeats after `N / q` pulses, for any prime `q` that divides `M`.

## Checked by computer

On 21 kinds of spectral pairs (lengths 30 to 180, `p` = 3, 5, 7, about 52,000 random pairs made from tiles) the
eigenvalues of the blocks are 0, `1/p` or 1 to 15 decimals, `m = c`, and no eigenvalue 1 occurs. These are lengths where
Fuglede's conjecture is known: the check is on the equations, not on the open statement.
