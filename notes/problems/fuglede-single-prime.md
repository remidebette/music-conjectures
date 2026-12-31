# One prime that occurs once in the length: what is left to prove

A pulse cycle of `N = p M` pulses, `p` an odd prime that does not divide `M`. A rhythm `A` with a spectrum `L`, both of
size `p c`. `A_i` and `L_j` are their classes modulo `p`, read modulo `M`. If every `A_i` and every `L_j` are a spectral
pair, the step from `M` to `p M` pulses is done (`SpectralSinglePrime.lean`). Several cases are proved
(steps 5 to 8); for the other lengths, Fuglede's conjecture is known through other steps, length by length. For `M = q^a r^b` the hypothesis on `M` is a theorem here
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

6. **`M` a power of one prime**: all the `r_ij` are 0 (`SpectralRepeating.lean`, `classesShareSpectrum_prime_pow`).
7. **Rhythms that repeat**: let `q` be a prime that divides `M`. If `A` or `L` repeats after `p M / q` pulses, and all the
   `r_ij` are 0 for the pairs on `p M / q` pulses, they are 0 for `(A, L)` (`SpectralRepeating.lean`).
8. **A prime that does not divide the size can be dropped**: let `r` be an odd prime, `M = r^e b` with `r` not dividing `b`.
   If all the `r_ij` are 0 on `p b` pulses, they are 0 on `p M` pulses for the pairs whose size `r` does not divide
   (`SpectralDropPrime.lean`). With 6: on `p r^e q^k` pulses, they are 0 when `r` does not divide the size.

So in a smallest counterexample neither `A` nor `L` repeats after `p M / q` pulses, and every odd prime that divides `M`
divides the size. For 1440 pulses (`p = 5`, `M = 288`) the sizes left, 60 and 120, are multiples of 2, 3 and 5: step 8
does not reach them.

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

## Ideas for the pairs that do not repeat

* **Whole numbers in place of functions** (alive). If `l` and `l'` are in different classes of `L`, the sums of
  `e(a (l - l') / M)` over the classes `A_i` are all equal; if they are in one class, these sums add up to 0. Such a sum
  depends on `l - l'` only through its order `d` in the cycle of `M` pulses, as to whether it is 0. So all the `r_ij` are 0
  if the sizes are equal and each order found inside a class of `L` is also found between two classes. This uses the cycle.
  It is not enough alone: on 24 pulses (`p = 3`, size 6) some true pairs have an order found only inside the classes.
* **Periodic classes, or classes in one coset** (no exception found, but no proof). For spectral pairs on 12, 18, 24, 36 and
  72 pulses, sizes 4 to 8, some by sample: `A` or `L` repeats, or `A` lies in one class modulo a prime. This is seen where all is known. For a pair
  with some `r_ij ≥ 1` the classes are not spectral, and the check says nothing of them.
* **Sands and Tijdeman on tilings** (does not apply directly). A function on `A_i` counted by `r_ij` has the transform 0 on
  the other classes `L_j'` only, not on the rest of the `M` frequencies. So it gives no tiling of the cycle.
* **The uncertainty principle of Meshulam** (does not apply, for the same reason): it bounds the number of all the
  frequencies where the transform is not 0, and nothing is known outside `L`. R. Meshulam, *An uncertainty inequality for
  finite abelian groups*, European J. Combin. 27 (2006) 63-67, arXiv:math/0312407v1, Theorem 1.2 and equation (2) p. 2.
* **A function with whole values counted by `r_ij`** (dead as stated). Multiplying by a unit `u` sends the functions for `L`
  to those for `u L`, which is another spectrum. So the space for one `L` need not have a basis with whole values. And whole
  values alone exclude nothing: the glued example has real entries 1 and -1, so its space has such a basis.

## Checked by computer

All the pairs of these kinds, for `A` and `L` containing 0 (at most 60 spectra for each `A`), have spectral classes: 12, 20,
24, 30 and 42 pulses with sizes from 3 to 10. For 12 on 24, 10 on 30, and 5 and 6 on 60, a part of the rhythms was taken.

On 21 kinds of spectral pairs (lengths 30 to 180, `p` = 3, 5, 7, about 52,000 random pairs made from tiles) the
eigenvalues of the blocks are 0, `1/p` or 1 to 15 decimals, `m = c`, and no eigenvalue 1 occurs. These are lengths where
Fuglede's conjecture is known: the check is on the equations, not on the open statement.
