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

9. **A side in one class**: let `q` be a prime that divides `M`. If `A` or `L` lies in one class modulo `q`, and all the `r_ij`
   are 0 for the pairs on `p M / q` pulses, they are 0 for `(A, L)` (`SpectralRepeating.lean`,
   `isSpectralPair_residueClass_of_mod_eq`; with 7: `classesShareSpectrum_mul_of_forall`).
10. **Sizes**: one choice of `m` and of the `r_ij` gives `|A_i| = m + Σ_j r_ij` and `|L_j| = m + Σ_i r_ij`. If the row `i` of `r` is 0
    and `A_i` is not empty, all the `L_j` have `c` elements. If the classes have equal sizes on both sides, `r_ij = r` for all
    `i`, `j` and `c = m + p r` (`SpectralSinglePrimeBlocks.lean`, last section). The equations (1) alone fix `m` only modulo `p`.

Two results on the masks, which do not need the prime `p` that occurs once:

11. **Class sizes modulo a power of a prime**: the rule of the section on 60 onsets below, in its stronger form, and its
    consequence for 60 on 1440 (`SpectralClassLevels.lean`, `card_class_modEq_pow`, `card_class_five_eq_twelve`).
12. **Two primes, one dropped**: on `p^a q^b` pulses, a spectral pair whose size `p` does not divide stays a spectral pair of the
    same size when it is read modulo `q^b`, for `p = 2` too (`SpectralDropTwoPrimes.lean`).

So in a smallest counterexample neither `A` nor `L` repeats after `p M / q` pulses or lies in one class modulo `q`, and every
odd prime that divides `M` divides the size. For 1440 pulses (`p = 5`, `M = 288`) the sizes left, 60 and 120, are multiples of 2, 3 and 5: step 8
does not reach them.

**What is left**: to exclude `r_ij ≥ 1`. The number `r_ij` counts the independent functions on `A_i` whose transform is
0 on every `L_j'` with `j' ≠ j`.

## On paper only

* Let `S` be the sum of the `r_ij`. The matrix of the sums of `e((a - a') l / M)` over all of `L`, divided by `p c`, has the
  eigenvalues 1 (`S` times), `p` (`m` times) and 0 (`(p - 1) m` times).

## Ideas that do not suffice

* **Sizes alone.** The equations (1) with `m ≥ 1` have many solutions with some `r_ij ≥ 1`. The table in "The smallest
  counterexample" counts them.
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
  Call the other orders *escaping*. For an escaping order `d`, what is missing is exactly this: the sum over `A_i` at the
  order `d` is the same for all `i`. As these sums add up to 0, each is then 0.
  On 24, 30, 42 and 60 pulses (`p = 3`, size 6; on 60 a sample) the escaping order is always 2. A proof was tried for `M`
  with two primes: read modulo `d`, the sum of the `A_i` is made of regular polygons with a prime number of points, and if
  no polygon takes points of two different classes, each `A_i` is made of polygons and the sums are 0. The condition on
  `A` fails for every escaping order found (334 of 334): the classes do overlap there. So this condition is dead. For
  `M` a power of a prime, the sizes close the case (step 6); no replacement was found for two primes.
* **Periodic classes, or classes in one coset** (no exception found, but no proof). For spectral pairs on 12, 18, 24, 36 and
  72 pulses, sizes 4 to 8, some by sample: `A` or `L` repeats, or `A` lies in one class modulo a prime. This is seen where
  all is known. For a pair with some `r_ij ≥ 1` the classes are not spectral, and the check says nothing of them.
* **Sands and Tijdeman on tilings** (does not apply directly). A function on `A_i` counted by `r_ij` has the transform 0 on
  the other classes `L_j'` only, not on the rest of the `M` frequencies. So it gives no tiling of the cycle.
* **The uncertainty principle of Meshulam** (does not apply, for the same reason): it bounds the number of all the
  frequencies where the transform is not 0, and nothing is known outside `L`. R. Meshulam, *An uncertainty inequality for
  finite abelian groups*, European J. Combin. 27 (2006) 63-67, arXiv:math/0312407v1, Theorem 1.2 and equation (2) p. 2.
* **A function with whole values counted by `r_ij`** (dead as stated). Multiplying by a unit `u` sends the functions for `L`
  to those for `u L`, which is another spectrum. So the space for one `L` need not have a basis with whole values. And whole
  values alone exclude nothing: the glued example has real entries 1 and -1, so its space has such a basis.

* **The determinant of step 8 modulo a prime `r` that divides the size** (dead by itself). The matrix has the eigenvalues
  0, `c` and `p c`. If `r` divides `c`, all are 0 modulo `r`, so the determinant is 0 modulo `r` whatever the `r_ij` are. If
  `A` and `L` split into `r` parts, every part of `A` with every part of `L` a spectral pair of size `p c / r` that `r` does not
  divide, step 8 applies to the parts. It gives equal sizes, and the orthogonality of two frequencies of `L_j` in one part.
  For two parts it gives nothing. So equal classes modulo `r` are not enough.
* **Step 8 for `r = 2`, sizes that are odd** (open). The determinant argument works for `r = 2`. What is missing is the
  first step, that the pair stays a spectral pair when the power of 2 is dropped from `M`. For an odd prime this uses the
  other roots of unity of order `r`; for 2 there is only -1, and two sums that should be 0 are only known to be equal.
  A proof would settle the statement for 45 onsets on 1620 pulses, 75 on 2160 and 63 on 2268. See the next section.

## Dropping the power of 2, sizes that are odd

The step: `N = 2^a m`, `m` odd, `(A, L)` a spectral pair of odd size `k` on `N` pulses. Then `A` and `L`, read modulo `m`,
are a spectral pair. Two frequencies of `L` differ by an element of order `2^j d`, `d` odd; `d = 1` is excluded, since a sum
of `k` signs or roots of unity of order `2^j` is 0 only if `k` is even. The step says that `A` has the sum 0 at the order `d`.

* **It is false for other groups, so a proof must use the cycle.** In the product of a cycle of 2 and five cycles of 3 there
  is a spectral pair of size 9 for which it fails. It comes from a 9 by 9 matrix of third roots of unity, found by a solver
  and checked in whole numbers. Its rows are orthogonal with the signs of the cycle of 2, and 18 pairs of rows are not
  orthogonal without them.
* **First attempt: projections** (dead). For an odd prime `r`, the parts `P_i` of the Gram matrix have `P_i - P_j` diagonal by
  blocks, so `P_i + P_j = (P_i - P_j)²` is too, and for `r ≥ 3` so is each `P_i`. This is where 2 fails: all that is known is
  that `P_0 + P_1` is the identity, which holds for every projection `P_0`. That the size is odd gives only
  that the sums at the orders `d` are divisible by 2. All of this holds in the example above.
* **Second attempt: one level at a time** (a proof when `m = q^b`, `q` one prime, now in Lean, `SpectralDropTwoPrimes.lean`; stuck for two). On `2^a q^b` pulses
  spectral rhythms tile, so `k = q^s` and exactly `s` of the orders `q^i` have the sum 0 on `A`; call `S` these `i`. At a level
  `i` in `S`, each class of `A` modulo `q^(i-1)` splits into `q` equal parts modulo `q^i`. As there are `s` such levels and
  `q^s` onsets, a class never splits at a level outside `S`. Suppose that two frequencies differ by the order `2^j q^t`, `t` not
  in `S`. Then in each class modulo `q^(t-1)` the `q` parts have the same sum of roots of unity of order `2^j`. All parts but
  one are empty, so the sum of the last one is 0, and its size is even. So the size of `A` is even. With two primes in
  `m`, a class modulo `q^(t-1)` can split at a level outside `S`, and the argument stops there.
* **Complete check by a solver** (`A` and `L` both unknown, no rhythm left out). The step holds for every odd size up to `N/2` on
  12, 20, 24, 28, 36, 40, 44, 48 and 60 pulses. It also holds for the sizes 15 and 45 on 90,
  9, 15 and 45 on 180, 15 on 120, 21 and 63 on 126, 15 and 75 on 150, 15, 21, 35 and 105 on 210, 63 on 252 and 45 on 270.
  For 33 on 330 the solver did not finish.

The step stays open for `m` with two primes, which is what 1620, 2160 and 2268 need.

## The smallest counterexample

On `p M` pulses, `p` an odd prime, a counterexample of smallest length has these properties.

1. Neither `A` nor `L` repeats after `p M / q` pulses, `q` a prime that divides `M` (step 7).
2. Every odd prime that divides `M` divides the size (step 8).
3. Neither `A` nor `L` lies in one class modulo a prime `q` that divides `M` (step 9). If `L` does, move it so that
   `L = q L'`. Then `A`, read modulo `p M / q`, keeps its size and has the spectrum `L'`. The sums over `A_i` at two
   frequencies of `L_j` are those of the shorter pair, so they are 0. The same holds with `A` and `L` exchanged.
4. The size can be larger than `M` as far as we know. Then the classes have equal sizes and, when `M` has at most two prime
   factors, `c > p` (steps 4 and 5).

The lengths up to 5,000 with three primes were listed with the steps known for Fuglede's conjecture
(`scripts/fuglede_next_lengths.py`), keeping the sizes that have property 2. The list starts at 1440, with both sizes, 60
and 120. Then come 1512 (126), 1584 (132), 1620 (45), 2016 (84, 168), 2160 (60, 75, 90, 180), 2268 (63), 2376 (198). No size of
the list is larger than `M`. The lengths where no odd
prime occurs once, such as 1800, are outside this note.

The size patterns that the equations leave with some `r_ij ≥ 1`, for the classes modulo `p` of `A` and `L`, not counting the
exchange of `A` and `L`. No class of `A` or `L` is larger than the bound, from `card_class_le`:

| Length, size, `p` | bound | patterns | both sides equal | one side equal | none |
|---|---:|---:|---:|---:|---:|
| 1440, 60, 5 | 36 | 127 | 1 | 99 | 27 |
| 1440, 120, 5 | 72 | 1,351 | 1 | 948 | 402 |
| 1620, 45, 5 | 36 | 57 | 1 | 50 | 6 |
| 2016, 84, 7 | 36 | 111 | 1 | 104 | 6 |
| 2160, 75, 5 | 27 | 73 | 1 | 72 | 0 |

With both sides equal, `c = m + p r` for one number `r`: on 1440 pulses, `(m, r)` is (7, 1) or (2, 2) for 60 onsets, and
(19, 1), (14, 2), (9, 3) or (4, 4) for 120.

### 1440 pulses, 60 onsets: the patterns closed by computer

The pair counts of `scripts/fuglede_pair_clauses.py`, which closed 1008, were run with the class sizes modulo 5 added, for each
pattern of the table and for the two orders of its sides (only `A` is supposed not to tile). A solver chooses the orders that
occur, a linear program in floating point refutes the choice, and so on. Nothing here is an exact proof yet.

**The conditions as they were are not enough.** For five patterns, choices of orders were found that they do not refute. One is `A`
with classes (18, 18, 18, 3, 3) and `B` with (24, 24, 4, 4, 4), where the orders 80 and 160 occur on `B`. It is a weakness of the
conditions, not a shape to look for: by the rule below, the class sizes of `A` would then be equal modulo 4, and 18 and 3 are not.
Every one of these choices breaks the rule.

**The condition that was missing.** Let `s` divide `N`, `q` be a prime that does not divide `s`, and `T` a set of exponents. Suppose
that for each divisor `d > 1` of `s` and each `i` in `T`, the order `d q^i` occurs on one side. Then on the other side the sizes of the
classes modulo `s` are all equal modulo `q^t`, `t` the number of elements of `T`. If the orders `q^i`, `i` in `T`, occur too, each of these
sizes is a multiple of `q^t`. Proof: write each class modulo `s` as a polynomial in the part of `q`. At a root of unity of order
`q^i`, the values of these polynomials are a function on the classes modulo `s` whose non-constant Fourier coefficients are 0, so
they are equal. The difference of two of the polynomials is then a multiple of the cyclotomic polynomials of order `q^i`, `i` in `T`,
whose values at 1 are `q`. For one exponent, this is `card_class_modEq`, which is in Lean. The rule was tested on random
true pairs from 60 to 1440 pulses, 10,860 sides for `s = p` and 35,061 cases for general `s`, with no exception.

**With the rule for `s = 5`:**

* The 27 patterns with no equal side are all closed, in the two orders (53 runs).
* Of the 198 runs for the 99 patterns with one equal side, 192 are closed. The rule for all `s` closes two more, (36, 6, 6, 6, 6) with
  (12, 12, 12, 12, 12) in the two orders. Four are left: (24, 24, 4, 4, 4) and (28, 8, 8, 8, 8) with (12, 12, 12, 12, 12), each in the two
  orders. For each, a choice of orders is found that the conditions do not refute, with the rule for all `s` included.
* The pattern with the two sides equal is not refuted either.

So these conditions close 124 patterns of the 127. The three others need finer classes.

**A stronger form of the rule, for finer classes.** Let `q` be a prime, `M` a divisor of `N` that `q` does not divide, `m` a divisor of `M`,
`k ≥ 0`, and `T` a set of exponents larger than `k`. Suppose that the order `d q^i` occurs on one side for each divisor `d` of `M` that
does not divide `m`, and each `i` in `T`. Then, on the other side, two classes modulo `M q^k` that agree modulo `m q^k` have sizes that are
equal modulo `q^t`, `t` the number of elements of `T`. The rule above is `m = 1`, `k = 0`. Proof: write `F_u` for the polynomial of the points of
the class `u` modulo `S = M q^k`, and take `ζ` of order `q^i`. If `ω^S = 1` and `ω^(m q^k) ≠ 1`, the order of `ω ζ` is `d q^i` with `d` dividing `M` and
not `m`, so the sum of the `F_u(ζ) ω^u` is 0. So `F_u(ζ)` depends on `u` modulo `m q^k` only, and the end is the same. Tested on random true
pairs from 72 to 1440 pulses: 66,107 cases, no exception.

**A consequence for 60 on 1440.** Suppose that 80, 160 and two of the orders 2, 4, 8 occur on one side. Then the classes modulo 5 of the other
side have 12 points each. Proof: take `q = 2`, `M = 5`, `m = 1`, `k = 3`, `T = {4, 5}`. For each `j` modulo 8, the five classes modulo 40 that are `j`
modulo 8 have sizes with the same remainder `r_j` modulo 4, and their sum `N_j` is `5 r_j = r_j` modulo 4. So each class modulo 5 has at
least the sum of the `r_j` as its size. Two of the orders 2, 4, 8 on the first side leave only sizes `N_j` for which this sum is at least 12 (checked
on all the remainders). Five sizes of at least 12 with sum 60 are all 12. This refutes the four choices above that have an unequal side.

**With finer classes, the patterns with an unequal side are all closed.** For a choice of orders, look for whole numbers: the sizes of the classes
modulo 60, 90, 120 or 180 of one side. The orders that occur on the other side give linear equations between them, and two classes cannot
both have points if all the orders between them are absent. A solver says whether such sizes exist. All the choices that were left are refuted in this
way, the one with both sides equal included. With this test added to the search, (24, 24, 4, 4, 4) and (28, 8, 8, 8, 8) with
(12, 12, 12, 12, 12) are closed in the two orders. The test never refuted a true pair (159 random pairs on 90 to 1440 pulses, each side at three to
five moduli), and what the search learned was checked on 120 random true pairs of 60 on 1440. What is left is the pattern with both sides equal:
its one choice found before is refuted, but the search for others was stopped after 120 rounds, with no new choice that resists.

The choices of orders that the conditions without finer classes did not refute:

| `A` | `B` | orders on `A` | orders on `B` |
|---|---|---|---|
| (24, 24, 4, 4, 4) | (12, 12, 12, 12, 12) | 4, 6, 8, 9, 12, 18, 36, 48, 80, 160, 288, 360, 480, 720, 1440 | 2, 3, 4, 6, 12, 80, 160, 240, 360, 480, 720 |
| (28, 8, 8, 8, 8) | (12, 12, 12, 12, 12) | 4, 6, 8, 9, 12, 18, 36, 45, 72, 80, 90, 96, 160, 180, 240, 288, 480, 720, 1440 | 2, 3, 4, 6, 12, 80, 160, 240, 360, 480, 720 |
| (12, 12, 12, 12, 12) | (24, 24, 4, 4, 4) | 4, 6, 8, 9, 12, 18, 36, 48, 72, 80, 160, 240, 360, 480, 720, 1440 | 2, 3, 4, 6, 12, 80, 144, 160, 240, 360, 480, 720 |
| (12, 12, 12, 12, 12) | (28, 8, 8, 8, 8) | 4, 6, 8, 9, 12, 18, 36, 48, 80, 160, 360, 480, 720, 1440 | 2, 3, 4, 6, 12, 72, 80, 160, 240, 360, 480, 720 |
| (12, 12, 12, 12, 12) | (12, 12, 12, 12, 12) | 2, 3, 5, 10, 12, 15, 32, 60, 72, 96, 160, 360, 480 | 5, 6, 8, 9, 10, 16, 18, 20, 40, 48, 60, 80, 120, 180, 240, 288, 360, 1440 |

**What an exact proof would cost.** Each run closed without the finer classes was turned into a list of contradictions and of steps that combine them, by
`scripts/fuglede_pair_proof.js`, as for 1008. This was done for 182 of the 247 closed runs; about 16 of the longer runs are among the 65 not
measured. The 182 runs use 2,864 different contradictions, 4,557 steps and 73,631 uses of an earlier step. The longest has 762
contradictions and 8,165 uses; 144 of them need fewer than 5 steps. For comparison, 1008 has 4,835 contradictions, 6,870 steps and 111,878
uses, 1.9 MB of Lean and 71 s of kernel time. An extrapolation for all the closed runs, not a measure: two to four times 1008, so 4 to 8 MB
and 2 to 5 minutes, in separate files. Not tested: whether each of these contradictions has exact multipliers small enough for the Lean checker.
The rule above is in Lean. Still needed there: the inequalities that use the class sizes.

### 1440 pulses, 120 onsets: the patterns with an unequal side

The same program with the rule for all `s`, without the finer classes, closes the 1,350 patterns that have an unequal side, in the two orders
(2,699 runs), in floating point. It starts from the 9,406 contradictions found earlier without class sizes. The pattern with the two sides equal is
not done. The contradictions that do not use that `A` does not tile were tested on 100 random tiling pairs for each size, 60 and 120, with no
exception.

### To resume

The programs are `scripts/fuglede_1440_*.py`. The saved progress (`out/*.pkl`, `out/*.json`, about 20 MB) is not in the repository: the
maintainer keeps it. Without it, the same searches start again from `scripts/fuglede_pair_clauses.py`.

* 60 onsets, both sides equal: `uv run scripts/fuglede_1440_equal_60.py 3600 4` (seconds, workers). It goes on from
  `out/pool60z.pkl` and `out/pool60z_state.json`.
* 120 onsets, both sides equal, not started: `uv run scripts/fuglede_1440_equal_120.py 3600 4`, from `out/pool120.pkl`.
* Lean: the rule and the consequence for 60 on 1440 are done. Next, exact certificates for the runs.

## Checked by computer

All the pairs of these kinds, for `A` and `L` containing 0 (at most 60 spectra for each `A`), have spectral classes: 12, 20,
24, 30 and 42 pulses with sizes from 3 to 10. For 12 on 24, 10 on 30, and 5 and 6 on 60, a part of the rhythms was taken.

On 21 kinds of spectral pairs (lengths 30 to 180, `p` = 3, 5, 7, about 52,000 random pairs made from tiles) the
eigenvalues of the blocks are 0, `1/p` or 1 to 15 decimals, `m = c`, and no eigenvalue 1 occurs. These are lengths where
Fuglede's conjecture is known: the check is on the equations, not on the open statement.

## What is left open

* **The general statement**: all the `r_ij` are 0. It is open for the pairs where neither side repeats or lies in one class
  modulo a prime of `M`, and every odd prime of `M` divides the size. It would settle Fuglede's conjecture on `p q^a r^b` pulses.
* **1440 pulses**, the only length up to 1500 that is left. For 60 and for 120 onsets, the pattern with equal classes modulo 5 on both
  sides is not settled. The patterns with an unequal side are closed only by a search in floating point: there are no exact
  certificates yet, so nothing is proved for them.
* **Dropping the power of 2 when the length has two odd primes.** It is proved with one odd prime. With two, a class can split
  at a level outside `S`, and no replacement was found. It would settle 45 onsets on 1620 pulses, 75 on 2160 and 63 on 2268.
* **No person has read** the arguments of this note or the Lean statements. Lean checks the proofs, not that the
  statements say what is meant.
