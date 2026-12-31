# Fuglede's conjecture when the other primes of the length are large enough

The argument in full, for the Lean files `SpectralDigits.lean`, `SpectralDigitErasure.lean`,
`SpectralDigitTiling.lean`, `SpectralDigitBlocks.lean`, `SpectralLinks.lean`, `SpectralOneDigit.lean`,
`SpectralMiddlePrime.lean`, `SpectralPrimePowMulSquarefree.lean` and `SpectralLargePrime.lean` in
`KnownResultsPaperLib/Combinatorics/Additive/`; the property carried along is in
`SpectralSharedComplement.lean`. Notation: `ℤ/n` is a pulse
cycle of `n` pulses; the *mask* of a set `X` is the polynomial `X(T) = Σ T^x`; `Φ_d` is the
cyclotomic polynomial of order `d`; a set `X` is spectral with spectrum `Λ` when `|X| = |Λ|` and
`Φ_d` divides `X(T)` for the order `d` of every difference of two elements of `Λ`. (T1) and (T2)
are the conditions of Coven and Meyerowitz; together they give a tiling (E. M. Coven,
A. Meyerowitz, J. Algebra 212 (1999), Thm A p. 2 of arXiv:math/9802122).

## Statement

Say that `n` has *common complements* when, for each `Λ`, all the nonempty sets of `ℤ/n` with
spectrum `Λ` have one tiling complement in common. (In particular every spectral set tiles.)

**Base.** A length with at most two prime factors has common complements. So have the lengths of
"The lengths with three prime factors" below.

**One more prime.** Write `R(b)` for the product of the odd primes of `b`. Let `p` be an odd prime that
does not divide `b`, with `b < p · R(b)`. If `b` and its factors prime to their cofactor have common
complements, so does `p^e b`, for every `e`.

A tile is spectral when at most two primes are squared in the length. So **Fuglede's conjecture
holds on `M m` pulses**, for `M` with at most two prime factors, to any powers, and `m` square-free and
prime to `M`, when each prime `r` of `m` is odd with `M < r · R(M)`. For `M = 72` this is `72 < 3 r`: so
it holds on `72 m` when the primes of `m` are above 24. See "Adding primes" below.

## Interleaving

For a prime `p` and sets `X_0, …, X_(p-1)` of `ℤ/M`, let `L` be the set of the `j + p x` in `ℤ/pM`,
with `j < p` and `x` in `X_j`: the `p` rhythms are played in turn, one pulse each. Then
`L(T) = Σ_j T^j X_j(T^p)`, and every subset of `ℤ/pM` is of this form.

**Lemma 1.** For any polynomial `F`, `F(T^p)` divides `L(T)` if and only if `F` divides each `X_j`.
*Proof.* One way is clear. For the other, multiply by `T^(p - j)` and keep the exponents that are
multiples of `p`: this turns `F(T^p) G(T)` into a multiple of `F`, and `L` into `T X_j` (for `j = 0`,
no factor is needed). For `F = Φ_d`, prime to `T`, this gives `Φ_d ∣ X_j`. ∎

If `p` divides `d`, then `Φ_d(T^p) = Φ_(dp)(T)`; otherwise `Φ_d(T^p) = Φ_d(T) Φ_(dp)(T)`.

**Lemma 2.** If all the `X_j` have the same spectrum `Λ`, then `L` is spectral in `ℤ/pM`, with
spectrum the set of the `λ + M t`, `λ` in `Λ` and `0 ≤ t < p`.
*Proof.* The sum over `L` at the difference of `λ + M t` and `λ' + M t'` is a sum over `j` of a
number times the sum over `X_j` at `λ - λ'`, which is zero if `λ ≠ λ'`. If `λ = λ'`, it is `|Λ|`
times the sum of the `p`-th roots of unity to the power `t - t' ≠ 0`. ∎

**Lemma 3 (equal levels).** Let `X`, `Y` be nonempty sets of `ℤ/M` with a common spectrum and `p` a
prime dividing `M`, and suppose that the spectral sets of `ℤ/pM` satisfy (T1). Then `Φ_(p^i)`
divides `X(T)` if and only if it divides `Y(T)`, for `p^i ∣ M`, `i ≥ 1`.
*Proof.* Take `X_0 = X` and `X_j = Y` for the other `j`. Then `L` is spectral, of size `p |X|`, and
by (T1) exactly `v_p(|X|) + 1` of the `Φ_(p^i)`, `i ≥ 1`, divide it. One is `Φ_p`; each other one is
`Φ_(p^(i+1)) = Φ_(p^i)(T^p)` with `i ≥ 1`, so `Φ_(p^i)` divides both `X` and `Y`. So at least
`v_p(|X|)` of them divide both. But at most `v_p(|X|)` divide `X`, as each contributes a factor `p`
to `X(1)`, and the same for `Y`. ∎

**Proof of the base.** Let `M` have at most two prime factors. So has `pM` for `p ∣ M`, and the
spectral sets of both satisfy (T1) and (T2) (`SpectralTwoPrimes.lean`). By Lemma 3 all the nonempty
sets with spectrum `Λ` have the same prime-power divisors `Φ_s`. Under (T1) and (T2) the standard
complement of Coven and Meyerowitz completes a set to a tiling, and it depends only on these `s`. ∎

## When two primes are squared

Lemma 3 needs (T1) only for the spectral sets of `ℤ/pM` of size `p |Λ|`, and only for the primes `p`
squared in `M` that divide `|Λ|`: if `p` does not divide the size there is no level, and if `p²` does
not divide `M` the only possible level is `Φ_p`, there exactly when `p` divides the size. So one
spectrum at a time (`hasCommonComplement_of_isTiling`):

**Lemma 4.** Let at most two primes be squared in `M`. If the sets with spectrum `Λ` tile `ℤ/M`, and
the spectral sets of size `p |Λ|` tile `ℤ/pM` for those primes `p`, then the sets with spectrum `Λ`
have a common complement.

Two other steps give one directly, from `Λ` alone:

- *Unused prime.* `M = p^e b`, `p` odd and prime to `b` and to `|Λ|`, and `b` has common complements.
- *Cofactor.* `M = p^a r`, `p` prime to `r`, and `r` divides `|Λ|`: the size is `r p^j`, and `a - j`
  levels of `p` missing in `Λ` give the complement (`complement_pow_mul`).

## The digits in base p

After A. Uyar (preprint, not refereed), Lemmas 2 to 6 pp. 5-7 and Proposition 7 pp. 7-8. Let `p` be an
odd prime that does not divide `b`, `|Λ| = p^v c` with `p ∤ c`, and

    b < p c.

Then, if `b` has common complements, the sets of `ℤ/p^a b` with spectrum `Λ` have one in common.

Let `A` have spectrum `Λ`. A *level* of `A` is a `j`, `1 ≤ j ≤ a`, with `Φ_(p^j) ∣ A(T)`; the same for
`Λ`.

1. *There are `v` levels on each side, and they match.* Each level gives a factor `p` of the size, so there
   are at most `v`. Two elements of `A` that agree modulo `b` differ by the order of a level of `Λ`, so at
   most `p^u` elements of `A` agree modulo `b`, `u` the number of levels of `Λ`: `p^v c ≤ b p^u`. With
   `b < p c` this gives `u = v`. Take now a class of `A` modulo `p^h` and one of `Λ` modulo `p^(a-h)`. The
   matrix `G` of the characters between them satisfies `(G G*)² = |Λ| G G*`. Its norm gives
   `|Λ| ≤ b · M_A · M_Λ`, where `M_A` and `M_Λ` bound how many elements of a class agree modulo `b`; its
   trace shows that `|Λ|` divides the product of the sizes of the two classes. The two together say that `j` is
   a level of `Λ` exactly when `a + 1 - j` is one of `A` (Uyar's Lemma 3). The Lean proof uses this for the
   smallest level of `Λ` only.
2. *Equal children.* Let `j` be the smallest level of `Λ` and `i = a + 1 - j`. Take a class of `Λ` modulo
   `p^(j-1)`; it has `p` classes modulo `p^j`, its children. For two elements of `A` that agree modulo
   `p^i`, the sums of the characters over the `p` children are equal: these sums form `p ≥ 3` positive
   matrices `D_t` with the same `k D_t - D_t²`, `k = |Λ|`, each smaller than `k` and with a sum at most `k`,
   and such matrices are equal (Uyar's Lemma 4, `KnownResults/Analysis/Matrix/EqualProjections.lean`).
3. *Erasure.* Keep the elements of `Λ` whose digit at the place `j` is 0, and in each class of `A` modulo
   `p^(i-1)` one of its classes modulo `p^i`, any one. What is left is again a spectral pair, `p` times
   smaller, and `Λ` has lost the level `j` and no other.
4. After `v` erasures the size is `c`, prime to `p`, and the pair can be read in `ℤ/b`. The set `Λ'` left
   from `Λ` depends on `Λ` only. Let `D` be the common complement for `Λ'` in `ℤ/b`.
5. *The complement.* Let `C` be a set of `p^(a-v)` residues modulo `p^a`, no difference of which has the
   order of a level of `A`: one digit left at 0 for each level. Then `C × D` is a complement of `A`. If
   two elements `x ≠ x'` of `A` collided, `x - x'` would be a difference of `C` modulo `p^a`, so not the
   order of a level; the choices in step 3 can then keep both, and their images in `ℤ/b` would
   collide under `D`. The sizes agree, as `p^v c · p^(a-v) · b/c = p^a b`. ∎

The levels of `A` are read off those of `Λ`, so `C × D` depends on `Λ` only.

**When the condition holds.** An odd prime of `b` that does not divide `|Λ|` is removed first (*unused
prime*). So let all the odd primes of `b` divide `|Λ| = p^v c`. They are not `p`, so `R(b)` divides `c`,
and `b < p · R(b)` gives `b < p c`. This proves "One more prime".

- *`b` square-free*: `b ≤ 2 R(b) < p R(b)`, for every odd `p`. For `p = 2`, either all the primes of `b`
  divide the size, and the *cofactor* step applies, or one is removed. So **all the lengths `p^a m`, `m`
  square-free, have common complements**: Uyar's Theorem A p. 1. So 270 and 378 need no table of cases.
- *`b = q^a m`, `m` square-free and prime to `q`*: `b ≤ gcd(2, m) q^(a-1) R(b)` for `q` odd, so
  `p > gcd(2, m) q^(a-1)` is enough; for `q = 2`, `p > 2^a`. This is Uyar's Theorem C p. 2. An example is
  `700 = 5² · 2² · 7`.

## Keeping one digit

After the Lean project `Er1c0v0/fuglede-cyclic-lean` (commit 8c070fe0eb), rewritten on the coordinates used here. It
settles sizes where `b` is too large for the digits above.

Let `n = p^a b`, `p` odd and prime to `b`, and `|Λ| = c p` with `p ∤ c`. A place `j`, `1 ≤ j ≤ a`, is *linked* for
`A` and `Λ` when two elements `x`, `x'` of `A` have a difference of order `p^j` modulo `p^a`, and the sum of
`χ((x - x') y)` over some class of `Λ` modulo `p^(j-1)` is not 0. At an unlinked place the digit plays no part.

1. *The child cut.* The matrices `D_t` of step 2 above still have the same `k D_t - D_t²` and a sum at most `k`,
   without the condition on `b`. Then their traces are congruent modulo `k = |Λ|`. It follows that `c` divides
   the product of the sizes of a class of `A` modulo `p^(a+1-j)` and of a class of `Λ` modulo `p^j`.
2. *At a linked place* every child of some class of `Λ` is nonempty, since the sums over the children are equal
   and not 0; the same for `A`.
3. *At most one linked place, when `c < p s` for each prime `s` of `c`.* Let `j` be linked, and let `p` divide the
   sizes of all the classes of `A` modulo `p^(a+1-j)`. By 2 some class one step up has all its `p` children nonempty,
   so one child has `u ≤ c` elements. As `p` divides `u` and `u/p < s` for every prime `s` of `c`, `u` is prime to
   `c`; by 1, `c` divides the sizes of all the classes of `Λ` modulo `p^j`. A class of `Λ` modulo `p^(j-1)` with `p`
   nonempty children then holds `p c` elements, so all of `Λ`: no smaller place is linked. If `p` does not divide
   one of those sizes, it divides those of all the classes of `Λ` modulo `p^(j-1)`, as `|Λ|` divides the product of
   the two; the argument then applies to a smaller linked place, with `A` and `Λ` exchanged.
4. *One digit is enough.* Let `j` be the linked place. Replace `Λ` by its digit at the place `j` and its residue
   modulo `b`: a set of `ℤ/pb`. If `A` is read in the same way at the place `a + 1 - j`, the two are
   again a spectral pair. The place `j` can be read on the sizes of the classes of `Λ`, so it depends on `Λ` only.
   A common complement on `p b` pulses, taken back to `n`, is one on `n` pulses.

So **if the sets of `c p` elements on `p b` pulses have common complements, so have those on `p^a b`**. The condition
holds for every prime `c ≠ p`: 15 onsets on 450 = 2·3²·5² go down to 150 pulses, then to 30; those on 540 to 60; 21 on
756 to 84. There the size is a multiple of the cofactor of a power of 2.

**Sizes `p q r`** on `p^a q^b r^c` pulses, `p < q < r`. The digits in base `r` go first, as `p q < r p`. For the middle
prime `q` the condition fails (`p r > q p`), but there is still at most one linked place. Let `j' < j` be the
smallest and the largest, and exchange `A` and `Λ` if needed, so that `q` divides the sizes of the classes of `A`
modulo `q^(b+1-j)`.

- By the child cut `r` divides the sizes of the classes of `Λ` modulo `q^j`, and one class modulo `q^(j-1)` has more
  than `p r` elements.
- For no place `d` with `j' ≤ d < j` are the sizes of the children of every class congruent modulo `p`: `p r` would
  divide the number of elements of `Λ` with each digit at `d`, the large class has one digit there, so some digit
  would be missing; then `p r` divides the sizes at the place `j'`, where a digit would be missing too,
  against 2.
- Take the elements of `A` with a given digit at the place `b + 1 - j`. If two of them agree modulo `r`, their
  characters modulo `p^a r` are orthogonal over `Λ`. Otherwise their difference would have the order of a linked
  place `d < j`, and equal sums of `p^a`-th roots of unity over the children; such sums have numbers of terms
  congruent modulo `p`, as `Φ_(p^i)(1) = p`.
- `p²` does not divide the size, so there are at most `p` of them for each residue modulo `r`: at most `p r` in all,
  and fewer, as the number is a multiple of `q`. Over the `q` digits this gives `|A| < p q r`. ∎

On `p^a q r` pulses the size is a multiple of the cofactor `q r`, and that ends the proof.

## The size `q r^n` on `u^k q² r^n` pulses

After the Lean project `Er1c0v0/fuglede-cyclic-lean` (`odd_saturated`, there for `u = 2`). Let `u`, `q < r` be
different primes, `s = r^n`, `m = q² s`, and let `A` have a spectrum `Λ` of size `q s`. As `u` does not divide the
size, both have at most one element in each class modulo `m`.

1. *Shifts.* If for each `d` that divides `m` and not `q s` some `Φ_(u^i d)` divides `Λ(T)`, then modulo `u` and
   `T^m - 1` the polynomial `Λ(T)` does not change when multiplied by `T^(q s)`: so `Λ` modulo `m` is a union of
   classes modulo `q s`. These `d` are the `q² t` with `t ∣ s`.
2. *If `Λ` modulo `m` is a union of classes modulo `q s`*, each order `d > 1` that divides `q s` is the order of a
   difference of `Λ`: if no two elements in one class modulo `q r^j` were in two classes modulo `r^(j+1)`, `Λ` would
   have at most `q² r^(n-1)` elements, fewer than `q r^n`. So `A` meets each class modulo `q s`, once, and the
   multiples of `q s` are a complement.
3. *If not*, two elements of `A` that agree modulo `s` agree modulo `q`. Otherwise the order `q²` occurs in `A`, and by 1
   some order `q² r^(n-j)`, `j < n`, does not: two elements of one class modulo `r^j` agree modulo `q` or modulo
   `r^(j+1)`. Then a class modulo `r^j` has all its elements equal modulo `q`, or all equal modulo `r^(j+1)`: at most
   `q r^(n-j)` elements, and in the second case at most `q² r^(n-j-1)`, which is fewer. The second case occurs, so
   `|A| < q r^n`. So the multiples `(i q² + j) s` of `s`, `j < q`, are a complement. ∎

`Λ` alone tells 2 from 3, so the complement is a common one.

## The lengths with three prime factors

With these, the following lengths have common complements.

| Length | Sizes not divisible by some odd prime | Other sizes |
|---|---|---|
| `p^a m`, `m` square-free (30, 90, 270, 378, …) | unused prime | digits, or cofactor for `p = 2` |
| `2^a p q²`, `p ≠ q` odd, `2^a < 3 q` (`36 p`, `72 p`, 600, …) | unused prime | multiples of `p q²`: cofactor; `p q` and `2 p q`: keeping one digit; the others, `p q m` with `m ≥ 3`: digits, as `2^a p < q · p m` |
| `2^a p q³`, `p ≠ q` odd, `2^a < 2 q` (`108 p`, …) | unused prime | multiples of `p q³`: cofactor; `p q`: keeping one digit; `p q²`: Lemma 4, with `p q³` onsets on `2^a p q⁴` pulses; the others: digits |
| `2 p² q²`, `p < q` odd (450, 882, …) | unused prime | `p q`: keeping one digit, twice; the others: digits, in base `p` for `p q²` and in base `q` otherwise |
| `4 q² r²`, `q < r` odd (900, 1764, …) | unused prime | `q r`, `3 q r`: one digit in base `r`; `2 q r`: the size `p q r`; `3 r²` when `q = 3`: next section; the others: digits |

Not settled by these steps: 720, for the size 60; it is proved by case trees ([fuglede-720.md](fuglede-720.md)).

A search over every set for 12, 18, 20, 24, 28 and 30 pulses finds the same levels for all the sets with
a common spectrum.

## A shorter argument for one very large prime

When `p = q` is larger than the whole length `M` before it, the class of the spectrum that serves every set
can be found by counting. This is Prop. 3.2 p. 8 of G. Somlai, arXiv:2607.26534v1, stated there for every
`M` and `q > M`. The Lean files used it first; the digits above now cover it, with a weaker condition.

Let `B` be a spectrum of `A` in `ℤ/qM`, `q ∣ |A|`, `|A| = m q`, so `|A| ≥ q > M`. Write `A` as the
interleaving of `q` sets `X_0, …, X_(q-1)` of `ℤ/M`.

1. Two elements of `A` agree modulo `M`, as `|A| > M`; their difference has order `q`, so `Φ_q`
   divides the mask of `B`, and each class of `B` modulo `q` has `m` elements. In the same way each
   `X_j` has `m` elements.
2. Call an element of `B` *alone* if no other element of `B` agrees with it modulo `M`. There are at
   most `M < q` such elements, so some class `C` of `B` modulo `q` has none.
3. Let `b ≠ b'` be in `C`, and `d` the order of `b - b'`, a divisor of `M`. Then `Φ_d ∣ A(T)`. As `b`
   is not alone, some `c ≠ b` in `B` agrees with it modulo `M`, so not modulo `q`; then `c - b'` has
   order `d q`, and `Φ_(dq) ∣ A(T)`. So `Φ_d(T^q) = Φ_d Φ_(dq)` divides `A(T)`, and by Lemma 1 `Φ_d`
   divides every `X_j`.

So the image of `C` in `ℤ/M` is a spectrum of every `X_j`.

The class `C` is chosen from `B` alone, so its image serves for every set with spectrum `B`.

So let `Λ` be nonempty in `ℤ/qM`, `q ∣ |Λ|`, and `D` the common complement in `ℤ/M` for the image of `C`. Then
`qD` is a complement of each set `A` with spectrum `Λ`: an element `j + q y` of `ℤ/qM` is
`(j + q x) + q d`, where `y = x + d` with `x` in `X_j` and `d` in `D`, and the sizes agree.

## Adding primes

"One more prime" gives a length with common complements, so the step repeats. Let `M` have common complements,
with its factors prime to their cofactor, and let `m` be square-free, prime to `M`, each prime `r` of `m` being
odd with `M < r · R(M)`. Then `M m` has common complements.
*Proof.* Let `m = r s`. By induction `M s` has them, and so have its factors prime to their cofactor. As `s` is
odd and square-free, `R(M s) = R(M) s`; so `M s < r · R(M s)` is `M < r · R(M)`: the factor `s` cancels. ∎

The primes of `m` need not grow. When at most two primes are squared in `M`, so it is in `M m`, and **Fuglede's
conjecture holds on `M m` pulses**.

| `M` | `M m`, when the primes of `m` are above |
|---|---|
| 72 | 24 |
| `2^a p t²`, `p ≠ t` odd primes, `2^a < 3 t` | `2^a t` (`36 p`: 12; `72 p` and 360: 24; 600: 40) |

- With `M = 1` this is every odd square-free length, without condition (Tan and Zhang, Uyar).
- At most two primes are squared, so the spectral sets of these lengths also satisfy (T1) and (T2).
- The argument only counts, and uses divisibility by cyclotomic polynomials. It never needs a prime
  to exist in a given residue class, so no form of the Riemann hypothesis would help it.

## The question on 72 pulses

The question left open by the first sketch (do two sets of 6 onsets on 72 pulses with a common
spectrum have the same levels?) is Lemma 3 with `M = 72`. It is proved by hand for every `M` with at
most two prime factors, so no table is needed.

## The common complement and a known criterion

B. Farkas, M. Matolcsi, P. Móra (2006), Prop. 4 p. 5: a set `S` with `|S| = n/|Λ|`, no difference of which is a zero of the transform of `Λ`, is a complement of
every set with spectrum `Λ`. (The condition is due to J. C. Lagarias and S. Szabó, Thm 3.1 p. 5,
for universal spectra.)

- With at most two prime factors, our common complement is an instance (by hand; the Lean proof does
  not go through the criterion). Let `C` be the standard complement for the levels `p^i` of the sets with spectrum `Λ`, and `p^n` the full power of `p` in
  the length. A difference of `C` has an order that is a product of prime powers `p^(n+1-i)`, one
  prime at a time, with `p^i` not a level. By Lemma 3 with the two sides exchanged, `Λ` has the
  levels of the standard spectrum of Łaba, which are the `p^(n+1-i)` with `p^i` a level. So no
  factor of that order is a level of `Λ`, and by `TilingTwoPrimeDivisor.lean` `Φ` of that order does
  not divide `Λ(T)`. A search over all spectral pairs for 8, 12, 18 and 20 pulses agrees.
- The step that adds a prime is not shown to be one: it knows the zeros of the set left from the
  spectrum after the erasures, not those of the whole spectrum.

## What this adds to the sources

- **The digit step** is Uyar's. Read closely, his complement depends only on the spectrum, and it needs
  of `b` only that it has common complements; Somlai's remark p. 10 asks for the same property. This lets
  the step repeat, from any starting length.
- **At most one repeated prime, and two under Uyar's inequality: already known** (Uyar, Thm A p. 1 and
  Thm C p. 2, with a Lean proof of his own). The Lean here is another proof.
- **What we did not find elsewhere**: `M m` for an `M` with two repeated primes outside Uyar's
  inequality, such as `72 m` and `360 m` with the primes of `m` above 24, and `600 m` with primes above 40 (Uyar's
  Theorem C asks for `5 > 2³`, and Andersen's Theorem 6, to have all sizes, for `3 > 5² + 5 - 2`).
- **`M = p^n 2^a` with `p > 2^(a-1)`**, such as 108: Andersen's Thm 6 (3) p. 4, which is unrefereed, has
  `108 r` for `r > 34`; we ask `r > 36`, the same primes. `72` and `216` are outside it (`3 > 4` fails).
- **Several primes.** Somlai (Thm 1.2 p. 3) and Andersen (condition (4)) ask them to grow; here each is
  compared with `M` only. The Lean project of `Er1c0v0` has this too: its `ReductionBound.squarefree_tail`
  adds square-free factors to any length with such a bound, and is used there from `(pqr)²`.
- `36 p m` is covered for large primes by the Lean project of `Er1c0v0` listed below, on `(pqr)² s`.
- **Tile implies spectral** needs no growth here: at most two primes are squared in the length. The
  bound of Łaba and Londner (Thm 1.2 p. 2: the large prime exceeds `M` divided by its radical) would
  not improve these theorems; it would help with three repeated primes.
- **Our proofs:** the interleaving proof of equal levels (Lemma 3), and the Lean proofs for these lengths.
- **Limits.** This compares with the sources below and with the first 50 of 219 arXiv results for
  "Fuglede". The papers that cite Somlai's could not be listed. Most sources are preprints.

## Lean elsewhere

Statements compared at the commit given; nothing was built, and none is a dependency. "Both" means
tile if and only if spectral; "S ⇒ T" means spectral implies tile.

| Project (commit) | Lean, licence | Lengths |
|---|---|---|
| `aliuyar1234/fuglede-cyclic-pnm-lean4` (f37d1a414b) | 4.35.0, Apache-2.0 | Uyar's Theorems A, B, C (below), both |
| `LingYi-Liang/squarefree-fuglede-lean` (3c043465f7) | 4.33.1, MIT | every square-free length, S ⇒ T |
| `Er1c0v0/fuglede-cyclic-lean` (8c070fe0eb) | 4.35.0, Apache-2.0 | `(pqr)²`, and `(pqr)² s` with `s` square-free and all its primes above a fixed bound, for sets of every size, S ⇒ T; `p^a q^b r^n` for sets of size `pqr` |
| `kbtit25/fuglede-zp2q2r-lean` (ac2728e937) | 4.35.0, Apache-2.0 | `p²q²r`, both |
| `kbtit25/fuglede-three-prime-squares-lean` (93b237e1ab) | 4.35.0, CC-BY-4.0 | `p²q²r²`, both |
| `asim-v/fuglede-z180-formal` (9755086eec) | 4.31.0, MIT | 180, both |
| `Moonlight-1210/fuglede-cyclic-blocks` (99515a92b3) | 4.33.1, all rights reserved | partial results |

Our theorems against these:

| Ours | Contained in | Comparison |
|---|---|---|
| `p^a q^b` | none found | Uyar's Theorem C has part of it |
| `p^a m`, `m` square-free; `p^e q^a m` under Uyar's inequality; so 270, 378, 700 | Uyar A, C | the same results |
| `36 q`, `2 p² q²` | `p²q²r` (kbtit25) | theirs is more general |
| `2^a p q²`, `2^a < 3 q`; `2^a p q³`, `2^a < 2 q` | none found, but for `36 p` | neither contains the other: Uyar C asks for `q > 2^a`, so it misses 360, 600 and 1176, but has more square-free factors. Andersen's Thm 6 (not in Lean) asks for `q > 2^(a-1)`, and for all sizes also for `p > q² + q - 2` |
| sizes `c p`, and `p q r` | `Er1c0v0`, `transfer_test`, `all_powers_common` | theirs; rewritten here. That the first covers every prime `c ≠ p`, so 450, 540 and 756, is not pointed out there |
| `M m`, `m` square-free, `M < r · R(M)` for its primes `r` | none found | neither: Uyar A and C have it for `M` with at most one repeated prime or inside the inequality, with no condition on `m`; kbtit25 has `p²q²r`; none for `M = 72` |

A possible replacement: the descent past an odd prime that does not divide the size (Liang's
`automatic_prime_step_descent`, or Uyar's projection) for `SpectralUnusedPrimePower.lean`. None of
these projects uses our Lean version.

## Sources

- G. Somlai, *Fuglede's conjecture on cyclic groups of square-free order: the case of rapidly
  growing prime factors*, arXiv:2607.26534v1: Thm 1.1 and 1.2 p. 3 (square-free lengths),
  Prop. 3.2 p. 8 (the counting step, every length), Remark p. 10.
- S. Fan, G. Kiss, *pd-tilings of cyclic groups with two prime divisors*, arXiv:2612.15147v1: Cor. 1.4 p. 3 (`p^a q^b`), Lemma 3.1 p. 9.
- T. Fallon, G. Kiss, A. Mayeli, G. Somlai, arXiv:2308.16277v4: Thm 1.1 p. 2 (`p²q²r`, `r > p²q²`,
  spectral implies tile). Lemma 3.6 p. 10 states, for every length, that the sets sharing a
  spectrum that tiles have a common complement, from S. Pedersen and Y. Wang, Math. Scand. 88
  (2001), Thm 4.5. If it holds, one large prime works for every `M` where spectral implies tile.
  The step quoted does not give it for every tile: see the next entry.
- S. Pedersen, Y. Wang, *Universal spectra, universal tiling sets and the spectral set conjecture*,
  Math. Scand. 88 (2001), Thm 4.5 p. 255, is about *strongly periodic* sets (Def. 1.2 p. 247):
  multiples of `A + nℤ` where `A` and some `B` have as sums exactly the integers `0, …, n-1`, once
  each. A tile of `ℤ/n` need not be one: `{0, 5}` tiles `ℤ/8`, but `{0, 5} + 8ℤ` has gaps 5 and 3,
  and in a strongly periodic set every gap is a multiple of the smallest. So the lemma needs another
  argument. This is not a counterexample to it: the sets with spectrum `{0, 5}` are the `{x, x+4}`,
  with the common complement `{0, 1, 2, 3}`.
- B. Farkas, M. Matolcsi, P. Móra, *On Fuglede's conjecture and the existence of universal spectra*,
  J. Fourier Anal. Appl. 12 (2006), arXiv:math/0612016v1: Prop. 4 p. 5 (above). Remark 2 p. 5
  states, without a detailed proof, that in a given dimension all spectral sets tile in all finite
  groups if and only if each has a complement common to all its spectra. This compares all groups
  at once; for one length, the common complement is a stronger property than spectral implies tile
  as far as these sources go.
- J. C. Lagarias, S. Szabó, *Universal spectra and Tijdeman's conjecture on factorization of cyclic
  groups*, J. Fourier Anal. Appl. 7 (2001), arXiv:math/0008132v1, Thm 3.1 p. 5.
- D. E. Andersen, *Block-Gram energy quantization and Fuglede's conjecture on ℤ_(p^n 2^a m)*,
  unrefereed preprint, doi:10.5281/zenodo.25637946, Thm 6 p. 4: `p^n 2^a m`, `p > 2^(a-1)`, `m` odd
  and square-free, for most sizes; for all sizes when the primes of `m` grow fast (condition (4)).
- A. Uyar, doi:10.5281/zenodo.25109611: Thm A p. 1 (`p^n m`, `m` square-free, no condition); Thm C
  p. 2 (`p^n q^a m`, `p` odd, `p > gcd(2, m) q^(a-1)` for `q` odd, `p > 2^a` for `q = 2`).
  `2³·3²·q` does not satisfy it (`3 > 2³` fails).
- I. Łaba, I. Londner, *Splitting for integer tilings*, IMRN 2025, rnaf090, arXiv:2407.11374:
  Thm 1.2 p. 2, (T2) for tilings with one large prime; Cor. 1.4 p. 3, several. It is about tiles, not spectral sets.
