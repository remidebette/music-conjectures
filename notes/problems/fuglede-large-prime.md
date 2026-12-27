# Fuglede's conjecture when one prime is larger than the rest of the length

The argument in full, for the Lean file
`KnownResultsPaperLib/Combinatorics/Additive/SpectralLargePrime.lean`, and
`SpectralPrimeChain.lean` beside it for several large primes; the property carried along is in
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
"Starting lengths with three prime factors" below.

**One large prime.** Let `q` be a prime and `M < q`. If `M` has common complements, so does `qM`.

A tile is spectral when at most two primes are squared in the length. So **Fuglede's conjecture
holds on `M q` pulses for every `M` with at most two prime factors, to any powers, and every prime
`q > M`**; `72 q` with `q > 72` is the case `M = 72`. For several large primes, see "Several large
primes" below.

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

## Starting lengths with three prime factors

Lemma 3 needs (T1) only for the spectral sets of `ℤ/pM` of size `p |Λ|`, and only for the primes `p`
squared in `M` that divide `|Λ|`: if `p` does not divide the size there is no level, and if `p²` does
not divide `M` the only possible level is `Φ_p`, there exactly when `p` divides the size. So one
spectrum at a time (`hasCommonComplement_of_isTiling`):

**Lemma 4.** Let at most two primes be squared in `M`. If the sets with spectrum `Λ` tile `ℤ/M`, and
the spectral sets of size `p |Λ|` tile `ℤ/pM` for those primes `p`, then the sets with spectrum `Λ`
have a common complement.

Three other steps give one directly, from `Λ` alone:

- *Unused prime.* `M = p^e b`, `p` odd and prime to `b` and to `|Λ|`, and `b` has common complements.
- *Cofactor.* `M = p^a r`, `p` prime to `r`, and `r` divides `|Λ|`: the size is `r p^j`, and `a - j`
  levels of `p` missing in `Λ` give the complement (`complement_pow_mul`).
- *Two digits.* `M = p² b`, `p` odd and prime to `b`, `b` has common complements, and `|Λ| = p c` with
  `p ∤ c` and `b < p c`. In Uyar's Proposition 7 the complement is `C_J × D`; the free digit `J` and
  the set of `ℤ/b` that `D` serves are both read off `Λ`.

With these, the following lengths have common complements.

| Length | Sizes not divisible by some odd prime | Other sizes |
|---|---|---|
| `p^a q r`, `q` and `r` odd | unused prime | multiples of `q r`: cofactor |
| `p² q s`, `s < p`, `q` odd (90, 126, 198, …) | unused prime | multiples of `p² q`: cofactor; the others: two digits, as `q s < p q` |
| `36 q`, `q > 3` (180, 252, …) | unused prime | multiples of `9 q`: cofactor; `3 q`: Lemma 4, with `9 q` onsets on `108 q` pulses; the others: two digits, as `4 q < 6 q` |
| `2^a p q²`, `p < q` odd, `2^a < 2 q` (600, 1176, …) | unused prime | multiples of `p q²`: cofactor; `p q`: Lemma 4, with `p q²` onsets on `2^a p q³` pulses; the others: two digits, as `2^a p < 2 p q` |

Not settled here: 270 and 378 (the sizes 15 and 21) and 360 (the size 30). Those sizes tile by a tree
of cases that gives a complement for each set, not one for a spectrum. For 270 and 378 a common
complement is expected from Uyar's Theorem A. For 360, Lemma 4 would ask for 90 onsets on 1080 pulses and
60 on 720, which are open here.

A search over every set for 12, 18, 20, 24, 28 and 30 pulses finds the same levels for all the sets with
a common spectrum.

## One class of the spectrum serves for all

This is Prop. 3.2 p. 8 of G. Somlai, arXiv:2607.26534v1, stated there for every `M` and `q > M`.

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

## End of the proof

Let `Λ` be nonempty in `ℤ/qM`, `q > M`, and let `M` have common complements.

- If `q ∣ |Λ|`, the image `Λ'` of the class `C` is a spectrum of every `X_j` of every set `A` with
  spectrum `Λ`. Let `D` be the common complement for `Λ'` in `ℤ/M`. Then `qD` is a complement of
  each `A`: an element `j + q y` of `ℤ/qM` is `(j + q x) + q d`, where `y = x + d` with `x` in `X_j`
  and `d` in `D`, and the sizes agree.
- If `q ∤ |Λ|` and `q` is odd, the reduction of `A` modulo `M` is one to one, and its image has a
  spectrum that depends on `Λ` only (`SpectralUnusedPrimePower.lean`). The preimage of the common
  complement of these images is a complement of each `A`.
- If `q = 2`, then `M = 1`, and the base applies. ∎

## Several large primes

The conclusion is the hypothesis for the next prime, so the step repeats. Let `M` have common
complements and at most two squared primes, and let `q_1, …, q_k` be primes with

    q_j > M · q_1 ⋯ q_(j-1)      (j = 1, …, k).

Then `M q_1 ⋯ q_k` has common complements. Each `q_j` is larger than the product before it, so it
divides the length once: the primes squared in the length are those of `M`, at most two. So
**Fuglede's conjecture holds on `M q_1 ⋯ q_k` pulses**.

- For `M = 72`: `72 q r` with `q > 72` and `r > 72 q`.
- For `M = 180`: `180 r` with `r > 180`. For `M = 600`: `600 r` with `r > 600`.
- With `M = 1` this is Somlai's case of rapidly growing primes, with his condition.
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
- The step from `M` to `qM` is not shown to be one: it knows the zeros of the class `C` of the
  spectrum, not those of the whole spectrum.

## What this adds to the sources

- **One large prime.** The counting step is Somlai's Prop. 3.2 p. 8, and his remark
  p. 10 says that the argument works wherever the sets with a given spectrum have a common
  complement: this is the hypothesis carried along here. For `M = p^a q^b` that follows from Fan and Kiss, arXiv:2612.15147v1, Lemma 3.1 p. 9
  with Cor. 1.4 p. 3. We found no place that puts the two together and states the result.
  What the Lean files add is this case: `M` with repeated primes and at most two prime factors.
- **At most one repeated prime: already known**, with no growth condition (Uyar, Thm A p. 1).
- **`M = p^n 2^a` with `p > 2^(a-1)`**, such as 108: contained in Andersen's Thm 6 (3) p. 4, which is
  unrefereed and asks for less growth (`108 r` for `r > 34`, where we ask `r > 108`). `72` and `216`
  are outside it (`3 > 4` fails).
- **Several large primes** adds something only when `M` has two repeated primes outside Uyar's
  inequality (Thm C p. 2) and Andersen's, such as `72 = 2³·3²`. It is Somlai's step repeated. The
  condition, each prime larger than the length before it, is his (Thm 1.2 p. 3).
- **Starting lengths with three prime factors.** `p^a q r` and `p² q s` add nothing: one repeated
  prime at most, so Uyar's Theorem A has the results. `36 p r` is covered for large `r` by the Lean
  project of `Er1c0v0` listed below, on `(pqr)² s`. For `600 r` we found nothing: Uyar's Theorem C
  asks for `5 > 2³`, and Andersen's Theorem 6, to have all sizes, for `3 > 5² + 5 - 2`.
- **Tile implies spectral** needs no growth here: at most two primes are squared in the length. The
  bound of Łaba and Londner (Thm 1.2 p. 2: the large prime exceeds `M` divided by its radical) is
  weaker than `q > M`, but would not improve these theorems; it would help with three repeated
  primes.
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
| `p^a q r`, `q` and `r` odd | Uyar A | theirs is more general |
| `36 q` | `p²q²r` (kbtit25) | theirs is more general |
| `54 q`, given the size `3 q`; 270 | Uyar A | theirs is more general, with no condition |
| `2^a p q²`, `p < q`, `q > 2^(a-1)` | none found | neither contains the other: Uyar C asks for `q > 2^a`, so it misses 600 and 1176, but has more square-free factors. Andersen's Thm 6 (not in Lean) has the same inequality; for all sizes it also asks for `p > q² + q - 2`, so not `p < q` |
| 360 | none found | |
| `M q`, `q > M` | none found | neither: Uyar A and C have it for `M` with at most one repeated prime or inside the inequality, kbtit25 for `M = p²q²`; none for `M = 72` |
| `M q_1 ⋯ q_k` | none found | neither, in the same way |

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
