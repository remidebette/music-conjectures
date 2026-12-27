# Fuglede's conjecture when one prime is larger than the rest of the length

The argument in full, for the Lean file
`KnownResultsPaperLib/Combinatorics/Additive/SpectralLargePrime.lean`, and
`SpectralPrimeChain.lean` beside it for several large primes. Notation: `ℤ/n` is a pulse
cycle of `n` pulses; the *mask* of a set `X` is the polynomial `X(T) = Σ T^x`; `Φ_d` is the
cyclotomic polynomial of order `d`; a set `X` is spectral with spectrum `Λ` when `|X| = |Λ|` and
`Φ_d` divides `X(T)` for the order `d` of every difference of two elements of `Λ`. (T1) and (T2)
are the conditions of Coven and Meyerowitz; together they give a tiling (E. M. Coven,
A. Meyerowitz, J. Algebra 212 (1999), Thm A p. 2 of arXiv:math/9802122).

## Statement

Say that `n` is *good* when every nonempty spectral set of `ℤ/n` satisfies (T1) and (T2).

**One large prime.** Let `q` be a prime and `M < q`. Suppose that

- (H1) for every prime `p` with `p² ∣ M`, the nonempty spectral sets of `ℤ/pM` satisfy (T1);
- (H2) `M` is good.

Then `qM` is good.

Both hypotheses hold when `M` has at most two prime factors (`SpectralTwoPrimes.lean`). A tile is
spectral when at most two primes are squared in the length. So **Fuglede's conjecture holds on
`M q` pulses for every `M` with at most two prime factors and every prime `q > M`**; `72 q` with
`q > 72` is the case `M = 72`, and the size `6 q` plays no special part. For several large primes,
see "Several large primes" below.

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

**Lemma 3 (equal levels).** Let `X`, `Y` be sets of `ℤ/M` with a common spectrum, `p` a prime
dividing `M`, and suppose (H1) for `p` if `p² ∣ M`, and (H2). Then `Φ_(p^i)` divides `X(T)` if and only if it divides
`Y(T)`, for `p^i ∣ M`, `i ≥ 1`.
*Proof.* If `p² ∤ M`, the only level is `Φ_p`, and by (T1) it divides `X` exactly when `p` divides
`|X| = |Y|`. If `p² ∣ M`, take `X_0 = X` and `X_j = Y` for the other `j`. Then `L` is spectral, of size `p |X|`, and
by (T1) exactly `v_p(|X|) + 1` of the `Φ_(p^i)`, `i ≥ 1`, divide it. One is `Φ_p`; each other one is
`Φ_(p^(i+1)) = Φ_(p^i)(T^p)` with `i ≥ 1`, so `Φ_(p^i)` divides both `X` and `Y`. So at least
`v_p(|X|)` of them divide both. But at most `v_p(|X|)` divide `X`, as each contributes a factor `p`
to `X(1)`, and the same for `Y`. ∎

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

## End of the proof

By Lemma 3 the prime powers `s ∣ M`, `s > 1`, with `Φ_s ∣ X_j` are the same for all `j`; let `Z` be
their set. For `s` in `Z`, `Φ_s ∣ A(T)`; also `Φ_q ∣ A(T)`. By (T1) for `X_0` these account for the
whole of `|A| = q m`: this is (T1) for `A`, and no other `Φ_s` with `s` a prime power divides `A(T)`.
For (T2), let `S` be a set of powers of different primes in `Z`, with product `d`. By (T2), `Φ_d`
divides every `X_j`, so `Φ_d(T^q) = Φ_d Φ_(dq)` divides `A(T)`. ∎

This was for `q ∣ |A|`. If `q` does not divide `|A|` and `q` is odd, the reduction of `A` modulo `M`
is one to one and its image is spectral in `ℤ/M` (`SpectralUnusedPrimePower.lean`), so it satisfies
(T1) and (T2). For `d ∣ M`, `Φ_d` divides the mask of `A` exactly when it divides the mask of the
image; the sizes are the same, so by (T1) `A` has no other prime-power divisor, and (T1) and (T2)
hold for `A`. If `q = 2`, then `M = 1`, and `2` is good.

## Several large primes

The step can be repeated: its conclusion is (H2) for the next one. (H1) has to be carried along.

**Theorem.** Let `M` be a length, `B ≥ 1` a bound for the primes `p` with `p² ∣ M`, and suppose
that `cM` is good for every `c` whose prime factors `p` all have `p² ∣ M`. Let `q_1, …, q_k` be
primes with

    q_j > B^(k-j) · M · q_1 ⋯ q_(j-1)      (j = 1, …, k).

Then `M q_1 ⋯ q_k` is good.

*Proof.* By induction on `k`, prove that `c M q_1 ⋯ q_k` is good for every such `c` when
`q_j > c · B^(k-j) · M · q_1 ⋯ q_(j-1)` for all `j`. For `k = 0` it is the hypothesis. For `k`, put
`N = c M q_1 ⋯ q_(k-1)`; the growth condition for `j = k` is `q_k > N`. `N` is good by induction,
as `B^(k-1-j) ≤ B^(k-j)`. If `p² ∣ N`, then `p² ∣ M`: each `q_j` is larger than the product before
it, so it divides `N` once, and the prime factors of `c` have their square in `M`. So `p ≤ B`,
`pc` is again allowed, `p c B^(k-1-j) ≤ c B^(k-j)`, and `pN` is good by induction. The step applies
to `N` and `q_k`. ∎

- When `M` has at most two prime factors, `cM` has the same ones, so the hypothesis holds. At most
  two primes are squared, so **Fuglede's conjecture holds on `M q_1 ⋯ q_k` pulses** under the
  growth condition. For `M = 72`, `B = 3`: `72 q r` with `q > 216` and `r > 72 q`.
- When `M` is square-free, `B = 1` and the condition is `q_j > M q_1 ⋯ q_(j-1)`. With `M = 1` this
  is Somlai's case of rapidly growing primes.
- The factor `B^(k-j)` is the price of (H1): each step asks for (T1) on a cycle `p` times longer.
- The argument only counts, and uses divisibility by cyclotomic polynomials. It never needs a prime
  to exist in a given residue class, so no form of the Riemann hypothesis would help it.

## The question on 72 pulses

The question left open by the first sketch (do two sets of 6 onsets on 72 pulses with a common
spectrum have the same levels?) is Lemma 3 with `M = 72`. It is proved by hand for every `M` with at
most two prime factors, so no table is needed.

## A weaker growth condition (by hand, not in Lean)

Say that `n` has *common complements* when, for each `Λ`, all the sets of `ℤ/n` with spectrum `Λ`
have one tiling complement in common. If `M` has them and `q > M` is a prime, so does `qM`:

- If `q ∣ |Λ|`, the class `C` above depends on `Λ` only, and is a spectrum of every voice of every
  set with spectrum `Λ`. A common complement of all these voices, placed on the multiples of `q`,
  is a complement of all the sets.
- If `q ∤ |Λ|` and `q` is odd, the images modulo `M` have a spectrum that depends on `Λ` only, and
  the preimage of their common complement serves. If `q = 2`, then `M = 1`.

A length with at most two prime factors has common complements, by Lemma 3 and the standard
complement of Coven and Meyerowitz, which depends only on the levels. So the powers of `B` would go:
`q_j > M q_1 ⋯ q_(j-1)` would be enough, and `72 q r` would need `q > 72` and `r > 72 q` only. This
is a sketch: it is not checked in Lean. It gives spectral implies tile; the converse is as above.

## What this adds to the sources

- **One large prime.** The counting step is Somlai's Prop. 3.2 p. 8, and his remark
  p. 10 says that the argument works wherever the sets with a given spectrum have a common
  complement. For `M = p^a q^b` that follows from Fan and Kiss, arXiv:2612.15147v1, Lemma 3.1 p. 9
  with Cor. 1.4 p. 3. We found no place that puts the two together and states the result.
  What the Lean files add is this case: `M` with repeated primes and at most two prime factors.
- **At most one repeated prime: already known**, with no growth condition (Uyar, Thm A p. 1).
- **Several large primes** adds something only when `M` has two repeated primes outside Uyar's
  inequality (Thm C p. 2), such as `72 = 2³·3²`. It is Somlai's step repeated. For `M`
  square-free, `B = 1` and the condition is his (Thm 1.2 p. 3); otherwise the powers of `B` make it
  stronger than asking each prime to exceed the product before it.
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
| `2^a p q²`, `p < q`, `q > 2^(a-1)` | none found | neither contains the other: Uyar C asks for `q > 2^a`, so it misses 600 and 1176, but has more square-free factors |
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
  (2001), Thm 4.5. We have not checked that step. If it holds as stated, one large prime works for
  every `M` where spectral implies tile.
- A. Uyar, doi:10.5281/zenodo.25109611: Thm A p. 1 (`p^n m`, `m` square-free, no condition); Thm C
  p. 2 (`p^n q^a m`, `p` odd, `p > gcd(2, m) q^(a-1)` for `q` odd, `p > 2^a` for `q = 2`).
  `2³·3²·q` does not satisfy it (`3 > 2³` fails).
- I. Łaba, I. Londner, *Splitting for integer tilings*, IMRN 2025, rnaf090, arXiv:2407.11374:
  Thm 1.2 p. 2, (T2) for tilings with one large prime; Cor. 1.4 p. 3, several. It is about tiles, not spectral sets.
