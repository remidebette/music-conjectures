# Tiles and spectra on a cycle: what the literature gives

For [fuglede-dim-1.md](fuglede-dim-1.md) and [fuglede-720.md](fuglede-720.md). A *tile* is a rhythm with a
complement, that is, a rhythmic canon; it is *spectral* when it has a spectrum. (T1) and (T2) are the two
conditions of E. M. Coven, A. Meyerowitz, J. Algebra 212 (1999), on the prime powers `s` for which `Φ_s` divides
the mask. Pages are those of the arXiv version when one is named.

## The two directions are at different stages

| Statement | State | Source |
|---|---|---|
| (T1) and (T2) ⇒ tile; tile ⇒ (T1) | proved | Coven–Meyerowitz, Thms A and B1, p. 2 |
| tile ⇒ (T2), at most two primes in the size | proved | Coven–Meyerowitz, Thm B2, p. 2 |
| tile ⇒ (T2), length `(pqr)²`, both sizes `pqr` | proved, refereed for odd primes | I. Łaba, I. Londner, arXiv:2106.14044v3, Thm 1.2 p. 3 (odd); arXiv:2207.11809v2, Thm 1.2 p. 3 (even) |
| tile ⇒ (T2), one large prime | preprint | Łaba, Londner, arXiv:2407.11374v1, Thm 1.2 p. 2 |
| **tile ⇒ (T2), every length** | two preprints, two different proofs; a Lean proof goes with the first; **in Lean here** (`CovenMeyerowitzConjecture.lean`) | P. Prajapati, arXiv:2609.22280v1, Thm 1 p. 1, Thm 6 p. 6; Hu, Li, Wang, Wang, Wu, Zhu, arXiv:2609.14026v2, Thm 1.1 p. 2 |
| (T1) and (T2) ⇒ spectral | proved | I. Łaba, J. London Math. Soc. 65 (2002), Thm 1.5(i) p. 3 |
| **tile ⇒ spectral**, every ℤ/N, ℤ, bounded sets of ℝ | follows from the bold line above | Hu et al., Cor. 1.2 p. 2; D. E. Dutkay, C.-K. Lai, arXiv:1301.0814v2, Thm 1.8(ii) p. 4 |
| spectral ⇒ tile, at most two primes in the length | preprints, and Lean here | Song, Wang, arXiv:2611.38476v1, Thm 1 p. 3; Fan, Kiss, arXiv:2612.15147v1, Cor. 1.4 p. 3 |
| a spectral set of ℤ, or of ℝ with measure 1, has a rational spectrum | preprint | X.-Y. Fu, Z.-J. Song, arXiv:2607.19858v1, Thm 1.2 p. 3, Thm 1.3 p. 4 |
| **spectral ⇒ tile, every length** | open | |

From cycles to the line (Dutkay–Lai, Thm 1.3 p. 3): "tile ⇒ spectral" on all ℤ/N, on ℤ and on ℝ are one
statement. "Spectral ⇒ tile" passes from ℝ to ℤ to the cycles; the way back is proved there only if every
spectral set of measure 1 has a rational spectrum. Fu and Song prove just that, so **the conjecture on the line
is now "spectral ⇒ tile" on all the cycles, and nothing else**, if their preprint is right.

**What passes from the cycles to the line, exactly.** Let `A` be a finite set of integers with spectrum `Λ ⊂
ℝ/ℤ`, `0 ∈ Λ`.

- *Rational* (Thm 1.2). The numbers `z = e^(2πiλ)` are roots of the mask of `A`, so algebraic integers. A field
  automorphism keeps the relations `Σ_a (z_j / z_i)^a = 0`, but may move the `z` off the unit circle. Thm 1.1 p.
  3 says that it moves them all to one circle, and `z = 1` stays: so all the conjugates have modulus 1, and `z`
  is a root of unity (Kronecker).
- *One circle* (Thm 1.1, proof pp. 10-13). Sort the `z` by modulus. The functions `sinh(tx) / sinh(Tx)`, `0 < t
  < T`, are positive definite; the Schur product theorem then bounds the outer layer by less than its own
  largest eigenvalue.
- *Then a cycle.* With a common denominator `N` of `Λ`, `A` modulo `N` is spectral in ℤ/N; if it tiles there,
  `A` tiles ℤ. `N` depends on `A` and has no bound: one length settled on the cycles settles no set of the line
  by itself.
- *From ℝ to ℤ.* The spectrum of a set of measure 1 has a whole period `T` (Iosevich, Kolountzakis, 2013); cut
  at the multiples of `1/T`, the set gives almost everywhere `T` integers with the spectrum `Λ/T` (Thm 3.1 p.
  7).

The step to finite sets of integers is short, finite algebra but for the positive definite functions: a
candidate for Lean.

**In dimension two both directions fail**: T. Zhang, arXiv:2607.15632v1, Thm 1.1 p. 2, by two sets of 60 points
in ℤ/60 × ℤ/12 (Thms 3.1 p. 8 and 4.1 p. 12), a tile with no spectrum and a spectral set that does not tile. One
rhythm has several partners without a common spectrum; five layers put them in one set. On a cycle this cannot
happen: the partners of a tile have a common spectrum (`exists_forall_isSpectralPair_of_isTiling`).

## The two proofs of (T2)

Both go by induction on the length `N = p M`, take a prime `p`, and read the two factors on the `p` classes of
the lowest digit in base `p`.

- **Prajapati.** The sums of a class of one factor and a class of the other are 0-1 functions with a rectangle
  rule (Lemma 4 p. 4). Raising to the power `p` modulo `p`, on a quotient of order prime to `p`, forces the
  classes of one factor to be equal there (Lemma 5 p. 5). So classes can be shifted independently, and the
  induction applies to each choice (Thm 6 p. 6). From Coven–Meyerowitz he takes the partition of the prime
  powers between the factors (Lemma 2.1) and, for the converse, Theorems A and B1. Łaba and Londner's proofs are
  not used.
- **Hu et al.** When `Φ_p` divides the mask of the first factor, the slices of the other, each moved by any
  amount, make one common complement of all the slices of the first (Thm 1.3 p. 3). Prime-power zeros pass from
  the slices to the whole (Prop. 4.1 p. 8). They compare the two arguments and call Prajapati's independent. A
  by-product: a tile has a tiling whose period is the least common multiple of its prime powers, at most twice
  its diameter (Cor. 1.4 p. 4).

The argument is a few pages of finite algebra. It is written in Lean here, with the plan of the second article
and two steps of the first: [coven-meyerowitz-t2.md](coven-meyerowitz-t2.md). So "tile ⇒ spectral" is a theorem
for every length, without a hypothesis.

**For canons**: both rhythms of every rhythmic canon, Vuza canons included, satisfy (T1) and (T2), and are
spectral. E. Amiot, Gazette des mathématiciens 106 (2005), p. 14, reduces a canon that is not spectral to a Vuza
canon that is not, and p. 15, Cor. 2, has all periods up to 119. The number of Vuza canons, or a list of them,
does not follow.

## Limits of counting pairs

*A weak complement* of `A` is a function `h ≥ 0` with `h(0) = 1`, Fourier transform `≥ 0`, and `1_A * h = 1`. A
spectral rhythm has one, built from the pair counts of its spectrum. So a proof that uses only these
inequalities, for one of the two sets, proves more than needed: every rhythm with a weak complement would tile.

- With two primes in the length this is true (Fan–Kiss, Thm 1.2 p. 2; for `p q`, also M. Kadir, K. Fan,
  arXiv:2607.02149v2, Thm 1.3 p. 3).
- With three it is false: Fan–Kiss, Thm 1.3 p. 2, have 10,800 elements on 324,000 = 2⁵·3⁴·5³ that do not tile
  and are not spectral.
- **Their construction gives a smaller one: 60 onsets on 1800 = 2³·3²·5² pulses**
  (`scripts/fuglede_weak_complement.py`, exact fractions). In coordinates modulo 4, 9 and 25 let `F₀ = {0,1} ×
  {0,1,2} × 5ℤ/25`, `F₁ = {0,2} × {0,3,6} × {0,…,4}`, and `A = 2F₀ ∪ (2F₁ + 1)`. It has a weak complement
  carried by the even pulses. It does not tile: `Φ₄` and `Φ₈` do not divide its mask, so 4 would divide the size
  30 of a complement. It is not spectral: it has differences of order 2, 4 and 8, so 8 would divide 60.

What rules it out is a divisibility, not an inequality. So on 720 pulses the sizes of the classes and the second
set have to be used. If the Fourier transform of `h` may be negative, less remains: Kiss, Marshall, Matolcsi,
Somlai, arXiv:2611.13593v1, Thm 1.3 p. 2, have a tile of 180 pulses with such a complement that satisfies (T1)
and not (T2).

**(T2) needs whole numbers too.** G. Kiss, I. Londner, M. Matolcsi, G. Somlai, Discrete Analysis 2025:18,
arXiv:2411.03854v3, Thm 1.6 p. 7: on `p⁴ q²` pulses, `p < q < p²` (144, and its multiples, 720 among them), two
functions `f`, `g ≥ 0` with transforms `≥ 0` and `f * g = 1` satisfy (T1) and not (T2). The proof for sets
counts modulo `p`, which functions do not allow.

## Three more facts on tiles

- **Prime-power size.** W. Hu, C. Wang, E. Wang, F. Zhu, arXiv:2611.22849v1: for a tile `A` of `p^k` elements,
  all the tilings of ℤ by `A` are listed and counted (Thm 1.2 p. 2, Cor. 5.3 p. 7), and the periods are the `P
  d`, `d ∣ D`, with `P` and `D` read on the differences of `A` (Thm 1.1 p. 1). For canons: every entry pattern
  of a rhythm of 2, 3, 4, 5, 7, 8 or 9 onsets. Example (p. 6): `{0, 3, 10, 13}` has 64 on 20 pulses, 4 of them
  of period 4.
- **A divisor of two primes without its prime powers.** H. Tan, Y. Zhang, arXiv:2609.06677v1, Prop. 8.1 p. 15:
  with three primes a tile can have `Φ_s ∣ A(X)`, `s` not a prime power, and none of the prime powers of `s`,
  though its primes divide `|A|`; the least length is 180 (30 onsets, `Φ₆` without `Φ₂` and `Φ₃`, p. 16). With
  two primes it cannot (`TilingTwoPrimeDivisor.lean`), so that step of the proof for `p^a q^b` stops there.
- **Products of progressions.** S. Konyagin, I. Łaba, J. Number Theory 103 (2003), arXiv:math/0209204v1: Conj.
  1.3 p. 2 is (T2) for all tiles; it is proved there for irreducible masks (Thm 1.4 p. 2) and for products of `1
  + x^m + … + x^(m(n-1))` (Thm 1.6 p. 3). Fuglede's conjecture is proved for two such factors (Thm 1.5 p. 3).

## Spectral ⇒ tile with three primes: what is stated

| Lengths | Source | 720 = 2⁴·3²·5? |
|---|---|---|
| square-free | Tan, Zhang, arXiv:2610.02218v1, Thm 1.1 p. 3 | no |
| `p^n q r` | T. Zhang, arXiv:2210.15174v2, Thm 1.2 p. 2 | no |
| `p² q r` | G. Somlai, arXiv:1907.04398v3, Thm 1.1 p. 2 | no |
| `p² q² r`, `r > p² q²` | Fallon, Kiss, Mayeli, Somlai, arXiv:2308.16277v4, Thm 1.1 p. 2 | no |
| `p^n m`; `p^n q^a m` with a condition | A. Uyar, doi:10.5281/zenodo.25109611, Thms A, C pp. 1-2 | no: `3 > 2⁴` is false |
| `p^n 2^a m`, `p > 2^(a-1)` | Andersen, doi:10.5281/zenodo.25637946, Thm 6 p. 4 | no: `3 > 2³` is false |
| `ℓ p^a q^b`, no condition on the sizes | J. Liang, doi:10.5281/zenodo.25594049 (24 December 2026), Thm 1 p. 1; preprint, not refereed | claimed: `5·2⁴·3²` |
| `s q^b r^c`, `s` odd | S. Gengorō, doi:10.5281/zenodo.25688499 (27 December 2026), abstract p. 1; preprint, not refereed | claimed: `5·2⁴·3²` |
| `p² q² r²` | S. Gengorō, doi:10.5281/zenodo.25664173 (v5, 26 December 2026), Thm 1.1 p. 1; preprint, not refereed | no (900 is of this form) |

**By the number of onsets, on every cycle.** These preprints, not refereed, claim that all the sets with a given
spectrum tile with one common complement, when their size is:

- a prime power or a product of two primes: J. Liang, doi:10.5281/zenodo.24091806, Thm 1.1 p. 2;
- a number with at most two prime factors: F. Cui, doi:10.5281/zenodo.25177122, Thm 1 p. 1;
- a product of three different primes: J. Liang, doi:10.5281/zenodo.25141657, Thm 1.1 p. 1; F. Cui,
  doi:10.5281/zenodo.25142880, p. 1.

None of them claims "spectral ⇒ tile" for every length.

**A doubtful step.** Fallon et al., Lemma 3.6 p. 10, take a tile of `ℤ/N` for a direct summand in the sense of
S. Pedersen, Y. Wang, Math. Scand. 88 (2001), Def. 1.2 p. 247. That definition asks for `A ⊕ B = {0, …, n-1}` in
the integers, not modulo `n`: `{0, 3}` tiles ℤ/4 and is not one. The lemma may be true; its proof as written
does not cover all tiles. Nothing here uses it.

**What does not carry over from tiles.** The proofs of (T2) begin with a complement, and Łaba and Londner's
reductions too. For a spectral pair, the product of the two masks says nothing at an order that is missing. The
only general tools on this side are those of [fuglede-large-prime.md](fuglede-large-prime.md), the class sizes
of [fuglede-720.md](fuglede-720.md), and deleting an odd prime that does not divide the size (Tan–Zhang, Thm 2.3
p. 6).
