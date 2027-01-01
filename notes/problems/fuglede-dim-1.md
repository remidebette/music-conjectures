# Fuglede's conjecture on the line (Fuglede.FugledeConjecture.variants.dim_1)

| | |
|---|---|
| Id | [Fuglede.FugledeConjecture.variants.dim_1](https://lefttosolve.com/p/Fuglede.FugledeConjecture.variants.dim_1) |
| Lean | formal-conjectures `FormalConjectures/Wikipedia/Fuglede.lean` (pinned commit `9097e2f`), `FugledeConjectureFor 1` |
| Kind | open, with a Lean statement |
| Difficulty | 46/100 |
| Tag | B: rhythmic tiling canons on a pulse cycle (`Clock.lean`) |
| State | about 18 releases since 2026-11-26, open. A reduction R1 is merged with four steps: H1 and H3 proved, H2 and H4 open (both reduced further, see below). The same file says dimension 2 fails both ways (Zhang, arXiv:2607.15632, July 2026, cited in the file) |

## The question

A bounded set of real numbers of positive length is *spectral* when some set of frequencies gives
an orthogonal basis of waves on it (every function on the set is a sum of those waves, with no
redundancy). It *tiles* when copies of it moved along the line cover the line with no overlap.
Fuglede asked whether the two are the same; on the line it is still open.

The site's reduction R1 (merged, by @LongHuynh-vn) turns both directions into questions about
**finite sets in a cyclic group ℤ/L**: tiling sets of the line are, after scaling, unions of
intervals placed on a cycle of L slots. The open core H2: for a finite set A that tiles ℤ/L,
find one spectrum that works for all its tiling partners.

Worked example on ℤ/12. A = {0, 1, 2} tiles: A + {0, 3, 6, 9} hits every slot once. A is also
spectral: its Fourier transform vanishes at 4 and 8, and {0, 4, 8} has all its differences in
{4, 8}, so the three waves of frequencies 0, 4, 8 are orthogonal on A.

## In music

- **Established**: a tiling of ℤ/n by translates of one set is a *rhythmic tiling canon*: one
  rhythm A (onsets on a cycle of n pulses) played by several voices entering at the times B, so
  that every pulse is struck by exactly one voice. Vuza's canons (D. T. Vuza, Perspectives of New
  Music, 1991–93) and their link with Fuglede's conjecture and the Coven–Meyerowitz conditions are
  the subject of work by E. Amiot and M. Andreatta (e.g. Amiot, *Music Through Fourier Space*,
  Springer 2016, §3.2: Conj 3.58 p. 78; p. 79 with Thm 3.60: the direction tile ⇒ spectral holds
  for tiles of good cyclic groups, and in general it holds if and only if it holds for the
  voices of Vuza canons).
- **Established** (same sources): in pitch, A + B = ℤ/12 is a chord and its transpositions that
  fill the chromatic once: the augmented triad and four half steps ({0,4,8} + {0,1,2,3}).
- **Our reading**: the spectrum is a set of "beats" (frequencies of pulse) under which the rhythm
  has no aliasing; a nice way to *hear* it is unclear. Loose.

## For Hearsight

- **Computed here** ([`scripts/fuglede_small.js`](../../scripts/fuglede_small.js), exact integers,
  every subset; enumeration, not proof): on every cycle ℤ/n for n = 2 … 36, the nonempty sets that
  tile and those that are spectral are exactly the same. Tiles, and in brackets tiles up to
  translation: 284 (29) on 12, 795 (56) on 16, 17 972 (770) on 24, 1 118 426 (31 134) on 36.
  On 12 there are **29 tiles up to translation** (sizes: 1 of size 1, 5 of size 2, 6 of size 3,
  8 of size 4, 8 of size 6, 1 of size 12). This agrees with what is known for small cyclic groups
  (the cyclic case is proved for many orders; the site's solved arxiv-2607.26534 proves one family).
- **Figure**: a *canon cycle*: a ring of 12 pulses, the rhythm A in one colour, its entries B; tap
  a pulse to hear the voices; the same figure in pitch is a chord stacked by `Symmetric.stacked`
  until the twelve notes are covered once.
- **Spec**: `Symmetric.lean` already has `stacked chord moves` (Mathlib's pointwise sum A + B on a
  note clock of any size). A tiling is `stacked A B` being a permutation of all n notes; on 12 notes the
  29 tiles (or the list of tilings by a chord) can be stated and checked by `decide`. File:
  `Symmetric.lean`, or a new `Canon.lean`.
- **Keyboard**: on the Exquis, an augmented triad on one row stacked with four half-step moves
  lights every pad of one octave once; same with a diminished seventh and {0, 1, 2}.
- **24 notes**: every tile of ℤ/12 also tiles ℤ/24 (same steps, its moves B taken again 12 steps
  higher), plus new ones. On ℤ/24 = 2³·3 the direction tile ⇒ spectral is known: the size of a
  tile divides 24, so has at most two prime factors (I. Łaba, J. London Math. Soc. 65 (2002),
  Cor 1.6(i) p. 3), and 24 is a good order (Amiot 2016 pp. 78–79). The converse holds on ℤ/24 too
  (order p^n q, next section).

## Spectral ⇒ tile on a cycle ℤ/N: which orders

| Orders | Source | Among 12, 16, 24, 48, 72, 96, 144 |
|---|---|---|
| p^k | I. Łaba, J. London Math. Soc. 65 (2002), Thm 1.5(ii), Cor. 1.6(ii) p. 3; in Lean here, `SpectralPrimePower.lean` | 16 |
| p^n q | R. D. Malikiosis, M. N. Kolountzakis, Discrete Analysis 2017:12, Thm 1.2 p. 2; in Lean here, `SpectralPrimePowerMulPrime.lean`, by steps of the next row | 12, 24, 48, 96 |
| p^n q² | G. Kiss, R. D. Malikiosis, G. Somlai, M. Vizer, Analysis & PDE 13 (2020), Thm 2.5, 2.6 p. 5 of arXiv 1807.02844v3; in Lean here, `SpectralPrimePowerMulPrimeSq.lean` | 12, 24, 48, 72, 96, 144 |
| p^m q^n when p < q and (m ≤ 9 or n ≤ 6), or p^(m-2) < q⁴ | R. D. Malikiosis, Forum Math. Sigma 10 (2022) e23, Thm 1.4 p. 3 | all but 16 |
| p^a q^b, all | preprints: Song, Wang, arXiv:2611.38476v1, Thm 1; Fan, Kiss, arXiv:2612.15147v1, Cor. 1.4 p. 3; in Lean here, `SpectralTwoPrimes.lean`, after Fan and Kiss | all |
| square-free | preprint: Tan, Zhang, arXiv:2610.02218v1, Thm 1.1 p. 3 | none |
| p^n m, m square-free | A. Uyar, doi:10.5281/zenodo.25109611, Thm A p. 1, with a Lean proof (`aliuyar1234/fuglede-cyclic-pnm-lean4`); in Lean here, `SpectralPrimePowMulSquarefree.lean`, by his argument, with his Thm C p. 2 on `p^e q^a m` | 12, 16, 24, 48, 96 |
| p^n q r | T. Zhang, Combinatorica 44 (2024) 393–416, Thm 1.2, p. 2 of arXiv:2210.15174v2; a case of the row above | none (30, 60, 42, 105, 120, …; with q = 2 also 90, 126, 270, …) |
| M m, m square-free, M of at most two prime factors, or 2^a p t² (p ≠ t odd primes, 2^a < 3t); each prime r of m odd, with M < r times the product of the odd primes of M | in Lean here, `SpectralLargePrime.lean`; argument in [fuglede-large-prime.md](fuglede-large-prime.md), after Uyar, Prop. 7 pp. 7-8, and G. Somlai, arXiv:2607.26534v1, Prop. 3.2 p. 8 | none (72 m and 360 m with primes above 24, 180 m above 12, 600 m above 40) |

- **In Lean, elsewhere** (not built here): `kbtit25/fuglede-zp2q2r-lean` (orders p²q²r, so 180 and
  252, both also proved here), `Er1c0v0/fuglede-cyclic-lean` ((pqr)²), `LingYi-Liang/squarefree-fuglede-lean` and
  formal-papers-2026 `arxiv/2610.02218` (square-free), `asim-v/fuglede-z180-formal` (180). None was
  found that states 72 or 144 for every size; both are proved here.
- **The first order outside these families** is 360 = 2³·3²·5, then 504, 540, 600, 720, …
  (`fuglede_small.js --orders 1000`). It depends on what is counted: with articles and preprints on
  paper only, the first is 180 = 2²·3²·5, then 252, 360, 396, …; 180 and 252, of the form p²q²r, rest on
  Lean proofs that are not refereed. 360 has the form p³q²r; Uyar's Thm C (two repeated primes) would
  need 3 > 2³ there, and T. Fallon, G. Kiss, A. Mayeli, G. Somlai, arXiv:2308.16277v4, only treat
  p²q²r with r > p²q².
- **Tile ⇒ spectral** holds for every cyclic order: W. Hu et al., arXiv:2609.14026v2, Thm 1.1 and
  Cor. 1.2, and P. Prajapati, arXiv:2609.22280v1, Thm 1 p. 1 (preprints), who prove (T2) for all tiles.
  Proved in Lean here, `CovenMeyerowitzConjecture.lean`; the argument is in
  [`coven-meyerowitz-t2.md`](coven-meyerowitz-t2.md). What is left of the conjecture on cycles is
  spectral ⇒ tile. What the literature gives: [fuglede-literature.md](fuglede-literature.md).
- **Reach of the enumeration.** Its cost doubles with each pulse: 36 took about a minute, and 48 is
  4096 times that. The zero sets alone do not settle an order: 78 of 256 on 36, 131 of 512 on 48
  and 665 of 2048 on 72 have the numbers a spectral set that does not tile would need. On 36 the
  enumeration shows that no set has them.

## From the three cases to all orders p^a q^b

What the Lean proofs for p^k, p^k q and p^k q² share, where they stop, and how the
proof for all p^a q^b (`SpectralTwoPrimes.lean`) goes past that. In what follows A is
spectral on n = p^a q^b pulses, with spectrum B, and shorter cycles are taken as settled.

**Already proved for every a and b** (in `KnownResultsPaperLib/Combinatorics/Additive/`):

- If B lies in one class modulo p or q, or A repeats after n/p or n/q pulses, a shorter cycle decides
  (`exists_isTiling_of_spectrum_class`, `exists_isTiling_of_periodic`; these need no hypothesis on n).
- Otherwise Φ_n divides the mask of A, and Φ_p and Φ_q divide that of B, so pq divides the number of
  onsets (`cyclotomic_dvd_of_not_class`, `periodic_or_cyclotomic_dvd`).
- If q^b divides the number of onsets, or p^a does (exchange p and q), A tiles
  (`exists_isTiling_of_pow_dvd_card`).

So what is left is a number of onsets with at least one and fewer than a factors p, and at least one and
fewer than b factors q. For b = 1 nothing is left: that is the whole proof for p^k q.

**What b = 2 adds.** Exactly one factor q is missing. Two facts, whether Φ_{p^a} and whether Φ_{p^a q}
divide the mask of A, give four cases. Three of them end at once; in the fourth A and B are both made
q times larger, which supplies the missing factor (`exists_isTiling_of_enlarge`).

**What blocks this method for b ≥ 3.** The first length of this kind is 216 = 2³·3³.

- *More cases.* The facts to know are which of Φ_{p^a}, Φ_{p^a q}, …, Φ_{p^a q^(b-1)} divide the mask of
  A. "All" gives a repetition after n/p, and "none" gives the same contradiction as before. The mixed
  patterns, two for b = 2, are 2^b − 2, and each needs its own argument.
- *More than one missing factor.* One enlargement supplies one factor q. With two or more missing it
  would have to be repeated, and the larger pair must again satisfy what the next enlargement needs.
- *The step that allows the enlargement.* For b = 2, points of B that agree modulo q agree modulo q²
  because Φ_{p^a q} does not divide the mask of A. For b ≥ 3 that says nothing about differences
  divisible by q² and not by q³, and so on.
- *Nothing smaller to test on.* The enumeration stops at 36 pulses, far below 216.

**Two published routes past this**, both preprints:

- Fan, Kiss, arXiv:2612.15147v1, Thm 1.2, replace "spectral" by a weaker property, *pd-tiling*: a
  nonnegative, positive-definite weight in place of the set of entries. It survives deleting one base-q
  digit, so a counterexample gives a smaller one, and no size has to be adjusted. The proof counts
  points in classes, with the four-term relation used here.
- Song, Wang, arXiv:2611.38476v1, Thm 1, start from Malikiosis 2022, Thm 10.9, and use orthogonal
  projections with rational weights, their denominators, and field degrees of roots of unity.

**In Lean** it is the proof of Fan and Kiss that is followed, on tables of numbers indexed by the
exponents of p and q, with no polynomial and no cycle in them. The files, in
`KnownResults/Combinatorics/Additive/` (Mathlib only), and the last one in
`KnownResultsPaperLib/Combinatorics/Additive/`:

| File | What it proves | In the preprint |
|---|---|---|
| `TwoPrimeWeight.lean` | what a weight is; a set with the divisors it asks for is at least as large | §2 |
| `TwoPrimeWeightLevels.lean` | sets with (T1) and (T2) that share a weight have the same levels | Lemma 3.1 |
| `TwoPrimeWeightReduction.lean` | slices modulo p; deleting a determined digit | Lemmas 4.2, 4.4 |
| `TwoPrimeWeightSupport.lean` | the last missing level; every class modulo p q is met | Thm 5.1, Lemma 5.3 |
| `TwoPrimeWeightDigit.lean` | the digit at the first missing level is determined | Thm 6.1 |
| `TwoPrimeWeightGood.lean` | the induction | Thm 1.2, §7 |
| `SpectralTwoPrimes.lean` | a spectrum gives a weight; back to the cycle | Cor. 1.4 |

Two differences with the preprint. It cites a theorem of G. Kiss, I. Łaba, C. Marshall and G. Somlai
(Adv. Math. 494 (2026), 110932) for the divisors Φ_{p^i q^j} of a tile; here that fact is part of what
the induction proves. For tiles it is also proved apart, in `TilingTwoPrimeDivisor.lean`. And Lemma 6.6
is proved with the equal splitting of a node, without the bound on its level.

## State of the reduction R1 on Left to Solve

- H1 and H3 are proved on the site; H2 and H4 are open there, each with further reductions.
- H2 (tile ⇒ one spectrum for all partners) is split into odd and even orders. Open: odd orders
  with every prime squared and both sizes at least 5; (T2) for even orders. **Proved here for every
  order**, on Mathlib alone and with the exponentials written out: `CyclicTiling.exists_common_spectrum_exp` in
  `KnownResults/Combinatorics/Additive/CyclicTilingSpectrum.lean`. Compared with the site on 2026-12-29: H2, its odd
  and even parts and the (T2) step follow as the site states them (the parts checked in Lean 4.37 by a bridge file
  kept out of the repository).
- H4 (spectral ⇒ tile) has two reductions. Open there on 2026-12-29:
  - *From real to cyclic spectra.* **Proved here**: `FiniteSpectrum.exists_cyclic_spectrum`
    (`KnownResults/Analysis/Fourier/FiniteSpectrumCyclic.lean`). The frequencies of a finite spectrum differ by
    rational numbers (`FiniteSpectrumRational.lean`: a Lean proof by vailKAKO merged on the site, after Fu, Song,
    arXiv:2607.19858v1, adapted with credit). Multiply by a common denominator, and by enough to keep the integers
    apart.
  - *Every nonempty spectral set of ℤ/M tiles*, split on the site at M = 300. For M ≤ 300 **proved here**, as
    stated: `TilingCanons.exists_complement_of_le_300` (`FugledeUpToThreeHundred.lean`), from the theorems on at most
    two primes, `p^a m` with `m` square-free, and 180, 252, 300. Above 300 it is the question of the previous
    section, and it is open.
- So the site's whole problem would come down to M > 300. Nothing was sent. A submission is one file on
  Lean 4.33.1 with Mathlib imports only. H2 and the step from real to cyclic spectra need nothing else; M ≤ 300 uses
  PaperLib, which would have to be copied in, with credit.
- An open pull request (89513) proposes the order 180; it had one approval of three and changes
  requested.

## What could be proved here

- The full statement: out of reach (open since 1974).
- H2 for one small L (12, 24) is finite, but needs a decidable form of "spectral" (the mask
  polynomial and which cyclotomic polynomials divide it, the Coven–Meyerowitz route) before
  `decide` can run, and would not close H2.
- Proved: a nonempty rhythm on `p ^ k` pulses tiles exactly when it is spectral
  (`KnownResultsPaperLib/Combinatorics/Additive/SpectralPrimePower.lean`).
- Proved: the same on `p ^ k * q` pulses, `p ≠ q` primes, so on 12, 24, 48 and 96
  (`KnownResultsPaperLib/Combinatorics/Additive/SpectralPrimePowerMulPrime.lean`; the proof,
  not the one of Malikiosis and Kolountzakis, is outlined at the top of the file).
- Proved: the same on `p ^ k * q ^ 2` pulses, so on 36, 72 and 144
  (`KnownResultsPaperLib/Combinatorics/Additive/SpectralPrimePowerMulPrimeSq.lean`, after Kiss,
  Malikiosis, Somlai and Vizer).
- Proved: the same on every cycle whose length has at most two prime factors, so all p^a q^b
  (`KnownResultsPaperLib/Combinatorics/Additive/SpectralTwoPrimes.lean`, after Fan and Kiss). It
  contains the three cases before, whose proofs are shorter.
- Proved: the same on `p ^ a * m` pulses, `m` square-free and prime to `p`, so on 30, 60, 90, 270 and 378
  (`KnownResultsPaperLib/Combinatorics/Additive/SpectralPrimePowMulSquarefree.lean`). Known (Uyar, Thm A,
  a preprint, not refereed, whose argument is followed; T. Zhang, Combinatorica 44 (2024), Thm 1.2, for
  p^n q r; Tan and Zhang, a preprint, for square-free orders). The steps, each in its own file:
  - an odd prime power that does not divide the size is removed (`SpectralUnusedPrimePower.lean`,
    Uyar's Lemma 1 for every power, by induction on the power);
  - a size divisible by the cofactor of `p ^ a` gives a common complement (`SpectralCommonComplement.lean`);
  - otherwise the levels in base p are erased one at a time (Uyar's Lemmas 2-6, `SpectralDigits.lean`,
    `SpectralDigitErasure.lean`), and `C × D` is a complement (his Proposition 7,
    `SpectralDigitTiling.lean`).
  The same file has his Theorem C, on `p^e q^a m`, so 700.
- Proved: on `2^e·p^(n+1)·q` pulses, `p < q` odd primes, a spectral rhythm of `p^n·q` onsets tiles
  (`KnownResultsPaperLib/Combinatorics/Additive/SpectralOddSize.lean`,
  `exists_isTiling_of_card_eq_pow_mul`): 15 on 90 and 180, 21 on 126 and 252, 45 on 270 and 540. The
  size is odd, so modulo 2 the Φ_(2^i d) are powers of Φ_d and one order is missing among the
  differences; a count in classes then gives the entries. Sources: see "Map of the proofs" below.
- Proved: the same on `2^a p q²` pulses, `p ≠ q` odd primes with `2^a < 3 q`, and on `2^a p q³` pulses with
  `2^a < 2 q` (`SpectralTwoPowOddPrimeSq.lean`): so on 36 p, 72 p and 108 p for every prime p > 3 (180, 252,
  360, 504, 540, 756, …), and on 600 and 1176. By the size: an unused prime, a cofactor, the digits, then
  the two theorems of the next line for the sizes `p q` and `2 p q`.
- Proved: two sizes, on lengths with any powers. The sets of `c p` elements of `ℤ/p^a b` when `c < p s` for
  each prime `s` of `c` (`SpectralOneDigit.lean`), and those of `p q r` elements of `ℤ/p^a q^b r^c`
  (`SpectralThreePrimeSize.lean`): the sets with one spectrum have a common complement. After the Lean
  project `Er1c0v0/fuglede-cyclic-lean`; the argument is in [fuglede-large-prime.md](fuglede-large-prime.md),
  "Keeping one digit".
- Proved: the same on `2 p² q²` pulses, `p < q` odd primes, so on 450 (`SpectralTwoPrimeSqPrimeSq.lean`).
- Proved: the same on `4 q² r²` pulses, `q < r` odd primes, so on 900
  (`SpectralFourPrimeSqPrimeSq.lean`). The size `3 r²` (75 on 900) is in `SpectralSaturatedPower.lean`, after
  `Er1c0v0/fuglede-cyclic-lean`.
- **Also computed: 15 onsets on 180, 21 onsets on 252** (before the Lean proof above). Uyar's route needs cofactor
  < p c: on 180, 20 is not below 15 (p = 3), nor 36 (p = 5), and his Theorems B and C do not reach
  180. Three scripts close both by computer: no 15-onset rhythm of ℤ/180 and no 21-onset rhythm
  of ℤ/252 is spectral without tiling ([fuglede-36q.md](fuglede-36q.md)). 180 is known,
  unrefereed elsewhere (`asim-v/fuglede-z180-formal`, `kbtit25/fuglede-zp2q2r-lean`). Up to 300,
  the script leaves also 15 and 45 onsets on 270.
- **270 = 3³·2·5 and 378 = 3³·2·7 are known**: they have the form p^n q r (Zhang, Thm 1.2; Uyar, Thm A).
  **In Lean, every size**, as cases of `p ^ a * m` above. An earlier Lean proof here closed 15 onsets on 270
  and 21 on 378 by trees of 158 and 166 cases on the numbers of pairs; the general theorem replaces it.
  The three steps had settled 15 onsets by computer, and stopped, for 45, at the zero set {3, 9, 10, 30, 90,
  135, 270} ([fuglede-270.md](fuglede-270.md)). Adding `--amgm` to `scripts/fuglede_case_tree.py` (splitting
  on `Φ_d | A` with the AM-GM bound `φ(d) ≤ power A d` whenever `Φ_d ∤ A`, then in
  `SpectralPairCounts.lean`) shrinks `270, 15` from 155 to 94 leaves and `378, 21` from 163 to 77.
- **360 = 2³·3²·5, proved in Lean, every size** (`TilingCanons.fugledeOnClock_threeHundredSixty`): the first
  cyclic order outside the families listed in the table above. The size 30 = 2·3·5 is the case `p q r`
  above. The first Lean proof of that size, replaced since, was a computation: the numbers of pairs of each
  order satisfy linear inequalities (Delsarte, zero-or-two rule, standard-set and evenness bounds,
  reduction modulo a prime, the 6 tiling clauses), and a tree of 22,811 cases on the orders that occur
  closes each case by a combination of them, checked in the kernel (46,640 generated lines, 43 s).
  `scripts/fuglede_tree_export.py` finds the tree and `scripts/fuglede_tree_lean.py` writes it in Lean; the
  Lean files that check it are in commit 3e5fe160. Earlier IP-solver and exact-fraction experiments used
  `scripts/fuglede_pair_counts.py` and `scripts/fuglede_case_tree.py` (21,355 leaves).
- **Five-parameter obstruction on `s^a · r · q^b` pulses (`s ≠ q` primes, `b ≥ 1`,
  `s ∤ r`, `q ∤ r`, `r < q`), proved in Lean** (`SpectralOddSizePow.lean`,
  `TilingCanons.exists_isTiling_of_card_eq_mul_prime_pow`): every spectral set of size
  `r · q^(b-1)` tiles. The case `s = 2`, `b = 2` is `exists_isTiling_of_card_eq_mul_prime_sq`. It is one case of
  `exists_isTiling_of_gcd_ne` (`SpectralOddSize.lean`), the reduction modulo a prime.
- **One complement for all the rhythms with a given spectrum, proved in Lean** for every length with at
  most two prime factors, `p^a m` (`m` square-free), `p^e q^a m` under Uyar's inequality, and the families
  `2^a p q²`, `2^a p q³` and `2 p² q²` above (`SpectralSharedComplement.lean` and the files of these families).
  It is what a starting length needs before square-free factors are added
  ([fuglede-large-prime.md](fuglede-large-prime.md)): so 360 is one.
- For Hearsight in core Lean: "these k sets tile ℤ/12 and no other set does" by `decide` over the
  4096 subsets is realistic; the spectral side needs complex roots of unity, so leave it in Python.

## Map of the proofs

One row per Lean file, in `KnownResultsPaperLib/Combinatorics/Additive/` unless a folder is given. "Taken"
means the argument of the source, rewritten; "adapted", its argument with a changed step or a wider range;
"another proof", a known result proved another way. "Uyar" is A. Uyar, doi:10.5281/zenodo.25109611; "KMSV" is
G. Kiss, R. D. Malikiosis, G. Somlai, M. Vizer, arXiv:1807.02844v3; "Fan–Kiss" is arXiv:2612.15147v1;
"Gengorō" is S. Gengorō, doi:10.5281/zenodo.25019332, v3; "`Er1c0v0`" is the Lean project
`Er1c0v0/fuglede-cyclic-lean` (commit 8c070fe0eb). Uyar, Fan–Kiss, Gengorō and Somlai are preprints.

**Tiles are spectral**

| File | Main declarations | Lengths | Source | Argument |
|---|---|---|---|---|
| `SpectralCanons` | `isSpectral_of_isTiling_of_card_sq_primeFactors_le_two` | at most two squared primes | I. Łaba, I. Londner, arXiv:2106.14042v3, Cor. 6.2 p. 26; I. Łaba, arXiv:math/0010169, Thm 1.5(i) p. 3 | taken, through PaperLib |
| `CovenMeyerowitzConjecture` | `satisfiesT2_of_isTiling`, `covenMeyerowitzConjecture`, `isSpectral_of_isTiling`, `exists_forall_isSpectralPair_of_isTiling` | all | W. Hu et al., arXiv:2609.14026v2, Thm 1.1 p. 2; P. Prajapati, arXiv:2609.22280v1, Thm 6 p. 6; I. Łaba, arXiv:math/0010169, Thm 1.5(i) p. 3 | the plan of the first with two steps of the second; the middle step is ours ([`coven-meyerowitz-t2.md`](coven-meyerowitz-t2.md)) |
| `KnownResults/…/CyclicTilingSpectrum` | `CyclicTiling.exists_common_spectrum`, `exists_common_spectrum_exp` | all | Łaba, Thm 1.5(i) p. 3; Coven, Meyerowitz, J. Algebra 212 (1999), Lemma 2.1 p. 5 | taken, on Mathlib alone; one spectrum for all partners |
| `KnownResults/Analysis/Fourier/FiniteSpectrumRational`, `FiniteSpectrumCyclic` | `FiniteSpectrum.exists_denominator`, `exists_cyclic_spectrum` | the real line to `ℤ/N` | Fu, Song, arXiv:2607.19858v1, Thms 1.1, 1.2; Dutkay, Lai (2014), Thm 1.3(ii) | the first is the Lean proof of vailKAKO, adapted; the second ours, after Dutkay and Lai |
| `TilingTwoPrimeDivisor` | `cyclotomic_dvd_or_dvd_of_isTiling` | two prime factors | G. Kiss, I. Łaba, C. Marshall, G. Somlai, arXiv:2507.11672v2, Thm 1.12 p. 5 | another proof, for tiles only |

**Spectral sets tile: at most two prime factors**

| File | Main declarations | Lengths | Source | Argument |
|---|---|---|---|---|
| `SpectralPrimePower` | `fugledeOnClock_prime_pow` | `p^k` | Łaba, arXiv:math/0010169v2, Thm 1.5(ii), Cor. 1.6(ii) p. 3 | taken |
| `SpectralReduction` | `exists_isTiling_of_spectrum_class`, `exists_isTiling_of_periodic` | to a shorter length | KMSV, Lemma 4.4 p. 12, Prop. 4.8 p. 13 | taken |
| `SpectralCoprimeFactor`, `SpectralCofactorClasses` | `cyclotomic_dvd_class`, `exists_isTiling_of_dvd_card` | `p^k r`, sizes that `r` divides | KMSV, Lemma 6.1 pp. 17-18 (`r = q²`) | adapted to any `r` |
| `SpectralPrimePowerMulPrime` | `fugledeOnClock_prime_pow_mul_prime` | `p^k q` | statement: Malikiosis, Kolountzakis, arXiv:1612.01328v2, Thm 1.2 p. 2; steps: KMSV, as above and Prop. 4.6 p. 13 | another proof, from the steps of KMSV |
| `SpectralPrimePowerMulPrimeSq` | `fugledeOnClock_prime_pow_mul_prime_sq` | `p^k q²` | KMSV, Thms 2.5, 2.6 p. 5 | adapted: a four-term relation replaces Thm 4.9 p. 14 |
| `KnownResults/…/TwoPrimeWeight`, `…Levels`, `…Reduction`, `…Support`, `…Digit`, `…Good` | `TwoPrime.IsWeight.good` | tables for `p^a q^b` | Fan–Kiss, Thm 1.2 p. 2, §§2-7 | taken; Lemma 6.6 adapted |
| `SpectralTwoPrimes` | `fugledeOnClock_of_card_primeFactors_le_two` | all `p^a q^b` | Fan–Kiss, Cor. 1.4 p. 3 | taken |

**Spectral sets tile: the general steps**

| File | Main declarations | Lengths | Source | Argument |
|---|---|---|---|---|
| `SpectralUnusedPrime`, `SpectralUnusedPrimePower` | `exists_isTiling_of_not_dvd_card_pow` | `p^e b`, sizes prime to the odd prime `p` | Uyar, Lemma 1 p. 4 | taken |
| `SpectralCommonComplement` | `complement_pow_mul` | `p^a r`, sizes `r p^j` | Uyar, Prop. 7 pp. 7-8; Coven, Meyerowitz, J. Algebra 212 (1999), Thm A | adapted |
| `KnownResults/Analysis/Matrix/EqualProjections` | `Matrix.EqualProjections.eq_of_sum_le` | | Uyar, Lemma 4 p. 6 | another proof, by the square root of a positive matrix |
| `SpectralLevelMatching`, `SpectralDigits`, `SpectralDigitErasure`, `SpectralDigitTiling` | `hasCommonComplement_of_card_eq_pow_mul` | `p^a b`, sizes `p^v c` with `b < p c` | Uyar, Lemmas 2-6 pp. 5-7, Prop. 7 pp. 7-8 | taken; stated for any `b` with common complements |
| `SpectralSharedComplement` | `HasCommonComplements`, `hasCommonComplement_of_isTiling`, `hasCommonComplements_of_card_primeFactors_le_two` | two prime factors, and one spectrum at a time | the notion: Somlai, arXiv:2607.26534v1, remark p. 10, Uyar, Prop. 7; two prime factors: Fan–Kiss, Lemma 3.1 p. 9 with Cor. 1.4 p. 3 | the step by interleaving: no source found |
| `SpectralOddSize` | `exists_isTiling_of_card_eq_pow_mul` | `2^e p^(n+1) q`, size `p^n q` | Gengorō, Lemmas 4.1, 4.2, Thm 4.3; Uyar, Thm B p. 1 when `2^e < p` | in the source, with an extra count in classes |
| `SpectralOddSizePow` | `exists_isTiling_of_card_eq_mul_prime_pow` | `s^a r q^b`, size `r q^(b-1)`, `r < q` | Uyar, Thm B p. 1, for `s` odd or `2^a < q`; the two steps: Gengorō, Lemmas 4.1, 4.2 | another proof; no source found for `s = 2`, `q < 2^a` |
| `SpectralPairCounts` | `card_class_modEq`, `exists_isTiling_of_pairsGcd_eq_zero` | any | reduction modulo a prime: Uyar §5.2 p. 9 | taken |
| `KnownResults/Analysis/Matrix/TraceCongruence`, `SpectralDigitBlocks` | `Digits.dvd_card_mul_card_child` | `p^a b`, sizes `c p` | `Er1c0v0`, `CubicCut` (`child_cut`); the matrices: Uyar, Lemma 5 p. 6 | statement taken; proof on our matrices, with a statement on traces |
| `SpectralLinks`, `SpectralOneDigit` | `hasCommonComplement_of_card_eq_mul_prime` | `p^a b`, sizes `c p` with `c < p s` for the primes `s` of `c` | `Er1c0v0`, `CubicPosition` (`transfer_test`) and the files it uses | taken |
| `SpectralMiddlePrime`, `SpectralThreePrimeSize` | `hasCommonComplement_of_card_eq_mul_mul` | `p^a q^b r^c`, size `p q r` | `Er1c0v0`, `AllPowers` (`all_powers_common`), `Middle*` | taken |

**Spectral sets tile: three prime factors or more**

| File | Main declarations | Lengths | Source | Argument |
|---|---|---|---|---|
| `SpectralPrimePowMulSquarefree` | `fugledeOnClock_prime_pow_mul_of_squarefree`, `fugledeOnClock_prime_pow_mul_prime_pow_mul` | `p^a m`; `p^e q^a m` under an inequality; `m` square-free | Uyar, Thm A p. 1, Thm C p. 2 | taken |
| `SpectralTwoPowOddPrimeSq` | `fugledeOnClock_pow_two_mul_prime_mul_prime_sq`, `…_pow_three` | `2^a p q²`, `2^a < 3 q`; `2^a p q³`, `2^a < 2 q` | the general steps above; `36 p` is a case of `kbtit25/fuglede-zp2q2r-lean` (`p²q²r`) | put together here; statement not found for the other lengths |
| `SpectralTwoPrimeSqPrimeSq` | `fugledeOnClock_two_mul_prime_sq_mul_prime_sq` | `2 p² q²` | statement: `kbtit25/fuglede-zp2q2r-lean`; the general steps above | another proof, from these steps |
| `SpectralSaturatedPower` | `hasCommonComplement_of_card_eq_prime_mul_pow` | `u^k q² r^n`, size `q r^n` | `Er1c0v0`, `OddPowerCommon` (`odd_saturated`), for `u = 2` | taken |
| `SpectralFourPrimeSqPrimeSq` | `hasCommonComplements_four_mul_prime_sq_mul_prime_sq`, `fugledeOnClock_four_mul_prime_sq_mul_prime_sq` | `4 q² r²` | statement: `Er1c0v0`, `Main` (`common_unitary`); the general steps above | put together here |
| `SpectralLargePrime` | `HasCommonComplements.mul_of_squarefree`, `fugledeOnClock_mul_of_squarefree` | `M m`, primes of `m` above a bound for `M` | the step: Uyar, Prop. 7; the bound that does not grow: `Er1c0v0`, `ReductionBound.squarefree_tail`; primes that grow: Somlai, Prop. 3.2 p. 8, Thm 1.2 p. 3 | in the sources; statement not found for 72 m, 360 m, 600 m |
| `MusicConjectures/Metre/SpectralMoreLengths` | `fugledeOnClock_pow_two_mul_prime_mul_prime_sq_of_lt`, `fugledeOnClock_two_mul_prime_pow_three_mul_prime_sq` | `2^a p q²`, `p < q`, `2^a < 4 q` (1200); `2 p³ q²`, `p < q` (1350) | the general steps above | put together here; statements not found |
| `MusicConjectures/Metre/SpectralOneSizeLeft` | `fugledeOnClock_tenHundredEight`, `fugledeOnClock_tenHundredEighty`, `fugledeOnClock_twelveHundredSixty` | 1008, 1080, 1260 | the general steps above; for the size left, Delsarte's inequalities with certificates (`SpectralPairSteps`) | statements not found |

### Arguments with no source found

The search covers the sources above and those of [fuglede-large-prime.md](fuglede-large-prime.md), "Sources" and
"Lean elsewhere": mostly preprints and public Lean projects, not a systematic review. "Not found" means only that.

- **Interleaving** (`hasCommonComplement_of_isTiling`): sets with a common spectrum, played in turn, form a spectral set
  of a longer cycle; (T1) there shows that they have the same levels, so one complement serves all.
- **The case tree on numbers of pairs** (removed; commit 3e5fe160): Delsarte's inequalities for a set and its
  spectrum together, with the bound from the reduction modulo a prime, closed by certificates that the kernel
  checks. It gave 30 onsets on 360 pulses before the proof without cases.
- **The size `r q^(b-1)` on `2^a r q^b` when `q < 2^a`** (`SpectralOddSizePow`): known steps, used for the orders `q^t`
  only.
- **Other proofs of known results**: equal projections by a square root, the four-term relation for `p^k q²`, the
  mixed divisors of a tile by induction on the length.
- **Statements** put together from known steps: `2^a p q²` for `a ≥ 3` (360, 504, 600, …), `2^a p q³` (540,
  756, …), `72 m`, `360 m`, `600 m`.

### What is missing

The last length left below 1000 was 720 = 2⁴·3²·5, for spectral ⇒ tile with 60 onsets: digits would need `80 < 3·20` or
`144 < 5·12`, one digit `20 < 3·2` or `12 < 5·2`. It is proved in Lean by case trees
(`TilingCanons.fugledeOnClock_sevenTwenty`, [fuglede-720.md](fuglede-720.md)). The sizes that no general step settles are found by
`scripts/fuglede_three_primes.py`.

**The next lengths.** By `scripts/fuglede_next_lengths.py`, a plan check and not a proof, the general steps settle every
size on every other length up to 1500. For 1200 and 1350 `SpectralMoreLengths.lean` puts them together. They leave five
pairs (length, onsets). Three are proved in `SpectralOneSizeLeft.lean`; the two on 1440 pulses stay open:

| Length | Onsets | Orders | Patterns modulo 3 | with (c, c, c) on one side | Remarks |
|---|---|---|---|---|---|
| 720 = 2⁴·3²·5 (proved) | 60 | 30 | 38 | 3 | for comparison |
| 1008 = 2⁴·3²·7 (proved) | 84 | 30 | 84 | 5 | the nearest to 720 |
| 1260 = 2²·3²·5·7 (proved) | 105 | 36 | 121 | 6 | odd size |
| 1440 = 2⁵·3²·5 | 60 | 36 | 38 | 3 | the sizes of 720, with one more binary place |
| 1440 | 120 | 36 | 295 | 13 | |
| 1080 = 2³·3³·5 (proved) | 90 | 32 | not counted | | three places in base 3 and 9 ∣ 90: the class-size equation does not cover it |

A *pattern* is the sizes of the classes modulo 3 of the two rhythms, as in [fuglede-720.md](fuglede-720.md); `c` is a third of the
number of onsets. On 720 the patterns with (c, c, c) on one side held nearly all the cases. To carry the method over,
the class-size equation, proved for 720, has to be stated for `9 b` pulses, and the step that erases a binary place
needs common complements on half the length: for 1440 that is 720, where we have only that the rhythms tile.

**A lighter proof for 1008, 1080 and 1260.** The pair counts of a spectral pair, with no class sizes and no patterns, are
enough for these three. `scripts/fuglede_pair_clauses.py` looks for choices of the orders that occur; linear
inequalities refute each choice, and the smallest part of it that they refute is kept as a *contradiction*, a set of orders
that no spectral pair has. It stops when the contradictions leave no choice. A case tree says the same thing once for each
case; here each contradiction is proved once and used many times.

| Length, onsets | Inequalities | Contradictions with a certificate | Further steps | Uses of earlier steps | Lean file | Kernel check |
|---|---|---|---|---|---|---|
| 1260, 105 | 172 | 1,446 | 1,674 | 21,782 | 0.6 MB | 17 s |
| 1080, 90 | 207 | 3,011 | 3,831 | 54,683 | 1.2 MB | 41 s |
| 1008, 84 | 193 | 4,835 | 6,870 | 111,878 | 1.9 MB | 71 s |

For comparison, the case tree for 30 onsets on 360 pulses had 21,355 cases, and that for 84 on 1008 was stopped at 39,886.
The coefficients of large orders do not fit in the packed numbers, so an inequality is multiplied by a fraction and rounded up.

**One statement for all the lengths `p q^a r^b`**, `p` an odd prime: [fuglede-single-prime.md](fuglede-single-prime.md).

**The ideas tried, alive and dead**, with a condition on pairs of onsets that gives a tiling: [fuglede-ideas.md](fuglede-ideas.md).

**1440 pulses.** The same counts leave choices of orders for 60 and 120 onsets (`scripts/fuglede_pair_counts.py`, a solver's
answer), as for 60 on 720, so class sizes are needed. The certificates of 720 do not carry over to `2^a · 45` pulses for free:
in the three hard patterns 62 % to 65 % of the literals name an order divisible by 16, the exact power of 2.

- **All lengths at once** stays open: every theorem here asks for few squared primes or for an inequality between the primes.
- **The real line.** The reduction R1 above also asks that real spectra be replaced by cyclic ones (H4), and that a tile
  have one spectrum for all its partners (H2). Both have Lean proofs here (`FiniteSpectrumCyclic`,
  `CyclicTilingSpectrum`, in the table "Tiles are spectral"). What is left of R1 is spectral ⇒ tile on every cycle.

## Not verified

- Zhang's dimension-2 counterexamples (arXiv:2607.15632) and the agents' notes on R1 were not
  checked.
- The preprints and the outside Lean proofs in the table of orders were not checked, except Fan and
  Kiss on spectral sets for two primes, proved here.
