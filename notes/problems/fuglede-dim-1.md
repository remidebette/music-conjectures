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
| p^n m, m square-free | A. Uyar, doi:10.5281/zenodo.25109611, Thm A p. 1, with a Lean proof (`aliuyar1234/fuglede-cyclic-pnm-lean4`) | 12, 16, 24, 48, 96 |
| p^n q r | T. Zhang, Combinatorica 44 (2024) 393–416, Thm 1.2, p. 2 of arXiv:2210.15174v2; a case of the row above; in Lean here for q and r odd, `SpectralThreePrimes.lean`, by Uyar's Lemma 1 p. 4 for a prime once in the order and a count of the classes modulo the cofactor | none (30, 60, 42, 105, 120, …; with q = 2 also 90, 126, 270, …) |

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
- **Tile ⇒ spectral** for every cyclic order is claimed in the preprint W. Hu et al.,
  arXiv:2609.14026v2, Thm 1.1 and Cor. 1.2.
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

- H1 and H3 are proved; H2 and H4 are open, each with further reductions.
- H2 (tile ⇒ one spectrum for all partners) is split into odd and even orders. Open: odd orders
  with every prime squared and both sizes at least 5; (T2) for even orders.
- H4 (spectral ⇒ tile) has two reductions. Open: from real to cyclic spectra, and "every nonempty
  spectral set of ℤ/M tiles", the question of the previous section for all orders at once.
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
- Proved: the same on `p ^ a * q * r` pulses, three different primes with `q` and `r` odd, so on
  30 and 60 (`KnownResultsPaperLib/Combinatorics/Additive/SpectralThreePrimes.lean`). Known
  (T. Zhang, Combinatorica 44 (2024), Thm 1.2, for p^n q r; also Uyar, Thm A, and Tan and
  Zhang for square-free orders, both preprints). Two steps, each in its own
  file: an odd prime once in the order and prime to the size is removed (`SpectralUnusedPrime.lean`,
  Uyar's Lemma 1 for `n = 1`), and a size divisible by the cofactor of `p ^ a` gives (T1) and (T2)
  (`SpectralCofactorClasses.lean`).
- Proved: the same on 90 = 2·3²·5 pulses (`KnownResultsPaperLib/Combinatorics/Additive/
  SpectralNinety.lean`, `fugledeOnClock_ninety`). Known: 90 has the form p^n q r (Zhang,
  Combinatorica 44 (2024), Thm 1.2). The proof follows Uyar instead (§§3-4 pp. 5-8, a preprint,
  not refereed), for two base-p digits:
  - an odd prime power that does not divide the size is removed (`SpectralUnusedPrimePower.lean`,
    Uyar's Lemma 1 for every power, by induction on the power): every size of 90 but 15;
  - 15 onsets: p = 3, k = 3·5, cofactor 10 < 15. Level 1 belongs to exactly one member of the
    pair (Lemmas 2-3); the sums over a class of frequencies are then equal on each block (Lemmas
    4-5, `KnownResults/Analysis/Matrix/EqualProjections.lean`); a digit is erased (Lemma 6), and two onsets that a
    complement C_J × {0, 5} could make collide stay in one spectral set of ℤ/10 (Proposition 7):
    `SpectralTwoDigits.lean`, `SpectralTwoDigitsTiling.lean`.
- Proved: on `2^e·p^(n+1)·q` pulses, `p < q` odd primes, a spectral rhythm of `p^n·q` onsets tiles
  (`KnownResultsPaperLib/Combinatorics/Additive/SpectralOddSize.lean`,
  `exists_isTiling_of_card_eq_pow_mul`): 15 on 90 and 180, 21 on 126 and 252, 45 on 270 and 540. The
  size is odd, so modulo 2 the Φ_(2^i d) are powers of Φ_d and one order is missing among the
  differences; a count in classes then gives the entries. No source is known to us for this argument.
- Proved: the same as for 90 on 180 = 2²·3²·5 and 252 = 2²·3²·7 pulses (`SpectralOneHundredEighty.lean`,
  `fugledeOnClock_oneHundredEighty`, `fugledeOnClock_twoHundredFiftyTwo`): 3q onsets by the previous
  line, 6q by the route of 90 with cofactor 4q < 6q and two entries of ℤ/4q. Lean proofs of both
  orders exist elsewhere (see the table of orders).
- **Also computed: 15 onsets on 180, 21 onsets on 252** (before the Lean proof above). Uyar's route needs cofactor
  < p c: on 180, 20 is not below 15 (p = 3), nor 36 (p = 5), and his Theorems B and C do not reach
  180. Three scripts close both by computer: no 15-onset rhythm of ℤ/180 and no 21-onset rhythm
  of ℤ/252 is spectral without tiling ([fuglede-36q.md](fuglede-36q.md)). 180 is known,
  unrefereed elsewhere (`asim-v/fuglede-z180-formal`, `kbtit25/fuglede-zp2q2r-lean`). Up to 300,
  the script leaves also 15 and 45 onsets on 270.
- **270 = 3³·2·5 is known**: it has the form p^n q r (Zhang, Thm 1.2; Uyar, Thm A). What follows is
  about a proof here. **In Lean, every size** (`SpectralTwoHundredSeventy.lean`,
  `fugledeOnClock_twoHundredSeventy`): 45 onsets by `exists_isTiling_of_card_eq_fortyFive`, 15 by the
  numbers of pairs (`SpectralPairCounts.lean`), in 82 cases. The three steps had settled 15 onsets by
  computer, and stopped, for 45, at the zero set {3, 9, 10, 30, 90, 135, 270}
  ([fuglede-270.md](fuglede-270.md)).
- **378 = 3³·2·7 is known**: same form `p^n q r` (Zhang, Thm 1.2; Uyar, Thm A). **In Lean, every size**
  (`SpectralThreeHundredSeventyEight.lean`, `fugledeOnClock_threeHundredSeventyEight`): 63 onsets by
  `exists_isTiling_of_card_eq_pow_mul` (`SpectralOddSize.lean`), 21 by the numbers of pairs with the
  AM-GM lower bound `power_ge_totient` (`φ(d) ≤ power A d` whenever `Φ_d ∤ A`, in
  `SpectralPairCounts.lean`), in 72 cases. Adding `--amgm` to `scripts/fuglede_case_tree.py` (splitting
  on `Φ_d | A` with the AM-GM bound) shrinks `270, 15` from 155 to 94 leaves and `378, 21` from 163 to 77.
- **360 = 2³·3²·5, proved in Lean, every size** (`SpectralThreeHundredSixtyFull.lean`,
  `TilingCanons.fugledeOnClock_threeHundredSixty`): the first cyclic order outside the families listed
  in the table above. Every size other than 30 is reduced in `SpectralThreeHundredSixty.lean`
  (`fugledeOnClock_threeHundredSixty_of_thirty`, including 60 via `complement_forty`). For 30 onsets,
  the pair-count inequalities (Delsarte, zero-or-two rule, standard-set and evenness bounds from
  `SpectralThreeHundredSixtyBounds.lean`, prime-power level exclusions, and the 6 tiling clauses) are
  closed by a recursive split tree of **22,811 exact integer Farkas certificates** exported by
  `scripts/fuglede_360_tree_export.py`. Each leaf is verified by the Lean kernel via
  `checkLeafDirect` (`SpectralFarkas.lean`, `decide +kernel`, zero `native_decide`) across 8 shards
  (`SpectralThreeHundredSixtyCert/Shard0..7.lean`, sharing 418 `Row` definitions from
  `SpectralThreeHundredSixtyRows.lean` and soundness lemmas from `SpectralThreeHundredSixtySound.lean`),
  assembled into 685 subtrees (`SpectralThreeHundredSixtyFull.lean`, 0 errors, 0 warnings, standard
  axioms only). Earlier IP-solver and exact-fraction experiments used `scripts/fuglede_pair_counts.py`
  and `scripts/fuglede_case_tree.py` (21,355 leaves).
- **600 = 2³·3·5², proved in Lean, every size** (`SpectralSixHundredFull.lean`,
  `TilingCanons.fugledeOnClock_sixHundred`): outside the families listed in the table above. In
  `SpectralSixHundred.lean` (`fugledeOnClock_sixHundred_of_fifteen`), sizes `30` and `60` are
  settled by two-digit erasure and common complements in `ℤ/24` (`complement_twentyFour_six`,
  `complement_twentyFour_twelve`), sizes `45` and `90` are ruled out by `card_dvd_of_twoDigits`
  (yielding a spectral set of size `9` or `18` in `ℤ/24`, contradicting `fugledeOnClock_twentyfour`),
  and all other sizes except `15` are handled by `SpectralUnusedPrimePower`, `SpectralCofactorClasses`,
  and `SpectralTwoPrimes`. For 15 onsets, a single self-contained file (`SpectralSixHundredFull.lean`,
  172 KB, 16 s build, 0 warnings) closes the tree with **75 kernel-verified exact integer Farkas
  certificates** (`decide +kernel`, zero `native_decide`) plus 70 modular contradictions via
  `card_class_modEq` (`mod_impossible`). Standard axioms only.
- **1176 = 2³·3·7², proved in Lean, every size** (`SpectralElevenHundredSeventySixFull.lean`,
  `TilingCanons.fugledeOnClock_elevenHundredSeventySix`): outside the families listed in the table
  above, and the exact twin of `600 = 2³·3·5²` with `7` in place of `5`. In
  `SpectralElevenHundredSeventySix.lean` (`fugledeOnClock_elevenHundredSeventySix_of_twentyOne`),
  sizes `42` and `84` reuse `complement_twentyFour_six` and `complement_twentyFour_twelve` from
  `SpectralSixHundred.lean`, sizes `63`, `105`, and `126` are ruled out by `card_dvd_of_twoDigits`
  (yielding a spectral set of size `9`, `15`, or `18` in `ℤ/24`, contradicting
  `fugledeOnClock_twentyfour`), and all other sizes except `21` are handled by
  `SpectralUnusedPrimePower`, `SpectralCofactorClasses`, and `SpectralTwoPrimes`. For 21 onsets, a
  single self-contained file (`SpectralElevenHundredSeventySixFull.lean`, 373 KB, 45 s build, 0
  warnings) closes the tree with **207 kernel-verified exact integer Farkas certificates**
  (`decide +kernel`, zero `native_decide`) plus modular contradictions via `card_class_modEq`.
  Standard axioms only.
- **Infinite family `2³·3·q²` (every prime `q ≥ 5`), proved in Lean, no case trees**
  (`SpectralOddSizeSq.lean`, `TilingCanons.fugledeOnClock_twentyFour_mul_prime_sq`): supersedes
  the individual Farkas proofs for `600` (`q = 5`) and `1176` (`q = 7`) and covers `2904`, `4056`,
  `6936`, … uniformly. More generally, `exists_isTiling_of_card_eq_mul_prime_sq` proves that on
  `2^a · r · q²` pulses (`r` odd, `q` odd prime, `r < q`, `q ∤ r`), every spectral set of size
  `r · q` tiles: `2 ∤ r · q` removes all `Φ_{2^i}` (`1 ≤ i ≤ a`) from the spectrum `B`, the two
  standard sets `{q^{3-t}, 2, 4, …, 2^a}` (`t = 1, 2`) force `∃ i, Φ_{2^i q} ∣ B` and
  `∃ j, Φ_{2^j q²} ∣ B`, and `card_class_modEq` (`p = 2, s = q²`) makes every class of `B`
  modulo `q²` odd, forcing `q² ≤ r · q`, contradicting `r < q`. All other sizes of `24 · q²` reuse
  `complement_twentyFour_six`, `complement_twentyFour_twelve`, and `card_dvd_of_twoDigits`.
  3.2 s build, 0 warnings, standard axioms only.
- **Three-parameter family `2^a · p · q²` (`a : ℕ`, `p < q` odd primes, `2^a < 2 · q`), proved in
  Lean, no case trees** (`SpectralTwoPowOddPrimeSq.lean`,
  `TilingCanons.fugledeOnClock_pow_two_mul_prime_mul_prime_sq`): supersedes `2³ · 3 · q²` and covers
  all `2³ · p · q²` (`600, 1176, 1960, 2904, 4056, …`), all `2⁴ · p · q²` with `q ≥ 11`, all
  `2⁵ · p · q²` with `q ≥ 17`, etc. Uses `complement_pow_two_mul_odd`, which constructs an explicit
  binary-digit common complement of size `2^(a - j)` in `ℤ/(2^a · r)` from any `a - j` missing
  2-power levels of `Y₀`, together with `exists_isTiling_of_card_eq_mul_prime_sq` (`m = 1`) and
  `card_dvd_of_twoDigits` (non-power-of-two `m ≥ 2`). 5.5 s build, 0 warnings, standard axioms only.
- **Five-parameter obstruction on `s^a · r · q^b` pulses (`s ≠ q` primes, `b ≥ 1`, `r > 0`,
  `s ∤ r`, `q ∤ r`, `r < q`), proved in Lean** (`SpectralOddSizePow.lean`,
  `TilingCanons.exists_isTiling_of_card_eq_mul_prime_pow`): every spectral set of size
  `r · q^(b-1)` tiles. Generalizes `exists_isTiling_of_card_eq_mul_prime_sq` by replacing `2` with
  any prime `s` and `q²` with any prime power `q^b`: `s ∤ r · q^(b-1)` eliminates all `Φ_{s^i}`
  on `B`, the standard sets `{q^(b+1-t), s, …, s^a}` (`1 ≤ t ≤ b`) force `∃ i, Φ_{s^i q^t} ∣ B`,
  and `card_class_modEq` (prime `s`, modulus `q^b`) forces every class of `B` mod `q^b` to be
  nonzero mod `s`, giving `q^b ≤ r · q^(b-1)`, contradicting `r < q`. 3.9 s build, 0 warnings,
  standard axioms only.
- For Hearsight in core Lean: "these k sets tile ℤ/12 and no other set does" by `decide` over the
  4096 subsets is realistic; the spectral side needs complex roots of unity, so leave it in Python.

## Not verified

- Zhang's dimension-2 counterexamples (arXiv:2607.15632) and the agents' notes on R1 were not
  checked.
- The preprints and the outside Lean proofs in the table of orders were not checked, except Fan and
  Kiss on spectral sets for two primes, proved here.
