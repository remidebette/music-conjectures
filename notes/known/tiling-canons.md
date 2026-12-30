# Rhythmic tiling canons, Vuza canons and the pulse cycle of 72 pulses

Lean: [`KnownResultsPaperLib/Combinatorics/Additive/TilingCanons.lean`](../../KnownResultsPaperLib/Combinatorics/Additive/TilingCanons.lean) (over
PaperLib, rows "on PaperLib" in [README.md](README.md)). Script:
[`scripts/canons.py`](../../scripts/canons.py). Related open problem: Fuglede on the line,
[`notes/problems/fuglede-dim-1.md`](../problems/fuglede-dim-1.md).

## The results and their sources

The summaries below are ours.

| Result | Source | In Lean |
|---|---|---|
| (T1), (T2); Thm A: T1 and T2 give a tiling; B1: a tile meets T1; B2: and T2 when its size has at most two prime factors | E. M. Coven, A. Meyerowitz, J. Algebra 212 (1999) 161–174, doi:10.1006/jabr.1998.7628, arXiv math/9802122, p. 1–2 | PaperLib, all of it, on ℤ and on ℤ/M ([`Defs.lean`](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Combinatorics/IntegerTiling/Defs.lean), [`StandardSet.lean`](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Combinatorics/IntegerTiling/StandardSet.lean), [`Tijdeman.lean`](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Combinatorics/IntegerTiling/Tijdeman.lean), [`IntegerBridge.lean`](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Combinatorics/IntegerTiling/IntegerBridge.lean)); our cyclic summary `tiles_iff_satisfiesT1_and_satisfiesT2` |
| Lemma 1.2: a tiling of ℤ by a finite set is periodic, with period \|A\|·\|B\| (Newman); Newman's bound 2^(max A − min A) | Coven–Meyerowitz p. 3 | PaperLib `Int.exists_pos_periodic_of_isComplement_finset` ([`NewmanTijdeman.lean`](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Combinatorics/IntegerTiling/NewmanTijdeman.lean)); the bound: not looked for |
| A ⊕ B = ℤ/n iff the zero sets of their Fourier transforms cover ℤ/n \ {0} and \|A\|·\|B\| = n | E. Amiot, *Music Through Fourier Space*, Springer 2016, doi:10.1007/978-3-319-45581-5, Prop 3.23 p. 63 (from Prop 3.21, 3.22) | no (PaperLib has the polynomial form `isTiling_iff_card_and_cyclotomic_dvd` and a Fourier side in `RealMask.lean`, not compared) |
| A is periodic iff the support of its Fourier transform lies in a proper subgroup | Amiot 2016, Thm 3.28 p. 67 | no: next step |
| Vuza canons (Def 3.29 p. 68); ℤ/n has one iff n is not p^α, p^α q, p²q², p^α qr (α = 1, 2), pqrs (the row first said p²qr and left out pqr; the Lean `IsHajosOrder` takes divisors, so it always had pqr); bad orders 72, 108, 120, 144, 168, 180 | Amiot 2016, Thm 3.30 pp. 68–69; Amiot, Gazette des mathématiciens 106 (2005) p. 11; F. Jedrzejewski, *On the enumeration of Vuza canons*, arXiv:1304.6609v2, Thm 2 p. 2 (credited to Vuza 1991) and the history p. 1 (the classification is Hajós, Rédei, de Bruijn and Sands's; Sands 1957, Thm 2 p. 69 and Thms 3–5 pp. 74–78, see below); found again by D. T. Vuza, Perspectives of New Music 29(2) (1991), Thm 2.2 p. 33, with no reference to that literature | stated (`HajosSandsClassification`, `SeventyTwoIsSmallest`); 72 bad proved |
| The two Vuza canons of ℤ/72 up to affine maps | Amiot 2016 p. 70 (also p. 67, a misprint there); Gazette 106 p. 10; complete lists for 72 and 108 by Fripertinger (Gazette p. 12) | proved: `isVuzaCanon_seventytwo`, `isVuzaCanon_seventytwo'`, `isVuzaCanon_seventytwo_rhythm'` |
| Jedrzejewski's construction of Vuza canons on n = p₁p₂n₁n₂n₃ | Jedrzejewski, arXiv:1304.6609v2, Thm 12 p. 4 (his own statement: R = (U + V' + {0}) ∪ (U' + V + {1..n₃−1}), a Vuza canon *provided R is not periodic*; proof "direct from Lemma 9 p. 3"); Amiot 2016 p. 69 (an operator garbled there); Gazette p. 11 (slightly different hypothesis) | proved (`jedrzejewskiTheorem12`, [`VuzaConstruction.lean`](../../KnownResultsPaperLib/Combinatorics/Additive/VuzaConstruction.lean)); `R` not periodic when every `nᵢ ≥ 2`, so a Vuza canon with no hypothesis on `R` (`not_isPeriodic_jedrzejewskiEntries`, `isVuzaCanon_jedrzejewski`); the 72 instance (`isVuzaCanon_jedrzejewski_seventyTwo`) |
| Every canon comes from the trivial canon or a Vuza canon by concatenation and duality | Amiot 2016, Prop 3.40 p. 72; Thm 3.41 (de Bruijn) | no |
| λA ⊕ B = ℤ/n for λ invertible mod n | Gazette 106 p. 10, Lemma 4 (which says Vuza had the first proof); Vuza 1991, Thm 2.3 p. 34 (proof in part 4, 31(1) (1993) pp. 286–287); A. D. Sands, Proc. Edinburgh Math. Soc. 22 (1979), Thm 2 p. 20. The general form, λ prime to \|A\| only, is Tijdeman's: Coven–Meyerowitz Lemma 2.2 p. 6 (citing Tijdeman 1995, Thm 1) | PaperLib (Tijdeman's dilation theorem, [`SubgroupReduction.lean`](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Combinatorics/IntegerTiling/SubgroupReduction.lean), [`NewmanTijdeman.lean`](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Combinatorics/IntegerTiling/NewmanTijdeman.lean)) |
| Sands: A ⊕ B = ℤ/N with N = p^a q^b puts A or B in pℤ/N or qℤ/N | Kolountzakis–Matolcsi Thm 5.2 p. 11, crediting A. D. Sands, Proc. Edinburgh Math. Soc. 22 (1979), doi:10.1017/S0013091500027747 (Thm 4 p. 20, from Thm 3 p. 20: one factor does not generate ℤ/N; also Coven–Meyerowitz Lemma 2.4 p. 6. Thm 1 p. 19 is Keller's conjecture for these orders; the paper does not list the good groups) | PaperLib `ZMod.sands_subgroup_of_two_primes` ([`Tijdeman.lean`](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Combinatorics/IntegerTiling/Tijdeman.lean)) |
| T1 and T2 decidable in time polynomial in the diameter; the only non-periodic tilings of ℤ/72 have tiles of 6 and 12 | M. N. Kolountzakis, M. Matolcsi, *Algorithms for translational tiling*, J. Math. Music 3 (2009) 85–97, doi:10.1080/17459730903040899, arXiv 0810.4338, Thm 2.1 p. 5, p. 11 | no |
| T1 and T2 make A spectral | I. Łaba, J. London Math. Soc. 65 (2002) 661–671, doi:10.1112/S0024610702003149, arXiv math/0010169, Thm 1.5(i), Cor 1.6(i) p. 3 | PaperLib proves it on `ZMod M` (`ZMod.isSpectral_of_satisfiesT1_satisfiesT2`, `ZMod.IsTiling.isSpectral_of_satisfiesT2`, [`TileSpectrum.lean`](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Analysis/Fourier/SpectralMeasure/TileSpectrum.lean)); our statement `LabaSpectral` proved from it (`labaSpectral`, through `isSpectral_iff_zmod_isSpectral`: PaperLib's `ZMod.IsSpectral` is ours with the equation of sizes the other way round); which tiles meet T2: `SpectralCanons.lean` (`isSpectral_of_isTiling_of_card_primeFactors_gcd_le_two`) |
| The Vuza papers: the classification of cyclic groups (Thm 2.2 p. 33), a factor of prime-power size forces a periodic factor and conversely (Thm 2.1 p. 33), the construction of non-periodic pairs on every order outside the list (Prop 2.2 p. 34, proof pp. 34–37), a canon on 72 pulses (part 3, Example 7.11 pp. 120–122) | D. T. Vuza, *Supplementary sets and regular complementary unending canons*, Perspectives of New Music 29(2) (1991) 22–49, doi:10.2307/833429; 30(1) (1992) 184–207, doi:10.2307/833290; 30(2) (1992) 102–124, doi:10.2307/3090628 (erratum to part 1 p. 125, doi:10.2307/3090629); 31(1) (1993) 270–305, doi:10.2307/833054 (proofs of Thms 2.1–2.3 in §9, pp. 278–303) | the 72 canon: ours is his Example 7.11 with both voices multiplied by 7 and translated (our computation); the rest not formalised |
| The good-groups theorems themselves | A. D. Sands, Acta Math. Acad. Sci. Hungar. 8 (1957) 65–86, doi:10.1007/BF02025232: Thm 2 p. 69, Thm 3 p. 74 (p²q²), Thm 4 p. 75 (p²qr), Thm 5 p. 78 (pqrs), see the p^k q section; II, 13 (1962) 153–169, doi:10.1007/BF02033634: non-cyclic groups, Thm 7 and the list of all good finite abelian groups p. 169; III, 25 (1974) 279–284, doi:10.1007/BF01886085: Thm 1 p. 281 extends Thm 2 of 1957 to abelian groups with a cyclic p-component | p^k q: proved (`isGoodClock_prime_pow_mul_prime`) |

## Lean efforts found

- **PaperLib v4.36.0**, `Combinatorics/IntegerTiling` (23 modules, about 25,600 lines, read for
  the declarations used): all of Coven–Meyerowitz (T1, T2, Thm A, B1, B2, Lemma 1.2, Lemma 2.1),
  Newman, Tijdeman, Sands for two primes, de Bruijn–Lam–Leung for two primes, Wang's
  decidability for the plane. The (T2) conjecture is stated (`ZMod.CovenMeyerowitzConjecture`);
  it is proved here, in `CovenMeyerowitzConjecture.lean`.
  Nothing on periodic factors, Vuza canons or good groups. Spectral sets are in another folder,
  `Analysis/Fourier/SpectralMeasure/` (`TileSpectrum.lean`): finite spectral pairs on `ZMod M`,
  Łaba's dual spectrum and his theorem that (T1) and (T2) give a spectrum, and the lift of
  tilings and spectra of `ℤ/M` to unions of unit intervals of `ℝ`.
- **formal-conjectures** has Fuglede's conjecture (`FormalConjectures/Wikipedia/Fuglede.lean`,
  pinned `9097e2f`), the Left to Solve problem of [`fuglede-dim-1.md`](../problems/fuglede-dim-1.md).
- **Mathlib, Tau Ceti, formal-conjectures** (main branches searched for Vuza, Hajós,
  Rédei, Coven, Meyerowitz, Keller, spectral sets, tiling canons): nothing on factorisations of
  cyclic groups, periodic factors or Vuza canons. formal-conjectures has Fuglede in ℝⁿ
  (`FormalConjecturesForMathlib/Analysis/Fourier/SpectralSets.lean`, `Wikipedia/Fuglede.lean`) and
  weak tilings, all in Euclidean space, not on a cycle ℤ/n; open PRs there: 8867 (dimension 2), 9470
  (dimension 3 and up), 7745 (periodic tiling conjecture). Mathlib's open tiling PRs (33928, 47032)
  are geometric tilings by tile sets, not group factorisations. Zulip and Left to Solve were not
  searched again (blocked from the cloud; the second Left to Solve scan had no hit for "Vuza").

## Our `IsSpectral` and formal-conjectures' Fuglede statement

formal-conjectures (`FormalConjectures/Wikipedia/Fuglede.lean`, main at 28503fd) states Fuglede in
`ℝⁿ`: a bounded measurable `Ω` of positive volume is spectral (`isSpectral`: some `Λ` makes the
exponentials `e^{2πi⟨λ, x⟩}` an orthogonal basis of `L²(Ω)`) iff it tiles by translation
(`tilesByTranslation`), in `FormalConjecturesForMathlib/Analysis/Fourier/SpectralSets.lean`.
Ours (`IsSpectral`, `FugledeOnClock` in `KnownResultsPaperLib/Combinatorics/Additive/TilingCanons.lean`) is the finite,
cyclic analogue: `A ⊆ ℤ/n` with `|A|` frequencies pairwise orthogonal on `A` (on a finite set,
`|A|` orthogonal characters are a basis, so no completeness clause is needed).

- **How they meet.** For `Ω = A + [0, 1)`, `A` a finite set of integers, tiling `ℝ` is the same as
  `A` tiling `ℤ`, hence (Newman, Coven–Meyerowitz Lemma 1.2) some `ℤ/n`; and (T1), (T2) make `Ω`
  spectral (Łaba 2002, Cor 1.6(i) p. 3). The full reduction of the
  one-dimensional conjecture to cyclic groups is the Left to Solve reduction R1 in
  [`fuglede-dim-1.md`](../problems/fuglede-dim-1.md) (not checked here), and is credited in the
  literature to Dutkay and Lai, "Some reductions of the spectral set conjecture to integers",
  Math. Proc. Cambridge Philos. Soc. 156 (2014).
- **What it would take in Lean.** formal-conjectures pins Lean 4.33.1 and its own Mathlib; ours is
  4.36, so nothing is imported. The bridge `IsSpectral A → isSpectral (A + [0,1))` is in
  PaperLib v4.36.0 for its own `MeasureTheory` notions
  (`MeasureTheory.isSpectralSet_intTileUnion_of_isSpectral`,
  `isTranslationalTile_intTileUnion_of_isTiling`, `TileSpectrum.lean`); comparing those notions
  with formal-conjectures' `isSpectral` and `tilesByTranslation` is not started.
- **No new claim** is made on the open question. Our Lean proves the cyclic form on every
  pulse cycle whose length has at most two prime factors
  (`fugledeOnClock_of_card_primeFactors_le_two`, `SpectralTwoPrimes.lean`), with shorter separate
  proofs for `p^k` (`SpectralPrimePower.lean`), `p^k q` (`SpectralPrimePowerMulPrime.lean`) and
  `p^k q²` pulses (`SpectralPrimePowerMulPrimeSq.lean`), and on some with
  three or more: `p^a m` with `m` square-free, so 90, 270 and 378
  (`SpectralPrimePowMulSquarefree.lean`), 180, 252, 360, 504, 540 and 600
  (`SpectralTwoPowOddPrimeSq.lean`), 450 (`SpectralTwoPrimeSqPrimeSq.lean`), and `M m` when the primes of
  `m` are large enough for `M` (`SpectralLargePrime.lean`). `FugledeOnClock` asks for a nonempty set: the empty one is spectral, with no frequency, and tiles nothing.

## Next steps (not started)

Done (second round): the 72 example (`isVuzaCanon_seventytwo` in
`KnownResultsPaperLib/Combinatorics/Additive/TilingCanons.lean`); Amiot Thm 3.28 in `KnownResults/`
(`KnownResults/Analysis/Fourier/ZModPeriodicSet.lean`); prime-power pulse cycles are good
(`isGoodClock_prime_pow`, through Φ_n and Thm 3.28, not through Sands as first sketched);
Jedrzejewski's canons on 108 and 120 pulses (instances only); the comparison above.

1. Jedrzejewski's construction in general (the existence half of Thm 3.30), after confirming the
   operator in `R`; or Vuza's own construction (part 1, Prop 2.2 p. 34), whose proof includes
   the non-periodicity.
2. Good cycle of order `p^k q` (the next case of the classification; Sands for two primes is in
   PaperLib).
3. A Mathlib-only `isGoodClock_prime_pow` (needs the cyclotomic/Fourier bridge without PaperLib).

## Pulse cycles of `p^k q` pulses

Lean: [`KnownResultsPaperLib/Combinatorics/Additive/GoodClocks.lean`](../../KnownResultsPaperLib/Combinatorics/Additive/GoodClocks.lean),
`isGoodClock_prime_pow_mul_prime` (`IsGoodClock (p ^ k * q)` for distinct primes, `k ≥ 0`), with
`isGoodClock_twelve`, `isGoodClock_twentyFour`, `isGoodClock_fortyEight`, `isGoodClock_eighteen`.
This is item 2 of the next steps above. Item 1 (Jedrzejewski in general) is proved: Thm 12 as
stated, and the non-periodicity of `R` that it assumes, for every `nᵢ ≥ 2` (see "Jedrzejewski's
paper" below); item 3 (a Mathlib-only prime-power case) is not started.

### Sources for this case

- A. D. Sands, *On the factorisation of finite abelian groups*, Acta Math. Acad. Sci. Hungar. 8
  (1957) 65–86, doi:10.1007/BF02025232: p. 65 calls a group good when every factorisation has a periodic factor, and says the
  groups of type `(p^λ, q)` and `(p, q, r)` and their subgroups had already been shown good, and
  every other cyclic group bad (both with a footnote to N. G. de Bruijn, his reference [1], Indag.
  Math. 15 (1953) 258–264, p. 259). Thm 2 p. 69: in a finite cyclic group, if one factor has a
  prime-power number of elements, one of the two factors is periodic; p. 73 notes that `(p^λ)`,
  `(p^λ, q)` and `(p, q, r)` follow at once, crediting the earlier proofs to Hajós, Rédei and de
  Bruijn. §4 proves `(p², q²)` (Thm 3 p. 74), `(p², q, r)` (Thm 4 p. 75) and `(p, q, r, s)`
  (Thm 5 p. 78) good; the first is formalised (`GoodClocksSquares.lean`, below), the other two
  are not. §5 (p. 85) uses de Bruijn's [1]
  Thm 4 p. 263: every subgroup of a good group is good.
- D. T. Vuza, Perspectives of New Music 29(2) (1991), Thm 2.1 p. 33: the same statement as Sands'
  Thm 2, with its converse (a size that is not a prime power has a factorisation with no
  periodic factor on some cycle); proved in part 4, 31(1) (1993), pp. 292–294, with Fourier
  transforms and convolution.
- The list of all good cyclic orders: Amiot 2016, Thm 3.30 p. 69.
- Also: de Bruijn's paper (Sands' [1]). Sands' sequel, doi:10.1007/BF02033634, is about
  non-cyclic groups (see the table).

### The proof (ours; the case split is the one of Sands' Thm 2, pp. 71–73)

Notation: `N = p^k q`; for a set `X ⊆ ℤ/N`, `X(x)` is its mask polynomial and `Φ_d | X` means the
`d`-th cyclotomic polynomial divides it. Amiot's Thm 3.28 (in `KnownResults`) and PaperLib's
bridge between Fourier zeros and cyclotomic factors give: **(P)** `t` is a period of `X` as soon
as `Φ_{N / gcd(ξ, N)} | X` for every `ξ` with `tξ ≠ 0`.

Let `F ⊕ E = ℤ/N`, `k ≥ 1` (`k = 0` is a prime pulse cycle, done before). Since `|F| |E| = N`, `q`
divides only one of them; call the other `F`, so `|F|` divides `p^k`.

1. *`Φ_{p^k} ∤ F` ⇒ `E` repeats after `N/p = p^(k-1) q` pulses.* `q` is prime to `|F|`, so
   `qF ⊕ E = ℤ/N` (Tijdeman, PaperLib), and the mask of `qF` is `F(x^q)` modulo `x^N − 1`.
   `Φ_{p^k} | F(x^q)` iff `Φ_{p^k} | F` (`q ∤ p^k`), and `Φ_{q p^k} | F(x^q)` iff `Φ_{p^k} | F`.
   So neither `Φ_{p^k}` nor `Φ_N` divides `qF`, so both divide `E`. For `ξ` with `(N/p) ξ ≠ 0`,
   `p ∤ ξ`, so `gcd(ξ, N)` is `1` or `q` and `N / gcd` is `N` or `p^k`: (P) applies.
2. *`Φ_{p^k} | F` and `Φ_N | F` ⇒ `F` repeats after `N/p` pulses*: (P) as in 1.
3. *`Φ_{p^k} | F` and `Φ_N ∤ F` ⇒ `E` repeats after `N/q = p^k` pulses.* By induction on `k`
   (the claim `KeyStatement`). For `k = 0` the hypothesis `Φ_1 | F` is impossible (`F(1) = |F|`).
   For `k ≥ 1`, translate so that `0 ∈ F ∩ E`. If `|F| = 1`, `E` is the whole pulse cycle. If `|E| = 1`,
   `|F| = N` does not divide `p^k`. Otherwise Sands' two-prime theorem (Sands 1979, PaperLib)
   puts `F` or `E` inside `pℤ` or `qℤ`:
   - `F ⊆ qℤ`: `F(x) = F'(x^q)` with `F'` the contraction; `Φ_{p^k} | F'(x^q)` gives
     `Φ_{p^k} | F'`, then `Φ_{q p^k} | F'(x^q) = F(x)`: against `Φ_N ∤ F`.
   - `E ⊆ qℤ`: the contraction of `E` tiles `ℤ/p^k` with each slice `F_ν` of `F`, so
     `|E| |F_0| = p^k` and `|F| |E| = q p^k`: `q` divides `|F|`, which divides `p^k`. Impossible.
   - `F ⊆ pℤ`: `F(x) = F'(x^p)`, and `F'` tiles `ℤ/(N/p)` with every slice `E_ν` of `E`
     (subgroup reduction, PaperLib). `Φ_{p·p^(k-1)} | F'(x^p)` gives `Φ_{p^(k-1)} | F'`;
     `Φ_{N/p} | F'` would give `Φ_N | F`; `|F'| = |F|` divides `p^(k-1)` (it divides `N/p` and is
     prime to `q`). By induction every `E_ν` repeats after `p^(k-1)` pulses of `ℤ/(N/p)`, so
     `E` repeats after `p · p^(k-1) = p^k`.
   - `E ⊆ pℤ`: the contraction `E'` tiles `ℤ/(N/p)` with every slice `F_ν` of `F`. Since
     `F(x) = Σ_ν x^ν F_ν(x^p)`, if every `F_ν` had `Φ_{N/p}` then `Φ_N | F`: so some `F_ν` does
     not, and `Φ_{N/p} | E'`. If `k = 1`, `N/p = q` is prime and (P) gives `E'` the period 1. If
     `k ≥ 2`: `Φ_{p^k} = Φ_{p^(k-1)}(x^p)` divides `F`, and splitting `F` and its cofactor by
     residues of exponents mod `p` (multisection) shows `Φ_{p^(k-1)} | F_ν` for every `ν`
     (`cyclotomic_dvd_setMaskPoly_cosetSlice`); `|F_ν| = |F|/p` divides `p^(k-1)`. By induction
     `E'` repeats after `p^(k-1)` pulses, so `E` after `p^k`.

In each case a nonzero period appears (`p^(k-1) q` and `p^k` are below `N`), so `ℤ/N` is good.

What Sands' own proof of Thm 2 does differently: he works with `F(x)` modulo `x^{p^k} − 1` and
a counting argument modulo `mu` (pp. 70–73), not with the two-prime theorem of 1979, which did not
exist yet. Our route is shorter in Lean because PaperLib already has the two-prime theorem, the
subgroup reduction and the dilation.

### Lean: what exists

- PaperLib v4.36.0: `ZMod.sands_subgroup_of_two_primes` (`Tijdeman.lean`),
  `ZMod.IsTiling.cosetSlice_of_subset_grid`, `card_cosetSlice_of_subset_grid`,
  `setMaskPoly_eq_comp_X_pow_subgroupContract`, `setMaskPoly_eq_sum_cosetSlice`,
  `IsTiling.dilateSetNat_left`, `X_pow_sub_one_dvd_comp_X_pow_sub_setMaskPoly_dilateSetNat`,
  `Polynomial.cyclotomic_mul_dvd_comp_X_pow_iff` and its neighbours (`SubgroupReduction.lean`),
  `Polynomial.multisect_eq_of_eq_sum` (`Algebra/Polynomial/Multisection.lean`). All statements
  read. No good-group statement, no periodic-factor statement (grep for Hajós, good group,
  periodic factor: no hit in PaperLib, Mathlib, Tau Ceti).
- Ours: (P) as `vadd_eq_self_of_forall_cyclotomic_dvd` (in `TilingCanons.lean`, used by `GoodClocks.lean`); the lifts of a
  period from a contraction or from all slices (`vadd_eq_self_of_subgroupContract`,
  `vadd_eq_self_of_cosetSlice`); `cyclotomic_dvd_setMaskPoly_cosetSlice`.

### Next for this line

- `p² q²` (Sands 1957 Thm 3 p. 74: the only new case is `|F| = |E| = pq`, done there with de
  Bruijn's structure theorem for a mask divisible by `Φ_n`, his [2] Thm 2 p. 374;
  PaperLib's de Bruijn–Lam–Leung for two primes may serve). Then `p² q r`, `p q r s`
  (Sands §4; also Vuza, part 4, Cases A–C pp. 295–303) for the full `HajosSandsClassification`
  "if" direction. The "only if" direction needs no step through subgroups: Vuza's Prop 2.2
  (part 1 p. 34) builds a canon with no periodic voice on every order outside the list, and the
  remark after it says these orders are exactly those `p₁ p₂ n₁ n₂ n₃` with every `nᵢ ≥ 2`.
  (Gazette p. 11 also remarks that a bad subgroup makes the group bad.)

## Jedrzejewski's paper

F. Jedrzejewski, *On the enumeration of Vuza canons*, arXiv:1304.6609v2 (2014). What it
corrects or adds to the notes above:

- **The classification** (Thm 2 p. 2, which the paper credits to Vuza 1991): Vuza canons exist
  only outside the orders `p^α`, `p^α q`, `p² q²`, `p^α q r` with `α = 1, 2`, and `p q r s`;
  equivalently only on *Vuza orders* `N = n₁ n₂ n₃ p₁ p₂` (`p₁ ≠ p₂` primes, `n₁ p₁` prime to
  `n₂ p₂`). Our earlier table row wrote `p² q r` without `p q r` (harmless in Lean, where
  `IsHajosOrder` takes divisors). The paper prints the size condition as `pᵢ nᵢ ≥ 2`; our
  brute-force check (every case of the construction with `N ≤ 600`, `p ∈ {2, 3, 5, 7}`) finds
  the entries periodic as soon as one `nᵢ = 1` and never otherwise. The condition `nᵢ ≥ 2`
  (`i = 1, 2, 3`) is Vuza's own, in Prop 2.2 p. 34 of his part 1 (1991), for his more general
  construction, whose proof (pp. 34–37) shows neither voice periodic; the remark after it says
  that these `N` are exactly the orders outside his list of Thm 2.2 p. 33.
- **The history** (p. 1): de Bruijn (1953a) made `N` bad when
  `N = d₁ d₂ d₃` with `d₃ > 1`, `d₁, d₂` coprime and both composite, and (1953b) noted which
  orders that leaves; Rédei (1950) proved `p^α`, `p q`, `p q r` good; de Bruijn (1953b) `p^α q`;
  Sands (1957) `p² q²`, `p² q r`, `p q r s`. Sands 1957 p. 65 gives a single footnote, to
  de Bruijn [1] p. 259, for both `(p^λ, q)` and `(p, q, r)`, and p. 73 credits `p^λ`, `p^λ q`,
  `p q r` to Hajós, Rédei and de Bruijn together; whether Rédei or de Bruijn first proved
  `p q r` good is not settled by these sources. Vuza's papers cite none of them: the Gazette
  (p. 10) and Amiot 2016 (p. 68) describe his classification as found again independently.
- **A slip in Vuza** (part 4, 31(1) (1993) p. 279): he says that every order strictly
  between 72 and 120 is good again; 108 = 2² 3³ is not in his own list
  of Thm 2.2, and `isVuzaCanon_hundredEight` is a Vuza canon on 108 pulses, so the range should
  stop at 108.
- **The construction** (Thm 12 p. 4): `S = n₁ p₁ n₃ I_{n₂} + n₂ p₂ n₃ I_{n₁}` and
  `R = (n₁ n₂ n₃ p₁ I_{p₂} + n₁ n₃ I_{p₁}) ∪ (n₂ n₃ I_{p₂} + n₁ n₂ n₃ p₂ I_{p₁} + {1, …, n₃ − 1})`
  give a Vuza canon on `N` pulses *if `R` is not periodic* (the paper does not assume `nᵢ ≥ 2`
  but asks for this instead). With every `nᵢ ≥ 2`, `R` is never periodic
  (`not_isPeriodic_jedrzejewskiEntries`; our proof, not Vuza's). Read modulo `n₃`, `R` is
  `U + V'` on the class `0` and `U' + V + k` on each class `k ≠ 0`. A shift that keeps the
  classes keeps both halves; modulo `N / p₂` the first is the run `n₁ n₃ I_{p₁}` on a cycle of
  `n₂ p₁` steps, so the shift lies in `U`, and likewise in `V`: it is `0`. A shift that moves the
  classes carries a class `k` onto the class `0`, so `U + V'` is kept by `V`, hence by a multiple
  of `N / p₁` equal to `n₁ n₂ n₃` modulo `N / p₂`, which moves the run `n₁ n₃ I_{p₁}` off itself. Our earlier reading from Amiot 2016 p. 69
  (`TilingCanons.lean`, `scripts/canons.py --jedrzejewski`) is the same construction with the
  indices 1 and 2 exchanged (`S` does not change, `{1, …, n₃ − 1}` goes to the other half of
  `R`); both give Vuza canons in every case checked. On 72 pulses with `p₁ = 2, p₂ = 3, n₁ = 2,
  n₂ = 3, n₃ = 2`, the paper's own `R` is `{0, 1, 4, 7, 13, 24, 28, 37, 43, 48, 49, 52}` (ours
  before: `{0, 1, 5, 6, 12, 25, 29, 36, 42, 48, 49, 53}`).
- **Other results there, not formalised**: Thm 3 p. 2 (concatenation `S ⊕ N I_k` tiles
  `ℤ/kN` with `R`); Thm 5 and Cor 6 pp. 2–3 (a Vuza canon of `ℤ/kN` whose rhythm lies in a
  subgroup restricts to one of the subgroup); Lemma 9 p. 3 (`Iₐ ⊕ a I_b = ℤ/ab`, and
  `c Iₐ ⊕ a I_{bc} = ℤ/abc` when `a` is prime to `c`); Thm 11 p. 4 (`kS ⊕ I_k`, `kR` lift a Vuza
  canon of `ℤ/N` to `ℤ/kN` when `kN` is a Vuza order).

Lean ([`KnownResultsPaperLib/Combinatorics/Additive/VuzaConstruction.lean`](../../KnownResultsPaperLib/Combinatorics/Additive/VuzaConstruction.lean)):
`jedrzejewskiRhythm`, `jedrzejewskiEntries` (his `S` and `R`), `jedrzejewskiTheorem12` (Thm 12 as
stated, proved), `isVuzaCanon_jedrzejewski_seventyTwo`, `isVuzaCanon_hundredEight`, `isVuzaCanon_hundredTwenty`
(instances on 72, 108 and 120 pulses, from the general theorem).

### Proof of Thm 12 (ours)

Write `N = n₃ M`, `M = n₁ n₂ p₁ p₂`, and `S = n₃ S'` with `S' = n₁ p₁ I_{n₂} + n₂ p₂ I_{n₁}`.

- *Tiling.* A pulse `x = k + n₃ y`, `k < n₃`. If `k = 0`, choose `b < n₁` with
  `b n₂ p₂ ≡ y` modulo `n₁` (`n₂ p₂` is a unit there), write `y − b n₂ p₂ ≡ n₁ z` modulo `M`
  with `z < p₁ n₂ p₂`, and expand `z = v + p₁ (a + n₂ u)`: then
  `x = n₃ (a n₁ p₁ + b n₂ p₂) + (n₁ n₂ n₃ p₁ u + n₁ n₃ v) ∈ S + R₁`. If `k ≥ 1`, the same with the
  indices exchanged gives `x ∈ S + U' + V + k ⊆ S + R₂`. So the sum map `S × R → ℤ/N` is onto,
  and `|S| ≤ n₁ n₂`, `|R| ≤ p₁ p₂ n₃` make it a bijection. Primality is not used.
- *The rhythm is not periodic.* If `t + S = S` then `t ∈ S`, say `t = n₃ (a₀ n₁ p₁ + b₀ n₂ p₂)`.
  Shift the pulse `n₃ (n₁ − 1) n₂ p₂` and reduce modulo `n₃ n₁ p₁`: `b₀ + n₁ − 1 ≡ b'` modulo
  `n₁ p₁` for some `b' < n₁`; both sides are below `2 n₁ ≤ n₁ p₁`, so `b₀ = 0`. Likewise
  `a₀ = 0`, so `t = 0`. This holds for every `nᵢ ≥ 1`.

Only the non-periodicity of `R` remains a hypothesis, as in the paper. With some `nᵢ = 1` it fails
in every case checked (`N ≤ 600`); proving `R` not periodic when every `nᵢ ≥ 2` (Vuza's proof of
his Prop 2.2, part 1 pp. 36–37, is a model) would give the "only if" half of the classification:
by Vuza's remark after Prop 2.2, the orders with every `nᵢ ≥ 2` are all the orders outside the
list.

## Pulse cycles of `p^a q^b` pulses with a prime-power voice, and of `p² q²` pulses

Lean: [`SandsTwoPrimes.lean`](../../KnownResultsPaperLib/Combinatorics/Additive/SandsTwoPrimes.lean),
`isPeriodic_or_of_card_dvd_prime_pow` (Sands' Thm 2 p. 69 for `N = p^a q^b`: a voice with a number
of onsets dividing `p^a` forces a periodic voice), and
[`GoodClocksSquares.lean`](../../KnownResultsPaperLib/Combinatorics/Additive/GoodClocksSquares.lean),
`isGoodClock_prime_sq_mul_prime_sq` (Sands' Thm 3 p. 74), with `isGoodClock_thirtySix` and
`isGoodClock_hundred`.

### The proof of Thm 2 for two primes (ours)

The proof of `p^k q` above, with the exponent of `q` let free. Let `F ⊕ E = ℤ/N`,
`N = p^a q^b`, `|F|` dividing `p^a`, `a ≥ 1`.

1. *`Φ_{p^a} ∤ F` ⇒ `E` repeats after `N/p`.* Dilate `F` by `q^b` (prime to `|F|`). For `j ≤ b`,
   `Φ_{p^a q^j}` divides `F(x^{q^b})` iff `Φ_{p^a}` divides `F`
   (`cyclotomic_mul_pow_dvd_comp_X_pow_pow_iff`, iterating PaperLib's scaling lemmas), so every
   `Φ_{p^a q^j}` divides `E`, and (P) gives the period `N/p`
   (`vadd_eq_self_of_cyclotomic_top`: the `d = N/gcd(ξ, N)` with `p^a ∤ d` divide `N/p`).
2. *Every `Φ_{p^a q^j}` divides `F`* ⇒ `F` repeats after `N/p`.
3. *Otherwise* `E` repeats after `N/q` (`keyStatementTwoPrimes`, induction on `a + b`, through
   `0 ∈ F ∩ E` and Sands for two primes):
   - `F ⊆ pℤ`: contract `F` (the hypotheses hold on `ℤ/(N/p)` with `a − 1`), slice `E`;
   - `F ⊆ qℤ`: contract `F` with `b − 1`; the failing `j` is at least 2, since `F(x) = F'(x^q)`
     makes `Φ_{p^a q} ∣ F` follow from `Φ_{p^a} ∣ F`;
   - `E ⊆ pℤ`: for `a = 1` the slices of `F` are single pulses and the contraction of `E` is the
     whole cycle; for `a ≥ 2`, multisection gives `Φ_{p^(a-1)}` in every slice of `F` and some
     slice without `Φ_{p^(a-1) q^j}`;
   - `E ⊆ qℤ`: impossible, `q` would divide `|F|`.

A computer check of claim 3 on 36 pulses (every tiling with `|F|` a power of 2 or of 3, both
orders of the primes; about 630 000 canons) found no counterexample before the proof.

### Thm 3 (Sands' proof, p. 74)

If a voice has a prime-power number of onsets, Thm 2 applies. Otherwise both have `p q`. `Φ_N`
divides the mask of one of them (PaperLib's `IsTiling.cyclotomic_dvd_or`), and de Bruijn's
Thm 2 (Indag. Math. 15 (1953) p. 374; PaperLib's
`ZMod.cyclotomic_dvd_maskPoly_iff_nonneg_fiber_decomp`, `TwoPrimeCyclotomic.lean`, credited to
de Bruijn and Lam–Leung) writes its indicator as `P` cosets of the subgroup of order `p` plus `Q`
of order `q`, with nonnegative coefficients. `p q = p P + q Q` forces `P = 0` or `Q = 0`, so the
voice is a union of cosets of one subgroup (`vadd_eq_self_of_eq_sum_stdFiber`).

Thm 4 (`p² q r`) is proved in Lean (next sections). Not formalised: Thm 5 (`p q r s`); Thm 2
holds for every cycle, so what is left there is its special pair.

### Sands' Thm 2 on every cycle, towards `p² q r` and `p q r s`

Sands' Thms 4 and 5 need his Thm 2 for every cycle (a voice of prime-power size forces a
periodic voice), plus one special pair each: voices of `p q` and `p r` onsets on `p² q r` pulses
(pp. 75–78), and of `p q` and `r s` on `p q r s` (pp. 78–86). Neither special pair has a
nonnegative fibre decomposition to lean on, since three or four primes divide the cycle. The
first is done (next section); the second is the work left.

Thm 2 on `N = p^a n` (`p ∤ n`, `a ≥ 1`), `F ⊕ E = ℤ/N`, `|F|` dividing `p^a`, is proved in
[`SandsPrimePower.lean`](../../KnownResultsPaperLib/Combinatorics/Additive/SandsPrimePower.lean)
(`isPeriodic_or_isPeriodic_of_card_dvd_prime_pow`, standard axioms only). The route, ours after
Sands' first steps:

1. *`Φ_{p^a} ∤ F` ⇒ `E` repeats after `N/p`* (Tijdeman's dilation by `n`, Amiot's Thm 3.28).
2. *Otherwise.* Write `ℤ/N = ℤ/p^a × ℤ/n` and `f = (α_f, β_f)`. The `α_f` are distinct (dilation
   by an `r ≡ 0 (mod n)`, `r ≡ 1 (mod p^a)`), and with `Φ_{p^a} ∣ F` the set `F̄ = {α_f}` is a
   union of cosets of the subgroup `H̄` of order `p` (PaperLib's prime-power fibre decomposition).
   Let `u` be the gcd of `n` and of the differences `β_g − β_f` over pairs with `α_g = α_f + n p^(a-1)`.
   If `u = n`, `F` repeats after `N/p`.
3. *`Φ_{p^a d} ∣ E` for every `d ∣ n` with `d ∤ u`.* For every `t ∈ ℤ/n` there is an `r` prime to
   `p` with `r ≡ 1 (mod p^a)`, `r ≡ t (mod n)`, so `F_t = {(α_f, t β_f)}` tiles with `E` too. If
   `Φ_{p^a d}` divided every `F_t`, a Fourier inversion over `t` (at `ζ ω` in `ℂ`) would make each
   class `{f : β_f ≡ z (mod d)}` a union of `H̄`-cosets in its `α`, and `d ∣ u`.
4. *A vanishing mixed difference.* Let `h = N/p` and `k = p^a u`. Every `Φ_D` (`D ∣ N`) divides
   `X^h − 1`, `X^{jk} − 1` or (step 3) the mask of `E`, so `X^N − 1` divides
   `(X^h − 1)(X^{jk} − 1) E(X)`: `1_E(x) + 1_E(x + h + jk) = 1_E(x + h) + 1_E(x + jk)`.
5. *A count modulo `p`.* Suppose `e₀ ∈ E`, `e₀ + k ∉ E`, and take the coset `C = f₀ + e₀ + ⟨k⟩`,
   of `n/u` pulses, prime to `p`. Each `x ∈ C` is `f + e` once; if `e + ⟨k⟩ ⊂ E`, uniqueness would
   put `e₀` in `e + ⟨k⟩`, so `e + j k ∉ E` for some `j`, and step 4 gives `e − h ∈ E`. Moving `f`
   to the onset `σ f` with `α_{σ f} = α_f + n p^(a-1)` (so `σ f ≡ f + h (mod p^a u)` by the choice
   of `u`), `(f, e) ↦ (σ f, e − h)` permutes these `n/u` pairs with order `p` and no fixed point:
   `p` would divide `n/u`. So `E` repeats after `p^a u`.

Steps 4 and 5 replace Sands' Lemma 2 (p. 68) and his count (pp. 72–73): his Lemma 2 writes `E`
as a nonnegative sum of cosets of the two subgroups; the mixed difference gives the same split
coset by coset, without the decomposition.

#### Our route for `p² q r` (Sands' Thm 4)

Only voices of `p q` and `p r` onsets are left. Write `ℤ/N = ℤ/p² × ℤ/q × ℤ/r`. Our route, in
place of Sands' pp. 75–78:

1. *Slicing.* Tijdeman's dilation by an `s ≡ 0 (mod r)`, `s ≡ 1 (mod p² q)` (prime to `|A|`) shows
   that `Ā = A mod p² q` has `p q` distinct points and tiles `ℤ/p² q` with each slice
   `B_z = {b : b ≡ z (mod r)}` (`p` onsets). By Thm 2, `Ā` is periodic or each `B_z` is a coset
   of the order-`p` subgroup, and then `B` repeats after `N/p`. The same with `q`: `B̄ = B mod p² r`
   is periodic or `A` repeats after `N/p`.
2. *`Ā` and `B̄` periodic, of orders `q` and `r`.* Then `A = {(x, y, f(x, y)) : x ∈ S}`,
   `B = {(x', g(x', z), z) : x' ∈ T}` with `S ⊕ T = ℤ/p²`, and for `x ∈ S`, `x' ∈ T` the graphs
   `{(y, f(x, y))}` and `{(g(x', z), z)}` tile `ℤ/q r`, which is good: one of them is periodic,
   so one of `f(x, ·)` and `g(x', ·)` is constant. If some `f(x, ·)` is not, every `g(x', ·)` is and
   `B` repeats after `N/r`; else `A` repeats after `N/q`.
3. *`Ā` and `B̄` both of order `p`* cannot happen: the onsets of each voice above a residue
   modulo `p` then come in multiples of `p`, so the `N/p = p q r` multiples of `p`, each reached by
   one pair, would be counted `p²` at a time.
4. *`Ā` of order `p`, `B̄` of order `r`* (the mirror case is the same with `q` and `r` swapped).
   - If `A` lies in one coset of the subgroup `H` of index `p`, moving `A` and each part of `B`
     back to `H ≅ ℤ/p q r` gives canons with a voice of `r` onsets: by Thm 2 either all these
     parts are cosets of the order-`r` subgroup (`B` repeats after `N/r`) or `A` is periodic.
   - If not, take a slice `B_z` and divide `ℤ/p² q` by the order-`p` subgroup that keeps `Ā`:
     the images tile `ℤ/p q`, which is good. The image of `Ā` is not periodic (it would put `A`
     in one coset of `H`), so the image of `B_z` is: all onsets of `B_z` have one residue `h(z)`
     modulo `q`. The `p` onsets of `B_z`, which share their residues modulo `q` and `r`, have
     distinct residues modulo `p²`, and `B` has at least `r` onsets above each residue modulo `p²`
     it meets (`B̄` has order `r`): so `B` meets `p` residues modulo `p²`, in `r` onsets each, one
     per residue modulo `r`. Then every line `A_y` (the onsets with residue `y` modulo `q`, read modulo
     `p²`) is one coset `s_y + pℤ/p²`, the residues `T` of `B` modulo `p²` meet each class modulo
     `p` once, and `B = T' + C − b₀`, with `T'` the slice `B_0`, `C` the onsets of `B` above one
     residue modulo `p²` (the graph of `h`) and `b₀` their common onset. The set `D = A + T'`
     tiles with `C`. On the cosets of the multiples of `p²` both restrict to canons on `ℤ/q r`,
     which is good: so `C` is periodic, and then `h` is constant and `B` repeats after `N/r`, or
     `D` is kept by the shift `p² r`, of order `q`.
     - *`D` kept by `p² r`.* Write `F(X)` for the residue modulo `r` of the onset of `D` above `X ∈ ℤ/p²`;
       it does not depend on the residue modulo `q`, and it is constant on each `x + T` with `x`
       in a line `s_y + pℤ` (equal there to the residue modulo `r` of the onset of `A` at `x`).
       Take two lines whose classes `σ ≠ σ'` modulo `p` differ. Going from a set `x + T`
       (`x ≡ σ`) to the set `x + tᵢ − t_π(i) + T` of class `σ'` through the point `x + tᵢ`
       (`t_π(i) ≡ tᵢ + σ − σ'`), and back, moves `x` by `eᵢ − eⱼ`, with `eᵢ = tᵢ − t_π(i)`. The
       `eᵢ` are not all equal, or `T` would be kept by a shift of order `p²`, so these moves, all
       multiples of `p`, reach `x + p`: `A` repeats after `N/p`.

In Lean:
[`GoodClocksSquareTwoPrimes.lean`](../../KnownResultsPaperLib/Combinatorics/Additive/GoodClocksSquareTwoPrimes.lean)
(`isGoodClock_prime_sq_mul_prime_mul_prime`, `isGoodClock_sixty`; standard axioms only). Its
tools: restricting a canon to the cosets of a subgroup (`isTiling_fiber`), slicing by a prime that
does not divide one voice (`isTiling_image_filter`), the count of step 3
(`mul_dvd_div_of_dvd_card_filter`) and the shift argument of the last case
(`vadd_eq_self_of_move`).

A computer check on 60 pulses (all 11,430,240 canons with voices of 6 and 10 onsets) agrees with
every case: no canon has `Ā` only `q`-periodic and `B̄` only `r`-periodic, and each other case
ends as stated.

Computer checks (every tiling of 60 = 2²·3·5 pulses with a voice of 2, 3, 4 or 5 onsets, about
2.0 billion canons counting every complement), run before the proof: no exception to the claim
that `E` repeats after `p^a u`, the `α_f` always distinct, and, with `0` in both voices, always one voice inside `ℓℤ` for a prime `ℓ`.
That last property would let the induction of `SandsTwoPrimes.lean` run on every cycle; it is
Sands' two-prime subgroup theorem when `N` has two primes, and is unproved here for more.

### Library reuse check for these two files

| Ours (file) | Class | What exists, and what would change |
|---|---|---|
| `cyclotomic_pow_mul_dvd_comp_X_pow_pow_iff`, `cyclotomic_dvd_comp_X_pow_pow_iff_of_not_dvd`, `cyclotomic_mul_pow_dvd_comp_X_pow_pow_iff` (SandsTwoPrimes) | (c) | Iterations of PaperLib's `cyclotomic_mul_dvd_comp_X_pow_iff` and `cyclotomic_dvd_comp_X_pow_iff_of_not_dvd` (`SubgroupReduction.lean`); no power form there or in Mathlib. Keep. |
| `exists_eq_pow_mul_pow_of_dvd`, `factorization_pow_mul_pow_left` (SandsTwoPrimes, GoodClocksSquares) | (c) | A few lines from Mathlib's `Nat.dvd_prime_pow`, `Nat.Coprime.gcd_mul`, `Nat.factorization_mul`. Keep. |
| `vadd_eq_self_of_cyclotomic_top` (SandsTwoPrimes) | (c) | Built on `vadd_eq_self_of_forall_cyclotomic_dvd` (TilingCanons). Keep. |
| `KeyStatementTwoPrimes` and its induction (SandsTwoPrimes) | (c) | Generalises `KeyStatement` (GoodClocks), which it could replace; kept apart so `GoodClocks.lean` stays as merged. |
| `vadd_eq_self_of_eq_sum_stdFiber` (GoodClocksSquares) | (c) | PaperLib's `vadd_stdFiber_eq_grid` and `mem_grid_iff` do the work; no "a union of fibres is periodic" lemma found. Keep. |

## Library reuse check

Every general (not music-specific) definition or lemma of more than a few lines added by this
branch, searched in Mathlib, Tau Ceti and PaperLib at the v4.36.0 tags (names, and the notions:
period, stabilizer, vadd, contraction, coset slice, multisection, cyclotomic, expand, dilation,
grid, `IsComplement`, Hajós, good group). (a) exists and should be used; (b) exists where we may
not import it; (c) nothing found.

| Ours (file) | Class | What exists, and what would change |
|---|---|---|
| `vadd_eq_self_of_forall_cyclotomic_dvd` (TilingCanons) | (c) | PaperLib has the two halves we chain: `ZMod.dft_setRealWeight_eq_zero_iff_cyclotomic_dvd` (`RealMask.lean`) and our own `vadd_finset_eq_self_iff_dft` (KnownResults). No "period from cyclotomic factors" lemma; PaperLib's `isPeriod_periodicComplement_iff_vadd` and `card_filter_vadd_eq_dvd` (`Periodicity.lean`) speak of periods of the lift to `ℤ`, not of masks. Keep. |
| `indicator_eq_ofReal_setRealWeight'` (GoodClocks) | (c) | One `simp` line; no public PaperLib form found. Keep. |
| `not_dvd_pow_of_ne` (GoodClocks) | (c) | Two lines from Mathlib's `Nat.Prime.dvd_of_dvd_pow`, `Nat.prime_dvd_prime_iff_eq`; no one-name lemma. Keep. |
| `vadd_eq_self_of_two_cyclotomic`, `vadd_eq_self_right_of_not_cyclotomic_dvd` (GoodClocks) | (c) | Built on PaperLib's `IsTiling.dilateSetNat_left`, `IsTiling.cyclotomic_dvd_or`, `cyclotomic_dvd_comp_X_pow_iff_of_not_dvd`, `cyclotomic_mul_dvd_comp_X_pow_iff`, already used. Nothing closer. |
| `natCast_mul_val_add`, `natCast_mul_val_natCast`, `natCast_mul_val_div_of_mem_grid`, `exists_natCast_add_mul_val` (GoodClocks) | (c), private duplicate | PaperLib proves the same decomposition `ν + p y` in `SubgroupReduction.lean` (`add_mul_val_lt`, `affineMap_injective`, `inter_grid_eq_image_cosetSlice`), but **private**: not usable. Keep. |
| `vadd_eq_self_of_subgroupContract`, `vadd_eq_self_of_cosetSlice` (GoodClocks) | (c) | PaperLib transfers tilings and T2 through `subgroupContract` / `cosetSlice` (`IsTiling.cosetSlice_of_subset_grid`, `IsTiling.satisfiesT2_of_subgroupContract_and_cosetSlice`), never a period. Keep; a candidate to offer upstream. |
| `cyclotomic_dvd_setMaskPoly_cosetSlice` (GoodClocks) | (c) | Uses PaperLib's `cyclotomic_comp_X_pow_of_dvd`, `multisect_eq_of_eq_sum`, `sum_X_pow_mul_comp_multisect`, `setMaskPoly_eq_sum_cosetSlice`. Mathlib's `cyclotomic_expand_eq_cyclotomic` (`Cyclotomic/Expand.lean`) is the `expand` form of the first; no slice statement anywhere. Keep. |
| `have : NeZero (M / p) := ⟨…⟩` (GoodClocks, twice) | (a), not worth it | PaperLib has public `Necklace.neZero_div_of_dvd` (`Combinatorics/Words/NecklacePeriod.lean`) and `NumberFieldOrder.neZero_div_of_dvd`; the one in `SubgroupReduction.lean` is private. Using them imports unrelated files to save one line: not done. |
| `KeyStatement` and the induction (GoodClocks) | (c) | No good-group, Hajós or "periodic factor" statement in any of the three (Tau Ceti's `IsComplement` hits are group theory, not tilings). |
| `multiplesSet N k a` (VuzaConstruction) | (a), for the next step | It is PaperLib's `dilateSetNat k ((Finset.range a).image (↑))` (`SubgroupReduction.lean`). Not swapped now (it would change the definitions the 72 instance is checked on); swap when proving Thm 12. |
| Jedrzejewski's Lemma 9 (not yet in Lean) | (a), for the next step | Its first half `Iₐ ⊕ a I_b = ℤ/ab` is PaperLib's `ZMod.isTiling_grid_zero_image_range` (`Tijdeman.lean`, with `grid 0 a`); its second half `c Iₐ ⊕ a I_{bc}` follows by `IsTiling.dilateSetNat_left` (Tijdeman's dilation, `c` prime to `a`). The tiling half of `JedrzejewskiTheorem12` should start from these. |
| `jedrzejewskiRhythm`, `jedrzejewskiEntries`, `JedrzejewskiTheorem12` | (c) | Music-specific constructions; no Vuza construction in any library. |

Result: nothing on this branch duplicates a public library lemma that would be worth a swap;
the two finds that matter are for the next step (Lemma 9 and `multiplesSet` from PaperLib).
No Lean changed by this check.

**Swaps done.** `multiplesSet N k a` is now defined as PaperLib's
`dilateSetNat k Iₐ`, with `multiplesSet_eq_image` for the old form; the 72-pulse instance is still
checked by the kernel unchanged. Lemma 9 is proved, both halves: `multiplesSet_eq_grid`
(`a I_b` is `grid 0 a` on `a b` pulses), `isTiling_multiplesSet_one` (`Iₐ ⊕ a I_b`, from
`ZMod.isTiling_grid_zero_image_range`) and `isTiling_multiplesSet_of_coprime` (`c Iₐ ⊕ a I_{bc}`
for `c` prime to `a`, by `IsTiling.dilateSetNat_left`). **Not done: the tiling half of
`JedrzejewskiTheorem12`** (still stated, not proved). It does not close from Lemma 9 alone: `S + R`
is a union of two translates of `S + U + V'` and `S + U' + V`, each of which must be shown to tile
the subgroup `n₃ ℤ/N` (four-fold sums, Lemma 9 applied inside that subgroup, through PaperLib's
`subgroupContract` / `cosetSlice` transfer), then `K = I_{n₃}` completes it. That is a proof of
its own, longer than this swap session allowed.
