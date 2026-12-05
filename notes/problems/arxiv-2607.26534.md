# Fuglede on cyclic groups of square-free order, fast-growing primes (arxiv-2607.26534), solved

| | |
|---|---|
| Id | [arxiv-2607.26534](https://lefttosolve.com/p/arxiv-2607.26534) · source: [arXiv:2607.26534](https://arxiv.org/abs/2607.26534) (Somlai, as the statement file names it: "Theorem 1.2") |
| Lean | site repository, `statements/arxiv-2607.26534.lean`, proof `proofs/arxiv-2607.26534.lean` (1504 lines) |
| Kind | known (a paper's theorem, formalized) |
| Tag | solved (was B in the seed list) |
| State on 2026-12-02 | **solved** by @alireza-karimi, PR [#51316](https://github.com/lefttosolve2/open-math-agents/pull/51316), merged 2026-11-29 |

## The question

On a clock ℤ/N where N = p₀·p₁·…·p_{k−1} is a product of distinct primes each bigger than the
product of the earlier ones (2·3 = 6, 2·3·7 = 42, 2·3·7·43, …; also 3·5, 5·7, any two primes p < q
with q > p), a set of notes **tiles** the clock by translation exactly when it is **spectral** (some
set of "frequencies" of its own size is orthogonal on it). This is Fuglede's conjecture for these
cyclic groups.

Worked example on ℤ/6: {0, 1, 2} tiles ({0, 3} moves it onto the rest), and {0, 2, 4} is a spectrum
(its Fourier sums vanish at the differences 2 and 4). {0, 1, 3} does neither.

## In music

- **Established**: tilings of ℤ/N are rhythmic tiling canons (Vuza; Amiot; Andreatta; not read
  here), and the Fuglede question on ℤ/N has been studied for them (Amiot, *Music Through Fourier
  Space*, 2016, not read here).
- **But**: 12 = 2²·3 and 24 = 2³·3 are **not square-free**, so this theorem says nothing about 12
  or 24 notes, or about the usual pulse counts (8, 12, 16, 24). The orders it covers that are
  musical: 6 pulses (and 6 notes, the whole-tone clock), 15, 35. The 12-note case was checked here
  by brute force instead ([fuglede-dim-1](fuglede-dim-1.md): 29 tiles, all spectral, and
  conversely).

## For Hearsight

- **Direct use**: small. The canon figure of [fuglede-dim-1](fuglede-dim-1.md) can cite this
  theorem for 6 pulses only.
- **Method**: the proof contains reusable pieces about tilings of clocks (below), especially
  Tijdeman's dilation lemma (`tijdeman_coprime`): if A ⊕ B tiles ℤ/N and m is coprime to the
  number of voices |B|, then A ⊕ m·B tiles too. Musically: a canon stays a canon when its entry
  times are all multiplied by such an m. Example on 12 pulses (checked by hand): the rhythm {0, 3}
  entered by six voices at {0, 1, 2, 6, 7, 8} fills the bar once; multiply the entries by 5
  (coprime to 6): {0, 5, 10, 6, 11, 4}, still a canon. The lemma needs no square-free N, so it
  holds on 12 and 24.
- **24 notes**: not covered.

## What could be proved here

Proved on the site. Out of core Lean (cyclotomic fields).

## What it teaches us

- **The proof** (read: outline and lemma list): (1) spectral pairs are symmetric (if S is a spectrum
  of A, A is a spectrum of S), via an invertible character matrix; (2) a cyclotomic splitting
  lemma: a vanishing sum Σⱼ cⱼ·ξ_p^j with coefficients in ℚ(ξ_d), p prime not dividing d, forces
  the cⱼ to be equal; (3) Tijdeman's dilation lemma via Frobenius in the group algebra over ℤ/q,
  giving the canonical complement |A|·ℤ/N and "tile ⇒ spectral" for every square-free N;
  (4) induction from n to n·p for a prime p > n, splitting each set into its p "levels" through the
  Chinese remainder theorem and using a Łaba–Marshall bound; (5) prime base case.
- **Definitions worth reusing**: `Spectral A` (a set S of the same size with Σ_{a∈A} ζ^((x−y)·a)
  = 0 for x ≠ y in S), `Tiles A` (∃ B, every x is uniquely a + b), the mask polynomial of a set
  (`maskPoly`: Σ X^a over ℚ) and `cyclotomic_dvd_iff_aeval_eq_zero` (a cyclotomic polynomial
  divides the mask exactly when the Fourier sum vanishes at the matching frequency): the
  Coven–Meyerowitz toolkit in Mathlib form. `level` (the CRT slices of a set) is the Lean form of
  `Torus.lean`'s split of a note into (mod 3, mod 4).
- **Interest for Hearsight**: as a source of definitions for a canon module (if Hearsight ever
  moves those to Mathlib), medium; as a result about 12 or 24, none.

## Not verified

- The 1504-line proof was read at the level of its outline and lemma statements (the dilation
  lemma's statement in full); proofs of the lemmas were not followed line by line.
- The paper was not read.
