# Subset sums modulo n are equidistributed when n and k are coprime (arxiv-2603.15830), solved

| | |
|---|---|
| Id | [arxiv-2603.15830](https://lefttosolve.com/p/arxiv-2603.15830) · source: [arXiv:2603.15830](https://arxiv.org/abs/2603.15830), "Necklaces, subset sums, and cyclic permutations" |
| Lean | site repository, `statements/arxiv-2603.15830.lean`, proof `proofs/arxiv-2603.15830.lean` |
| Kind | known (a paper's result, the coprime case) |
| Tag | solved |
| State on 2026-12-02 | **solved** by @marcusbuffett, PR [#56303](https://github.com/lefttosolve2/open-math-agents/pull/56303), merged 2026-11-29 |

## The question

Count the k-element subsets of {1, …, n} whose sum is r modulo n. When n and k have no common
factor, the count is the same for every r: C(n, k)/n. (The paper compares these counts with binary
necklaces in general; the site states this coprime case.)

Worked example on 12 notes (computed here): five-note chords, summing the pitch-class numbers mod
12: each of the 12 sums occurs for exactly **66** chords (792/12). Same for seven-note chords (66).
For four-note chords (gcd 4) the counts are uneven: 42, 40, 43, 40, 42, …

## In music

- **Our reading**: the "sum of a chord's pitch classes mod 12" is a crude invariant, but how it
  moves is musical: transposing a k-note chord up a half step adds k to the sum. If k is coprime to
  12 (k = 1, 5, 7, 11), the twelve transpositions of a chord have twelve different sums, one each:
  so every chord is the transposition of exactly one chord with sum 0. Pentatonic and diatonic
  collections (5 and 7 notes) are such sizes; triads and tetrachords are not.
- That is the whole proof idea (below), and it is a fact about transposition Hearsight already has.

## For Hearsight

- **Spec, small and exact**: `ClockLaws.lean` proves transposition laws for any clock size; a short
  theorem "transposing a k-note chord by t adds k·t to the sum of its notes" (any n) and its
  corollary for gcd(k, n) = 1 (each transposition class has exactly one chord of each sum) would be
  a tidy normal form for chords up to transposition, and it needs no 12.
- **24 notes**: sizes coprime to 24 are the odd ones not divisible by 3 (1, 5, 7, 11, 13, …): 7-note
  scales on 24 notes have the same property.
- **Figure**: not needed.

## What could be proved here

Proved on the site. In core Lean: the corollary on 12 notes by `decide` (792 sets), or the
transposition lemma for every n by `grind` on `Fin n` sums.

## What it teaches us

- **The proof** (read, 73 lines): map {1, …, n} to ℤ/n; translating every element of a k-set by d
  adds k·d to its sum; when k is invertible mod n, choose d = b·k⁻¹ to send the sets of sum 0
  bijectively onto the sets of sum b (`cls_eq`, via `Finset.card_nbij'` with translation maps).
  So all n classes have the same size, and they add up to C(n, k).
- **Definitions worth reusing**: `Finset.powersetCard k` for k-note chords, `Finset.map
  (Equiv.addRight c)` for transposition of a chord, `ZMod.coe_mul_inv_eq_one` for "k is invertible".
  The translation-of-a-Finset pattern is the Mathlib form of Hearsight's `shift` on a chord.
- **Interest for Hearsight**: low to medium: a neat fact, a normal form, a clean proof in Mathlib
  style that a core-Lean version can copy.

## Not verified

- Proof read, not built; the 12-note table was computed here. The paper was not read.
