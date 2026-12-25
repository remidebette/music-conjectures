# 15 onsets on 180 pulses, 21 onsets on 252: the computation

Part of [fuglede-dim-1.md](fuglede-dim-1.md). Exploration by computer, not a Lean proof.

**Since proved in Lean without a search**: `exists_isTiling_of_card_eq_pow_mul` (`SpectralOddSize.lean`)
covers both sizes, and 180 and 252 are complete in `SpectralOneHundredEighty.lean`. The computation
below is an independent check; its section "Toward a Lean proof" is no longer needed.

**Result (computed).** Write N = 36q and K = 3q, for q = 5 (180 pulses, 15 onsets) and q = 7
(252 pulses, 21 onsets). No K-onset rhythm of ℤ/N is spectral without tiling. With the Lean
results for the other sizes, Fuglede's conjecture (spectral ⇒ tile) holds on 180 and on 252
pulses, by computer for these sizes.

## The steps

A K-onset rhythm A is spectral exactly when the graph on ℤ/N that joins x, y when the order of
x − y is in Z_A has a K-clique. It tiles exactly when 3, q, 3q are all in Z_A, or 9, q, 9q are
(Coven–Meyerowitz, J. Algebra 212 (1999), Theorems A and B1). 2 and 4 are not in Z_A, nor both
3 and 9. That leaves 20,480 zero sets that fail the tiling test, for both lengths.

1. `scripts/fuglede_36q_delsarte.py`. The Delsarte linear programming bound shows that most of
   them have no K-clique; each bound is a dual certificate checked in exact rational arithmetic.
   It settles 17,006 zero sets on 180 and 18,450 on 252.
2. `scripts/fuglede_36q_cliques.cpp`. A branch and bound clique search over the rest (3,474 on
   180, 2,030 on 252), with 0 and an element of the largest order fixed. On 180: 2,327 zero sets
   with a 15-clique, 20 minimal, none undecided (8 s). On 252: 1,483 with a 21-clique, 18
   minimal, and 7 left undecided after 3·10^8 nodes each, kept as if they had a clique.
3. `scripts/fuglede_36q_realise.py`. For each zero set P of step 2, no K-subset A of ℤ/N has
   Φ_d | A for all d in P and fails the tiling test. Each Φ_d test becomes φ(d) rational rows with
   coefficients in {−1, 0, 1} (one factor per prime, on the coordinates a mod 4, a mod q, a mod 9);
   the failure of the tiling test splits, up to translation, into q·3 or q·3 + 1 cases. Branch and
   bound decides each case; every leaf has a Farkas certificate checked in exact rational
   arithmetic (GLPK only proposes it). 4,225 nodes on 180 (4 minutes), 5,790 on 252 (6 minutes).

No zero set survives step 3, so there is no pair (A, Z_A) to show.

### 180 pulses, 15 onsets

| P | from step 2 | cases | nodes |
|---|---|---|---|
| 5, 6, 12, 30, 60 | clique | 15 | 235 |
| 3, 10, 30, 45, 90 | clique | 16 | 1,210 |
| 9, 10, 15, 30, 45, 90 | clique | 16 | 38 |
| 3, 5, 6, 18, 30, 36, 45, 60, 90 | clique | 15 | 85 |
| 5, 6, 30, 36, 180 | clique | 15 | 331 |
| 3, 10, 18, 30, 45, 180 | clique | 16 | 132 |
| 3, 5, 18, 30, 36, 45, 180 | clique | 15 | 99 |
| 3, 20, 45, 60, 180 | clique | 16 | 792 |
| 9, 15, 20, 45, 60, 180 | clique | 16 | 24 |
| 3, 5, 10, 12, 18, 36, 45, 60, 180 | clique | 15 | 77 |
| 3, 5, 10, 12, 30, 36, 45, 60, 180 | clique | 15 | 75 |
| 5, 18, 36, 90, 180 | clique | 15 | 129 |
| 6, 10, 15, 30, 36, 45, 90, 180 | clique | 16 | 118 |
| 10, 15, 18, 30, 36, 45, 90, 180 | clique | 16 | 152 |
| 6, 10, 12, 15, 45, 60, 90, 180 | clique | 16 | 150 |
| 6, 9, 10, 15, 18, 45, 60, 90, 180 | clique | 16 | 34 |
| 6, 12, 15, 20, 30, 45, 60, 90, 180 | clique | 16 | 210 |
| 6, 10, 15, 36, 45, 60, 90, 180 | clique | 16 | 112 |
| 15, 18, 20, 36, 45, 60, 90, 180 | clique | 16 | 112 |
| 6, 15, 20, 30, 36, 45, 60, 90, 180 | clique | 16 | 110 |

### 252 pulses, 21 onsets

| P | from step 2 | cases | nodes |
|---|---|---|---|
| 6, 7, 12, 42, 84 | clique | 21 | 2,271 |
| 3, 7, 14, 18, 42, 63, 126 | clique | 21 | 107 |
| 3, 6, 7, 18, 28, 36, 42, 63, 84, 126 | clique | 21 | 155 |
| 6, 7, 36, 42, 252 | clique | 21 | 689 |
| 3, 6, 7, 14, 18, 42, 63, 252 | clique | 21 | 105 |
| 3, 7, 14, 18, 36, 42, 63, 252 | clique | 21 | 123 |
| 3, 7, 28, 36, 63, 84, 252 | clique | 21 | 105 |
| 3, 14, 18, 28, 42, 63, 84, 252 | clique | 22 | 146 |
| 7, 18, 36, 126, 252 | clique | 21 | 263 |
| 3, 7, 14, 36, 42, 63, 126, 252 | clique | 21 | 105 |
| 3, 7, 18, 28, 63, 84, 126, 252 | clique | 21 | 105 |
| 3, 6, 14, 18, 21, 28, 63, 84, 126, 252 | clique | 22 | 30 |
| 6, 9, 14, 18, 21, 28, 63, 84, 126, 252 | clique | 22 | 34 |
| 6, 14, 21, 28, 36, 63, 84, 126, 252 | clique | 22 | 140 |
| 3, 14, 28, 42, 63, 84, 126, 252 | clique | 22 | 224 |
| 9, 14, 21, 28, 42, 63, 84, 126, 252 | clique | 22 | 38 |
| 6, 12, 14, 21, 28, 42, 63, 84, 126, 252 | clique | 22 | 292 |
| 14, 18, 21, 28, 36, 42, 63, 84, 126, 252 | clique | 22 | 170 |
| 3, 6, 12, 14, 18, 21, 28, 36, 42, 63, 126, 252 | undecided | 22 | 48 |
| 6, 9, 12, 14, 18, 21, 28, 36, 42, 63, 126, 252 | undecided | 22 | 38 |
| 3, 6, 12, 14, 21, 28, 63, 84, 126, 252 | undecided | 22 | 36 |
| 6, 7, 12, 14, 18, 21, 28, 63, 84, 126, 252 | undecided | 21 | 141 |
| 6, 7, 14, 21, 36, 63, 84, 126, 252 | undecided | 21 | 145 |
| 6, 7, 12, 14, 21, 36, 63, 84, 126, 252 | undecided | 21 | 133 |
| 6, 7, 12, 21, 28, 36, 63, 84, 126, 252 | undecided | 21 | 147 |

## What the result rests on

- Proved by hand in the scripts' docstrings, not in Lean: the Delsarte bound for a clique; the
  row form of Φ_d | A (linear disjointness of the cyclotomic fields of 4, q and 9); the symmetry
  break of the clique search; the reduction of the failed tiling test to the cases by translation.
- Computed: the row form agrees with exact division by Φ_d on 601 rhythms for each length; the
  Delsarte and Farkas certificates are checked exactly; the clique search is plain integer work.
  On 180 the clique search without the Delsarte filter (the first version) gives the same 20
  zero sets, and GLPK's own floating-point branch and bound finds no rhythm either.
- Checked: step 3 finds a rhythm when one exists (a tile with zero set {3, 5, 15}; a non-tiling
  rhythm without the pattern).

## Toward a Lean proof (measured on 180)

- Step 3: a checker run by `decide +kernel` (core Lean, no `native_decide`) takes about 0.1 s of
  kernel time per leaf, so about 4 minutes for the 4,225 nodes of 180. Its soundness proof (the
  Farkas inequality over the tree) is not written.
- Step 2 is the hard part: the 90 maximal clique-free zero sets of 180 need 5.5·10^7 nodes of
  clique search, far too many for the kernel. The Delsarte certificates settle 24 of the 90.
  A route around it: certify instead that the minimal zero sets that no non-tiling rhythm has
  are unrealisable (step 3 style), and the clique bound only for the realisable ones, whose
  Delsarte bounds seen so far are at most 6. A first search for those minimal zero sets
  (next section) did not finish.

## The hybrid route on 180: what a search showed

Call a zero set Z *realisable* when some 15-onset rhythm A on 180 pulses fails the tiling test
and has Z ⊆ Z_A. The hybrid route needs the minimal zero sets in D that are not realisable, each
with a step-3 certificate. A search walked up D from the smallest zero sets: for each zero set
all of whose one-smaller subsets are realisable, it looked for a rhythm (simulated annealing,
then GLPK), and else ran the exact branch and bound of step 3.

**Lemma (fibres mod 4).** Let N = 4M with M odd, A ⊆ ℤ/N, and F_j the set of onsets of A that
are ≡ j mod 4. If p is an odd prime and Φ_{4p} | A, then p divides |F_0| − |F_2| and
|F_1| − |F_3|.

*Proof.* Write a primitive 4p-th root of unity as ζ = ιω, with ι of order 4 and ω of order p.
Put G_j(y) = Σ_{a ∈ F_j} y^(a mod M). Then A(ζ) = (G_0 − G_2)(ω) + ι (G_1 − G_3)(ω), and 1, ι are
linearly independent over ℚ(ω), so both differences vanish at every primitive p-th root: Φ_p
divides G_0 − G_2 and G_1 − G_3 in ℤ[y]/(y^M − 1). Since Φ_p | y^M − 1, evaluation at 1 is
defined on that ring, and Φ_p(1) = p divides (G_0 − G_2)(1) = |F_0| − |F_2|; likewise for
F_1, F_3. ∎

With |A| = 15 and 12, 20 ∈ Z_A, both differences are multiples of 15, so each is 0 or ±15. They
are not both 0, since Φ_4 ∤ A (the same argument with p replaced by 1). So all 15 onsets lie in
one class mod 4. General-purpose search misses such rhythms; annealing restricted to one class
mod 4 (or mod 2) finds them at once.

**Found.** 29 realisable zero sets, each with a rhythm checked exactly; 14 of them are maximal
among those found:

| Zero set Z_A | A rhythm |
|---|---|
| {5, 6, 9} | 8, 13, 15, 24, 39, 51, 66, 88, 90, 102, 122, 126, 135, 137, 154 |
| {6, 9, 30} | 36, 44, 53, 59, 70, 74, 89, 95, 110, 112, 120, 127, 128, 140, 141 |
| {6, 9, 45} | 0, 7, 15, 30, 33, 51, 63, 67, 82, 93, 95, 126, 155, 156, 170 |
| {6, 18, 30} | 7, 33, 34, 39, 43, 49, 63, 77, 87, 105, 109, 119, 143, 150, 168 |
| {3, 5, 6, 18} | 0, 17, 19, 45, 51, 64, 74, 83, 103, 111, 127, 135, 151, 167, 173 |
| {3, 6, 12, 18} | 11, 15, 22, 41, 79, 85, 103, 105, 109, 122, 150, 161, 165, 167, 171 |
| {3, 6, 15, 18} | 5, 7, 47, 75, 81, 87, 90, 117, 127, 136, 140, 145, 161, 167, 175 |
| {3, 6, 18, 90} | 3, 23, 27, 48, 53, 61, 87, 91, 100, 121, 125, 145, 147, 170, 173 |
| {5, 9, 10, 12, 18} | 0, 14, 22, 24, 48, 82, 88, 90, 114, 116, 138, 146, 150, 156, 162 |
| {3, 5, 6, 10, 12, 20} | 0, 16, 36, 48, 56, 68, 80, 84, 88, 112, 124, 140, 144, 152, 172 |
| {5, 9, 10, 18, 20, 36} | 0, 16, 32, 40, 44, 48, 56, 60, 64, 88, 132, 144, 148, 156, 172 |
| {3, 6, 12, 15, 30, 36, 60, 180} | 0, 2, 20, 22, 40, 42, 60, 80, 92, 100, 112, 120, 132, 140, 160 |
| {9, 12, 18, 36, 45, 60, 90, 180} | 0, 5, 20, 35, 40, 60, 65, 80, 95, 100, 120, 125, 140, 155, 160 |
| {5, 10, 15, 20, 30, 45, 60, 90, 180} | 6, 24, 34, 42, 60, 70, 78, 96, 106, 114, 132, 142, 150, 168, 178 |

**Proved unrealisable.** None: the search stopped before any proof finished.

**Undecided.** With a cap of 400 nodes per case, six small zero sets stayed open both ways:
{3, 45}, {6, 9, 10}, {6, 9, 12}, {3, 10, 15}, {5, 6, 15} and {5, 12, 15}. Each took about
35 minutes. On zero sets this small the linear relaxation is weak, so neither a rhythm nor a
Farkas tree comes quickly. When the search stopped, 192 zero sets were on its frontier.

**Branching on class counts** (bounds on the number of onsets in a residue class) did not help:
on the cases of {5, 6, 12, 30, 60} it gave trees of 37, 3, 25 and 1,215 nodes, against smaller
trees when branching on single onsets.

**Why both routes are open-ended.**

- Direct route: the 90 maximal clique-free zero sets need 5.5·10^7 nodes of clique search, and
  the Delsarte bound settles only 24 of them.
- Hybrid route: the zero sets left to certify are small, and their certificates are large unless
  the solver is given structure such as the lemma above. Each such lemma also needs a Lean
  proof. Neither the number of zero sets nor the size of their certificates is known, so the
  cost of a Lean proof of the 15-onset case cannot be bounded yet.
