# 15 onsets on 180 pulses, 21 onsets on 252: the computation

Part of [fuglede-dim-1.md](fuglede-dim-1.md). Exploration by computer, not a Lean proof.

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
  Delsarte bounds seen so far are at most 6. The number of those minimal zero sets is not known.
