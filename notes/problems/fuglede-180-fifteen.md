# 15 onsets on 180 pulses: the computation

Part of [fuglede-dim-1.md](fuglede-dim-1.md). Exploration by computer, not a Lean proof.

**Result (computed).** No 15-onset rhythm of ℤ/180 is spectral without tiling. With the Lean
results for the other sizes, Fuglede's conjecture (spectral ⇒ tile) holds on 180 pulses, by
computer for 15 onsets.

## The two steps

1. `scripts/fuglede_180_fifteen.cpp`. A 15-onset rhythm A is spectral exactly when the graph on
   ℤ/180 that joins x, y when the order of x − y is in Z_A has a 15-clique. The program runs over
   the zero sets that fail the tiling test (3, 5, 15 all in Z_A, or 9, 5, 45 all in Z_A:
   Coven–Meyerowitz, J. Algebra 212 (1999), Theorems A and B1) and keeps those with a 15-clique:
   2,327 of 18,173, with 20 minimal ones.
2. `scripts/fuglede_180_fifteen_realise.py`. For each minimal zero set P, no 15-subset A of ℤ/180
   has Φ_d | A for all d in P and fails the tiling test. Each Φ_d test becomes φ(d) rational rows
   with coefficients in {−1, 0, 1} (one factor per prime, on the coordinates a mod 4, a mod 5,
   a mod 9); the failure of the tiling test splits, up to translation, into 15 or 16 cases with one
   or two strict inequalities. Branch and bound decides each case; every leaf has a Farkas
   certificate checked in exact rational arithmetic (GLPK only proposes it).

| P (minimal zero set) | cases | nodes |
|---|---|---|
| 5, 6, 12, 30, 60 | 15 | 20,805 |
| 3, 10, 30, 45, 90 | 16 | 7,014 |
| 9, 10, 15, 30, 45, 90 | 16 | 52 |
| 3, 5, 6, 18, 30, 36, 45, 60, 90 | 15 | 101 |
| 5, 6, 30, 36, 180 | 15 | 445 |
| 3, 10, 18, 30, 45, 180 | 16 | 138 |
| 3, 5, 18, 30, 36, 45, 180 | 15 | 103 |
| 3, 20, 45, 60, 180 | 16 | 2,008 |
| 9, 15, 20, 45, 60, 180 | 16 | 24 |
| 3, 5, 10, 12, 18, 36, 45, 60, 180 | 15 | 99 |
| 3, 5, 10, 12, 30, 36, 45, 60, 180 | 15 | 75 |
| 5, 18, 36, 90, 180 | 15 | 1,311 |
| 6, 10, 15, 30, 36, 45, 90, 180 | 16 | 132 |
| 10, 15, 18, 30, 36, 45, 90, 180 | 16 | 194 |
| 6, 10, 12, 15, 45, 60, 90, 180 | 16 | 176 |
| 6, 9, 10, 15, 18, 45, 60, 90, 180 | 16 | 34 |
| 6, 12, 15, 20, 30, 45, 60, 90, 180 | 16 | 246 |
| 6, 10, 15, 36, 45, 60, 90, 180 | 16 | 112 |
| 15, 18, 20, 36, 45, 60, 90, 180 | 16 | 136 |
| 6, 15, 20, 30, 36, 45, 60, 90, 180 | 16 | 110 |

No pattern survives, so there is no pair (A, Z_A) to show. The run takes about 5 minutes.

## What the result rests on

- Proved by hand in the script's docstring, not in Lean: the row form of Φ_d | A (linear
  disjointness of the cyclotomic fields of 4, 5 and 9), and the reduction of the failed tiling
  test to the cases by translations.
- Computed: the row form agrees with exact division by Φ_d on 601 rhythms; the clique search of
  step 1; the certificates of step 2. GLPK's own branch and bound (floating point, same rows)
  also finds no solution in any of the 313 cases.
- Checked: the search finds a rhythm when one exists (a tile with zero set {3, 5, 15}; a
  non-tiling rhythm without the pattern).
- Not done: a Lean proof. The search trees have 33,315 nodes in all; a Lean check would need
  them as data, or a shorter argument.
