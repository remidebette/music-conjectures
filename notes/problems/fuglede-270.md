# 15 and 45 onsets on 270 pulses: the computation

Part of [fuglede-dim-1.md](fuglede-dim-1.md). Exploration by computer, not a Lean proof. The
method is the one of [fuglede-36q.md](fuglede-36q.md), for 270 = 2 · 3³ · 5: on 270 pulses the
steps of `scripts/fuglede_three_primes.py` leave only the sizes 15 and 45.

**What is known.** 270 = 3³ · 2 · 5 has the form p^n q r, so Fuglede's conjecture holds on 270
pulses, for every size: T. Zhang, *A group ring approach to Fuglede's conjecture in cyclic groups*,
Combinatorica 44 (2024) 393–416, Theorem 1.2, p. 2 of arXiv:2210.15174v2; also A. Uyar, preprint,
doi:10.5281/zenodo.25109611, Theorem A p. 1. "Open" and "left" below mean: not settled by these
computations.

**Result (Lean) for 15 onsets.** Every spectral rhythm of 15 onsets tiles
(`exists_isTiling_of_card_eq_fifteen`, `SpectralTwoHundredSeventy.lean`), by the numbers of pairs; with
the other sizes, `fugledeOnClock_twoHundredSeventy`. The computation below, found first, is
independent of it.

A second computation, `scripts/fuglede_pair_counts.py`, agrees: it uses only the numbers of pairs by
order, for the rhythm and its spectrum, and takes less than a second (a solver's answer, with no
certificate); the Lean proof uses the same conditions.

**Result (Lean) for 45 onsets.** Every spectral rhythm of 45 onsets tiles
(`exists_isTiling_of_card_eq_fortyFive`, `SpectralOddSize.lean`; the argument is at the end of this
note). The computation alone left one zero set: its first two steps leave nine, the third rules out
eight and did not decide {3, 9, 10, 30, 90, 135, 270}.

## The steps

A rhythm A of K onsets has the zero set Z_A = {d | 270, d > 1 : Φ_d | A}. It is spectral exactly
when the Cayley graph on ℤ/270 that joins x and y when the order of x − y is in Z_A has a
K-clique (the spectrum). Both sizes have two prime factors, so A tiles exactly when (T1) and (T2)
hold: 5 is in Z_A, exactly v₃(K) of 3, 9, 27 are, and 5 · 3^i is in Z_A for each 3^i in Z_A
(Coven and Meyerowitz, J. Algebra 212 (1999), Theorems A and B1). 2 is not in Z_A, and at most
v₃(K) of 3, 9, 27 are, since the Φ_s(1) of the prime powers s in Z_A multiply to a divisor of K.

1. `scripts/fuglede_270_delsarte.py` lists the zero sets that fail the tiling test and drops
   those whose Delsarte bound is below K (exact dual certificates).
2. `scripts/fuglede_cyclic_cliques.cpp` (any N up to 320) searches the rest for a K-clique, and
   prints the minimal zero sets with a clique and the zero sets whose search passed the node limit.
3. `scripts/fuglede_270_realise.py` asks, for each of those, whether a K-onset rhythm with all
   those zero divisors fails the tiling test: Φ_d | A becomes φ(d) rational rows in the
   coordinates a mod 2, a mod 5 and the three base-3 digits of a mod 27, and the failure of the
   tiling test becomes cases up to translation and to multiplication by units ≡ 1 mod 54. Each
   case is an integer program, decided by branch and bound with exact Farkas certificates.

The rows agree with exact division by Φ_d on 600 rhythms of each size (2,223 and 1,226
divisibilities).

| | 15 onsets | 45 onsets |
|---|---|---|
| non-tiling zero sets | 6,656 | 13,568 |
| left by the Delsarte bound | 1,361 | 134 |
| with a clique: minimal ones | 18 (1,320 in all) | 3 (88 in all) |
| clique search undecided (3·10^8 nodes) | 0 | 6 |
| cases in step 3 | 3,420 | 9 zero sets, about 42 cases each |
| step 3 | all infeasible, 39,820 nodes | 8 zero sets ruled out; 1 open (43 cases) |

The 18 minimal zero sets of 15 onsets, with the nodes of their 190 cases:

| Zero set | Nodes |
|---|---|
| {3, 10, 30, 45, 90} | 6,094 |
| {9, 10, 15, 30, 45, 90} | 240 |
| {3, 45, 135} | 18,322 |
| {9, 15, 45, 135} | 252 |
| {15, 27, 45, 135} | 276 |
| {3, 45, 270} | 6,730 |
| {9, 15, 45, 270} | 244 |
| {3, 18, 135, 270} | 546 |
| {6, 9, 18, 135, 270} | 326 |
| {3, 10, 30, 135, 270} | 3,500 |
| {10, 15, 27, 30, 135, 270} | 236 |
| {3, 90, 135, 270} | 1,416 |
| {9, 10, 90, 135, 270} | 400 |
| {15, 27, 90, 135, 270} | 252 |
| {9, 30, 90, 135, 270} | 340 |
| {10, 27, 45, 90, 135, 270} | 208 |
| {27, 30, 45, 90, 135, 270} | 208 |
| {6, 27, 45, 54, 90, 135, 270} | 230 |

The case "no 5 in Z_A" is the hard one: 17,111 nodes for {3, 45, 135}; most of the other cases
close in one node. Step 3 took about two hours with five workers.

The nine zero sets of 45 onsets, all with 90, 135 and 270, with step 3:

| Zero set | From step 2 | Step 3 |
|---|---|---|
| {3, 9, 10, 30, 90, 135, 270} | clique | open |
| {3, 10, 27, 30, 45, 90, 135, 270} | clique | no rhythm, 663 nodes |
| {9, 10, 15, 27, 30, 45, 90, 135, 270} | clique | no rhythm, 63 nodes |
| {3, 6, 10, 15, 27, 45, 54, 90, 135, 270} | undecided | no rhythm, 59 nodes |
| {3, 6, 10, 15, 18, 27, 45, 54, 90, 135, 270} | undecided | no rhythm, 59 nodes |
| {3, 5, 6, 9, 18, 30, 45, 54, 90, 135, 270} | undecided | no rhythm, 78 nodes |
| {3, 5, 6, 27, 30, 45, 54, 90, 135, 270} | undecided | no rhythm, 80 nodes |
| {3, 5, 18, 27, 30, 45, 54, 90, 135, 270} | undecided | no rhythm, 68 nodes |
| {3, 5, 6, 18, 27, 30, 45, 54, 90, 135, 270} | undecided | no rhythm, 62 nodes |

## Where the computation for 45 onsets stops

On {3, 9, 10, 30, 90, 135, 270} the linear relaxation is weak: none of its 43 cases closed within
300 nodes, nor the first four tried within 2,000 nodes (about 4 minutes each), and its case "no 5"
was still open after 3,000 nodes. Simulated annealing found no rhythm for it either. The other
eight zero sets need 59 to 663 nodes each. A way on is structure that the rows do not
give to the linear relaxation. For example, the fibre argument of
[fuglede-36q.md](fuglede-36q.md) (there mod 4) works mod 2 here. Let G₀ and G₁ be the masks, on
ℤ/135, of the even and the odd onsets. If Φ_{2m} | A for an odd m, then Φ_m divides G₀ − G₁.
When 10, 30, 90 and 270 are all in Z_A, G₀ − G₁ is therefore a multiple of Φ₅(y²⁷): it is constant
on the cosets of the subgroup of order 5. That splits A into whole cosets of the subgroup of
order 5 of ℤ/270 and pairs {a, a + 135}.

## The last zero set, by hand

For a spectral rhythm the same reduction modulo 2 closes the case, with no search. Let A have 45
onsets, a spectrum, and the zero set above.

1. 45 is odd, so no two onsets of A differ by 135 (that would put Φ₂ in the mask of the spectrum,
   and 2 would divide 45). So A is sent one to one to a set A' of 45 pulses of ℤ/135.
2. Modulo 2, Φ_{2d} = Φ_d for odd d. So 3, 9, 10, 30, 90 and 135 in Z_A say that, over the field of
   two elements, Φ_d divides the mask of A' for d = 3, 9, 5, 15, 45, 135: all the divisors but 1, 27.
3. The frequencies left, of orders 1 and 27, are those of functions that repeat every 27 pulses. So A'
   is a set A'' of 9 pulses of ℤ/27, repeated 5 times.
4. Φ₃Φ₉ divides the mask of A'' modulo 2: the nine classes modulo 9 hold numbers of points of the
   same parity. They add up to 9, so each holds one.
5. So A'' with the entries {0, 9, 18} fills ℤ/27, and A tiles ℤ/270.

The Lean proof does not look at zero sets: it uses the same reduction on the spectrum, for every
length 2^e·p^(n+1)·q and p^n·q onsets, with p < q odd primes.

## What the result rests on

The same as for 180 and 252 ([fuglede-36q.md](fuglede-36q.md), "What the result rests on"),
with these additions:

- The cases of step 3 are proved by hand in the docstring of `fuglede_270_realise.py`: the
  translations by 54, 10, 30 and 90, and the units ≡ 1 mod 54.
- For 15 onsets the clique search has no undecided zero set, so every zero set of a
  counterexample contains one of the 18 minimal ones.
