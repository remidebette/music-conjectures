# Lander's conjecture on difference sets (wp-lander-s-conjecture)

| | |
|---|---|
| Id | [wp-lander-s-conjecture](https://lefttosolve.com/p/wp-lander-s-conjecture) · source: [Wikipedia, Difference set](https://en.wikipedia.org/wiki/Difference_set#Ryser_and_Lander_conjectures) |
| Lean | site repository, `statements/wp-lander-s-conjecture.lean` (PR #1976) |
| Kind | formal statement refuted (abelian groups in general); one family of the cyclic case is settled by a preprint with a Lean proof (below) |
| Difficulty | 60/100 |
| Tag | C: background for mo-182266 |
| State | formal statement **refuted** on the site by a difference set of 73,536 elements in an abelian group of order 147,456, its match with the question under review there (PR [#330482](https://github.com/lefttosolve2/open-math-agents/pull/330482)) |

## The question

If an abelian group of size v contains a difference set of order n (k notes, each nonzero
difference λ times, n = k − λ > 0), and a prime p divides both v and n, then the Sylow p-subgroup of
the group is not cyclic. For a cyclic group (a note clock) every Sylow subgroup is cyclic, so the
conjecture says: on a note clock, v and n share no prime factor (this cyclic case is Ryser's
conjecture). It implies the circulant Hadamard conjecture.

Worked example: on ℤ/7, {0, 1, 3} has order 2, and 7 and 2 share no prime: consistent. On ℤ/15,
the difference set {0, 1, 2, 4, 5, 8, 10} (k = 7, λ = 3) has order 4; 15 and 4 share no prime.

## The Menon family (circulant Hadamard conjecture)

A *Menon* (or Hadamard) difference set has parameters (4u², 2u² − u, u² − u), so n = u² and
v = 4u² share every prime of u. On a note clock it is the same as a circulant Hadamard matrix of
order 4u²: put −1 on the chord's notes and +1 elsewhere; every nonzero shift then has periodic
autocorrelation 0.

- **Settled for note clocks.** OpenAI, *The circulant Hadamard conjecture*, openai/math family 179
  ([paper](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-circulant-Hadamard-conjecture-September-23-2026/paper.pdf),
  Thm 1.1, p. 1; the link with difference sets, p. 2;
  [Lean note](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/179.md),
  theorem `OAI.CirculantHadamard.exists_iff_order_one_or_four`): a real circulant Hadamard
  matrix exists only in orders 1 and 4. AI-written preprint, not peer reviewed, with a Lean proof by
  its authors (Lean 4.34.1, Mathlib, Apache-2.0); more in
  [`notes/known/openai-math.md`](../known/openai-math.md). So on a note clock of 4u² notes,
  u > 1, no chord of 2u² − u notes has a flat interval content: this is Lander's (and Ryser's)
  conjecture for the Menon parameters on every note clock.
- **What was known before.** R. J. Turyn, *Character sums and difference sets*, Pacific J. Math.
  15 (1965), 319–346: an order above 4 must be 4u² with u odd and not a prime power (Cor. 2 to
  Thm 6, p. 333; Thm 8 and its Corollary, pp. 335–336, as cited in the paper above, p. 2); no
  cyclic Menon set for u even or 1 < u < 55 (J. A. Davis, J. Jedwab, *A survey of Hadamard
  difference sets*, in *Groups, Difference Sets, and the Monster*, de Gruyter (1996), 145–156,
  Thm 1.5, p. 147). After K. H. Leung and B. Schmidt's field descent, B. Logan and M. J.
  Mossinghoff (JCMCC 101 (2017), 145–156) left 4,489 possible orders up to 4·10³⁰ (as reported in
  the paper above, p. 2). So the note clocks newly ruled out are those 4u² with u odd, u ≥ 55,
  that these tests had left open; 36, 100, 144 or 196 notes were settled long ago.

### How far the proof reaches

The proof has three steps: a descent at the prime 2 (the order is 4u², u odd), an
*alternating product* Δ(x) of character values for any x in ℤ[i][ℤ/u²] with x x* = u²
(§3: Δ(x) is a root of unity of odd order), and a last step at the prime 2 that uses the ±1
entries and the factor ℤ/4 (§4).

- **Other flat chords on note clocks: no.** The proof starts from an integer element h with
  h h* equal to the size of the group, with exactly the exponent of each cyclic Sylow subgroup
  (the remark after the character comparison lemma, §3, shows the lemma fails when the
  exponent is larger). For a difference set D, (G − 2D)(G − 2D)* = 4n + (v − 4n)G, which is a
  scalar only when v = 4n: the Menon parameters. Other scalings such as vD − (k ± √n)G give
  v²n, too large. So the method does not reach other families of flat chords (planar sets,
  Paley-type sets) without a new idea.
- **Other abelian groups (grids of notes, such as ℤ/4 × ℤ/3 × ℤ/3 = a 12-note clock times a
  3-pulse cycle): no new case.** The descent at 2 works whenever the Sylow 2-subgroup is cyclic
  (it projects onto it; this is Turyn's classical bound). The alternating-product step needs the
  Sylow p-subgroup cyclic for *every* prime p of u: at a prime q whose Sylow subgroup is not
  cyclic, the character values need not be units above q, and Δ(x) need not be an algebraic
  integer, so the root-of-unity argument fails. With every Sylow subgroup cyclic the group is
  cyclic, so the proof gives nothing beyond note clocks.
- **The hypothesis is needed.** On ℤ/4 × ℤ/3 × ℤ/3 there is a (36, 15, 6) difference set
  (`scripts/menon_difference_sets.py` finds one and checks it); its Sylow 3-subgroup ℤ/3 × ℤ/3 is
  not cyclic, as Lander's conjecture requires. Such groups are known to carry Menon sets
  (D. Jungnickel, B. Schmidt, *Difference sets: an update*, in *Geometry, Combinatorial Designs
  and Related Structures*, LMS Lecture Note Ser. 245 (1997), Theorem 2.4). With a cyclic Sylow
  3-subgroup ℤ/9 (ℤ/2 × ℤ/2 × ℤ/9, ℤ/36) the exponent bound for a self-conjugate prime excludes
  them (same survey, Theorem 2.5; K. T. Arasu, J. A. Davis, J. Jedwab, *A nonexistence result for
  abelian Menon difference sets using perfect binary arrays*, Combinatorica 15 (1995), 311–317),
  and the script's search finds none there.
- **Open, near it.** An abelian group ℤ/4 × P where some odd Sylow subgroup is cyclic, some is
  not, and no prime is self-conjugate (for example ℤ/4 × ℤ/3 × ℤ/3 × ℤ/25: 5 is not
  self-conjugate modulo 12). Lander's conjecture says no Menon set; neither family 179 nor the
  exponent bound reaches it. A version of Δ that pairs only the cyclic directions would need
  control of the values above the other primes, which is the missing piece.

## In music

- **Our reading**: on a note clock, it would forbid flat-interval chords whose order shares a factor
  with the note clock's size. On 12 and 24 notes there are no nontrivial difference sets at all
  ([mo-182266](mo-182266.md)), so nothing musical is at stake there. The Menon family is the case
  "half the notes, give or take": on 36 notes a 15-note chord, on 100 notes a 45-note chord, each
  interval equally often; none exists on any note clock.
- **A grid version exists.** The 15-element set above in ℤ/4 × ℤ/3 × ℤ/3 ≅ ℤ/12 × ℤ/3 reads as
  15 (note, pulse) events on a 12-note clock and a 3-pulse cycle in which every nonzero pair
  (interval, time shift) occurs exactly 6 times.

## For Hearsight

- Background only. **24 notes**: nothing.

## What could be proved here

- The Menon family on note clocks: port family 179's Lean proof (68 files, Lean 4.34.1 to 4.37),
  or cite it; a copied dependency is the maintainer's decision.
- **Small note clocks, up to 500 notes** (`scripts/lander_small_clocks.py`): 143 parameter sets
  (k ≤ v/2) have an order k − λ sharing a prime with v. Schützenberger's square condition and the
  self-conjugate prime test rule out 129. Left: (70, 24, 8), (141, 36, 9), (154, 18, 2),
  (177, 33, 6), (276, 100, 36), (286, 96, 32), (330, 141, 60), (345, 129, 48), (351, 126, 45),
  (429, 108, 27), (441, 56, 7), (448, 150, 50), (465, 145, 45), (495, 39, 3). Of these, 70 and
  154 notes are ruled out in Lean by multipliers (`onlyTrivialDifferenceSets_70`,
  `onlyTrivialDifferenceSets_154`), and 286 falls on paper by the multiplier 2. These small
  cases are known in the literature (L. D. Baumert, *Cyclic Difference Sets*, Lecture Notes in
  Math. 182, Springer (1971); D. M. Gordon's tables), so this is a check, not a new result.
- **Lemma R** in Lean (a prime dividing both v and k − λ, under the self-conjugacy hypothesis)
  would serve this note and the shared-note web problem (231 notes); one place to write it.

## Not verified

- The ℤ/15 example was checked by a one-line Python count (every nonzero difference 3 times).
- The reach of the proof above is an argument on paper about the published proof, not a theorem
  in Lean.
