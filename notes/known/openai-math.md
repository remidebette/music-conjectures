# openai/math: what it holds for this repository

Source: [openai/math](https://github.com/openai/math) at commit
`0364b3e06d1c3b91010358658966a9ae79491f15` (Apache-2.0). It has 764 manuscripts in 382 numbered
families. About 42% of the top-line results have a Lean proof, on Lean 4.34.1 (this repository is
on 4.37).

**Before citing anything from it.** The manuscripts are AI-written preprints, not peer reviewed.
Three were withdrawn for a sign error and 14 others revised (`history.md` there); none of the
families below is named among them. Cite a paper with the commit and as "AI-written preprint, not
peer reviewed, with a Lean proof by its authors". Withdrawn and revised papers are explained in
their own README files, so look there again before citing.

Papers are under <https://github.com/openai/math/tree/main/preprints>, Lean notes under
<https://github.com/openai/math/tree/main/lean/docs> (`NNN.md`).

## Useful now

### 179. Circulant Hadamard and Barker conjectures

[Paper](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-circulant-Hadamard-conjecture-September-23-2026/paper.pdf),
[Lean note](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/179.md).

- **Claim.** A real circulant Hadamard matrix of order n > 0 exists only for n = 1 and 4
  (Thm 1.1, p. 1). Barker sequences longer than 1 have length 2, 3, 4, 5, 7, 11 or 13
  (Cor. 1.2, p. 1).
- **For us.** A circulant Hadamard row of order 4u² is the same as a cyclic difference set
  (4u², 2u² − u, u² − u) (p. 2), so none exists for u > 1. On note clocks: with 4u² notes and
  u > 1, no chord of 2u² − u notes has every interval occurring equally often. Its order
  k − λ = u² shares a prime with v = 4u², so this settles one family of the cyclic case of
  Lander's conjecture, not the conjecture. What it changes, and how far the proof reaches:
  [`wp-lander-s-conjecture.md`](../problems/wp-lander-s-conjecture.md).
- **Lean.** Theorem `OAI.CirculantHadamard.exists_iff_order_one_or_four`; statement in
  `lean/ComparatorChallenges/CirculantHadamard.lean`, proof in
  `lean/OAI/LinearAlgebra/CirculantHadamard/` (68 files, 9,496 lines). The comparator file allows
  only the axioms `propext`, `Quot.sound` and `Classical.choice`. A text search of the proof folder
  finds no `sorry`, `axiom` or `native_decide`. Even Barker lengths are in Lean too, odd ones are
  not.
- **Standing.** Wikipedia says the proof is not independently verified; MathWorld cites it.

### 382. Logarithms of primes: how well equal tunings can fit pure intervals

[Schanuel paper](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Schanuels-conjecture-December-11-2026/paper.pdf),
[Lean note](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/382.md).

- **Claim.** Every irrational real number in a certain field of path integrals (periods of curves)
  has irrationality exponent 2: fractions approximate it hardly better than they approximate an
  average number. Lean statement `irrationality_exponent` in
  `lean/ComparatorChallenges/CurvePeriodApproximation.lean` (lines 37–39). The statement is
  found in the Lean, not in the text of the papers.
- **For us (our deduction, not in the source).** log 2 = ∫₁² dx/x and log 3 = ∫₁³ dx/x are in
  that field, so the pure fifth in octaves, log₂(3/2), is too. Hence for every ε > 0, only
  finitely many equal divisions of the octave into N notes have a fifth closer than
  1/N^(2+ε) octave. 53 notes is very good (N² times the error is 0.16) and 665 better (0.04), but
  no family of tunings beats the 1/N² rule by a power of N
  (`scripts/triad_four_chord_tours_check.py` prints these numbers).
- **Fifth and major third together (our deduction, not written out).** The same series has a
  subspace theorem with such coefficients (`integer_subspace`, `CurvePeriodSubspace.lean`,
  lines 84–94). The usual argument would make the worse of the two errors at least
  1/N^(3/2+ε) for all large N. Not to be used before it is written out.
- **Also.** π and the logarithms of all primes are algebraically independent
  (`algebraicIndependent_pi_primeLogs`, `ComplexLogarithms.lean`): no polynomial relation links
  the sizes of the pure fifth and the pure third. For commas, unique factorization already says
  all we need.
- **Where it would go.** `MusicConjectures/Microtonal/FifthsSturmian.lean` has this very number
  (`fifth`) and proves it irrational; the exponent would be a remark there with its source, not a
  proof.
- **Limits.** An asymptotic statement: it gives no bound for a given N.

### 180. Barnette's conjecture, and what it suggested for our chords

[Paper](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Paired-states-and-Hamiltonian-cycles-in-cubic-bipartite-planar-graphs-September-24-2026/paper.pdf),
[Lean note](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/180.md).

- **Claim.** Every cubic bipartite planar 3-connected graph has a Hamiltonian cycle (Thm 1.1,
  p. 1). Cor. 7.2: in a cubic bipartite 3-connected graph that is Pfaffian, every path of four
  vertices lies on a Hamiltonian cycle. Pfaffian graphs include the planar ones and some others.
  The Lean has Thm 1.1, not Cor. 7.2.
- **It does not cover our 24 triads.** Computed: the P, L, R graph on 12 notes is not Pfaffian.
  The 7-note clock with thirds of 1 and 2 steps (the Heawood graph) is.
- **But its conclusion holds for them (computed).** Every progression of four different triads by
  P, L, R moves continues to a closed tour of all 24 (144 of 144), and so does every one of five
  (288 of 288). At six it stops: 552 of 576; at seven 792 of 1,056; at eight 1,044 of 2,016. The
  graph has 62 such tours, up to start and direction. The four-chord property also holds in the
  21 other 3-connected triad graphs tried, from 3 to 24 notes (some are the same graph twice).
  Scripts: `scripts/triad_four_chord_tours.py` (all graphs, Pfaffian test) and
  `scripts/triad_four_chord_tours_check.py` (the 24 triads, by listing every tour).
- **Question for later.** Does every 3-connected triad graph, on any note clock, have the
  four-chord property? Not compared with the literature yet.

## Less useful, kept for later

| Family | Claim | Why it could matter | Why not now |
|---|---|---|---|
| **021** Jacobsthal's function | Any run of C·k² consecutive whole numbers has one prime to a given n with k prime factors (Lean, with a slightly better bound) | How far apart the steps that generate a whole note clock can be | C is not given, and for our note clocks the answer is a short count |
| **029** Artin's primitive roots | Every whole number except −1 and squares is a primitive root of infinitely many primes (no Lean) | Prime note clocks where multiplying by 2 or 3 runs through every interval | We work one note clock at a time |
| **383** abc conjecture, with an explicit threshold | c ≤ max(tower of twos, rad(abc)^(1+ε)) | A comma is a ratio of nearby numbers with small primes, so abc limits how small commas get | The threshold is a tower of exponentials, useless for real commas |
| **131** Switch chain mixes fast | Random edge swaps reach every graph with given degrees in at most 2n⁸ steps | Beside backbites and other moves between configurations | It changes the graph; ours is fixed and the paths move |
| **237** Honeycomb self-avoiding walks | A walk of n steps spreads over about n^(3/4) | Non-repeating progressions on the unfolded Tonnetz are such walks | Asymptotic, on the infinite lattice |
| **113** Counting perfect matchings | Randomised approximate counting in every graph | A tour of the triads leaves out a perfect matching | Exact counts are easy at our sizes |
| **133** Weisfeiler–Leman refinement | Exact cost of colour refinement, high in general | We use colour refinement on the webs of chords | Hardness for general graphs, not for note clocks |
| **099, 121** Edit distance | Limits on embedding it in ℓ₁; almost-linear approximation | We compare chord progressions by edit distance | Ours are short, exact computation is instant |
| **097** Steinitz–Bergström bound | Vectors of sum zero can be reordered with partial sums at most C√d | Ordering the moves of a closed loop so that it stays near home | C is not given; d is 2 or 3 for us |
| **266** Bases and Hadamard matrices in dimension 6 | At most three mutually unbiased bases in dimension 6 (computer proof; the Lean proves only five) | Complex Hadamard matrices are the spectral side of Fuglede's conjecture | Order 6 only, and nothing on tilings |
| **380** Polynomial Hirsch conjecture is false | Some simple polytopes have very long shortest paths between vertices | Flip distances are distances on polytopes | Special polytopes, not ours |
| **076** Ultraflat Littlewood polynomials | ±1 polynomials of every large length with modulus (1 + o(1))√N on the whole unit circle; binary merit factors are unbounded, against Turyn's conjecture | On/off rhythms or chords with very even spectrum and little self-overlap (aperiodic autocorrelation) | Asymptotic; says nothing at 12, 16 or 24 steps. The merit factor is aperiodic, while the autocorrelations we use are cyclic, like the note clocks |
| **181** Erdős–Gallai cycle decomposition | Edges of any n-vertex graph split into at most Cn cycles and single edges | Near the Alspach work on splitting chord graphs into tours | Only a constant C, and cycles of any length, not Hamiltonian |
| **155** Periodic tiling fails in dimension 3 | A finite tile of ℤ³ that tiles by translation, but never periodically | Background for tiling canons | A canon tiles ℤ, where every tiling by a finite tile is periodic |
| **174** Strong thin spanning trees | Every k-edge-connected multigraph has a spanning tree with at most C/k of the edges of each cut | We count spanning trees of chord graphs | Existence of one special tree, not a count; C is not made useful for small k |
| **114** Counting common bases of two (poly)matroids | Randomised approximate counting in polynomial time | Spanning trees are matroid bases; polymatroids appear in our notes | Approximate; we want exact counts, which determinants already give |
| **134** Generalized star height at most 3 | Every regular language has an expression with at most 3 nested stars, complement allowed | Chord grammars that are regular | No effect on parsing or on any statement of ours |
| **129** Two-way automata | Exponential state lower bounds for complementing them and for simulating one-way ones | Same, automata side | Lower bounds on size only |
| **104** Mean-payoff, stochastic and parity games | Quasipolynomial deterministic algorithms | Our known-results library has determinacy of parity games | An algorithm, not needed for determinacy |
| **162** Ryser's covering conjecture is false | Counterexamples for hypergraphs | None. Listed to avoid a mix-up | A different conjecture from Ryser's on cyclic difference sets |

Family 029 has no Lean note; the others have one, and how much of each family it covers is to
be read there first. Several notes say the Lean part is weaker than the paper (076, 266) or
leaves some of it out (131, 180, 382).

Not listed, because they share only words with our topics: 159 and 160 (arithmetic progressions in
colourings), 168 (Coxeter groups), 211, 226 and 231 (random spanning trees and double dimers), 185
(infinite matroids), 354 (areas in the three-torus).

## Nothing found on

Lonely runner, Golomb rulers, flip distance, necklaces, sandpiles, homometry (chords with the
same interval content), Schur rings, vertex-transitive graphs. Nor on Fuglede's conjecture,
Cayley graphs, sumsets, permutation groups, polyominoes, Lyndon or de Bruijn words. This comes from
the summaries of all the families and a keyword search of the manuscripts' abstracts, so a result
under another name could have been missed.

## Other collections

| Collection | State |
|---|---|
| google-deepmind/formal-papers (PaperLib), AxiomMath/CFSG | Already used here |
| anthropics/formal-math | Nothing on our topics |
| AxiomMath/progression-destroying-permutations | README only: finite checks; not assessed |
| google-deepmind yearly formal-papers repositories, formal-conjectures | Not looked at yet. The next place to look |
