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

## Less useful, kept for later

| Family | Claim | Why it could matter | Why not now |
|---|---|---|---|
| **076** Ultraflat Littlewood polynomials | ±1 polynomials of every large length with modulus (1 + o(1))√N on the whole unit circle; binary merit factors are unbounded, against Turyn's conjecture | On/off rhythms or chords with very even spectrum and little self-overlap (aperiodic autocorrelation) | Asymptotic; says nothing at 12, 16 or 24 steps. The merit factor is aperiodic, while the autocorrelations we use are cyclic, like the note clocks |
| **180** Barnette's conjecture | Every cubic bipartite planar 3-connected graph has a Hamiltonian cycle | The triad graph is cubic and bipartite, and we look for tours through all chords | Our graph lies on a torus, not in the plane, and its cycles are already proved here |
| **181** Erdős–Gallai cycle decomposition | Edges of any n-vertex graph split into at most Cn cycles and single edges | Near the Alspach work on splitting chord graphs into tours | Only a constant C, and cycles of any length, not Hamiltonian |
| **155** Periodic tiling fails in dimension 3 | A finite tile of ℤ³ that tiles by translation, but never periodically | Background for tiling canons | A canon tiles ℤ, where every tiling by a finite tile is periodic |
| **174** Strong thin spanning trees | Every k-edge-connected multigraph has a spanning tree with at most C/k of the edges of each cut | We count spanning trees of chord graphs | Existence of one special tree, not a count; C is not made useful for small k |
| **114** Counting common bases of two (poly)matroids | Randomised approximate counting in polynomial time | Spanning trees are matroid bases; polymatroids appear in our notes | Approximate; we want exact counts, which determinants already give |
| **134** Generalized star height at most 3 | Every regular language has an expression with at most 3 nested stars, complement allowed | Chord grammars that are regular | No effect on parsing or on any statement of ours |
| **129** Two-way automata | Exponential state lower bounds for complementing them and for simulating one-way ones | Same, automata side | Lower bounds on size only |
| **104** Mean-payoff, stochastic and parity games | Quasipolynomial deterministic algorithms | Our known-results library has determinacy of parity games | An algorithm, not needed for determinacy |
| **162** Ryser's covering conjecture is false | Counterexamples for hypergraphs | None. Listed to avoid a mix-up | A different conjecture from Ryser's on cyclic difference sets |

All ten have a Lean note in that repository; how much of each family it covers is to be read in
that note first.

## Nothing found on

Lonely runner, Golomb rulers, flip distance, necklaces, sandpiles, homometry (chords with the
same interval content), Schur rings, vertex-transitive graphs. This comes from a keyword search of
the list of families, so a result under another name could have been missed.

## Other collections

| Collection | State |
|---|---|
| google-deepmind/formal-papers (PaperLib), AxiomMath/CFSG | Already used here |
| anthropics/formal-math | Nothing on our topics |
| AxiomMath/progression-destroying-permutations | README only: finite checks; not assessed |
| google-deepmind yearly formal-papers repositories, formal-conjectures | Not looked at yet. The next place to look |
