# The sandpile group of the Tonnetz

Learning path: [`../learning/spanning-trees.md`](../learning/spanning-trees.md).

Left to Solve cluster: [mo-484430](https://lefttosolve.com/p/mo-484430) (**formalized and solved**, PR `#245473`), with
[mo-355788](https://lefttosolve.com/p/mo-355788),
[mo-484596](https://lefttosolve.com/p/mo-484596),
[mo-484625](https://lefttosolve.com/p/mo-484625),
[mo-484670](https://lefttosolve.com/p/mo-484670) and
[mo-178545](https://lefttosolve.com/p/mo-178545) (the last has a Lean statement); the two solved
neighbours on spanning trees as a torsor of the sandpile group are
[arxiv-2203.15079](https://lefttosolve.com/p/arxiv-2203.15079) and
[mo-285327](https://lefttosolve.com/p/mo-285327).

## The question, in plain words

A **sandpile** (or critical, or Jacobian) group belongs to a connected graph: put whole numbers of
chips on the vertices, total zero; a vertex with as many chips as it has neighbours may fire one
chip along each edge; two configurations are the same when firings turn one into the other. The
group is finite, and its order is the number of spanning trees of the graph (N. Biggs,
*Chip-firing and the critical group of a graph*, J. Algebraic Combin. 9 (1999) 25–45, Thm 7.3
p. 38; the group of critical configurations as `Ker σ / Im Q`, Thm 4.2 p. 31). Its structure is
the diagonal of the Smith normal form of the Laplacian with one row and column deleted
(S. Corry, D. Perkinson, *Divisors and Sandpiles*, AMS 2018, Thm 2.33 p. 35; pages of the
authors' draft).

Our question: **what is that group for the Tonnetz?** Two graphs are meant by "the Tonnetz":

* the **note graph** of a note clock of `n` notes and a chord shape (a third `t`, a fifth `f`): each
  note joined to the notes a third `t`, a third `f - t` and a fifth `f` away. On twelve notes with
  the usual shape (`t = 4`, `f = 7`) this is the hexagonal pad layout: six neighbours, the two
  thirds and the fifth each way.
* the **triad graph**: the `n` major and `n` minor triads, each major triad joined to the three
  minor triads sharing two of its notes — the moves P, L, R of neo-Riemannian theory. Three
  neighbours each way, bipartite; it is the Cayley graph of the dihedral group of order `2n` by
  three reflections (B. Alspach, C.-Q. Zhang, Ars Combin. 28 (1989), pp. 106–107, used already in
  `MusicConjectures/Paths/FairClock.lean`).

## What we computed (`scripts/sandpile.py`, exact integer arithmetic, not proved)

Twelve notes:

| Graph | Spanning trees | Sandpile group |
|---|---|---|
| notes, thirds 3 and 4, fifth 7 (hexagonal pads) | 52 002 816 | Z/2 × Z/2 × Z/8 × Z/736 × Z/2208 |
| notes, square pads (steps 4 and 3 only) | 367 500 | Z/5 × Z/5 × Z/35 × Z/420 |
| the 24 triads under P, L, R | 156 008 448 | Z/2 × Z/2 × Z/8 × Z/736 × Z/6624 |
| the 24 triads under L, R only (one cycle) | 24 | Z/24 |

The square-pad count 367 500 agrees with `Regions.MatrixTree.det_lap12`, which the Lean
kernel checks from a triangular certificate, and with the closed form for circulant graphs
(Y. Zhang, X. Yong, M. Golin, Discrete Math. 223 (2000), Lemma 1 p. 339): a cross-check of
this script against something already proved here.

Twenty-four notes: the usual shape doubles a twelve-note shape, so both graphs fall apart into two
quarter-tone copies (`gcd(24, 6, 8, 14) = 2`) and there is no sandpile group; a musical fact worth
keeping. The nine connected shapes of 24 notes are in the script's `--table` output; for instance
the neutral-third shape `t = 1`, `f = 3` (steps 1, 2, 3) gives
Z/12 × Z/144 × Z/144 × Z/145 728 × Z/145 728 on the notes (5 284 358 088 818 688 trees) and
Z/36 × Z/144 × Z/144 × Z/145 728 × Z/145 728 on the triads.

**Three patterns, over all 1421 chord shapes of the note clocks of 5 to 42 notes, no exception**
(`scripts/sandpile.py --survey 42`):

1. the triad graph has exactly **three times** as many spanning trees as its note graph;
2. away from the prime 3, the two groups have the **same `p`-part**;
3. the invariant factors of the triad group are those of the note group with exactly **one of them
   multiplied by 3** (sometimes a new `Z/3`, as on 24 notes with steps 1, 10, 11; sometimes the
   largest, as on 12 notes: 2208 → 6624).

## The proof of pattern 1 (ours, on paper; Lean only for the identity it rests on)

Let `B` be the biadjacency matrix of any `k`-regular bipartite graph `G` on `n + n` vertices, and
let `H` be the multigraph on `n` vertices with Laplacian `L_H = k² I − BᵀB` (its off-diagonal
entries are `−(BᵀB)` ≤ 0 and its rows sum to zero, because the rows of `B` sum to `k`: so it is a
multigraph, and for the triads it is exactly the note graph, see below). Then

> **τ(G) = k · τ(H)** (spanning trees), whenever both are connected.

*Proof.* The Laplacian of `G` is `L_G = [[kI, −B], [−Bᵀ, kI]]`. For a singular value `σ` of `B`
with right singular vector `v` and left singular vector `u`, the vectors `(u, ∓v)` give
eigenvalues `k ∓ σ`. So the eigenvalues of `L_G` are `k ± σ_i` over the `n` singular values, and
`∏_i (k − σ_i)(k + σ_i) = ∏_i (k² − σ_i²)` is the product of the eigenvalues of `L_H`. The largest
singular value of a `k`-regular `B` is `k`, with multiplicity one when `G` is connected: it
contributes `0` and `2k` on the left and `0` on the right. Kirchhoff's theorem
(Kirchhoff 1847; in the form "the product of the nonzero eigenvalues over the
number of vertices") gives
`τ(G) = 2k · ∏_{i≠0}(k² − σ_i²) / 2n = k · ∏_{i≠0}(k² − σ_i²) / n = k · τ(H)`. ∎

The identity the proof turns on is proved in Lean, for any commutative ring, in
[`MusicConjectures/Chords/Sandpile.lean`](../../MusicConjectures/Chords/Sandpile.lean) (`lapTriad_mul`):

    [[kI, −B], [−Bᵀ, kI]] · [[kI, B], [Bᵀ, kI]] = [[k²I − BBᵀ, 0], [0, k²I − BᵀB]].

That `k² I − BᵀB` is the **note graph** when `B` is the triads' biadjacency matrix is also proved
there (`biadj_transpose_mul`, `biadj_mul_eq`, `biadj_mul_add_lapNote`): with the three offsets `0`, `t`, `t − f`, the
nine differences are three zeros and the six steps `± t`, `± (f − t)`, `± f` — the two thirds and
the fifth. So `H` is the **two-move graph** of the triads: two of P, L, R take a major triad to a
major triad whose root is a third or a fifth away, and that is exactly the note graph. This is the
geometric content of pattern 1.

**What the triad graph is not.** It is *not* the bipartite double cover of the note graph (that
cover would be six-regular on `2n` vertices, ours is three-regular), and it is not a `Z/2` cover
of the note graph at all: `H` is a square of it, not a quotient. This matters, because the
double-cover theory of Reiner and Tseng (below) would otherwise predict the structure. Their
Thm 1.2 p. 3 gives, for a double cover `G~ → G` with signing `σ`, an exact sequence
`0 → K(G_σ) → K(G~) → K(G) → 0` that splits on the `p`-part for every odd `p`, and
`|K(G~)| = |K(G_σ)| · |K(G)|`; with `|K(G_σ)| = 3` that would force the 3-part of the triads to be
`Z/3 ⊕` the 3-part of the notes. **It is not**: on 24 notes with the shape `t = 1`, `f = 3`, both
groups have exactly five invariant factors divisible by 3 (3-parts `3, 9, 9, 9, 9` for the notes
and `9, 9, 9, 9, 9` for the triads), checked independently of our Smith normal form by the corank
of the reduced Laplacian over the field of three elements. So pattern 3 is not an instance of that
theorem, and the pair (triads, notes) is not a cover: the quotient of the triad graph by "same
root" is the circulant with steps `t` and `t − f` (on twelve notes, the **square** pad graph, whose
group is Z/5 × Z/5 × Z/35 × Z/420 and whose order 367 500 does not divide 156 008 448), and even
that is not the base of a voltage cover giving our graph, because the lifts would join a minor
triad to two major triads a step `t` away on either side.

*(pattern 2 is now proved, and pattern 3 for every note clock (`oneFactorTripled`); and the triad graph is a
double cover of another graph: see "The factor three" below.)*

Patterns 2 and 3 have no proof. For a general `k`-regular bipartite graph (random examples in
`scripts/sandpile.py --double`), the order relation still holds, pattern 2 holds away from the
primes dividing `k`, and **pattern 3 fails**: it needs the circulant structure, or at least vertex
transitivity. Pattern 3 is the one worth attacking, and the published model for exactly this shape
of statement is Berget–Manion–Maxwell–Potechin–Reiner's Cor. 1.4 for line graphs (below).

## Bibliography

* N. Biggs, J. Algebraic Combin. 9 (1999) 25–45: Thm 3.8 p. 31, **Thm 4.2 p. 31** (critical
  configurations ↔ Ker/Im of the Laplacian), Thm 6.2 p. 36, **Thm 7.3 p. 38** (the order is the
  number of spanning trees).
* S. Corry, D. Perkinson, *Divisors and Sandpiles* (AMS 2018; pages of the authors' draft):
  **Thm 2.33 p. 35** (Smith normal form), Prop. 2.37 p. 38, Problem 2.7 p. 40 (`Jac(C_n)`, the
  cycle), matrix-tree Thm 9.3 p. 166, Cor. 9.7 p. 172.

Found by a web search for this problem:

* A. D. Mednykh, I. A. Mednykh, *On the structure of the Jacobian group for circulant graphs*,
  Doklady Math. 94(1) (2016) 445–449. Its results are also on the authors' slides
  *Circulant graphs and Jacobians*, <http://old.math.nsc.ru/conference/g2/g2s2/exptext/mednykh.pdf>:
  `Jac(C_n(s_1,…,s_k))` is the torsion of the cokernel of `A^n − I` for a companion matrix `A` of
  size `2s_k`, and for `C_n(1,2)` it is `Z/(n,F_n) ⊕ Z/F_n ⊕ Z/[n,F_n]` (three factors, Fibonacci);
  `C_n(1,3)` has five, two of them explicit. **This is the method for our note graphs** (they are
  circulant), and it bounds the number of invariant factors, which matches our tables. Its
  Thm 5 and Cor. 4 p. 448 give the group of the Möbius ladder `C_{2n}(1, n)`, which for odd `n`
  is one of our triad graphs (offsets `0, 1, −1`; see "The literature" below).
* A. D. Mednykh, I. A. Mednykh, *Cyclic coverings of graphs…*, Russian Math. Surveys 78(3) (2023)
  501–548, doi [10.4213/rm10098e](https://doi.org/10.4213/rm10098e) — a free
  English PDF is linked from
  <https://www.mathnet.ru/php/archive.phtml?jrnid=rm&option_lang=eng&paperid=10098&wshow=paper>.
  95 references. Thm 11.1 p. 537 (circulants of even degree, below), Example 11.3 p. 538 (the
  Möbius ladder, as in the Doklady note).
* A. Berget, A. Manion, M. Maxwell, A. Potechin, V. Reiner, *The critical group of a line graph*,
  Ann. Comb. 16 (2012) 449–488, doi
  [10.1007/s00026-012-0141-x](https://doi.org/10.1007/s00026-012-0141-x), preprint
  <https://arxiv.org/abs/0904.1246>. Their **Cor. 1.4** is our
  pattern 3 for line graphs: for a simple, connected, `d`-regular, **non-bipartite** `G`
  (`d ≥ 3`), the invariant factors of `K(line G)` are those of `K(G)` multiplied by `2d`, except
  the last one or two (restated as Corollary 7 p. 5 of Machacek's thesis, below). The tree
  identity of Cvetković, Doob and Sachs, `κ(line G) = d^(β−2) 2^β κ(G)` for `d`-regular `G`
  (Machacek, Theorem 4 p. 4), is the published relative of our pattern 1. The line graph is the
  two-move graph of the subdivision `sd G` on its edge side, so this is the case of a bipartite
  graph with degrees `d` and `2` of our comparison, which needs equal degrees `k` on both sides.
* V. Reiner, D. Tseng, *Critical groups of covering, voltage and signed graphs*, Discrete Math.
  318 (2014) 10–40, doi [10.1016/j.disc.2013.11.008](https://doi.org/10.1016/j.disc.2013.11.008),
  preprint <https://arxiv.org/abs/1301.2977> (pages of arXiv v3):
  Thm 1.1 p. 3 (a voltage cover by `H` gives an exact sequence
  `0 → K(G_φ) → K(G~) → K(G) → 0`, split on the `p`-part for `p ∤ |H|`, and
  `|K(G~)| = |K(G_φ)| · |K(G)|`), Thm 1.2 p. 3 (a double cover is a signed graph, split on every
  odd `p`), Prop. 9.7 p. 21, Prop. 9.9 p. 22 (a signed matrix-tree theorem), Thm 11.6 p. 28. It
  does **not** apply to our pair of graphs, and its prediction is wrong for them: see "What the
  triad graph is not" above. It would apply to a genuine double cover of the note graph, which is
  a different, six-regular graph.
* J. Machacek, *The critical group of a line graph: the bipartite case* (honours thesis,
  University of Minnesota, 2011), <https://www-users.cse.umn.edu/~reiner/HonorsTheses/Machacek_thesis.pdf>.
  It compares a regular bipartite `G` with its line graph, not with a two-move graph, and has no
  form of pattern 1. Bearing on us: Prop. 20 p. 11 (for a connected simple `d`-regular bipartite
  `G`, `K(G)` maps onto `Z/d`: for the triads, a quotient `Z/3` always), and Conjecture 17 p. 11
  (the group of the Möbius ladder `C_{2m}(1, m)`, `m` odd, whose 3-part is `Z/3^c ⊕ Z/3^c ⊕
  Z/3^(c+1)` with `3^c` the 3-part of `m`), proved by Mednykh and Mednykh (Doklady 2016, Cor. 4
  p. 448, which cites the thesis). That Möbius ladder is the triad graph of `m` notes with offsets
  `0, 1, −1`: see "The literature" below.
* A. Dartois, F. Fiorenzi, P. Francini, *Sandpile group on the graph `D_n` of the dihedral group*,
  European J. Combin. 24 (2003) 815–824, doi
  [10.1016/S0195-6698(03)00104-5](https://doi.org/10.1016/S0195-6698(03)00104-5). Their `D_n` is
  the Cayley graph of the dihedral group by a rotation, its inverse and one reflection (p. 816):
  the prism `C_n × K_2`. They give its Smith normal form for every `n` (§3, pp. 818–821: two or
  three invariant factors, never cyclic). For even `n` the prism is also one of our triad graphs,
  the one of offsets `0, 1, −1` (see "The literature" below), so their result is the triads'
  group for that shape.
* D. Lorenzini, *Smith normal form and Laplacians*, J. Combin. Theory Ser. B 98 (2008), doi
  [10.1016/j.jctb.2008.02.002](https://doi.org/10.1016/j.jctb.2008.02.002), 98(6) 1271–1300. The
  general reference on the Smith normal form of Laplacians, the way `scripts/sandpile.py`
  computes every group here: Prop. 2.6 p. 1276 (the group is killed by the product of the
  distinct nonzero eigenvalues), Remark 2.7 p. 1277 (`K(K_{a,a}) = (Z/a)^(2a−4) × Z/a²`), and
  Prop. 3.6 p. 1285, which compares `coker(M g(M))` with `coker M × coker g(M)` (see §7 below).
* I. Estélyi, J. Karabáš, A. Mednykh, R. Nedela, *The Jacobian of a graph and graph
  automorphisms*, <https://arxiv.org/abs/2206.01469> (pages of arXiv v5):
  Thm 4.3 p. 10, Cor. 4.5 and 4.6 p. 11, Lemma 2.6
  p. 5 (see §7 of "The factor three" below). **Cor. 4.6: the Jacobian of a Cayley graph of degree
  at least three of a non-abelian group is not cyclic.** Dihedral groups are
  non-abelian, so *no triad graph of any note clock has a cyclic sandpile group* — a published theorem
  that explains the shape of our whole triad column.
* J. Yang, F. Xian, *On the number of spanning trees of bicirculant graphs*,
  <https://arxiv.org/abs/2601.12899> (2026): Chebyshev closed forms for the trees
  of bicirculants, which our triad graphs are. To compare with pattern 1.
* M. Vetluzhskikh, D. Zakharov, *Critical groups in harmonic abelian quotients*,
  <https://arxiv.org/abs/2409.04629>, Thm 1.1 p. 2 (= Thm 5.3 p. 21) and Thm 5.2 p. 21: order
  formulas for abelian covers, no Smith normal form.
* D. B. Glass, C. Merino, *Critical groups of graphs with dihedral actions*,
  <https://arxiv.org/abs/1304.6011>: Thm 1.3 pp. 2–3 (for odd `n`, a harmonic action of the
  dihedral group `D_n` whose orbits have `n` or `2n` points and whose quotient is a tree: the
  critical groups of the quotients by the reflection `σ₁`, by `σ₂` and by the rotation `σ₁σ₂`
  together embed in that of the graph, with cokernel `Z/n`), Thm 5.4 p. 13 (cokernel `Z/n`, or
  `Z/n ⊕ (Z/2)^(s−1)`). They note (p. 2) that these decompositions need not split, so at the
  primes dividing `n` they bound the group only up to extension; their examples (§6) contain no
  Haar graph, ladder or prism. Whether the dihedral action on our triads meets their hypotheses
  (its reflections flip edges) was not checked. Either way it gives no 3-part, and no comparison
  with the note graph.
* No paper at all connects chip-firing or sandpile groups with music theory; the search for
  Tonnetz, neo-Riemannian and pitch-class terms beside sandpile, critical group and chip-firing
  found nothing. The nearest is J. R. Boland, L. P. Hughston, *Configurations, tessellations and
  tone networks*, <https://arxiv.org/abs/2505.08752>, which **presents the Tonnetz
  as a cubic bipartite Levi graph on the 12 major and 12 minor triads** — our triad graph — but
  computes no Jacobian. That is the gap this problem sits in.

Also useful: Mednykh's I-graph, Y-graph, Δ-graph and generalized Petersen papers
(<https://arxiv.org/abs/1703.07058>, <https://arxiv.org/abs/2111.04304>,
<https://arxiv.org/abs/2211.12007>, <https://arxiv.org/abs/1612.03372>), which are the bicirculant
Jacobian literature; Hou–Woo–Chen on `C_n²`, doi
[10.1016/j.laa.2006.02.022](https://doi.org/10.1016/j.laa.2006.02.022); Rushanan 1995 and
Ducey–Jalil, *Integer invariants of abelian Cayley graphs*, the standard tools (`p`-adic
valuations of eigenvalues against invariant factors) for the note graphs.

## Lean efforts elsewhere (step 2 of the project's method)

* **PaperLib** (google-deepmind/formal-papers v4.36.0) has the whole chip-firing side:
  [`PaperLib/Combinatorics/ChipFiring/CriticalGroup.lean`](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Combinatorics/ChipFiring/CriticalGroup.lean)
  (`SimpleGraph.criticalGroup`, `Nat.card = spanningTreeCount`, `q`-reduced divisors),
  [`.../ChipFiring/GraphJacobian/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Combinatorics/ChipFiring/GraphJacobian/Basic.lean),
  nine `Sandpile/*.lean` modules, and the Smith normal form of an integer matrix with the cokernel
  splitting in
  [`PaperLib/LinearAlgebra/Matrix/CofactorCriticalGroup.lean`](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/LinearAlgebra/Matrix/CofactorCriticalGroup.lean)
  (`exists_smith_intCokernel_and_criticalGroup`, `intCriticalGroupEquivIntCokernelSubmatrixNe`).
  The proofs are AI-written and agent-reviewed.
* **Mathlib** has the Laplacian
  ([`Mathlib/Combinatorics/SimpleGraph/LapMatrix.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Combinatorics/SimpleGraph/LapMatrix.lean))
  and an abstract Smith normal form over a PID for modules
  ([`Mathlib/LinearAlgebra/FreeModule/PID.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/LinearAlgebra/FreeModule/PID.lean)),
  but **no** matrix-tree theorem, **no** critical group (zero hits for "sandpile"), and no
  divisibility chain or uniqueness of invariant factors.
* **Tau Ceti** has the Smith normal form over ℤ properly, with uniqueness of the invariant factors
  (`TauCeti/LinearAlgebra/Matrix/SmithNormalForm/Int.lean`: `Matrix.smith_normal_form_unique`) and
  the minors characterisation (`.../InvariantFactor.lean`), plus the directed matrix-tree theorem
  (`TauCeti/Combinatorics/WeightedDigraph/MatrixTree.lean`) and spanning trees
  (`.../SimpleGraph/RootedForest.lean`). Its **critical group is a roadmap target with `sorry`**
  (`TauCetiRoadmap/LaplacianSpectraAndSpanningTrees/Suggested.lean`:
  `nat_card_criticalGroup`, `nonempty_criticalGroup_addEquiv_reduced`,
  `nonempty_criticalGroup_addEquiv_dual`).
* Elsewhere: cslib-frontier has an independent directed matrix-tree theorem aimed at Mathlib.
  Nothing library-grade on sandpile groups outside PaperLib.

**Where it could go.** Tau Ceti's merged roadmap `LaplacianSpectraAndSpanningTrees` has the
critical (sandpile) group as its Layer 4 (seen by another thread of this project; the
leaf-exchange result was offered to the same roadmap as issue TauCetiRoadmap#4459), so that is the
natural venue for anything below.

**What is missing from Lean, and what we could offer** (the maintainer decides, result by result):
the undirected Kirchhoff theorem and the critical group in a Mathlib/Tau-Ceti-only form (Tau Ceti
has asked for them on its roadmap, and PaperLib's version cannot be offered on: it is AI-written
and Tau Ceti will not depend on it); a sandpile group of a circulant graph as the torsion of a
companion-matrix cokernel (Mednykh–Mednykh: Russian Math. Surveys 78(3) (2023), Thm 11.1 p. 537:
`Jac(C_n(s_1, …, s_k))` is the torsion of the cokernel of
`A^n − I` for the companion matrix `A` of `2k − Σ (z^{s_l} + z^{−s_l})`; for the twelve-note note
graph `C_12(3, 4, 5)` that is a 10 × 10 matrix); and, if pattern 3 gets a proof, the
invariant-factor relation between a bipartite graph and its two-move graph.

## What is in this repository

* [`MusicConjectures/Chords/Sandpile.lean`](../../MusicConjectures/Chords/Sandpile.lean): the block identity
  `lapTriad_mul`, the note clock's shift matrices, `biadj_transpose_mul`, `biadj_mul_eq` and `biadj_mul_add_lapNote` (the
  projection of the triad graph is the note graph), pattern 1 proved (`ThreeTimes`, theorem
  `threeTimes`, via Schur complement `det_submatrix_ne_lapTriad`, `natCard_intCriticalGroup_lapTriad`,
  and connectedness `det_submatrix_ne_lapNote_ne_zero`), pattern 2 proved (`sameAwayFromThree`),
  §2 of pattern 3 proved (`exists_inj_index_of_corank_one`, `corank_one_of_mul_eq_shift_sub_one`),
  and general `OneFactorTripled` stated (proved in `SandpileGeneral.lean`, with the 12-note
  Tonnetz as `oneFactorTripled_twelve`).
* [`MusicConjectures/Chords/SandpileThreePart.lean`](../../MusicConjectures/Chords/SandpileThreePart.lean)
  and [`SandpileUlm.lean`](../../MusicConjectures/Chords/SandpileUlm.lean): Step 1 of Theorem H,
  the one-box embedding, and `OneFactorTripled` from the counts of elements killed by `3^j`.
* `SandpileCirculant.lean`, `SandpileThreeAdic.lean`, `SandpileNoteCount.lean`,
  `SandpileTriadThreeAdic.lean`, `SandpileTriadCount.lean`, `SandpileReduction.lean` and
  [`SandpileGeneral.lean`](../../MusicConjectures/Chords/SandpileGeneral.lean): Theorem H and
  the reduction of §3, ending in **`oneFactorTripled`**: pattern 3 on every note clock
  ([`sandpile-conjecture-h.md`](sandpile-conjecture-h.md), "Lean").
* [`scripts/sandpile.py`](../../scripts/sandpile.py): the tables and the survey above.
* [`notes/music-anchors/sandpile-tonnetz.md`](../music-anchors/sandpile-tonnetz.md): what this
  means musically and what Hearsight could show.

## Next

1. Done: Reiner–Tseng's covering theory does not
   cover our pair (the counter-check is above), and Mednykh–Mednykh's Thm 11.1 p. 537 gives the
   note graph's group as the torsion of the cokernel of `A^12 − I` for a 10 × 10 companion matrix,
   which is the way to a closed form for every note clock. Machacek's thesis,
   Dartois–Fiorenzi–Francini, Lorenzini and Yang–Xian are now compared (§7 of "The factor
   three"): none states patterns 2 or 3; the triad groups for offsets in progression are
   published, and Lorenzini's Prop. 3.6 gives pattern 2 at the primes not dividing `2k`.
2. Done: pattern 1 (`ThreeTimes`, theorem `threeTimes`) is now proved in Lean in
   [`MusicConjectures/Chords/Sandpile.lean`](../../MusicConjectures/Chords/Sandpile.lean), using
   a Schur-complement determinant reduction (`det_submatrix_ne_lapTriad`, over `ℚ` via
   `Matrix.det_fromBlocks₁₁`) and PaperLib's cofactor isomorphism
   (`Matrix.intCriticalGroupEquivIntCokernelSubmatrixNe`), together with connectedness
   nonsingularity of the reduced note-graph Laplacian (`det_submatrix_ne_lapNote_ne_zero`).
3. The twelve-note groups by the kernel. Done for the notes, in
   [`SandpileTemperament.lean`](../../MusicConjectures/Chords/SandpileTemperament.lean)
   (`nonempty_twelve`): named along the chain of fifths, the note graph has steps 1, 3, 4, so an
   8 × 8 companion matrix `C` is enough, and it is the same for every meantone tuning (`Cⁿ − I` on
   `n` notes). For the triads, a Smith normal form certificate of the 23 × 23 reduced Laplacian
   would still do it.
4. Nothing has been sent to Left to Solve; it needs the maintainer's go-ahead, and the site must
   be read from a machine that can reach it.

## The factor three: patterns 2 and 3 proved for every note clock

Status in one line each (details below; "ours" means no source was found for it):

* **Pattern 2 is proved, in Lean**, for every note clock and shape, and more generally for every
  `k`-regular bipartite graph with `k` in place of 3 (ours): `sameAwayFromThree` and
  `natCard_criticalGroup_nsmul_eq` in [`MusicConjectures/Chords/Sandpile.lean`](../../MusicConjectures/Chords/Sandpile.lean).
  At the primes not dividing `2k` (for the triads: `p ≥ 5`) it also follows from a published
  proposition of Lorenzini applied to `lapTriad_mul` (§7); the prime 2 is ours.
* **Pattern 3 is proved on paper for every note clock and shape** (ours): the reduction of §3
  brings it to the note clock of `3^a` notes, where §2 settles the shapes of corank one modulo
  three and Theorem H ([`sandpile-conjecture-h.md`](sandpile-conjecture-h.md); it was Conjecture
  H, and is now a theorem) the rest. In Lean: §2 for every shape of corank one
  (`oneFactorTripled_of_mem_span`), and **`OneFactorTripled` for every note clock and every
  connected shape** (`oneFactorTripled`, `SandpileGeneral.lean`).
* **Scope**: pattern 3 is *not* a fact about cubic bipartite graphs, nor about bipartite double
  covers: it fails for the smallest cubic bipartite graph that is not vertex-transitive. It holds
  in every cubic Cayley graph by three involutions we tried. With five moves in place of three
  it fails even on cyclic groups.

### Notation

`G` is a `k`-regular bipartite graph with `n + n` vertices and biadjacency matrix `B` (rows: the
majors, columns: the minors), `L_G = [[k, −B], [−Bᵀ, k]]` its Laplacian, and `H` the multigraph
on the minors with Laplacian `L_H = k² − BᵀB` (for the triads, `k = 3` and `H` is the note graph:
`biadj_mul_add_lapNote`). `K(·)` is the sandpile group, the torsion of the cokernel of the
Laplacian over ℤ. Exponent lists such as `(4, 3, 2)` describe a 3-group `Z/3⁴ × Z/3³ × Z/3²`.

### 1. Two maps, one each way (proved, in Lean)

Let `up(x) = (0, x)` from the minors to all vertices, and `down(y, z) = Bᵀy + kz`. Four matrix
identities, each checked block by block (`lapTriad_mul_fromRows`, `fromCols_mul_lapTriad`,
`fromCols_mul_fromRows_zero_one`, `fromRows_zero_one_mul_fromCols`):

* `L_G · (Bx, kx) = (0, L_H x)`, so `up` maps the image of `L_H` into the image of `L_G`;
* `down ∘ L_G = L_H ∘ (second block)`, so `down` maps the image of `L_G` into that of `L_H`;
* `down ∘ up = k`, and `up ∘ down = k − L_G ∘ (first block)`.

So `up` and `down` induce maps between the cokernels, and both composites are multiplication by
`k` (`cokerMap`, `cokerMap_cokerMap`, `critMap`). For `m` prime to `k`, `up` is then injective on
the elements of `K(H)` killed by `m` and `down` on those of `K(G)`, so the two groups have as many
such elements (`natCard_le_of_comp`); this is **pattern 2** for every prime `p ∤ k`. The proof
uses nothing but the identity `BᵀB + L_H = k²`, which is why the random bipartite graphs of
`--double` obey it too.

### 2. When `up` is injective (proved on paper; in Lean for the triads)

The degree (the sum of the coordinates) is defined on both cokernels, `up` keeps it, and its
kernel is the sandpile group for a connected graph (Biggs, Thm 4.2 p. 31).
So `up` restricts to `K(H) → K(G)`, with the same kernel and cokernel as on
the whole cokernels (snake lemma):

* its **cokernel** is `ℤⁿ / (kℤⁿ + Bℤⁿ)`: the majors' block modulo the relations `ku − Bv`;
* its **kernel** is killed by `k`: if `(0, x) = L_G(u, v)` then `kx = L_H v`.

Pattern 1 (proved on paper above) says `|K(G)| = k |K(H)|`, so `|coker| = k |ker|`. The rows of
`B` sum to `k`, so the all-ones vector is in the kernel of `B` modulo `k` and the cokernel is never
trivial. **If `k` is prime and `B` has corank one modulo `k`**, the cokernel is `Z/k`, the kernel
is trivial, and `K(H)` is a subgroup of index `k` of `K(G)`. For a finite abelian `p`-group, a
subgroup of index `p` has the type of the group with one box taken off its Young diagram
(the case of a cyclic quotient of order `p` in the theory of Hall
polynomials), so **pattern 3 holds** (and pattern 2 with it). For the triads,
`B = 1 + x^t + x^{t−f}` acting on `F_3[x]/(xⁿ − 1)`, and its corank is the degree of
`gcd(1 + x^t + x^{t−f}, xⁿ − 1)` over the field of three elements. `--factor 42`: 1231
of the 1421 shapes have corank one.

### 3. Reduction to the note clock of `3^a` notes (proved on paper)

Write `R = (ℤ/3^j)[y]/(yⁿ − 1)` (the integer circulant matrices modulo `3^j`; `y` is the shift
by one note), `U = y^t`, `V = y^{t'}` with `t' = t − f`, `b = 1 + U + V` (the biadjacency
matrix) and `b* = 1 + U⁻¹ + V⁻¹` (its transpose). Over `R`, `L_G = [[3, −b], [−b*, 3]]` and
`L_H = 9 − b b*`. Counting the elements of `K(G)` and `K(H)` killed by `3^j` for every `j` fixes
their 3-parts, and these counts are read off the cokernels of `L_G` and `L_H` over `R`. Three
elementary steps (ours), checked numerically on the 56 580 connected shapes with `n < 60`:

* **(R1) Where `b` and `b*` meet, modulo 3.** `UV · b* = UV + (b − 1)`, so `UV ≡ 1` modulo
  `(b, b*)`; then `U b = U² + U + UV ≡ U² + U + 1 = (U − 1)²` modulo `(3, b, b*)`. So `(U − 1)²`
  and likewise `(V − 1)²` lie in `(3, b, b*)`. When the shape is connected (`gcd(t, t', n) = 1`),
  the only maximal ideal of `F_3[y]/(yⁿ − 1)` containing both is `(y − 1)`, so a power of `y − 1`
  lies in `(3, b, b*)`. This is where **three moves in characteristic three** matter:
  `1 + u + u⁻¹ = u⁻¹(u − 1)²` only when the prime is 3.
* **(R2) Splitting off the 3-part of the note clock.** Write `n = 3^a n'` with `3 ∤ n'` and
  `Φ = (yⁿ − 1)/(y^{3^a} − 1)`. Modulo 3, `y^{3^a} − 1 = (y − 1)^{3^a}` and
  `Φ = ((y^{n'} − 1)/(y − 1))^{3^a}` are coprime, so the two ideals are comaximal in
  `(ℤ/3^j)[y]` and `R ≅ R' × R''` with `R' = (ℤ/3^j)[y]/(y^{3^a} − 1)` and `R'' = (ℤ/3^j)[y]/(Φ)`
  (Chinese remainder theorem).
* **(R3) Nothing happens away from `y = 1`.** On `R''`, `y − 1` is a unit, so by (R1) `(b, b*)` is
  the unit ideal modulo 3, hence in `R''` (3 is nilpotent there). For a `2 × 2` matrix over a
  commutative ring whose row sum is unimodular, the cokernel is that of its determinant (add the
  second row to the first, then clear the first row by a column operation of determinant one).
  Here the row sum is `(3 − b*, 3 − b)`, which is `−(b*, b)` modulo 3, so on `R''` the cokernels
  of `L_G` and `L_H = 9 − b b*` are isomorphic.

So the 3-parts of `K(G)` and `K(H)` differ exactly as on `R'`: **the triad graph and the note
graph of the note clock of `3^a` notes, with the offsets reduced modulo `3^a`** (possibly
multigraphs).

### 4. On `3^a` notes: corank one, or Theorem H

On `R'` modulo 3, `F_3[y]/((y − 1)^{3^a})` is local, and what matters is the order of `b` at
`y = 1`:

* **`a = 0`** (`3 ∤ n`): `R' = ℤ/3^j` with `b = b* = 3`; the cokernels are `ℤ ⊕ Z/3` for the
  triads and `ℤ` for the notes. **Pattern 3 holds, with a new factor `Z/3`.** (It is generated by
  one chip on every major triad and one chip of debt on every minor triad: firing every major
  triad once moves three chips from each major to each minor, so three of it are nothing.)
* **Order one** (`3 | n` and `2t ≢ f (mod 3)`): `b ≡ (2t − f)(y − 1)` modulo `(3, (y − 1)²)`, so
  `B` has corank one modulo 3 on that factor and §2 applies. (Twelve notes with the usual shape:
  `2·4 − 7 = 1`.)
* **Order two** (`2t ≡ f (mod 3)`, the offsets `0, t, t'` are `0, 1, 2` modulo 3 up to exchanging
  `t` and `t'`): **Theorem H** ([`sandpile-conjecture-h.md`](sandpile-conjecture-h.md), ours):
  the 3-parts on `3^a` notes are `(a + 1, a, a)` for the triads and `(a + 1, a, a − 1)` for the
  notes: one box more. `--hard A` (exact Smith normal forms on 9 to 243 notes) agrees, as a
  check.

*Published for the triad side, in one family*: with offsets `−1, 0, 1` on `3^a` notes the triad
graph is the Möbius ladder `C_{2·3^a}(1, 3^a)` (major triad `g` ↦ the even vertex congruent to
`g`, minor triad `h` ↦ the odd one: checked on 5 to 29 notes, and on even note clocks the same
offsets give the prism). Its group is A. D. Mednykh, I. A. Mednykh, Doklady Math. 94 (2016),
Cor. 4 p. 448 (also their Russian Math. Surveys survey, 2023, Example 11.3 p. 538), whose
3-part, stated there, is `Z/3^a ⊕ Z/3^a ⊕ Z/3^(a+1)`: our `(a + 1, a, a)`, conjectured earlier
by Machacek (thesis, 2011, Conjecture 17 p. 11). The notes' side `(a + 1, a, a − 1)` (a
multigraph `C_n(1, 1, 2)`, not covered by those papers) and the other offsets are ours.

### 5. The triad graph is a double cover after all, of the mirror-folded graph

Correcting "What the triad graph is not" above: the triad graph is not a double cover of the
note graph, but it **is the bipartite double cover of another cubic graph**. A pitch inversion
`x ↦ c − x` exchanges major and minor triads and commutes with P, L and R; in our labels it sends
the major triad `g` to the minor triad `−g` (and back). Folding the triads along it gives a graph
`X` on `n` vertices (a major triad paired with its mirror image), where `g` is joined to `−g`,
`−g − t` and `−g − t'` (where a move fixes the pair, the edge of the triads covers a *half-loop* of `X`, in Reiner and
Tseng's sense: §9, Definition 9.1 p. 20), with adjacency matrix `BJ` (`J` the
inversion matrix, `BJ` symmetric). Then

* `L_G` commutes with the swap, and over ℤ[1/2] the cokernel of `L_G` is that of `3 − BJ` (the
  Laplacian of `X`) plus that of `3 + BJ` (its signless Laplacian, or `X` with every edge
  negative): this is Reiner and Tseng's Thm 1.2 p. 3 for the bipartite double cover, their
  Definition 7.2 p. 13 (arXiv 1301.2977v3), split at odd primes;
* `L_H = 9 − (BJ)² = (3 − BJ)(3 + BJ)`: **the note graph's Laplacian is the product of the
  folded graph's Laplacian and signless Laplacian**.

So pattern 3 compares `coker(L) ⊕ coker(6 − L)` with `coker(L(6 − L))` for `L = 3 − BJ`, 3-adically.
Away from 2 and 3 that comparison is published: D. Lorenzini, JCTB 98 (2008), Prop. 3.6 p. 1285,
says that the natural map from the torsion of `coker(M g(M))` to that of `coker M × coker g(M)`
has a kernel killed by `g(0)` and is an isomorphism on the parts prime to `g(0)` (stated for `g`
coming from a factor of the characteristic polynomial of `M`; the proof uses only `g(0) ≠ 0`).
With `g(x) = 6 − x` and the splitting above this gives pattern 2 for `p ≥ 5`; applied directly
to `M = L_G` and `g(x) = 2k − x` (where `M g(M)` is the block diagonal of `lapTriad_mul`, and
`2k − L_G` has the same cokernel as `L_G` for bipartite `G`) it gives `K(H) × K(H') ≅ K(G) × K(G)`
away from the primes dividing `2k`, `H'` the projection on the majors (for the triads `H' ≅ H`
by the inversion). Our two maps of §1 reach the prime 2 as well, and any `k`-regular bipartite
graph without the inversion.
For a general cubic graph `X` this fails (next section): the group structure of the triads is
what makes it work. (Musically: `X` is the Tonnetz folded along a mirror; see the anchors file.)

### 6. Where pattern 3 fails, where it holds (computed, `--counter`, `--double`)

* **Fails**: `K_{5,5}` minus a 4-cycle and a 6-cycle, cubic bipartite on 10 vertices, not
  vertex-transitive: `Z/3 × Z/24 × Z/24` against `Z/8 × Z/72` for its two-move graph (3-parts
  `(1, 1, 1)` against `(2)`). The smallest failure found by a random search over cubic bipartite
  graphs with 3 to 5 vertices a side. Bipartite double covers of random cubic graphs fail in 41 of
  145 trials, always with corank at least 2 modulo 3 (§2 forbids a failure at corank one), e.g. 3-parts
  `(1, 1, 1)` against `(2)` again: `Z/3 ⊕ Z/3 → Z/9`, the shape of the failure is always this.
* **Fails with five moves**: five-regular Haar graphs of `Z/n` (`n ≤ 12`), "one factor times 5"
  fails in 40 of 785, the first on `Z/10` with offsets `0, 1, 2, 3, 4`: the identity of §3 has no
  analogue for five terms in characteristic five.
* **Holds**: every cubic Haar graph of `Z/3 × Z/3`, `Z/3 × Z/6`, `Z/9 × Z/3`, `Z/6 × Z/6`
  (non-cyclic Sylow 3-subgroups, where `up` is never injective on the trivial component: the
  augmentation ideal of `F_3[Z/3 × Z/3]` is not principal); the cubic Cayley graphs of `S_4` by
  `(12), (23), (34)` and by `(12), (13), (14)`, and of a group of order 48 by `(12), (23),
  (34)(56)(78)`; and, in a scratch session not kept in the script, every cubic Haar graph of
  `S_3`, `D_4`, `Q_8`, `A_4` and `D_6`.

**Conjecture C** (ours, the natural scope): for a connected bipartite cubic Cayley graph `G` of
a finite group by three involutions (the even subgroup has index two), `K(H)` is isomorphic to a
subgroup of index three of `K(G)`, `H` the two-move graph on the even subgroup. The triad graphs
are the case of the dihedral groups (Alspach and Zhang, as above): there it is proved in Lean
(`oneFactorTripled`). **For every generalized dihedral group of a finite abelian group it is now
a theorem in Lean**: `Sandpile.tripled_of_closure_eq_top` (written out as
`Sandpile.oneFactorTripled_of_addCommGroup`,
[`SandpileAbelian.lean`](../../MusicConjectures/Chords/SandpileAbelian.lean)), for every finite
abelian group of notes `P` and every pair of steps generating it. The proof is the reduction
(R1)–(R3) of §3 to the quotient of `P` by its elements of order prime to 3, done in the group ring
`(ZMod 3^j)[P]` with the idempotent of that subgroup, and then `oneFactorTripled` when the
quotient is cyclic and H₂ below (`Sandpile.sandpile_h2`) when it is not
([`sandpile-c-lean.md`](sandpile-c-lean.md)). **Beyond those groups Conjecture C is false**: the
smallest counterexample in `--cayley` has order 36 (even subgroup `Z/3 × S₃`), and `A₅ × Z/2` is
another. It fails even when the even subgroup is a 3-group, from order 162 on (`--three-groups`):
see [`sandpile-c-nonabelian.md`](sandpile-c-nonabelian.md), with a reduction to the 3-group case.

**Conjecture H₂** (ours; now a theorem: on paper in `sandpile-h2-torus.md` and
`sandpile-h2-pairs.md`, in Lean as `Sandpile.sandpile_h2`, `MusicConjectures/Chords/SandpileH2.lean`,
with the tail read from the lattice of `(g, h)` in `Sandpile.sandpile_h2_of_level`). Let `P` be an abelian 3-group of rank two and
order `3^m`, and `0, g, h` offsets with `g, h` generating `P`. Then the 3-part of the triads'
group (the Haar graph of `P`) has type `(m + 1, m, m, m − 1, m − 1)` followed by a list of smaller
parts in which each value occurs a multiple of six times, and the 3-part of the notes' group (the
two-move graph) has the same list after `(m + 1, m, m − 1, m − 1, m − 1)`: one box less, in the
third row. So pattern 3, and Conjecture C, would hold for these groups too.
`python scripts/sandpile.py --abelian` (exact 3-adic Smith normal forms) agrees on every
generating pair of `Z/3 × Z/3` (24 pairs, no tail) and `Z/9 × Z/3` (216 pairs: 162 with no tail,
54 with six 1's), and on the pairs it lists for `Z/27 × Z/3` (no tail, or six 2's) and
`Z/9 × Z/9` (six 2's and six 1's). The rows show nothing about larger groups. There is no case
of rank three: `g` and `h` generate the group, so its Sylow 3-subgroup has rank at most two, and
for abelian groups Conjecture C is exactly Theorem H (cyclic 3-part, proved) together with H₂
(rank two).
The proof of Theorem H does not apply as it stands: its local ring becomes
`D₂ = ℤ₃[[z₁, z₂]]` (with `g = 1 + z₁`, `h = 1 + z₂` in the group ring), with two variables, and
the modules are no longer of finite rank over `ℤ₃` before the relations of the group are imposed.
The reduction (R1)–(R3) of §3 to the Sylow 3-subgroup is written (on paper) for every finite
abelian group.

**Towards H₂** (ours, proved on paper; the first is checked by `--rank-two`). Write
`s = b − 3 = z₁ + z₂` and `z = z₂`, so `D₂ = ℤ₃[[z]][[s]]`; let `M = D₂² / L_G D₂²` (generators
`e₁, e₂`, relations `3e₁ = b* e₂`, `3e₂ = b e₁`) and `𝔸 = D₂ / (9 − b b*)`: the triads' and the
notes' cokernels are `M` and `𝔸` modulo the relations of the group.

1. **One variable is enough.** `M` and `𝔸` are free of rank two over `ℤ₃[[z]]`, with bases
   `e₁, e₂` and `1, s`. (Modulo `(3, z)` the relations become `s e₁ = 0` and `s e₂ = 0`, so
   `e₁, e₂` generate by Nakayama's lemma; `M` has depth two, being the cokernel of an injective
   map of free modules over a regular ring of dimension three, hence is free over the regular
   ring `ℤ₃[[z]]` by the Auslander–Buchsbaum formula. The same for `𝔸`, where `b b* ≡ −s²`
   modulo `(3, z)`.) The action of `s` on `M` is explicit: with `w = z/(1 + z)`,

       s e₁ = 3(e₂ − e₁),    (2 − w) s e₂ = −(6 + 3z) e₁ + (6 + 3z − 2wz) e₂,

   from `b e₁ = 3 e₂` and `(1 + s − z) b* = (3 − 3z + 2wz) + (2 − w) s`. Modulo 3 this is
   `s e₁ = 0`, `s e₂ = (unit) z² e₂`: the two branches `s = 0` and `s = (unit) z²` of the curve
   `b b* = 0` modulo 3, tangent at the origin. For `P = Z/3^i × Z/3^j` with `g, h` its standard
   generators, the triads' cokernel is therefore the cokernel of `g^(3^i) − 1`, a two-by-two
   matrix (`g = 1 + s − z`) over the group ring of the one cyclic group `Z/3^j`:
   `python scripts/sandpile.py --rank-two I J` computes it this way and agrees with the graphs'
   own Smith normal forms on `Z/3 × Z/3`, `Z/9 × Z/3`, `Z/27 × Z/3` and `Z/9 × Z/9`.
2. **The triads' module is an ideal of the notes' ring.** `(u, v) ↦ 3u + b v` maps `M`
   isomorphically onto the ideal `𝔫 = (3, b)` of `𝔸` (it kills both relations because
   `b b* = 9` in `𝔸`, and it is injective because both sides have rank two over `ℤ₃[[z]]`),
   and `𝔸 / 𝔫 = D₂/(3, b) = F₃[[z]]`. In Theorem H's setting this is the statement that the
   triads' module is the maximal order: there `𝔫` is isomorphic to it. So for every abelian
   group the triads' group is the torsion of `𝔫 ⊗ Ā`, `Ā = ℤ₃[P]/(9 − b b*)` the notes' ring.
3. **What this gives, and what it does not.** With `c` the corank of `b` modulo 3
   (`dim F₃[P]/(b)`), the map of 2 induces `K(G) → K(H)` (the map `down` of §1) with kernel
   `Tor₁^{D₂}(F₃[[z]], ℤ₃[P]) ≅ (Z/3)^c` and image of index `3^(c−1)`. This fixes the orders and
   the ranks but not the types: Theorem H needed the valuations of §4 on top of it, and H₂
   needs their two-variable analogue.

4. **The curve in closed form, and its two branches.** With `g = 1 + z₁`, `h = 1 + z₂`,

       g h (b b* − 9) = F(z₁, z₂) = 2(z₁² − z₁z₂ + z₂²) + z₁z₂(z₁ + z₂),

   so `𝔸 = D₂/(F)`, and in the coordinates of 1 the curve is the quadratic
   `(2 + z)s² − z(6 + z)s + 6z² = 0` in `s`. Put `h` at a root of unity `ζ` of order `3^k`,
   `k ≥ 2`, so `z = ζ − 1` is a uniformizer of `O_k = ℤ₃[ζ]`, where 3 has valuation
   `e = 2·3^(k−1)`. The sum of the two roots has valuation 2 and their product `e + 2`: the
   Newton polygon has two slopes, both roots lie in `O_k`, with valuations 2 and `e` (the
   branches `s = (unit) z²` and `s = 0` of 1, lifted). On either branch
   `g h − 1 = s(1 + z) − z²` has valuation 2, hence `g = ζ⁻¹(1 + ε)` with `ε` of valuation 2,
   and for `i ≥ k` the element `g^(3^i) − 1` has valuation `e(i − k + 2)`: cubing triples a
   valuation below `e/2` and adds `e` to one above it, and `2·3^r` is never `e/2`. So over the
   field of fractions the map `g^(3^i) − 1` of 1 is, at each of the `2·3^(k−1)` conjugates of
   `ζ` and on each branch, multiplication by `3^(i−k+2)` times a unit. This explains the sizes
   of the tail of the sharper form below: the `4·3^(k−1)` parts coming from the roots of unity of
   order `3^k` are its `2·3^ℓ + 2·3^ℓ` parts with `ℓ = k − 1`. It does not give their values: if
   `M` were the product of the rings `O_k` on the two branches, those parts would all equal
   `i − k + 2` (twelve 2's on `Z/9 × Z/9`, where the group has six 2's and six 1's). `M` is a
   proper sublattice of that product, glued between the branches and between the orders `k`,
   and the types depend on the gluing, as the index-3 order did in Theorem H. This route stops
   here; H₂ is proved through the levels of the Tonnetz torus (`sandpile-h2-torus.md`,
   `sandpile-h2-pairs.md`; in Lean `Sandpile.sandpile_h2`).

A remark on the comparison itself: ordering the vertices as triads then notes,
`L_G = [[3, −B], [−Bᵀ, 3]]`, and `L_H = 9 − BᵀB` is three times the Schur complement of `L_G`
on the notes. Removing each triad and joining its three notes by a triangle is the star-triangle
move of electrical networks, with conductance 1/3 on each new edge; the note graph is that
network with every edge scaled by 3.

**A sharper form for standard generators** (computed with `--rank-two`, not proved). For
`P = Z/3^i × Z/3^j`, `i ≥ j ≥ 1`, `m = i + j`, `g` and `h` the standard generators, the triads'
3-part is `(m + 1, m, m, m − 1, m − 1)` followed, for each `ℓ = 1, …, j − 1`, by `2·3^ℓ` parts
equal to `m − 2ℓ` and `2·3^ℓ` parts equal to `m − 2ℓ − 1`. Checked on `(i, j)` = (1,1), (2,1),
(3,1), (4,1), (2,2), (3,2), (4,2), (3,3). Other generating pairs give other tails (the six 1's of
`Z/9 × Z/3` above).

**The curve is rational** (ours, proved on paper; item c is computed). The notes' curve
`F = 0` of 4 is a cubic with a double point at `g = h = 1`, so it has a parameter: the slope
`σ = s/z = (z₁ + z₂)/z₂` at that point. On the curve

    g = −(2σ − 3)(σ − 2)/σ,   h = (σ − 2)(σ − 3)/(σ(1 − σ)),   b = (2σ − 3)(σ − 3)/(1 − σ),

all three with zeros and poles among the six points `0, 1, 2, 3, 3/2, ∞` (substitute and
expand; the quadratic of 4 is `(2 + z)σ² − (6 + z)σ + 6 = 0` after dividing by `z²`). Three of
the six points are 0 modulo 3, which is why the prime 3 is special.

a. **A regular ring.** Let `𝔹 = ℤ₃[[z]][σ]`, with `u = σ` and `v = 6/σ = 6 + z − (2 + z)σ`. Then
   `𝔹 = ℤ₃[[u, v]]/(uv − 6)`: the bounded functions on the ring-shaped region `1/3 < |σ| < 1`,
   a regular local ring of dimension two in which `3 = uv/2`. In it

       g = (4 − 2u)(1 − v/4),   h = (u − 2)(1 − v/2)/(1 − u),   b = u²·(unit),   b* = v²·(unit),

   so `g` and `h` are each a function of `u` times a function of `v`, and the triads' Laplacian
   `[[3, −b], [−b*, 3]]` is, up to a unit in each entry, the matrix with rows `(uv, u²)` and
   `(v², uv)`. Modulo 3 the two branches of 1 are the lines `u = 0` and `v = 0`.
b. **Notes and triads differ by a condition at one point.** `𝔹/z𝔹 = ℤ₃[σ]/(σ² − 3σ + 3)` is the
   ring of integers `O` of `ℚ₃(√−3)`, an Eisenstein quadratic (J. S. Milne, *Algebraic Number Theory*, v3.08, Prop. 7.55 p. 129), with
   `σ` and `v/2 = 3 − σ` its two conjugate uniformizers. The notes' ring is
   `𝔸 = ℤ₃[[z]] ⊕ zσ ℤ₃[[z]]` (as `s = zσ`): the elements of `𝔹` whose value modulo `z` lies in
   `ℤ₃ ⊂ O`. The triads' module of 2 is `𝔫 = 3ℤ₃[[z]] ⊕ zσ ℤ₃[[z]]` (as `s² ∈ 3ℤ₃[[z]] + sℤ₃[[z]]`), and
   `σ⁻¹𝔫 = zℤ₃[[z]] ⊕ vℤ₃[[z]]`: the elements of `𝔹` whose value modulo `z` lies in `ℤ₃ v ⊂ O`.
   So both sit in `𝔹` with quotient `ℤ₃`, on which `g` and `h` act trivially:

       notes:  value at z = 0 in ℤ₃·1;        triads:  value at z = 0 in ℤ₃·v, v a uniformizer.

   This is Theorem H's picture again (an order of index 3 against the maximal order), with the
   maximal order replaced by a regular ring of dimension two.
c. **What is left** (computed, `python scripts/sandpile.py --normalised I J`, on `(I, J)` =
   (1,1), (2,1), (4,1), (2,2), (3,2), (3,3)). For `P = Z/3^i × Z/3^j` with its standard generators,
   `𝔹/(g^(3^i) − 1, h^(3^j) − 1)` is `ℤ₃²` plus a finite group of type `(m, m, m − 1, m − 1)`
   followed by the tail of the sharper form above, and the notes' and the triads' groups have that
   same tail after `(m + 1, m, m − 1, m − 1, m − 1)` and `(m + 1, m, m, m − 1, m − 1)`. So H₂ for
   these generators is two statements, neither proved: the type of that quotient of `𝔹`, a
   question about the functions `g, h` of a on the ring-shaped region and the roots of unity
   they take; and that the condition of b turns `ℤ₃² ⊕ (m, m, m − 1, m − 1)` into
   `ℤ₃ ⊕ (m + 1, m, m − 1, m − 1, m − 1)` for the line `ℤ₃·1` and into
   `ℤ₃ ⊕ (m + 1, m, m, m − 1, m − 1)` for the line `ℤ₃·v`. For other generating pairs the
   relations `g^a h^c = 1` run over another lattice of exponents and the same three modules
   apply.

d. **One side of the group can grow for free** (ours, proved on paper). Fix `j` and let
   `N` be the notes' ring or the triads' module modulo `h^(3^j) = 1`: a free `ℤ₃`-module of rank
   `2·3^j` on which the finite ring `R = 𝔸/(h^(3^j) − 1)` acts, and the group of
   `Z/3^i × Z/3^j` is the torsion of `N / x_i N` with `x_i = g^(3^i) − 1`.

   *Lemma.* If `x_i ∈ 3R`, then for every `i' ≥ i` the torsion of `N / x_{i'} N` has the parts
   of the torsion of `N / x_i N`, each increased by `i' − i`, where the parts are counted with
   their zeros up to the rank of `x_i` (here `2·3^j − 1`).

   *Proof.* `x_{i+1} = (1 + x_i)³ − 1 = 3 x_i ε` with `ε = 1 + x_i + 3 (x_i/3)²`, a unit of `R`
   because `R` is finite over `ℤ₃` and `ε ≡ 1` modulo `3R`. So `x_{i+1} N = 3 x_i N`. If `S` is the
   saturation of `x_i N` in `N` and `S / x_i N = ⊕ Z/3^(a_k)` in a Smith basis, then
   `S / 3 x_i N = ⊕ Z/3^(a_k + 1)`, and `S` is also the saturation of `3 x_i N`. ∎

   *The hypothesis holds from `i = j` on.* Modulo 3, `R` is `F₃[[z, s]]/(s(s − τ), z^(3^j))` with
   `τ = z²·(unit)` (1 above), and `x_i = (s − z)^(3^i) = s^(3^i) − z^(3^i)`. Here `z^(3^i) = 0`
   for `i ≥ j`, and `s^n = τ^(n−1) s` is a multiple of `z^(2n−2)`, zero as soon as
   `2·3^i − 2 ≥ 3^j`.

   *Consequence.* For the standard generators, the 3-parts of the notes and of the triads of
   `Z/3^i × Z/3^j`, `i ≥ j`, are those of `Z/3^j × Z/3^j` with `i − j` added to each of the
   `2·3^j − 1` parts. The sharper form above and H₂ have exactly this shape, so for these
   generators they hold for every `i ≥ j` once they hold for the square group `Z/3^j × Z/3^j`,
   which is one exact computation for each `j`. Done for `j = 1, …, 6` (the graphs' own Smith
   forms for `j = 1, 2`, `--rank-two 3 3` and `--normalised J J` for `j = 3, …, 6`; `j = 5` takes
   under a minute, `j = 6` about twenty): **H₂ and the sharper form are proved for `Z/3^i × Z/3^j`, `1 ≤ j ≤ 6`, every
   `i ≥ j`, standard generators.** The computation is exact: it works modulo `3^(m+8)`, every
   part found is at most `m + 1`, and the one pivot at or above `3^(m+6)` is the free `ℤ₃` that
   a connected graph's group carries, so no part is cut off. The square family
   `Z/3^j × Z/3^j` is now proved on paper for every `j` in `sandpile-h2-torus.md` (the Tonnetz
   torus, one step of index 3 at a time: the triads by a step, the notes by comparison with the
   triads at each level), so H₂ and the sharper form hold for `Z/3^i × Z/3^j`, every `i ≥ j ≥ 1`,
   standard generators. What stays open is the other generating pairs (f). The same lemma applies to `𝔹`, and to
   Theorem H's own setting.

e. **Pattern 3 as the rank of one map** (ours, proved on paper). Let `x = (3^r, ρ₁, ρ₂)`, `ρ₁, ρ₂`
   the two relations of the group (`g^a h^c − 1` for the two vectors `(a, c)` of a basis of the
   lattice of relations; `h^(3^j) − 1` and `g^(3^i) − 1` for standard generators), `C = D₂/(x)`, and
   `Q = 𝔸/𝔫 = D₂/(3, b) = F₃[[z]]`. Tensor `0 → 𝔫 → 𝔸 → Q → 0` with `C`.
   * `𝔸` and `𝔫` are Cohen–Macaulay of dimension two (`𝔸 = D₂/(F)`; `𝔫 ≅ M` is free over
     `ℤ₃[[z]]` by 1 of "Towards H₂"), and `x` is a regular sequence of `D₂` whose quotient is finite, so `Tor^{D₂}(−, C)` is Koszul
     homology on `x`, which vanishes above degree `3 − 2 = 1` on a module of depth two: `Tor₂^{D₂}(𝔸, C) = Tor₂^{D₂}(𝔫, C) = 0`.
   * On `Q`, `3^r` acts as 0 and `ρ₁, ρ₂` as two power series in `z` whose ideal has colength
     `c`, so `Q ⊗ C` has dimension `c` and `Tor₁(Q, C)` has dimension `2c` over `F₃`: the classes
     `(p, 0, 0)` (`p` modulo the ideal) and the syzygies `(0, u, v)` of `(ρ̄₁, ρ̄₂)`.

   The long exact sequence then ends with
   `Tor₁(Q, C) →δ 𝔫 ⊗ C → 𝔸 ⊗ C → Q ⊗ C → 0`, and `𝔫 ⊗ C`, `𝔸 ⊗ C` are the triads' and the
   notes' groups, each with one free `ℤ₃`, reduced modulo `3^r`. Counting,

       log₃ |K(G)[3^r]| − log₃ |K(H)[3^r]|  =  d_r − c,     d_r = dim of the image of δ.

   `δ` is explicit: a class `(φ₁, φ₂, φ₃)` lifts to `𝔸` and goes to `3^r φ̃₁ + ρ₁ φ̃₂ + ρ₂ φ̃₃`,
   which lies in `𝔫`, taken modulo `(x)𝔫`; the classes `(p, 0, 0)` go to `3^r p̃`. So, by
   `exists_injective_index_three` and the one-box lemma (`AddCommGroup.exists_card_torsionBy_mul_eq_of_index_eq_prime`),
   **pattern 3 holds for `P` exactly when there is a `b` with `d_r = c` for `r ≤ b` and
   `d_r = c + 1` for `r > b`**; H₂ says moreover `b = m − 1`. Pattern 1 (proved for every
   graph) gives `d_r = c + 1` once `3^r` kills both groups. What is left is a rank of an explicit
   map from a `2c`-dimensional space over `F₃`, at every `r`. The same bookkeeping on one
   variable is what Theorem H's valuations did; here the rank has to be found on the two
   branches of 4 of "Towards H₂" at once, which is where the gluing enters.

   `python scripts/sandpile.py --connecting` computes `d_r − c` from the counts of both groups,
   and the rank of the classes `(p, 0, 0)` alone (their images are `3^(r−1) up(p)`, `up` of §1).
   On `Z/3 × Z/3`, `Z/9 × Z/3` (two kinds of generating pairs) and `Z/9 × Z/9` the jump of `d_r`
   is at `r = m`, as H₂ says. The classes `(p, 0, 0)` do not carry it: their rank starts at `c`
   and falls (`9, 6, 3, 2, 1, 1` on `Z/9 × Z/9`, `r = 1, …, 6`), so from `r = 2` on the syzygy
   classes `(0, u, v)` make up the difference. A proof has to follow those.

f. **The lemma of d for any generating pair** (ours; a sketch). Write the lattice of relations
   `g^a h^c = 1` in Hermite form, with basis `(A, 0)` and `(B, C)`: `A C = 3^m`, so `A` and `C`
   are powers of 3, and `0 ≤ B < A`. Put `R = 𝔸/(g^B h^C − 1)` in place of `𝔸/(h^(3^j) − 1)`
   and `x = g^A − 1`. `R` is finite over `ℤ₃`: modulo 3, on each branch `s = 0`, `s = τ` the
   last relation is a nonzero power series in `z`. So the proof of d goes through once `x ∈ 3R`, and multiplying `A` by 3 (with `B` and `C` kept) then adds 1 to every part. Modulo
   3, `x = s^A − z^A` in `F₃[[z, s]]/(s(s − τ), (1 + s − z)^B (1 + z)^C − 1)`, so the threshold
   depends on `(B, C)` through the order of the last relation on the two branches `s = 0` and
   `s = τ`. Each family `(B, C)` then reduces to one exact computation past its threshold. This
   says nothing about the square family of d, whose base grows with `j`, nor about the infinitely
   many families `(B, C)` together; e does not either, as it stands: it turns each case into the
   rank of one map, at every `r`, but gives no recursion in `j`.

### 7. The literature

* V. Reiner, D. Tseng, arXiv 1301.2977v3: Thm 1.1 and 1.2 p. 3, Definition 7.2 and
  Example 7.3 pp. 13–14 (bipartite double cover = all-negative signing; crowns), Cor. 7.6 p. 14,
  the Smith form of `bI − aJ` p. 15, Lemma 8.3 p. 17. Their Thm 1.2 gives the splitting of §5;
  nothing on a two-step graph or on `L(6 − L)`.
* J. Yang, F. Xian, arXiv 2601.12899v2: Thm 3.1 p. 7 and Thm 4.1 p. 10: for a
  bicirculant with no inner edges (our triads: `R = T = ∅`, `s = 3`), the tree count is `ns` times
  a product, and `n s a(n)²` for odd `n`. With `R = T = ∅` their polynomial `P_1(z)` (p. 6) is
  `s² − C(z)C(1/z)`, the symbol of the note graph's Laplacian, and the product after the factor
  `s` has the shape of the circulant tree formula of Mednykh and Mednykh (Russian Math. Surveys
  2023, Thm 4.1 p. 511): the factor `s = 3` is pattern 1 again, for Haar graphs of cyclic groups,
  written as a Chebyshev product and not stated as a comparison there; tree counts only, no
  group.
* A. D. Mednykh, I. A. Mednykh, Doklady Math. 94(1) (2016) 445–449:
  Thm 1 p. 446 (the Jacobian of a circulant with even degrees is the torsion of the
  cokernel of `Ω^n − I` for a companion matrix of size `2s_k`), Thm 2 p. 447 (`C_n(1, 3)` has at
  most five invariant factors, two explicit), **Thm 5 and Cor. 4 p. 448: the Jacobian of the
  Möbius ladder `M(n) = C_{2n}(1, n)`**, with its Sylow 3-subgroup `Z/3^d ⊕ Z/3^d ⊕ Z/3^(d+1)`
  for odd `n` (`3^d` the 3-part of `n`), answering Machacek's Conjecture 17. For odd `n`, `M(n)`
  is the triad graph of `n` notes with offsets `0, 1, −1` (§4 above): a published triad group,
  for a shape with a repeated step (steps `1, 1, 2`), so outside our survey of proper shapes.
  The method of Thm 1 applies to the note graph, the circulant with steps `±t`, `±t'`,
  `±(t − t')`, but no 3-part is stated for it.
* Mednykh–Mednykh, Russian Math. Surveys 78(3) (2023): §3 p. 511 (Haar graphs are among the
  cyclic coverings their method treats), §11 as above, and Example 11.3 p. 538 (the Möbius
  ladder again). No other Haar graph's Jacobian is computed there.
* A. Dartois, F. Fiorenzi, P. Francini, European J. Combin. 24 (2003) 815–824: Thm 2.2 p. 817,
  and the Smith normal
  form of the prism `C_n × K_2` for every `n` (§3, pp. 818–821), never cyclic (p. 823). Their
  remark p. 823 that the group depends strongly on the Cayley presentation is a useful
  contrast: the prism is `D_n` by a rotation and a reflection, our triads `D_n` by three
  reflections; for
  `n = 2·3^t`, `Z/3^t ⊕ Z/k ⊕ Z/12k` with `k = k_{3^t}` (§4.2, p. 822). For even `n` the prism is
  the triad graph with offsets `0, 1, −1` (major triad `g` ↦ the vertex `(g, g mod 2)`, minor
  triad `h` ↦ `(h, 1 − h mod 2)`). Their proof goes through the planar dual (Cori and Rossin,
  below), which three reflections do not have in general.
* J. Machacek, honours thesis (Minnesota, 2011): see the Bibliography; Prop. 20 p. 11 (a quotient
  `Z/d` of the group of any connected simple `d`-regular bipartite graph) is the published form of
  the remark in §2 that the cokernel of `up` is never trivial (there for the edge presentation of
  the group); Prop. 24 p. 12 (a perfect matching gives an element killed by `d`) is in the same
  spirit as the `Z/3` generator of §3 (one chip on every major triad, one of debt on every minor).
  Nothing there on two-move graphs.
* N. Biggs (1999): searched for bipartite or regular structure: only strongly regular graphs (§10
  p. 43, tree numbers), nothing on double covers.
* S. Corry, D. Perkinson (draft): Problem 9.8 p. 192, the trees of `K_{m,n}`; nothing on
  bipartite double covers or products of Laplacians.
* R. Cori, D. Rossin, Europ. J. Combin. 21 (2000) 447–459: planar
  duality only (the group of a planar graph is that of its dual); not relevant here.
* **Not found in these sources**: any result comparing the sandpile group of a graph with that of
  its two-step (distance-two walk) graph at the prime 3, or a statement of patterns 1 to 3 for
  equal-degree bipartite graphs. **Found**: the cokernels of `M`, `g(M)` and `M g(M)` are compared
  away from the primes dividing `g(0)` by D. Lorenzini, *Smith normal form and Laplacians*,
  J. Combin. Theory Ser. B 98(6) (2008) 1271–1300, Prop. 3.6 p. 1285, doi
  [10.1016/j.jctb.2008.02.002](https://doi.org/10.1016/j.jctb.2008.02.002) (Elsevier open
  archive): with `g(x) = 6 − x` this is `L`, `6 − L` and `L(6 − L)` (§5), and it gives pattern 2 at
  `p ≥ 5`; the factor 3 of pattern 3 lies exactly where it says nothing. Its Cor. 3.7 p. 1285
  computes such groups when the characteristic polynomial is a power of one factor. Berget, Manion,
  Maxwell, Potechin, Reiner (line graphs, doi
  [10.1007/s00026-012-0141-x](https://doi.org/10.1007/s00026-012-0141-x)) compare a regular
  graph with its line graph, the two-move graph of its subdivision (Bibliography above).
* I. Estélyi, J. Karabáš, A. Mednykh, R. Nedela, arXiv 2206.01469v5:
  Lemma 2.6 p. 5 (a simple, 3-edge-connected regular `p`-fold cover `X → Y`, `p` prime, has
  `τ(X) > p·τ(Y)`; `≥` when 2-edge-connected), Thm 4.3 p. 10 (a group acting semiregularly on the
  vertices and darts of a simple 3-edge-connected graph acts faithfully on its Jacobian),
  Cor. 4.5 and 4.6 p. 11 (hence a non-abelian such group forces rank at least two; Cayley graphs
  of non-abelian groups, degree at least three). For us: the dihedral group of order `2n` acts
  regularly on the triads, so it **embeds in the automorphism group of the triads' sandpile
  group**, and that group is never cyclic (`n ≥ 3`). The note graph is a Cayley graph of the
  abelian `Z/n`, outside Cor. 4.6. Lemma 2.6 also bounds §5: their graphs may have semiedges
  (§2 p. 2), so the triads are a regular 2-fold cover of the folded graph `X` in their sense,
  and when the triad graph is simple (three distinct offsets) it has more than twice as many
  spanning trees as `X`; it is 3-edge-connected by their Thm 2.7 p. 6 (Mader, Watkins: a
  vertex-transitive graph has edge-connectivity equal to its degree). Nothing there on
  invariant factors or `p`-parts: it does not touch pattern 3.
* **Further leads**: arXiv [2409.02654](https://arxiv.org/abs/2409.02654); M. Vetluzhskikh,
  D. Zakharov, arXiv [2409.04629](https://arxiv.org/abs/2409.04629) (orders only, see the
  Bibliography) and D. B. Glass, C. Merino, arXiv [1304.6011](https://arxiv.org/abs/1304.6011)
  (dihedral actions, up to extension, see the Bibliography); nothing here leans on them.
* **In sum**: in the sources above, nothing gives the 3-parts of these groups or the index-3
  comparison of pattern 3, and nothing compares a bipartite graph with its halved (distance-two)
  graph; the nearest is the comparison of a graph with its line graph.

### 8. Lean: what exists, what was added

Searched in Mathlib, Tau Ceti and PaperLib at v4.36.0: maps between integer
cokernels induced by an intertwining pair `P A = A' Q` — none (PaperLib has only equivalences:
`intCokernelEquivOfUnitMul`, `intCokerSubmatrixEquiv`); comparisons of `p`-torsion counts through
maps whose composite is multiplication by `k` — none. Used: PaperLib's `Matrix.intCokernel`,
`Matrix.intCriticalGroup`, `mem_intCriticalGroup_iff`, `finite_intCriticalGroup`;
Mathlib's `Submodule.mapQ`, `LinearMap.restrict`, `Matrix.fromRows`, `Matrix.fromCols` and
their block-product lemmas.

Added to [`MusicConjectures/Chords/Sandpile.lean`](../../MusicConjectures/Chords/Sandpile.lean): the four block
identities, `cokerMap` and `critMap` (the induced maps), `cokerMap_cokerMap`, `critMap_critMap`,
`natCard_le_of_comp`, **`natCard_criticalGroup_nsmul_eq`** (any `k`, `B`, `L` with
`BᵀB + L = k²`) and **`sameAwayFromThree`** (pattern 2 on every note clock); **`det_submatrix_ne_lapTriad`**,
**`natCard_intCriticalGroup_lapTriad`**, **`det_submatrix_ne_lapNote_ne_zero`**, and **`threeTimes`**
(pattern 1 on every connected note clock); **`exists_inj_index_of_corank_one`**,
`corank_one_of_mul_eq_shift_sub_one` (§2 corank-one proof of pattern 3);
**`oneFactorTripled_of_mem_span`** (and `oneFactorTripled_of_mul_eq_shift_sub_one`,
`shift_one_pow`): §2 for every corank-one shape on every note clock, the polynomial of the
biadjacency matrix evaluated at the unit step (Mathlib's `Polynomial.aeval`,
`Ideal.mem_span_pair`);
`OneFactorTripled` in general stated. Added for Theorem H: Step 1 as integer-polynomial
congruences and the one-box embedding (`SandpileThreePart.lean`), and the group-theoretic end,
`OneFactorTripled` from the counts of elements killed by `3^j` through PaperLib's Ulm invariants
(`SandpileUlm.lean`); then Theorem H, the reduction of §3 and **`oneFactorTripled`**
(`SandpileGeneral.lean` and the files listed in
[`sandpile-conjecture-h.md`](sandpile-conjecture-h.md), "Lean"). Not attempted: the concrete twelve-note
invariant factors by a Smith normal form certificate.

### 9. Next

1. Done in Lean: `oneFactorTripled`. The one-box lemma is a known result, now in `KnownResults/`
   (`notes/known/README.md`). Left: offering the two
   general lemmas of ours upstream (the Chinese remainder split `index_sup_smulRange_mul`, the
   `2 × 2` row-sum lemma `index_span_quad_eq_index_det`).
2. Which pairs of a non-abelian 3-group give pattern 3 ([`sandpile-c-nonabelian.md`](sandpile-c-nonabelian.md);
   where it holds the shape is that of H₂). Conjecture C itself is a theorem for abelian groups
   of notes (`Sandpile.tripled_of_closure_eq_top`) and false beyond them (§6), even for 3-groups.

## Library reuse check

Every general definition and lemma of more than a few lines that this PR adds to
[`MusicConjectures/Chords/Sandpile.lean`](../../MusicConjectures/Chords/Sandpile.lean), searched again in
Mathlib, Tau Ceti and PaperLib at their v4.36.0 tags (names tried: cokernel, `mapQ`,
`intCokernel`, `intCriticalGroup`, torsion and its maps, `torsionBy`, coprime, `card_le`,
Smith, Laplacian, bipartite, `fromBlocks`). Classes: **(a)** exists, use it;
**(b)** exists in a library this folder may not use; **(c)** nothing found. `MusicConjectures/`
may use all three libraries, so (b) does not arise here.

| Ours | Class | What exists, and what would change |
|---|---|---|
| block identities `lapTriad_mul_fromRows`, `fromCols_mul_lapTriad`, `fromCols_mul_fromRows_zero_one`, `fromRows_zero_one_mul_fromCols` | (a), already used | Mathlib's `Matrix.fromBlocks_mul_fromRows`, `fromCols_mul_fromBlocks`, `fromRows_mul_fromCols`, `fromCols_mul_fromRows`, `fromBlocks_multiply`, `fromBlocks_one`, `fromBlocks_smul` (`Mathlib/Data/Matrix/Block.lean`, `Mathlib/Data/Matrix/ColumnRowPartitioned.lean`); the identities themselves are ours (they name our `lapTriad`). Nothing to change. |
| `cokerMap`, `cokerMap_mk` | (a), already used | A thin wrapper of Mathlib's `Submodule.mapQ` and `Submodule.mapQ_apply` (`Mathlib/LinearAlgebra/Quotient/Basic.lean`). PaperLib has only *equivalences* of integer cokernels: `Matrix.intCokernelEquivOfUnitMul`, `Matrix.intCokernelEquivSubmatrix` (`PaperLib/LinearAlgebra/Matrix/CofactorCriticalGroup.lean`; §8 above wrote the second as `intCokerSubmatrixEquiv`: the name is `intCokernelEquivSubmatrix`). PaperLib's `cokernelMapOfCommSq` (`PaperLib/CategoryTheory/Abelian/Preabelian/Exactness.lean`) is the categorical version, heavier than `mapQ` for matrices. Keep. |
| `cokerMap_cokerMap` | (c) | Could be phrased with `Submodule.mapQ_comp`, but the `k • x + A D x` step has no library form; keep. |
| `critMap` | (a), in part | The membership proof can be Mathlib's: an additive hom maps torsion into torsion (`AddCommGroup.le_comap_torsion`, the additive form of `CommGroup.le_comap_torsion`, `Mathlib/GroupTheory/Torsion.lean`), joined to PaperLib's `Matrix.mem_intCriticalGroup_iff_isOfFinAddOrder`. Same length as ours; a style swap, not done (no Lean toolchain here, the PR is green). |
| `eq_zero_of_isCoprime` (private) | (a), not worth it | Follows from Mathlib's `Submodule.supIndep_torsionBy` / `Submodule.torsionBy_isInternal` (`Mathlib/Algebra/Module/Torsion/Basic.lean`: `k`- and `m`-torsion are independent for coprime `k`, `m`), but going through `SupIndep` is longer than our four lines. Keep. |
| `natCard_le_of_comp` | (a), in part | Uses Mathlib's `Nat.card_le_card_of_injective`. The set `{x // m • x = 0}` is Mathlib's `AddSubgroup.torsionBy X m`, written `X[m]` (`Mathlib/Algebra/Module/Torsion/Basic.lean`): restating `SameAwayFromThree` and `natCard_criticalGroup_nsmul_eq` with `X[p ^ j]` would follow Mathlib's names. Suggested for a later commit (changes a statement). |
| `natCard_criticalGroup_nsmul_eq`, `sameAwayFromThree` | (c) | No comparison of two critical groups through maps whose composites are multiplication by `k`, in any of the three. |
| `OneFactorTripled` (stated) | (a), for an alternative statement | PaperLib's `Matrix.exists_smith_intCokernel_and_criticalGroup` gives the invariant factors `d` of any integer matrix's critical group (positive, each dividing the next); pattern 3 could be stated literally on those lists. Mathlib's `AddCommGroup.equiv_directSum_zmod_of_finite` is the abstract form. The "subgroup of index `p` = one box off the Young diagram" fact: nothing found (no Hall polynomials in the three libraries). |

**Nothing changed in Lean** by this check: the reuse that matters (PaperLib's critical group and
its finiteness, Mathlib's quotient maps and block lemmas) is already in place, and the two swaps
above are of style, not worth a blind CI round on a green PR.

**Swaps done (the maintainer approved the statement change).** The counts
are now stated with Mathlib's `AddSubgroup.torsionBy X m` (`X[m]`) instead of
`{x // m • x = 0}`: `SameAwayFromThree` (with `m = ((p ^ j : ℕ) : ℤ)`),
`natCard_criticalGroup_nsmul_eq` and `natCard_le_of_comp`, which moves between the two forms by
Mathlib's `AddSubgroup.torsionBy.nsmul_iff`. `critMap` now proves membership by PaperLib's
`Matrix.mem_intCriticalGroup_iff_isOfFinAddOrder` and Mathlib's `AddMonoidHom.isOfFinAddOrder`
(an additive hom keeps finite order: the elementwise form of `AddCommGroup.le_comap_torsion`),
two lines instead of four. `eq_zero_of_isCoprime` and the rest are unchanged.
