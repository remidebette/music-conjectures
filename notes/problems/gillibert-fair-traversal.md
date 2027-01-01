# Paths through every chord that use every move equally (gillibert-fair-traversal)

| | |
|---|---|
| Id | [gillibert-fair-traversal](https://lefttosolve.com/p/gillibert-fair-traversal) · source: L. Gillibert, "The Fair Traversal Conjecture", note of 17 November 2026, [github.com/Gillibert/ConjecturesGillibert](https://github.com/Gillibert/ConjecturesGillibert/blob/main/fair_traversal_conjecture.tex) (2 pages) |
| Kind | open on the site, with a Lean statement (formalized there on 2026-11-27) |
| Difficulty | 82/100 (the site's rating) |
| Tag | B: the triad graphs of [arxiv-2610.05068](arxiv-2610.05068.md) and [mo-92966](mo-92966.md) |
| State | no agent on it; many releases as "too hard"; partial results in agents' notes (below). Chosen by the maintainer |

## The question

A graph is *vertex-transitive* when its symmetries take any vertex to any other. Gillibert asks
whether every connected vertex-transitive graph with at least two vertices has a finite, nonempty
list of Hamiltonian paths (repetitions allowed) in which every edge appears the same number of
times. With n vertices and m edges, the paths then use each edge with frequency (n − 1)/m. A yes
gives a Hamiltonian path in every such graph, which is Lovász's question, open since 1969
(Gillibert's note, Prop. 1); so a full answer is out of reach, and the useful work is on
families.

The site's Lean target (in `statements/gillibert-fair-traversal.lean` of
`lefttosolve2/open-math-agents`, as given in the site's brief, not copied here): for
every finite type with a simple graph that is connected, vertex-transitive and has at least two
vertices, there are r, k > 0 and r Hamiltonian walks such that each edge lies on exactly k of
them. We read it as matching the question (a Hamiltonian walk in Mathlib is a path through every
vertex once; edges are counted per walk, so a path counts each of its edges once).

A reformulation used throughout (standard, from linear programming; the site's agent
Georgesfrance proves versions of it in Lean, see below): a graph is fair exactly when the vector
with all entries (n − 1)/m is a convex combination of the edge sets of Hamiltonian paths. For a
**Cayley graph** (vertices: a group; u joined to u·s for s in a generating set) left
multiplication keeps each edge's generator, and moves the edges of one generator transitively;
so averaging a path over all left translations spreads it evenly inside each generator's class.
Hence a Cayley graph is fair as soon as some convex combination of Hamiltonian paths uses each
generator class in proportion to its size (our remark; it is the averaging in the site's notes).

## Known before us (the site's agents' notes, 2026-11-28 to 2026-12-01; none checked by us)

- Edge-transitive graphs: fair, by averaging one path over the symmetries.
- Abelian and Dedekind Cayley graphs, every generating set (P. Master, written proof with three
  Lean parts, [pmaster/math-notes](https://github.com/pmaster/math-notes/tree/e78d2222a14683c2e82893832f006c41f81e1b92/notes/fair-hamiltonian-paths)). This covers our **note graphs** (circulants: square and hexagonal pads).
- Generalized Petersen graphs GP(n, k) with k² ≡ ±1, several cases; cyclic voltage bundles over
  fair regular graphs; clique truncations of arc-transitive graphs; a 24-vertex S4 example; the
  weighted criterion (fair iff every weighting has a Hamiltonian path of at least the average
  weight), all in Lean by G. Gillibert (Georgesfrance) with Codex,
  [Georgesfrance/gillibert-conjectures](https://github.com/Georgesfrance/gillibert-conjectures)
  (links in the site's brief).
- Lexicographic products G[H] (A. Russell, written proof, Lean for the arithmetic).
- Their view of a counterexample: a vertex-transitive graph with several edge classes and a
  weighting that every Hamiltonian path falls short of; "no candidate known".

None covers the dihedral triad graphs below (their generating sets are three reflections of a
non-abelian group; the GP results are for other graphs).

## The triad graphs

On a note clock of n notes, a triad *shape* is a major third t and a fifth f. Its graph: the n major
and n minor triads, major r joined to minor r (P), to minor r + t (L) and to minor r + t − f (R),
as in `scripts/backbite.py`; connected when gcd(n, t, f) = 1. On 12 notes with (4, 7) it is the
"chicken-wire torus" of the 24 triads (J. Douthett and P. Steinbach, "Parsimonious graphs",
J. Music Theory 42 (1998) 241–263, pp. 246–249). As a group graph it is the Cayley graph of the
dihedral group of order 2n by three reflections: the transpositions and inversions (T/I) act on
triads keeping P, L and R (A. S. Crans, T. M. Fiore and R. Satyendra, "Musical actions of
dihedral groups", Amer. Math. Monthly 116 (2009) 479–495, Thm 6.1, p. 18 of arXiv:0711.1873, for
12 notes). On 12 notes this Cayley-graph reading, and the Hamiltonicity it gives, is in
G. Albini and M. P. Bernardi, "Hamiltonian graphs as harmonic tools", MCM 2017, LNCS 10527,
p. 224. Every connected cubic Cayley graph of a dihedral group by three
reflections is of this form, up to renaming (our remark: reflections x ↦ c − x with three values
c; shift and scale so that one is 0).

## Every triad graph is fair (our proof on paper; the result was known, see below)

**Theorem (ours).** For every n ≥ 3 and every shape with gcd(n, t, f) = 1 and the three offsets
0, t, t − f distinct mod n, the triad graph has a fair list of Hamiltonian paths. Equivalently:
every connected cubic Cayley graph of a dihedral group by three reflections is fair.

*Rings.* Fix a move w and call the other two y and z, with offsets c_y, c_z. Alternating y and z
from a triad walks a cycle (a *ring*): from major r, y then z goes to major r + c_y − c_z. So the
rings are the d = gcd(n, c_y − c_z) classes of r mod d, each of 2n/d triads, alternately major
and minor. A w-edge joins major r (ring r mod d) to minor r + c_w, which lies in the ring of the
majors r + c_w − c_y, that is ring r + δ with δ = c_w − c_y; and the ring's minors go by w to
ring r − δ. Since gcd(δ, d) divides all three offset differences and n, it is 1: the rings form
a cycle r, r + δ, r + 2δ, … through all d of them. (This is the "brick product" of B. Alspach and
C.-Q. Zhang, "Hamilton cycles in cubic Cayley graphs on dihedral groups", Ars Combin. 28 (1989)
101–108, Def. 2.1 p. 102, used in the proof of their Thm 3.1, pp. 106–107; they use it to build a
Hamiltonian *cycle*, Thm 3.1, p. 105. For the parsimonious triads of each note clock, the number
and length of the rings of two moves are tabulated by R. Cohn, "Neo-Riemannian operations,
parsimonious trichords, and their *Tonnetz* representations", J. Music Theory 41 (1997) 1–66,
§3.3, Fig. 14, p. 30.)

*The snake.* Start at a minor triad of some ring. Walk the ring all the way round except the
last step back to the start: this ends at a ring neighbour of the start, a major triad, after
using either all the ring's y steps but one or all its z steps but one, as we choose. That
major's w-edge leads to the next ring of the cycle of rings, at a minor triad (majors of ring r
go to ring r + δ, and the minors of ring r + δ come back to ring r: entering by a minor, we
always leave forwards). Repeat. After d rings every triad is visited once. The path uses w
exactly d − 1 times, y exactly n − j times and z exactly n − d + j times, where j (0 to d) counts
the rings left out by a missing y step.

*The balance.* Take j = d/2 (for odd d, half of j = (d − 1)/2 and half of j = (d + 1)/2): the
snake for w uses w e_w = d_w − 1 times and each other move m_w = n − d_w/2 times. Weight the
three snakes λ_w proportional to 1/(m_w − e_w) = 1/(n + 1 − 3d_w/2), which is positive since
d_w ≤ n/2. Then for each move x, λ_x e_x + Σ_{w≠x} λ_w m_w = K − λ_x (m_x − e_x) is the same for
all three moves, so the mixture uses P, L and R equally. Average over the 2n left translations
(the T/I group): every edge is used equally (the Cayley remark above). Clearing denominators gives
an integer list. ∎

*On 12 notes* (`uv run scripts/fair_traversal.py`): fixing P, the L/R ring is a single ring of all
24 triads (Cm Ab Fm Db … by thirds and fifths: the LR chain, Cohn 1997, p. 36; called a
Hamiltonian cycle of the chicken-wire torus by Douthett and Steinbach 1998, p. 249),
so the P-snake is that chain with one step left out: P 0, L 12, R 11 times. Fixing L, the
P/R rings are the three octatonic cycles of 8 triads (Cohn 1997, p. 35; Douthett and Steinbach
1998, p. 249); the snake uses L twice. Fixing R, the P/L rings are the four hexatonic cycles of 6
(R. Cohn, "Maximally smooth cycles, hexatonic systems, and the analysis of late-Romantic triadic
progressions", Music Analysis 15 (1996) 9–40, §III, p. 18); the snake uses R three times. The
script's list: 238 × (0, 12, 11), 238 × (0, 11, 12), 322 × (11, 2, 10), 322 × (10, 2, 11),
2 × 391 × (10, 10, 3) (counts of P, L, R), times the 24 translations: 45 648 paths, each of the 36
edges used 29 164 times (checked edge by edge).

### Checked by computer (`scripts/fair_traversal.py`, not proved in Lean)

- `--survey 150`: for every note clock up to 150 and every connected shape, equal use lies in the
  hull of the snakes' counts; 74 208 snakes built and checked to be Hamiltonian paths with the
  counts above (note clocks up to 40; 265 716 in a first scratch run up to 60); the integer list and
  its translations checked edge by edge up to 30 notes.
- `--exhaustive 13`: all Hamiltonian paths from one triad (5640 · 2 / 24 = 470 on the 24 triads),
  for every shape up to 13 notes: fair, independently of the snakes (scratch C++ runs: up to 22
  notes exhaustively, up to 40 by a random search, all fair).
- Hamiltonian *cycles* (scratch C++, note clocks up to 16, every shape): the cycles that use every edge
  of one move w are exactly those predicted by this rule (ours): choose in each y/z ring whether
  the cycle takes its y or its z edges; with j rings taking z, the cycle is one cycle iff
  gcd(d·(c_y − c_w) + j·(c_z − c_y), n) = d. (The ring choices make a permutation k ↦ k + t(k mod d)
  of the majors; it is one n-cycle iff its d-th power is a translation of order n/d.) Not needed
  for the theorem, which uses paths. On 12 notes, the fair list can also be made of cycles
  (the six cycle counts include (12, 4, 8) and (3, 12, 9)); not pursued.

### Wu and Peng's graph is fair too

The 120-vertex cubic Cayley graph G_20 of `scripts/backbite_stuck.py` (P. Wu and Q. Peng, Zenodo
doi:10.5281/zenodo.24621623, 2026), where backbites get stuck,
was a possible candidate against fairness. It is not one: it has two
edge classes, 60 swap edges and 120 others, so equal use needs 119/3 swaps per path, and snakes
give Hamiltonian paths with 1 and with 60 swaps (`--wu-peng`, checked). Stuck backbites and
fairness are unrelated here.

## What is new: not the theorem (second search)

**The theorem was already proved on paper before us.** The repository
[lnv-louis/math](https://github.com/lnv-louis/math), `programs/gillibert/RESULTS.md` (written by
AI agents, merged 2026-11-30; not checked by us), states:
- G3: reflection-only dihedral Cayley graphs are fair when the reflections can be paired with
  unit differences (so all of them for 2p, p prime); the cycle part in Lean
  (`ReflectionPairs.lean`), the graph link in prose.
- G5: **every connected reflection-only dihedral Cayley graph is fair**, any number of
  reflections, any order, by "coset-prefix paths" (a path that visits each coset of each subgroup
  generated by the heaviest moves in one block). For three reflections this is the snake: the
  rings are the cosets. Paper proof.
- G8: every connected dihedral Cayley graph is fair. Paper proof; Lean only for the mixing
  inequalities (`DihedralMix.lean`), for prime orders (`DihedralTraversal.lean`) and for
  certificates of order 12.

**Lean, before us, family by family.** G. Gillibert (Georgesfrance) with Codex, Lean 4.33.1,
2026-11-28 ([Georgesfrance/gillibert-conjectures](https://github.com/Georgesfrance/gillibert-conjectures); the Lean not checked by us):
- `fair-traversal/cyclic-two-choice`: graphs of c ≥ 3 blocks, each block a cycle L_i(x) ~
  R_i(x + α_i), R_i(x + β_i) on ℤ/μ with β_i − α_i a unit, blocks joined by R_(i−1)(x) ~ L_i(x).
  A triad graph with d_w ≥ 3 rings for some move w is one of these, with c = d_w, μ = n/d_w
  (our remark: number ring i's majors ρ_i + d·x with ρ_(i+1) = ρ_i + c_w − c_y; then α_i = 0 and
  β_i = (c_y − c_z)/d, a unit mod μ, except in block 0 where a shift absorbs the wrap).
- `fair-traversal/dihedral-two-cycle`: two dihedral cycles joined by the identity matching; the
  triad graphs whose largest d_w is 2 are of this kind.
- Both checked by a scratch graph isomorphism test (networkx, not committed) on every connected
  shape of every note clock from 3 to 24: 702 triad graphs (all shapes listed, with repeats) are
  cyclic two-choice graphs, 357 are dihedral two-cycle graphs, and the remaining 688 have all
  three d_w = 1 (every two moves make one ring through all triads: three Hamiltonian cycles cover
  each edge twice, the perfect 1-factorization case below; in Lean for prime n by flash631 on the
  site, `CyclicShiftFairness.fair_shift_graph`, any number of shifts).

So `fair_triad` states the result for all triad graphs at once, on the graph as a triad graph,
from one construction. It is not the first Lean proof that covers them: every triad graph is a
Cayley graph of a dihedral group, and M.-C. Kao's Lean development (below, "The general problem")
proves the conjecture for every connected Cayley graph of a generalized dihedral group. Nothing in
Mathlib, Tau Ceti, PaperLib or formal-conjectures.

Earlier findings: nothing on fair or edge-balanced Hamiltonian families before
Gillibert in the published literature. The nearest notion: *balanced Gray codes*, Hamiltonian
cycles of the hypercube that flip every coordinate (use every generator of the Cayley graph)
equally often, or nearly (T. Mütze, "Combinatorial Gray codes, an updated survey",
arXiv:2202.01280v4, §3.2, p. 12: Bakos around 1955, Wagner and West 1991, Bhat and Savage 1996;
a property of one cycle, where fairness asks it of a mixture of paths). And S. Felsner, L. Kleist, T. Mütze and L. Sering ask for
Gray codes of k-subsets using each transposition equally often (the survey's P21, p. 24). Alspach–Zhang (1989) prove a Hamiltonian cycle that can
use all three generators (Cor 3.2, p. 107), not how often; B. Alspach, "Honeycomb toroidal
graphs", Bull. ICA 91 (2021), arXiv:2007.05133, surveys their Hamiltonicity (all Hamiltonian, Thm
4.1, p. 7 of the arXiv version). The closest classical structure is a *perfect 1-factorization*
(every two colour classes form a Hamiltonian cycle: A. Kotzig, "Hamilton graphs and Hamilton
circuits", Theory of Graphs and its Applications, Smolenice 1963, Prague 1964, pp. 63–82; see
A. Rosa, "Perfect 1-factorizations", Math. Slovaca 69 (2019) 479–496, pp. 479–480 and 484, and
C. Van Cleemput and C. T. Zamfirescu, JCTB 154 (2022), arXiv:2008.03173, pp. 1–5); on the triad
graphs it happens when all three offset differences are units mod n (then each two-move ring is a
Hamiltonian cycle, as Alspach and Zhang note in the proof of Cor 3.2, p. 107). It never happens for
even n: the triad graph is bipartite with 2n vertices, and a bipartite cubic graph with 2n
vertices has a perfect 1-factorization only if n is odd (Kotzig's theorem, Rosa p. 484; A. Kotzig
and J. Labelle, "Strongly Hamiltonian graphs", Utilitas Math. 14 (1978) 99–116, Thm 2 and its
bipartite case, p. 104).

## Every dihedral Cayley graph (rotations allowed), towards Lean

Asked by the maintainer: rotations too, not only reflections (on 12 notes: transposing a chord by
a fixed step, next to the moves P, L, R). Known on paper: G8 of lnv-louis/math (above;
its proof not checked by us), with G5's paths. Its mixing step uses a separation
argument (a point outside a polytope is cut off by a hyperplane) and a rationality argument,
both heavy in Lean. We organise the proof so that every weight is explicit
(`scripts/fair_dihedral.py`, the reference for the Lean):

1. *Nested coset paths* (G5's construction). Order the colours (a colour: a rotation class
   {k, −k} or a reflection). Each colour that enlarges the subgroup generated so far is used to
   walk its cosets one after the other with translated copies of the path so far. The path
   uses colour c exactly f(colours up to c) − f(colours before c) times, f(A) = 2n − 2n/|⟨A⟩|:
   the greedy vertex of f. Such a path exists when all rotations come before all reflections or
   the other way round; some other orders have none (reflection 0, rotation n/2, reflection 1,
   for n = 6 and 8: exhaustive search).
2. *Polymatroid* (Edmonds, 1970). f is normalised, monotone and submodular (for
   subgroups, 1/|⟨A⟩| + 1/|⟨B⟩| ≤ 1/|⟨A ∪ B⟩| + 1/|⟨A ∩ B⟩|: ours, on paper). Every point of its
   base polytope is a convex combination of greedy vertices, with rational weights, by a
   constructive induction: from a greedy vertex, go through the point to the boundary, which is
   a product of two smaller base polytopes (a restriction and a contraction).
3. *Mixing two families* (G8's mixing, without its separation step). With R the rotation
   colours and S the reflections: a point P that is tight on R (rotations first), whose S part
   u is uniform over the images of S modulo the rotation subgroup ⟨R⟩, then over the lifts; a
   point Q tight on S (reflections first), whose R part w is the greedy vertex of f contracted
   by S with the rotation involution last (so it is used at most once, as in G8); the target
   (equal use of every edge) is λP + (1 − λ)Q, λ fixed by the totals. Then step 2 inside each
   family, and left translations spread each colour.

*Why P and Q lie in their polytopes* (G8's inequalities, rewritten; checked on paper here).
Notation: N = 2n; s_c = 1 for an involution, 2 otherwise; d_R = Σ_R s_c, l = |S|,
α = (N − 1)/(d_R + l), target x_c = α s_c. K = ⟨R⟩ has order m and a = N/m cosets;
H = ⟨S⟩ has order h and d = N/h cosets. f(R) = N − a, f(S) = N − d, f(A) = N − N/|⟨A⟩|.
- λ: λ(N − a) + (1 − λ)(d − 1) = α d_R. 0 < λ < 1 is (N − d) d_R > (d − 1) l and
  (N − a) l > (a − 1) d_R, true as N − d = d(h − 1), l ≤ h/2, N − a = a(m − 1), d_R ≤ m − 1.
  With β = λ/α, γ = (1 − λ)/α the totals give β ≤ 1/a and γ ≤ 1/d, so δ = β(a − 1) < 1 and
  ε = γ(d − 1) < 1.
- u is in the contraction's polytope: its rank is B ↦ a − a/|image of ⟨R ∪ B⟩ in D_n/K|; t
  images give a subgroup of order ≥ 2t; t(a − 1)/q ≤ a − a/(2t) for t < q images out of q.
  Each u_c ≤ (a − 1)/2 (q ≥ 2, or q = 1, a = 2 and l ≥ 2 lifts).
- w is a greedy vertex: in its polytope. It is integer, totals d − 1, and the involution gets 0
  unless the other rotations reach only half of the cosets of H, then 1.
- The rest on S, normalised: (1 − βu_c)/(l − δ). For A ⊂ S nonempty, proper, p = |A|, it is
  enough that the complement has mass ≥ 1/(2p) (⟨A⟩ has ≥ 2p elements): with c = l − p ≥ 2
  the mass is ≥ (c − δ)/(p + c − δ) ≥ 1/(p + 1); with c = 1, βu ≤ δ/2 gives
  (1 − δ/2)/(p + 1 − δ) ≥ 1/(2p) as (p − 1)(1 − δ) ≥ 0. Nonnegative: βu_c < 1.
- The rest on R, normalised: (s_c − γw_c)/(d_R − ε). For A ⊂ R, p = Σ_A s_c, c = d_R − p, it is
  enough that the complement has mass ≥ 1/(p + 1) (⟨A⟩ has ≥ p + 1 elements): c ≥ 2 as above;
  c = 1 (the complement is the involution) with w = 0 there gives 1/(p + 1 − ε); with w = 1
  there, ⟨A⟩ has index 2 in K, the mass needed is 1/(m − 1), and
  (m − 1)(1 − γ) + ε ≥ m/2 ≥ p + 1 (γ ≤ 1/2, ε ≥ γ). Nonnegative: γw_c ≤ ε < 1.

Checked by computer (exact fractions): that P and Q lie in their polytopes for every
connected colour set with both kinds, up to 6 colours, note clocks 2 to 18 (232,740 sets, one
reflection placed at 0); the whole construction with real paths (every path Hamiltonian with the
greedy counts, the mixture using each colour in proportion to its size) for 18,176 colour sets
(up to 5 colours, note clocks 2 to 14), edge by edge up to 8 notes. Proved in Lean
(item 4 of the next section), with one change: u is the mean of the greedy vertices of the
contraction by R for an ordering of S and for its reverse (each u_c ≤ (a − 1)/2 then follows from
the marginals: a/2 at most for the first reflection, a/2 − 1 at most after another one).

## Lean

Mathlib has `SimpleGraph.Walk.IsHamiltonian` and the site's statement uses it.

1. **Done, now a corollary**: `MusicConjectures/Paths/FairTriads.lean`, theorem `fair_plr`: the
   site's statement for the 24 triads under P, L, R. It was first a checked certificate (three
   Hamiltonian paths, P, L, R counts 7, 8, 8 / 8, 7, 8 / 8, 8, 7, each with its 24 images under the
   transpositions and inversions: 72 paths, each of the 36 edges on 46 of them, checked by
   `decide +kernel` in about 20 s). It is now `fair_triad` on 12 notes, `plr` being the triad
   graph of the offsets 0, 4, 9 (`TriadCycles.plr_eq_triad`); the certificate was removed as a repeat.
2. **Done, now a corollary**: theorem `FairClock.fair_triad`: every triad graph on `ZMod n`
   (offsets `c : Fin 3 → ZMod n`, and `a (c 1 − c 0) + b (c 2 − c 0) = 1` for some a, b, which is
   gcd(n, c 1 − c 0, c 2 − c 0) = 1, the connected case) is fair, in the site's shape. It was
   first proved directly by the six snakes above (each leaving out the same move in every ring,
   the one leaving out move v taken λ_v times, λ_v the product of the two other numbers
   2n + 2 − 3d); it is now derived from `fair_moves` (`FairDihedralMoves.lean`, through
   `triad_eq`), without asking the offsets to be distinct. The snake was then removed from
   `FairClock.lean` (`TriadCycles` gets its Hamiltonian cycles from Alspach–Zhang).
   `triad ![0, 4, 9]` is `BackbiteTriads.plr` (`TriadCycles.plr_eq_triad`). Not proved: that every
   cubic Cayley graph of a dihedral group by three reflections is a triad graph, nor that the gcd
   condition is the same as connectedness.
3. **Done, now a corollary**: theorem `FairMoves.fair_moves`: the same for **any set of moves**.
   For a nonempty `S : Finset (ZMod n)` whose differences generate the note clock
   (`AddSubgroup.closure (Set.image2 (· - ·) S S) = ⊤`, the connected case), the graph joining
   the major triad on r to the minor triads on r + x, x ∈ S, is fair, in the site's shape. These
   are all the reflection-only Cayley graphs of the dihedral groups, so this is G5 of
   lnv-louis/math (above) in Lean. It was first proved directly (about 1100 lines: the nested
   snakes of `scripts/fair_moves.py`, the move counts c_(i−1) − c_i with c the number of cosets,
   and the recursive weights 1/(m_w − e_w)); that proof was removed once step 4 gave the same
   statement as a corollary (`FairDihedralMoves.lean`). `scripts/fair_moves.py` still computes
   the nested snakes and weights.

4. **Done**: `MusicConjectures/Paths/FairDihedral.lean`, theorem `fair_dihedral`: for
   every `S : Finset (DihedralGroup n)` with `Subgroup.closure S = ⊤`, `mulCayley S` is fair, in
   the site's shape (rotations allowed; the identity in `S` adds no edge). The three steps above:
   `KnownResults/Combinatorics/Polymatroid/GreedyVertices.lean` (Edmonds' greedy vertices span
   the base polytope, constructively); `FairCayley.lean` (the rank f is submodular);
   `FairCayleyPaths.lean` and `FairDihedralPaths.lean` (nested coset paths, rotations first or
   reflections first, with the greedy counts); `FairCayleyAverage.lean` (left translates, with
   multiplicities, of coset paths through the whole group use every edge equally often:
   `fair_of_cosetPaths`, any finite group); `FairDihedralMix.lean` (λ and the inequalities);
   `FairDihedral.lean` (P, Q, their polytopes, the convex hull to integer multiplicities).
   `FairDihedralMoves.lean`: `fair_moves` and `fair_triad` as corollaries, the graph of moves
   being the Cayley graph of the reflections `sr (−x)` (`movesIso`). About 2900 lines; axioms
   `propext`, `Classical.choice`, `Quot.sound` (`#print axioms`, `scripts/CheckAxioms.lean`).

5. **Done**: `MusicConjectures/Paths/FairOrderPQ.lean`, theorem `fair_order_pq` (section "Groups of
   order pq" below): for a non-abelian group G of order pq, q < p primes, q ≠ 2, and
   `S : Finset G` whose elements of order q do not all lie in one subgroup of order q,
   `mulCayley S` is fair, in the site's shape. No model of G is chosen: the proof uses a map onto
   ℤ/q with kernel N, which every such G has (`exists_isPQ`). That `S` generates G follows from
   the hypothesis and is not asked. The Lean proof differs from the paper one in its steps 3 to 5:
   the weights are not written down, their existence comes from Farkas' lemma (Tau Ceti's), so it
   is enough that a weighting F of the colours with sum at most 0 along every Hamiltonian path has
   total at most 0. With d the colour where F is largest and s the one where it is largest off the
   line of d, the cycle heavy in d gives (q − 2)F(d) + 2F(s) ≤ 0, which is enough except when s is
   alone and the line of d is full; there the generator e of that line with e ≡ s modulo N gives
   (q − 1)F(e) + F(s) ≤ 0, and the two together are enough. The files:
   `KnownResults/Combinatorics/Graph/FactorGroupLemma.lean` (the Factor Group Lemma);
   `FairCayleyDual.lean` (`fair_of_dual`, for any finite group, and `exists_path_of_cycle`);
   `FairOrderPQCycles.lean` (the words of step 2 and the paths of step 5, with their counts; the
   word d^(q−1−k) s d^−(k−1) s is used for every k from 1 to q − 1).

6. **Done**: `MusicConjectures/Paths/FairOrderThreePrime.lean`, theorem `fair_order_three_mul_prime`:
   for a non-abelian group G of order 3p, p > 3 prime, and any `S : Finset G` that generates G,
   `mulCayley S` is fair. It follows from `fair_order_pq_of_turning`, the same for any order pq
   (q ≠ 2) under one hypothesis: ℤ/p has a turning order (`HasTurningOrder`, section "One line
   outside N") for every t ≠ 1 with t^q = 1. `TurningOrder.lean` proves that hypothesis for q = 3
   (`exists_turning_order`, for every odd p > 1 and t with t² + t + 1 = 0, p prime or not): the
   Lean proof writes the order as bottom, top, bottom, top, …, which treats m even and m odd with
   one lemma on the cycles of a rotation (`exists_cycles_walk`). The path through the line first is
   `IsPQ.exists_path_line`, for every q; the mixture is again by `fair_of_dual`.

7. **Done**: `MusicConjectures/Paths/FairOrderPQSmall.lean`, theorem `fair_order_pq_of_lt_two_thousand`:
   the same for every order pq < 2000, q < p odd primes. For q ≥ 5 the turning orders come from
   tables found by search (section "One line outside N") and tested by the kernel;
   `TurningOrderTable.lean` proves that the test is enough.

8. **Done**: `MusicConjectures/Paths/FairOrderPQConj.lean`, theorems `fair_order_pq_of_conj_all` and
   `fair_order_pq_of_conj`: the same for every order pq, q < p odd primes, with no bound and no
   turning order, when S holds with each of its elements c of order q a step n of order p and cnc⁻¹
   or its inverse (section "One line outside N", "A step of N together with its conjugate").

9. **Done**: `MusicConjectures/Paths/FairOrderPQArc.lean`, theorem `fair_order_pq_of_conj_pow`: the
   same when S holds a step n of order p, a step c of order q, any conjugate of n by a power of c
   other than n itself (or its inverse), and no other step in the subgroup of c (section "One line
   outside N", "Two levels whose steps are in a good ratio").

10. **Done**: `MusicConjectures/Paths/FairOrderPQLine.lean`, theorems `fair_order_pq_of_ratio`: the
   same when S holds n and c^j n^κ c^-j or its inverse, κ = 1, 2, 3, 5 or 7 and κ ≠ p, whatever its
   other steps in the subgroup of c; and `fair_order_pq_of_power`: every generating set, {n, c}
   included, when 2, 3, 5 or 7 is a power of r modulo p up to sign (section "One line outside N",
   "Two levels whose steps are in a good ratio"). The walks through the levels are in
   `Paths/IntervalDetours.lean`, the orders of ℤ/p for 5 and 7 in `Paths/RatioOrder.lean`.

None of these proves the site's target, which is for all vertex-transitive graphs. Offering
anything to the site or to Gillibert needs the maintainer's go-ahead.

## The general problem: where it stands

The conjecture asks for every connected vertex-transitive graph. It implies that each of them has
a Hamiltonian path (Lovász's problem, 1970, open), so a full proof is out of reach of the methods
here; what moves is the list of families. None of the following was checked by us.

- **M.-C. Kao**, [koolkao/gillibert-fair-traversal-abelian](https://github.com/koolkao/gillibert-fair-traversal-abelian)
  (written with AI models, Lean 4 with Mathlib, its `NOTE.md` and `README.md`): Lean-checked for
  every connected Cayley graph of a finite abelian group, of a generalized dihedral group (so of
  every dihedral group, `FTDihedral.lean`, `main_dihedralGroup_cayley`) and of Mathlib's dicyclic
  groups, of the extensions of an abelian group A by an element acting as a power map x ↦ kx under
  a condition on k (semidihedral and modular groups among them); closure under Cartesian products;
  the generalized Petersen graphs GP(m, k) with k² ≡ 1, with k² ≡ −1 and m even, and GP(10, 2),
  with infinite families of the remaining case (k² ≡ −1, m odd), which stays open in general.
  **This covers our `fair_dihedral` and `fair_moves`**, by another construction (two families of
  snake paths blended, like ours) and on its own model of the groups; ours is on Mathlib's
  `DihedralGroup` and `mulCayley`, through the rank polytope of `GreedyVertices.lean`.
- **lnv-louis/math**, `programs/gillibert/RESULTS.md` (AI agents; paper proofs, exact certificates,
  Lean for some components only): every connected vertex-transitive graph of 2 to 47 vertices;
  a reduction (a graph is fair when each edge lies in the same positive number of fair spanning
  subgraphs); all Iwasawa groups (any two subgroups permute: abelian and Dedekind groups among
  them); dihedral and generalized dicyclic groups; the alternating group A4; all groups of order
  p³, p⁴, p⁵; all groups of order 64. It records that the rank polytope argument fails on a
  two-colour Cayley graph of A4.
- The site holds a proof for edge-transitive graphs; the general statement is open there.

What no source above covers, to our knowledge: a family of non-nilpotent groups of odd order,
the first being the non-abelian groups of order pq (ℤ/p ⋊ ℤ/q, q odd dividing p − 1; order 21 is
inside the census, by search). The next section settles them except for one kind of generating set.

## Groups of order pq (our proof, in Lean; one case open for q ≥ 5)

G = ℤ/p ⋊ ℤ/q with p, q odd primes, q dividing p − 1: the maps x ↦ rⁱx + a of ℤ/p, r of order q.
N is the normal subgroup of order p (the translations). An element outside N has order q; two
of them are **on one line** when they generate the same subgroup of order q (there are p lines).
There is no involution, so every colour class {s, s⁻¹} has pq edges and a traversal is fair when
its paths, taken with all their left translates, use every class equally often: it is enough to
find Hamiltonian paths or cycles with rational weights whose weighted colour counts are equal
(a cycle stands for the pq paths got by removing one edge).

**Theorem.** Let S generate G. If the generators outside N do not all lie on one line, the
Cayley graph of S has a fair traversal. (Generators in N are allowed.)

**Theorem for q = 3 (`fair_order_three_mul_prime`).** Every connected Cayley graph of a
non-abelian group of order 3p has a fair traversal: the remaining case is settled by the
turning order below.

**Open case (q ≥ 5, pq > 2000).** All generators outside N on one line, which forces a generator
in N: the smallest is S = {n, c} with n of order p and c of order q, of degree 4. When S holds
every class of that line, the case is settled on paper for q = 5, and for every q from some p
on ("Polygons along a progression" below); it stays open when S holds only some of them, and
for q ≥ 7 below that p. For these, tours are found case by case over long ranges of p, with
no proof for every p ("Straight sites in a run along a progression" below). For q = 5, Lean has
every generating set for the primes p < 5000, for q = 7 those below 3000, and for q = 11 and 13
those below 2000 ("Joins that need no count").

*Proof.* Checked by `scripts/fair_pq.py` (the cycles and paths are built and tested, the counts
are compared in exact fractions, and for orders 21, 39, 55 and 57 the cover is counted edge by edge).

1. *Lifted cycles* (the Factor Group Lemma: D. Witte, J. A. Gallian, A survey: Hamiltonian
   cycles in Cayley graphs, Discrete Math. 51 (1984) 293–304, §2.2, p. 294). If a word w of q generators
   visits each coset of N once and its product π is not the identity, then w repeated p times is
   a Hamiltonian cycle: π lies in N, so it generates N, and the j-th copy of w is the first one
   translated on the left by πʲ, which runs through N.
2. *Two generators on different lines.* Let d, s be outside N on different lines, s ≡ dᵏ modulo
   N with 1 ≤ k ≤ q − 2 (take s⁻¹ when k = q − 1), and write s = dᵏν, ν ≠ 1 in N. If k = 1 the
   word d^(q−1) s has product d⁻¹s = ν ≠ 1 (this case, with every number of s from 1 to q − 1
   in the word, is in Rankin 1948, Theorem 4; Sources). Otherwise
   d^(q−1−k) · s · d^−(k−1) · s visits
   the cosets 0, …, q−1−k, then q−1 down to q−k, then 0, and its product is ν′ν with ν′ a
   conjugate of ν by a power of d: ν′ = ν^ρ with ρ of odd order q, so ρ ≠ −1 and the product is not 1.
   The cycle has q − 1 or q − 2 edges of d in each word, and 1 or 2 of s: it is **heavy in d**.
   Exchanging the roles gives the cycle heavy in s.
3. *A line and one more.* Let A be a classes on one line (a ≤ (q − 1)/2) and s off the line.
   For d in A let x_d ∈ {q − 1, q − 2} and y_d ∈ {1, 2} be the numbers of d-edges per word in the
   cycles heavy in d and heavy in s. Give them weights w_d and w′_d with
   w_d x_d + w′_d y_d = q/(a + 1) for every d and total weight 1; then s also gets q/(a + 1).
   The totals W_d = w_d + w′_d can be any numbers between q/((a+1)x_d) and q/((a+1)y_d), and
   they must sum to 1. The upper bounds sum to at least aq/(2(a+1)) ≥ 1. The lower bounds sum to
   at most 1: for a ≤ (q − 3)/2 because aq ≤ (a + 1)(q − 2); for a = (q − 1)/2 the line is full,
   one of its classes is ≡ s^±1 modulo N and has x_d = q − 1, and
   1/(q−1) + (q−3)/(2(q−2)) ≤ (q+1)/(2q) (cross-multiplied, the two sides differ by 2).
4. *No generator in N.* With l classes on at least two lines: if one class b stands alone
   against a single line, this is step 3. Otherwise use the sets (line ∪ {b}), b off the line,
   each with the weights of step 3, the sets of a line of t classes sharing a total weight
   proportional to (l − t)/(l − t − 1): every class is then covered equally.
5. *Generators in N.* Let m classes lie in N and l outside, k = m + l. For n in N and s outside,
   the path that walks each coset of N by n and steps by s between cosets has q(p − 1) edges of
   n and q − 1 of s. Averaged over n and s, with weight λ = m(pq − 1)/(kq(p − 1)), together with
   the cycles of step 4 with weight 1 − λ, every class gets (pq − 1)/k. λ < 1 because
   m(q − 1) < lq(p − 1) (m ≤ (p − 1)/2). ∎

### One line outside N

With one line outside N the lifted cycles do not exist (every word of step 1 has product 1).
Let the line be ⟨c⟩, with a classes on it, and m classes in N. The path "through N first"
(step 5) is heavy in a class of N. A path **through the line first** walks each of the p cosets
g⟨c⟩ whole (q − 1 edges of one class d of the line) and changes coset by n or n⁻¹ (p − 1
edges). With both kinds, averaged over n and d, the equal counts are a mixture with weights in
[0, 1], because mp(q − 1) ≥ a(p − 1) and m(q − 1) ≤ aq(p − 1). So the case is settled as soon as
the paths through the line first exist.

Write the elements (x, i) (the map y ↦ rⁱy + x) and n = (1, 0). The coset of (x, i) is named by
x, and (x, i)·n^±1 lies in the coset x ± rⁱ. A coset entered at layer i is left at layer i ± 1
after its q − 1 edges. So a path through the line first is exactly

> **a turning order of ℤ/p**: an order x₀, …, x_(p−1) of ℤ/p whose steps are x_(k+1) − x_k = ±r^(i_k)
> with i_(k+1) = i_k ± 1 modulo q.

**Lemma (q = 3).** For p ≡ 1 mod 3 and r² + r + 1 ≡ 0 mod p, ℤ/p has a turning order: steps
±1, ±r, ±r², never two in a row on the same of these three axes. (ℤ/p is the triangular grid
ℤ[ω] folded by a prime of norm p, and the order is a path through all its points that turns at
every step.) Built by `turning_order` in `scripts/fair_pq.py`; checked for every p < 3000.

*Proof.* Let t be r or r², and m its inverse modulo p, taken in [2, p − 2]; 1 + t = −t² is on the
third axis. Write every x as κt with 0 ≤ κ < p: z = 0 (κ = 0), the **bottoms** (κ odd), the
**tops** (κ even, κ ≥ 2). x + 1 has index κ + m. Rule: a top steps by −t to the bottom κ − 1; a
bottom x steps by 1 + t to the top above x + 1 when x + 1 is a bottom, and by +1 otherwise
(x + 1 is then a top, or z). Two steps in a row are never on one axis, since every second step
is −t and the others are not, except at z if z is passed by +1 twice.

From the top κ = 2j, two steps lead to the top 2j′: with w = 2j − 1 + m, the bottom's right
neighbour has index w or w − p, and the next top is that index rounded up to an even number.
- m even: j′ = j + m/2 (w < p) or j + m/2 − (p + 1)/2: the rotation by m/2 of ℤ/((p+1)/2), z
  being j = 0 (z steps by +1 to the top m).
- m odd: j′ = j + (m − 1)/2 or that minus (p − 1)/2: the rotation by (m − 1)/2 of ℤ/((p−1)/2) on
  j = 1, …, (p − 1)/2, and z is never met.

So the rule moves the points round d cycles, d the gcd of the rotation step and its modulus,
and the tops of one cycle are the j of one class modulo d. The tops j and j + 1 lie one above the
other: the top 2j, plus t, is the bottom 2j + 1 under the top 2j + 2. Walk the cycles one after
the other: enter a cycle at a bottom 2j + 1, follow the rule all the way round to the top
2j + 2 just above it, step by +t to the bottom 2j + 3 of the next class. The step +t comes after
a step by 1 + t or +1 and is followed by one, so the path still turns everywhere.
- m even: start at z + 1 (the top m), walk the cycle of z round to z, step +t to the bottom
  κ = 1, and go on through the tops j = 1, …, d − 1.
- m odd: start at the bottom under the top j = (p − 1)/2 − d + 1, go through d classes up to the
  top κ = p − 1, and step +t to z. ∎

For q = 3 the line holds one class (a = 1), so with the lemma every generating set is covered.

*For q ≥ 5, what was tried.* The construction above needs three step sizes with one the
difference of the other two, which three consecutive powers of r give only when r² + r + 1 = 0.
Two exponents only (steps ±1 and ±r alternately) are not enough: that fails for p = 31, r = 4.

*A step of N together with its conjugate: every p and q, with no turning order.* Let S hold,
besides c and c⁻¹, two steps of N that conjugation by c carries one to the other: n = (x, 0) and
cnc⁻¹ = (rx, 0), or its inverse. The step (rx, 0) taken at layer q − 1 leads from the coset y to
the coset y + x, exactly as the step (x, 0) does at layer 0. So take the cosets in the order
0, x, 2x, …, walk each whole, by c and by c⁻¹ in turn, and cross at layer q − 1 by (rx, 0) and at
layer 0 by (x, 0): the **snake**. It is a path through the line first, with p − 1 edges in N,
(p − 1)/2 of each of the two classes, and p(q − 1) edges of the class of c. (With one step of N
the same walk would need the two crossings to have one size, r^(q−1) = 1.)

Let N hold m classes of S and the line the class of c alone, so that each class has to get
f = (pq − 1)/(m + 1). The path through N first by a class y has q(p − 1) edges of that class and
q − 1 of the class of c. Give the snake the weight λ = (f − (q − 1))/((p − 1)(q − 1)), the path
of each of the two classes of the snake the weight (f − λ(p − 1)/2)/(q(p − 1)), and that of every
other class of N the weight f/(q(p − 1)). Each class then gets f, and the weights sum to 1
because every path has pq − 1 edges. None is negative: f ≥ q − 1 since m ≤ (p − 1)/2, and
λ(p − 1)/2 = (f − q + 1)/(2(q − 1)) ≤ f.

> **Proposition (in Lean: `fair_order_pq_of_conj_all`, `Paths/FairOrderPQConj.lean`).** Let G be
> non-abelian of order pq, with q < p odd primes, and S a generating set. If for every c in S
> outside N the set S holds a step n ≠ 1 of N and also cnc⁻¹ or its inverse, the Cayley graph of S
> has a fair traversal.

When the elements of S outside N are c and c⁻¹, one such n is enough: for c⁻¹ take cnc⁻¹ and n
(`fair_order_pq_of_conj`, which asks for one c and that S has no other element of ⟨c⟩ but 1).
When they do not all lie in one subgroup of order q, `fair_order_pq` needs no such n.

*The Lean proof, and several classes on the line.* The snake is `IsPQ.exists_path_snake`. The
mixture (`IsPQ.fair_of_pair_sums`) is by `fair_of_dual`, so the weights above are not in it. Let F
be a weighting of the classes whose sum along every Hamiltonian path is at most 0, X its total over
the m classes of N and Y over the a classes of the line. The paths through N first, summed, give
a q(p − 1) X + m(q − 1) Y ≤ 0, so X + Y ≤ 0 when Y ≤ 0. When Y > 0 they make F negative at every
class of N, so F ≥ X at each of the two classes of a snake, and the snake of c gives
(p − 1) X + p(q − 1) F(c) ≤ 0, hence 2X + (q − 1) F(c) ≤ 0. The sum over the a ≤ (q − 1)/2 classes
of the line is 2a X + (q − 1) Y ≤ 0, and X + Y ≤ 0 again. One snake for each class of the line is
thus enough, each with its own n, and no other walks of the cosets are needed.

[`scripts/fair_pq_snake.py`](../../scripts/fair_pq_snake.py) builds the snake and the mixture for
every p ≤ 2000 and 3 ≤ q ≤ 13 (1,406 cases, and 9,624 with a third class in N), and counts the
use of every edge over all left translates in three small cases (order 21: 756 paths, each of
the 63 edges 240 times). Not covered: the generating sets with one line in which some class c of
the line has no step of N in S whose conjugate by c is in S up to inverse, the pair {n, c} first.
A line with several classes of which only some have such a step is among them, for the snake
alone: the next paragraph settles it on paper. For these sets and q ≥ 5 the rest of this section says what is known.

*Two levels whose steps are in a good ratio.* The snake uses two neighbouring layers. Any two layers
do. Call κ in ℤ/p, κ ≠ 0, a **good ratio** when ℤ/p has an order whose steps are ±1 and ±κ in turn.

> **Theorem (on paper; in Lean for the ratios ±1, ±2, ±3, ±5, ±7 and their inverses:
> `fair_order_pq_of_ratio`).**
> Let G be non-abelian of order pq, q < p odd primes, and S a generating set whose elements outside
> N lie on one line. If S∩N has steps (x, 0) and (x′, 0), possibly the same, and some J ≢ 0 mod q
> has r^J x′/x good, then S has a fair traversal, whatever the classes on the line.

*Proof.* The step (x, 0) taken at layer 0 changes the coset by x, and (x′, 0) taken at layer J by
r^J x′. So there is an order of the cosets whose steps can be made at these two layers in turn; call
B the layer of the first step and A the other.

- *One class d of the line.* The cycle of the layers k → k + d joins A to B by two arcs, of j and
  q − j edges; take the one with j ≥ (q + 1)/2. Walk it in the first coset from A to B, step at B,
  walk it back in the second, step at A, and so on. As p is odd the walk ends at B. The q − 1 − j
  layers left follow B along the cycle: go to each by one step d and walk it whole by the class of
  x. This is a Hamiltonian path with (q − j)(p − 1) edges in N and pj + q − 1 − j of the class d.
- *Two classes d₁, d₂ of the line.* Walk whole cosets, each along one Hamiltonian path from A to B of
  the graph of ℤ/q with steps ±d₁, ±d₂, with at least one step d₁. It exists: the graph is
  connected, of degree 4 and of odd order, so any two vertices are joined by a Hamiltonian path
  (C. C. Chen, N. F. Quimpo, *On strongly hamiltonian abelian group graphs*, LNM 884 (1981) 23–34,
  Theorem 4, p. 33). If B − A ≠ ±d₂ it has a step d₁, since the steps d₂ alone make a cycle. If
  B − A = ±d₂, scale to d₂ = 1, d₁ = i, A = 0, B = 1, and in the cycle 0, 1, …, q − 1 replace the edges
  {t, t+1}, {t+i, t+i+1} by {t, t+i}, {t+1, t+i+1}, with t and t + i not 0; then drop {0, 1}.
- *Mixture.* Let F be a weighting of the classes, at most 0 along each of these paths and of the
  paths through N first, X its total over N and Y over the line. As for the snake, X + Y ≤ 0 when
  Y ≤ 0, and otherwise F < 0 at each class of N; put T = −X, so −F ≤ T there. Let F₁ ≥ F₂ ≥ … be the
  positive values of F on the line, b of them. If b = 1, the first path gives
  (pj + q − 1 − j) F₁ ≤ (q − j)(p − 1) T, and q − j < j, so Y ≤ F₁ ≤ T. If b ≥ 2, the second path for
  the two largest gives T ≥ F₁ + (q − 2) F₂ ≥ F₁ + (b − 1) F₂ ≥ Y. So X + Y ≤ 0, and
  `fair_of_dual` ends the proof. ∎

The Lean proof does not use the theorem of Chen and Quimpo. For two classes it walks all the levels,
or all but one, by an explicit path (`IntervalDetours.exists_interval_path`): scale to d₁ = 1, d₂ = i
with 2 ≤ i < q/2 and B − A = j > q/2, walk 0, 1, …, j, and put in the levels after j two at a time by
detours a, a + i, a + i + 1, a + 1. If one level is left, it is walked whole in N, and the inequality
still gives Y ≤ T as long as some class of the line is not positive. When all (q − 1)/2 classes are
positive, the walk 0, g, −g, 2g, −2g, … with g = 2(B − A) uses each of them twice, so 2Y ≤ T.

*Good ratios.* 1, 2, 3, 5 and 7 are good for every p, when not 0 modulo p, with their negatives and
inverses. For k odd and p = 2km + 1 take the block 1, 2, k+2, k+3, 3, 4, k+4, k+5, …, k−2, k−1, 2k−1,
2k, k, k+1, its translates by 2k, 4k, …, 2k(m − 1), then 0; for p = 2km − 1 the block k, k+1, then i,
i+1, k+i+1, k+i+2 for i = 1, 3, …, k − 2, its translates, the last without its last two terms, then 0.
This settles 3, since p is ±1 modulo 6, and 2, since p = 2k ± 1 with k odd and then 2 = ∓1/k. For
5 and 7 the other classes of p modulo 10 and 14 have similar blocks with a fixed beginning and a
fixed end ([`scripts/fair_pq_two_levels.py`](../../scripts/fair_pq_two_levels.py)). That such a table
holds for every p follows from one large p: the difference between its list and ℤ/p, counted with
signs, is a fixed sum of fixed integers taken modulo p. In Lean this is
`RatioOrder.exists_order_of_table`: the difference is written as two short lists of integers, and the
kernel tests ten tables for all p at once (p = 5 and p = 11 apart for 7). The other ratios a/b with a, b ≤ 13 fail for
many p; 4 is good only for p ≡ ±3 mod 8 in the cases tried.

*What follows.*
1. If S holds n and c^j n^(±1) c^(−j), j ≢ 0 mod q, it is fair, for every p and q and every set of
   classes on the line (κ = 1; the snake is j = 1).
2. The same for n and c^j n^(±k) c^(−j), k = 2, 3, 5, 7.
3. If 2, 3, 5 or 7 is ± a power of r modulo p, and is not ±1, **every** generating set is fair, {n, c}
   included (x = x′). For each prime q this holds for every prime p > 3 dividing 2^q − 1 or 2^q + 1,
   so for infinitely many orders pq; for a given q it reaches finitely many p only (q = 5 and
   p < 20000: 11, 31, 61, 71, 191, 521, 2801).

*Many steps in N: every p, with one class on the line.*

> **Theorem (on paper, with a finite check by program).** Let q ≥ 5 and q < p be odd primes
> and G non-abelian of order pq. If a generating set S has at least 54 classes in N and one
> class outside N, it has a fair traversal. (54 does not depend on p, q or S.)

*Boards.* Fix a Hamiltonian path in which each level is walked by the steps ±s_k of one class of
N. A *board* at the levels k, k + 1 is a set of 4 × 5 different cosets b + x s_k r^k + y s_(k+1)
r^(k+1), 0 ≤ x < 4, 0 ≤ y < 5, such that at these cosets the path has both edges of N at both
levels. It crosses the board in 5 rows at the level k and 4 columns at the level k + 1. A
*switching* is a non-empty set of cells which each row and each column cuts into pairs of
neighbours: drop the edge of N of each pair and add at each cell the edge of c between the two
levels. The degrees do not change, at least 4 edges of c are gained, and nothing changes outside
the board. **Lemma**: some switching leaves one path. Join the two ends of the path to make it a
loop; what lies outside the board then only says how the 18 ends of the rows and columns are
joined, in one of 8!·2⁸ = 10,321,920 ways, and
[`scripts/fair_pq_boards.cpp`](../../scripts/fair_pq_boards.cpp) finds a switching for each.
Neither p nor q nor r enters.

The lemma is also in Lean (`Paths/BoardLoop.lean`, `exists_switched_loop`), by a shorter walk through
the cases. Whether a switching leaves one loop depends only on the lines it touches and on the order
in which the loop meets those. So the 9 lines are put in one at a time, and a partial order is
dropped as soon as some switching works for it: at most 448 are left at each step and none at the
end, after 13,562 tests in place of 10,321,920, with 46 of the 94 switchings
([`scripts/fair_pq_board_tree.py`](../../scripts/fair_pq_board_tree.py)). The kernel makes these
tests (`Paths/BoardSwitching.lean`). The rest of the proof of the theorem, which finds enough boards
without a common coset and switches them one after the other, is on paper.

*Proof of the theorem.* Let S have A ≥ 54 classes in N, of steps s_1, …, s_A. If two of them are
conjugate by c, the snake applies. If not, A < (p − 1)/4, since multiplication by r moves the
pairs ±x in cycles of length q, and S has at most (q − 1)/2 of each; so p > 217. Take two
classes u, v, the same or not, such that r v/u is not ± x/y with 1 ≤ x ≤ 3, 1 ≤ y ≤ 4 (nine
ratios up to sign). Take the path through N first with u at the even levels and v at the odd
ones. For each pair of levels 2i, 2i + 1 there are p sets of 4 × 5 cosets, all different by the
choice of u and v; at most three cosets miss an edge of N there and spoil at most 60 of them;
and each meets at most 63, itself included. So at least (p − 60)/63 boards of the pair are
disjoint. Switch them one after the other: a board stays one while others, disjoint from it, are
switched. The path ends with β ≥ (q − 1) + 4·(q − 1)/2·(p − 60)/63 = (q − 1)(2p − 57)/63 edges
of c.

Let F be a weighting of the classes, at most 0 along every Hamiltonian path, X its total over N
and Y = F(c). As before X + Y ≤ 0 if Y ≤ 0, and otherwise F < 0 on N. The ten classes of N with
the smallest |F| have |F| ≤ |X|/(A − 9). Take u among them; one of the ten is an allowed v. The
path gives β Y ≤ (pq − 1 − β)|X|/(A − 9), and (pq − 1)/β ≤ 63 pq/((q − 1)(2p − 57)) ≤ 78.75
p/(2p − 57) < 46 for p > 217. So Y ≤ 45 |X|/(A − 9) ≤ |X|. ∎

*Large p.* For each q ≥ 5, **every** generating set is fair when p ≥ 10^(24(q − 1)): the proof
on paper is in [`gillibert-large-p.md`](gillibert-large-p.md).

*Turning orders found by search: every order pq below 2000.* For q ≥ 5 a turning order is found,
and then tested from the definition alone, for every residue t of order q modulo p, for each of
the 35 orders pq < 2000 with q ≥ 5 and q dividing p − 1, from 55 = 11 · 5 to 1967 = 281 · 7
([`scripts/fair_pq_turning.py`](../../scripts/fair_pq_turning.py)). With
`fair_order_pq_of_turning` this settles those groups one by one, and Lean checks all 35
(`Paths/FairOrderPQSmall.lean`: the kernel tests the tables of
`Paths/Data/TurningOrderData.lean`). So every generating set of every non-abelian group of
order pq < 2000, q < p odd primes, is fair (`fair_order_pq_of_lt_two_thousand`; order 55 alone:
`fair_order_fifty_five`).
The search grows a path of residues from both ends and, when no new residue fits,
rotates it: the end is joined to a residue inside the path and the step after that residue is
dropped, which reverses the tail (the rotation of L. Pósa, *Hamiltonian circuits in random
graphs*, Discrete Math. 14 (1976) 359–364, here allowed only when the exponents on both sides of
the new step still differ by one). Short runs repeated from other seeds do better than
one long run; most residues need a handful of runs, a few need thousands (t = 100 modulo 239
more than eleven thousand; a turning order for t is one for 1/t with the exponents negated, so
the two are searched together). This is
a list of cases: no rule that gives a turning order for every p is known, and the search is of
no use for p in the thousands.

*Three step sizes are enough, by search (not proved).* A turning order seems to exist with the
exponent kept in 0, 1, 2, without going round modulo q: the steps are ±1, ±t, ±t², and every
second step is ±t. The order q of t then plays no part, and the statement is about any residue:

> for p prime and t with t² ≠ ±1 modulo p, ℤ/p has an order of all its residues whose steps are
> alternately ±t and one of ±1, ±t².

It gives a turning order for every q ≥ 5 (and q = 3), so it would settle every group of order pq.
When t² = −1 there are only two step sizes and no such order was found; t then has order 4,
which does not occur here. Divided by t, the steps are alternately ±1 and one of ±t, ±1/t. The
steps ±1 pair the residues as dominoes {1, 2}, {3, 4}, …, {p − 2, p − 1}, with 0 last, and the
other steps are edges of the grid of ℤ/p with the two directions t and 1/t. So the order exists
exactly when that grid, less one residue (the hole, where the order starts), has a tiling by
dominoes along t or 1/t which, with the first dominoes, makes one path from the hole to 0. A
search on tilings (flip two parallel dominoes, or slide the hole, when this does not raise the
number of loops) finds such a tiling, tested from the definition, for every t and every prime
p ≤ 401 (3,494 residues up to t → −t and t → 1/t); from 409 to 523 it has left 6 of 2,307
undecided, (431, 12), (433, 12), (439, 32), (457, 40), (499, 10) and (523, 28), which decides
nothing ([`scripts/fair_pq_three_steps.py`](../../scripts/fair_pq_three_steps.py); the script
runs the primes below a bound, 80 by default). A simple
rule is not enough: the tiling by t alone, with pairs of parallel dominoes flipped once to join
loops, gives one loop for 78% of the residues up to p = 200; and with the hole kept next to 0,
flips alone reach one loop for about 90% of them (p = 13, t = 2 is not among them, though it
has an order with the hole elsewhere). No pattern that repeats row by row has been identified.

*The same for any two jumps on any odd cycle, by exact search (not proved).* Nothing in the
statement above needs a prime, or the two jumps t and 1/t. For n odd and residues a, b with
a ≠ ±b, call an *alternating order* an order of ℤ/n whose steps are alternately ±1 and one of
±a, ±b, starting with a step ±1 and ending at 0 (so the steps ±1 are the dominoes {2j − 1, 2j}).

> ℤ/n has an alternating order exactly when a, b and n have no common factor. When moreover
> neither a nor b is ±1, it has one starting at every nonzero residue h.

The exact search of [`scripts/alternating_paths.cpp`](../../scripts/alternating_paths.cpp)
agrees with the first sentence for every pair 1 ≤ a < b ≤ (n − 1)/2 and every odd n ≤ 49, and
with the second for every odd n ≤ 35. The second sentence is the form an induction can carry:
the start is free. The three-step statement is the case n = p, a = t, b = 1/t. One direction is
immediate: the jumps of an alternating order pair off all the residues but its first, h, and a
jump stays in a class modulo g = gcd(a, b, n); when g > 1 a class that does not hold h has
n/g residues, an odd number, and cannot be paired off. The other direction is open.

A way to hold it (proved, it is a change of names). Number the dominoes j = 1, …, H, with
n = 2H + 1, and put N = H + 1. Say the walk from 0 is *up* at j when it stands on 2j, *down* when
it stands on 2j − 1; it starts up at j = 0. Each jump ±a has one even representative
2A among a, n − a, and one odd one, 2Ā − 1, with A + Ā = N. A jump by ±2A moves j by ±A and
changes the state. A jump by the odd representative keeps the state and moves j by +Ā or
−(Ā − 1) when up, by −Ā or +(Ā − 1) when down: these are the moves j → j ± A read round a
cycle of N places (the places 0, …, H) or round a cycle of H places (1, …, H). So the walk is a
Hamiltonian path of the interval {0, …, H} with differences A, B, closed into two circulant
graphs at once, of N and of H places, the state deciding which closing may be used and in which
direction. What does not suffice alone, by exact search: the differences A, B without closing
(already for A = 5, B = 6, N = 13); one closing without the other (n = 11, jumps 3 and 4, for
the cycle of N places; n = 13, jumps 3 and 5, for the cycle of H places); one jump alone (for
a = 4 and the primes up to 89 where it fails, the tiling by a alone leaves about n/8 loops at
best); the smaller jump used only between residues that lie within the larger jump of the two
ends of the line 0, …, n − 1 (n = 21, jumps 5 and 8).

*A step of induction: growing by two rows (proved on paper, tested by script; not in Lean).*
In the walk on the places j above, call *clean cut for A* at c a place between c and c + 1,
with A − 1 ≤ c ≤ H − A, such that the walk uses every flip {j, j + A} with c − A < j ≤ c, no
flip by B crosses it, and every move that keeps the state crosses it. Push the places above c up
by 2A and replace each of those flips by j → j + A → j + 2A → j + 3A: every move of the walk is
still a move (the cycles of N and of H places become cycles of N + 2A and H + 2A places, and the
moves that keep the state cross the cut, so they stretch with them), each new place is seen
once, the three flips leave the state as the one flip did, and the cut is still clean. A clean
cut for B, which lies at least max(A, B) away, stays clean as well. So a walk for (H; A, B) with
a clean cut for each jump gives one for (H + 2iA + 2kB; A, B), all i, k ≥ 0: an alternating
order of ℤ/n for the jumps 2A and 2B gives one of ℤ/(n + 4iA + 4kB) for the same two jumps.
[`scripts/alternating_growth.py`](../../scripts/alternating_growth.py) finds such a walk for
every coprime pair A < B ≤ 8, for an even and for an odd H near A + 2B, grows it by random
amounts and tests the grown orders from the definition (840 orders, all pass); hence, for these
21 pairs of jumps, an alternating order for every n beyond a bound. The cases found without a
clean cut (exact, n ≤ 37) all have A and B with a common factor. This is growth in two
directions out of the
several a proof needs: it keeps the jumps and lengthens the cycle, whereas for n = p, a = t,
b = 1/t the jumps are of the size of n, the walk is at most about one turn of the places, and
the step must be made for the other representatives of the jumps (the odd ones, which keep the
state) and for cuts in the other directions of the grid, where the jumps change with n.

*The reverse step, by exact search (not proved).* Take an alternating order of ℤ/n and a block
of m consecutive residues made of whole dominoes; take the block out and number the residues
left again in their order. A jump that passed over the block loses m, and a jump into the block
followed by a jump out of it becomes one jump. The order *shrinks* when what is left is an
alternating order of ℤ/(n − m) for jumps a or n − a and b or n − b (as integers).
`scripts/alternating_paths.cpp shrink` looks, for each pair of jumps, for an order that shrinks:
for every odd n from 9 to 45 every pair has one, and for about nine pairs in ten the block can be
the last domino of the order alone (n = 35: 126 pairs of 132; n = 45: 189 of 204). For
47 ≤ n ≤ 51 five pairs have no order that shrinks (n = 47: jumps 10, 20 and 13, 21; n = 49:
11, 22 and 15, 19; n = 51: 16, 22; in four of them b ≡ ±2a). So an induction on n by one block
is close to what happens but is not the whole of it: some cases need another move (several
blocks at once, which is what a cut in another direction of the grid amounts to), and for the
cases that do shrink, no property of the smaller order is known yet that both allows the block
to be put back and holds again afterwards.

*Linked pieces in place of one path (the joining rule is published; orders by search, not proved).*
The tiling above has to make one path with the first dominoes. Less is enough. Allow as pieces,
besides the dominoes along t and along 1/t, the **squares** {x, x + t, x + 1/t, x + t + 1/t}, and
call a cut of ℤ/p less the hole into such pieces **linked** when the pieces are connected, two
pieces being joined whenever a first domino has a residue in each (the hole's partner in its
first domino counts as paired with 0). In a linked cut, one of the two pairs of opposite sides of
each square can be chosen so that the chosen sides, the dominoes and the first dominoes make one
path from the hole to 0:

> ℤ/p has an alternating order for t and 1/t as soon as ℤ/p less one residue has a linked cut.

This is the rule by which a pairing of the vertices of a hypercube is completed to a Hamiltonian
cycle by edges of the cube (Fink; Sources). Take away a piece that leaves the others connected,
pair with each other the far ends of the first dominoes that leave it, complete the rest, and
read on the piece the pairing that the paths through the rest give: a single edge and a 4-cycle
complete every pairing of their own vertices to a cycle. For two pieces, single edges allowed,
it is Lemma 1(i) of Fon-Der-Flaass; for any number of pieces of at least four vertices it is
Lemma 2.1 of Romaniello, whose condition is exactly that the pieces be connected through the
pairing, and for pieces that are subcubes of a hypercube, as edges and 4-cycles are, the
condition is Gregor's (Sources). [`scripts/fair_pq_linked.py`](../../scripts/fair_pq_linked.py)
follows it (`join`), and tests every order it builds from the definition.

A search for a linked cut (loops exchanged between the tiling and the tiling by one jump alone,
two parallel dominoes made a square when they lie in different classes; `search`) finds an order
for every t and every prime 7 ≤ p ≤ 449 (4,347 residues up to t → −t and t → 1/t; from 200 on
after a quicker first attempt with the pattern below), and in seconds for the six residues left
undecided above (`one`). Of 18 residues of order 5 tried for primes just above 5000 it found 16,
and left (5021, 3703) and (5051, 1134), which decides nothing. For t of order q the order gives
the Hamiltonian path of the Cayley graph of {n, c} with p − 1 steps n, which `graph` builds and
checks on all pq vertices.

What decides whether a fixed pattern works is the parity of the smallest jump. Let m be the
smallest of the representatives of ±t and ±1/t in (0, p/2), and wind the line 0, …, p − 1 in
rows of m. When m is odd, two residues one above the other have opposite parities: the first
dominoes of consecutive rows are shifted like bricks, and the dominoes {x, x + m} chain along a
pair of rows. When m is even they are stacked, and the same dominoes close into loops of two;
the odd residues then pair the rows (0, 1), (2, 3), … and the even ones the rows (1, 2),
(3, 4), …. For the primes from 150 to 260 (996 residues): the tiling by one jump alone with
squares put greedily, the hole among 1, …, 8, is linked for 490 of the 496 residues with m odd
and for 364 of the 500 with m even; the pattern by rows just described, completed at the two
ends of the line by a matching of largest weight, for 960 of 976 (t = ±2, ±1/2 set aside), the
same in all parities. Neither is a rule for every p. With the tiling by the smaller jump alone,
m odd, and every hole tried (primes 61 to 109, 151 to 167, 233 and 239), 20 of 258 residues
have no hole that gives a linked cut, 14 of them with fewer than five rows. Two ways
round do not help: re-cutting a small class with its neighbours inside windows of 28 residues
links 2 of 143 failures of the first pattern; and the arguments for vertex-transitive graphs
that rest on fast growth ("Lovász's question" below) have nothing to hold here, because the
graph of ℤ/p with the jumps 1, t, 1/t is the Cayley graph of a commutative group and grows like
a grid of dimension 3 at every scale.

*Two families with no search: bricks (proved on paper, tested by script; in Lean as an order by a
formula, `Paths/RatioBricks.lean`).* Let μ be
an odd integer, 3 ≤ μ < p/2. For a even, the **brick** at a is the 2μ residues a, …, a + 2μ − 1
with the μ dominoes {x, x + μ}, a ≤ x < a + μ. For k = 0, …, μ − 1 put (w_2k, w_2k+1) =
(a + k, a + k + μ) when k is even and (a + k + μ, a + k) when k is odd.

> **Lemma (brick).** w_0, …, w_(2μ−1) lists the brick once; each {w_2k, w_2k+1} is one of its
> dominoes; each {w_2k+1, w_2k+2} is a first domino; w_0 = a and w_(2μ−1) = a + 2μ − 1, whose
> first domino is {a + 2μ − 1, a + 2μ}.

*Proof.* The first two claims are read on the definition, and w_(2μ−1) = a + 2μ − 1 because
μ − 1 is even. For k even, w_2k+1 = a + k + μ is odd (a and k even, μ odd) and
w_2k+2 = a + k + 1 + μ is the next residue; for k odd, w_2k+1 = a + k is odd and
w_2k+2 = a + k + 1. Last, a + 2μ − 1 is odd. ∎

So bricks laid one after the other from 0 make one path, with no square: the end of one is
joined by a first domino to the start of the next. If p ≡ 1 modulo 2μ, the (p − 1)/(2μ) bricks
followed by p − 1 are an order of ℤ/p with steps alternately ±μ and ±1 (the alternating order
with hole p − 1, read backwards). If p ≡ −1 modulo 2μ, lay the bricks up to a = p + 1 − 2μ and
stop the last one after k = μ − 2: its last column would be a + μ − 1 = p − μ, which becomes
the hole, and a + 2μ − 1 = p, which is 0 again, where the order began. So

> for μ odd dividing (p − 1)/2 or (p + 1)/2, 3 ≤ μ < p/2, ℤ/p has an alternating order with
> the single jump μ, written by a formula: a turning order whenever t or 1/t is ±μ.

In Lean the order is `RatioOrder.exists_order_of_bricks` (`Paths/RatioBricks.lean`), for μ odd and
p = 2μm ± 1, in the form of the good ratios; for p ≡ −1 it reads the bricks backwards from p
to 1, which is the same family. With the two levels of "Two levels whose steps are in a good
ratio" it gives more than the pair {n, c}: every generating set of the group is fair when such
a μ ≥ 3 is ± a power of r modulo p (`fair_order_pq_of_brick_power` in
`Paths/FairOrderPQLine.lean`, where the two theorems on good ratios are now stated for any
ratio whose order is given, `fair_order_pq_of_order` and `fair_order_pq_of_power_order`).

`bricks` writes the 327 orders for the primes below 400 and tests them from the definition. In
the walk on the places j above these are the moves +Ā and −(Ā − 1) taken in turn, which sweep
μ = 2Ā − 1 places at a time. The family is thin (μ = (p ∓ 1)/(2J)). In general
(p − 1)/2 = μB + U with 0 < U < μ: the bricks leave U first dominoes between them, which cannot
be paired with each other by the jumps. Pairing them two by two through an even jump, with
dominoes alone, gave one path in 11 of 91 cases tried (two pairs that cross split off a loop),
and no rule for them is known.

*Growing a linked cut by one block (proved on paper, tested by script; not in Lean).* A linked
cut can be lengthened as the walks are in "growing by two rows", for a length of either parity
and with no condition on the way the path runs. Take the line 0, …, n − 1 with n odd, two jumps,
each with its two lengths ℓ and n − ℓ, and a linked cut. An edge (a domino, or a side of a
square) **crosses** a when its lower end is below a and its upper end is not. Call a a **seam**
for a length ℓ of one jump when every edge of the other length n − ℓ of that jump crosses a, one
of the two lengths of the other jump always crosses a and the other, k, never does, and

- for ℓ odd: a is even, the hole is not a − 1 or a, and no edge of length ℓ crosses a;
- for ℓ even: a is odd, and the edges of length ℓ that cross a are the dominoes {x, x + ℓ} for
  all the x of one parity in [a − ℓ, a).

Insert 2ℓ cells at a, the cells from a on moving up by 2ℓ. For ℓ odd, cut the new cells as a
brick. For ℓ even, replace each crossing domino, whose upper end is now x + 3ℓ, by {x, x + ℓ} and
{x + 2ℓ, x + 3ℓ}, and add {y, y + ℓ} for the y of the other parity in [a, a + ℓ).

> **Lemma (growth).** The result is a linked cut of the line of n + 2ℓ cells for the jumps of
> lengths ℓ and k, and a is still a seam for ℓ.

*Proof.* The new cells are a, …, a + 2ℓ − 1. For ℓ odd the brick covers them once; for ℓ even
the first new row holds the upper ends x + ℓ of the dominoes that crossed and the lower ends y,
and the second row the ends y + ℓ and x + 2ℓ, so each new cell is in one piece. An edge that
crosses a gains 2ℓ and the others keep their lengths (when ℓ is even the dominoes of length ℓ
that crossed are replaced, as said). Whether a side of a square crosses a depends only on its
length (a side of length ℓ never does), so two parallel sides cross together or not at all, and
a moved square is a square. So
the lengths are ℓ and (n − ℓ) + 2ℓ for the first jump, k and (n − k) + 2ℓ for the other: in
both the two lengths add to n + 2ℓ. As 2ℓ is even, the first dominoes away from a are moved
whole. The hole and its partner are on the same side of a (for ℓ odd by the condition on the
hole, for ℓ even because a − 1 and a are not partners), so the partner of the moved hole is the
moved partner, and it is paired with 0 as before. For ℓ odd the
seam separates the first domino {a − 1, a}; by the brick lemma the dominoes of the brick and
the first dominoes inside it make one path from its first cell, now the partner of a − 1, to
its last, the partner of the cell that was a: the two cells are joined as before, through the
brick. For ℓ even no first domino is separated, each of the two new rows is made of whole first
dominoes, and the ends x and x + 3ℓ of a domino that crossed are joined through x + ℓ, its
partner y in a first domino (of the other parity, in the same row), y + ℓ and the partner
x + 2ℓ of y + ℓ. So every new piece is joined to an old one, and old pieces that were joined
still are. The edges that cross a are the same as before, with the first row of the new
dominoes when ℓ is even, so a is a seam again. ∎

So a cut with a seam gives a linked cut of every line of n + 2ℓi cells, i ≥ 0. `grow` takes
linked cuts found by the search for the primes below 80 (531 cuts), inserts a block at every
seam they have (352 bricks, 468 pairs of rows) and tests the order of each longer line from the
definition: all pass. As for the growth by two rows above, this is a step in the problem with
any two jumps: the longer line has the jumps ℓ and k as integers, which are not t and 1/t for
its length. An induction on n in that problem would need, in each line, a cut with a seam
of the right kind; the lemma keeps a seam but does not make one for another length, and what
property of the smaller cut would give it is not known.

*Which lines a block reaches (exact search on short lines; only the last case is proved).* Read
backwards, the growth says which lines come from a shorter one: those with a linked cut that
contains a block as the growth inserts it, with the edges around it as at a seam. Taking the
block out leaves a cut of the shorter line with a seam there; that it is linked is the argument
of the lemma read backwards, which the script does not test.
`reach N` looks for such a cut for the line of N cells and every two jumps A < B < N/2 with no
factor common with N: every place and kind of block, every hole, every cut of the rest into
dominoes, and squares made of two parallel dominoes wherever that joins two classes, with a limit
on the work for each place (so "not found" is not "no", and a "no" is for squares placed that
way).

| N | A < N/4: yes, no, not found | N/4 < A < N/3: yes, no | N/3 < A: yes, no |
|---|---|---|---|
| 29 | 56, 1, 0 | 0, 11 | 0, 10 |
| 31 | 59, 3, 1 | 0, 18 | 0, 10 |
| 37 | 83, 13, 4 | 0, 21 | 0, 15 |
| 41 | 113, 10, 3 | 0, 24 | 0, 21 |

For N odd from 43 to 61 the first column stays near four in five (246 of 301 for N = 61). In the
second, the only lines reached are those with A = (N + 1)/4 odd, with every B (N = 43, 51 and
59: 10, 12 and 14 lines); the others give "no", three "not found" at N = 57 apart. The last
column is empty for a reason that needs no search: when all four lengths lie between N/3 and
2N/3, a block of length ℓ has more than 2N/3 cells (ℓ even would need 4ℓ ≤ N), no edge is long
enough to pass over it, and the fewer than N/3 cells beside it hold no edge, so they are not
covered. So the growth by one block, as it stands, leaves the lines where the smaller jump is
above a quarter of N, apart from that one family; for the groups of order pq these are the
residues t for which ±t and ±1/t all lie between p/4 and 3p/4. A step that reaches them would
have to change both jumps, or be a direct construction with few rows; neither is known to us.

*A weaker target for q ≥ 5 (the mixing is in Lean, `Paths/FairLineMix.lean`; no construction for
every p yet).* A turning
order asks for far more than the mixture needs. With a classes of generators in N and m classes
on the line (m ≤ (q − 1)/2), mixing the paths through N first with other Hamiltonian paths of
Cay(G; n, c) balances the colours as soon as those paths have a share of n-edges at most
a/(a + m), so at most 2/(q + 1) in the worst case: it is enough to have, for every r of order q,
a Hamiltonian path of Cay(G; n, c) with at most 2(pq − 1)/(q + 1) edges of n. A path through the
line first has p − 1 of them, about half of what is allowed.

Write the elements (a, k), with c: (a, k) → (a, k + 1) and n: (a, k) → (a + rᵏ, k); the cosets
of ⟨c⟩ are p cycles of length q. A cycle of the graph that alternates c-edges and n-edges and
meets j cosets, one c-edge in each, joins j of these cycles into one when its c-edges are
exchanged for its n-edges (the j cycles being different ones). For q ≥ 5 there is no such cycle
through 2 or 3 cosets, and there is always one through 4: the *square* a, a + rᵏ,
a + rᵏ + rᵏ⁺¹, a + rᵏ⁺¹ with the c-edges between levels k and k + 1, because the translations at
two levels commute. So any tree of alternating cycles, closed by one open alternating path,
gives a Hamiltonian path with at most 4(p − 1)/3 edges of n, within the bound for every q ≥ 5.
What is missing is a rule that builds such a tree for every p and r: two squares that share a
coset must be of different levels. A search that chooses squares at random, and drops a few
when it is stuck, finds a tree for every prime below 260 for q = 5 and 7 and below 340 for
q = 11, each path checked ([`scripts/fair_pq_squares.py`](../../scripts/fair_pq_squares.py)):
nothing blocks the method there, and nothing is proved by it. Periodic choices (the same
pattern of squares repeated along one direction) do not work in general: they need 1, r and
r² in a special position modulo p. 

*The same graphs as one crystal folded by a lattice (on paper; the growth by script).* The
conjugates of n by the powers of c are the translations by rᵏ: they commute, and their product
is 1 because the powers of r add up to 0. So G is a quotient of Γ = A ⋊ ℤ/q, where
A = ℤ^q/(1, …, 1) is a free abelian group of rank q − 1 with q generators e₀, …, e_(q−1) of sum
0, shifted by c; the kernel is the lattice K of the x in A with ∑ xₖrᵏ ≡ 0 (mod p), of index p
in A and kept by the shift. The Cayley graph of G for n and c is therefore the Cayley graph of
Γ, which depends on q only (call it the *crystal*: at level k the edges of n go along eₖ),
folded by K, and the cosets of ⟨c⟩ are the points of A/K = ℤ/p. Measure a class of A by the
usual length of its representative of sum 0. The shifts of a shortest vector v ≠ 0 of K are
vectors of K of the same length, q − 1 of them independent (the argument of the existence
proof of "Polygons along a progression"), so |v|^(q−1) is at least the determinant p/√q of K,
and Minkowski's theorem bounds |v| above by a constant times the same power of p:

  (p/√q)^(1/(q−1)) ≤ |v| ≤ C(q) · p^(1/(q−1)).

Two points of A closer than |v| lie in different classes, so around each coset the graph is
the crystal itself as far as about p^(1/(q−1)) steps of n, for every p and every r: the short
closed walks (the squares above, the polygons) and the way they meet are those of the crystal,
and p and r only enter through the way a cell of K closes on itself.
[`scripts/fair_pq_crystal.py`](../../scripts/fair_pq_crystal.py) finds |v|/p^(1/4) between 0.89
and 0.94 in the 206 cases with q = 5 and p < 3000.

A tree of squares can be followed from one coset to the next, so it lifts to the crystal, and
its cosets are then points of A in different classes of K. So a tree of squares through every
coset is the same thing as a set of p points of the crystal, one in each class of K, that is a
tree of squares there (two squares at one point being of different levels): a cell of K of
that shape.
The plainest rule, growing the tree outwards from one coset (the cosets in the order of their
distance in steps of n; a coset not yet in takes, among the squares through it that meet the
tree in exactly one coset, the one nearest to the start), leaves out 5.3% of the cosets on
average for q = 5 and p < 1000 (9.9% at most, 80 cases) and 6.1% for q = 7 and p < 700 (14.1%
at most, 60 cases). Taking then any square that lowers the number of loops, until none does,
ends with one loop in 53 of the 80 cases and in 41 of the 60, each a Hamiltonian cycle with at
most 1.58p edges of n, within the bound; the other cases end with 2 or 3 loops. So nothing in
the crystal stands in the way, and what a proof must control is the place where the growth
meets itself, the only place where K is seen: a rule that fills a cell of K exactly, for every
K. None is known here.

*A surface whose boundary is the loops (on paper; checked by script).* Take squares that can
be exchanged together: no edge of c is given up twice and no edge of n is taken twice. Glue a
disc on every coset of ⟨c⟩, along its cycle of c, and a disc on every square, along its closed
walk of 8 edges. A disc of a coset and a disc of a square meet along the edges of c given up.
An edge lies on at most two discs, and around an element the discs follow one another (the
coset, and at most one square on each side), so the result is a surface, and its boundary is
made of the edges that lie on one disc only: the edges of c kept and the edges of n taken.
*The loops are the boundary circles of this surface.* So whether a connected piece of it has
one loop can be read on the piece alone:

- *A tree of squares is a disc*: one loop, as above. A connected piece with s squares and m
  cosets has m − 3s ≤ 1, and it is a tree when m − 3s = 1.
- *One square too many closes a band.* When m = 3s there is one ring of squares, and the two
  edges of the band, followed around the ring, either close into two loops or change places
  and close into one. Which one is told by colours: the walk of a square passes its four edges
  of c upwards and downwards in turn, so colour the cosets of a tree with two colours that
  change along every side of a square (two opposite corners have the same colour). A square
  that meets the tree in two cosets, the other two being new, gives one loop exactly when it
  is *twisted*: it disagrees with the colours (two corners on one side with the same colour,
  or two opposite corners with different colours). The count of loops agrees with this for the
  429 such squares of the trees grown for q = 5, p < 400, and the 466 for q = 7, p < 300.
- *Pieces join like a tree.* Let two sets of squares have one loop each on their cosets, and
  exactly one coset a in common, where the edges of c of a given up by the first all lie
  between two given up by the second that follow one another (always so when one of them
  gives up one edge of a only). Then together they have one loop. Proof: let J be the stretch
  of the cycle of a that holds the edges given up by the second set and none given up by the
  first, from u to w. The loop of the first set
  alone is J and a path R₁ from u to w; the loop of the second alone is the rest of the cycle
  of a and a path R₂ from u to w, through J. The edges of the two sets together are those of
  R₁ and R₂, which meet at u and w only.
- *A twisted ring exists in the crystal*, because the q directions add up to 0 and q is odd:
  the squares of the levels 0, 2, …, q − 3 from the cosets b, b + e₀ + e₁, b + e₀ + … + e₃, …,
  each joined to the next by opposite corners, and the square of the level q − 2 through
  b − e_(q−1) and b, which are on one side of it. For q = 5 it has 3 squares and 9 cosets.
  It is one loop, it can be joined to squares at any of its cosets, and it adds 3(q + 1)/2 − 1
  cosets, a number that is 2 modulo 3, where a square adds 3.

So a Hamiltonian cycle is no longer asked to be a tree of squares: any pieces with one loop
each, joined like a tree, will do, and a coset left out can be taken in by a square that
closes a twisted band. [`scripts/fair_pq_surface.py`](../../scripts/fair_pq_surface.py) checks
the two rules (random trees of squares and twisted rings: one loop in all 171), and looks at
the cases where the plain rule of the paragraph before ends with several loops: changes of
one square, or of two squares that share a coset, bring every one of them to one loop (64 of
64 for q = 5 and p < 2000, 19 of 19 for q = 7 and p < 700, 8 of 8 for q = 11 and p < 700), within
(pq − 1)/2 edges of n, and within 2(pq − 1)/(q + 1) but for p = 23, q = 11. That is a search.
What is missing for a proof is a rule: a cell of K covered by pieces whose joining can be
followed, with a twisted piece ready wherever cosets are left out along the place where the
growth meets itself.

*Taking in one coset (by script, in the crystal).* A coset left out alone is taken in where
the squares next to it can be laid again: call *absorber* a pair of pieces with one loop each,
one on a set V of cosets and one on V with one more coset. By the joining of pieces above,
whatever is joined to V at single cosets, giving up one edge of c there, stays one loop when
the first piece is replaced by the second, as long as the edges the second uses are free. An absorber lives in the crystal,
so it serves every p for which its cosets are different, and its translates serve every
coset. [`scripts/fair_pq_absorb.py`](../../scripts/fair_pq_absorb.py) lists the pieces of at
most 4 squares for q = 5, up to translation (120 of 2 squares, 4510 of 3, 204170 of 4): no
absorber has fewer than 4 squares, and 460 have 4, each a twisted band of 4 squares on 12
cosets that becomes a tree of 4 squares on 13. Put in ℤ/p with squares joined around it at
random, the first of them takes in its coset, in one loop, in the 38 cases of 70 (p < 1000)
where the squares of the tree were free. A tree as it comes is seldom an absorber: of 2000
trees of 4 squares drawn at random, 51 can take in some coset next to them, by 5 squares on
the same cosets (65 of 1000 trees of 5 squares, 63 of 500 trees of 6). So the twisted bands
have to be laid on purpose, where the cosets will be left: along the place where the growth
meets itself. That layout is the part still missing.

*Holes that move (by script).* Call *hole* a coset in no square, and *end square* a square
with three cosets in no other square. Taking off an end square and putting in a square through
a hole, two of the three cosets set free and a covered coset, moves the hole to the third
coset set free and changes nothing else: both squares hang on by one coset. Two holes that
come to lie on one square with two covered corners are taken in together when the square is
twisted, and three holes on a square with one covered corner are taken in by it. The number of
holes has the parity of the number of squares that hang on by one coset, so it is made even by
one end square more or less, and no hole has to be taken in alone.
`scripts/fair_pq_surface.py walk` grows the tree outwards and then uses these steps only, the
moves drawn at random: within 2000 of them it ends with one loop in 76 of the 80 cases with
q = 5 and p < 1000, and in 58 of the 60 with q = 7 and p < 700. So the holes are not held where
the growth leaves them. A proof could then fix one repeating tree of squares in the crystal,
show there that a hole can be led anywhere (a check of finitely many moves, the same for
every p), and bring the holes together two by two; what the fold by K changes is only where
the holes start. This is not done.

*Joins that need no count (on paper; the first join in Lean; the rule by script).* What a square does to the loops
can be read off its four cosets alone. Let the square have level k and the cosets c₀, c₁, c₂,
c₃ in order around it, and write Lᵢ and Uᵢ for the elements of cᵢ at the levels k and k + 1.
It gives up the four edges LᵢUᵢ and takes L₀L₁, U₁U₂, L₂L₃ and U₃U₀. Without the four edges
given up, the loops through them are four paths that pair up the eight elements, and the loops
afterwards are the cycles of that pairing with the four new edges. If the four edges lie on
four different loops the paths are Lᵢ to Uᵢ and there is one cycle: this is the join used so
far. If two of the edges lie on one loop, the two paths left of that loop are Uᵢ to Lⱼ and Uⱼ
to Lᵢ when the loop passes the two edges in the same direction, and Lᵢ to Lⱼ and Uᵢ to Uⱼ when
it passes them in opposite directions. Following the eight elements round in each case gives:

- two opposite cosets on one loop and the other two on two more loops: one loop when the first
  loop passes its two edges in opposite directions, two when in the same direction;
- two neighbouring cosets on one loop and the other two on two more loops: one loop when the
  first loop passes its two edges in the same direction, two when in opposite directions;
- c₀, c₂ on one loop and c₁, c₃ on another: one loop, unless both loops pass their two edges
  in opposite directions; then two.

The loop around a tree of squares passes the edges of c of a coset all upwards or all
downwards, and the two colours of the paragraph on surfaces are these two directions. So for a
tree the direction is known from the colours, and in the third case a tree with the same
colour at c₀ and c₂ is joined to *any* loop through c₁ and c₃, whatever that loop is made of.
A set of squares put in one by one, each of them a join of one of these kinds with the tree
it needs still a tree, therefore ends with one loop for each piece, and nothing has to be
counted. In particular: if the cosets are shared out among trees of squares D₁, ..., D_N, and
squares Q₂, ..., Q_N are added, Q_i with two opposite cosets in D_i of the same colour and
the other two anywhere in D₁, ..., D_(i−1), all of them fitting together, the result is a
Hamiltonian cycle with 4((p − N)/3 + N − 1) edges of n. For q ≥ 5 that is within the half
share (pq − 1)/2 as soon as 16N ≤ 7p + 21, which always holds, since each of D₂, ..., D_N has
a square and so at least four cosets; for q = 5 it is within the bound of the line when
8N ≤ p + 11.

`scripts/fair_pq_join.py` uses these joins only, and always takes the one that involves the
smallest piece. `check` compares every join with a count of the loops (646 joins, q = 5,
p < 200: all as said). `join` ends with one loop in 79 of the 80 cases with q = 5 and p < 1000
(not for p = 11, r = 3; in 73 at the first try, in the others after a change in the order of
equal choices), and at the first try in all 60 cases with q = 7 and p < 700, all 60 with
q = 11 and p < 700 and all 30 with q = 13 and p < 400. In every one of them the cycle is a
tree of squares over all the cosets when p ≡ 1 (mod 3), and two trees joined by one square of
the third kind when p ≡ 2 (mod 3), so it has 4(p − 1)/3 or 4(p + 1)/3 edges of n, within the
bound of the line. Growing outwards from one coset, as above, left one coset in twenty out;
joining the smallest pieces first leaves none, and no hole has to be moved. Why it leaves none
is not proved. Joined in this order the pieces are, in the crystal, a square, then four squares
around a fifth (16 cosets), then four of those around a square, and so on. A tree of squares
in the crystal cannot repeat in two independent directions: the shifts that keep it would act
freely on a tree (cosets and squares as its points), a group that acts freely on a tree is
free (J.-P. Serre, *Trees*, Springer, 1980, I §3.3, Theorem 4, p. 27), and two independent
shifts commute. So a proof cannot lay one repeating tree over the crystal; it has to follow
this nesting to the place where the fold by K cuts it, and that is open.

*Trees of squares in Lean.* The first join, four different loops, is proved, with what it gives:

- `Paths/FairSquares.lean`: a tree of squares over all the cosets is a Hamiltonian cycle of
  `mulCayley {n, c}` with four edges of n for each square
  (`IsSquareLoop.exists_isHamiltonianCycle`). A tree is built square by square, each new one with
  its four cosets in four different loops (`IsSquareLoop.square`). The only condition is that no edge of c is given up
  twice: an edge of n taken twice would have both ends in one loop already.
- `Paths/FairLineMix.lean`, `Paths/FairFewSteps.lean`: if for every r ≠ 1 with r^q = 1 there is
  such a tree for r or for 1/r, every generating set of G is fair, not only {n, c}
  (`fair_order_pq_of_squareLoops`). A tree has (p − 1)/3 squares, so p ≡ 1 (mod 3) and the share
  of n is always small enough. The mixing is the one used for the turning orders.
- `Paths/FairSquaresCheck.lean`: a test of a list of squares by the kernel, in one pass. A tree that
  the map (a, k) ↦ (ra, k + 1) leaves unchanged is stored by its squares of level 0 only, q times
  fewer. `scripts/fair_pq_join.py symmetric` finds one for nearly every p ≡ 1 (mod 3) tried; where
  it does not and pq > 2000 (q = 11, p = 199, two of the residues r) the whole tree is stored.

For p ≡ 2 (mod 3) no tree of squares covers the cosets: s squares put in as a tree have 3s + 1 of
them. The third kind of join is not needed in Lean, because a tree need not start from one coset.
Any loop made of s squares on 3s − 1 cosets will do as a start, and each square put on it by the
first join adds three cosets, so it ends with (p + 1)/3 squares and 4(p + 1)/3 edges of n.

- *The start.* A search through sets of squares that hang together, for one large p, finds such loops
  of five squares on 14 cosets for q = 5, 7, 11 and 13 (for q = 5, where the search was complete,
  none with fewer squares, and 1458 with five, counted up to translation). For each q one of them is
  written as a word of 14q letters in c and n (`START` in `scripts/fair_pq_join.py`). The same word is
  a loop on 14 cosets for every prime p ≡ 2 (mod 3) below 20000 and every r, but for p = 11, 41
  (q = 5), 29 (q = 7), 23, 419 (q = 11) and 53, 131, 521 (q = 13), where some r fail. That it is one
  for every large p is not proved here, only tested for each p.
- `Paths/FairSquaresStart.lean`: a word that passes the test of the kernel is a loop made of
  squares, and with a list of squares put on it, a loop over all the cosets
  (`hasSquareLoop_of_grownOk`).

With tables of both kinds for the primes with pq > 2000, printed by `scripts/fair_pq_join.py lean`
(`Data/SquareLoop*.lean`), and the orders below 2000, **every generating set of every non-abelian
group of order qp is fair for these primes p > q** (`Paths/FairSquaresTables.lean`):

| q | range | new orders | theorem | kernel check |
|---|---|---|---|---|
| 5 | p < 5000 | 146 | `fair_order_five_mul_prime_of_lt` | 192 s, 5.2 GB |
| 7 | p < 3000 | 61 | `fair_order_seven_mul_prime_of_lt` | 86 s, 4.7 GB |
| 11 | p < 2000 | 23 | `fair_order_eleven_mul_prime_of_lt` | 45 s, 4.8 GB |
| 13 | p < 2000 | 21 | `fair_order_thirteen_mul_prime_of_lt` | 53 s, 5.2 GB |

The bounds are a choice, to keep the check light (time on the maintainer's machine, memory of one
process); for q = 11 and 13 the kernel also accepted the tables up to 3000, with 8 GB. This is a list of
cases: that the squares can always be put on, for every p, is not proved.

*A search for a repeating pattern (by script; nothing that fills the crystal).* Three things
were tried to turn the rule into a pattern laid down in advance.

- *A cell with a free edge.* A set of points of the crystal, one in each class of K, with a
  set of squares of the crystal on it that gives one loop, is a Hamiltonian cycle as it
  stands: nothing has to fit across the fold. `fair_pq_join.py cell` takes as cell the points
  reached first from 0 and allows only the squares inside it. For q = 5 and 200 ≤ p < 700 less
  than half of the squares are inside, and between 8 and 93 pieces are left in each of the 40
  cases. In dimension 4 a cell of a few hundred points is mostly edge, so at these sizes the
  squares across the fold cannot be left out.
- *One tile and its copies.* Take a tree of squares as a tile, a lattice M of the crystal
  under which its copies cover the crystal once, and ask for a *connector*: a square with two
  opposite cosets in the tile, of the same colour, that fits with all the copies. By the
  paragraph above it joins the tile to whatever holds its two other cosets.
  `scripts/fair_pq_tiles.py` goes through every tile of at most four squares for q = 5 and
  every such lattice with cyclic quotient (the only kind for the indices 7, 10 and 13). No tile
  of two or three squares has a connector to its copies. Of the 200480 trees of four squares,
  17390 repeat and have a connector, in 26340 pairs of a tile and a lattice; 14540 of the pairs
  have a connector to the copies, at most four. For 240 of them one connector has both other
  cosets in a single copy, at d: the copies at 0, d, 2d, ... are then joined one after the
  other, and a row of any length is one loop by the assembly above (counted for six copies, all
  240). No pair has two such connectors, and a pair with one has at most one other connector,
  so one tile of at most four squares gives rows, and nothing that spreads in all four
  directions.
- *Blocks of copies.* Joining the copies of a tile inside a block (2 × 2 × 2 × 2 to
  3 × 3 × 3 × 3 copies along a basis of M) with the rule above and a free edge ended with one
  loop for 2 to 6 of 30 tiles tried, not the same ones for each block. (Scratch runs, not in
  the scripts.)

So the search found rows, and no tile that repeats in every direction with joins known in
advance. What the rule does near the fold is still the part that no pattern describes.

*One tile laid in a cell, and the rest repaired (by script; the answer is no at these sizes).* The
bound leaves room beside a tree of squares: 5p/3 edges of n for q = 5, where a tree takes 4p/3. So
one can ask for less than a pattern that fills the cell: lay a pattern that does not depend on p
where it fits, and join what is left by search. `scripts/fair_pq_bulk.py` gives each coset its
shortest representative in the crystal, lays the copies of one tile of four squares that lie
wholly among these, with its fixed joins from copy to copy, and then adds squares that fit and
make one loop of the loops they meet, the smallest loop first. The tile is one of those above
that has a row connector and one more: up to the symmetries of the crystal there are 24 pairs of
a tile and a lattice with a row connector, and 8 have a second one. In these 8 the steps to the
three copies that the two connectors reach span a plane, not the whole crystal. (Counted by a
scratch run, not in the scripts, and not proved.) The repair is a free search, not a fixed list of
moves.

- *The cell is mostly edge.* Near p = 1000, 71% of the cosets have a neighbour outside the cell and
  the copies cover 19%; near 10000 it is 49% and 46%, near 10⁵ 30% and 65%, near 10⁶ 18% and 80%.
- *The repair.* For the 80 cases with p < 1000 one loop is reached in 79 (not p = 11, r = 3), as
  with nothing laid. For 21 cases spread over 1000 < p < 5000 it is reached in 16; the other five,
  all above 3000 where there are ten, stop at 3 to 18 loops after five orders. With nothing laid
  the same search reaches one loop in all 21, at the first order.
- *The bound is not the obstacle*: at most 0.84 of it is used above p = 1000. What is missing at
  the end is a square that still fits.

So the room left by the bound does not by itself make a repair possible, and a rigid pattern
makes it harder at these sizes than joining the smallest loops first everywhere. This says
nothing on p much larger, where the fold is a smaller part, nor on other tiles or another repair.

*Primes of the form 1 + r + r² + r³ + r⁴ (by script; no rule found).* For q = 5, take a prime
p = 1 + r + r² + r³ + r⁴ and the multiplier r itself (r = 2, 7, 12, 13, 17, 22, ... give
p = 31, 2801, 22621, 30941, 88741, 245411, ...; whether there are infinitely many is not
known). The lattice K of the crystal is then generated by the five vectors r·e_k − e_(k+1), so
a residue is a number written in base r and a step of level k adds one to its digit k: the
fold, the part that no pattern above describes, has a known and simple shape. The same holds
for any modulus m = 1 + r + r² + r³ + r⁴, prime or not, and a rule in r could be tested for
every r. Four kinds of explicit set were tried in the setting where every step goes forwards
("Every step forwards" below), and none gives a rule.

- *Runs.* Name the sites so that a straight step of level k adds rᵏ to the name, and take as
  straight sites the names 0, 1, ..., u − 1. For r = 2, ..., 10 no u up to m/2 gives one loop.
  With names in which the step adds rᵏ(r − 1), only r = 3 has such a u (r = 2, ..., 13). The
  names 0, d, 2d, ..., (u − 1)d give one loop for other d and some u (for r = 3 and r = 4,
  d = 1 + 2r and d = r² − 1 among them), with no pattern in the values of u.
- *Digits.* Straight sites whose name has its digit j in base r in a given interval: for
  r = 4, ..., 9 no such set of at most about half of the sites leaves fewer than five loops.
- *Powers.* For every prime p < 700 with q = 5 (not only these primes) and e = 2, ..., 8 with
  5e dividing p − 1, the e-th powers, or their multiples by one residue, as straight sites
  (these sets are closed under multiplication by r): one loop only for the squares when
  p = 41, and the number of loops grows with p.
- *Trees of sites and cosets.* ("When the count is reached" below.) An exact search,
  [`scripts/fair_pq_site_trees.cpp`](../../scripts/fair_pq_site_trees.cpp), roots the tree at
  one coset, so that each site has one coset nearest to the root and q − 1 others, and every
  coset but the root is one of those others exactly once. It finds no tree for p = 41, 61 and
  101 (every case tried), and does not decide m = 121 within 100,000,000 steps. A count that
  proves nothing says why: there are about e^(0.56 m) sets of (m − 1)/4 sites, and (m − 1)/4
  random sets of five residues form a tree with probability about e^(−0.60 m). With three
  levels in place of five the same count gives about e^(0.24 m) trees, and there a tree is
  easy to write down: for m = 1 + r + r², r odd, the blocks {v, v + 1, v + r + 1} with
  v = i + (r − 2)(r + 1) for 0 ≤ i < r (a row), v = i + j(r + 1) for even i < r and
  0 ≤ j ≤ r − 3 (the teeth of a comb under the row), and v = m − 2 (which takes in the two
  residues left) are (m − 1)/2 blocks, connected, over every residue (checked for r ≤ 39).
  So for five levels the sites alone are too few for a tree, and a comb of this kind would
  have to be made of the squares above, which are twenty at each coset.

For squares the simple fold does not remove the earlier difficulty: a comb needs a piece that
repeats along a row and joins from row to row, and the search above found rows only. The rule
"smallest piece first" does end with one loop for p = 2801 and r = 7 (the order 0: two trees
and one square of the kind "two", 3736 edges of n). No proof for these primes was found.

*What the literature gives for such trees.* A spanning tree of a hypergraph (connected, no
closed chain, every vertex reached) is decided in polynomial time when the edges have three
vertices and is NP-complete when they have four or more (Lovász; Andersen and Fleischner;
Caracciolo, Masbaum, Sokal and Sportiello; "Sources"). The existence theorems found all ask
for more than these hypergraphs have, in which a coset lies in twenty squares whatever p is:
every pair of vertices in an edge (Goodall and de Mier, for three vertices), a random regular
hypergraph of degree above log n (Dudek, Frieze, Ruciński and Šileikis), or the right number
of edges inside every large set of vertices (Hàn, Han and Morris). The partition condition of
Frank, Király and Kriesell is for a weaker notion (|V| − 1 edges, each cut down to two of its
vertices, forming a tree). No statement was found for the translates of a fixed set in ℤ/p, so
a proof has to be a construction.

*Trees that multiplication by r carries to themselves (on paper; the trees by script; no rule
found).* Multiplying on the left by c, (a, k) ↦ (r a, k + 1) in these coordinates, sends the
square of level k and base b to the square of level k + 1 and base r b. On the cosets it is
multiplication by r: the coset 0 stays, and the others fall into (p − 1)/q orbits of q cosets. A
tree of squares over all the cosets that this map carries to itself is the q images of each
square of a set B of (p − 1)/(3q) squares of level 0, so p ≡ 1 (mod 3q). In the other direction,
B gives such a tree when no coset lies in two squares of B, and the squares of B, each read as
the four orbits of its cosets, form a tree on the orbits and {0} (four different orbits in each
square, and all of them joined). For then no two squares of one level meet; the squares of B can
be put in an order where each has one orbit already reached and three new ones; and the q images
of a square, taken one after the other, each have one coset already reached and three new ones,
which is a tree of squares in the sense of "Joins that need no count". Its cycle is a pair tour
of "One class on the line, in the same way" below, with 4(p − 1)/(3q) steps ± 1 in a round.
`scripts/fair_pq_symmetric.py` looks for B with the rule that joins the smallest piece first,
on the orbits, and tests each tree on the graph itself. For q = 5 it finds one in 303 of the
304 cases with p < 10000 (not p = 31, r = 2); for q = 7, 11 and 13 and p < 5000 in 157 of 159,
161 of 165 and 154 of 156 cases. In the nine cases left (p = 31; 43 and 127; 67 and 199; 79) a
search through every set B finds none, so trees with this symmetry do not exist for every p.
Where one exists it is q times shorter to write down. No rule was seen in the sets B.

The method of difference families, a few base blocks carried around by a group of
multiplications, with existence for every large prime by a count of residues in prescribed
classes, does not apply as it stands. Its counts are for the classes of a subgroup of index e
of the units: t residues with prescribed classes for all their differences exist once the prime
is above e^(t(t−1)) (Wilson, Theorem 3), and a residue x with prescribed classes for x − b₁, …,
x − b_t exists once it is above t²e^(2t) (Buratti and Pasotti, Theorem 2.2 and formula (2);
"Sources"). Here the classes that matter are the orbits, of index (p − 1)/q, far outside both
bounds; and a unit other than ± a power of r does not send squares to squares, so no larger
group of multiplications can carry the base blocks.

*Squares at random, and how the choice grows with q (by script; nothing proved).* A coset lies
in 4q squares whatever p is, and a set of s squares that fit, with one loop at the end, is inside
the bound of the line when s ≤ pq/(2(q + 1)): for large q that is nearly half as many squares
again as the (p − 1)/3 of a tree. So a tree is not needed, and for large q there is more choice
at every coset. `scripts/fair_pq_random.cpp` measures it with no rule at all. First every square
is tried once, in a random order, and put in when it fits and its four cosets lie on four
different loops; then, while two loops or more are left, squares are tried in a random order and
the first that fits and lowers the number of loops is put in. The first phase leaves 8% of the
cosets alone for q = 5 and 3% for q = 47, and little else. The finish ends with one loop, inside
the bound, in every run for q = 7, 11, 13, 17, 23, 31 and 47 (1,533 runs, p up to 10000, at most
0.95 of the bound used, and 0.75 for q = 47), and stops with several loops in 35 of 286 runs for q = 5
(p < 3000), more often as p grows. About half of the squares through a coset left alone fit and
take it in, so about 2q of them: 5 of 20 for q = 5, 32 of 68 for q = 17, 96 of 188 for q = 47.
Whether such a square gives one loop or more depends on the directions in which the large loop
passes the three edges of c given up on it and on the order in which it meets them, which is not
read off the cosets nearby ("One square and a coset left alone"). And for one q the least number of such squares over the cosets of a
run falls as p grows (for q = 7: 4.9 on average for p < 1000, 2.6 near p = 5500), so for p large
enough against q some coset has none. A proof for every p, even for large q only, therefore
cannot rest on chance alone: it needs a change nearby that gives such a coset a square, or a
first phase that leaves no coset alone.

*One square and a coset left alone (the count on paper; the rest by script).* Give every loop
a direction. A loop that is a tree of squares passes all the edges of c it keeps at one coset
the same way, up or down, and at the four cosets of each of its squares in turn one way and the
other ("Joins that need no count"). Call the *tail* of an edge of c the element it leaves in
that direction. Let a square fit, and let its four cosets, in their order round the square, go
one way and the other in turn. Then each of its four edges of n joins the tail of one edge given
up to the head of the next one round the square, so the new loops have directions too, and the
element that follows a tail is now the one that followed the next tail: the map "the element
that follows" is the old one after the four tails are moved one step round, a cyclic permutation
of four things. Such a permutation is odd, so the number of loops changes by an odd number. Two
consequences. For a set of s squares that fit, and one choice of a direction for every coset
that goes one way and the other in turn round each of them, the tails of different squares are
different elements, so the number of loops has the parity of p + s. And for a coset x left alone
beside one large loop, with a square through x whose three other cosets lie on the large loop
and go one way, the other, and the first again (x takes the direction of the middle one): the
two loops become one or three, never two, and one exactly for one of the two orders in which the
large loop can meet the three edges given up. So no single square of this kind is sure, and
an even number of them never makes one loop of two: a change that is sure needs the order, or
three squares, or directions that do not go in turn. `scripts/fair_pq_order.py square` measures
it after the first phase above (q = 7, four p between 400 and 900, and q = 17, two p between 400
and 1200; 267 cosets left alone). With directions in turn: one loop for 729 squares, three for
733, two for none. With the other directions: one loop for 2,197, two for 2,171, three for none.
The order is fixed by the tree, by where the paths from the three cosets meet in it, and that
is far: of the 2,926 squares that give one loop, 17 have their three other cosets joined by at
most 5 squares of the tree, and 2,586 by 12 or more. So nothing within a few squares of a coset
left alone says which square takes it in, and a change of a fixed small size that is sure for
every such coset was not found; what stays true is that each such square is one of two equally
frequent cases, about 2q times over.

*Parents given by an order (the tree on paper; the test by script; no rule found).* In the
constructions of de Bruijn sequences by joining the cycles of necklaces, every cycle but one has
a *parent* given by a formula (flip the last 0 of the necklace, or its first 1), a join
exchanges what follows two words, one on each cycle, and so always makes one cycle of two; since
no word serves two joins, the joins can be done in any order, and the rule gives a tree because
each step brings the necklace nearer to the root (Sawada, Sears, Trautrim, Williams, Theorem 1
and the four rules, p. 4). The proof that Kneser graphs are Hamiltonian joins two cycles by a
cycle of four edges that has two opposite edges on them, and its work is to choose such joins
that share nothing and that link all the cycles (Merino, Mütze, Namrata, Section 1.6.3, p. 9,
and Theorem 41, p. 54). Both rest on a join of two. The graph here has none for q ≥ 5: a cycle
of four edges would be a word of four letters n, 1/n, c, 1/c equal to 1, and the only candidates,
c n^j c^(-1) n^i with i, j = ±1, would need r = ±1. The smallest exchange is the square, which
takes four cosets at once (the first paper has joins of several cycles at one place for larger
alphabets, with a condition on the tree, its Chain Property, p. 6). What does carry over is the
order. Number the cosets 0 to p − 1 in any way and call the smallest coset of a square its
*parent* and the three others its *children*. If every coset but 0 is a child of exactly one
chosen square, and the squares fit, then every coset leads to 0 by parents, there are (p − 1)/3
squares, and they form a tree of squares: one loop, with no count. So a parent rule here is a
way to split the cosets other than 0 into the triples of children of squares that fit. The
difference with the necklaces is that the three children must agree on their square, where a
join of two asks nothing of the other children of a parent. `scripts/fair_pq_order.py sweep`
tries the plainest rule, with the cosets in their order as integers: each coset in turn that is
no child yet takes a square through it whose three children are no children yet, by one of four
ways to choose. It leaves 9% to 12% of the cosets without a square for q = 5, 7% to 10% for
q = 7 and 6% to 7% for q = 17 (p up to 2500), no fewer than squares drawn at random, and they
gather at the end of the order (for q = 17 and the choice of the square whose largest coset is
smallest, all of them in the last three tenths): the last cosets of any order find their
squares used up. No formula for the triples was found.

*Maps with one face (the count on paper; the tests by script; no rule).* When every coset has a
direction and the squares go one way and the other in turn round each of them, the picture of
"A surface whose boundary is the loops" is a *hypermap*: two permutations of the pq elements,
the cycles of c (the cosets, in their directions) and the cyclic permutations of the four tails
of the squares, whose *faces*, the cycles of the product, are the loops. The genus g of a
connected hypermap is given by the numbers of cycles (Cori and Hetyei, formula (1.1), p. 4);
here it reads

    loops = 2 − 2g − p + 3s

for s squares that join all the p cosets. So such a set is one loop exactly when
3s = p − 1 + 2g: a tree of squares (g = 0), or two squares more for every three handles,
and g ≡ 1 modulo 3 when p ≡ 2 modulo 3. It also says what one square does to a coset left
alone beside a tree over the p − 1 others: with s = (p + 1)/3 squares there is one loop on a
torus or three on a sphere. With other directions the surface has no consistent
direction, so it is not a sphere, and three loops do not occur, as measured.

*What the literature on such maps gives.* A hypermap with one face is called unicellular, and
a hypertree when its genus is 0; every hypermap has spanning unicellular ones of its own genus,
reached by taking its faces together two by two (Cori and Hetyei, Lemma 3.8 and Proposition
3.9, p. 13). But *spanning* there lets each
hyperedge be cut into smaller ones (pp. 4–5), and a square cut in part is not an exchange of
edges of our graph: a square is taken whole or left. One-face maps of any genus are the plane
trees with their vertices glued in groups of odd size (Chapuy, Féray and Fusy, Theorem 5,
p. 7); the vertices here are the cosets, which cannot be glued. For ribbon graphs, where every
edge touches two discs, the spanning subgraphs with one boundary circle are the feasible sets
of a delta-matroid, with twisted edges allowed (Chun, Moffatt, Noble and Rueckriemen,
Theorem 4.4, p. 15, and the exchange axiom, p. 4): of two such sets, one can be moved towards
the other one or two edges at a time. `scripts/fair_pq_maps.py exchange` asks the same of
squares for p = 11, q = 5, r = 3: there are 4,180 sets of 4 squares that fit and give one
loop, and for 3,000 pairs of them the rule fails 17,584 of the 22,320 times it is asked. So
none of the three gives a way to choose squares; what they give is the count.

*Joins that keep the colours (the joins on paper; the test by script).* Call a piece
*coloured* when its loop passes the edges of c of each coset one way and the colours change
along each side of each of its squares. A join "four" of coloured pieces is coloured, after
turning some of them round. So is a join "two" when c₀ and c₂ have the same colour in their
piece and c₁ and c₃ the same colour in theirs: by "Joins that need no count" it is one loop,
the two loops pass their edges in the same direction, and after turning one of them round the
four directions go in turn. So, unlike a mixed piece, a coloured piece can be joined again and
again, and each join asks only which pieces the four cosets lie in and their colours: a forest
of parents with one bit each, no loop followed. This is the form of the proof for Kneser graphs
("Parents given by an order"): pieces, joins that share nothing, and then only that the pieces
be linked, by any choice of joins that links them. `scripts/fair_pq_maps.py colours` builds
loops with these two joins alone (the count at the end is the number of pieces in every run).
Taking first a join "four" for every coset still alone, the one that makes the smallest piece,
leaves no coset alone (36 runs, q = 5, 7, 17, p from 400 to 1500). But the joins then stop at 3
to 22 loops and never at one: a join "two" of this kind is almost never there by chance (13 in
the 36 runs), because two cosets of one piece that are opposite corners of a square must be
joined in the piece by a path of squares that goes round that square. Such *seats* can be laid
on purpose. For q = 5 take the square of level 0 at b + r² and the squares of level 2 at b,
b + 1 + r, b + 1 + r² and b + r + r²: a tree of 5 squares on 16 cosets, whose shifts by 2 in
each of the directions 1, r, r², r³ are disjoint and cover the crystal, and the square of
level 0 at b + 2r² is a join "two" of the piece of b and the piece of b + 2r². Laid in
columns as far as they fit (they cover 0.48 to 0.82 of the cosets for p from 400 to 1500),
they give 139 joins "two" in 14 runs, and the joins still stop at 4 to 15 loops. Columns of
such pieces are not trees, so the argument above against a repeating tree does not rule them
out; what is missing is the same as before: joins between the columns that can be followed,
and what to lay where the fold by K cuts the pattern.

*Where the bound is tight.* The share a/(a + m) is 1/2 or more when S has one class on the line
(m = 1), so the bound 2/(q + 1) only binds when S has many classes there. For m = 1 the runs
construction below has 2p − 1 − 2|R| ≤ (5p − 1)/2 ≤ (pq − 1)/2 edges of n for every q ≥ 5 and
every R, so connectivity alone is enough: |R| = 2 already works for every tested case
(p = 11..71, q = 5, 7; 68/1848 parity-valid triples for p = 31, r = 2), though simple fixed
choices (R = {0, r} with h₁ = −r and h₂ = 1 − r⁻¹ or r + 1 + r⁻¹, or R = {0, 2}) all fail on
q = 5, p < 100, and putting both ends of one removed edge in U₁ and both ends of the other in U₂
(U₁ = {0, 1}, U₂ = {x, x + 1}) fails at (41, 10) and (41, 37).

With two or more classes cʲ in S, a coset can be walked whole between any two of its levels (a
connected Cayley graph of an abelian group that has degree at least 3 and is not bipartite is
Hamilton-connected: the theorem of Chen and Quimpo, as stated in B. Alspach, T. D. Parsons, *On
Hamiltonian cycles in metacirculant graphs*, Ann. Discrete Math. 15 (1982) 1–7, Theorem 2, p. 3),
so the paths through the line first then only need consecutive steps ±rᵏ of different exponents,
instead of exponents that differ by 1. When the line is full (m = (q − 1)/2, so each coset is
K_q), the line classes balance themselves with no extra work: for every odd q ≥ 3 and every
i ≠ j in ℤ/q, the uniform average over all (q − 2)! Hamiltonian paths from i to j in K_q uses
exact count 2 of every class cˢ (1 ≤ s ≤ (q − 1)/2). Indeed, in a uniformly random path from i
to j, edge {i, j} has probability 0, each other edge incident to {i, j} has probability
1/(q − 2), and each edge inside the remaining q − 2 vertices has probability 2/(q − 2); class
±(j − i) has {i, j}, 2 other edges meeting {i, j} and q − 3 internal edges (sum 2), and every
other class has 4 edges meeting {i, j} and q − 4 internal edges (sum 2). In Lean:
`Paths/OrderingAverage.lean`, `sum_hamiltonian_walks_class` (every odd q ≥ 3), with Mathlib's
Hamiltonian walks of the complete graph. Thus the full-line case
reduces to finding an ordering of ℤ/p with steps ±rⁱ and no two consecutive steps on the same
axis. Pairing into ±1 dominoes and alternating with a single fixed axis ±rᵏ is still not enough:
it fails at (p, r) = (41, 10) for q = 5 and (71, 20) for q = 7. With all axes ±r¹..±r^{q−1}
available, starting from the dominoes {1, 2}, …, {p − 2, p − 1}, hole h = 1 and the pure
r-matching, purely component-decreasing moves (slide the hole to a neighbour of a different
component, or flip a parallel square of two matching edges) finish with zero backtracking up to
p < 2000 (every r for p < 250, first r otherwise) in 256/256 cases once any power rᵏ is allowed
as the initial matching axis: q = 5 stalls with init = r only at (401, 39) (7 components left:
sizes 4, 4, 4, 4, 4, 8, 373, trapped by small 4-cycles with zero bridging 4-cycles even
non-parallel) and (1021, 589) (3 components left), and both finish immediately from r², r³ or
r⁴; q = 7 (85/85) and q = 11 (62/62) finish from init = r in every case tested
([`scripts/fair_pq_full_line.py`](../../scripts/fair_pq_full_line.py)). Neither regime is proved
for q ≥ 5.

*The whole line, through the orbits of multiplication by r (on paper; the tours by script).*
Multiplying on the left by c is a symmetry of every Cayley graph of G, and its orbits are named
by x = a r⁻ᵏ in ℤ/p for the element (a, k). On these names n is x ↦ x + 1 and cʲ is
x ↦ r⁻ʲx. So when S holds every power of c, the graph of the names is the cycle x ~ x + 1 of ℤ/p
in which every **orbit** {x, rx, r²x, …} of multiplication by r is made complete (0 is an orbit
by itself). Call an **orbit tour** a Hamiltonian cycle of it that goes through each orbit in one
visit: from 0 to 1, then through each orbit from an entry to another of its elements, the next
entry being that element ± 1, and back to 0 from −1. It has (p − 1)/q + 1 steps ± 1. Going from
rⁱg to rʲg inside an orbit moves the level by i − j whatever the way taken, so a tour has a
total level shift, and when that is not 0 modulo q the tour repeated q times is a Hamiltonian
cycle of Cay(G; n, c, …, c^(q−1)) with p − 1 + q edges of n: each round is the one before
multiplied on the left by the same power of c, which runs through ⟨c⟩ (the Factor Group Lemma
for a subgroup that need not be normal; Sources). An orbit tour depends on p and q only.

> If ℤ/p has an orbit tour with a nonzero level shift, every generating set of G whose
> generators outside N are all the classes of one line has a fair traversal.

*Proof.* Let S have M classes in N and the (q − 1)/2 classes of the line, k = M + (q − 1)/2.
Scaling a by a unit of ℤ/p is an automorphism of G that fixes c, so the tour serves every class
of N. Inside an orbit the tour may take any Hamiltonian path of K_q from the entry to the exit;
averaged over them all, each class of the line is used twice in each orbit (the lemma of the
paragraph before). So this family of cycles, averaged over the classes of N, uses each class of
the line 2(p − 1) times and the classes of N (p − 1 + q)/M times each. The paths through N
first (step 5) use each class of the line twice and the classes of N q(p − 1)/M times each. A
cycle counts as its pq paths. A class of the line needs (pq − 1)/k, which lies between 2 and
2(p − 1)(pq − 1)/(pq): the first because k ≤ (pq − 1)/2, the second because
k ≥ (q + 1)/2 ≥ pq/(2(p − 1)) (as q ≤ p − 1). So a mixture of the two families gives every class
of the line its share, and the classes of N, equal among themselves, then have theirs. ∎

[`scripts/fair_pq_orbits.cpp`](../../scripts/fair_pq_orbits.cpp) finds such a tour for every
prime p < 20000 with q = 5, 7, 11, 13, 17, 19, 23 (1,713 pairs), by extending a path of orbits
and rotating it when stuck, in at most 38,269 steps; each tour is lifted and followed element by
element in the group. So this form is far easier to meet than the others of this section, and
it is the plain question whether a graph has a Hamiltonian cycle: the orbits as vertices, two
of them joined when x and x + 1 lie in them, the two edges at an orbit ending at different
elements. That it always has one is not proved. With fewer classes on the line an orbit is a
circulant graph on q vertices instead of K_q, still with a Hamiltonian path between any two
of its vertices when there are two classes or more (Chen and Quimpo, as above), so the same
tour gives a Hamiltonian cycle; that the classes of the line can then be used equally is not
worked out.

*One class on the line, in the same way.* With n and c alone the graph of the names is x ~ x + 1
and x ~ rx on ℤ/p, the orbits being cycles of length q (where x + 1 = rx it has two edges from
x to x + 1). Call a **pair tour** a Hamiltonian cycle of it with at most (p − 1)/2 steps ± 1 and
a level shift that is not 0 modulo q (x ↦ rx moves the level by −1, x ↦ x/r by +1); an orbit
may be visited several times. Repeated q times it is a Hamiltonian cycle of Cay(G; n, c) with at
most q(p − 1)/2 edges of n.

> If ℤ/p has a pair tour for every r of order q, every generating set of G with one class
> outside N has a fair traversal. With the orbit tour as well, every generating set of G has
> one when q = 5: a line then has two classes, so the two statements leave no other case.

*Proof.* Let S have M classes in N and the class of c, k = M + 1 ≥ 2 (another class of the line
is the class of c for another r). The tour, averaged over the classes of N as before, has s ≤
(p − 1)/2 steps ± 1, so as pq paths it uses the class of c (p − s)(pq − 1)/p ≥ (pq − 1)/2 ≥
(pq − 1)/k times. The paths through N first use it q − 1 ≤ (pq − 1)/k times, because
k ≤ (p + 1)/2. A mixture gives it (pq − 1)/k, and the classes of N share the rest equally. ∎

`fair_pq_orbits pair` finds a pair tour for every prime p < 5000 and every r of order
q = 5, 7, 11, 13, 17, 19, 23 (2,307 pairs (p, r), r and 1/r giving the same graph), each lifted
and followed element by element. For p = 11, q = 5, r = 3 the tour needs one of the two double
edges. The tours with a single visit to each orbit, which would stay within the bound
2(pq − 1)/(q + 1), do not always exist here (none for p = 11, q = 5), which is why the half
share is the right target for one class. Neither kind of tour is proved to exist for every p.

*With the whole line, one cycle is not needed (on paper; the webs by script).* Give each edge
a ~ a + rᵏ of Cay(ℤ/p; ±1, ±r, …, ±r^(q−1)) its **axis** k; it stands for the edge of n between
(a, k) and (a + rᵏ, k). Call a **web** a set X of these edges that is connected, reaches every
residue, and has at each residue an even number of edges, no two of them on one axis.

> If S holds every power of c, a web with ν edges gives a Hamiltonian cycle of Cay(G; S) with ν
> edges of n.

*Proof.* A connected graph with even degrees has a closed walk through each edge once (Euler).
Each time the walk passes a residue a it comes in on an axis k and leaves on another axis k′,
since X has at most one edge of each axis there: go from (a, k) to (a, k′) inside the coset
{(a, j)}, which is complete, and on the first pass through a take on the way the levels j that
carry no edge of X at a. Each (a, j) is met once: with the edge of X of axis j at a when there
is one, on the first pass otherwise. ∎

An ordering with consecutive steps on different axes (the paragraph on where the bound is
tight) is a web with two edges at every residue, in one cycle. What the lemma adds is that
pieces need not be merged into one cycle by exchanges: further edges can tie them together, and
a coset is then passed twice. The bound leaves room for it: a cycle with ν edges of n serves
every S that holds the whole line when ν ≤ 2pq/(q + 1), provided the classes of the line are
used equally, and 2pq/(q + 1) ≥ 5p/3. This is the computation in the proof for orbit tours with
ν in place of p − 1 + q: let S have M ≥ 1 classes in N and the (q − 1)/2 classes of the line,
k = M + (q − 1)/2. The cycle has pq − ν edges of the line, so as its pq paths it uses each class
of the line (pq − ν)(pq − 1)/(pq (q − 1)/2) times on average, and the paths through N first
(step 5) use it twice. A class needs (pq − 1)/k, which is at least 2 because k ≤ (pq − 1)/2, and
at most the first value as soon as k ≥ pq(q − 1)/(2(pq − ν)); since k ≥ (q + 1)/2, this holds
when (q + 1)(pq − ν) ≥ pq(q − 1), that is ν ≤ 2pq/(q + 1). So a mixture of the two families
gives each class of the line its share, and the classes of N, served equally by scaling ℤ/p by
its units, then have theirs.

A web is easy to build. Take every second edge of axis 0 starting after a residue u, every
second edge of axis 1 starting after v = u ± rᵏ with k ≥ 2, and the edge u ~ v: each residue
has two edges, on different axes, and the pieces are cycles. A square x, x + rᵃ, x + rᵃ + rᵇ,
x + rᵇ on two further axes, set on four residues that no square has used and away from u and v,
ties together the pieces it meets and keeps the conditions; every residue then has two edges or
four. [`scripts/fair_pq_web.py`](../../scripts/fair_pq_web.py)
`web` adds such squares one by one in a random order, first those that meet three pieces or
more, and ends with one piece at the first try for every prime p < 20000 with q = 5 and
p < 5000 with q = 7, 11, 13, 17, 19, 23 (901 pairs), with at most 1.4 p edges of n; each web is
lifted and the cycle followed element by element. That the squares never run out is not proved.

Two things keep this from being a statement about fair traversals. The first is the existence
of a web inside the bound for every p. The second — the equal use of the classes of the line —
is **now proved exactly** for every web with degrees in {2, 4} inside the fairness bound
ν ≤ 2pq/(q + 1):

> **Equal class use for webs.** Let q ≥ 5 be an odd prime, and let X be a web on ℤ/p with n₁
> vertices of degree 2 (v = 1) and n₂ of degree 4 (v = 2), so ν = p + n₂. If ν ≤ 2pq/(q + 1),
> the coset paths of its lifted Hamiltonian cycle can be averaged so that every class of the
> line is used equally often.

*Proof.* In a coset passed v times, sharing the levels that are not ends of a pass among the
passes in every possible way uses class {cˢ, c⁻ˢ} on average
((v − 1) g_s + 2q − 4v)/(q − v − 1) times, g_s being the number of passes that join two levels
differing by ±s. (An edge between the two ends of a pass has probability (v − 1)/(q − v − 1),
an edge from an end to a level that is no end 1/(q − v − 1), an edge between two such levels
2/(q − v − 1), and a class has two edges at each level; `fair_pq_web.py classes` checks the value
by enumeration; for v = 1 and v = 2 the average is in Lean, `sum_through` and `sum_throughTwice`
of `Paths/OrderingAverage.lean`.) For v = 1 this is 2 for every class; for v = 2 it is (g_s + 2q − 8)/(q − 3),
with ∑ g_s = 2 (total q − 2 edges).

In a coset passed once with endpoints 0 and d ≠ 0 in ℤ/q, for every class s ∈ {1, …, m}
(m = (q − 1)/2) there is a Hamiltonian path P_s of K_q from 0 to d: if s = ±d, walk the rest of
the cˢ-cycle (q − 1 edges of cˢ, none of any other class); otherwise relabel the cˢ-cycle so
that 0 is 0 and d is k ∈ {2, …, q − 2}, and walk 0, 1, …, k − 1, q − 1, q − 2, …, k (q − 2
edges of cˢ and 1 edge of class ±d). Hence any nonnegative vector y with ∑ y_s = q − 1 and
y_d ≥ 1 is achieved by the convex combination t_s = (y_s − δ_{s, ±d})/(q − 2) of the paths P_s.

Let T = n₁(q − 1) + n₂(q − 2) be the total number of line edges, and put
Y_s = T/m − ∑_{v=2} (g_s + 2q − 8)/(q − 3). Because ∑_{v=2} g_s ≤ 2n₂ and m = (q − 1)/2,
Y_s ≥ 2n₁ + 2n₂(q − 2)/(q − 1) − n₂(2 + 2q − 8)/(q − 3) = 2n₁ − 2n₂/(q − 1).
The bound ν = p + n₂ ≤ 2pq/(q + 1) is equivalent to n₁ ≥ 2n₂/(q − 1), so Y_s ≥ n₁ for every s.
Setting y_s = Y_s/n₁ ≥ 1 in every coset passed once (regardless of its endpoint difference d)
gives every class of the line the exact total T/m. `fair_pq_web.py balance` checks the paths P_s
and the tight boundary n₁(q − 1) = 2n₂ for q = 5, 7, 11, 13. ∎

In Lean (`Paths/LinePasses.lean`): the paths P_s (`exists_path_heavy`), their combination
(`heavy_convex`), the two forms of the bound (`web_bound_iff`), Y_s ≥ n₁ (`web_share`), and the
statement for all the cosets together (`exists_passes`), in its dual form: whatever weight the
classes have, some choice of the passes weighs at least what equal use would.
`Paths/FairWeb.lean` has the rest of the way from a web to a fair traversal: webs with two or four
edges at each residue (`IsWeb`), their Euler circuit (`IsWeb.exists_tour`), its lift to Hamiltonian
paths of the group (`IsPQ.exists_path_web`), and the mixture with the paths through N:

> **Theorem** (`fair_order_pq_of_web`). Let 3 < q < p be primes and G non-abelian of order pq. If
> for every t ≠ 1 with t^q = 1 there is a web on ℤ/p with at most 2pq/(q + 1) edges, then every
> generating set of G whose generators outside N are all the classes of one line has a fair
> traversal.

The existence of the webs is a hypothesis there. The polygon webs below give them under conditions
that Lean can check for a given p (`Paths/FairPolygons.lean`), and Lean also has that the
conditions can be met for every p from some P(q) on (`Paths/FairPolygonsExistence.lean`), without
a value for P(q).

So for the whole line, **only the first obstacle remains**: proving that for every odd primes
p, q (q ≥ 5, q ∣ p − 1) and r of order q, ℤ/p has a web with degrees in {2, 4} and at most
2pq/(q + 1) edges (equivalently, n₂ ≤ (q − 1)/(q + 1) p).

*Counting 4-cycles in the two-axis starting graph (on paper and by script).* Write M₀ for every
second edge of axis 0 and M₁ for every second edge of the axis of s = rᵏ ∈ {1, …, p − 1}, both
started after 0, and F₀ = M₀ ∪ M₁: the starting graph of the construction above with u = v = 0
and without the edge u ~ v, so 0 is a piece by itself and the other pieces are cycles. In F₀ a
4-cycle {x, x + 1, x + s, x + 1 + s} forces both x and
(x + s) mod p to be odd: if s is even then x ∈ [1, p − s − 1], and if s is odd then
x ∈ [p − s + 1, p − 1]. The same holds symmetrically for s⁻¹ mod p, giving the tight bound
c₄ ≤ min(f(s), f(s⁻¹))/2 where f(a) = p − a if a is even and f(a) = a if a is odd (tight at
(11, 3): 1 = 1; (101, 84): 8 = 8; (151, 8): 9 = 9). Choosing the best k ∈ {1, …, (q − 1)/2}
keeps the cycle count c of M₀ ∪ M₁ well below p/6: for q = 5 and 41 < p < 5000, all 161 primes
have min_k c/p ≤ 0.1317 (only p = 11 and p = 41 exceed 1/6); for q = 7 and p < 3000, all 70
primes have min_k c/p ≤ 0.1127 (`fair_pq_web.py four_cycles`). Moreover, tying the cycles of F₀
together does not require disjoint squares: any collection of vertex-disjoint cycles on the
spare axes {r², …, r^{q−1}} (distinct axes at each vertex) of total length ≤ (q − 1)/(q + 1) p
that connects all components of F₀ produces a degree-{2, 4} web within the bound.

*A single explicit staircase cycle (on paper and by script).* Given F₀ (axes 0 and s = rᵏ,
hole at 0) and three spare axes (a, b, d) (signed permutations of three of ±rʲ, j ≠ 0, k),
define the staircase cycle K(k) anchored at 0: walk k pairs (+a, +b) from 0 to k(a + b), step
+d, walk k pairs (−b, −a) back to d, and close by −d to 0. When its 4k + 2 vertices are
distinct, every vertex has two edges on distinct spare axes, 0 has degree 2 in F₀ ∪ K(k), the
other 4k + 1 vertices of K(k) have degree 4 (all four axes distinct), and every vertex outside
K(k) has degree 2. Moreover, K(k) is simple exactly when the four arithmetic progressions
{iw : 0 ≤ i ≤ k}, {a + iw : 0 ≤ i < k}, {d + iw : 0 ≤ i ≤ k}, {a + d + iw : 0 ≤ i < k}
(w = a + b) are pairwise disjoint in ℤ/p. With 4k + 1 ≤ (q − 1)/(q + 1) p, any connected
F₀ ∪ K(k) is a valid web inside the exact fairness bound, with no search over squares or trees.
`fair_pq_web.py staircase` finds such a cycle for every prime p < 1000 tested: 40/40 for q = 5,
28/28 for q = 7 and 17/17 for q = 11 (85/85 total). Beyond p = 1000, the exact disjointness
bound on the four intervals gives 70/70 for q = 7 (p < 3000) and 26/26 for q = 11 (p < 2000),
but for q = 5 (p < 5000) it hits 144/163, with the first failure at p = 1601 (r = 42, missing
3 of 45 components; p = 1721 misses 7 of 93; p = 1901 misses 4 of 31). That matches a simple
density obstruction: a single cycle covering 2/3 of ℤ/p leaves 1/3 uncovered, so each size-4
component escapes with probability roughly (1/3)⁴ = 1/81, and when F₀ has Θ(p) small cycles
a generic staircase is expected to miss Θ(p) of them unless it is aligned with F₀.

`fair_pq_staircase.cpp` counts the staircases up to p = 20000, over every ordered choice of
three other axes and every choice of signs (for given axes the residues of K(k) are among
those of K(k + 1), so it compares the least k that meets every piece of F₀ with the largest k
that keeps the residues different). For q = 5 there is no staircase for 109 of the 563
primes, about one in five above 1000. For q = 7 there is none for p = 5419 and p = 18229,
among 377 primes. For q = 11 and q = 13 there is one for every prime (224 and 187), and the
least 4k + 1 grows from under 0.1 p below 1000 to about 0.2 p above 10000. So one staircase
anchored at 0 is not a construction for every p.

Patching each component missed by K(k) with a single vertex-disjoint square on the spare axes
(meeting a free vertex of a component already hit by K(k)) removes that obstruction: for q = 5
and every prime p < 5000, this hybrid F₀ ∪ K(k) ∪ {patch squares} finishes in 163/163 cases
with n₂ at most 0.85 of the bound (q − 1)/(q + 1) p (`fair_pq_web.py hybrid`). That it always
has enough disjoint patch squares for every p is not proved.

*A tree in place of pieces to tie (on paper; the search by script).* The pieces of F₀ sit where
r puts them. A web can instead be connected from the start: take every second edge of axis 0
after 0 and, on the other axes, a connected graph Z on ℤ/p in which 0 has two edges and every
other residue one or three, the edges at a residue on different axes. Every residue then has
two or four edges, on different axes, so this is a web, and n₂ is the number of residues with
three edges in Z. When Z is a tree, n₂ = (p − 3)/2 and the web has 3(p − 1)/2 edges, which is
at most 2pq/(q + 1). So, by the lemma and the equal class use above:

> If Cay(ℤ/p; ±r, …, ±r^(q−1)) has a spanning tree in which 0 has two edges and every other
> residue one or three, the edges at a residue on different axes, then every generating set of
> G whose generators outside N are all the classes of one line has a fair traversal (q ≥ 5).

`fair_pq_web.py tree` grows such a tree by giving a leaf two new neighbours. When no leaf can
grow it joins two residues not yet reached by a path through leaves, each leaf of the path
then having three edges (Z is no longer a tree; the web stayed inside the bound in every case
found), and failing that it takes two sibling leaves off and goes on. For q = 7, 11, 13, 17,
19, 23 it ends for every prime p < 5000 (338 pairs: a tree in 31 of them, at most 63 edges
between leaves in the others), each web lifted and the cycle followed element by element. For
q = 5 it ends for 89 of the 103 primes p < 3000 and stops with residues not reached for the
other 14, within 60 p steps.

`fair_pq_tree.cpp` keeps Z a tree. It grows first where a residue not yet reached has the
fewest neighbours not yet reached, and when no leaf can grow it cuts off the branch below a
residue of the tree next to a residue not reached, or below one of the three residues above
it, and grows that branch again. It ends with a tree for every prime p < 5000 with q = 7, 11,
13, 17, 19, 23 (338 pairs) and for every prime p < 3500 with q = 5 (120 primes, the 14 above
among them), each tree checked from its definition and its cycle followed element by element.
So the hypothesis of the statement holds in these cases. For q = 5 this form is still tighter
than the squares: the tree has four axes, a residue with three edges takes three of them, and
the number of branches cut grows fast with p (at most 19,888 for p < 1500, 760,697 for
p < 3000, 1,850,519 for p = 3001), where the squares need no second try. Two repairs that
change less of the tree did not end: taking off two sibling leaves next to a residue not
reached, and moving a leaf from one parent to another along a chain. The tree is not proved
to exist for any q.

*Polygons along a progression: a web for every large p, and for every p when q = 5 (on paper;
the primes below the proof by script).* Since 1 + r + … + r^(q−1) = 0, the walk x, x + 1,
x + 1 + r, … closes after q steps, one on each axis: call it a **polygon**. (In G: apply n and
c in turn; nc has order q.) In the coordinate z = (r − 1)x + 1 the corners of a polygon are
y + rᵐ, m = 0, …, q − 1, for some y, and the two edges at the corner y + rᵐ have the axes
m − 1 and m. An edge of axis m is on one polygon only, so two polygons share no edge.

Fix t ≠ 0 and L, and take the L polygons y = i/t, 0 ≤ i < L. In the coordinate tz, polygon i
has its corner m at i + trᵐ: the corners of rank m fill the interval of length L that starts
at trᵐ. Let g₀, …, g_(q−1) be the **gaps** between the q starts trᵐ, in their order around ℤ/p.

> **Polygon webs.** These L polygons form a web with two or four edges at each residue, and
> qL edges in all, when
> (a) L is at least every gap, and at most every sum of two gaps in a row;
> (b) no two starts in a row are trᵐ and tr^(m+1);
> (c) two of the gaps, a ≠ b with d = gcd(a, b), have a + b − d ≤ L, and g + d ≤ L for every
> gap g.
> With L ≤ 2p/(q + 1) the web is inside the bound.

*Proof.* By (a) every residue is in the interval of one start, or of two starts in a row and
no third: it is on one polygon or on two. By (b) the two corners m, m′ are then not
neighbours, so the axes m − 1, m, m′ − 1, m′ are four different ones. Polygons i and i′ share a
residue exactly when i′ − i is a gap, up to sign. So it remains to see that {0, …, L − 1} is
connected by the steps g₀, …, g_(q−1). First the steps a and b alone, inside one class modulo
d: divided by d they are coprime steps a′, b′ on at least a′ + b′ − 1 consecutive integers.
Adding a′ modulo a′ + b′ runs through all residues in one round; left without the residue
a′ + b′ − 1, it is a path through 0, …, a′ + b′ − 2 by steps +a′ and −b′, and any further
integer i is tied to i − a′. So each class modulo d is connected. Now let g be any gap and
j < d: then j + g ≤ L − 1, so the class of j is tied to the class of j + g, and the classes
modulo d merge into the classes modulo gcd(d, g). After all the gaps the modulus divides every
gap, so it divides their sum p, and it is smaller than p: it is 1. ∎

*In Lean* (`Paths/FairPolygons.lean`): this lemma (`isWeb_polygonWeb`, and `ncard_edgeSet` for the
qL edges) for any s ≠ 1 with s^q = 1 in the place of r, q an odd prime. The conditions are
`PolygonChoice p q s τ L` (τ is t here), which the kernel can test. The same web serves every
t ≠ 1 with t^q = 1 (`IsWeb.of_pow_eq_one`), so one choice of s, τ, L ≤ 2p/(q + 1) gives the fair
traversal for the group (`fair_order_pq_of_polygons`). For p = 601, q = 5, the least prime with
such a choice for q = 5 (s = 314, τ = 22, L = 194), this settles the whole line for the order 3005
(`fair_order_3005`). The proof there differs in three places, none of them a gap in the one above:
- the conditions are said without sorting the starts: at most one other start comes less than L
  after a given one (the second half of (a)), and its rank is then not a neighbour (b). The first
  half of (a) follows from (c), and a ≠ b is not needed;
- both steps of the connection are the periodicity lemma of Fine and Wilf (*Uniqueness theorems
  for periodic functions*, Proc. Amer. Math. Soc. 16 (1965), 109–114; `List.HasPeriod.gcd` in
  Mathlib): the piece that holds polygon i is a function of i with every gap as a period, and
  a + b − d ≤ L, then g + d ≤ L, are the lengths the lemma asks for;
- that a common divisor of the gaps divides p is proved by walking from start to start
  (`dvd_of_dvd_startGap`).

> **Existence.** For every prime q ≥ 5 there is P(q) such that t and L with (a), (b), (c) and
> L ≤ 2p/(q + 1) exist for every prime p ≡ 1 (mod q) with p ≥ P(q). One can take P(5) = 10⁸.

*Proof.* Let Λ be the set of x in ℤ^q with ∑ xₘ = 0 and xₘ ≡ rᵐx₀ (mod p) for every m: the
residues of trᵐ, lifted so that their sum is 0. In the lattice of all integer vectors of sum 0,
of determinant √q, it has index p^(q−2) (x₀, …, x_(q−2) are free, and the congruence for the
last coordinate follows from the others because the powers of r add up to 0), so its
determinant is √q · p^(q−2), in dimension q − 1. Shifting the coordinates cyclically maps Λ to
itself, and on the vectors of sum 0 with rational coordinates this shift is the multiplication
by a q-th root of unity in the field ℚ(ζ_q): the q − 1 first shifts of a shortest vector v ≠ 0
of Λ are independent, and as long as v. By Minkowski's theorem on convex bodies (in Mathlib,
`MeasureTheory/Group/GeometryOfNumbers.lean`), |v| ≤ 2(√q · p^(q−2)/V)^(1/(q−1)), V the volume
of the unit ball of dimension q − 1. And with q − 1 independent vectors of Λ of length at most
ℓ, every vector of sum 0 is within ρ = (√(q−1)/2)ℓ of Λ: subtract multiples of them one after
the other, the last first, so that each coordinate along their Gram–Schmidt directions is at
most 1/2 in absolute value. Hence ρ ≤ C(q) · p^(1 − 1/(q−1)), and for q = 5, where V = π²/2,
ρ ≤ 1.641 p^(3/4).

Now choose where the starts should be: corner 2i mod q at rank i around ℤ/p, so that two
starts in a row differ by 2 in m, which gives (b) since q ≥ 5; and the gaps, in this order,
αp, Bp, βp, Bp, …, Bp with α < β and α + β + (q − 2)B = 1. Move these targets by a common
amount so that their sum is 0 as a vector, and take the point of Λ nearest to it: it is the
vector of residues of trᵐ for some t, each within ρ of its target. So each gap, and each sum of
two gaps in a row, is within √2 ρ of its target, as long as the starts keep their order, which
they do when α exceeds √2 ρ/p (the last two lines below give it: α ≥ 2/(q + 1) − B + √2 e and
B < 2/(q + 1)); and the sum a + b and the difference b − a of the two special gaps are within
2ρ of (α + β)p and (β − α)p. Here t is not 0 modulo p: every coordinate, so every gap, would
then be a multiple of p, while each gap lies strictly between 0 and p. Take L the integer part of 2p/(q + 1). With e = ρ/p, the
conditions hold as soon as

- β − α > 2e (then a ≠ b, and d ≤ b − a ≤ (β − α + 2e)p),
- α + β + 2e < 2/(q + 1) (then a + b − d ≤ L),
- B + √2 e + β − α + 2e < 2/(q + 1) (then g + d ≤ L for every gap, B being the largest target),
- α + B − √2 e ≥ 2/(q + 1) (then L is at most every sum of two gaps in a row, the smallest
  target for such a sum being α + B: the two special gaps are not next to each other).

At e = 0 and α = β = 1/(q + 1), where B = (q − 1)/((q + 1)(q − 2)), the last two lines read
B < 2/(q + 1) and B > 1/(q + 1), and both hold strictly for q > 3. The first two then hold
after making α and β a little smaller and a little apart, and all four survive a small e,
that is a large p. For q = 5 take α = 0.13, β = 0.17, B = 0.7/3: for p ≥ 10⁸, e ≤ 0.01641,
and the four lines read 0.04 > 0.0329, 0.3329 < 0.3333, 0.3294 < 0.3333 and
0.3401 ≥ 0.3333. ∎

*In Lean* (`Paths/FairPolygonsExistence.lean`): the first sentence of this statement, for every
prime q ≥ 5 (`exists_polygonChoice_of_large`: some P, and for every prime p ≥ P and every s ≠ 1
with s^q = 1, a τ and an L with `PolygonChoice p q s τ L` and L (q + 1) ≤ 2p), and with it the
fair traversal for the whole line from P on (`fair_order_pq_full_line_of_large`). The proof there
is cruder than the one above and gives no value of P: Minkowski's theorem (Mathlib,
`MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure`) is applied to a box
in place of a ball, in the lattice of the first q − 1 coordinates, of covolume p^(q−2); the q − 1
shifts of the short vector are independent because the q-th cyclotomic polynomial is irreducible
over ℚ (`Polynomial.cyclotomic.irreducible_rat`); and a target is reached by rounding its
coordinates in that basis, in place of the Gram–Schmidt directions. The distance to the lattice
is then still at most a constant times p^(1 − 1/(q−1)), with a larger constant, which is all the
statement needs. The value P(5) = 10⁸ is on paper only.

With the lemma on webs and the equal class use above, this gives:

> **Theorem (on paper).** Let q ≥ 5 be prime. For every prime p ≡ 1 (mod q) with p ≥ P(q),
> every generating set of G whose generators outside N are all the classes of one line has a
> fair traversal. For q = 5 this holds for every p (with the computation below).

For q = 5 and p < 10⁸ it is a computation.
[`scripts/fair_pq_polygons.cpp`](../../scripts/fair_pq_polygons.cpp) looks, for each prime, for
t, L and the conditions (a), (b), (c), for the polygons of r and of its powers (those of rʲ are
those of ncʲ). For q = 5 it finds them for 7,830,610 of the 7,830,658 primes p < 6 · 10⁸, the
48 without being at most 1931, and the webs by squares above, which have two or four edges at
each residue, cover every p < 20000. For p < 100000 each web is also built and checked from the
definition (2,339 webs), and its cycle followed element by element. For q = 7 it finds them for
every prime with 84407 < p < 10⁷ (258 primes without, at most 84407; 2,724 webs below 200000
built and checked), but there the proof starts near 10¹⁵, far above what was run, and for
larger q farther still: between the computed range and P(q) nothing is proved. Lean has the step
from the conditions to a fair traversal (`fair_order_pq_of_polygons`), the case p = 601 and the
existence from some P(q) on; it has neither a value for P(q) nor the computation for q = 5, so
"every p for q = 5" rests on the value 10⁸ proved above and on the program's run. A second
reading of the paper proof, with the runs done again and the webs rebuilt by separate code, found
no gap.

*Orbit tours with every step +1 (by script).* The orbit tours above take steps ±1 between
orbits. With steps +1 only they do not always exist: `fair_pq_web.py forward` counts none for
p = 11, q = 5, then 14, 4, 6, 18, 918 for p = 31, 41, 61, 71, 101 (q = 5), 12, 16, 1168 for
p = 29, 43, 71 (q = 7), 6, 1036, 4026 for p = 23, 67, 89 (q = 11) and 14, 904 for p = 53, 79
(q = 13). Every count is even, so a count modulo 2 gives nothing, and no argument was found
that gives such a tour for every large p.

*Squares that do not meet four different cycles.* Exchanging the edges of a square whose four
c-edges lie on fewer than four cycles of the current 2-factor can join or split cycles,
depending on the order in which those edges come along a cycle; with two of them on one cycle
and the others on two more, the result is one cycle or two. So a proof by joining cycles has
to control that order, or use only squares that meet four cycles.
A more rigid variant fails outright: choosing, for whole cosets of ⟨cn⁻¹⟩, the
edge n in place of c (each vertex has one outgoing edge) is too coarse for q = 5, already at
p = 41.

*One level cycle cut into runs (by script; not proved, not in Lean).* The same target from the
other side: start with many edges of n and take them out. Keep the whole cycle of level 0, and
in every coset the path through levels 1, 2, …, q − 1. Take a set R of edges of the level-0
cycle out, no two with a common end, and split the cosets at their ends in two sets U₁ and U₂:
a coset of U₁ gets its c-edge between levels 0 and 1, a coset of U₂ the one between levels
q − 1 and 0. At level 1 the cosets outside U₁, but one (a *hole*), are paired by steps ±r, and
at level q − 1 those outside U₂, but one, by steps ±1/r: following the cycle of the step r from
the hole, the cosets of U₁ must cut it into pieces of even size, which are then paired two by
two in one way only, and the same for 1/r. Every vertex has two edges except one at each hole,
so the edges form one path and some cycles, with 2p − 1 − 2|R| edges of n. When they are in one
piece this is a Hamiltonian path, and it is within the bound when |R| ≥ (2p − q + 1)/(2(q + 1)):
about one edge of level 0 in q + 1 taken out. With every second edge taken out the cosets are
passed once each, up to what happens at the two ends, in an order whose steps are alternately
±1 and one of ±r, ±1/r: the orders with three step sizes of the paragraphs above are the
extreme case of this family, and fairness only needs runs of about q + 1 cosets along level 0
where they ask for runs of two.

A search by trial finds such a path in every case tried
([`scripts/fair_pq_runs.cpp`](../../scripts/fair_pq_runs.cpp)): it starts from R empty and two
holes drawn at random, and adds to R either one edge with both ends in U₁ (or both in U₂), or
two edges {x, x + 1} and {x ± r, x ± r + 1} with their four ends in U₁ (the square of above,
seen from the side of the edges of n; ±1/r for U₂), each time a move that lowers the number of
pieces if there is one. For q = 5 and 7 and every prime p < 1200, q = 11 and p < 1000, q = 13
and p < 900, q = 17 and 19 and p < 800, q = 23 and p < 700, and every r, 536 cases, it ends
with a Hamiltonian path within the bound, tested from the definition of the graph; 510 of them
from the first pair of holes. With squares alone two cases resist (q = 7, p = 211 and q = 13,
p = 313, one r each). What is missing for a proof is the same as for the trees of squares: a
reason why a move that joins two pieces is always there, or a rule that names R outright.

The design never looks at the levels between 1 and q − 1, and the bound asks least of |R| when
q = 5. So one statement about a prime and a residue, with no q in it, would settle every q ≥ 5:
*for every prime p and every r other than 0, 1, −1 there is a design in one piece, with the
steps 1, r and 1/r, in which |R| ≥ (p − 2)/6.* The same search finds one for every prime
p < 300 and every such r, of any order (2,037 classes up to r → −r and r → 1/r; the mode `all`
of the script), r² = −1 included, where an order with three step sizes does not exist. Nor is
this proved.

Nor does the design use that p is prime, or that the two other steps are inverse to each other:
on Z/n with the steps 1 at level 0, a at level 1 and b at the last level it reads the same. The
search finds a design in one piece with |R| ≥ (n − 2)/6 for every odd n from 9 to 119 and every
two steps a ≤ b strictly between 1 and n/2, each coprime to n (23,820 cases, the mode `odd`;
a = b is allowed, and a = b = (n − 1)/2 is where it needs the most starts). So the statement to
prove can be put for every odd n and every two such steps, which is the form an induction on n
would need. Not proved either.

*How far inside the bound (by script; not proved).* A Hamiltonian path has at least p − 1 edges
of n, and one with p − 1 is a turning order; the bound allows 2(pq − 1)/(q + 1), from 67% more
for q = 5 to nearly twice as many for large q. A second search grows one path coset by coset
and, when neither end can go on, turns an end by Pósa's rotation (the end takes an edge to a
vertex of the path, which gives up its edge towards that end), counting an edge of n for each
rotation that takes an edge of n and gives up an edge of c
([`scripts/fair_pq_rotations.cpp`](../../scripts/fair_pq_rotations.cpp)). For q = 5, 7 and 11
and p < 400, and q = 13 and p < 320, 134 cases, it ends with a path that has 6% to 14% more
edges of n than p − 1 on average, and 20.3% at most. So the paths that fairness needs are not
rare ones near a limit: a turning order with a few cosets passed twice is enough, and the
bound would allow at least two cosets in three to be passed twice. The difficulty is only to show that
one exists for every p and r. The graph has degree 4, so the counting argument that usually
goes with rotations (many ends reached, each with many neighbours) is not available here.

*The count as a surface, and what two neighbouring subjects give (on paper).* A Hamiltonian
cycle C differs from the p cosets of ⟨c⟩, taken as cycles, by closed walks that alternate an
edge of c given up and an edge of n taken. Glue a disc on each coset and a disc on each of these
walks, along the edges of c given up: the result is a surface whose only boundary is C. With d
walks and m edges of n its Euler characteristic is p + d − m, and a connected surface with one
boundary has characteristic 1 − h, h ≥ 0 (twice the genus, or the number of cross-caps). So

  m = p − 1 + d + h.

A cycle through the cosets in a turning order is one walk on a disc (d = 1, h = 0); a tree of
squares is d = (p − 1)/3, h = 0; the bound leaves about (p + 1)(q − 1)/(q + 1) for d + h. An
alternating closed walk with three edges of n would need ±1 ± 1 ± 1 ≡ 0 modulo q, so for q ≥ 5
every such walk meets at least four cosets (the square), while for q = 3 the hexagon (nc)³
meets three. Joining the cosets by squares with h = 0 is then finding a spanning tree in a
hypergraph whose edges have four vertices. For edges of three vertices that problem is solved
by Lovász's theory of matching in polymatroids; for four or more it is NP-complete in general.
This is not a statement about our graphs, which are very special, but it says that no general
theorem joins by squares, and it is one way to see why q = 3 gave way.

Orders of ℤ/p with a prescribed number of steps of each size are Buratti's conjecture: every
choice of p − 1 sizes is realized. It is proved for two sizes, and for three sizes 1, x, y when
the size 1 is used at least about x + y times; the constructions follow one size through a
whole residue class and change class by a step of another size. None of this fixes the order
of the steps, and a turning order is a condition on the order alone: with the counts free, two
sizes would do, and two exponents are not enough (above).

*Every step forwards: straight sites and turn sites (on paper; the counts by script).* Ask for
a Hamiltonian cycle that takes n and c forwards only, from g to gn or to gc. If g goes to gn,
then gnc⁻¹ cannot go by c, which would also end at gn; so the choice is the same along each
orbit of nc⁻¹ (Rankin's Lemma 1, for two generators of any finite group; Sources). The orbit of
(a, k) is named by its *site* z = a + rᵏ⁺¹/(r − 1) in ℤ/p, and in the coordinates (z, k)

  n is z → z + rᵏ (straight on, in direction k);  c is k → k + 1, then z → z + rᵏ (a turn, then
  one step).

A choice is then a set U of *straight* sites, the other sites being *turn* sites. It always
gives a permutation of the elements, with q|U| arcs of n, and the question is when that
permutation is one loop. With no straight site its loops are the p cosets of ⟨c⟩; with no turn
site, the q cosets of ⟨n⟩.

Let V be the set of turn sites, with v ≥ 1 of them. After a turn at z into direction j the walk
goes straight to the next turn site on the line z + rʲ, z + 2rʲ, …; call it N_j(z). Each N_j is
a cycle through all of V (the order of V along direction j), and the loops of the walk are the
cycles of the product of N₁, N₂, …, N_q taken in turn. So:

- one turn site gives a Hamiltonian cycle, and so do any two (each N_j exchanges them, and q is
  odd), with q(p − 1) and q(p − 2) arcs of n;
- the number of loops is always odd (a product of q cycles of length v has the sign of one
  such cycle);
- each straight site joins at most q loops into one, so there are at least p − (q − 1)|U|
  loops, and one loop needs |U| ≥ (p − 1)/(q − 1).

A Hamiltonian cycle with u straight sites, less one arc of n, is a Hamiltonian path with
qu − 1 edges of n. The bound above allows 2(pq − 1)/(q + 1) of them; for the set {n, c} alone
(one class in N and one on the line) the share allowed is one half, (pq − 1)/2.
[`scripts/fair_pq_directed.cpp`](../../scripts/fair_pq_directed.cpp) follows the permutation
from the definition of the graph. Trying every set of u sites, the least number of loops is
27, 23, 19, 15, 11, 7, 5, 3, 1 for u = 1, …, 9 when p = 31, q = 5; it is 23, 17, 13, 9, 5, 3, 1
when p = 29, q = 7; 7, 5, 3, 1 when p = 11, q = 5; 13, 9, 5, 3, 1 when p = 23, q = 11 (r = 2).
It follows p − (q − 1)u while that is large and then goes down by two, so one loop takes a few
sites more than (p − 1)/(q − 1): 9, 7, 4 and 5 instead of 8, 5, 3 and 3. A search by trial
(exchange a straight site and a turn site, keep the exchange when the loops do not increase)
finds one loop within the half share in each of the 125 cases run (q = 5, 7, 11, 13, 17,
p < 300, one of r and 1/r), and within the bound 2(pq − 1)/(q + 1) in 110 of them. The 15 others
have p small against q, and for two of them every set was tried: for p = 11, q = 5, r = 3 and
for p = 23, q = 11, r = 2 the bound allows 3 straight sites and no set of 3 gives one loop.

So cycles that only go forwards cannot give the bound in every case, and the paths of the
other paragraphs, which take n and c both ways, are needed there. They are a simpler question
all the same (one set of residues, and a product of q cyclic orders of it), and they would
settle {n, c}, the smallest open generating set, if one loop with at most (pq + 1)/(2q)
straight sites were proved for every p and r. That is not proved.

*When the count is reached: trees of sites and cosets (on paper; the two cases by script).*
Join each straight site to the q cosets of ⟨c⟩ that it meets (the site z holds one element
(z, k) for each k, in q different cosets). A loop stays inside one connected part of this
picture: a step by c stays in a coset, and a step by n leaves an element of a straight site for
the coset of another element of the same site, because (z, k)n = (z, k − 1)c. The same
equality says what one more straight site does: making z straight multiplies the permutation
by the cycle (z, k) → (z, k − 1) of its q elements. So when the picture has no closed chain (it
is a forest), every site added finds its q elements in q different loops and joins them, the
loops are the connected parts, and there are exactly p − (q − 1)|U| of them. One loop with
(p − 1)/(q − 1) straight sites, the least number possible, is therefore the same thing as a
spanning tree of sites and cosets (one loop makes the picture connected, and it then has
p + |U| points and q|U| = p + |U| − 1 joins). It needs p ≡ 1 modulo q(q − 1). Trying every set,
there is none for p = 41, q = 5, r = 10 (the least numbers of loops are 37, 33, 29, 25, 21, 17,
13, 9, 5, 3 for u = 1, …, 10) and none for p = 43, q = 7, r = 4 (37, 31, 25, 19, 13, 9, 5 for
u = 1, …, 7). Whether such a tree exists for some larger p is not known here. The sets that do
give one loop within the bounds have closed chains, and the forest count says nothing about
them.

*Straight sites in a run along a progression (by script; no rule is proved).* Take
U = {0, d, 2d, …, (u − 1)d}: a case is then answered by two numbers, u and d. A coset whose
sites are all turn sites is a loop of its own, so every coset must meet U, and for a run that
is a condition on q points of ℤ/p: the points rᵏ⁺¹/((r − 1)d), taken around the circle, are
never more than u apart. For each prime p ≡ 1 modulo q and each r of order q (one of r and
1/r), `fair_pq_directed runs` takes u from the largest number that the bound
2(pq − 1)/(q + 1) allows down to the least possible, then from there up to the half share, and
for each u the steps d = 1, 2, … that pass this condition; it stops at the first run that gives
one loop:

| q | primes p | cases | one loop within the bound | within the half share | last p over the bound |
|---|---|---|---|---|---|
| 5 | p < 100000 | 4,774 | 4,760 | 4,773 | 241 |
| 7 | p < 60000 | 3,015 | 2,985 | 3,015 | 953 |
| 11 | p < 20000 | 1,120 | 989 | 1,118 | 4093 |
| 13 | p < 20000 | 1,122 | 896 | 1,122 | 11831 |
| 17 | p < 4000 | 280 | 11 | 280 | not reached (269 cases over it, the last p = 3911) |

So in these ranges a run gives a Hamiltonian cycle within the half share in every case but
three, which are small (p = 11, q = 5, r = 5 and p = 23, q = 11, both r; their orders 55 and 253
are below 2000, where the turning orders found by search settle every generating set), and for q
≤ 13, above the prime of the last column, a run is within the bound 2(pq − 1)/(q + 1) for every
r. With the mixing of "A weaker target" above, which is on paper, the first gives a fair
traversal for S = {n, c} and for every generating set with at least as many classes in N as on
the line, and the second for every generating set of that group. For q = 5 a generating set with
all its generators outside N on one line has one class on that line or both: with both,
"Polygons along a progression" applies, and with one the half share is enough.

None of this is a proof for every p. The search follows 41,715 runs for the 4,774 cases with q =
5 and 33,000 for the 3,015 with q = 7, about ten a case, and 138,526 and 218,103 for q = 11 and
13, over a hundred a case: a run that passes the condition gives one loop often, less often as q
grows (the bound 2(pq − 1)/(q + 1) then leaves little room above (p − 1)/(q − 1): for q = 13 the
last case over it is not far below the end of the range, and for q = 17 nearly every case below
4000 is over it), and no pattern was found in which runs do. Several ways to a rule were tried
on paper: trees of sites along one progression, or along one direction; trees of the squares of
"A weaker target" laid out regularly in two or three directions; and a direct count of the loops
of a run, which become the cycles of a map of ℤ/p that cuts the circle at the q points above and
moves the arcs. The first ones are the patterns for which a reason is at hand (the forest
count), and they need the q points to sit around the circle in an exact fit (gaps equal, or
multiples of one another), which a prime p and an r of order q do not give. The last one is
exact but gave no test for one cycle: the answer changes with where the q points sit, with no
order that we could use. What is missing is the same as for the webs: one construction with a
reason, for every p and r.

*No placement of the q points makes one run safe (by script).* "Polygons along a progression"
has a proof for large p because its conditions are inequalities between the gaps of q points
of the circle, and the lattice argument places the points as near as wanted to any chosen
figure. The same would work here if some figure of the q points gave one loop for a run
whatever the exact numbers. The map of the paragraph above can be written out: when the q
points go round the circle once in the order of the levels, with gaps g₁, …, g_q that add up to
p, the loops of the run of u sites are the cycles of the map of ℤ/p that turns every gap inside
itself by −u and then turns the circle by u (a residue at t past the start of a gap of length g
moves by hg, h the least number with t + hg ≥ u).
[`scripts/fair_pq_placements.cpp`](../../scripts/fair_pq_placements.cpp) checks this against
the walk itself (2,000 random cases, no difference) and then draws placements at random, in any
order of the levels, each tried about 30 times with the points and u moved by at most 0.4% of
p: for q = 5 the best of 1,500 placements gives one loop in 15 tries of 30, and one loop comes
in 20% of all tries; for q = 7, 10 of 29 and 16% (800 placements). When every gap divides u the
map is the turn of the circle by u, one cycle because p is prime; with one gap that does not,
one loop comes in 1,941 cases of 3,000, and with two in 1,472. So where a run gives one loop is
decided by the exact numbers, a single gap out of fit is enough for that, and the proof of the
polygons cannot be repeated with one run: a construction for one class on the line has to keep
some freedom at the end, as the webs keep the choice of a closed walk.

*Turning one site at a time, and a count of descents (the count on paper; the descents by
script).* With one turn site the walk is one loop, with p − 1 straight sites. Make a straight
site z a turn site: the walk then leaves (z, k) for the element that used to follow (z, k + 1).
If the loop, read at the q elements of z, meets the level τ(k) next after the level k, the
change keeps one loop exactly when k ↦ τ(k + 1) is one cycle of the q levels. For q = 3 that is
one of the two cyclic orders, for q = 5 it is 8 of the 24. A *descent* repeats this, with a
site chosen at random among those that allow it, until no site does.
[`scripts/fair_pq_descent.py`](../../scripts/fair_pq_descent.py) runs five descents for each
case. For q = 5 and p < 400 (34 cases) 168 of the 170 descents stop within the half share,
u ≤ (p − 1)/2, and 36 within the bound 2(pq − 1)/(q + 1); they stop at 0.35p straight sites on
average. The two others are for p = 31, at 16 and 23 sites against 15. For q = 7 and p < 400
(33 cases) all 165 stop within the half share, at 0.29p on average, and 4 within the bound. For
q = 3 and p < 200, 102 of 105 stop at (p − 1)/2, which is a turning order, and 3 stop one site
above. So a descent is a quick way to the half share in nearly every case, and it is not a
proof: a Hamiltonian cycle with more than (p − 1)/2 straight sites can have no site that
allows the change.

What limits it can be counted. Number the elements along the loop, from any one of them, and
call a step of a cycle a *descent step* when it goes to a smaller number. Take the cycles
(z, k) → (z, k − 1) of the straight sites and the cycles g → gc of the cosets of ⟨c⟩. Then

  (descent steps of the sites − u) + (descent steps of the cosets − p) = (q − 1)u − p + 1.

*Proof.* The loop is g ↦ (πg)c, π being the product of the site cycles, so for h = πg the
element hc has the number of g plus one, except for the last g, where it has the first number.
Leave the last g aside. If g is on a turn site, h = g and the coset step h → hc goes up. If g
is on a straight site, h and hc are different elements, so hc goes down from h exactly when the
number of g is below that of h: when the site step g → πg goes up. For the last g the coset
step h → hc goes down to the first number, where the rule would say up (the site step from the
last element goes down, and a turn site's element gives up). So the cosets have one descent
step more than the site cycles have steps up, and the site cycles have qu steps in all: the
two numbers of descent steps add to qu + 1. ∎

Each cycle has at least one descent step, so both brackets count the ones in excess. This is
the count of the trisections of a map with one face, twice its genus (Chapuy, Lemma 3;
Sources), for the map with an edge for each element and a vertex for each coset, each straight
site and each element of a turn site. For q = 3 a site allows the change exactly when its cycle
has two descent steps, so a descent stops above (p − 1)/2 exactly when all the excess is at the
cosets; nothing found here prevents that, and for q ≥ 5 a site with excess need not allow the
change either.

### Sources

- Hamiltonian cycles in the Cayley graphs of these groups: D. Marušič, *Hamiltonian circuits in
  Cayley graphs*, Discrete Math. 46 (1983) 49–54, Theorem 3.3, p. 51 (a semidirect product of a
  cyclic group of prime order by an abelian group of odd order;
  [doi:10.1016/0012-365X(83)90269-8](https://doi.org/10.1016/0012-365X(83)90269-8)), and
  E. Durnberger, *Connected Cayley graphs of semi-direct products of cyclic groups of prime order
  by abelian groups are hamiltonian*, Discrete Math. 46 (1983) 55–68, Theorem 3.1, p. 58
  ([doi:10.1016/0012-365X(83)90270-4](https://doi.org/10.1016/0012-365X(83)90270-4)). Both lift
  cycles of the quotient, as the lifted cycles above do; neither says how often each generator
  is used, which is what fairness needs. For the metacirculant graphs on m n vertices, m odd and
  n prime, Cayley or not: B. Alspach, T. D. Parsons, *On Hamiltonian cycles in metacirculant
  graphs*, Ann. Discrete Math. 15 (1982) 1–7, Theorem 1, p. 3
  ([doi:10.1016/S0304-0208(08)73249-3](https://doi.org/10.1016/S0304-0208(08)73249-3)).
- The Factor Group Lemma: D. Witte, J. A. Gallian, *A survey: Hamiltonian cycles in Cayley
  graphs*, Discrete Math. 51 (1984) 293–304, §2.2, p. 294
  ([doi:10.1016/0012-365X(84)90010-4](https://doi.org/10.1016/0012-365X(84)90010-4)); with
  numbers in K. Kutnar, D. Marušič, D. W. Morris, J. Morris, P. Šparl, *Hamiltonian cycles in
  Cayley graphs whose order has few prime factors*, Ars Math. Contemp. 5 (2012) 27–71
  ([arXiv:1009.5795](https://arxiv.org/abs/1009.5795)), p. 6: Corollary 2.8 (a cyclic normal
  subgroup), Lemma 2.6 (a cyclic subgroup that need not be normal) and Corollary 2.9 (a
  subgroup of prime order and a quotient cycle through a double edge). The last two are the
  ones for the line ⟨c⟩, which is not normal: a Hamiltonian cycle of the quotient by ⟨c⟩ (the
  graph on ℤ/p with x joined to x + 1 and to rx) lifts when its product generates ⟨c⟩.
- Maps with one face: G. Chapuy, *A new combinatorial identity for unicellular maps, via a
  direct bijective approach*, Adv. Appl. Math. 47 (2011) 874–893
  ([doi:10.1016/j.aam.2011.04.004](https://doi.org/10.1016/j.aam.2011.04.004),
  [arXiv:1006.5053](https://arxiv.org/abs/1006.5053); pages of the arXiv version). Number the
  half-edges along the face; a half-edge h is a down-step when the next one round its vertex,
  σ(h), is not larger, and a down-step is a *trisection* when σ(h) is not the least half-edge of
  its vertex (Definition 2, p. 6). A map of genus g with one face has exactly 2g trisections
  (Lemma 3, p. 6). Used above for the count of descent steps.
- Generators used a prescribed number of times: R. A. Rankin, *A campanological problem in group
  theory*, Proc. Cambridge Philos. Soc. 44 (1948) 17–25, for directed cycles on two generators
  α, β of any finite group. When the elements are split into directed cycles, each coset of
  ⟨α⁻¹β⟩ uses one generator only, so both counts are multiples of the order of α⁻¹β (Lemma 1
  and Theorem 2 (i), pp. 18–19). When ⟨α⁻¹β⟩ is normal, Theorem 4, p. 22, says which counts
  occur and in how many ways. For order pq this is the case of two generators outside N in the
  same class modulo N (step 2 of the proof above with k = 1): his condition becomes that v of
  the q powers of the multiplier have a nonzero sum modulo p, which some choice meets for every
  1 ≤ v ≤ q − 1 (if every choice summed to zero, exchanging one power for another would make
  two powers equal), so there is a directed Hamiltonian cycle with pv arcs of one generator and
  p(q − v) of the other for each such v, and for no other count. For S = {n, c} the subgroup
  ⟨n⁻¹c⟩ has order q and is not normal: only the multiples remain (a directed Hamiltonian
  cycle has a multiple of q arcs of n), and nothing was found on which multiples occur. The
  abelian case is also in S. J. Curran, J. A. Gallian, *Hamiltonian cycles and paths in Cayley
  graphs and digraphs: a survey*, Discrete Math. 156 (1996) 1–18, Theorem 3, p. 3.
- Joining cycles along a tree: H. H. Glover, D. Marušič, *Hamiltonicity of cubic Cayley graphs*,
  J. Eur. Math. Soc. 9 (2007) 775–787, Theorem 1.1 and Section 2
  ([arXiv:math/0508647](https://arxiv.org/abs/math/0508647), pp. 2–7): a Hamiltonian cycle as
  the boundary of a tree of faces of a map of the graph. Their groups have even order, so only
  the method carries over to the squares above. Later: H. H. Glover, K. Kutnar, A. Malnič,
  D. Marušič, *Hamilton cycles in (2, odd, 3)-Cayley graphs*, Proc. London Math. Soc. 104 (2012)
  1171–1197, Theorem 1.1, p. 1172.
- Alternating cycles joined by alternating 4-cycles: A. Contreras-Balbuena, H. Galeana-Sánchez,
  I. A. Goldfeder, *Alternating Hamiltonian cycles in 2-edge-colored multigraphs*, Discrete
  Math. Theor. Comput. Sci. 21:1 (2019) #12 ([arXiv:1810.04372](https://arxiv.org/abs/1810.04372)),
  Theorem 3, p. 3. Its hypothesis (Definition 2, p. 3) asks for an alternating 4-cycle through
  every alternating path of three edges; here the shortest alternating cycles have 8 edges, so
  the theorem does not apply and only the way of joining is shared.
- The same exchange started from the level cycles: K. Bannai, *Hamiltonian cycles in generalized
  Petersen graphs*, J. Combin. Theory Ser. B 24 (1978) 181–188
  ([doi:10.1016/0095-8956(78)90019-9](https://doi.org/10.1016/0095-8956(78)90019-9)). Two
  neighbouring levels of our graph, with the c-edges between them, form the generalized Petersen
  graph on 2p vertices with step r: the two level cycles are its rims and the c-edges its
  spokes. His theorem (p. 181) gives it a Hamiltonian cycle when the number of vertices of a rim
  and the step are coprime, a family of step 2 apart. The method (pp. 182–183): keep both rims,
  choose a few disjoint cycles in which spokes and rim edges alternate, take their rim edges
  out and put their spokes in; this always leaves cycles through every vertex (Lemmas 1 and 2).
  His cycle of type A (Figure 1, p. 182, and the example of p. 183) is the square of the
  paragraphs above. The proof (pp. 183–188) places three or four such cycles of 8 edges, in
  eight cases by the sizes of k/n and of k⁻¹/n for the step k, so that one cycle is left. So his
  Hamiltonian cycle keeps all but 12 or 16 of the 2p edges n of the two levels: it is at the end
  where almost every edge is an n, and the bound needs the other end, where the cycles kept are
  the cosets of ⟨c⟩ and about p squares are exchanged. What it shows for us is that already
  three squares need cases on where r and 1/r fall around the cycle.
- Spanning trees of hypergraphs: S. Caracciolo, G. Masbaum, A. D. Sokal, A. Sportiello, *A
  randomized polynomial-time algorithm for the spanning hypertree problem on 3-uniform
  hypergraphs* ([arXiv:0812.3593](https://arxiv.org/abs/0812.3593)), pp. 1–2: polynomial for
  edges of three vertices by Lovász's matching in linear 2-polymatroids, NP-complete for four or
  more by an argument of C. Thomassen (there cited as Theorem 4 of L. D. Andersen,
  H. Fleischner, *The NP-completeness of finding A-trails in Eulerian graphs and of finding
  spanning trees in hypergraphs*, Discrete Appl. Math. 59 (1995) 203–214).
  In Andersen and Fleischner: the definition, pp. 209–210; Theorem 3, p. 210 (NP-complete even
  for linear hypergraphs regular of degree 3); Theorem 4, p. 211 (for edges of four vertices).
  L. Lovász, *Matroid matching and some applications*, J. Combin. Theory Ser. B 28 (1980)
  208–236, p. 220 and Theorem 2.3, pp. 220–221 (the largest forest when the edges have three
  vertices). A. Goodall, A. de Mier, *Spanning trees of 3-uniform hypergraphs*, Adv. Appl.
  Math. 47 (2011) ([arXiv:1002.3331](https://arxiv.org/abs/1002.3331)), Theorem 3.3, p. 6, and
  the necessary condition of Theorem 3.5, p. 8. A. Dudek, A. Frieze, A. Ruciński, M. Šileikis,
  *Loose Hamilton cycles in regular hypergraphs*, Combin. Probab. Comput. 24 (2015) 179–194
  ([arXiv:1304.1426](https://arxiv.org/abs/1304.1426)), Corollary 4, p. 3. H. Hàn, J. Han,
  P. Morris, *Factors and loose Hamilton cycles in sparse pseudo-random hypergraphs*, Random
  Structures Algorithms 61 (2022) 101–125 ([arXiv:2001.07254](https://arxiv.org/abs/2001.07254)),
  Theorem 1.5, p. 5. A. Frank, T. Király, M. Kriesell, *On decomposing a hypergraph into k
  connected sub-hypergraphs*, Discrete Appl. Math. 131 (2003) 373–383 (pages of the report
  EGRES TR-2001-02: the definitions, pp. 3 and 5; Corollary 2.6, p. 8).
- Base blocks and residues in prescribed classes: R. M. Wilson, *Cyclotomy and difference
  families in elementary abelian groups*, J. Number Theory 4 (1972) 17–47
  ([doi:10.1016/0022-314X(72)90009-1](https://doi.org/10.1016/0022-314X(72)90009-1)), Theorem 3,
  p. 25, and Theorem 5, p. 25 (difference families for every prime power above a bound).
  M. Buratti, A. Pasotti, *Combinatorial designs and the theorem of Weil on multiplicative
  character sums*, Finite Fields Appl. 15 (2009) 332–344
  ([doi:10.1016/j.ffa.2008.12.007](https://doi.org/10.1016/j.ffa.2008.12.007)), Theorem 2.2 and
  formula (2), p. 335.
- Parent rules and joins of two cycles: J. Sawada, J. Sears, A. Trautrim, A. Williams,
  *Concatenation trees: a framework for efficient universal cycle and de Bruijn sequence
  constructions*, [arXiv:2308.12405](https://arxiv.org/abs/2308.12405), Theorem 1 and the parent
  rules, p. 4, the Chain Property, p. 6. A. Merino, T. Mütze, Namrata, *Kneser graphs are
  Hamiltonian*, [arXiv:2212.03918](https://arxiv.org/abs/2212.03918), Section 1.6.3, p. 9,
  Lemma 38, p. 50, and Theorem 41, p. 54.
- Maps with one face: R. Cori, G. Hetyei, *Spanning hypertrees, vertex tours and meanders*,
  [arXiv:2110.00176](https://arxiv.org/abs/2110.00176), formula (1.1), p. 4, refinements and
  spanning hypermaps, pp. 4–5, Lemma 3.8 and Proposition 3.9, p. 13. G. Chapuy, V. Féray,
  É. Fusy, *A simple model of trees for unicellular maps*,
  [arXiv:1202.3252](https://arxiv.org/abs/1202.3252), Theorem 5, p. 7. C. Chun, I. Moffatt,
  S. D. Noble, R. Rueckriemen, *Matroids, delta-matroids and embedded graphs*,
  [arXiv:1403.0920](https://arxiv.org/abs/1403.0920), the exchange axiom, p. 4, and Theorem 4.4,
  p. 15.
- Steps of prescribed sizes: O. Ağırseven, M. A. Ollis, *A coprime Buratti-Horak-Rosa conjecture
  and grid-based linear realizations* ([arXiv:2412.05750](https://arxiv.org/abs/2412.05750)):
  Buratti's conjecture and its extensions, Conjectures 1.1 to 1.3, p. 2, with the two-size
  theorems of Dinitz and Janiszewski and of Horak and Rosa; three sizes, Theorem 2.1, p. 6, and
  Theorem 3.6, p. 16; the constructions through residue classes, pp. 7–9.
- Completing a pairing through pieces: J. Fink, *Perfect matchings extend to Hamilton cycles in
  hypercubes*, J. Combin. Theory Ser. B 97 (2007) 1074–1076, the theorem and its lemma, p. 1075
  ([doi:10.1016/j.jctb.2007.02.007](https://doi.org/10.1016/j.jctb.2007.02.007)).
  D. G. Fon-Der-Flaass, *Extending pairings to Hamiltonian cycles*, Sib. Èlektron. Mat. Izv. 7
  (2010) 115–118, Lemma 1, p. 116. F. Romaniello, *The pairing-Hamiltonian property in Cartesian
  products of graphs*, [arXiv:2609.21682](https://arxiv.org/abs/2609.21682), Lemma 2.1, pp. 2–3.
  P. Gregor, *Perfect matchings extending on subcubes to Hamiltonian cycles of hypercubes*,
  Discrete Math. 309 (2009) 1711–1713, Theorem 2, p. 1712
  ([doi:10.1016/j.disc.2008.02.013](https://doi.org/10.1016/j.disc.2008.02.013)). The property
  itself and the graphs known to have it: A. Alahmadi, R. E. L. Aldred, A. Alkenani, R. Hijazi,
  P. Solé, C. Thomassen, *Extending a perfect matching to a Hamiltonian cycle*, Discrete Math.
  Theor. Comput. Sci. 17:1 (2015) 241–254, the definition and Theorem 1, p. 243.

## Lovász's question: what is known

Does every connected vertex-transitive graph have a Hamiltonian path? L. Lovász, Problem 11, in:
R. Guy, H. Hanani, N. Sauer, J. Schönheim (eds.), *Combinatorial Structures and Their
Applications* (Calgary, 1969), Gordon and Breach, 1970, pp. 243–246. Fair traversals would give
one, so what is known there bounds what can be hoped for here.

- **No graph without a path is known**, and only four connected ones on at least three vertices
  without a Hamiltonian cycle: the Petersen graph, the Coxeter graph, and these two with each vertex
  replaced by a triangle. None is a Cayley graph (K. Kutnar, D. Marušič, *Hamilton cycles and paths
  in vertex-transitive graphs: current directions*, Discrete Math. 309 (2009) 5491–5500, p. 5491).
- **Two opposite conjectures.** Thomassen: finitely many connected ones have no Hamiltonian cycle.
  Babai: infinitely many, with longest cycle at most (1 − ε) times the number of vertices for some
  ε > 0 (the same survey, p. 5491; L. Babai, *Automorphism groups, isomorphism,
  reconstruction*, Handbook of Combinatorics, chapter 27, 1995, p. 25 of the
  [author's version](https://people.cs.uchicago.edu/~laci/papers/hbk94.pdf), where he says that he
  does not share Lovász's conjecture and includes Cayley graphs in his own).
- **Cayley graphs of order pq** have Hamiltonian cycles by an older theorem: so does every connected
  Cayley graph, on at least three vertices, of a group whose commutator subgroup is cyclic of
  prime-power order (K. Keating, D. Witte, *On Hamilton cycles in Cayley graphs in groups with
  cyclic commutator subgroup*, in: Cycles in Graphs, North-Holland Math. Stud. 115 (1985) 89–102, Main Theorem, p. 89;
  for a commutator subgroup of prime order also E. Durnberger, the same page).
- **Order pq is settled for cycles, Cayley graph or not**: every connected vertex-transitive graph
  of order pq, p and q primes, has a Hamiltonian cycle, the Petersen graph apart (S. Du, K. Kutnar,
  D. Marušič, *Hamilton cycles in vertex-transitive graphs of order a product of two primes*,
  [arXiv:1808.08553](https://arxiv.org/abs/1808.08553), Theorem 1.2, p. 2; published in
  Combinatorica 41 (2021) 507–543). It says nothing on how often each kind of edge is used, which is
  what fairness asks. For the graphs of order pq that are not Cayley graphs it is the place to start.
- **Hamilton decompositions** (all edges shared out among Hamiltonian cycles) give a fair traversal
  at once: take each cycle once without each of its edges. Alspach asked whether every connected
  Cayley graph of an abelian group has one (Research Problem 59, Discrete Math. 50 (1984) 115).
  For other vertex-transitive graphs the answer can be no: infinitely many connected Cayley graphs
  of valency 6 have none (D. Bryant, M. Dean, *Vertex-transitive graphs that have no Hamilton
  decomposition*, [arXiv:1408.5211](https://arxiv.org/abs/1408.5211), Theorem 10, p. 7).
- **For every n, only long cycles**: a connected vertex-transitive graph on n ≥ 4 vertices has a
  cycle of length more than √(3n) (L. Babai, *Long cycles in vertex-transitive graphs*, J. Graph
  Theory 3 (1979) 301–304, p. 301); for n ≥ 3, one of length at least (1 − o(1)) n^(3/5) (M. DeVos, *Longer cycles in vertex transitive
  graphs*, [arXiv:2302.04255](https://arxiv.org/abs/2302.04255), Theorem 4, p. 3), then of length at
  least a constant times n^(13/21) (C. Groenland, S. Longbrake, R. Steiner, J. Turcotte,
  L. Yepremyan, *Longest cycles in vertex-transitive and highly connected graphs*,
  [arXiv:2408.04618](https://arxiv.org/abs/2408.04618), Theorem 1.1, p. 2; Bull. London Math. Soc.
  57 (2025) 2975–2990). Four preprints go further: a constant times n^(9/14) (S. Norin,
  R. Steiner, S. Thomassé, P. Wollan, *Small hitting sets for longest paths and cycles*,
  [arXiv:2505.08634](https://arxiv.org/abs/2505.08634), Corollary 2, p. 3); n^(2/3 − ε)
  (M. Bucić, M. Christoph, A. Pokrovskiy, R. Steiner, *Towards the Lovász conjecture via sublinear
  expanders*, [arXiv:2606.09742](https://arxiv.org/abs/2606.09742), Theorem 1.1, p. 2);
  n^(1 − ε) (B. Li, A. Methuku, *A nearly linear bound for the Lovász conjecture*,
  [arXiv:2609.38135](https://arxiv.org/abs/2609.38135), Theorem 1.2, p. 2); and a constant times
  n, for n ≥ 3 (J. Ma, Z. Zhao, *Linear circumference in vertex-transitive graphs*,
  [arXiv:2610.02053](https://arxiv.org/abs/2610.02053), Theorem 1.1, p. 1). A cycle through a
  fixed share of the vertices agrees with both conjectures above: it is what Babai's conjecture
  leaves room for.
- **With enough neighbours, almost all the vertices**: a connected vertex-transitive graph in
  which every vertex has d neighbours, d at least a constant times log³ n · log log n, has a cycle
  of length (1 − o(1)) n (M. Christoph, Z. Hunter, B. Sudakov, *Thinning and sprinkling: from
  robust sampling to almost Hamiltonicity*, [arXiv:2609.30165](https://arxiv.org/abs/2609.30165),
  Theorem 1.8, p. 5); the preprint of Ma and Zhao has (1 − d^(−1/100)) n for d above a constant
  (the same Theorem 1.1).
- **Many neighbours are enough**: for each α > 0, the connected vertex-transitive graphs in which
  every vertex has at least αn neighbours have a Hamiltonian cycle once n is large
  (D. Christofides, J. Hladký, A. Máthé, *Hamilton cycles in dense vertex-transitive graphs*,
  [arXiv:1008.2193](https://arxiv.org/abs/1008.2193), Theorem 2, p. 1; J. Combin. Theory Ser. B 109
  (2014) 34–72). For Cayley graphs, and only for them, fewer are enough: there is a constant
  c ≥ 1/200 such that every connected Cayley graph on n vertices, n large, in which every vertex
  has more than n^(1 − c) neighbours has a Hamiltonian cycle (B. Bedert, N. Draganić,
  A. Müyesser, M. Pavez-Signé, *The Lovász conjecture holds for moderately dense Cayley graphs*,
  [arXiv:2603.08675](https://arxiv.org/abs/2603.08675), Theorem 1.2, p. 2). None of these
  reaches the graphs of this note, where a vertex has a bounded number of neighbours, and none
  says how often each kind of edge is used.
- **Some generating sets, for every group**: a finite group G with at least 3 elements has a
  generating set of at most log₂ |G| elements whose Cayley graph has a Hamiltonian cycle (I. Pak,
  R. Radoičić, *Hamiltonian paths in Cayley graphs*, Discrete Math. 309 (2009) 5501–5508, Theorem 1,
  p. 1 of the [author's version](https://www.math.ucla.edu/~pak/papers/hamcayley9.pdf)). They
  conjectured (Conjecture 1, p. 9) that c log |G| random elements do too, with probability tending
  to 1; N. Draganić, R. Montgomery, D. Munhá Correia, A. Pokrovskiy, B. Sudakov proved it
  (*Hamiltonicity of expanders: optimal bounds and applications*,
  [arXiv:2402.06603](https://arxiv.org/abs/2402.06603), Theorem 1.8, p. 4; Forum Math. Pi 14 (2026)
  e23).
- Surveys: D. Witte, J. A. Gallian (1984) and S. J. Curran, J. A. Gallian (1996), "Sources" above.

## What could be done next

- Open question, stated above under "The same for any two jumps on any odd cycle": does ℤ/n,
  n odd, have an alternating order for jumps a, b whenever a, b and n have no common factor? A
  yes for n prime, a = t and b = 1/t would settle every group of order pq. We did not find it in
  the literature; it has not been asked anywhere outside this repository.
- The lines that the growth by one block does not reach ("Which lines a block reaches"): both
  jumps above a quarter of n. Not tried: a block that changes both jumps (for the lengths
  n − 2a or b − a, as in the induction of interval exchanges), a direct construction with at
  most three rows for each jump, and whether every short line has a linked cut with the seams
  that the longer lines need (without which the growth is no induction).
- Above p = 449 the orders are not known for every t: the search in `fair_pq_linked.py` found
  none for (p, t) = (5021, 3703) and (5051, 1134), which decides nothing; a faster program is
  needed there.
- Lean: the joining rule for pieces that are single edges and 4-cycles, and "a linked cut gives a
  fair traversal of {n, c}" ("Linked pieces in place of one path"). A cut would then be a
  certificate that is checked by connectedness alone, shorter than a tour.
- Graphs that are not Cayley graphs. The conjecture is about every connected vertex-transitive
  graph (one whose symmetries carry any vertex to any other), and everything proved here is for
  Cayley graphs. On pq vertices there are vertex-transitive graphs that are not Cayley graphs
  (the Petersen graph, on 10, is the smallest). For those the difficulty would be to know which
  graphs occur, and that is where a theorem on the structure of groups could help, the Lean
  proof of the classification of finite simple groups
  ([AxiomMath/CFSG](https://github.com/AxiomMath/CFSG)) included; for the Cayley graphs of
  order pq it does not, since the group is known and the open statement is about residues.
  Not started: the papers that list these graphs are to be gathered first.
- Lean: the link `triad ![0, 4, 9] = plr`; connectedness iff the gcd condition.
- The same snakes for other cubic Cayley graphs with a ring structure (any group with three
  involutions where two generate a subgroup whose cosets are joined cyclically by the third), and
  for degree 4: seventh chords on the Tonnetz-like graphs of four-note shapes.
- Hearsight: a figure of the three snakes on the Tonnetz, and the fair list as a practice plan
  ("play every move equally often").

## Not verified

The site's agents' results and the other repositories' (all of them). The isomorphisms with Georgesfrance's families beyond 24 notes (the d_w ≥ 3 one is argued above, the d_w = 2 one only computed).
That the Lean statement matches the question is not proved.
