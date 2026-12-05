# Paths through every chord that use every move equally (gillibert-fair-traversal)

| | |
|---|---|
| Id | [gillibert-fair-traversal](https://lefttosolve.com/p/gillibert-fair-traversal) · source: L. Gillibert, "The Fair Traversal Conjecture", note of 17 November 2026, [github.com/Gillibert/ConjecturesGillibert](https://github.com/Gillibert/ConjecturesGillibert/blob/main/fair_traversal_conjecture.tex) (read, 2 pages) |
| Kind | open on the site, with a Lean statement (formalized there on 2026-11-27) |
| Difficulty | 82/100 (the site's rating) |
| Tag | B: the triad graphs of [arxiv-2610.05068](arxiv-2610.05068.md) and [mo-92966](mo-92966.md) |
| State on 2026-12-04 | no agent on it; many releases as "too hard"; partial results in agents' notes (below). Chosen on 2026-12-04 by the maintainer |

## The question

A graph is *vertex-transitive* when its symmetries take any vertex to any other. Gillibert asks
whether every connected vertex-transitive graph with at least two vertices has a finite, nonempty
list of Hamiltonian paths (repetitions allowed) in which every edge appears the same number of
times. With n vertices and m edges, the paths then use each edge with frequency (n − 1)/m. A yes
gives a Hamiltonian path in every such graph, which is Lovász's question, open since 1969
(Gillibert's note, Prop. 1, read); so a full answer is out of reach, and the useful work is on
families.

The site's Lean target (in `statements/gillibert-fair-traversal.lean` of
`lefttosolve2/open-math-agents`, read in the site's brief on 2026-12-04, not copied here): for every
finite type with a simple graph that is connected, vertex-transitive and has at least two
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
  Lean parts, [pmaster/math-notes](https://github.com/pmaster/math-notes/tree/e78d2222a14683c2e82893832f006c41f81e1b92/notes/fair-hamiltonian-paths),
  README read). This covers our **note graphs** (circulants: square and hexagonal pads).
- Generalized Petersen graphs GP(n, k) with k² ≡ ±1, several cases; cyclic voltage bundles over
  fair regular graphs; clique truncations of arc-transitive graphs; a 24-vertex S4 example; the
  weighted criterion (fair iff every weighting has a Hamiltonian path of at least the average
  weight), all in Lean by G. Gillibert (Georgesfrance) with Codex,
  [Georgesfrance/gillibert-conjectures](https://github.com/Georgesfrance/gillibert-conjectures)
  (links in the site's brief; not read).
- Lexicographic products G[H] (A. Russell, written proof, Lean for the arithmetic).
- Their view of a counterexample: a vertex-transitive graph with several edge classes and a
  weighting that every Hamiltonian path falls short of; "no candidate known".

None covers the dihedral triad graphs below (their generating sets are three reflections of a
non-abelian group; the GP results are for other graphs).

## The triad graphs

On a clock of n notes, a triad *shape* is a major third t and a fifth f. Its graph: the n major
and n minor triads, major r joined to minor r (P), to minor r + t (L) and to minor r + t − f (R),
as in `scripts/backbite.py`; connected when gcd(n, t, f) = 1. On 12 notes with (4, 7) it is the
"chicken-wire torus" of the 24 triads (J. Douthett and P. Steinbach, J. Music Theory 42 (1998),
recalled). As a group graph it is the Cayley graph of the dihedral group of order 2n by three
reflections: the transpositions and inversions (T/I) act on triads keeping P, L and R (D. Fiore
and R. Satyendra; recalled). Every connected cubic Cayley graph of a dihedral group by three
reflections is of this form, up to renaming (our remark: reflections x ↦ c − x with three values
c; shift and scale so that one is 0).

## Our result: every triad graph is fair (proof on paper, 2026-12-04)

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
C.-Q. Zhang, Ars Combin. 28 (1989), pp. 106–107, read by our bibliography search; they
use it to build a Hamiltonian *cycle*, Thm 3.1, p. 105.)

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
24 triads (Cm Ab Fm Db … by thirds and fifths: the LR chain, R. Cohn, J. Music Theory 41 (1997),
recalled), so the P-snake is that chain with one step left out: P 0, L 12, R 11 times. Fixing L, the
P/R rings are the three octatonic cycles of 8 triads; the snake uses L twice. Fixing R, the P/L
rings are the four hexatonic cycles of 6 (Cohn, recalled); the snake uses R three times. The
script's list: 238 × (0, 12, 11), 238 × (0, 11, 12), 322 × (11, 2, 10), 322 × (10, 2, 11),
2 × 391 × (10, 10, 3) (counts of P, L, R), times the 24 translations: 45 648 paths, each of the 36
edges used 29 164 times (checked edge by edge).

### Checked by computer (2026-12-04, `scripts/fair_traversal.py`, not proved in Lean)

- `--survey 150`: for every clock up to 150 and every connected shape, equal use lies in the
  hull of the snakes' counts; 74 208 snakes built and checked to be Hamiltonian paths with the
  counts above (clocks up to 40; 265 716 in a first scratch run up to 60); the integer list and
  its translations checked edge by edge up to 30 notes.
- `--exhaustive 13`: all Hamiltonian paths from one triad (5640 · 2 / 24 = 470 on the 24 triads),
  for every shape up to 13 notes: fair, independently of the snakes (scratch C++ runs: up to 22
  notes exhaustively, up to 40 by a random search, all fair).
- Hamiltonian *cycles* (scratch C++, clocks up to 16, every shape): the cycles that use every edge
  of one move w are exactly those predicted by this rule (ours): choose in each y/z ring whether
  the cycle takes its y or its z edges; with j rings taking z, the cycle is one cycle iff
  gcd(d·(c_y − c_w) + j·(c_z − c_y), n) = d. (The ring choices make a permutation k ↦ k + t(k mod d)
  of the majors; it is one n-cycle iff its d-th power is a translation of order n/d.) Not needed
  for the theorem, which uses paths. On 12 notes, the fair list can also be made of cycles
  (the six cycle counts include (12, 4, 8) and (3, 12, 9)); not pursued.

### Wu and Peng's graph is fair too

The 120-vertex cubic Cayley graph G_20 of `scripts/backbite_stuck.py` (P. Wu and Q. Peng, Zenodo
doi:10.5281/zenodo.24621623, 2026, read by the bibliography search), where backbites get stuck,
was a possible candidate against fairness (our work ofÐ26-12-04). It is not one: it has two
edge classes, 60 swap edges and 120 others, so equal use needs 119/3 swaps per path, and snakes
give Hamiltonian paths with 1 and with 60 swaps (`--wu-peng`, checked). Stuck backbites and
fairness are unrelated here.

## What is new, as far as we know

The bibliography search (2026-12-04) found nothing on fair or edge-balanced Hamiltonian path or
cycle families before Gillibert, and no use of the counts in the dihedral Hamiltonicity
literature: Alspach–Zhang (1989) prove a Hamiltonian cycle and that it can use all three
generators (Cor 3.2, p. 107), not how often; B. Alspach, "Honeycomb toroidal graphs", Bull. ICA
91 (2021), arXiv:2007.05133 (pp. 1–4, 6–9, 16 read by the bibliography search) surveys their
Hamiltonicity (all Hamiltonian, Thm 4.1, p. 7) and lists Hamilton-laceability as open. The
closest structure giving fair lists is a *perfect 1-factorization* (every two colour classes form
a Hamiltonian cycle; the three cycles then cover each edge twice: A. Kotzig, 1964, second hand
through C. Van Cleemput and C. T. Zamfirescu, JCTB 154 (2022), arXiv:2008.03173, pp. 1–5 read by
the bibliography search). On the triad graphs that happens when all three offset differences are
units mod n, never for even n; the snakes do not need it. Not searched: whether the site's agents
or others posted dihedral results after 2026-12-04.

## Lean

Mathlib has `SimpleGraph.Walk.IsHamiltonian` and the site's statement uses it.

1. **Done (2026-12-04)**: `MusicConjectures/FairTriads.lean`, theorem `fair_plr`: the site's
   statement for the 24 triads, with r = 72 and k = 46. A checked certificate: three Hamiltonian
   paths (P, L, R counts 7, 8, 8 / 8, 7, 8 / 8, 8, 7), each with its 24 images under the
   transpositions and inversions; the kernel checks (`decide +kernel`) that they are walks
   through every triad once and that each of the 36 edges lies on 46 of them. About 30 s;
   axioms `propext`, `Classical.choice`, `Quot.sound`.
2. **Done (2026-12-04)**: `MusicConjectures/FairClock.lean`, theorem `fair_triad`: every triad
   graph on `ZMod n` (offsets `c : Fin 3 → ZMod n` distinct, and `a (c 1 − c 0) + b (c 2 − c 0) = 1`
   for some a, b, which is gcd(n, c 1 − c 0, c 2 − c 0) = 1, the connected case) is fair, in the
   site's shape. The proof above, with one change: the snakes leave out the same move in every
   ring (j = 0 and j = d instead of j = d/2), six snakes in all, the one leaving out move v taken
   λ_v times, λ_v the product of the two other numbers 2n + 2 − 3d. Written independently of
   Georgesfrance's library (not read). Builds in about 15 s; axioms `propext`, `Classical.choice`,
   `Quot.sound`. Not proved: that `triad ![0, 4, 9]` is `BackbiteTriads.plr` (the same relation
   written two ways), nor that every cubic Cayley graph of a dihedral group by three reflections
   is a triad graph, nor that the gcd condition is the same as connectedness.

Neither proves the site's target, which is for all vertex-transitive graphs. Offering anything to
the site or to Gillibert needs the maintainer's go-ahead.

## What could be done next

- Lean: the link `triad ![0, 4, 9] = plr`; connectedness iff the gcd condition.
- The same snakes for other cubic Cayley graphs with a ring structure (any group with three
  involutions where two generate a subgroup whose cosets are joined cyclically by the third), and
  for degree 4: seventh chords on the Tonnetz-like graphs of four-note shapes.
- Hearsight: a figure of the three snakes on the Tonnetz, and the fair list as a practice plan
  ("play every move equally often").

## Not verified

The site's agents' results (all of them). That the theorem is new (search of one afternoon).
The Lean statement's match with the question was read, not proved. Alspach and Zhang's and
Alspach's papers were read by the bibliography search, not in this work.
