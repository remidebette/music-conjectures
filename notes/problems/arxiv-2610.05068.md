# Paths through every note or chord, linked by backbites (arxiv-2610.05068)

| | |
|---|---|
| Id | [arxiv-2610.05068](https://lefttosolve.com/p/arxiv-2610.05068) · source: A. Kazazi, "Connectivity of the reconfiguration graph of Hamiltonian paths", [arXiv:2610.05068](https://arxiv.org/abs/2610.05068) (4 October 2026) |
| Kind | open on the site, with a Lean statement that the site's review found mis-stated |
| Difficulty | 70/100 |
| Tag | B: the folded graphs of [mo-92966](mo-92966.md) (notes of a grid, triads of the Tonnetz) |
| State | brief now flags **`STATUS: ONLY A MIS-STATED VERSION WAS PROVED`** (PR #39195); genuine problem remains open pending a corrected statement in a GitHub issue. Chosen as the problem after mo-92966 |

## The question

A *Hamiltonian path* of a graph visits every vertex once. A *backbite* adds an edge of the graph
from an end u of the path to one of its vertices v, and removes the path's edge at v that makes
the result a Hamiltonian path again: the path is kept up to v and what followed v is walked
backwards. Are all the Hamiltonian paths of a graph linked by backbites?

What the paper states (v1, 10 pages):

- yes when the graph contains the square of a Hamiltonian path (a path together with the links
  between vertices two apart on it), within a number of moves quadratic in the number of vertices;
- hence yes when every vertex has at least ⌈(2n − 1)/3⌉ neighbours, and for the circulant graphs
  whose steps contain a and 2a for some a coprime to n;
- no in general, even for graphs that stay connected after removing many vertices;
- **conjectured** (Conjecture 7.8, p. 9): yes as soon as every vertex has at least n/2 neighbours.

Details:

- The move (p. 1; Observation 2.1, p. 3): on the path w₁ … wₙ, for k ≥ 3 with w₁wₖ an edge, add
  w₁wₖ and remove wₖ₋₁wₖ; the result is wₖ₋₁ … w₁ wₖ … wₙ, the other end stays, and the move can
  be undone. k = n is allowed (close the path into a cycle and open it elsewhere). A path and its
  reverse are one path; graphs are simple. `scripts/backbite.py` follows the same conventions.
- Reaching one path from another by backbites or by exchanges of one edge is the same question
  (p. 2).
- Theorem 1.1 (p. 2, proof pp. 3-6): a spanning squared path gives one group, within O(n²)
  moves. The proof brings every path to a Hamiltonian path of the squared path, then to one
  fixed path, the squared path having a single Hamiltonian cycle (Lemma 4.2, p. 5).
- Corollary 1.2 (p. 2, proof p. 6): minimum degree at least (2n − 1)/3; circulants with steps a
  and 2a, a coprime to n (the order 0, a, 2a, … is a squared cycle); random graphs.
- Failures (Section 7, pp. 7-9): graphs where no backbite is possible at all (both ends of every
  path are pendant vertices), and from them, for every n ≥ 8 and 1 ≤ m ≤ n/2 − 3, a graph of
  minimum degree and connectivity m with at least (n − 2m − 4)! groups (Theorem 7.1, p. 7);
  the ratio of minimum degree to n can approach 1/2 (Remark 7.7, p. 9).
- **Cayley graphs are not mentioned**; circulants appear only in Corollary 1.2. The question came
  from Monte Carlo moves on lattice polymers, where it is not known whether the moves reach
  every path (p. 1; acknowledgement, p. 9).

Tiny example: the 4-cycle 0, 1, 2, 3 has four paths (drop one edge). From 0-1-2-3 the end 3 is
next to 0: keep 0, walk the rest backwards: 0-3-2-1. All four are linked.

## Why it follows mo-92966 (our remark)

A Hamiltonian path is a spanning tree with exactly two leaves. A backbite is an exchange of one
edge between such trees: an edge is added at a leaf u, towards v, and one edge of the cycle it
closes is removed, the one at v. It is **not** a leaf exchange of `LeafExchange.lean` (`LeafEx`):
there the leaf loses its only edge and is hung elsewhere, here u keeps its edge and the vertex
after v becomes the new end. So `treeLike_iff_linked` says nothing here directly; what carries
over is the setting (spanning trees of the folded graph, moves that change one edge) and the
library's definitions. A leaf exchange applied to a path gives a path only when the leaf is hung
on the other end.

The graphs of mo-92966 are circulants: the folded graph of a note grid with steps p and q is the
graph on ℤ/n joining v to v ± p and v ± q (and v ± (p + q) for hexagonal pads).

- Steps (1, 2), square pads: steps a and 2a with a = 1, covered by the paper's theorem.
- **The Tonnetz, steps 3 and 4 on 12 notes: not covered.** No a coprime to 12 has a and 2a among
  ±3, ±4 (nor among ±3, ±4, ±7).
- **Hexagonal pads on 12 notes: each note has 6 = n/2 neighbours**, the exact boundary of the
  conjecture.

## In music

- **Our reading.** On the triads, a Hamiltonian path is a progression through all 24 major and
  minor triads, each once, every move a P, L or R. On the notes, it is a twelve-tone row whose
  successive notes are a third, a fourth or a fifth apart (square pads: thirds only). A backbite
  keeps the beginning and plays the ending in retrograde, where the last chord (or note) is one
  move away from the chord before the ending.
- **Established**: the cycle that alternates L and R passes through all 24 triads
  (R. Cohn, "Neo-Riemannian Operations, Parsimonious Trichords, and Their Tonnetz
  Representations", J. Music Theory 41 (1997) 1-66, p. 36); the graph of triads under P, L, R as a
  torus, the "chicken-wire torus", on which that cycle is named a Hamiltonian cycle (J. Douthett
  and P. Steinbach, "Parsimonious graphs", J. Music Theory 42 (1998) 241-263, pp. 246-249); its
  Hamiltonian cycles found by computer and classified (G. Albini and S. Antonini, "Hamiltonian
  cycles in the topological dual of the Tonnetz", MCM 2009, CCIS 38, pp. 1-10,
  [doi](https://doi.org/10.1007/978-3-642-02394-1_1): **62 cycles** (§3, p. 5), in eight classes
  under the 24 symmetries of the graph, whose group they prove dihedral of order 24 (Thm 2.9,
  p. 5; the classes pp. 6-7)); every connected cubic Cayley graph of a dihedral group has a
  Hamiltonian cycle (B. Alspach and C.-Q. Zhang, "Hamilton cycles in cubic Cayley graphs on
  dihedral groups", Ars Combin. 28 (1989) 101-108, Thm 3.1, p. 105), which covers the P, L, R
  graph of a note clock of any size when it is connected. On 12 notes, that the P, L, R graph is
  a Cayley graph of the dihedral group of order 24 and so Hamiltonian by this route is in
  G. Albini and M. P. Bernardi, "Hamiltonian graphs as harmonic tools", MCM 2017, LNCS 10527,
  pp. 215-226, p. 224.

## Computed here (`scripts/backbite.py`, enumeration; four rows since proved, see below)

| Graph | Vertices | Neighbours | Paths | Groups under backbites |
|---|---|---|---|---|
| 12 notes, steps 3, 4 (square pads) | 12 | 4 | 4 128 | 1 |
| 12 notes, steps 3, 4, 7 (hexagonal pads) | 12 | 6 | 311 592 | 1 |
| 12 notes, steps 1, 2 | 12 | 4 | 3 240 | 1 |
| 24 triads of 12 notes (P, L, R) | 24 | 3 | 5 640 | 1 |
| triads of 7, 8, 9, 10, 15, 16, 17, 19 notes | 14 to 38 | 3 | 364 to 86 640 | 1 each |
| every two-step note graph, 5 to 14 notes (81 graphs) | | 3 or 4 | | 1 each |
| 24 triads: Hamiltonian cycles | | | 62 cycles (as Albini and Antonini) | |

Paths are counted once whatever the end they are read from. The script's checks: 2 520 paths on
the complete graph of 7 points; the moves listed by reversing a tail agree with the moves listed
from the definition.

### A wider survey (`scripts/backbite_count.cpp`, enumeration, not proved)

One group under backbites in every case:

- every two-step note graph of 5 to 20 notes (248 graphs);
- every hexagonal-pad note graph (steps p, q and p + q, six different neighbours) of 7 to 13
  notes (35 graphs);
- every connected triad graph (any third and fifth) of the note clocks of 5 to 21 notes (585 graphs);
  on **24 notes**, the connected triad graphs fall into 11 kinds (the three steps of the chord
  round the note clock, up to multiplying the note clock by 5, 7, 11, ...), each with 48 triads and one
  group: between 13 872 paths (steps 1, 22, 1) and 1 916 928 (steps 1, 11, 12); the kind of
  third 9 and fifth 14 has 555 216. From the first path found, at most 29 to 35 moves;
- other graphs with the same symmetry at every vertex (`scripts/backbite.py`'s functions, a
  scratch run): the Petersen graph and the Coxeter graph, which have no Hamiltonian cycle (120
  and 8 400 paths), prisms, the cubes of dimension 3 and 4, grids on a torus up to 4 × 4, the
  Heawood, Möbius-Kantor, Desargues and dodecahedron graphs, the truncated tetrahedron and cube,
  the icosahedron, the cuboctahedron, the line graph of the Petersen graph, the Paley graph on 13
  points, two Cayley graphs of the permutations of 4 objects.

The distance to the first path found stays near the number of vertices: 10 moves for the 12
notes on square pads, 15 for the 24 triads, 25 for the 38 triads of 19 notes.

### Hamiltonian cycles as stations (`scripts/backbite.py --cycles`)

A path whose ends are neighbours is a Hamiltonian cycle with one edge left out; backbites from
one end to the other (the paper's k = n) move the missing edge round the cycle, so the n paths
of one cycle are always linked. The 24 triads have **62 Hamiltonian cycles**, hence 1 488 closed
paths among the 5 640, and every path is at most 4 backbites from a closed one (1 392 at one
move, 1 620 at two, 960 at three, 180 at four). The 62 is the number Albini and Antonini found
(MCM 2009, §3, p. 5); it also agrees with a count of Boland and Hughston. The 12 notes on square pads: 126 cycles, every path at most 2 moves
from a closed one.

A proof for a family of graphs could then have two halves: every path reaches a closed one, and
the cycles are linked to one another through paths. The Petersen and Coxeter graphs show the
first half cannot be the whole story (no cycle at all, still one group).

### A conjecture of ours

**On a connected graph whose symmetries move any vertex to any other (vertex-transitive), all
Hamiltonian paths are linked by backbites.** Supported only by the cases above; no proof idea.
**False as stated: see "Our conjecture is false" below, a cubic Cayley graph on
120 vertices with a stuck Hamiltonian path.** It stands only for the graphs named at the end of
this paragraph.
The paper's failures all rest on vertices unlike the others (pendant vertices, or two classes of
vertices), which such symmetry forbids. It would sit next to Lovász's question whether every
such graph has a Hamiltonian path at all (L. Lovász, 1969, Problem 11 in *Combinatorial
Structures and their Applications*, Gordon and Breach, 1970, p. 497; see K. Kutnar and
D. Marušič, Discrete Math. 309 (2009) 5491-5500, p. 5491; listed on Left to
Solve as `opg-hamiltonicity-of-cayley-graphs` for the Cayley case): this says
nothing on whether a path exists, only that those that exist are linked. Not searched in the
literature yet. The smaller statement for our graphs: note graphs (circulants) and triad graphs
(Cayley graphs of dihedral groups by three reflections).

## What others have done since the paper

Web searches. Everything below is what the pages found say of themselves.

- **The paper's Conjecture 7.8 is claimed proved**, with the Ore form (degrees of any two
  non-neighbours add up to at least n): Estereg, repository
  [`Estereg/math-results`](https://github.com/Estereg/math-results), folder
  `kazazi-backbite-conjecture`, November 2026, announced in
  [an issue of 28 November](https://github.com/the-arma-of-owl/kazazi-backbite-asymptotic/issues/1).
  Computer-assisted (a reduction to 3 304 finite cases), with Lean 4 and Mathlib theorems
  (`Kazazi.kazazi_conjecture_7_8`) said to use only the standard axioms. The page says itself:
  produced and reviewed by AI only, no human has checked it, nothing submitted. Its status file
  describes the Lean theorem as covering every finite graph with `card V ≤ 2 * degree v`, a
  path and its reverse counted as one, with no `sorry` and no `native_decide`. **Not built
  here.** The proof goes by induction on the missing edges, from the complete graph down: the
  step (taking one edge away keeps the paths linked) is cut into 3 304 finite cases, each
  settled by a derivation found by computer. The same folder leaves two stronger statements
  open: see "Two stronger statements" below.
- **An asymptotic form** (minimum degree at least (1/2 + γ)n, n large): E. Çam,
  [`the-arma-of-owl/kazazi-backbite-asymptotic`](https://github.com/the-arma-of-owl/kazazi-backbite-asymptotic),
  public since 26 November 2026, said formalised in Lean; also A. Garib (27 November, named
  there). The same page reports an **exhaustive check of Conjecture 7.8 up to 12
  vertices**, among them all 495 369 040 graphs on 12 vertices with minimum degree 6. Our
  hexagonal-pad note graph is one of those graphs, so that check (not ours, not verified)
  agrees with our count; and if the proof above holds, the hexagonal case is a corollary of it
  (our own kernel check of it, out of reach, is done: Theorem C).
- A preregistration by an automated worker,
  [trureturing issue 20137](https://github.com/the-omega-institute/trureturing/issues/20137)
  (22 October 2026): no proof; a reduction to linking the paths of any two Hamiltonian cycles;
  small exhaustive checks.
- R. Yonezu, "Exact backbite diameter of squared paths", v0.4, Zenodo
  doi:10.5281/zenodo.23548698 (22 October 2026): the exact diameter for the squared path for
  every n ≥ 10 (Theorem D, p. 1); AI-assisted and unrefereed by its own statement.
- Before the paper, near but not the same question: M. Kleer, V. Patel and F. Stroh,
  "Switch-based Markov chains for sampling Hamiltonian cycles in dense graphs", Electron. J.
  Combin. 27(4) (2020) P4.29, [doi](https://doi.org/10.37236/9503) (moves between cycles, not
  backbites); N. Bousquet and others,
  "Reconfiguration of spanning trees with degree constraint or diameter constraint",
  [arXiv:2201.04354](https://arxiv.org/abs/2201.04354) (Algorithmica 2023; the paper under
  study says it settles their open case of degree 2 for some graphs); Kazazi's own
  work on grids, [arXiv:2601.06749](https://arxiv.org/abs/2601.06749).
- **Our conjecture for vertex-transitive graphs: no trace found.** None of the pages above
  mentions vertex-transitive, Cayley or cubic graphs for backbites, and the searches for those
  words with "backbite" returned only work on Lovász's question (whether a Hamiltonian path
  exists), for example [arXiv:2606.09742](https://arxiv.org/abs/2606.09742) and
  [arXiv:2611.13415](https://arxiv.org/abs/2611.13415). The search is thin: a web
  search engine, no MathSciNet or zbMATH, no reading of the polymer-physics literature where
  the move comes from. "Not found" here is not "new".

### A second, deeper search (zbMATH Open and OpenAlex through their public APIs)

- zbMATH Open, "backbite": only Kazazi's two papers. "Hamiltonian path" with "reconfiguration":
  those and the work of R. I. Nishat, V. Srinivasan and S. Whitesides on rectangular grids
  (2019 to 2024), A. Takaoka, "Complexity of Hamiltonian cycle reconfiguration"
  (2018). "Hamiltonian path graph" (G. Chartrand, S. F. Kapoor, E. A. Nordhaus,
  1983; G. R. T. Hendry, 1987 to 1989) is another object: a graph on the vertices of G, not on its
  paths. Nothing joining backbites or rotations with vertex-transitive or Cayley graphs.
- OpenAlex found the closest work: **P. Wu and Q. Peng, "Two-ended Pósa rotations
  can get stuck in cubic Cayley graphs"**, Zenodo,
  [doi:10.5281/zenodo.24621623](https://doi.org/10.5281/zenodo.24621623), 28 November 2026
  For every t ≥ 0, a bipartite cubic Cayley graph on 120 + 36t vertices with a Hamiltonian
  cycle and a path on all vertices but one that no sequence of rotations at either end can
  extend; hence the backbite graph of the Hamiltonian paths **of the graph
  with that one vertex removed** is disconnected. Said verified in Lean 4; written with heavy
  use of an AI system, by the authors' own statement; no review. A second preprint of theirs,
  [doi:10.5281/zenodo.24621957](https://doi.org/10.5281/zenodo.24621957), is on repairing such
  paths in other cubic graphs (pentagonal truncations of cyclic Haar graphs with five offsets,
  10p vertices; Theorem 2, p. 2).
- **What it means for our conjecture.** It does not refute it: a vertex-transitive graph with
  one vertex removed is no longer vertex-transitive, and their stuck path is not a Hamiltonian
  path of the Cayley graph itself. But it removes our main reason to believe it. We argued that
  the known failures need vertices unlike the others; here rotations get stuck inside a cubic
  Cayley graph, at 120 vertices, well beyond the 48 our enumerations reach. The conjecture
  should now be read as open with a real chance of being false for large cubic graphs; the two
  theorems for the Tonnetz graphs are unaffected. A direct test on their 120-vertex graph is
  out of reach by enumeration.

### Wu and Peng's graphs, tested

The paper (5 pages): the graphs are
G_m = Cay(S₃ × ℤ/m, {(a, 0), (b, 1), (b⁻¹, −1)}) with a = (0 1), b = (0 1 2) (Theorem 1, p. 1;
how to rebuild them, p. 2). For m ≥ 20 there is a trapped path on 106 vertices; for m = 20 + 6t
the graph is bipartite and Hamiltonian with a trapped path on all vertices but one, and for
every vertex v the backbite graph of G − v has at least two groups (Corollary 2, p. 2). The
paper says **nothing on the Hamiltonian paths of G_m itself**; it asks whether larger moves
suffice on cubic vertex-transitive graphs (p. 5), and cites Kazazi (p. 2).

Tested here (`scripts/backbite_count.cpp edges ...`, the graph rebuilt from that description;
enumeration, not proved): the Hamiltonian paths of G_m itself are in one group for m = 1 to 7
(6 to 42 vertices; 30, 228, 468, 4 392, 15 390, 52 344, 160 818 paths). The number of paths
about triples with each step of m, so m = 20 is far out of reach of enumeration. (m = 8 and 9, run
later: 48 and 54 vertices, 574 992 and 1 390 608 paths, one group each.)

### Our conjecture is false: a stuck Hamiltonian path on G_20 (computed, then proved in Lean)

**On G_20 (120 vertices, 3 neighbours each, vertex-transitive) there is a Hamiltonian path from
which backbites reach only 676 Hamiltonian paths**, and the same path moved up one layer is not
among them. The path, the graph and every check are in `scripts/backbite_stuck.py` (about 1 s;
the reachable set is listed in full with the general backbite code of `scripts/backbite.py`, which
shares nothing with the search that found the path).

How it was found (our search; the idea of two halves joined at their roots is their Lemma 4).
Cut the graph into two bands of 10 layers. In one
band (60 vertices), list the paths through all its vertices that start at a given vertex of a
border layer, and group them under backbites at the other end only. A group is *closed* when no
path of it has that end in a border layer: then the end only ever has neighbours inside the
band. Bands of 2 to 9 layers have no closed group (2, 3, 6, 23, 48, 130, 326, 759 rooted paths).
**A band of 10 layers has 1 878 rooted paths in 196 groups, two of them closed, of 26 and 30
paths; 11 layers: 4 479 paths, 428 groups, three closed (26, 26, 32).** Two closed halves, one
per band, with adjacent roots, make a Hamiltonian path of G_20 whose two ends never leave their
bands: 26 × 26 = 676 paths, the ends staying in layers 1 to 6 and 13 to 18.

What this does and does not say:

- The conjecture of ours above is false as stated. The same construction should give stuck
  paths on G_m for every m ≥ 20 (bands of 10 and more layers; only m = 20 was assembled).
- It does not touch our own graphs: the note graphs (circulants) and the triad graphs (Cayley
  graphs of dihedral groups by three reflections) are all in one group as far as computed, and
  two are proved. G_m is neither: its group S₃ × ℤ/m is long and thin, which is what lets a band
  hold a path prisoner. As a graph, G_20 is the generalized Petersen graph GP(60, 19) (Wu and
  Peng, p. 2, for every m = 20 + 6t; checked here by a graph isomorphism test), and it is not
  isomorphic to any cubic Cayley graph of the dihedral group of order 120 by three reflections
  (checked here by computer: through a vertex, G_20 has 8 cycles of length 8, 20 of length 10
  and none shorter, and no such graph has these numbers). What separates the two kinds is now the question.
- **Proved in Lean** (`MusicConjectures/Paths/BackbiteStuck.lean`): the path `stuckPath` and its
  translate `movedPath` are Hamiltonian paths of `G20` and not linked (`not_linked_stuck`), so
  `¬ BackbiteLinked G20`; with `G20` connected and its left translations acting transitively,
  `not_vertexTransitiveConjecture`. The proof is an invariant, not the list of 676 paths: every
  reached path splits at the edge between vertices 118 and 0 into a half from a list of 26 in each
  band, each half closed under backbites at its free end (whose neighbours all lie in the half),
  checked by `decide +kernel`; the translate does not split so. Data printed by
  `scripts/backbite_stuck.py --lean`. About 40 s and 7.6 GB peak on the Windows PC.
- Not searched: whether Wu and Peng or others have published this for Hamiltonian paths since
  28 November 2026.

### The sources (PDF pages)

None of them states, proves or refutes the
statement for vertex-transitive graphs, and none mentions vertex-transitive or Cayley graphs.

- Kleer, Patel and Stroh (2020): moves between Hamiltonian *cycles* (p. 2); with minimum degree
  at least n/2 + 7, exchanges of at most 10 edges link all cycles (Theorem 3.1, p. 7). Nothing
  on paths.
- Bousquet and others (Algorithmica 85, 2023; pages of arXiv:2201.04354): deciding whether two
  spanning trees of maximum degree d are linked by edge exchanges is PSPACE-complete for d ≥ 3
  (Theorem 2, p. 4); d = 2, our Hamiltonian paths, is left open (p. 29). Complexity only.
- Kazazi's thesis (arXiv:2601.06749): on the ladder m × 2 backbites alone link all Hamiltonian
  paths (Proposition 5.5, p. 134); a polyomino of two offset 4 × 4 squares where they do not
  (Example 6.9 and Fig. 6.3, pp. 195-196); frozen Hamiltonian cycles on a cylinder and a torus for
  another move (Examples 6.10-6.11, p. 196). No statement on backbites on a torus.
- R. Oberdorf, A. Ferguson, J. L. Jacobsen and J. Kondev, Phys. Rev. E 74 (2006) 051801
  (pages of arXiv:cond-mat/0508094): no general proof that backbites reach every walk (p. 5);
  checked on open square grids 3 × 3 to 6 × 6 (Fig. 4 and text, p. 5); no test on a torus (they
  remark that periodic boundaries would remove an edge effect, p. 4). M. L. Mansfield, "Monte
  Carlo studies of polymer chain dimensions in the melt", J. Chem. Phys. 77 (1982) 1554-1559,
  [doi](https://doi.org/10.1063/1.443937): the backbite is one of three moves, an end attack
  made inside one chain (p. 1555, Fig. 1(c)); nothing on whether the moves reach every
  configuration. Our survey above does test
  small tori: the two-step note graphs are square grids on a torus, the hexagonal-pad ones
  triangular grids on a torus.
- Estereg's write-up: the Lean statement of `Kazazi.kazazi_conjecture_7_8` is, for a finite
  simple graph, "number of vertices ≤ twice every degree implies any two Hamiltonian paths are
  linked", with moves at both ends and reversal; it matches Conjecture 7.8 (not checked by us).
  Certificates for 3 304 cases; the crossing lemma from E. Flandrin, H. Li and J. Shu, Discrete
  Math. 307 (2007). Circulants appear once (minimum degree ⌈n/2⌉, 10 to 14 vertices, all linked).
- Çam's write-up: beyond the results above, lists of small graphs whose Hamiltonian paths are
  not all linked: for 10 to 13 vertices they all have a vertex of degree at most 2, at 14
  vertices at most 3; none is said to be regular. A check worth running on its data file:
  is any of them regular or vertex-transitive?
- Yonezu: the exact diameter for the squared path; not a symmetric graph.

So for vertex-transitive graphs with at least n/2 neighbours the statement follows from the
degree results (if those AI-only proofs hold), and for circulants with steps a and 2a from
Kazazi; everything else on the symmetric side is untouched by these sources.

What this changes: the degree conjecture is crowded and probably closed, so it is not where to
work. What stays ours is the symmetric side, which nobody seems to look at: graphs of small
degree (3, 4) where the degree condition says nothing, the Tonnetz graphs among them, proved
here for the 24 triads and the 12 notes by thirds.

## For Hearsight

- **Figure**: the 24 triads on the Tonnetz with a progression drawn through all of them; tap the
  last chord's neighbour to backbite and hear the ending reversed. The same on the pads for a
  row of 12 notes. Not started; to be heard before anything is said about how it sounds.
- **24 notes**: the question is the same on any note clock; first counts in the wider survey above.

## Proved in Lean

No `sorry`, no `native_decide`; axioms propext, Classical.choice and Quot.sound (`#print axioms`).
The move and its conventions are Kazazi's (p. 1, Observation 2.1 p. 3); the Lean wording and the
proofs are ours.

- **Definitions** (`MusicConjectures/Paths/Backbite.lean`): a Hamiltonian path as a list (`IsHamPath`,
  matched to Mathlib's Hamiltonian walks by `isHamPath_iff_walk`), the backbite at the first vertex
  (`BackbiteAt`, the paper's k ≥ 3 with k = n allowed), a move being a backbite or reading the path
  the other way (`Move`), and `BackbiteLinked G`: any two Hamiltonian paths are joined by moves.
  Moves keep paths Hamiltonian and can be undone (`Linked.symm`); the property passes along
  isomorphisms (`BackbiteLinked.iso`).
- **Theorem A** (`MusicConjectures/Paths/BackbiteTriads.lean`, `backbiteLinked_plr`): backbites link all
  Hamiltonian paths of the 24 triads under P, L, R (major on r joined to minor on r, r + 4, r + 9).
  Counts proved too: 5 640 paths (`card_hamPaths_plr`, 11 280 lists read both ways) and 1 488 with
  their ends joined (`card_endsJoined_plr`); the **62 Hamiltonian cycles** (the number found
  by computer by Albini and Antonini, MCM 2009, p. 5) are proved since (`BackbiteCycles.lean`,
  `card_hamCycles_plr`; below).
- **Theorem B** (`MusicConjectures/Paths/BackbiteNotes.lean`, `backbiteLinked_thirds`): the same for the
  12 notes joined by steps 3 and 4 (Mathlib's `circulantGraph {3, 4}` on `ZMod 12`); 4 128 paths
  (`card_hamPaths_thirds`) and 1 512 with their ends joined (`card_endsJoined_thirds`); the
  **126 Hamiltonian cycles** proved (`card_hamCycles_thirds`).
- **How** (`MusicConjectures/Paths/BackbiteCheck.lean`, `linked_of_cert`): an enumerator proved complete
  lists the Hamiltonian paths ending at one vertex (470 for the triads, 688 for the notes); the
  24 transpositions and inversions, checked to be symmetries, move every path onto one of them; a
  tree of backbites links each listed path to the image of a root by a symmetry, and short chains
  bring the images of the root back to it. The certificate is printed by
  `scripts/backbite_cert.py` and checked by the kernel (`decide +kernel`); nothing in it is
  trusted. Build on the Windows PC: about 1½ min for the triads module and 1 min for the notes
  module (with the counts), about 2½ min of wall time added to `lake build` (the two run side
  by side).
- **Theorem C, hexagonal pads (steps 3, 4, 7), proved** (`BackbiteHex.lean`,
  `backbiteLinked_hex`; method in `BackbiteKeys.lean`, `linked_of_keys`). The first try, with the
  certificate above, reached 40 GB of memory after 38 min and was stopped (51 932 paths end at one
  note). The new certificate lists no path: the kernel runs the enumerator itself from 30 seeds
  (the paths of 3 vertices ending at the note 0), one `decide +kernel` per seed; each path finds
  its witness (depth and move) in a search tree keyed by the path read as a number in base 12.
  Printed by `scripts/backbite_keys.py`. Cost on the Windows PC: three check modules of 10 seeds,
  built side by side, about 3.5 min each and at most 6.9 GB per process (21.2 GB in all); 3.9 min
  of wall time. It has its own target (`lake build BackbiteHex`), outside the default build.
- **Hamiltonian cycles counted** (`HamCycles.lean`, `card_hamCycles`; `BackbiteCycles.lean`):
  `hamCycles G` is the set of edge sets of closed Hamiltonian paths (3 vertices at least), and its
  size is the number of distinct sorted edge codes of the closed paths ending at one vertex,
  computed by the kernel: **62** for the 24 triads (`card_hamCycles_plr`), **126** for the 12
  notes by thirds (`card_hamCycles_thirds`); about 30 s.
- **PaperLib first** (`Backbite.lean`): `isHamPath_iff_isPathList` matches our Hamiltonian paths to
  PaperLib's `SimpleGraph.IsPathList`, and `backbiteAt_iff_posaRotateList` says a backbite is
  PaperLib's `posaRotateList` read from the other end; `IsHamPath.backbite` and
  `isHamPath_iff_walk` are now proved through PaperLib's lemmas (`isPathList_posaRotateList`,
  `IsPathList.exists_walk`, `Walk.IsPath.isPathList_support`). Our own
  definitions stay, as the certificates compute with them.
- **Our vertex-transitive conjecture refuted** (`BackbiteStuck.lean`,
  `not_vertexTransitiveConjecture`): see "Our conjecture is false" above.
- **Hamiltonian cycles that differ by few edges** (`BackbiteRings.lean`, `BackbiteNear.lean`): at
  most three edges in any graph, at most four with the crossing property, and an example on 12
  vertices with four edges and no link: see "Two cycles that differ by few edges" below.
- **The reduction to one common stretch** (`BackbiteGrow.lean`): if every common stretch of a linked path and
  a Hamiltonian cycle can grow, the path is linked to the cycle; a stretch grows when a linked path that
  contains it has joined ends, or a crossing that does not cut it; so a stretch of one vertex always
  grows when every linked path has a crossing. See "A candidate for the decreasing
  quantity" below.
- **The reduction to a tightest pair** (`BackbitePair.lean`): all Hamiltonian paths are linked exactly when there is
  no pair of unlinked classes with a longest common stretch; with the crossing property, every crossing of
  such a pair cuts that stretch. See "Both classes of paths moving" below.
- **Two steps may be exchanged, and up to five** (`BackbiteExchange.lean`, `BackbiteJoints.lean`): with the crossing property, two
  Hamiltonian paths that differ by at most five steps are linked; and the crossing statement follows from one step of an induction
  on the number of joints, which is proved for 4, 5 and 6 joints and open from 7 on. See "Two steps may be exchanged" below.
- **A weaker statement, for graphs of any size** (`BackbiteSpread.lean`): the crossing property and one Hamiltonian cycle that serves as a
  hub link all Hamiltonian paths; with at most 8 vertices the crossing property is enough. See "A weaker statement" below.
- **Open statement** (`Backbite.lean`, a definition of a proposition, not proved):
  `KazaziConjecture` (Conjecture 7.8, p. 9: minimum degree at least n/2).

## Two stronger statements, tested here to 10 vertices (`scripts/backbite_strong.cpp`)

The degree condition of Conjecture 7.8 has two well-known consequences. Each alone is a
weaker hypothesis, and the author of the proof above asks whether it is enough (folder `kazazi-backbite-conjecture` of
[`Estereg/math-results`](https://github.com/Estereg/math-results)); both are open.

- **Crossing.** Call a crossing of a Hamiltonian path w₁ … wₙ an index i with w₁ next to
  wᵢ₊₁ and wₙ next to wᵢ: the two ends are neighbours, or one backbite makes them so. The
  hypothesis: *every* Hamiltonian path has a crossing. When the degrees of the two ends add up
  to at least n a crossing exists by counting (the argument of Ore's theorem: O. Ore, "Note on
  Hamilton circuits", Amer. Math. Monthly 67 (1960) p. 55), so Dirac's and Ore's conditions
  give it. Proved in Lean (`MusicConjectures/Paths/BackbiteCrossing.lean`:
  `crossingProperty_of_ore`, `crossingProperty_of_dirac`), with the 12 notes on hexagonal pads
  as a case (`crossingProperty_hexNotes`: six neighbours, half of the notes). Whether the
  crossing property links the paths stays open. Also proved there: under the crossing property,
  it is enough to link the paths with joined ends, that is, the Hamiltonian cycles with one edge
  left out (`backbiteLinked_iff_endsJoined`), and all the paths left by one cycle are linked
  (`linked_of_isRotated`, `linked_of_isRotated_reverse`).
- **Closure.** The hypothesis: the closure of the graph is complete (J. A. Bondy, V. Chvátal,
  "A method in graph theory", Discrete Math. 15 (1976) 111–135: join two non-neighbours whose
  degrees add up to at least n, again and again). Dirac's and Ore's conditions give it in one round.

Asked in both cases: are all Hamiltonian paths linked by backbites?

What the program finds, on every connected graph of each size (nauty's `geng`; for 10
vertices the 2-connected graphs with degrees at least 2, which loses no graph with either
hypothesis, since both give a Hamiltonian cycle):

| vertices | graphs with a Hamiltonian path | Dirac | Ore | complete closure | crossing | not linked, among the last two |
|---|---|---|---|---|---|---|
| 5 | 18 | 3 | 5 | 7 | 7 | 0 |
| 6 | 91 | 19 | 21 | 45 | 32 | 0 |
| 7 | 734 | 29 | 68 | 352 | 113 | 0 |
| 8 | 10 030 | 424 | 503 | 5 540 | 730 | 0 |
| 9 | 248 427 | 1 165 | 4 942 | 157 016 | 6 274 | 0 |
| 10 | 9 707 466 (of 9 743 542 read) | 108 376 | 128 361 | 8 298 805 | 145 343 | 0 |

So **no counterexample to either statement up to 10 vertices**. The author's own pages report
the crossing statement to 9 vertices and a part of 10, and the closure statement to 8; the
crossing counts to 9 above agree with theirs. One program, no second implementation: the
only guards are that agreement and the Dirac and Ore columns never failing, as the proved
conjecture demands. About ten hours of one core for 10 vertices; 11 vertices (about a
thousand million graphs) is out of reach of this program as written.

### Past 10 vertices: chosen graphs, no counterexample

All graphs on 11 vertices are too many for the program, so three kinds of graphs were chosen
where a counterexample seemed most likely. In each, backbites link all Hamiltonian paths of
every graph that has either hypothesis.

- **Regular graphs of degree under n/2** (`geng -c -dk -Dk`): every connected one with 11
  vertices (degree 4), 12 (degrees 3, 4, 5), 13 (degrees 4, 6) and 14 (degrees 3, 4, 5),
  3 936 440 graphs. Their closure adds no edge. Only 25 have the crossing property (4 and 1
  on 12 vertices for degrees 4 and 5, 1 on 13 for degree 6, 1, 14 and 4 on 14 for degrees
  3, 4, 5): the property is rare under Dirac's bound, and is not kept when edges are added.
- **Symmetric graphs of degree under n/2** (`scripts/backbite_strong_samples.py symmetric`):
  the connected note graphs of the note clocks of 11 to 15 notes, every set of steps, and the
  Cayley graphs of the dihedral groups of order 12 and 14 by any reflections and rotations
  (the chord graphs and their kin): 492 graphs with a Hamiltonian path, 107 of them with
  the crossing property. So the crossing statement does say something about vertex-transitive
  graphs of small degree, where our own wider conjecture failed; on these 107 it holds.
- **Graphs with as few edges as a hypothesis allows.** From the complete graph, edges are
  taken away in a random order while the hypothesis stays. Complete closure
  (`backbite_strong_samples.py closure`): 30 000 samples each on 11, 12 and 13 vertices,
  3 000 on 14, 2 000 on 15, 500 on 16; none of them has the crossing property, so the two
  statements do not follow from one another on these. Crossing
  (`scripts/backbite_crossing_minimal.cpp`): 2 000 samples on 11 vertices, 300 on 12, 14 on
  13; every one of them has a complete closure, and most satisfy Ore's condition (1 313, 221
  and 11), where the proved conjecture already applies.

Samples are random and not sorted up to isomorphism: this is a search, not a census.

**On the music graphs** (`scripts/backbite_crossing.py`): the hexagonal pads have the crossing
property (steps 3, 4, 7: degree 6 on 12 notes, so by the count above; the program finds a crossing on each of
the 311 592 paths). The other two do not: 744 of the 4 128 paths of the 12 notes by thirds
have no crossing, and 2 760 of the 5 640 tours of the 24 triads. Their degrees (4 and 3) are
too small for the closure to add any edge. So Theorems A and B above (triads and thirds,
linked) follow from neither statement, nor from the conjecture: they are results about
sparse symmetric graphs, where our wider conjecture failed on 120 vertices. Musically: on the
hexagonal pads, any row of the 12 notes is at most one backbite away from a row that closes
into a loop; on the square pads and among the chords, some rows and tours are further.

### The closure step (`scripts/backbite_closure_step.cpp`, enumeration, not proved)

The proof found elsewhere goes from the complete graph down, one edge at a time. The same
plan under the closure hypothesis asks for this step: u and v are not adjacent in G,
deg u + deg v is at least n, and backbites link all Hamiltonian paths of G + uv; are those of
G linked? Along the chain of graphs from G to its complete closure, every graph is
Hamiltonian (Bondy and Chvátal, same paper), so the step is only needed for Hamiltonian G.

| vertices | graphs tried | paths not linked | of these Hamiltonian | pairs u, v tried | step fails |
|---|---|---|---|---|---|
| 7 | 853 connected | 43 | 0 | 24 | 2 |
| 8 | 11,117 connected | 630 | 0 | 490 | 16 |
| 9 | 261,080 connected | 12,269 | 0 | 11,367 | 272 |
| 10 | 9,743,542 two-connected | 12,203 | 267 | 211 | 0 |

(Up to 9 vertices the pairs are tried on every graph whose paths are not linked; at 10
vertices only on the Hamiltonian ones.)

- Without a Hamiltonian cycle in G the step fails, first on 7 vertices (graph6 `F?zew` and
  `F?zmw`, u = 2, v = 6). None of the 290 failing graphs is Hamiltonian, and none has the
  crossing property, with or without the new edge; most have a cut vertex.
- No Hamiltonian graph on 9 vertices or fewer has two Hamiltonian paths that backbites do
  not link (every connected graph enumerated). The first appear on 10 vertices: 267 graphs.
- On those 267 graphs the step holds: 211 pairs, and in each the paths of G + uv are not
  linked either.

The 267 graphs are all of one kind (listed with the script's `list` option). Each has 13 to
23 edges and exactly four vertices of degree 2; its Hamiltonian paths fall into two groups,
and the small group has exactly four paths, whose ends are those four vertices. The reason
is a pocket at each end: two vertices a and a' of degree 2 share a neighbour h, and the path
reads a, ..., a', h, .... The only backbite at the end a joins a to h and turns the stretch
before h around, which makes a' the end; the only backbite at a' goes back. With such a
pocket at both ends, the path can reach three others and no more. None of the four has a
crossing. A pocket needs at least two vertices between a and a' in a graph with a
Hamiltonian cycle (with one, that vertex, a, a' and h would close a cycle of length four),
so two pockets need ten vertices: this is why nothing appears below.

So a proof of the closure statement along this plan needs the step for Hamiltonian graphs
only, and the search gives no example against it up to 10 vertices. It is tested on few
graphs (the 267), since below 10 vertices there is nothing to test.

### Two cycles that differ by few edges (proved in Lean)

The crossing statement asks to link any two Hamiltonian cycles of a graph with the crossing
property. Proved (`MusicConjectures/Paths/BackbiteNear.lean`), for cycles that differ by few edges
(as many edges are then in one and not the other as the reverse):

| edges that differ | hypothesis on the graph | linked | declaration |
|---|---|---|---|
| at most 3 | none | yes | `linked_of_card_sdiff_le_three` |
| 4 | none | not always: a graph on 12 vertices | `exists_not_linked_of_card_sdiff_eq_four` |
| at most 4 | crossing property | yes | `CrossingProperty.linked_of_card_sdiff_le_four` |
| 5 or more | crossing property | open | |

The one-step link of two cycles (one Hamiltonian path a backbite away from each) is
`linked_of_common_backbite`.

**How.** Fix the second cycle, the *loop* D. A *joint* of a path is a step of it that is not an
edge of D; a path without joints is D with one edge left out.

1. *Descent* (`IsLoop.descent`, no hypothesis). The first vertex s of a path has a neighbour y in D
   that is not the second vertex. The backbite from s to y removes the step p y before y. If p y is
   a joint, there is one joint fewer. If not, the stretch from s to y is a *ring*: y is next to both
   s and p in D. The same at the other end. When the two stretches overlap, two backbites, or a
   rotation, remove a joint. So a path that cannot be improved this way starts with a ring, ends
   with a ring, and the two are disjoint. A ring without a joint would be all of D, so each has one,
   and the path leaves each ring by a joint: at least three joints.
2. *Three joints* (`IsLoop.exists_linked`). Nothing lies between the rings and each has one joint.
   Either D goes round them in the order of `Rings`, or one backbite puts them in that order
   (`IsLoop.of_crossed`), or removes a joint.
3. *The walk* (`Rings.linked`). The path reads S₂ S₁ T₁⁻¹ T₂⁻¹ (⁻¹: backwards), with S₁S₂ and T₁T₂
   the rings. Backbites along the edges of the path and D may get nowhere, but the path has a
   crossing. If it cuts S₂, the part of S₂ before the cut goes to the end of S₁, and one vertex goes
   from T₂ to T₁. If it cuts between S₁ and T₁, one vertex goes from S₂ to S₁. If it cuts inside S₁,
   ten moves on blocks lead to D at once. The other half is the same read backwards. So |S₂| + |T₂|
   goes down until one is empty, and then a few moves lead to D.

The proof uses crossings only on the paths linked to the first one (`linked_of_joints_le_three`).

**The example with four edges.** The cycle 0 1 … 11 with the chords 2–9, 5–0, 8–3, 11–6, and the
cycle 9 10 11 6 7 8 3 4 5 0 1 2. From the first, backbites reach 24 paths and no path of the second
(kernel check). The
[trureturing issue](https://github.com/the-omega-institute/trureturing/issues/20137) named above
gives an example of two cycles not linked on 16 vertices, of minimum degree 2.

**Near it.** The README of the same folder of `Estereg/math-results` studies pairs of Hamiltonian
*paths* that differ by at most three edges, in graphs with Dirac's or Ore's condition (its
statement (L3)), and says it is proved in Lean there. The table above is about *cycles*, without a
condition on degrees. Its lemma on turning one block of a path (PROOF.md, §9.3) is, by its §9.1, the
place where crossings of end pairs alone were not enough for its automatic prover.

### The forced search and the general case (computed, not proved)

Local form of the crossing statement, **(L)**: P is a Hamiltonian path and D a Hamiltonian cycle of
a graph, and *every path linked to P* has a crossing; then P is linked to a path of D. (L) gives the
crossing statement. It is open, and no counterexample was found. (L) asks for the cycle D: without
one it fails on 12 vertices, on the 12-cycle with the chords 0–5, 0–7, 1–6, 3–9, 6–11, where the
72 paths linked to the cycle all have crossings and two groups of 4 paths, with no cycle, stay apart.

- **Sparse graphs** (`scripts/backbite_chords.cpp`): every cycle with c chords, for 6 to 14 vertices
  and c ≤ 4; 15 and 16 vertices, c = 4; 7 to 16, c = 5; 7 to 14, c = 6; 7 to 10, c = 7; 7 to 9, c = 8;
  8, c = 9 and 10. The largest runs read 8 051 001 graphs (16 vertices, 5 chords; 141 740 with the
  crossing property) and 26 951 912 (14 vertices, 6 chords; 75 739). No counterexample.
- **Long gaps** (`scripts/backbite_gaps.cpp`): to 25 vertices, 3 to 7 chords with the gaps between
  chord ends taken from short lists (172 288 graphs with 4 chords and gaps 0 to 3; 19 073 851 with 5
  chords and gaps 0 to 3; 46 402 776 with 6 chords and gaps 0, 1, 3). No counterexample, and no
  Hamiltonian cycle out of reach when all the paths reached have crossings.
- **Forced search** (`scripts/backbite_lazy.cpp`): start from the edges of P and D alone; when a
  linked path has no crossing, try each crossing it could have, and add its two edges. Every branch
  ended by an improvement, so by this program (L) holds when P is a cycle that differs from D by at
  most 5 edges on 12 to 20 vertices, 6 on 12 to 18, 7 on 12, 16 and 17, and at most 7 on 7 to 11
  vertices. Four edges were run to 21 vertices, and are now proved. The number of forced crossings
  in a row grows with the length of the common stretches (18 for four edges on 21 vertices), so a
  proof needs a quantity that decreases along a walk (see the next section).

- **A walk that forgets** (`scripts/backbite_walk.cpp`): the walk of step 3 above keeps only the
  path and D after each crossing, and drops the chords met before. Does such a walk always end? Give
  rank 0 to a path that backbites along its own edges and those of D improve, and rank r to one with
  a linked path all of whose crossings lead to ranks under r. Counting the paths up to the symmetries
  of D, **every stuck path met has a rank**: with 3 joints on 10 to 22 and 24 vertices (688
  stuck paths on 24, ranks to 4), 4 joints on 11 to 20 (5 420 on 20, ranks 1 and 2), 5 joints on 12
  to 16 (6 630 on 16, all of rank 1) and 6 joints on 14 (854, all of rank 1). With 4 joints
  and stretches of 3 to 5 vertices all of one length, there are ten kinds of stuck paths, and at each
  one only four paths are linked, the four openings of the two rings; for seven kinds one opening makes
  every crossing improve at once, to 5 vertices a stretch, and for the other three a few crossings
  need a second step.

**What was tried for more edges, and where it breaks.**

- *One backbite, or one cycle, at a time.* Going from a cycle to a cycle nearer to D fails on 12
  vertices (the example above): crossings must be used more than once.
- *The two rings with nothing between them.* Each ring can be opened at either of the two
  neighbours of the vertex where the path leaves it, which gives four paths. For every stuck path on
  14 and 16 vertices with 3 joints, 13 to 16 with 4 and 13 to 15 with 5, one can choose the opening so
  that all crossings go the same way round the rings. No reason was found why such a choice always
  exists when a ring has several joints.
- *Something between the rings.* On 14 to 18 vertices with 4 joints and 14 to 16 with 5, one of the
  four openings makes every crossing lead to an improvement at once. This fails for 6 stretches of 4
  vertices (24 vertices, three rings in a chain): in the opening looked at, 4 of the crossings do
  not. The forced search still ends there, after 3 crossings in a row.
- *Ore's condition as a step.* A Lean proof under Ore's condition exists in the outside repository
  (not built here), so it was not done again. It uses crossings between
  *any* two suitable vertices, not only the two ends of one path, so it does not carry over as it
  stands; the same pages leave the crossing statement open.

**What a proof needs.** A quantity for a path with any number of joints that every crossing lowers,
in one opening of the rings at least. The ranks above say that one exists for the sizes run; the next
section gives a candidate for it.

### A candidate for the decreasing quantity: one common stretch grows (reduction proved, growth computed)

**(E)** P is a Hamiltonian path and D a Hamiltonian cycle of a graph, every path linked to P has a
crossing, and A is a stretch of P that is also a stretch of D, as long as possible. Then P is linked to
a path that contains A and the next edge of D at one of its two ends.

(E) gives (L), so the crossing statement: apply it again to the longer stretch until it is all of D but
one edge. This is proved in Lean, with (E) as a hypothesis (`Paths/BackbiteGrow.lean`,
`IsLoop.linked_of_grows`, `linked_of_grows`); (E) itself is open. Nothing is lost: if P is linked to the
paths of D, one of them contains A and the next edge. The quantity that decreases is the number of
vertices out of one stretch. The number of joints may go up on the way; that is why a count of joints
did not work.

- **Sampled** (`scripts/backbite_stretch.cpp`): 1 196 000 random P and A, on 12 to 30 vertices with 4 to 9
  stretches, asking for the next edge at one end of A given in advance, with every crossing tried.
  (E) never failed. The edges of P and D alone were enough for about 98 in 100, one crossing for all
  the others but 7, and two in a row for these 7. By smaller scratch runs, the sum of the squares of the
  stretch lengths fails as a quantity (4 stretches on 30 vertices), and the sorted list of the lengths,
  longest first, does not.
- **Only a crossing inside A can block** (proved in Lean, `IsLoop.grow_of_endsJoined` and
  `IsLoop.grow_of_crossing`). Suppose that P is linked to a path whose ends
  are joined, so to a cycle C, and that A is a stretch of C. Let a be an end of A, w its neighbour on C
  out of A, and v its neighbour in D out of A. Open C between a and w: the path starts at a, with A
  first. The backbite from a to v adds the edge av and removes an edge of C at v, which is not in A. So
  (E) holds. A crossing of a linked path that contains A gives such a cycle unless its two edges meet A in
  the middle.
- **Finitely many cases** (`scripts/backbite_prove.cpp`, `scripts/backbite_check.cpp`, `scripts/backbite_cases.h`).
  Take, among the paths linked to P that contain A, one with the fewest joints. Its ends are not joined
  in D, and each end has a neighbour in D further along the path, reached by a step of D (otherwise one
  backbite, or one cycle opened at a joint, removes a joint). Name the two ends, these two neighbours, the
  ends of A and the vertices next to them, and leave the rest as pieces of unknown length. Up to turning
  the path round there are 213 such pictures, for every size of graph. By the step above only a crossing
  that cuts A matters: fix one end of A, and choose the path and its crossing so that the part of A from
  this end to the cut is as short as possible. With the place of the cut and the choice of the end, 880
  pictures. A picture is closed by a tree of questions (where does this linked path have its crossing?
  which is the next neighbour of this vertex in D? where is the first joint of this piece?), when in every
  case the known edges are enough to close a cycle through A, to remove a joint, or to cut A nearer to
  the fixed end.
- **State**: 823 of the 880 pictures are closed, by 67 930 questions with 789 478 cases (820 of them by 14 796
  questions, the last three after up to 20 minutes each). The other 57 are
  open; the search did not end on them, which is not a counterexample. The checker goes through every
  line again, and replays the trees on random examples, where the true answer was always among the
  cases. It shares the code that lists the cases with that search.
  Replayed also with a separate test of every claimed win (scratch program), on 460 000 random games: no false win, no
  missing case. A second search with its own code
  (`scripts/backbite_worlds.cpp`) finds the same 880 pictures and closes 817 of them, all among the 823, by
  about 7700 lines (the count changes a little from run to run) that the checker accepts. With the shorter side of A (the
  vertices before it, or those after it) in place of the cut, 200 of the 213 were closed.
- **How many paths are needed** (`scripts/backbite_game.cpp`, an exact game on small cases: we name a
  linked path, an opponent says where its crossing is). All orders and directions were tried, for 4 and
  5 stretches (A of 2 to 4 vertices, the others of 1 to 3), for 6 (A of 4, the others of 1 to 3; A of 2 to 6,
  the others of 3; all of 4) and for 7 (A of 4 or 5, the others of 3). The stretch always grew.
  With 4 or 5 stretches, one path that contains A is enough when it is well chosen.
- **Paths that contain A are not always enough.** Smallest case found, on 18 vertices; the
  clearest one has 19: P = 0, 1, ..., 18, A = 3..6, and D
  has the edges 0-6, 2-9, 3-15, 7-12, 10-16, 13-18 out of P. Let the crossing of P cut A between 5 and 6
  (new edge 5-18), and that of the path that ends at 14 instead of 18 also (new edge 5-14). Then these two are the only
  linked paths that contain A, both have a crossing, and A has not grown. So "two linked paths with the
  same stretch, each with a crossing that cuts it, make it grow" is false. This is not a counterexample to
  (E): the graph has linked paths with no crossing, and one of them, 2 1 0 6 7 ... 14 5 18 17 16 15 3 4, which
  breaks A, makes A grow wherever its crossing is.
- **One path that breaks A was then enough** in every position of the runs above where the paths that contain A ran out.
  Whether this holds in general is open. In 248 of the 259 such positions counted (6 and 7
  stretches, the others of 3 vertices) an end of P is joined in D to an end of A; 17 of the 57 open pictures
  are of this kind, so this explains only a part of them.
- **The kind where the first vertex s of P is joined in D to the last vertex r of A: where the argument stops.** Write
  P = X A Y, with X from s to the vertex x before A = l..r. In the 19-vertex case, the crossing of P and the four
  edges 0-6, 3-15, 2-9, 10-16 of D are enough for the rescue. The last three form a ring of three joints through the
  joint (x, l). The simplest ring has two joints: a second joint (u, v) of P, v after u, with x-u and l-v in D. Suppose
  that the crossing of P cuts A. If (u, v) is after A, and X has one vertex, or u is next to A, or v is the last vertex of P,
  then A grows on these edges alone, for every length of the parts (scratch program: backbites along the known edges, the
  parts left as pieces of any length; not a Lean proof). In the general position it does not: on 15 vertices
  (A = 2..7, edges 0-7, 1-10, 2-11 and the crossing edge 14-6), our strategy named up to six further paths before A grew.
  So with only a part of D known one path is not enough, and we have no
  argument by hand even for a ring of two joints. The search closed, by known edges alone (1076) or by questions (62 more),
  1138 of the 1459 pictures obtained by adding a ring of two joints to the open ones.
- **Taking a longest stretch.** For the crossing statement it is enough that a longest common stretch among all linked paths
  can be made longer, so a longer stretch elsewhere, or one as long with fewer joints, also closes a picture. This
  leads to "Both classes of paths moving" below.
- **What a proof still needs**: see "Two steps may be exchanged" below, which settles the ring of two joints and replaces the
  growth of one stretch by an induction on the number of joints.
- **No short list of bad cases.** Call a triple (P, D, A) stuck when A does not grow on the edges of P and D
  alone. With long stretches, the stuck triples that do not become a smaller stuck one when a
  stretch is taken away number 4, 13, 56 and 242, for 4, 5, 6 and 7 stretches (a scratch run).
- **Rings do not tell the open pictures from the closed ones.** On 300 random examples of each picture, the
  mean number of stretches is 6.3 for those closed by the search and 6.9 for the open ones, and of rings 1.44
  and 1.54 (a scratch run).
- **What did not help**: taking the path with the smallest rings, using the closed pictures as lemmas for
  the others, and more time alone (8 minutes in place of 20 seconds a picture closed none of the
  first 24).

### Both classes of paths moving (reduction proved in Lean, the rest computed)

(E) keeps the cycle D fixed. The crossing statement gives more: every path linked to D has a crossing too. So
take two paths P and P' that are not linked, all the paths linked to each, and a longest stretch A that a path of
the first class shares with a path of the second; among such pairs, take one that shares the most steps.

- **Proved in Lean** (`Paths/BackbitePair.lean`). Two unlinked paths always give such a pair (`exists_extremal`), so
  the crossing statement says exactly that a graph with the crossing property has none (`backbiteLinked_iff`). In
  such a pair no path that contains A, on either side, has joined ends (`Extremal.not_endsJoined`),
  every crossing of such a path cuts A (`Extremal.cut`), and A does not start the two paths
  (`Extremal.not_prefix`). This is a reduction, not a proof: whether the crossing property excludes such a pair is open.
- **Computed, not proved** (a scratch program, not kept here). Name the ends of the two paths and of A and the places of the two cuts:
  1444 pictures up to symmetry, whatever the number of vertices. The search closes 815 of them; 629 are open. The
  winning positions it claims and its lists of cases were replayed on 60 000 random examples: no false win, no missing
  case. The way it uses closed pictures as lemmas for later ones was not replayed.
  With the length of A alone as the quantity (no count of shared steps), 985 of 1720 are closed. All the
  pictures where the four ends out of A are distinct vertices are then open.
- **Help is near, in examples.** Hill climbs that look for the hardest examples, with up to 34 stretches and A of 5 vertices or longer,
  found none where A needs a vertex more than two shared stretches away from the ends of the paths and of A.
  If this held always, a finite list of cases would be a proof. The search kept to that distance never got stuck on
  the 25 pictures tried, but for one where it was also denied some questions; but most of its trees passed 100 000
  positions with no end in sight. So the finite proof may exist, and is far too big in this form.

### Two steps may be exchanged, and an induction on the joints (open from 7 joints on)

- **Two steps** (proved in Lean, `Paths/BackbiteExchange.lean`,
  `CrossingProperty.linked_of_joints_steps_le_two`). On a graph with the crossing property, two Hamiltonian paths that differ by
  at most two steps are linked. Reason: close the second path by its crossing. The cycle keeps all its steps but one, so the
  first path has at most three joints relative to it, and three joints are never too many
  (`IsLoop.exists_linked`). So a block may be turned round anywhere in a path when the two new steps are
  edges (`CrossingProperty.linked_exchange`), not only at an end.
- **The ring of two joints is settled**, for every length and wherever the crossings are
  (`CrossingProperty.exists_linked_cons_infix`): one exchange puts the next vertex beside A.
- **The crossing on P alone is not enough for this.** P = 0, 1, ..., 11 with the edges 0-6, 1-9, 2-8, 2-10, 3-9, 5-11:
  every path linked to P has a crossing, and the path with the block 3..8 turned round is a path of the graph, but it is not linked
  to P (enumeration). The hypothesis has to be on all the Hamiltonian paths of the graph.
- **The induction** (proved in Lean with one step as a hypothesis, `CrossingProperty.backbiteLinked_of_step`).
  Suppose that k joints relative to a cycle are never too many. Then paths that differ by at most k - 1 steps are linked,
  by the same argument. If this always lets a path with k + 1 joints be linked to one with fewer, for k at least 3, then the crossing
  statement holds. **That step is open from 7 joints on** (`CrossingProperty.backbiteLinked_of_step_six`). It is known by hand in one case: when each end of the path closes a
  ring (otherwise one or two backbites help, `IsLoop.descent`) and the crossing cuts the path inside a ring and at a joint.
- **Larger exchanges.** The step may use the induction in full: with k + 1 = J joints to treat, two paths are linked when they
  are at most J - 2 steps apart, and a path is linked to all the openings of a Hamiltonian cycle that contains all its steps but at most
  J - 1. On the edges of P and D alone this already lowers the number of joints for 122 of the 129 shapes made of 5 stretches of
  3 vertices, 1202 of 1205 with 6 stretches, 14118 of 14124 with 7 and 196226 of 196278 with 8 (enumeration).
- **A second quantity** (proved in Lean, `LoopsLinked.succ_of_measure`). The step may also end at a path with as many joints where a
  bounded quantity is larger. We use the lengths of the stretches shared with D, sorted, in lexicographic order.
- **The step holds for 4, 5 and 6 joints, for stretches of any length** (proved in Lean, `Paths/BackbiteJoints.lean`,
  `CrossingProperty.loopsLinked_six`). So 6 joints are never too many on a graph with the crossing property, and
  **two Hamiltonian paths at most five steps apart are linked** (`CrossingProperty.linked_of_joints_steps_le_five`), whatever the
  number of vertices. How it is checked:
  - The path is cut at its joints in J + 1 blocks, stretches of D of any length. A state holds the known edges between ends of
    blocks. A certificate is a chain of paths, each at most J - 2 steps from the next, down to a better one; or a path whose
    crossing is asked, with one certificate for each place of the cut; or a first or last vertex set apart from its
    block. `Paths/BackbiteBlocks.lean` has the checker and its proof (`Blocks.check_sound`).
  - The loop meets the blocks in some order and direction. The tree of orders is walked, and a branch ends as soon as the edges
    met are enough (`Paths/BackbiteOrders.lean`, `Blocks.succ_of_tree`).
  - The certificates are found by `scripts/backbite_blocks.cpp` and checked by the kernel: 165 leaves for 4 joints (each with five
    certificates, one for each block that may be the longest), 1 228 for 5 and 10 449 for 6. For 5 and 6 joints the second quantity is
    not needed, and nearly all the certificates ask for no crossing: the exchanges are enough.
- **An independent search** (`scripts/backbite_joints.cpp`) had closed the same three cases before, from the 888, 15 and 47 shapes
  that the exchanges on P and D leave open. For 4 joints it needs the second quantity: without it the search did not end on seven
  orders, all with long stretches. A program that shares no code with it (`scripts/backbite_joints_random.cpp`) played the step on random
  examples up to 24 vertices (26 million for 4 joints, 8 million for 5, 4 million for 6): one named path was always enough.
- **By hand, for any number of joints** (not in Lean). Let A be the longest stretch of P shared with D. If a linked path with at most J joints
  has A at one of its ends, one backbite along D lengthens A or removes a joint. So a linked cycle that contains A and has at most
  J + 1 joints is enough: open it beside A. Hence a crossing of P that cuts it at a joint always wins. When the crossing
  cuts P at a step of D outside A, it wins too, unless each of the two pieces beside A closes a ring inside itself; for that
  case, and for a cut inside A, there is no argument yet.
- **What is open: 7 joints or more** (7 is closed by a computation, see the next section, not in Lean). On random examples with 7 to 10 joints and up to 28 vertices (2.6 million), one named path is always enough, even with
  only the exchanges of two steps and with the length of the longest stretch alone as the second quantity. So the same short argument may
  work for any number of joints. A search for any number of joints from 7 on (scratch
  program, only A = the longest stretch kept as second quantity) starts from 39 shapes, by the place of A relative to the two rings.
  It closes 15: the 6 where A is at an end of the path (with no question), the 6 where A is the pair of vertices that closes a
  ring, 2 where A closes a ring and starts at the second vertex of the path, and 1 where A is that second stretch and ends just before
  the closing pair. The other 24, where A is elsewhere in a ring or between the two, were not closed in the time given (about 15 minutes for all of
  them), and none was shown to fail.

### One rule for the crossings (computed, 5 to 8 joints; not a proof for every number)

`scripts/backbite_turn.cpp`. P has J joints, so J + 1 blocks; J - 1 joints are taken to be never too many. An end *ring* is
the piece from an end of P to the neighbour of that end in D; to turn it is one backbite along D. The program first uses no
crossing, then the crossing of P at each of its places, then the crossing of a second path.

- **Few orders need a crossing at all.** With blocks of 3 vertices or more, the orders where the edges of P and D are not enough
  are 12 of 384 for 4 joints, 4 of 3 840 for 5, 8 of 46 080 for 6, 96 of 645 120 for 7 and 380 of 10 321 920 for 8.
- **The rule.** Ask for the crossing of P. If nothing is won, turn one end ring, or both, and ask for the crossing of the new
  path. For 5, 6 and 7 joints and all lengths, and for 8 joints with blocks of 3 or more, this always gives a path with fewer
  joints, or with as many and a longer A. So 7 joints are never too many either, by computation. For 4 joints, 8 cases of 5 568
  need another second path (`Paths/BackbiteJointsFour.lean` has one).

  | joints | lengths | crossings of P | resist | one ring turned | two | left |
  |---|---|---|---|---|---|---|
  | 5 | all | 3 712 | 4 | 4 | 0 | 0 |
  | 6 | all | 6 944 | 26 | 20 | 6 | 0 |
  | 7 | all | 260 544 | 426 | 394 | 32 | 0 |
  | 8 | 3 or more | 93 100 | 222 | 178 | 44 | 0 |

- **A cut at a joint never resists**, in agreement with the argument by hand above.
- **The configuration that resists, for a cut inside A.** At 5 joints there is one, up to reading P backwards. Number the blocks 0 to 5
  along P, + for a block that D follows in the direction of P. D reads +0 -2 +5 +4 +3 +1, A is the block 2, and the cut is
  at least 3 vertices away from both ends of A. The smallest graph has 21 vertices (lengths 3, 3, 6, 3, 3, 3). A second program that
  shares no code with this one confirms on that graph that the crossing of P alone does not win, and that turning the last ring does.
- **The configurations that resist, for a cut outside A.** At 5 joints there is none. From 6 joints on they come in families that go on
  with J: D reads +0 +J ... +2 +1 (cut in the first or the last block), +0 -2 -3 ... -J +1 (cut in block 1), and from 7 on
  +0 -1 +J ... +3 +2 (cut in block 0 or 1) and a few others, with their images when P is read backwards.
- **What a proof for every J lacks.** (1) A reason why so few orders resist without a crossing. Jumps of a fixed size do not give it: with
  jumps of 2 steps only, 104, 1 112 and 16 160 orders resist at 5, 6 and 7 joints, so the jumps must grow with J. Most of the orders that
  resist cut P in three runs of blocks, each covering one arc of D (80 of 96 at 7 joints, 288 of 380 at 8), but not all of them. (2) An
  argument for the turned ring: the crossings of P and of the turned path may cut A at the same place, and then the second one
  adds a single edge.

### Removing one stretch (computed: it does not give the induction)

An idea for point (1) above, tested and set aside. Take a block out of an order with J joints; the path has a new joint c there and
the loop a new edge g. If the smaller order is won by paths and loops that each use exactly one of c and g, the solution lifts: put
the block back in the place of c or g, and every count of steps grows by at most one, as allowed. Programs: `scripts/backbite_remove.cpp`, and
`scripts/backbite_remove.py`, which deletes the block and solves the smaller order.

| joints | orders | resist without a crossing | won, but no block can go |
|---|---|---|---|
| 4 | 233 | 12 | 0 |
| 5 | 2 329 | 4 | 16 |
| 6 | 27 949 | 8 | 16 |
| 7 | 391 285 | 96 | 2 |
| 8 | 6 260 561 | 380 | 0 |
| 9 | 112 690 097 | 1 924 | 16 |

Orders where a joint of the path is an edge of the loop are left out: they are won at once.

- **It fails rarely, but the failures come back.** At 5 joints the loop +0 +3 +2 +5 +4 +1 and at 9 joints +0 +5 +4 +9 +8 +3 +2 +7 +6 +1
  have the same form: the blocks go in pairs along P, and the loop takes each pair in reverse. This looks like an endless family (not proved).
- **Even without failures it would not be enough.** The smaller solution has to use exactly one of c and g, and this condition is added again at
  each further block taken out. With whole blocks, some orders are won only when no block at all is kept straight: 16, 18, 15 and 14
  orders at 5, 6, 7 and 8 joints. So there is no core of fixed size to which every order could be reduced.
- **Checks.** With whole blocks the two programs agree up to 8 joints, but for 2 orders at 5 joints and 2 at 6, where the second one asks for
  a little more. The line for 9 joints, and the step where the end vertices of the blocks are set apart, rest on the first program only.

### The rank from sorting by reversals (computed: it does not decrease in one round)

R. Brijder, "Sorting by reversals and the theory of 4-regular graphs", arXiv:1701.07463 (2017), attaches a graph to
a signed permutation, with the rank over the field of two elements of its adjacency matrix: the rank is 0 exactly
at the identity (Lemma 8, p. 12), the move at a looped vertex lowers it by one (Lemma 11, p. 13), and such moves reach
rank 0 exactly when every connected component without a loop is a single vertex (Theorem 15, p. 14). Two Hamiltonian cycles
cut into common stretches give such data, so the rank is a candidate for the decreasing quantity. Scratch runs:

- **One round guarantees nothing.** Open the cycle, make one backbite along an edge of D, and let an opponent choose the crossing:
  the opponent can always give the same cycle back. So the rank need not fall, and in some cases of rank 2 it rises by one.
- **With all linked paths, the rank does no better than the number of joints.** The two fell or failed to fall on nearly the
  same pairs. A reversal needs two new edges; the edges of D give one, and the other is the opponent's.
- **Components without a loop are not the obstacle.** With 4 stretches of 3 vertices, the 116 pairs of 5863 where the
  rank cannot fall on the known edges all have their stretches in one direction, so no loop. But with 5 stretches
  of 3 vertices, 36 pairs with both directions are stuck too, and none of them has a component of
  several vertices without a loop.

### A weaker statement, proved for graphs of any size (one cycle as a hub)

**The theorem** (`MusicConjectures/Paths/BackbiteSpread.lean`, `CrossingProperty.backbiteLinked_of_hub`; standard axioms). Suppose
that every Hamiltonian path has a crossing, and that there is one Hamiltonian cycle D, the *hub*, such that each Hamiltonian path
with at least seven steps out of D has this property: some path linked to it contains a longest stretch T that it has in common
with D, and has a crossing that leaves T whole. Then backbites link all Hamiltonian paths.

- **Why.** Such a crossing makes the common stretch longer (`IsLoop.grow_of_crossing`), and this can only happen finitely many
  times. Up to six steps out of D nothing is asked: that case is `CrossingProperty.loopsLinked_six`. So every path is linked to D.
- **What it does not say.** It does not settle the crossing statement. The added hypothesis is about where crossings fall, and it has to be
  checked on the graph.
- **Two corollaries.** Backbites link all Hamiltonian paths when each of them has two crossings at least n − 8 places apart, n being the number of
  vertices (`backbiteLinked_of_far_crossings`; for n = 9, two crossings). And they do when every path has a crossing and n ≤ 8
  (`CrossingProperty.backbiteLinked_of_card_le_eight`): a proof of the crossing column of the table above up to 8 vertices.
- **Several crossings on each path, with no word on where, is not enough for this proof**: they may all cut T.

**Which graphs have a hub** (`scripts/backbite_hub.cpp`, enumeration, not proved). The program asks a little more than the
theorem: a bounded number of backbites that never cut T, then a crossing that leaves T whole, and this for every longest stretch T.
Ore's condition is the one of the table above; 9 and 10 vertices, all graphs with the crossing property:

| vertices | Ore's condition | graphs | two crossings on every path | a hub, no move first | a hub, one move | a hub, any number of moves |
|---|---|---|---|---|---|---|
| 9 | holds | 4 942 | 1 450 | 4 867 | 4 942 | 4 942 |
| 9 | fails | 1 332 | 5 | 1 299 | 1 332 | 1 332 |
| 10 | holds | 128 361 | 22 397 | not run | 128 361 | 128 361 |
| 10 | fails | 16 982 | 46 | 2 186 | 16 959 | 16 980 |

- **So the hypothesis covers graphs that Ore's condition does not**, and to 10 vertices it covers every graph with Ore's condition.
  That Ore's condition implies it for every size is not proved.
- **It is stronger than the crossing property as the program reads it**: two graphs on 10 vertices have crossings on every path and no
  hub. (Their paths are linked all the same, by the table above, through moves that cut T.)
- **Hexagonal pads** (12 notes, steps 3, 4 and 7; 311 592 paths, 14 306 Hamiltonian cycles): no cycle is a hub without a move first, 14 258 are with one
  move, all with two. Their paths were already linked by Theorem C, by a kernel check.
- **For large graphs we expect the program's hypothesis to fail often**: if T is long, both ends of a path can have all their
  neighbours in T, and then every move cuts it. We have not tested this.
- The graphs were listed by a scratch program of ours in place of `geng`; its counts of graphs with the crossing property and with
  Ore's condition agree with the table above. The hub test itself has no second implementation.

## What could be proved here

1. ~~The 24 triads, the 12 notes on square pads and on hexagonal pads, by the kernel~~: done, see
   "Proved in Lean" above.
2. A statement of our own (see "A conjecture of ours" for the wide form). For note graphs: all Hamiltonian paths of a connected two-step
   circulant are linked by backbites. Supported by the 81 cases above, no proof idea yet. The
   paper has only the case of steps a and 2a (Corollary 1.2) and says nothing of Cayley graphs;
   its proof method (reach one fixed path) is the natural one to try.
3. For the site: a corrected Lean statement of the conjecture (minimum degree at least n/2), by
   GitHub issue, on the maintainer's go-ahead only.
4. The two stronger statements of the section above: a proof, since the searches found
   nothing. For the crossing one, cycles that differ by at most four edges are done (above). Neither hypothesis gives the other, even for graphs that lose the crossing
   property with any edge taken away: among all connected graphs, 1, 1, 1, 5 and 12 such
   graphs on 5 to 9 vertices have a closure that is not complete (the 5-cycle is the first),
   and 1, 3, 15, 63 and 188 graphs with the crossing property in all. The random samples
   above, which start from the complete graph, never reach them.

## In the community's Lean libraries (PaperLib v4.36.0)

- **The move exists, the question does not.** PaperLib has Pósa's rotation on paths written as
  lists: `SimpleGraph.IsPathList` and `SimpleGraph.posaRotateList` (`L₁ ++ [x] ++ L₂.reverse`),
  with `isPathList_posaRotateList` (`PaperLib/Combinatorics/SimpleGraph/PosaRotation/Basic.lean`,
  AI-written, agent-reviewed). It is our `BackbiteAt`
  read from the other end. It is used there for longest paths and boosters. No file states which
  paths are linked by rotations: nothing named after backbites, reconfiguration of Hamiltonian
  paths or stuck rotations was found among the 1 910 files of its `SimpleGraph` folder (file
  names searched; the rest of the library's tree was too large to list in full).
- ~~**To do here**: restate `Backbite.lean` on `IsPathList` and `posaRotateList`~~: done
  as two bridges (`isHamPath_iff_isPathList`, `backbiteAt_iff_posaRotateList`); the
  theorems keep their statements.
- ~~**To do here**: use PaperLib's `CayleyHamiltonian.lean`~~: done (standard axioms only, `scripts/CheckAxioms.lean`). The triad graphs and `G20` are Mathlib's
  Cayley graphs (`TriadCycles.triadIso`, `plrIso`: `DihedralGroup 12` by `sr 0`, `sr 4`,
  `sr 9`; `BackbiteStuck.G20Iso`: `S₃ × Multiplicative (ℤ/20)` by `(a, 0)`, `(b, 1)`,
  `(b⁻¹, −1)`); `vertexTransitive_G20` now comes from PaperLib's left translations
  (`SimpleGraph.Iso.vertexTransitive_of_mulCayley`), and PaperLib's connectedness criterion turns the
  connectedness we already had into generation (`closure_plr`, `closure_gens20`,
  `connected_triad_iff`). `connected_G20` keeps its proof by the Hamiltonian path (shorter than
  proving that the generators generate). The symmetry tables inside the kernel-checked
  certificates stay tables on `Fin N`: the kernel needs them as data, and a library
  isomorphism would not shorten the check. Note graphs: `NoteGraphs.circulantGraph_isHamiltonian`
  (Marušič through PaperLib) for any note clock of at least 3 notes with generating steps.
- ~~**To do here**: bridge `hamCycles` to Mathlib's `Walk.IsHamiltonianCycle`~~: done
  (`HamCycles.mem_hamCycles_iff`, `hamCycles_eq`, no hypothesis on the graph;
  `BackbiteCycles.card_isHamiltonianCycle_plr` = 62, `card_isHamiltonianCycle_thirds` = 126).
- Near it in PaperLib, not used by us: `CayleyHamiltonConnected.lean`, `HamiltonDecomposition/`
  (used by `HexTours.lean` for the definition only) and `AlspachCycle/CirculantHamiltonian.lean`
  (not compared with ours).
- Not found anywhere (Mathlib, PaperLib file names, Left to Solve's entry, the two outside
  proofs of the degree conjecture as described by their pages): the 24 triads or the 12 notes
  linked, the counts, the stuck Hamiltonian path on 120 vertices.

## Not verified

- The site's Lean statement and the merged proof: the statement compares
  lists, and a list and its reverse are linked only when some backbite exists, so the complete
  graph on two vertices refutes it (that is the merged disproof); from three vertices up it says
  what the paper says (our argument, on paper). A corrected statement (the conclusion up to
  reversal) is drafted for an issue there; not sent.
- The counts come from one program; only the two checks named above guard it, except those now
  proved in Lean (the triads and the notes by thirds: paths and paths with joined ends).
- The cycle counts 62 and 126 are theorems as counts of edge sets (`hamCycles`), and also
  as counts of Mathlib's `Walk.IsHamiltonianCycle` up to start and direction.
