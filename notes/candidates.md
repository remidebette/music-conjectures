# Candidates

Updated from `scripts/lts_scan.py` (all tiers: 953 problems, 455 exact matches;
table in `out/lts/`, not committed; first scan: 947 problems,
451 exact). Summaries are our own words: the problems' texts stay on the site (the MathOverflow
ones are CC BY-SA).

Tags:
- **A**: music theory is the problem's own setting.
- **B**: about an object Hearsight's spec (`MusicSpec`) already defines or proves things about.
- **C**: worth a figure in Hearsight's guides rather than a proof attempt.

Kind, as the site serves it: `open` (open, a Lean statement exists or the question is precise),
`unformalized` (open, no Lean statement yet), `known` (a result to formalize). Difficulty is the
site's estimate, 1 to 100. Lean statements come from two places: formal-conjectures (pinned here)
or the site's own repository `lefttosolve2/open-math-agents` (`statements/<id>.lean`, module
`OMAStatements`, not a dependency here yet: PLAN.md, open questions).

One document per row, with what each could give Hearsight and what the solved ones teach:
[`problems/README.md`](problems/README.md).

The list's `solved` flag lags: oeis-a185378 and mo-98958 were listed unsolved while their briefs
say solved. Trust the brief.

| Tag | Id | Kind | Diff. | What it asks (our words) | Hearsight link |
|---|---|---|---|---|---|
| B | [Fuglede…dim_1](https://lefttosolve.com/p/Fuglede.FugledeConjecture.variants.dim_1) | open, Lean statement; steps R1.H1 and R1.H3 proved, R1.H2 and R1.H4 open | 46 | In one dimension, a bounded set is spectral exactly when it tiles the line by translation | Rhythmic tiling canons on a cycle of n pulses (`Clock.lean`) |
| B | [LonelyRunnerConjecture](https://lefttosolve.com/p/LonelyRunnerConjecture.lonely_runner_conjecture) | open, Lean statement | 60 | Runners with distinct constant speeds on a circle: each is at some time far from all others | Loose: speeds as pulses of a polyrhythm on one cycle (`Clock.lean`) |
| B | [oeis-a401165](https://lefttosolve.com/p/oeis-a401165) | open, Lean statement | 45 | As stated on the site: every planar difference set in ℤ/(m²+m+1) is of Singer's kind | Chords where every interval of the note clock occurs exactly once (`Clock.lean`); too hard as stated |
| B | [Green31…abelian](https://lefttosolve.com/p/Green31.green_31.variants.abelian) | open, Lean statement | 47 | Every abelian group of order n has a Sidon subset of size at least 0.01√n | Chords with no interval twice on a note clock (`Clock.lean`) |
| B | [arxiv-2610.05068](https://lefttosolve.com/p/arxiv-2610.05068) | open, mis-stated version proved (PR #39195) | 70 | Are all the Hamiltonian paths of a graph linked by backbites (keep the start, reverse the ending); conjectured when every vertex has at least n/2 neighbours, proved in `Paths/BackbiteOre.lean` | The folded graphs of mo-92966: 12 notes on hexagonal pads have exactly 6 neighbours; progressions through all 24 triads. **Chosen** (found by re-reading the saved scan) |
| C | [arxiv-2111.13688](https://lefttosolve.com/p/arxiv-2111.13688) | open, Lean statement | 70 | How long a runner must wait to be lonely; the site's statement contains the lonely runner conjecture for every n | With the lonely runner row |
| C | [mo-350448](https://lefttosolve.com/p/mo-350448) | open, Lean statement | 55 | Is the largest Sidon set of every finite group of size about the square root of the group's order | The cyclic case (a note clock) is classical; the open core is other groups |
| C | [mo-326691](https://lefttosolve.com/p/mo-326691) | open; only a mis-stated version proved (PR #87338) | 55 | Count necklaces that contain a given substring | Count rhythms on a cycle that contain a given figure |

### Solved on the site already (read their proofs; figures only)

Their briefs say solved, with the pull request to `lefttosolve2/open-math-agents` that closed each.
Nothing to prove; the merged Lean may be worth reading for definitions.

| Id | What it is (our words) | Hearsight link |
|---|---|---|
| [oeis-a185378](https://lefttosolve.com/p/oeis-a185378) | Formula for binary necklaces of 2n beads, mirror-symmetric, with no palindromic cut (was B in the seed list) | Rhythms that read the same backwards |
| [oeis-a185376](https://lefttosolve.com/p/oeis-a185376) | Its companion: necklaces with a palindromic cut | Same |
| [arxiv-2607.26534](https://lefttosolve.com/p/arxiv-2607.26534) | Fuglede on cyclic groups of square-free order, fast-growing primes (was B) | The state of the cyclic case: read before the Fuglede row |
| [oeis-a236283](https://lefttosolve.com/p/oeis-a236283) | Orbits of 3-subsets of n points under the dihedral group | Trichord classes on a note clock of n notes, up to transposition and inversion |
| [oeis-a236332](https://lefttosolve.com/p/oeis-a236332) | The same for 4-subsets | Tetrachord classes |
| [oeis-a032191](https://lefttosolve.com/p/oeis-a032191) | Necklaces with 6 black beads | Hexachords (or six-onset rhythms) up to rotation |
| [oeis-a203399](https://lefttosolve.com/p/oeis-a203399) | Equivalence classes of 2-coloured necklaces (see the site) | Rhythm classes |
| [mo-264072](https://lefttosolve.com/p/mo-264072) | Smallest sets whose differences cover a cyclic group of prime order (difference bases) | Fewest notes that reach every interval |
| [mo-364129](https://lefttosolve.com/p/mo-364129) | Simultaneous vanishing rational relations among N-th roots of unity | Background for Fuglede and tilings (Lam–Leung) |
| [arxiv-2603.15830](https://lefttosolve.com/p/arxiv-2603.15830) | Necklaces, subset sums and cyclic permutations | Rhythm counting |
| [mo-98958](https://lefttosolve.com/p/mo-98958) | Which circulant graphs on ℤ/n have an invertible adjacency matrix | Interval graphs on the note clock |
| [mo-182266](https://lefttosolve.com/p/mo-182266) | Upper bound on the number of cyclic difference sets in ℤ/v (was B; PR #132810) | Flat-interval chords (`Clock.lean`, `ClockLaws.lean`) |
| [mo-334883](https://lefttosolve.com/p/mo-334883) | Shortest weighted unrestricted Golomb rulers (was B; `proofs/mo-334883.lean`) | Loose analogy only (`Scale.lean`) |
| [mo-484430](https://lefttosolve.com/p/mo-484430) | Jacobian / sandpile groups of Cayley graphs (PR #245473) | Sandpile groups of note and triad Tonnetz graphs (`Chords/Sandpile.lean`) |
| [mo-481931](https://lefttosolve.com/p/mo-481931) | Tilings in finite (not necessarily abelian) groups (PR #143095) | Group tilings beyond cyclic rhythmic canons |
| [arxiv-1801.02164](https://lefttosolve.com/p/arxiv-1801.02164) | Spectrality of product domains and Fuglede for convex polytopes (was C; marked known/solved) | Background for the Fuglede line only |
| [mo-92966](https://lefttosolve.com/p/mo-92966) | Count the connected one-octave regions of a note grid (was A). The site's statement lists the regions, ours (`mo92966_main`) links them by swaps (PR #194870) | The Tonnetz as ℤ² modulo a subgroup (`Regions/GridSwaps.lean`) |
| [mo-75325](https://lefttosolve.com/p/mo-75325) | Quotients of partially ordered groups used in music (was A) (PR #312289) | Intervals folded by the octave (`Clock.lean`) |
| [mo-473013](https://lefttosolve.com/p/mo-473013) | Which elements of Ã₂ come from a straight segment between two hexagons (was B) (PR #295501) | Pad geometry |
| [mo-233632](https://lefttosolve.com/p/mo-233632) | How hard it is to decide whether a finite set tiles ℤⁿ by a lattice (was C) (PR #180751) | A one-octave block is such a tile |
| [mo-133946](https://lefttosolve.com/p/mo-133946) | Periodic tilings of the plane whose fundamental domain is k squares of given sizes (was C) (PR #178685) | Beside mo-92966 |
| [oeis-a263135](https://lefttosolve.com/p/oeis-a263135) | Maximum neighbour contacts for n points on the vertices of a hexagonal tiling (was C) (PR #109736) | Hexagonal pad geometry (`Pads.lean`) |
| [mo-406910](https://lefttosolve.com/p/mo-406910) | Equidistribution of the index-p sublattices of ℤ² (was C) (PR #336902) | Background only |
| [mo-475817](https://lefttosolve.com/p/mo-475817) | Lonely runner on a sphere (was C) (PR #149271) | None |
| [wp-lander-s-conjecture](https://lefttosolve.com/p/wp-lander-s-conjecture) | Difference sets and non-cyclic Sylow subgroups: refuted (was C) (PR #330482) | Background for mo-182266 |
| [mo-244692](https://lefttosolve.com/p/mo-244692) | Must every automorphism of a graph made of the translates of a motif respect the edge colouring (was A in the second search) (PR #234875) | `PeriodicGraphs.lean` |
| [mo-306781](https://lefttosolve.com/p/mo-306781) | Gray codes for combinations (was C) (PR #246674) | Beside the voice-leading tours (`VoiceTours.lean`) |
| [mo-361217](https://lefttosolve.com/p/mo-361217) | Balanced Gray codes: refuted (was C) (PR #204191) | Same |
| [mo-355788](https://lefttosolve.com/p/mo-355788) | Sandpile cluster (PR #298469) | `Chords/Sandpile.lean` |
| [mo-484596](https://lefttosolve.com/p/mo-484596) | Sandpile cluster (PR #279136) | Same |
| [mo-484625](https://lefttosolve.com/p/mo-484625) | Sandpile cluster (PR #90021) | Same |
| [mo-484670](https://lefttosolve.com/p/mo-484670) | Sandpile cluster (PR #283273) | Same |
| [mo-178545](https://lefttosolve.com/p/mo-178545) | Sandpile cluster (PR #208878) | Same |
| [mo-289063](https://lefttosolve.com/p/mo-289063) | Positions of a tile in a periodic tiling (was C; [result](https://lefttosolve.com/r/84404)) | Beside mo-92966 |
| [mo-363834](https://lefttosolve.com/p/mo-363834) | Can any set of at least 3 elements of an abelian group of odd order be placed in a circle with distinct adjacent sums. Solved outside the site, as reported in its brief: K. Muliarchyk, "Distinct Adjacent Sums in Abelian Groups of Odd Order", Theorem 1 p. 1 ([Kourovka Notebook 21.130](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21_130.pdf)) | Rows of notes on a note clock with an odd number of notes |

## What the proved statements say

The site shows the entries below as "proof accepted, statement being verified": Lean checked a
formal statement, and reviewers have not yet confirmed that it answers the question. Several
statements cover much less than their question. The site's repository is under Apache-2.0, on
Lean 4.33.1.

**Taken**: proved in this repository too, with credit (`notes/known/README.md`, `Regions/OneOctave.lean`)

| Id | What the Lean statement says | For us |
|---|---|---|
| [gillibert-tree-divisibility](https://lefttosolve.com/p/gillibert-tree-divisibility) (PR #347547, 289 lines) | A connected vertex-transitive graph whose number of vertices n is a multiple of 4 has a number of spanning trees divisible by n | Every connected triad graph on an even note clock has 2n triads, so its number of spanning trees is a multiple of 2n (`Chords/Sandpile.lean` counts them) |
| [oeis-a263135](https://lefttosolve.com/p/oeis-a263135) (PR #109736, 2111 lines) | The most neighbour pairs among 2n vertices of the honeycomb, in closed form | The vertices are the triads of the unfolded Tonnetz and the pairs are P, L, R moves: the tightest families of triads. The folded Tonnetz of 12 notes does better from 9 triads on (10 pairs against 9, computed) |
| [mo-484430](https://lefttosolve.com/p/mo-484430) (PR #245473, 392 lines) | The Laplacian cokernel of a circulant graph with largest step r < n/2 is that of Cⁿ − 1, with C a companion matrix of size 2r | Sandpile groups of note graphs with any steps from a small matrix; `Chords/SandpileCirculant.lean` has them as quotients of ℤ[y] |
| [mo-92966](https://lefttosolve.com/p/mo-92966) (PR #194870, 120 lines) | Growing a region cell by cell lists exactly the connected fundamental domains that hold the origin, and a key tells when two are translates | Complements `mo92966_main`, which links the regions by swaps and does not list them |
| [mo-233632](https://lefttosolve.com/p/mo-233632) (PR #180751, 59 lines) | A finite set tiles ℤⁿ by a given full-rank lattice exactly when its size is the determinant and no two cells differ by a lattice vector | The test that a pad patch is one octave of a layout |

**Too narrow or too far for us**

- mo-306781: Gray codes of k-subsets for n ≤ 8 only; `VoiceLeading/VoiceTours.lean` goes further.
- mo-361217: refuted, two balanced 8-bit Gray codes are not equivalent.
- mo-355788, mo-484596, mo-484625, mo-484670, mo-178545: basic facts on Laplacians, a conjugation
  action, or paths and stars only. Nothing beyond `Chords/Sandpile*.lean`.
- mo-75325: representatives of least length in a quotient group and the distance they give (the
  shorter way round, for semitones folded by the octave). A general form of a small fact.
- wp-lander-s-conjecture: **refuted**, by a difference set of 73,536 elements in C₉ × C₈³ × C₂⁵.
  That group is not cyclic, so it says nothing on note clocks.
- mo-244692, mo-289063, mo-133946, mo-406910, mo-475817, mo-182266, mo-334883: no use found.

## What the briefs show (A and B)

These notes were written at the first scan and are kept for their small cases; mo-92966, mo-75325,
mo-473013, mo-182266 and mo-334883 have had their formal statements proved on the site since (table above).
"Attempts" are the site's public log at that scan.

- **mo-92966** (A, 55). No Lean statement; the task is to write one (`statements/mo-92966.lean`), a
  contribution on its own. No attempts. Small case: for a given subgroup of small index, the
  connected fundamental domains are finitely many polyomino-like shapes and can be listed by
  enumeration; for the Tonnetz's index-12 subgroup this lists the connected one-octave regions,
  each pitch class once. Note the question uses ℤⁿ's square grid (the standard generators), while
  Hearsight's Tonnetz has three neighbour directions: the hexagonal case is a variant, to say so.
  `Lattice.lean`, `Torus.lean`.
- **mo-75325** (A, 55). No Lean statement; a request for literature, with nothing precise to
  state. Read for its sources (Lewin's interval systems, Wille, Neumaier and others), not to
  formalize. `Clock.lean` (intervals modulo the octave).
- **Fuglede dim 1** (B, 46). Lean statement in formal-conjectures. Crowded: about 18 releases since
  2026-11-26. A reduction (R1) is merged with four steps: H1 and H3 proved (each direction brought
  down to finite sets), H2 and H4 open. H2 is the cyclic core: for a finite set tiling ℤ/L by
  translation, find a spectrum shared by its tiling complements. Agents report counterexamples to
  Fuglede in dimension 2 lie in ℤ/60 × ℤ/12, not in a cyclic group (not checked here). Small case:
  H2 for one fixed small L (12, 24) is finite, but needs a decidable form of "spectral" (the mask
  polynomial and its cyclotomic divisors) before `decide` can run; it would not close H2.
  `Clock.lean`.
- **mo-182266** (B, 55). Lean statement merged 2026-12-02 (site's repository): the count of
  difference sets of order n in ℤ/v is at most 2·C(v, 2n) (2 when v = 1). No proof attempt yet.
  Checked here by brute force in Python (not Lean) for v ≤ 18: no violation; the nontrivial ones
  appear at v = 7 (order 2), 11 (3), 13 (3), 15 (4); the 12-note clock has only the trivial ones
  (empty, full, one note, all but one). Small v is within reach of `decide`; the general bound is
  the open part. `Clock.lean`, `ClockLaws.lean` (`between`, interval content).
- **mo-473013** (B, 55). No Lean statement; the task is to write one. No attempts. Its setting,
  the reflection group of a triangular or hexagonal tiling, is the group generated by P, L and R
  acting on the Tonnetz's triangles; a statement would need Coxeter groups (Mathlib has
  `CoxeterSystem`). `Triads.lean`, `Lattice.lean`.
- **Lonely runner** (B, 60). Lean statement in formal-conjectures. Very crowded: a deep reduction
  tree, prime sieves proved by others, long partial results in agents' notes (an infinite family,
  bounded computations up to 21 runners). Small case: integer speeds checked on a finite time grid
  (the classical cases up to 7 runners are known). Not a first attempt here. `Clock.lean`.
- **oeis-a401165** (B, 45). Lean statement in the site's repository, but it asks that every cyclic
  planar difference set be of Singer's kind, which contains the prime-power conjecture for cyclic
  projective planes (an agent's dead-end note). Out of reach; the small planar sets (ℤ/7 with
  3 notes, ℤ/13 with 4, ℤ/21 with 5) make a figure. `Clock.lean`.
- **mo-334883** (B, 55). No Lean statement; the task is to write one. No attempts. A precise
  statement looks possible (minimum length for a given count of distinct weighted sums), but the
  link to music is loose. `Scale.lean` only by analogy (sets of distinct intervals).

## Searched and found nothing useful

First scan. "Coven" and "temperament": no hit. "homometric": one hit, mo-65279, about
Riemannian manifolds with matching distance spheres, not the Z-relation (brief read). "maximally
even", "musical scale", "voice leading", "canon" (almost all "canonical"), "tuning" (parameter
tuning), "pitch class", "melody", "harmony": loose matches only. "music": six hits, two of them
music theory (mo-92966, mo-75325); "musical isomorphisms" is differential geometry. "Tonnetz": only
mo-75325. "rhythm": OEIS's "complete rhythm" of n (solved), not musical.

The scan keeps at most 50 hits per term; broad terms were cut off ("canon" 1174, "torus" 706,
"tiling" 576, "cyclic group" 373, "musical scale" 309, "difference set" 249, "spectral set" 196,
"Sidon" 101, "zero-sum" 775). A second pass with narrower terms (or `--per-term` raised for
"Sidon" and "difference set") may find more.

## Next

1. Work in progress: Fuglede's conjecture in dimension 1. The six-neighbour case of Alspach's conjecture
   is proved (`Paths/SixNeighboursAll.lean`).
2. Read a problem's brief before any work: many listed as open are already solved.

## Second search, after the move to PaperLib

Fifty terms from the fields our work now touches (sandpile and critical groups, spanning trees,
tilings of groups, necklaces and Lyndon words, Sturmian and Christoffel words, the three-gap
theorem, Hamiltonian cycles of Cayley graphs, token and Johnson graphs, reconfiguration,
coverings, vertex-transitive graphs, polyominoes, fundamental domains), one page of 50 hits each,
read through the site's API in a browser; exact matches only were sorted, by hand. The raw
answers were not saved. Ten briefs read. No hit at all: "Vuza", "hexachord"; "maximally even",
"well-formed", "three gap", "equal temperament" give loose matches only.

**The list's `solved` flag lags badly**: of ten briefs read, seven said solved while the list said
open (arxiv-2203.15079, mo-285327, arxiv-2009.08444, mo-481931, oeis-a022553, mo-334899,
mo-158635). Read the brief before any work.

New in this search and still open:

| Tag | Id | Kind | Diff. | What it asks (our words) | Link to our work |
|---|---|---|---|---|---|
| B | [alspach-hamilton-decomposition-abelian-cayley](https://lefttosolve.com/p/alspach-hamilton-decomposition-abelian-cayley) | open, Lean statement | 85 | Every connected Cayley graph of a finite abelian group with 2k neighbours splits into k Hamiltonian cycles sharing no edge (Alspach 1984; the brief says k = 2 is known, Bermond, Favaron and Maheo 1989) | The note graphs are such graphs: twelve notes on hexagonal pads have 6 neighbours, so three closed tours of the twelve notes that together use every third and fifth once. Proved in Lean here for four neighbours, and for six when one step goes all round (Dean 2006) (`KnownResultsPaperLib/Combinatorics/Graph/`), and for six in every finite commutative group (`Paths/SixNeighboursAll.lean`); the preprints that claim this and more are in the note |
| B | [arxiv-2504.16205](https://lefttosolve.com/p/arxiv-2504.16205) | open on the site; **proved here in Lean** (`BicirculantConjecture.lean`), nothing sent | 70 | A conjecture that connected graphs with a symmetry of order m in two orbits of m vertices (bicirculants) are Hamiltonian, with listed exceptions | The triads of a note clock under P, L, R are of this kind: the major triads are one orbit of transposition, the minor triads the other. Alspach and Zhang 1989 (Thm 3.1, p. 105) already gives the triad graphs. S. Bonvicini, T. Pisanski and A. Žitnik ([arXiv:2604.21607](https://arxiv.org/abs/2604.21607), abstract) reduce valence 4 and more to cyclic Haar graphs, which are our webs of notes and transpositions of a chord; J. Chen, J. Ou, Y.-L. Qin, B. Xia and K. Yuan ([arXiv:1810.13311](https://arxiv.org/abs/1810.13311) v3, Theorem 1.3 p. 2) claim a Hamiltonian cycle for every connected Cayley digraph of a generalized dihedral group of order at least 4, which would cover those graphs |

The sandpile cluster (mo-484430, mo-355788, mo-484596, mo-484625, mo-484670, mo-178545) is
now has its formal statements proved on the site (table above); two neighbours on spanning trees as a torsor of the sandpile group (arxiv-2203.15079,
mo-285327) are solved on the site, and their merged Lean is worth reading before ours starts.
**Started**: [`problems/sandpile-tonnetz.md`](problems/sandpile-tonnetz.md) (the group of
the note and triad graphs, the factor three between them; the briefs were not re-read, the site is
not reachable from a cloud container).

## Direct `formal-conjectures` scan (commit `6a74b2ec`)

Checked `google-deepmind/formal-conjectures` `main` directly (`6a74b2ec`, 2,110 `.lean` files — 745 commits and 72 new `.lean` files ahead of Left to Solve's `9097e2f9` pin). Zero files are explicitly about music theory; **12** structural / music-adjacent files were not caught by the Left to Solve scan (5 marked **promising**, all Tag B):

| Tag | File in `formal-conjectures` | Status | Promising? | Music / repo link |
|---|---|---|---|---|
| B | `Wikipedia/LovaszConjecture.lean` | `lovasz_conjecture` open | **Promising** | Hamiltonian paths in vertex-transitive graphs — parent conjecture of `FairCayley` / `FairDihedral` / `gillibert-fair-traversal` |
| B | `Arxiv/2211.15847/PeriodicTilingConjecture.lean` (new since LTS pin) | `continuous_periodic_tiling_conjecture_dim_two` open; discrete cases solved | **Promising** | Tiling canons and periodic tilings (`TilingCanons.lean`, `GoodClocks.lean`, `mo-233632`) |
| B | `Arxiv/2408.15611/PeriodicGolayPairs.lean` (new since LTS pin) | open (length 106) | **Promising** | Periodic autocorrelation on `ZMod v` — two-sequence cousin of Lewin's hexachord / Z-relation (`ZModHexachord.lean`) |
| B | `Wikipedia/SnakeInTheBox.lean` | small dimensions solved; bounds open | **Promising** | Longest induced paths/coils in hypercubes — adjacent to `VoiceLeading/VoiceTours.lean` |
| B | `Arxiv/2604.22375/VisiblyPushdownGroups.lean` (new since LTS pin) | `isRegular_preimage_of_isVPL` open | **Promising** | Visibly pushdown languages in groups — adjacent to `Harmony/Pile.lean` and `Grammar/SyntaxDCFL.lean` |
| C | `Arxiv/1903.07334/CirculantButson.lean` (new since LTS pin) | open | no | Circulant matrices over roots of unity & $p$-adic valuations on a note clock (`ZModPeriodicSet.lean`, `GoodClocks.lean`) |
| C | `Wikipedia/SparseRuler.lean` | `wichmann_conjecture` open | no | Minimal complete difference bases — sibling of `mo-264072` (`DifferenceBasis.lean`) |
| C | `Wikipedia/HerzogSchonheimConjecture.lean` | open | no | Partitioning a group into cosets of distinct indices — group-tiling cousin of rhythmic canons |
| C | `Arxiv/1405.4535/DisjointGolombRulers.lean`, `2611.22656/RealGolombRulers.lean`, `2605.14229/LinearMultiplicityRulers.lean`, `2210.16661/PeriodicCostas.lean` (new since LTS pin) | open / mixed | no | Golomb / difference-free rulers & periodic 2D Costas arrays (adjacent to `HexachordTheorem.lean`, `mo-334883`) |
| C | `Arxiv/2209.04540/SpectralSetsAndWeakTiling.lean`, `Paper/WeakTiling.lean` | open / solved | no | Spectral sets and weak tiling alongside `Fuglede` / `TilingCanons.lean` |
| solved | `Wikipedia/AlspachConjecture.lean` | solved (complete graphs) | no | Sibling of `alspach-hamilton-decomposition-abelian-cayley` (`Paths/HexTours.lean`) |
| solved | `Arxiv/2402.13202/CirculantHadamard.lean` | solved in Lean | no | Cyclic autocorrelation & roots of unity on `ZMod n` (`ZModHexachord.lean`) |
