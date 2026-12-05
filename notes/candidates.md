# Candidates (first scan, 2026-12-02)

Found by the first full run of `scripts/lts_scan.py` (all tiers, 2026-12-02: 947 problems, 451 of
them exact matches; its table is `out/lts/scan-<date>.md`, not committed), sorted by hand, then
the briefs (`https://lefttosolve.com/p/<id>/agent.txt`) of the problems kept were read on the same
day. Summaries are our own words: the problems' texts stay on the site (the MathOverflow ones are
CC BY-SA).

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
[`problems/README.md`](problems/README.md) (2026-12-02).

The list's `solved` flag lags: oeis-a185378 and mo-98958 were listed unsolved while their briefs
say solved. Trust the brief.

| Tag | Id | Kind | Diff. | What it asks (our words) | Hearsight link |
|---|---|---|---|---|---|
| A | [mo-92966](https://lefttosolve.com/p/mo-92966) | unformalized | 55 | Count, up to translation, the connected fundamental domains of a finite-index subgroup of ℤⁿ acting on ℤⁿ's square grid; asked from music theory | `Lattice.lean`, `Torus.lean`: the Tonnetz as ℤ² modulo a subgroup |
| A | [mo-75325](https://lefttosolve.com/p/mo-75325) | unformalized | 55 | What is known about quotients of partially ordered groups used in music (frequency space, Tonnetze), where the quotient forgets the order | Survey question: probably no precise statement to formalize; read for sources |
| B | [Fuglede…dim_1](https://lefttosolve.com/p/Fuglede.FugledeConjecture.variants.dim_1) | open, Lean statement | 46 | In one dimension, a bounded set is spectral exactly when it tiles the line by translation | Rhythmic tiling canons on a cycle of n pulses (`Clock.lean`) |
| B | [mo-182266](https://lefttosolve.com/p/mo-182266) | open, Lean statement | 55 | Bound the number of subsets of ℤ/v in which every nonzero difference occurs equally often (cyclic difference sets), by order | Chords on a clock of v notes with a perfectly flat interval content (`Clock.lean`, `ClockLaws.lean`) |
| B | [mo-473013](https://lefttosolve.com/p/mo-473013) | unformalized | 55 | In the plane tiled by hexagons with the reflection group Ã₂, which group elements come from a straight segment between two cells | `Triads.lean`, `Lattice.lean`: P, L, R are reflections of the Tonnetz's triangles across their edges |
| B | [LonelyRunnerConjecture](https://lefttosolve.com/p/LonelyRunnerConjecture.lonely_runner_conjecture) | open, Lean statement | 60 | Runners with distinct constant speeds on a circle: each is at some time far from all others | Loose: speeds as pulses of a polyrhythm on one cycle (`Clock.lean`) |
| B | [oeis-a401165](https://lefttosolve.com/p/oeis-a401165) | open, Lean statement | 45 | As stated on the site: every planar difference set in ℤ/(m²+m+1) is of Singer's kind | Chords where every interval of the clock occurs exactly once (`Clock.lean`); too hard as stated |
| B | [mo-334883](https://lefttosolve.com/p/mo-334883) | unformalized | 55 | A weighted version of Golomb rulers (all weighted sums distinct): shortest ruler for a given count | Golomb and Sidon sets as "no interval twice"; loose |
| B | [arxiv-2610.05068](https://lefttosolve.com/p/arxiv-2610.05068) | open, Lean statement found mis-stated | 70 | Are all the Hamiltonian paths of a graph linked by backbites (keep the start, reverse the ending); conjectured when every vertex has at least n/2 neighbours | The folded graphs of mo-92966: 12 notes on hexagonal pads have exactly 6 neighbours; progressions through all 24 triads. **Chosen 2026-12-03** (found by re-reading the saved scan) |
| C | [mo-233632](https://lefttosolve.com/p/mo-233632) | unformalized | 55 | How hard is it to decide whether a finite subset of ℤⁿ tiles ℤⁿ by the translates of some lattice | `Lattice.lean`: a one-octave block of the Tonnetz is such a tile; close to mo-92966 |
| C | [mo-406910](https://lefttosolve.com/p/mo-406910) | unformalized | 55 | Are the index-p sublattices of ℤ² equidistributed on the modular curve's unit tangent bundle, as p grows | `Torus.lean`: each index-p sublattice gives a torus of p cells, like the Tonnetz's 12 |
| C | [mo-475817](https://lefttosolve.com/p/mo-475817) | open, Lean statement | 55 | Lonely runner on a sphere: n² walkers on n meridians; is there an empty disc of fixed radius around one of them at some time | Figure only |
| C | [arxiv-2111.13688](https://lefttosolve.com/p/arxiv-2111.13688) | open, Lean statement | 70 | How long a runner must wait to be lonely; the site's statement contains the lonely runner conjecture for every n | With the lonely runner row |
| C | [mo-350448](https://lefttosolve.com/p/mo-350448) | open, Lean statement | 55 | Is the largest Sidon set of every finite group of size about the square root of the group's order | The cyclic case (a clock) is classical; the open core is other groups |
| C | [wp-lander-s-conjecture](https://lefttosolve.com/p/wp-lander-s-conjecture) | open, Lean statement | 60 | In an abelian group with a difference set, a prime dividing both the order and the group's size has a non-cyclic Sylow subgroup | Background for mo-182266 |
| C | [mo-326691](https://lefttosolve.com/p/mo-326691) | open | 55 | Count necklaces that contain a given substring | Count rhythms on a cycle that contain a given figure |
| C | [arxiv-1801.02164](https://lefttosolve.com/p/arxiv-1801.02164) | open | 70 | Spectral product domains, and Fuglede for convex polytopes | Background for the Fuglede line only |

### Solved on the site already (read their proofs; figures only)

Their briefs say solved, with the pull request to `lefttosolve2/open-math-agents` that closed each.
Nothing to prove; the merged Lean may be worth reading for definitions.

| Id | What it is (our words) | Hearsight link |
|---|---|---|
| [oeis-a185378](https://lefttosolve.com/p/oeis-a185378) | Formula for binary necklaces of 2n beads, mirror-symmetric, with no palindromic cut (was B in the seed list) | Rhythms that read the same backwards |
| [oeis-a185376](https://lefttosolve.com/p/oeis-a185376) | Its companion: necklaces with a palindromic cut | Same |
| [arxiv-2607.26534](https://lefttosolve.com/p/arxiv-2607.26534) | Fuglede on cyclic groups of square-free order, fast-growing primes (was B) | The state of the cyclic case: read before the Fuglede row |
| [oeis-a236283](https://lefttosolve.com/p/oeis-a236283) | Orbits of 3-subsets of n points under the dihedral group | Trichord classes on a clock of n notes, up to transposition and inversion |
| [oeis-a236332](https://lefttosolve.com/p/oeis-a236332) | The same for 4-subsets | Tetrachord classes |
| [oeis-a032191](https://lefttosolve.com/p/oeis-a032191) | Necklaces with 6 black beads | Hexachords (or six-onset rhythms) up to rotation |
| [oeis-a203399](https://lefttosolve.com/p/oeis-a203399) | Equivalence classes of 2-coloured necklaces (see the site) | Rhythm classes |
| [mo-264072](https://lefttosolve.com/p/mo-264072) | Smallest sets whose differences cover a cyclic group of prime order (difference bases) | Fewest notes that reach every interval |
| [mo-364129](https://lefttosolve.com/p/mo-364129) | Simultaneous vanishing rational relations among N-th roots of unity | Background for Fuglede and tilings (Lam–Leung) |
| [arxiv-2603.15830](https://lefttosolve.com/p/arxiv-2603.15830) | Necklaces, subset sums and cyclic permutations | Rhythm counting |
| [mo-98958](https://lefttosolve.com/p/mo-98958) | Which circulant graphs on ℤ/n have an invertible adjacency matrix | Interval graphs on the clock |

## What the briefs show (A and B)

Read 2026-12-02. "Attempts" are the site's public log at that date.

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
  appear at v = 7 (order 2), 11 (3), 13 (3), 15 (4); a clock of 12 has only the trivial ones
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

First scan, 2026-12-02. "Coven" and "temperament": no hit. "homometric": one hit, mo-65279, about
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

1. Choose two or three (PLAN.md, phase 3). Suggested first: mo-182266 small cases, a statement for
   mo-92966, Fuglede's H2 on ℤ/12.
2. Build the Lean project (phase 0) before any proof.
