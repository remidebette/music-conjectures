# Paths through every note or chord, linked by backbites (arxiv-2610.05068)

| | |
|---|---|
| Id | [arxiv-2610.05068](https://lefttosolve.com/p/arxiv-2610.05068) · source: A. Kazazi, "Connectivity of the reconfiguration graph of Hamiltonian paths", [arXiv:2610.05068](https://arxiv.org/abs/2610.05068) (4 October 2026) |
| Kind | open on the site, with a Lean statement that the site's review found mis-stated |
| Difficulty | 70/100 |
| Tag | B: the folded graphs of [mo-92966](mo-92966.md) (notes of a grid, triads of the Tonnetz) |
| State | brief now flags **`STATUS: ONLY A MIS-STATED VERSION WAS PROVED`** (PR #39195); genuine problem remains open pending a corrected statement in a GitHub issue. Chosen as the problem after mo-92966 |

**In one paragraph.** Backbites link all the progressions through the 24 triads and all the rows of 12
notes on square and on hexagonal pads (proved). They do not link all Hamiltonian paths of every
vertex-transitive graph (proved: a graph on 120 vertices). They do when every vertex has at least n/2
neighbours, the paper's conjecture (proved, after an outside proof). Whether a crossing on every Hamiltonian path is
enough is open; it is proved for paths and cycles that differ by few steps, for at most 8 vertices, and
for graphs of any size under either of two added hypotheses, for wheels of any size and for eight families of
graphs of any size. On any number of notes they link all rows of
steps 1 and 3, 1 and 4, 2 and 3, and 3 and 4 (proved), on any even number of notes those of two steps that add up to half the octave (proved), on any
multiple of three those of any step with a third of the octave (proved), and
on at most 33 notes those of any two steps (proved). On any even number of notes they link all rows of two odd steps
(four different neighbours at each note; proved, `BackbiteTwoOdd.lean`), and more generally on a finite commutative
group when both steps change a colour, as on a grid closed up both ways with even sides (proved,
`BackbiteOddSteps.lean`), and on any graph made of tiles of four notes that no two notes cut
(`BackbiteBoards.lean`).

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

## Proved in Lean

No `sorry`, no `native_decide`; axioms propext, Classical.choice and Quot.sound. The move and its
conventions are Kazazi's (p. 1, Observation 2.1 p. 3); the Lean wording and the proofs are ours. Files are
in `MusicConjectures/Paths/`.

### Definitions

`Backbite.lean`: a Hamiltonian path as a list (`IsHamPath`), the backbite at the first vertex
(`BackbiteAt`), a move (`Move`: a backbite, or reading the path the other way), paths joined by moves
(`Linked`), and `BackbiteLinked G`: any two Hamiltonian paths of G are linked. Moves keep paths Hamiltonian
and can be undone (`Linked.symm`), and the property passes along isomorphisms (`BackbiteLinked.iso`).

The bridges to the libraries: `isHamPath_iff_walk` (Mathlib's Hamiltonian walks),
`isHamPath_iff_isPathList` and `backbiteAt_iff_posaRotateList` (PaperLib's path lists and Pósa rotation),
`HamCycles.mem_hamCycles_iff` (Mathlib's `Walk.IsHamiltonianCycle`), `TriadCycles.triadIso`, `plrIso` and
`BackbiteStuck.G20Iso` (Mathlib's Cayley graphs).

### The music graphs

| Graph | Statement | Where |
|---|---|---|
| 24 triads under P, L, R | all paths linked (Theorem A) | `BackbiteTriads.lean`, `backbiteLinked_plr` |
| | 5 640 paths, 1 488 with joined ends | `card_hamPaths_plr`, `card_endsJoined_plr` |
| | 62 Hamiltonian cycles | `BackbiteCycles.lean`, `card_hamCycles_plr` |
| 12 notes, steps 3 and 4 | all paths linked (Theorem B) | `BackbiteNotes.lean`, `backbiteLinked_thirds` |
| | 4 128 paths, 1 512 with joined ends | `card_hamPaths_thirds`, `card_endsJoined_thirds` |
| | 126 Hamiltonian cycles | `BackbiteCycles.lean`, `card_hamCycles_thirds` |
| 12 notes, steps 3, 4 and 7 | all paths linked (Theorem C) | `BackbiteOre.lean`, `backbiteLinked_hexNotes`; by enumeration, `BackbiteHex.lean`, `backbiteLinked_hex` |

- **How, for A and B** (`BackbiteCheck.lean`, `linked_of_cert`). An enumerator proved complete lists the
  paths ending at one vertex (470 for the triads, 688 for the notes); the 24 transpositions and inversions
  move every path onto one of them; a tree of backbites links each listed path to the image of a root by a
  symmetry. The certificate is printed by `scripts/backbite_cert.py` and checked by the kernel.
- **How, for C** (`BackbiteKeys.lean`, `linked_of_keys`). 51 932 paths end at one note, too many to list.
  The kernel runs the enumerator from 30 seeds, and each path finds its move in a search tree keyed by the
  path read as a number in base 12 (`scripts/backbite_keys.py`). About 4 min and 21 GB; its own target,
  `lake build BackbiteHex`. Since then the result also follows from Conjecture 7.8 (below) without
  listing the paths.

### A vertex-transitive graph whose paths are not all linked

`BackbiteStuck.lean`, `not_linked_stuck` and `not_vertexTransitiveConjecture`. We had conjectured that
backbites link all Hamiltonian paths of a connected graph whose symmetries move any vertex to any other.
It is false for G₂₀ = Cay(S₃ × ℤ/20, {(a, 0), (b, 1), (b⁻¹, −1)}), a = (0 1), b = (0 1 2): 120 vertices with
three neighbours each.

- The graph is one of P. Wu and Q. Peng, "Two-ended Pósa rotations can get stuck in cubic Cayley graphs",
  [doi:10.5281/zenodo.24621623](https://doi.org/10.5281/zenodo.24621623) (2026), Theorem 1, p. 1. They show
  a stuck path on all vertices but one, so that the graph *less a vertex* fails (Corollary 2, p. 2), and say
  nothing on the Hamiltonian paths of the graph itself.
- Our path uses their idea of two halves joined at their roots (Lemma 4). Cut the graph in two bands of 10
  layers. In each, a path through the 60 vertices whose free end only has neighbours in the band reaches 26
  paths. Together: 26 × 26 = 676 paths, out of which backbites never lead (`scripts/backbite_stuck.py`).
- The Lean proof is an invariant: every reached path splits into two halves from two lists of 26, each
  closed under backbites at its free end. About 40 s and 7.6 GB.
- **Extended to every m ≥ 20** (`BackbiteStuckFamily.lean`, `not_backbiteLinked_Gm`, `connected_Gm`,
  `vertexTransitive_Gm`): reusing the 10-layer halves `BackbiteStuckData.halvesY` and adding 26 closed
  11-layer halves (`BackbiteStuck11Data.halves11`, printed by `scripts/backbite_stuck_family.py`), each
  forced top-layer swap edge stretches by any multiple of 3 layers via a straight U-turn tube (since
  `gB ^ 3 = 1` in `S₃`), keeping free ends in layers 1–6 and 676 reachable paths. Pairing (10, 10),
  (10, 11) and (11, 11) via the mirror automorphism `(g, h) ↦ (gB⁻¹ * gA * g * gA, -1 - h)` covers all
  `m ≥ 20` (zero warnings, standard axioms only).
- Our music graphs are not touched. G₂₀ is the generalized Petersen graph GP(60, 19) (Wu and Peng, p. 2), and
  no cubic Cayley graph of the dihedral group of order 120 by three reflections is isomorphic to it (their
  short cycles are counted differently, by computer).

### The paper's conjecture (`BackbiteOre.lean`)

**Kazazi's Conjecture 7.8 holds** (`kazaziConjecture`), and more generally backbites link all Hamiltonian
paths under Ore's condition, that the degrees of two non-neighbours add up to at least n
(`backbiteLinked_of_ore`).

- **The induction is not ours.** It is Estereg's (see "What others have done"): go from the complete graph
  down, one edge uv at a time, and replace each path that uses uv by a nearby path that does not.
- **What is ours** is the step between two neighbouring paths, 3 304 computer-found cases there. Call
  *shadow* of a path P of G + uv a Hamiltonian path of G with at most 2 steps out of P. The shadows of two
  paths one backbite apart differ by at most 2 + 1 + 2 = 5 steps, and under the crossing property paths that
  differ by at most 5 steps are linked (table below). So only the tables for up to 6 joints are used.
- **Shadows come from crossings** (`HasCrossing.exists_shadow`). If G + uv has the crossing property too, a
  path of G + uv closes into a cycle at its crossing, and opening the cycle at uv gives the shadow. So
  between two graphs with the crossing property that differ by one edge, if the paths of the larger are all
  linked, so are those of the smaller (`CrossingProperty.backbiteLinked_of_edge`). Ore's condition is kept
  when edges are added, so this is all that is needed.
- **Only the full graphs matter** (`CrossingProperty.backbiteLinked_of_full`). Call a graph *full* when it has
  the crossing property and loses it whenever an edge is added. If the paths of every full graph are linked,
  so are those of every graph with the crossing property.
- **The larger graph may also lose the property** (`CrossingProperty.backbiteLinked_of_sup_edge`): when the
  degrees of u and v add up to at least n, the shadows exist all the same.

### Two stronger statements

The degree condition of Conjecture 7.8 has two well-known consequences. The folder
`kazazi-backbite-conjecture` of [`Estereg/math-results`](https://github.com/Estereg/math-results) asks whether
each alone is enough to link all Hamiltonian paths; both questions are open.

- **Crossing.** A *crossing* of a Hamiltonian path w₁ … wₙ is an index i with w₁ next to wᵢ₊₁ and wₙ next
  to wᵢ. The hypothesis: *every* Hamiltonian path has one (`CrossingProperty`).
- **Closure.** Join two non-neighbours whose degrees add up to at least n, again and again. The hypothesis:
  the result, the n-closure, is the complete graph (J. A. Bondy and V. Chvátal, "A method in graph theory",
  Discrete Math. 15 (1976) 111-135: the k-closure and Proposition 2.1, p. 113; one step, (2.1), p. 112).

**Which graphs have the crossing property** (`BackbiteCrossing.lean`). Those with Ore's condition, that the
degrees of two non-neighbours add up to at least n (`crossingProperty_of_ore`), so those with Dirac's, that
every degree is at least n/2 (`crossingProperty_of_dirac`), so the 12 notes on hexagonal pads
(`crossingProperty_hexNotes`). The conditions are hypotheses of O. Ore, "Note on Hamilton circuits", Amer.
Math. Monthly 67 (1960), Theorem 2, p. 55, and of G. A. Dirac, "Some theorems on abstract graphs", Proc. London
Math. Soc. (3) 2 (1952), Theorem 3, p. 71 (whose proof is not this count). The count on a Hamiltonian path is in
Bondy and Chvátal, proof of (2.1), p. 112, credited to Ore, who makes it on a cyclic arrangement of the
vertices; in Lean, `KnownResults/Combinatorics/Graph/OreCrossing.lean`.

### Towards the crossing statement

A *loop* is a Hamiltonian cycle D of G, and a *joint* of a path is a step of it that is not an edge of D. A
path without joints is the loop with one edge left out. The chain, file by file:

| Hypothesis | Conclusion | Where |
|---|---|---|
| crossing property | enough to link the paths with joined ends | `BackbiteCrossing.lean`, `backbiteLinked_iff_endsJoined` |
| none | a path with at most 2 joints is linked to the loop | `BackbiteNear.lean`, `loopsLinked_two` |
| none | two cycles that differ by at most 3 edges are linked | `linked_of_card_sdiff_le_three` |
| none | with 4 edges, not always: a graph on 12 vertices | `exists_not_linked_of_card_sdiff_eq_four` |
| crossing property | a path with at most 6 joints is linked to the loop | `BackbiteJoints.lean`, `CrossingProperty.loopsLinked_six` |
| crossing property | two cycles that differ by at most 7 edges are linked | `CrossingProperty.linked_of_card_sdiff_le_seven` |
| crossing property | two paths that differ by at most 5 steps are linked | `CrossingProperty.linked_of_joints_steps_le_five` |
| crossing property, and the step from k to k + 1 joints for k ≥ 6 | all paths linked | `CrossingProperty.backbiteLinked_of_step_six` |
| crossing property, and one cycle as a hub (below) | all paths linked | `BackbiteSpread.lean`, `CrossingProperty.backbiteLinked_of_hub` |
| two crossings on every path, at least n − 8 places apart | all paths linked | `backbiteLinked_of_far_crossings` |
| crossing property on G and on G + uv, paths of G + uv linked | all paths of G linked | `BackbiteOre.lean`, `CrossingProperty.backbiteLinked_of_edge` |
| crossing property, and all paths linked on the full graphs that contain G | all paths linked | `CrossingProperty.backbiteLinked_of_full` |
| crossing property, and all paths linked without one of two twins | all paths linked | `BackbiteTwins.lean`, `CrossingProperty.backbiteLinked_of_twins` |
| crossing property, a vertex joined to all others, and all paths linked without it | all paths linked | `BackbiteCone.lean`, `CrossingProperty.backbiteLinked_of_centre` |
| a loop of any length and a vertex joined to all of it (a wheel) | crossing property, and all paths linked | `IsLoop.crossingProperty_wheel`, `IsLoop.backbiteLinked_wheel` |
| a small graph passes a finite check | all paths linked on every graph got by replacing chosen vertices by groups of twins | `BackbitePatterns.lean`, `Pattern.backbiteLinked_of_check` |
| crossing property, at most 8 vertices | all paths linked | `CrossingProperty.backbiteLinked_of_card_le_eight` |

- **Up to two joints.** Join an end of the path to its other neighbour in D: one or two such backbites give a
  joint fewer, unless each end closes a *ring*, a stretch whose two extreme vertices are neighbours in D. Each ring has a
  joint, and the path leaves the first by another: three at least.
- **From joints to steps** (`BackbiteExchange.lean`). Close the second path by its crossing. The cycle keeps
  all its steps but one, so a path that differs from it by k − 1 steps has at most k joints.
- **From 3 to 6 joints.** The path is cut at its joints in blocks of any length, and the loop meets them in
  finitely many orders. For each order a certificate gives a chain of paths, each at most J − 2 steps from
  the next (J the number of joints), down to one with fewer joints or a longer common stretch; or it asks
  for the crossing of a path and has one certificate for each place of the cut. `BackbiteBlocks.lean` and
  `BackbiteOrders.lean` prove the checker (`Blocks.check_sound`, `Blocks.succ_of_tree`);
  `scripts/backbite_blocks.cpp` finds the certificates, and the kernel checks them
  (`BackbiteJointsThree.lean` to `BackbiteJointsSix.lean`: 29, 165, 1 228 and 10 449 leaves).
- **A hub, for graphs of any size.** Suppose that, for one Hamiltonian cycle D, each path with at least 7
  joints is linked to a path that contains a longest stretch T it has in common with D and has a crossing
  that leaves T whole. Such a crossing makes the common stretch longer (`IsLoop.grow_of_crossing`), so every
  path is linked to D. This does not settle the crossing statement: the added hypothesis says where
  crossings fall.

### One step is half the octave (`BackbiteLadder.lean`)

**On any even number n of notes, let the steps be a and n/2, with a neither 0 nor n/2: backbites link all
rows** (`backbiteLinked_zmod_half`; for any commutative group, `backbiteLinked_circulantGraph_half`). These
graphs are closed ladders: the steps a are the rails, the half octaves the rungs. If the steps a reach every note, the rails form one
ring and the ladder is twisted (a Möbius ladder); if they reach half of the notes, n/2 being odd, there are two rings (a
prism); otherwise there is no row at all. The Lean theorem is about ladders in general
(`IsLadder.backbiteLinked`), so it has every prism, with n/2 even too.

- **Fewer rungs.** Inside a row, a note misses exactly one of its three neighbours. Let s be the first note and
  w its other neighbour by rail, the one that does not follow it. If w is reached by its rung, the backbite from s
  to w removes that rung. If w is the last note, the row is closed and turns open at a rung. Following the forced
  notes from s leaves two more forms, which become one of the first two after one backbite, and rows with
  at most one rung.
- **One rung, one ring.** The row is then within one step of the ring of rails, and `loopsLinked_two` ends the proof.
- **One rung, two rings.** Cut a rail and its image half an octave away, and join the two rings by the rungs at the cut. A
  row with one rung is within two steps of the ring so made at either side of that rung. Two rings cut at
  neighbouring rails differ by three edges, so their rows are linked; go round the ladder.

**Triads under three equally spaced moves** (`BackbiteLadderTriads.lean`, `backbiteLinked_triad`). Let the major triad on r
move to the minor triads on r + k − d, r + k and r + k + d. The middle move gives the rungs, the other two the rails: backbites link
all paths, for every n. The graph is connected when d is coprime to n; there is then one ring for n odd, two for n even. On 12
notes, C major to A, E and B minor is an example (k = 4, d = 5), or to F, C and G minor (k = 0, d = 5). P, L and R are not
equally spaced; Theorem A covers them. Up to multiplying the note clock and transposition there is one such
kind for each n. A program (`scripts/backbite_ladders.py`) that looks for rungs in every way, and not only as one of the moves, finds no other triad graph that is
a closed ladder, from 5 to 40 notes (enumeration, not proof). That these graphs are prisms (n even) and Möbius
ladders (n odd) is known: Hladnik, Marušič and Pisanski, *Cyclic Haar graphs*, Discrete Math. 244 (2002), pp. 139–140.

The proof uses the ladder all along: with two steps in general a note has four neighbours and misses two, and much
less is forced.

### Two steps that add up to half the octave (`BackbitePairs.lean`)

**On n = 2m notes, m ≥ 3, let the steps be a and b with a + b = m or a − b = m: backbites link all rows**
(`backbiteLinked_zmod_add_half`). No list of cases is used, and n has no upper bound.

- **The graph is a necklace of pairs** (`IsNecklace`). The notes v and v + m, half an octave apart, make a pair. They are
  not joined and have the same four neighbours, the two pairs next to theirs. When there is a row, a is
  prime to m, and the m pairs form one ring. The Lean theorem is about such necklaces in general
  (`IsNecklace.backbiteLinked`).
- **Which steps.** One of a and b is then prime to n, so up to a unit there is exactly one such pair of steps for each even n: 1 and m − 1.
  On 6, 8, 10 and 14 notes it is a multiple of steps 1 and 2, 1 and 3, 1 and 4, and 3 and 4. On 12 notes and
  on every even number from 16 on, it is none of the families proved above (computed to 400 notes). To 33 notes
  that is 10 pairs, which had their proof one by one; from 34 on the result is new here. It is not the case of the ladders, where one step *is* half the octave.
- **From any row to a climb.** Number the pairs round the ring. A climb is a stretch of the row that goes up by one pair at each step.
  Among all rows linked to the given one, take one with a longest climb, and among these one with as few notes as possible after
  it. If the climb is at an end of the row, a backbite from that end makes it longer, unless it is the whole
  row. If it is inside, the row turns back on both sides of it, at notes whose pairs are then complete.
  The first note of the row is joined to nothing after the climb (such a backbite would leave fewer notes after it). From this the climb has
  exactly four notes, and the notes after it either stop where a pair above would be left with a missing neighbour, or
  climb by four again with fewer notes after them. Both are impossible.
- **From climb to climb.** A climb that is a whole row goes twice round. A stretch at the front of a row whose first and last notes are such a pair can be
  turned round with one backbite, in any graph (`linked_twin_front`). Three such turns, and two turns of closed rows, exchange the two passes
  from any pair on (`linked_swap`). These exchanges give every climb.

A first proof by hand counted the edges of a row between neighbouring pairs, and removed the places with three such edges one
at a time. The Lean proof takes the longest climb instead, which needs less counting.

### One step a third of the octave (`BackbiteThirdOfOctave.lean`)

**On n = 3m notes, let one step be m, a third of the octave, and the other any step a: backbites link all rows**
(`backbiteLinked_zmod_third`). So semitones and major thirds on 12 notes, and the same shape on any multiple of three.

- **The graph is a ring of layers** (`Layered`). The three notes v, v + m, v + 2m make a layer. They are joined two by two
  (**rungs**), and each is joined by the step a to one note of the layer before and one of the layer after (**rails**). When there is a row, a is
  prime to m, and the m layers form one ring; going once round it leads t = a lines further, modulo 3.
- **Which steps.** Up to a unit, 1 and m, and also 3 and m when m is no multiple of 3. To 33 notes the pairs of steps had their proof
  one by one, and the general argument starts at m = 9.
- **Blocks.** The place between two neighbouring layers is a **gap**; it is **full** in a row when its three rails are in the row. A
  **block** is a stretch of full gaps, and it is near the first note when this note is in the last layer of the block or in the next one.
- **Two lists of cases, for every m.** A case is a partial row: strands of named notes, with gaps between them. It is closed by a few backbites, or by a
  case treated before, seen from another note, upside down or with its lines turned; else a question splits it (where is this note? what comes after it, or
  before it?). A question may have no possible answer; then no row has the shape. From any row, the first list (114 cases, at most 5 backbites) gives a row with fewer
  rungs, or whose ends are a rail apart (then a rung can be taken away), or with a full gap near its first note. The second list (1 079 cases, at
  most 7 backbites) makes a block longer, or takes rungs away and leaves the block; it takes away no rail deep in the block, so it holds as long as five gaps are free.
- **The last gaps: folding.** With s gaps free, fold the long block: its first and last layers stay, and a single edge that no
  backbite may take away stands for each of its three lines (`BackbiteFold.lean`, for any graph with such forced stretches). What is left is a ring of s + 1 layers, whatever
  the size of the block. Lists for s = 4 and s = 3, for t = 0 and t = 1 (t = 2 is the mirror image), bring the block to m − 2 gaps, and with s = 2
  all rows with the same block are linked.
- **Going round.** One of these last rows goes up a line, down the next and up the third: it has one more full gap. So it also belongs to the block one layer further, and
  the rows of two neighbouring places are linked. Going round the ring links all.

`scripts/backbite_layers.py` finds the lists, 5 508 cases in all; the kernel checks them in less than a minute. The rules
(`BackbiteLayersRules.lean`, `BackbiteLayersLast.lean`) and the folding hold for layers of any number k of notes in a ring; only the lists are for k = 3.

### The rows with the fewest rungs (`BackbiteFewestRungs.lean`)

**On any number of notes, take any two steps a and b, a of order at least 3. The steps a alone split the notes into d cycles. A row
uses the step b at least d − 1 times (`index_le_joints`), and the rows that use it exactly d − 1 times are all linked**
(`linked_of_fewest_steps`, for any finite commutative group; `linked_of_fewest_steps_zmod` on the note clock, where d = gcd(n, a)). For
a ring of layers the steps b are the rungs (`Layers.Layered.linked_of_fewest_rungs`).

- **One run on each cycle.** Such a row goes once round each cycle of rails, then takes a rung to the next cycle (`Rails.exists_rowOf`).
- **Folding.** One backbite for each cycle glues it to the loop made of those before. The row becomes a **loop**: a row whose two ends
  are neighbours, which can be opened anywhere. Two neighbouring cycles are glued at one place, by two rungs side by side.
- **Sliding.** Two backbites move a gluing place by one. Two cycles hung on the same one may not use the same place; the inner
  one is moved out of the way first. So all the loops with the same open pair of cycles are linked.
- **The open pair.** The d cycles close up in a ring, and in a loop one neighbouring pair is not glued. Two backbites take the first cycle
  from one side and hang it on the other.

So one thing is left for all the rows of two steps: that a row with more than d − 1 steps b is linked to a row with fewer.
On the way the number may have to go up. By computation, on every row (`scripts/backbite_rungs.cpp`), one more is enough for layers of
4 notes (6 to 10 layers, but for one ring of 10 layers up to a mirror) and of 5 notes (5 to 8 layers); for 6 layers of 6 notes with turn 0, 16 rows need two.

### Lowering closed rows on rail-and-rung graphs (`BackbiteTight.lean`)

These are steps toward lowering closed rows above the fewest rungs and linking all rows of a graph
with `d ≥ 2` rail cycles of `N ≥ 3` notes (`Backbite.Rails`); they do **not** link all rows yet.
The level of a path is `rungs + lineDist`, where `lineDist` is the cyclic distance between the
lines of its two ends modulo `d`. Adding a rail in a backbite never raises the level (`level_backbite_rail_le`),
and `BoundedLinked` records sequences of moves that stay at or below a bound `L`.

For a closed row with `L` rungs opened at a rung (`L - 1` rungs, ends one line apart, level `L`),
all staying at level at most `L`. Each lemma takes its local pattern as a hypothesis; "tight" and
"box" are not defined in Lean, and it is not proved that every closed row has one of the patterns.

- **Non-tight closed rows:** a parallel rail gap reaches `L - 2` rungs in 1 backbite
  (`parallel_gap_lowers`); a crossing at a rung reaches `L - 2` rungs in 2 backbites
  (`crossing_rung_lowers`), both with ends at most 2 lines apart.
- **Boxes and interlaced boxes:** a box slides one step in 3 backbites (`slide_step`), drops to
  `L - 2` rungs with ends at most 2 lines apart in 1 backbite when either run beyond it has length
  1 (`box_end_q`, `box_end_q'`), and two interlaced boxes at a single-note run close to a closed row
  with `L - 4` rungs in 3 backbites (`box_pair_closes`).
- **Tight closed rows without a box and smooth-for-smooth prefixes:** three local escape lemmas
  (`three_move_tight_no_box`, `four_move_rail_then_gap`, `rail_flip_step`), together with
  `RailWalk` lemmas allowing any finite sequence of rail-for-rail backbites and reversals before
  the final step (`railWalk_preserves`, `railWalk_then_rm_rung`, `railWalk_then_rung_close_line`,
  `railWalk_then_flip`, `railWalk_then_rung_and_gap`, `railWalk_then_rung_rail_gap`).
- **Level-preserving `ZipWalk` prefixes:** extends `RailWalk` with end-distance-preserving
  rung-for-rung steps and two-move bounces (`J → R` onto the opposite end's line, temporarily raising
  `rungs` by 1 and dropping `lineDist` to 0, followed by `R → J` at either end, restoring `rungs`
  and `lineDist = 1`), preserving `rungs`, `level`, and end-line distance (`railWalk_to_zipWalk`,
  `zipWalk_preserves`). The five endings of `RailWalk` hold after a `ZipWalk` too
  (`zipWalk_then_rm_rung`, `zipWalk_then_rung_close_line`, `zipWalk_then_flip`,
  `zipWalk_then_rung_and_gap`, `zipWalk_then_rung_rail_gap`), all through
  `zipWalk_then_of_railWalk`.

Why the bounces, by computation only (not in Lean, and no script for it is kept here): a `RailWalk`,
even together with rung-for-rung steps at `lineDist = 1`, does not lead out of every tight closed
row without a box. On `d = 3`, `N = 21`, `L = 12`, such a row (nine runs of 5 notes and three of 6)
reaches only 48 paths with `L - 1` rungs and ends one line apart, and none of them has an ending;
the way out passes through paths with `L` rungs and both ends on one line. On `d = 3`, `N = 12j`,
`L = 12`, the rows that wind forward with every run of `3j` notes need 2, 4 and 5 bounces for
`j = 2, 3, 4`.

Still open: showing that every tight closed row without a box above the fewest rungs admits a
`ZipWalk` prefix and ending, returning to a closed row at level at most `L`, and reaching some closed
row from an arbitrary open row.

### Low closed rows winding once with `L = d + 2` (`BackbiteLowWinding.lean`)

These are steps toward closing case `(C)` of the two-step reduction on rail-and-rung graphs
(`Backbite.Rails`, `d ≥ 2`, `N ≥ 3`); they do **not** yet link all rows of a graph.
For a closed row winding once around the `d` lines, every pair of neighbouring lines has an odd
number of rungs, so the smallest case above the minimum `L = d` is `L = d + 2`: one pair of
neighbouring lines is crossed `3` times and every other pair once.

- **`same_dir_box_closes` / `same_dir_box_closes_to_min`:** opening a closed row with `L` rungs at
  a rung `a₀ → a₁` of a same-direction box `(a, c)`
  (`a₁ :: M₁ ++ [c₀, c₁] ++ M₂ ++ [a₀]`, with rails `a₁ c₁` and `a₀ c₀`) closes in `1` backbite
  at level at most `L` to a path with `L - 2` rungs and level `L - 2` whose ends `c₀, a₀` are
  joined by the rail `a₀ c₀`. For `L = d + 2`, the resulting closed row has `d` rungs.
- **`triple_crossing_unzip` / `triple_crossing_unzip_to_min`:** opening a closed row with `L`
  rungs at `a₀ → a₁` in the configuration
  `a₁ :: M₁ ++ [b₁, b₀] ++ M₂ ++ [c₀, c₁] ++ M₃ ++ [p', p] ++ M₄ ++ [a₀]`
  (rungs `a₀ a₁`, `b₁ b₀`, `c₀ c₁`; rails `a₁ p`, `p' p`, `a₀ b₀`, `b₁ c₁`; `b₁` on the line of
  `a₁`) reaches `L - 3` rungs and level `L - 2` in `3` backbites staying at level at most `L`.
  For `L = d + 2`, this reaches `d - 1` rungs directly. Here `p'` and `c₁` are different notes.
- **`triple_crossing_unzip_short` / `triple_crossing_unzip_short_to_min`:** the same three moves on
  `a₁ :: M₁ ++ [b₁, b₀] ++ M₂ ++ [c₀, c₁, p] ++ M₄ ++ [a₀]`, that is when `p'` is `c₁`. Lines of
  exactly four notes need this version.
- **`winding_d_add_two_cases`:** on `N ≥ 3` columns (with `r = 0`, distinct columns `a, b, c`, and
  the first interval of line `0` being `{0, …, a}` with `a + 2 < N`), every cyclic-interval
  partition of line `1` into an arc from `a` to `b` avoiding `c` and the complement starting at
  `c` falls into either a same-direction box `(a, c)` (`(b, c) = (N - 1, a + 1)` or
  `(a, b, c) = (0, 1, N - 1)`) or the unique triple-crossing unzip geometry
  `(a, b, c, p) = (N - 3, N - 2, N - 1, N - 4)` with `4 ≤ N` (`triple_crossing_unzip` for `N ≥ 5`,
  `triple_crossing_unzip_short` for `N = 4`).

Still open in Lean: formalizing the bridge from an arbitrary closed row winding once with
`L = d + 2` to these hypotheses, plus all of `(C)` for `L ≥ d + 4`, `(A)`, and `(B)`.

### Steps 1 and 3, 1 and 4 (`BackbiteOneThree.lean`, `BackbiteOneFour.lean`)

**On any number n of notes, backbites link all rows of steps 1 and 3** (`backbiteLinked_one_three`), **and all rows of steps 1 and
4** (`backbiteLinked_one_four`); so for steps u and 3u, u and 4u, when u is coprime to n (`backbiteLinked_mul_three`,
`backbiteLinked_mul_four`). On 12 notes: semitones and major thirds; and, with u = 5, **fourths and minor thirds, fourths and major thirds**
(`backbiteLinked_fourths_minorThirds`, `backbiteLinked_fourths_majorThirds`).

Call a *rail* a step of 1 and a *jump* a step of 3 (or 4). If backbites always lead from a row with a jump to one with fewer jumps,
every row is linked to the ring of rails, whose rows are linked. When the two ends of a row are a rail apart, the row closes into
a ring with as many jumps, which opens at a jump: one jump fewer.

- **A tree of cases** (`BackbiteTree.lean`). What the row does near its first note is cut into cases by questions: where is this note, what
  follows it, what comes before it. In each case at most 6 backbites give fewer jumps, or bring the ends a rail apart, or reach a row whose
  first step is of a kind already settled, or close by induction.
- **The induction.** The backbites make no more jumps than they take away, and the new row, seen from its own first note and in the
  direction of its first step, begins as the old one did. What must go down is the part of the row left after the note one below the first; or, if that
  part stays the same, the part left after the note five below (steps 1 and 4 only). One measure serves the whole tree, so the inductions cannot go round in a circle.
- **Why an induction is needed.** For steps 1 and 3 and n even, the row 0, 1, −2, −1, −4, −3, ... loses no jump before n/2 − 1
  backbites (computed, 14 to 30 notes): no fixed number of backbites is enough.
- **The check.** A tree is written as a list of numbers. `of_run` proves that a list that passes the check is right, and the
  kernel runs the check.
- **How long.** Steps 1 and 3: 123 operations for 17 notes or more, and short lists of their own from 9 to 16. Steps 1 and 4: 2 761 operations (820 cases
  for the rows that begin with a rail, 102 of them by induction) for 26 notes or more, and lists of their own from 8 to 25. The long lists place no note further than
  15 from the first; they are read on the integers for n large, and modulo n below. Fewer notes: the paper's conjecture (`BackbiteOre.lean`) is enough.
  The checks take about 2 seconds for steps 1 and 3 and about 70 for steps 1 and 4, none more than about 6 (measured on one machine).

### Steps 2 and 3 (`BackbiteTwoThree.lean`, `BackbiteTwoThreeLoop.lean`)

**On any number n of notes, backbites link all rows of steps 2 and 3** (`backbiteLinked_two_three`); so for steps 2u and 3u, when u is
coprime to n (`backbiteLinked_mul_two_three`). On 12 notes: whole tones and minor thirds. Now a *rail* is a step of 2 and a *jump* a step of 3.

- **Why trees of cases are not enough.** For n even the steps of 2 make two rings, and a row with one jump (0, 2, ..., −2, then −5, −7, ..., −3) cannot
  lose it. Call *turn-back* the two jumps from −3 to 0 and from −5 to −2 with their rails 0 to 2, −1 to −3, −2 to −4 and −5 to −7:
  it joins the two strands above it, and the two below.
- **Four trees** (`Trees`). A row that starts with a jump loses one. A row that starts with a rail loses a jump, or is linked to one with no more jumps
  whose ends are closed by a turn-back. If the ends of a row are a jump apart, it loses a jump or is itself closed by a turn-back (two trees, one for each direction; no induction).
- **Every jump is in a turn-back** (`cut`, `Trees.exists_good`). Close a row with a turn-back into a cycle, and suppose no jump can be lost. Cut the cycle at any other jump:
  the new row has as many jumps, so that jump belongs to a turn-back too.
- **One turn-back** (`Good.rail`). From the first one go up to the next: the two strands between them close on themselves and leave notes out, which a
  cycle through all notes cannot do. So the cycle has two jumps, and the row that follows it one or two.
- **n odd.** The steps of 2 make one ring, and a row with at most two jumps loses one (`IsLoop.exists_linked_joints_lt`): there was no such cycle.
- **n even** (`linked_row_succ`). These cycles are the n places of the turn-back, and neighbouring ones are 3 backbites apart. Write A for the notes 6, 8, ..., 0 and E for 7, 9, ..., 1.
  The first cycle, cut between 4 and 6, is the row A, 3, E backwards, 5, 2, 4. Backbites from 6 to 3, from 0 to 2 and from 5 to 3 give E backwards, 5, 3, A, 2, 4, whose ends 1 and 4 are a
  jump apart: closed, it is the cycle one note higher.
- **How long.** 810 operations in the four lists, for 19 notes or more, and short lists of their own from 12 to 18; on the integers from 27 notes on, modulo n below. Up to 8
  notes the paper's conjecture is enough, but for 5, where the steps of 3 are steps of 2; 9, 10 and 11 notes are steps 1 and 3 or 1 and 4 multiplied by a unit. The
  module takes about 15 seconds and 0.9 GB (measured on one machine).
- **Before Lean.** A second program that shares no code with the search (`scripts/backbite_induction.py`) accepts the four trees. Rows of 11 to 17 notes, all of them: the
  only ones that lose no jump are those with one jump, n even.

### A few pairs on a few notes (`BackbiteFew.lean`)

**Semitones and fourths on the 12 notes** (`backbiteLinked_semitones_fourths`): backbites link all rows of steps 1 and 5. The same for steps
1 and 6 on 14 notes, 1 and 5 on 15, 1 and 7 on 16, 1 and 6, and 1 and 8, on 18. So on 12 notes every pair of steps that gives four neighbours and joins all notes has a proof.
Two trees each, read modulo n, with at most 6 backbites and no induction; the kernel checks the six pairs in about 7 seconds, with 1.1 GB (measured on one machine).
The same search also closes for every other pair with a step of 1 that was tried on 18 to 24 notes, with longer lists (18 notes, steps 1 and 5:
5 317 operations; 24 notes, steps 1 and 7: 41 859 cases, not turned into a list), so one more value of n is a matter of size, not of a new idea.

## Two steps: paper proofs towards all rows

What is wanted: for any two steps on any number of notes, backbites link all rows. The rows that use one step the
fewest times are linked (`BackbiteFewestRungs.lean`), so it is enough to bring every row down to them. This section
splits that into two statements, closing and lowering, proves on paper what we can of them, and says where the proofs stop. **Nothing in
this section is proved in Lean**, unless a Lean name is given; the open statements are marked OPEN. In Lean: with two
odd steps **all rows are linked** ("All rows are linked, for two odd steps"). On paper: for any two steps every closed row that has more than the least number of rungs is linked to a row with two rungs fewer. ("Two
odd steps" is always said of an even number of notes.) For an odd number of notes, or steps of different parity, we
could not prove the last step, and we found no counterexample.

### The words

- **Lines.** `d ≥ 2` lines, each a cycle of `N ≥ 3` notes; a note is (line, column). A **rail** joins neighbouring
  columns of a line. A **rung** joins the notes of one column on the lines `l` and `l + 1`; from the last line back
  to the first the column is shifted by a fixed `h`. For two steps a and b on a note clock, the rails are the steps
  a and the rungs the steps b. Every note has four different neighbours (this leaves out a step of half the octave,
  `BackbiteLadder.lean`). For `d = 2` the two rungs of a note go to the same line, but count as two different sides.
  In Lean this is `Backbite.Rails`.
- **Level.** For a row, `R` is its number of rungs and `e` the distance of the lines of its two ends, counted round
  the `d` lines. Its level is `R + e`. A **closed row** is a cycle through all the notes; `L` is its number of
  rungs. It can be opened at any of its edges. Opened at a rung its level is `(L − 1) + 1 = L`, at a rail `L + 0 =
  L`; and a backbite along the closing edge opens it at the next edge. So all the openings of a closed row are
  linked at level `L`, and "from a closed row" below means from any of them.
- **Runs and gaps.** Give a closed row a direction. A **run** is a longest piece made of rails; its first note is
  its **entry**, its last one its **exit** (the same note if the run has one). A **gap** is a rail that the closed
  row does not use.
- **Box.** Two rungs of a closed row at neighbouring columns, between the same two lines on the same side, such that
  the two rails between them are gaps.

### The reduction (paper proof, not in Lean)

Two statements, for `d ≥ 1` lines (with `d = 1` all the notes are on one line, and the rungs join notes of that line):

- **(I) Closing.** Every row is linked to a closed row. Proved in Lean when the number of notes is even and both steps are
  odd ("All rows are linked, for two odd steps"); **OPEN** otherwise.
- **(II) Lowering. OPEN.** Every closed row with `L > d` rungs is linked, never above the level `L`, to a closed row
  with fewer rungs or to a row with `d − 1` rungs. For two odd steps it is not needed: "All rows are linked, for two
  odd steps".

**(I) and (II) together give that all rows are linked.** Proof. By (I) a row is linked to a closed row, and by (II), used
again and again, to a row with `d − 1` rungs or to a closed row with `L ≤ d`. Such a closed row, opened well, has `d − 1`
rungs. If it winds round the lines, `L = d ≥ 2`, and it is opened at a rung. If not, and `d ≥ 2`, at least `d − 1` pairs of
neighbouring lines are crossed twice or more, so `2(d − 1) ≤ L ≤ d`: `d = 2`, `L = 2`, opened at a rung. If `d = 1`, `L = 0`,
since one rung alone would join two neighbours on the line. All rows with `d − 1` rungs are linked
(`linked_of_fewest_rungs`). ∎

(I) follows from what we want, but says less; (II) says more, by its limit on the level.

**The older split.** The parts below also use three statements, for `d ≥ 2`:

- **(A) Open rows.** A row of level `G` is linked to a closed row with at most `max(G, 2(d − 1))` rungs, at
  most `max(G − 1, 2(d − 1))` if its ends are two lines apart or more; or it is linked to a row with `d − 1` rungs.
- **(B) Tight closed rows without a box.** Such a closed row, with `L > 2(d − 1)` rungs, is linked to a row
  with `L − 2` rungs whose ends are at most two lines apart. ("Tight" is defined in the next part.) **Proved on paper**:
  "Every closed row comes down".
- **(C) Low closed rows.** A closed row with at most `2(d − 1)` rungs is linked to a row with `d − 1` rungs. Proved
  below for the closed rows that do not wind round the lines and for some others. No longer needed.

With `d` in the place of `2(d − 1)` in (A), (A) alone gives that all rows are linked. Proof. By (A) a row is linked to a
row with `d − 1` rungs, and we stop, or to a closed row. If it has `L > d` rungs, it is linked to a row with `L − 2` rungs
whose ends are `e ≤ 2` lines apart ("Every closed row comes down"). If `e ≤ 1` its level is at most `L − 1`; if `e = 2`
its level minus 1 is `L − 1`. So (A) leads to a row with `d − 1` rungs or to a closed row with at most `max(L − 1, d)`
rungs. After finitely many rounds `L ≤ d`, and we end as above. ∎ But (A) then only says the same thing in other words:
if all rows are linked, each is linked to a row with `d − 1` rungs. It is a statement of its own only with a limit on the
level on the way, and small limits fail ("What is left, on two routes"). So (I) and (II) take its place.

### Closed rows that are not tight (paper proof; its two moves are in Lean)

Let a closed row have `L` rungs, in a fixed direction.

- **Parallel gap.** Suppose the two notes `x`, `x'` of a gap are both left by rungs, `x → y` and `x' → y'` (if both
  are entered, reverse the direction). Open the closed row at the rung `x y`: it reads `y … x' y' … x`. Add `x x'`
  and remove `x' y'`: the row `y … x' x … y'` has `L − 2` rungs, and its ends are on the lines next to that of `x`,
  so at most two lines apart (`parallel_gap_lowers`).
- **Without a parallel gap** no run has one note, since such a note is both an entry and an exit; so each gap joins
  an exit to an entry.
- **Crossing at a rung.** Take a rung `x → y`, so `x` is an exit and `y` an entry. Let `n` be the entry across the
  gap at `x`, and `n₂` the note after `n`; let `q` be the exit across the gap at `y`, and `q → q'` its rung. Suppose
  that, going on from `y`, `n` comes before `q`: the closed row reads `y … n n₂ … q q' … x`. Open it at `x y`. Add
  `x n`, remove `n n₂`: `y … n x … q' q … n₂`, with `L − 1` rungs and level at most `L`. Then at `y` add `y q`,
  remove `q q'`: `q' … x n … y q … n₂`, with `L − 2` rungs. The line of `n₂` is that of `x`, and `q'` is on it or
  two lines away (`crossing_rung_lowers`).

A closed row is **tight** if it has no parallel gap and at every rung `x → y` the exit `q` comes before the entry
`n`. So a closed row that is not tight is linked, in at most two backbites and without going above the level `L`, to
a row with `L − 2` rungs whose ends are at most two lines apart. ∎

### A box is enough (paper proof; its moves are in Lean)

**Slide.** Write a box as two rungs `p → p'` and `q' → q`, with `p`, `q` on one line and the gaps `p q`, `p' q'`.
(The second rung is read the other way round; if both are read in the same direction, the gaps are parallel and the
first move above applies.) Suppose the run that begins at `q` and the run that ends at `q'` have two notes or more.
Then three backbites, at level at most `L`, lead to the closed row where the box has moved by one column, from the
columns of `p`, `q` to those of `q` and the next note `r`.

Proof. Let `r` be the note after `q` and `r'` the note before `q'`. They are the other neighbours of `q` and `q'` on
their lines, so `r r'` is a rung. The closed row does not use it, or it would close the cycle `q' q r r'` of four
notes. Opened at `p p'` the closed row reads `p' … r' q' q r … p`.

1. At `p` add `p q`, remove `q r`: `p' … r' q' q p … r`, `L − 1` rungs, ends on neighbouring lines.
2. At `r` add `r r'`, remove `r' q'`: `p' … r' r … p q q'`, `L` rungs, ends on one line.
3. At `p'` add `p' q'`, remove `q' q`: `q' p' … r' r … p q`, `L − 1` rungs, ends joined by a rung.

Closed by `q q'`, this has `L` rungs, among them `q q'` and `r r'`, and the gaps `q r`, `q' r'`. ∎ (`slide_step`; to
slide to the other side, exchange `p` with `q` and `p'` with `q'`, and reverse the direction.)

**Theorem.** A closed row with `L > 2(d − 1)` rungs that has a box is linked, at level at most `L`, to a row with `L
− 2` rungs whose ends are at most two lines apart.

Proof. If the two rungs of the box are read in the same direction, its gaps are parallel. Otherwise, let `a` be the
line of `p`, `q` and `b` that of `p'`, `q'`. They do not both have only one gap: the closed row would use all their
other rails and the two rungs of the box, which already make a cycle, so it would be all of the row, `d = 2` and `L
= 2 = 2(d − 1)`. Slide the box while the runs of `q` and `q'` have two notes or more. The number of gaps of each
line does not change. On a line with two gaps or more, the run ahead of the box loses one note at each slide; on a
line with one gap it keeps its `N ≥ 3` notes. So the slides end with one of the two runs made of one note. If it is
`q`, with the rung `q → s` after it, the closed row opened at `p p'` reads `p' … q' q s … p`: add `p q`, remove `q
s`, which gives `p' … q' q p … s` (`box_end_q`). If it is `q'`, with the rung `u → q'` before it, it reads `p' … u
q' q … p`: at `p'` add `p' q'`, remove `u q'`, which gives `u … p' q' q … p` (`box_end_q'`). Both have `L − 2` rungs
and ends at most two lines apart. ∎

So only the tight closed rows without a box are left in (B); "Every closed row comes down" settles them on paper. `BackbiteTight.lean` has ways down for several shapes
of them. On a collection of 3 133 such closed rows, these lemmas apply to 2 841, by computation (no script is kept
for that count).

### The low closed rows that do not wind round the lines (paper proof, not in Lean)

The lines visited by a closed row make a closed walk round the cycle of `d` lines. Suppose it goes round that cycle
0 times in all, and `L ≤ 2(d − 1)`. **Then the closed row is linked, at level at most `L`, to a row with `d − 1`
rungs.**

**Its shape.** Every pair of neighbouring lines is crossed an even number of times. If all `d` pairs were crossed
there would be `2d` rungs or more; so one pair is not crossed. All lines are visited, so the `d − 1` others are
crossed exactly twice, and `L = 2(d − 1)`. Number the lines from 1 to `d` so that the pair `d`, 1 is not crossed.
Line 1 is one run of `N` notes, whose two ends are neighbours; so the two rungs from line 1 to line 2 are at
neighbouring columns. The rail between them on line 2 is a gap, or these two rungs, line 1 and that rail would close
a cycle of `N + 2 < dN` notes. If `d > 2`, line 2 has one gap more, whose two notes hold the two rungs to line 3,
and so on. So the closed row is made of `d − 1` boxes, `β₁` between the lines 1 and 2, up to `β_(d−1)` between the
last two.

**Stacking.** For `l = 2, …, d − 1` in turn, slide `β_l` until a run of one note lies between `β_(l−1)` and `β_l` on
line `l`. Only `β_(l−1)`, on line `l`, and `β_(l+1)`, on line `l + 1`, can stop the slide. If they are `x` and `y`
columns away on one side, they are `N − x` and `N − y` away on the other; as `x ≤ y` or `N − x ≤ N − y`, on one of
the two sides `β_(l−1)` is met first, or at the same time. The boxes before `β_l` do not move.

**Unstacking.** Open the closed row at the rung of `β₁` for which the row runs along line 1, enters line 2 at a note
`u` and ends at a note `v` of line 2, `u v` being the gap of `β₁`. It has `2(d − 1) − 1` rungs. For `l = 2, …, d −
1` this holds at the start of the step `l`: the lines before `l` are one run each; the row enters line `l` at `u`
and ends at `v` on line `l`; `u v` is a gap; one of `u`, `v` is a run of one note; and the other gap of line `l` is
that of `β_l`.

- If `u` is a run of one note: add `v u`, remove the rung `u u'` to line `l + 1`. The new end is `u'`.
- If `v` is a run of one note: let `w` be its other neighbour on line `l`; `v w` is the gap of `β_l`. From `v` the
  row, read backwards, takes the rung to line `l + 1`, and comes back to `w` by the rung `w' w`. Add `v w`, remove
  `w' w`. The new end is `w'`.

In both cases one rung has gone, line `l` is one run, and the row enters line `l + 1` at one of the notes of the gap
of `β_l` there and ends at the other. By the stacking one of these two notes is a run of one note if `l + 1 < d`.
Each step takes one rung away and moves the end by one line, so the level never rises. After the `d − 2` steps there
are `2(d − 1) − 1 − (d − 2) = d − 1` rungs. ∎

`scripts/backbite_boxes.py nested` follows these moves on random closed rows of this kind.

**When the closed row winds round the lines** it goes round once, since twice needs `2d` rungs. If `L = d`, it has
`d − 1` rungs when opened at a rung.

**For `L = d + 2` (paper proof; its moves and interval classification are in `BackbiteLowWinding.lean`).**
The crossings between neighbouring lines are `(3, 1, …, 1)`. Without loss of generality pair `(0, 1)` has three
rungs `a (0 → 1)`, `b (1 → 0)`, `c (0 → 1)`, and the remaining `d − 1` single crossings form a chain
`p(1) → … → r(0)`. Up to translation and reflection of `ℤ/N`, fix `r = 0` so line `0` splits into the arc
`{0, …, a}` (`a + 2 < N`) and the complement `{a + 1, …, N − 1}`.

- If `b = N − 1` and `c = a + 1`, then `a` and `c` are consecutive on both lines and read in the same direction,
  so opening at `a` gives a same-direction box (`same_dir_box_closes_to_min`) closing in `1` backbite to `d` rungs.
- If `b = a + 1` and `c = N − 1`, the arc on line `1` from `a` to `b` avoiding `c` cannot go downwards (it would
  hit `c = N − 1`), so it is `[a, a + 1]`. If `a = 0`, then `a = 0` and `c = N − 1` are consecutive modulo `N` in
  the same direction (`same_dir_box_closes_to_min`). If `a ≥ 1`, then necessarily `a = N − 3`, `b = N − 2`,
  `c = N − 1`, and `p = N − 4` (`4 ≤ N`, with the remaining arc `{N − 1, 0, …, N − 4}` of length `N − 2 ≥ 2`),
  and opening at `a` applies `triple_crossing_unzip_to_min` (`N ≥ 5`) or, when that arc has only the two notes
  `c = 3` and `p = 0`, `triple_crossing_unzip_short_to_min` (`N = 4`): `3` backbites at level at most `d + 2` reach `d − 1`
  rungs directly (and `level = d`).

This completely settles case (C) for **`d = 4`** (`L ∈ {4, 6}`) and **`d = 5`** (`L ∈ {5, 7}`), and for `L = d + 2`
at every `d ≥ 4`, `N ≥ 3`, and every shift. For `d + 4 ≤ L ≤ 2(d − 1)` (starting at `d = 6`, `L = 10`), (C) is not
proved, and it is no longer needed: "Every closed row comes down" lowers these rows by two rungs too.

### Separate boxes (paper proof with a finite check by computer, not in Lean)

This and the next result are not needed by the reduction, but they go from closed row to closed row.

For a set `S` of boxes (now places: a line `l` with `0 ≤ l < d`, its **type**, and a column), take all the rails,
remove the two rails of each box and add its two rungs. Suppose all these rails are different, and all these rungs
too, and that the result is a closed row. It has `L = 2|S|` rungs. Two boxes of one type are then at least two
columns apart.

**Theorem.** If `L > 2(d − 1)`, such a closed row is linked, at level at most `L`, to a closed row with fewer than
`L` rungs.

1. **A box read in one direction.** If the closed row reads its rungs as `x → y` and `x' → y'`, with `x`, `x'` on
   one line, the move of the parallel gap gives `y … x' x … y'`, whose ends are joined by the rail `y y'`: a closed
   row with `L − 2` rungs.
2. **Otherwise two boxes have the same type.** Now each box is read `p → p'`, `q' → q`. Let `s` send each note to
   the next one of the closed row, and let `s₀` be `s` with `p → p'`, `q' → q` replaced by `p → q`, `q' → p'` for
   every box. Then `s₀` runs along the lines, so it has `d` cycles, and it is `s` composed with `|S|`
   transpositions. Comparing signs on `dN` notes, `(−1)^(dN − 1) · (−1)^|S| = (−1)^(dN − d)`, so `|S| − (d − 1)` is
   even. As `|S| > d − 1`, there are at least `d + 1` boxes, for `d` types.
3. **Bringing two boxes closer.** Let `D ≥ 2` be the least distance, in columns, of two boxes of one type; so `2D ≤
   N`. We show that the closed row is linked, at level at most `L`, to a closed row with fewer rungs, or to one of
   the same kind, with as many boxes, whose least distance is smaller. As the distance stays 2 or more, this can
   happen only finitely often, which proves the theorem.

For step 3, name the pair `β = (0, 0)` and `β₂ = (0, D)`, and write `γᵢ = (−1, i)` and `δᵢ = (1, i)` for the boxes
that share a line with them. By the choice of `D`, `γ₁` and `γ₂` are not both in `S`, nor `δ₁` and `δ₂`, and no box
`(0, i)` with `0 < i < D` is. A rail of line 0 at column `i` is missing only if `γᵢ` or `(0, i)` is in `S`, a rail
of line 1 only if `δᵢ` or `(0, i)` is, a rail of line −1 only if `γᵢ` or `(−2, i)` is. This gives the cases, each
settled by one of the pictures of the second table:

| in `S` | `D` | picture |
|---|---|---|
| neither `γ₁` nor `δ₁` | 2 | impossible: a cycle of four notes |
| the same | 3 or more | 1 |
| `γ₁`, not `δ₁` nor `δ₂` | 2; 3; 4 or more | 3; 4; 2 |
| `δ₁`, not `γ₁` nor `γ₂` | 2; 3; 4 or more | 6; 7; 5 |
| `γ₁` and `δ₂` | 2 | impossible: one rail in two boxes |
| the same | 3; 4; 5 or more | 9; 10; 8 |
| `δ₁` and `γ₂` | 2 | impossible: one rail in two boxes |
| the same | 3; 4; 5 or more | 12; 13; 11 |
| `γ₁` and `δ₁` | 2; 3 | 15; 16 |
| the same, the rail of line −1 at column 2 used | 4 or more | 14 |
| the same, that rail not used | 4 or more | see below |

In the last case `(−2, 2)` is in `S`, since `γ₂` is not. Use picture 2 moved by one line down and one column on,
with `γ₁` as `β` and `(−2, 2)` as `γ₁`; the rails it asks for are used because `D ≥ 4`. Either there are fewer
rungs, or `γ₁` goes to column 3. Then `β`, `β₂` and `δ₁` have not moved (for `d = 2`, `γ₁` and `δ₁` are the same box
only if the shift is 0, which is left out), and the fourth row of the table applies to `β`, unless the least
distance has already become smaller.

Each picture lists the boxes besides `β`, the rails known to be used (`0:23` means line 0, columns 2 and 3), and the
box that `β` becomes, if any:

| picture | boxes | rails | `β` becomes |
|---|---|---|---|
| 1 | none | 0:1, 1:1 | (0, 1) |
| 2 | `γ₁` | 0:2, 1:12 | (0, 2) |
| 3 | `γ₁`, (0, 2) | 1:1 | |
| 4 | `γ₁`, (0, 3) | 0:2, 1:12 | |
| 5, 6, 7 | 2, 3 and 4 with the lines 0 and 1 exchanged | | (0, 2) for 5 |
| 8 | `γ₁`, `δ₂` | 0:23, 1:13 | (0, 3) |
| 9 | `γ₁`, `δ₂`, (0, 3) | 0:2, 1:1 | |
| 10 | `γ₁`, `δ₂`, (0, 4) | 0:23, 1:13 | |
| 11, 12, 13 | 8, 9 and 10 with the lines 0 and 1 exchanged | | (0, 3) for 11 |
| 14 | `γ₁`, `δ₁` | 0:2, 1:2, −1:2 | (0, 2) |
| 15 | `γ₁`, `δ₁`, (0, 2) | none | |
| 16 | `γ₁`, `δ₁`, (0, 3) | 0:2, 1:2 | |

**What is claimed of a picture**: a closed row that contains these boxes and these rails is linked, at level at most
`L`, to a closed row with fewer rungs, or to the closed row where `β` is replaced by the box of the last column.
That box is free: it is used only when `D` is at least two more than its column. **Why this is a finite check**:
outside the picture the closed row is a set of arcs between the notes with fewer than two known edges. Only the way
the arcs join these notes matters, because no path of the search ends inside an arc and no edge is added between the
two ends of one arc. `scripts/backbite_boxes.py pictures` finds the backbites for each of the 482 ways on 4 lines or
more, at most 8 each time (openings of the same closed row not counted). On 2 or 3 lines, notes of a picture may
coincide because of the shift; `turned` checks these: every shift on lines of 4 to 14 notes, and on longer lines the
shifts from −7 to 7, since the columns of a picture are at most five apart. ∎

### Zigzags (paper proof, not in Lean)

A **zigzag** of length `r ≥ 3` is a piece of a closed row between two neighbouring lines, with rungs at `r` columns
in a row, `0` to `r − 1`, and between two of these columns exactly one of the two rails, on one line and on the
other in turn. Write `Aⱼ`, `Bⱼ` for its notes, with `A₀A₁` a gap and `B₀B₁` used. The closed row reads `A₀ B₀ B₁ A₁
A₂ B₂ B₃ A₃ …`

**Lemma.** Opened at the rung `A₀B₀`, the closed row leads by `r − 2` backbites, at level at most `L`, to a row with
`L − r + 2` rungs, whose ends are on the two lines of the zigzag; so its level is at most `L − r + 3`.

Proof. The row reads `A₀ … B₂ A₂ A₁ B₁ B₀` and has `L − 1` rungs. First add `A₀A₁` and remove `A₁A₂`: a rail for a
rail. The new end is `A₂`, and the row goes on `A₂ B₂ B₃ A₃ A₄ B₄ …` to the column `r − 1`. For each column `j` let
`Zⱼ` be `Aⱼ` if `j` is even and `Bⱼ` if it is odd, and `Z'ⱼ` the other note of the column. We claim that before the
move `j`, for `j = 2, …, r − 2`, the end is `Zⱼ` and the row, read from it, meets `Z_(j+1), Z'_(j+1), Z_(j+2),
Z'_(j+2), …` in this order. It holds for `j = 2`. The note next to `Zⱼ` on its line is `Z'_(j+1)`, and that rail is
a gap. Add it and remove the rung `Z_(j+1) Z'_(j+1)`, which comes just before `Z'_(j+1)`: the new end is `Z_(j+1)`,
and the rest is in the same order, which is the claim for `j + 1`. Each of these `r − 3` moves takes a rung away and
moves the end to the neighbouring line, so the level does not rise. ∎

What is missing is a way from that open row to a closed row with fewer rungs: an instance of (A).

**Closed rows that need long ways.** Take three lines of `m` columns without a shift, `m ≥ 5` odd, with a zigzag of
`m − 2` rungs between two lines at the columns 1 to `m − 2`, and one rung for each of the two other pairs of lines.
In `m − 2` backbites the lemma's moves lead to a closed row with 4 rungs. When `m` is not a multiple of 3 these are
rows on a note clock of `3m` notes with steps 3 and `m`: for 15 notes, 0 5 8 11 14 2 7 10 13 3 6 1 4 9 12. By
computation, for `m ≤ 15`, no shorter way at level at most `L` leads to a closed row with fewer rungs. So we expect
no bound on the number of backbites that holds for all closed rows. `scripts/backbite_boxes.py zigzags` follows the
lemma on these and on random closed rows.

### Every closed row comes down (paper proof, not in Lean)

Here `d = 1` is allowed: one line that holds all the notes, its rungs joining notes of that line. `N ≥ 3`, every
note has four different neighbours, and there is no other condition. The torus of the picture is the plane of the
pairs (`t`, `l`), where (`t`, `l`) stands for the note `ta + lb`, divided by the pairs that stand for the note 0:
`n` notes, `2n` edges, `n` squares. "Right" is `+a`, "down" is `+b`, from the line `l` to the line `l + 1`.

A **staple** is four notes that follow each other in the row and go round a square: rung, rail, rung.

**Theorem 1.** A closed row with `L > 0` rungs and no parallel gap, no box and no staple has all its rungs in one
direction.

**Theorem 2.** Every closed row with `L > d` rungs is linked, never above the level `L`, to a row with `L − 2` rungs
whose ends are at most two lines apart.

This settles (B), and it needs neither its condition `L > 2(d − 1)` nor `d ≥ 2`.

**Proof of Theorem 1.** Direct the closed row `C`. As there is no parallel gap, no run has one note, every gap joins
an exit to an entry, and all runs of one line are read the same way. Every line has a gap, or it would be all of `C`
and `L = 0`.

*Step 1: across a gap the directions agree.* Let `x` be an exit, left downwards by `x → y`, and `n` the entry across
its gap. Let `z` be the note below `n`; it is next to `y`, and `x`, `n`, `z`, `y` are four different notes. Suppose
`n` is entered from below, by `z → n`. If the rail `y z` is a gap, the four notes are a box. If it is used, `C`
reads `x y z n`: a staple. So `n` is entered from above, that is, downwards. The same holds upside down.

*Step 2: a gap changes side.* Say the line is read to the right and `x` is left downwards. `C` turns right at `x`,
and the gap, which goes straight on, is on the left of `C`. At `n`, `C` comes down and turns left, and the gap,
which comes from behind, is on its right. By reflection, every gap leaves `C` on one side and meets it on the other.
So `C` does not separate the torus. Cut along `C`: an annulus made of the `n` squares glued along the unused edges,
without a note inside, and every gap goes from one border to the other.

*Step 3: no run is entered upwards and left downwards.* Suppose one is, from `e` in column `c₁` to `x` in column
`c₂`, its line read to the right. Let `q` in column `c₁ − 1` and `n` in column `c₂ + 1` be across its gaps. By step
1, `q` is left upwards and `n` is entered from above. The gaps `e q` and `x n` are different, since one and the same
gap would join `x` to `e`, against step 1; and `q ≠ n`, an exit and an entry. So the run has at most `N − 2` notes.
Both gaps end on this run, on its upper side, so they cut the annulus into two discs. Let `D` be the one with the
run on its border. A gap inside `D` would have an end on the run between `e` and `x`; but the notes between have no
gap, and `e` and `x` have only these two. So `D` is made of squares glued along rungs: one strip, between the line
and the line above. The rungs above the notes from `e` to `x` are not used (`e` comes from below, `x` goes down, the
others use two rails), and those above `q` and `n` are, so the strip goes from the column `c₁ − 1` to `c₂ + 1`. Each
of the gaps `e q`, `x n` has `D` on one side only, and that is above it; so the upper rails of the strip, which have
`D` below them, are none of these two, nor gaps inside `D`: they are used. So the line above (the same line if
`d = 1`) has a run entered from `q` upwards and left downwards to `n`, two notes longer. Repeating, runs of at most
`N − 2` notes would grow for ever. Upside down, no run is entered downwards and left upwards.

So each run is left in the direction in which it was entered. Rungs and runs alternate along `C`, so all its rungs
have one direction. ∎

**Proof of Theorem 2.** *Parallel gap first*: "Closed rows that are not tight"; its first move also holds when a run
of one note is at the gap. From here on there is none, so no run has one note. *Then a crossing*: the same part.
*Then a box*: "A box is enough". Its proof uses `L > 2(d − 1)` only to leave out `d = 2`, `L = 2`, where `L = d`.
For `d = 1` both gaps of the box are on one line. If they were the only ones, the two rungs would be read in the
same direction, a parallel gap. With three gaps or more, one of the two runs ahead of the box ends at a gap that
does not move; it loses a note at each slide, so the slides end.

*A staple is a crossing.* Let `C` read `x y z n n₂ …`, with `x → y` and `z → n` the rungs. The rail `x n` is a gap,
or `C` would have four notes. From `y`, `n` comes two notes later; the exit `q` across the gap of `y`, on the other
side of `y`, comes after it. Written out: opened at `x y`, the row is `y z n n₂ … q q' … x`; add `x n`, remove
`n n₂`: `y z n x … q' q … n₂`; at `y` add `y q`, remove `q q'`: `q' … x n z y q … n₂`, with `L − 2` rungs.

Otherwise Theorem 1 applies. Say all rungs go down. Each line is left as often as it is entered, so all lines have
the same number `k` of runs, `L = kd`, and `k ≥ 2` as `L > d`.

*Two neighbouring lines read in opposite directions.* If not all lines are read the same way, some line `l` is read
to the right and the next to the left. Take a rung `x → y` between them, in column `c`. From the note `n` across the
gap of `x`, the row goes right to the next exit, in column `c' ≠ c` since `k ≥ 2`, goes down, and goes left. The
notes of line `l` before that exit are not exits, so the notes below them are not entries, and the run goes on to
column `c + 1`, next to the entry `y`: it ends there, at the exit `q` across the gap of `y`. So from `y` the row
meets `n` before `q`: a crossing.

*All lines read to the right* (reflect if to the left). Now `C` uses only `+a` and `+b`. Each note is entered from
exactly one of two notes; so if `x` goes down, the note `x + b − a` does not go right, and it goes down too. (For
Hamiltonian cycles made of two such steps this is well known: R. A. Rankin, "A campanological problem in group
theory", Proc. Cambridge Philos. Soc. 44 (1948), 17-25, Lemma 1, p. 18; D. W. Morris, "On Cayley digraphs that do
not have hamiltonian paths", [arXiv:1306.5443v1](https://arxiv.org/abs/1306.5443), Lemma 2.2, p. 3, who gives it to
Housman.) So the exits, and the entries, are carried to themselves by the move `D`: one line down, one note left;
and a run has as many notes as its image. Let `T` send an exit to the next one on `C`, and `σ` to the next one on
its line, to the right. The runs that follow an exit `x`, on `C` and on its line, begin at `x + b` and `x + a`, so
`D` carries the second to the first, and `T = Dσ`. `D` and `σ` commute, so all three do. `T` is one cycle of length
`L`; so `σ = T^s` with `0 ≤ s < L`, and `s ≠ 0` as `k ≥ 2`. Also `s ≠ 1`, or `D` would fix the exits and `a = b`.
Put `δ = L − s ≥ 1`; then `D = T^(1 + δ)`.

Take an exit `x`, whose run has `g` notes; `2 ≤ g ≤ N − 2`, as its line has another run, of two notes or more. Give the runs the numbers 1 to `L` in the order of `C`,
from the one after `x`; the run of `x` has the number `L`, also written 0. For `i ≥ 0` let

- `m_i` be the exit `i + 1` steps "one line up, one note right" from `x`, and `m₋₁ = x`: its run has `g` notes, and
  the number `s_i = s − 1 − i(δ + 1)` as long as this is not negative;
- `n_i` be the note to the right of `m_i`, and `n₋₁` that of `x`: an entry, with the rung `m_(i+1) → n_i`; its run
  has the number `s_i − δ` modulo `L`, and that of `n₋₁` the number `s`;
- `e_i` be the note `2i + 1` to the left of `m_(i−1)`, and `u_i` the note `2i + 2` to the left of `m_i`: `e_i u_i`
  is a rung, `u_i` above, and `e_(i+1)` is just left of `u_i`; `u₋₁ = x`.

The indices are the true `i`, also when `m_i` comes back to a note already met. Open `C` at the rail `e₀ x`, add
`x n₋₁`, remove `m₀ n₋₁`. There are `L − 1` rungs, the ends are `m₀` and `e₀`, and the row reads: the runs `s₀` to 1
backwards, `x`, then the runs `s` to `L − 1` and `L` without `x`, forwards. Below, "front" is the first end and
"back" the last.

**(i) All runs have two notes.** The front takes the rail to its right, again and again. For `j = 1, 2, …`, as long
as the run met has a number `s₀ − jδ ≥ 1`, it is read backwards: the rail beyond its entry goes, and the front is
the exit of that run, on the same line. The first time the number is 0 or less, it is more than `−δ`, so modulo `L`
it is more than `s`: the run is among those read forwards and is not the first of them. Its entry is met by its
rung, and that rung goes: `L − 2` rungs, ends at most two lines apart. If the number is exactly 0 the run is that of
`x`, and its entry `e₀` is the back end of the row: this is a backbite onto the other end, which is allowed (it
closes the row and opens it at the next edge).

**(ii) Some run has three notes or more.** Take `x` at the end of such a run. *State `S_j`*, `j ≥ 0`, with
`s_j ≥ 1`: `L − 1` rungs, and the row reads

    [m_j … x, backwards: the runs s_j to 1, then x] [n₋₁ … e₀] [u₀ … m₀] [n₀ … e₁] … [u_(j−1) … m_(j−1)] [n_(j−1) … e_j]

with all blocks after the first forwards. `S₀` is the row above. The rungs of `C` that are not in it are
`m_r → n_(r−1)`, `r ≤ j`; the ends are on neighbouring lines. Try, in this order:

1. *If `s_j − δ ≤ 0`*, the run of `n_j` has the number `L + s_j − δ > s`: `n_j` is read forwards and met by its
   rung. Add `m_j n_j`; that rung goes: `L − 2` rungs, ends at most two lines apart.
2. *If `g = 2j + 2`* (so `j ≥ 1`), `e_j` is an entry. The note `q` to its left is an exit, with the number
   `s_(j−1) + δ ≤ s₀ + δ = L − 1`, read forwards. The rung after `q` is still there: otherwise `q = m_r`, the two
   numbers, both from 1 to `L − 1`, would be equal, and `δ` would be a multiple of `δ + 1`. At the back add `e_j q`;
   that rung goes: `L − 2` rungs, ends at most two lines apart.
3. *Otherwise* `g ≥ 2j + 3`. At the back add the rung `e_j u_j`; `u_j` is in the first block. The edge that goes is
   the rail `u_j e_(j+1)`, which leaves `L` rungs and both ends on one line; or, if `g = 2j + 3`, the rung into the
   entry `u_j`, still there as no rung of the first block has gone, which leaves `L − 1` rungs and ends on
   neighbouring lines. Now `n_j` is met by its rung. At the front add `m_j n_j`, remove `m_(j+1) n_j`. If
   `g = 2j + 3` there are `L − 2` rungs and both ends are on one line. Otherwise this is `S_(j+1)`, if
   `s_(j+1) ≥ 1`.

`s_j` falls by `δ + 1` each time, so this ends, or comes to `s_(j+1) = 0`, that is, `m_(j+1) = x`. Then go on,
without trying 1 again, with `J = j + 2`. This is the order of `D`, so `J ≥ 2`, `m_(i+J) = m_i`, and `J(δ + 1) = L`.
*State `S_i`*, `i ≥ J − 1`: `L − 1` rungs, and the row reads, all blocks forwards,

    [u_(i−J) … m_(i−J)] [n_(i−J) … e_(i−J+1)] [u_(i−J+1) … m_(i−J+1)] … [n_(i−1) … e_i]

The rungs of `C` that are not in it are the `J` rungs before the notes `n_r`; the ends are on neighbouring lines.

4. *If `g = 2i + 2`*, go on as in 2: `e_i` is an entry and the note `q` to its left an exit. The rung after `q` is
   there: otherwise `q = m_r`, so a power of `D` sends one exit to its image under `σ`. All powers of `T` that agree
   on one exit are equal, so `σ`, and with it `T = Dσ`, would be a power of `D`; then `J = L` and `δ = 0`. So
   `L − 2` rungs are reached, ends at most two lines apart.
5. *Otherwise* `g ≥ 2i + 3`, three backbites. *Hop*: the front `u_(i−J)` takes the rail to `e_(i−J+1)` on its left;
   the rail beyond goes, and the front is the note `f` to the left of `e_(i−J+1)` (it is on the run, as
   `2(i − J) + 4 ≤ 2i < g`). *Flip*: at the back add the rung `e_i u_i`; `u_i` is on the run of `f`, to its left,
   and this run is now read from `f` leftwards; the rail `u_i e_(i+1)` goes, which leaves `L` rungs and both ends on
   one line; or, if `g = 2i + 3`, the rung into `u_i`, still there by the argument of 4, for `T⁻¹`. *Zip*: at the
   front add `f e_(i−J+1)`; `e_(i−J+1)` is now met by the rung `u_(i−J+1) e_(i−J+1)`, which goes. If `g = 2i + 3`
   there are `L − 2` rungs and both ends are on one line. Otherwise this is `S_(i+1)`.

`i` grows and `g` is fixed, so this ends. The level never went above `L`. ∎

By computation (no script is kept): a program written from this text followed the last part on 28 531 closed rows of
5 to 259 notes that use only `+a` and `+b`, 357 769 backbites, with every row compared to the lists above. Both
theorems hold for every pair of steps with 7 to 18 notes (1 025 064 openings of closed rows).

### All rows are linked, for two odd steps (proved in Lean)

**Theorem** (`backbiteLinked_of_twoOddSteps`, `Paths/BackbiteTwoOdd.lean`). Let `n` be even, `a` and `b` odd, and let
every note have four different neighbours. Then backbites link all rows.

If `a`, `b` and `n` have a common divisor there is no row, and the theorem says nothing. The smallest case is 8 notes
with steps 1 and 3. We did not find the statement in the sources we checked. **Not covered:** an odd number of notes;
an even number with one even and one odd step; and the pairs with `a = ± b`, `2a = 0` or `2b = 0`.

Use the tiles of "All closed rows are linked, for two odd steps" below: the tile of an even note `x` is the cycle `x`,
`x + a`, `x + a + b`, `x + b`; every edge is in one tile and every note in two. A closed row is *settled* if it uses
two opposite edges of each tile.

**First half: every row, closed or not, is linked to a settled closed row** (`Tiles.exists_settled`,
`Paths/BackbiteTileWalk.lean`). Walk through rows. One end of the row, the *front*, makes the backbites; the other end
stays. At times one more edge is *pending*: an edge from the front `f`, not in the row, to a note `z` that is the end
that stays or has both its edges in one tile. Take the edges of the row and the pending one, and count the pairs of a
note and a tile of it where the note has none or two of these edges. In a tile call `y` the corner at hand, `u` and `v`
the two next to it, `w` the opposite one.

- *Nothing is pending.* The front has one edge, so it has none in one of its two tiles; there, `y` is the front. If
  the row uses `u w` and `w v`, let `u` be the one that comes after `w`, seen from the front: add `y u`, and `u w` goes.
  The tile keeps `y u` and `v w`, and the front is `w`. If not, one of the two is unused, say `v w`: now `y v` is
  pending. For `v` has no edge in this tile, so it is the end that stays, or has both its edges in its other tile.
- *`f y` is pending, and `y` has the edges `y u`, `y v` in one tile.* Let `u` be the one before `y`, seen from `f`. Add
  `f y`; `y u` goes, and the front is `u`. Not both `u w` and `v w` are used, as the row does not go round a tile. If
  `u w` is, nothing is pending. If `v w` is, `w` comes just after `v`: add `u w`, `v w` goes, the front is `v`, and
  nothing is pending. If neither is, `u w` is pending.
- *`f y` is pending, and `y` is the end that stays.* The row is closed. If it is settled, stop. If not, some note `y`
  has two edges `y u`, `y v` in one tile. Not all four edges of the tile are used, as there are more than four notes;
  let `v w` be unused. Open the row at `y u`, with `u` in front. If `u w` is used nothing is pending; if not, `u w` is.

Each time only edges of one tile change, no corner of it gets worse, and the corner `y` and one more get better: the
count falls by 2 (in Lean, that it falls is enough: `Tiles.count_lt`). So the walk stops, and it can only stop at a
settled closed row. ∎

**Second half: any two settled closed rows are linked.** In Lean this is a case of a more general theorem, for steps
that both change a colour (`Tiles.linked_of_noGap`; "Steps that both change a colour" below), which does not use that
some tile is free. For two odd steps alone, steps 2 to 4 of "All closed rows are linked, for two odd steps" below are a
proof by turns of one tile at a time. In Lean a settled closed row is a choice of the rails or the rungs in each tile,
and "alternate" and "free" are read from functions with values 0 and 1 that change along the two edges of one tile only
(`Tiles.Sides`, `Paths/BackbiteTileSides.lean`; `Paths/BackbiteTileRows.lean`). Step 3 is not used as it stands, only
the count of notes in it: a set of tiles, not empty and not all, has at least three notes in common with the others
(`OddSteps.noGap`, `Paths/BackbiteTileGroup.lean`).

### Every row closes, for two odd steps (paper proof, not in Lean)

*The first half of the section above gives this too, and is shorter; the Lean proof does not use what follows. It is
kept as another argument, with cells and points in place of tiles.*

**Theorem.** Let `n` be even, `a` and `b` odd with no common divisor of `a`, `b` and `n`, and let every note have
four different neighbours. Then every row is linked to a closed row.

It says nothing of the number of rungs of the closed row, nor of those on the way. The proof holds for every grid on
a torus with four different neighbours at each note and notes in two colours.

**The picture.** Draw each even note `x` as a square **cell** with the corners `x + a`, `x + b`, `x − a`, `x − b` in
this order, and each odd note as a **point**. The side of `x` from `x + a` to `x + b` is also a side of the cell
`x + a + b`, and so on: the cells tile a torus, each has four different corners, and four different cells are round
each point. Two cells can share two sides (steps 1 and 3 on 8 notes); below a "side" is a side of the tiling, not a
pair of points. Cells and points can change places. A row goes from cell to point to cell; one end is a cell `x`,
the other a point `z`.

Suppose that no row linked to the given one closes. The rows linked to it are called its class.

**Lollipops.** Let `c` be a cell that touches `z` and is not next to it in the row; `c ≠ x`, or the row would close.
Add the edge `z c`. This gives a loop through `c` with a tail from `c` to `x`: a **lollipop** with the head `c` and
the front `x`. The head has three edges, the front one, every other note two. Without one or the other of the loop
edges at `c` it is a row, and both rows are in the class: one backbite at the point end leads from one to the other.

*Moves.* Join `x` to a point `w` that it touches and that is not next to it. If `w` is on the tail, remove the edge
at `w` on the side of `x`. If `w` is on the loop, **either** of its two edges can be removed: cut the loop at `c` on
the right side, make the backbite, and put the edge at `c` back. The other note of the removed edge is the new
front. If `w` were next to `c` on the loop, cutting `c w` would give a row with the ends `w` and `x`, which closes;
so this never happens, `c` is never the front, and it keeps its three edges.

Fix `c`. Let `E` be the set of all the fronts reached by moves, and `U` the other cells; `c` is in `U`. A move adds
an edge at the old front and removes one at the new front. So the edges at the cells of `U` never change: they are
**frozen**.

**(1) A point `w` that touches a cell `x` of `E` has at most one frozen edge; it has none if it is on the loop when
the front is at `x`.** Put the front at `x`. The point `w` has two edges. If `x w` is one of them, one other is
left. If `w` is on the tail, its neighbour on the side of `x` can become the front, so it is in `E`. If `w` is on
the loop, both its neighbours can. As frozen edges are the same in all states, "at most one" holds always.

**(2) The piece round the head is a disc.** Glue the cells of `U` along their common sides, and round a point if all
its cells are in `U`. Let `Y` be the piece that contains `c`, with its border cut open: `f` cells, `i` inner points,
`p` sides and `p` corners on the border, Euler number `χ` (at most 1 for a connected surface with a border, and 1
only for a disc). `E` is not empty, so `Y` has a border, and across each
border side there is a cell of `E`. A point can be several corners of the border; each edge enters `Y` at one of
them, and by (1) at most one frozen edge enters at all of them together. Call a corner where one enters a **port**.
The edges at the cells of `Y` are `2f + 1`; an inner point has two; so `2f + 1 = 2i + ports`. Counting corners and
sides, `f = i + p/2 − χ`. So `ports = p − 2χ + 1`. As there are at most `p` ports, `χ ≥ 1`: `Y` is a disc, and all
its corners but one, `q`, are ports.

Inner points have two frozen edges, and cells of `Y` have all theirs. So the frozen edges in `Y` make paths from
port to port through inner points, which do not meet each other, and one piece that contains `c`.

**(3) No cell `x` of `E` touches both ports of a frozen path that avoids `c`.** Put the front at `x`. By (1) neither
port is on the loop. So both are on the tail, and so is the path, as it avoids `c`. The port further from `x` has
its neighbour on the side of `x` on this path. This is a cell of `U`, so not `x`; a move would make it the front.

**(4) The loop is frozen, and its points are inner points of `Y`.** Three frozen branches leave `c`. Either two of
them close up at `c`, and they are the loop, the only cycle of a lollipop, as claimed; or they end at three
different ports, since a port has one frozen edge. Suppose this. They cut `Y` into three sectors, and `q` is on the
border of one of them at most. In a sector without `q` there is no other frozen path: an innermost one would join
two corners next to each other, and the cell of `E` across that side would touch both, against (3). So the ports of
the two branches of this sector are next to each other, and the cell `x` of `E` across that side touches both. Put
the front at `x`. Only one edge of `c` is on the tail, so one of the two branches starts along the loop. It stays on
the loop up to its port, which has a frozen edge, against (1).

**(5) The end.** Among all lollipops of the class, for all heads, take one with the longest loop `Q`; let `c` be its
head and `x` its front. By (4) the points of `Q` are inner points of an open disc `Y`. Cut `Q` at `c`, hold `x`, and
move the point end only.

- *The end stays on `Q`.* The row is always a path through all of `Q` that ends at `c`, then the tail. Let the end
  touch a cell `c'` that is not next to it in the row; `c' ≠ x`, as the row does not close. If `c'` were on the
  tail, adding the edge would give a lollipop of the class whose loop has all of `Q` and `c'`: longer. So `c'` is on
  `Q`, perhaps `c' = c`, and the backbite turns a part of the path through `Q`: the row is as before. So the set `Z`
  of all the points reached by the end is on `Q`.
- *The topology.* Change the places of cells and points: each point is now a square, whose corners are the four
  cells round it. Let `X` be the union of the squares of `Z`. The square of an inner point of `Y` lies in the open
  disc, so `X` does, and a closed disc `D'` in the open one contains `X` in its interior. The torus without `D'` is
  connected, with Euler number −1; it lies in one piece `W` of the complement of `X`. The rest of `W` is in `D'`, a
  flat piece with at least two borders, that of `D'` and one along `X`: Euler number at most 0. So `χ(W) ≤ −1`.
- *The count.* As in (1), the edges at the points outside `Z` never change, and a cell `y` that touches a point `z`
  of `Z` has at most one edge to such points: put the end at `z`; either `z y` is an edge of the row, or the
  neighbour of `y` on the side of `z` can become the end. `x` touches no point of `Z`, so it is no corner of the
  border of `W`. In a row all the points of `W` have two edges, and all inner cells two, except `x`, which has one.
  With `p` corners on the border of `W`, the count of (2) gives `ports = p − 2χ(W) + [x in W]`, where the last term
  is 1 or 0. (Here it is used that four cells are round each point.) As there are at most `p` ports, `χ(W) ≥ 0`.
  This is a contradiction. ∎

By computation (no script is kept): on all grids of this kind on a torus with 8 to 24 notes, 83 of them, 75 974 424
rows, every class of rows has a closed row. The steps (1) to (4) held on 39 521 trapped classes of lollipops on
irregular tilings of the torus by squares, where rows need not close. The case of (1) where `w` is on the loop, the
three branches in (4) and the end of (5) cannot be met on examples: they rest on the argument.

**Where it uses the two colours.** With one odd and one even step, or `n` odd, a note is a cell and a point at once.
Whether every row closes is then OPEN.

### All closed rows are linked, for two odd steps (by turns of one tile at a time)

*In place of step 1 the Lean proof has the walk of "All rows are linked, for two odd steps", which starts from any row.
In step 4 it turns `e` and `f` in a shorter way, which needs neither a free tile (step 2) nor the chain of step 3:
"Steps that both change a colour" below.*

**Theorem.** Let `n` be even, `a` and `b` odd with no common divisor of `a`, `b` and `n`, and let every note have four
different neighbours. Then any two closed rows are linked.

**Corollary.** Under the same hypotheses all rows are linked: by "Every row closes, for two odd steps", every row is
linked to a closed row.

It says nothing of the number of rungs on the way, and it does not use "Every closed row comes down". Here a rail
joins `x` and `x + a`, a rung `x` and `x + b`.

**Tiles.** For each even note `x` take the cycle of four notes `x`, `x + a`, `x + a + b`, `x + b`, the **tile** of
`x`: two rails and two rungs. Its corners are four different notes, since `a ≠ ± b`. There are `n/2` tiles: the black
squares of a chessboard on the torus. (Two tiles can share two opposite corners, as on 8 notes; this changes nothing
below.) An even note `x` is a corner of the tiles of `x`, with its edges `+a` and `+b`, and of `x − a − b`, with its
edges `−a` and `−b`. An odd note `y` is a corner of the tiles of `y − a`, with its edges `−a` and `+b`, and of
`y − b`, with its edges `+a` and `−b`. So every edge is in exactly one tile, and every note is a corner of exactly two
different tiles; in each it has two of its four edges, in one of them the edge `−a` and in the other the edge `+a`.

A tile is **settled** in a closed row `C` if `C` uses exactly two opposite edges of it, the two rails or the two
rungs. `C` is settled if all its tiles are.

**Step 1: every closed row is linked to a settled one.** At a note, the numbers of edges of `C` in its two tiles add
up to 2. A tile has at most three edges of `C`, as `n > 4`. One that is not settled has

- no edge: its four corners have the number 0;
- one edge: two neighbouring corners have 0, the others 1;
- two edges with a common corner: this corner has 2, the opposite one 0, the others 1;
- three edges: two neighbouring corners have 2, the others 1.

Call a note with the numbers 2 and 0 a **link** between its two tiles. A tile that is not settled has two links, or
four if it has no edge; then pair its corners as neighbours. So the links form closed trails through the tiles. Follow
a trail. A link is met *with two edges ahead*, or *with none ahead*. A tile with two edges keeps this kind, one with
three changes "two ahead" into "none ahead", one with no edge or one changes "none ahead" into "two ahead". So a trail
with a tile of the last sort also has one with three edges; this is why the two starts below are enough.

*Start.* If the trail has a tile with three edges, `v y u w` in this order, open `C` at `y u`. The end `y` stays; the
other end, the **front**, is `u`, and the tile is settled, by `v y` and `u w`. Go on at `u`, none ahead. If not, take
a tile with the edges `u y` and `y v`, and `w` opposite to `y`. Open `C` at `y u`; `y` stays, and the front `u` is
next to `w`. Go on at `w`, two ahead; the edge `u w`, once added, settles the tile.

*Two ahead, at `y`.* The front is next to `y`, by an unused edge of the tile just left; `y` has two edges `y u`, `y v`
in the new tile. Add the edge from the front to `y`; one of these two is removed.

- The tile had two edges. The front is `u` or `v`, next to the opposite corner `w` by an unused edge of the tile,
  which will settle it. Go on at `w`, two ahead.
- It had three, `v y u w`. If `y u` goes, the front is `u`, and `v y`, `u w` are left. If `y v` goes, the front is
  `v`, and from it the row reads `v … y u w …`; add `v w`, and `u w` goes: the front is `u`, and `y u`, `v w` are
  left. The tile is settled. Go on at `u`, none ahead.

*None ahead, at `y`.* The front is `y`, without an edge in the new tile.

- The tile has two edges `u w`, `w v`. Of `u` and `v` let `u` be the one that comes after `w`, seen from the front.
  Add `y u`; `u w` goes, the front is `w`, and the tile is settled by `y u` and `v w`. Go on at `w`, none ahead.
- It has no edge or one. Let `z` be the corner paired with `y`, or the other corner without an edge. It is next to `y`
  by an unused edge. Go on at `z`, two ahead. With `y z` a tile that had one edge is settled, and one that had none
  has one edge; it is settled at the second visit, at its other two corners.

Every edge added is an unused edge of the tile at hand or of the one just left, so each of these steps is a backbite.
An edge is in one tile only, so nothing is disturbed that is met later. The end that stayed is a corner of the first
tile and of one other tile only, which is passed last; if that one had no edge and is passed twice, the earlier visit
uses its other two corners. So no step but the last meets this end. There two edges are ahead, those of the first tile
as it was: the front is next to the end that stayed, by an unused edge, and the row closes. All tiles of the trail are
settled now, but for a tile that had no edge and that another trail visits too: it has one edge, and waits for that
trail with its other two corners. Tiles outside the trail are as before. Do this for each trail. ∎

**Turning a tile.** From here on closed rows are settled. Each note has one edge in each of its tiles, and the `n`
edges of the row are its **places**, two for each tile; neighbouring places have a note in common. To *turn* a tile is
to exchange its two rails for its two rungs, or back. The tile is **free** if this gives one cycle. That is so exactly
when its two edges are read by the same step (both rails to the right or both to the left; both rungs down or both
up). Then the two closed rows are linked: open the first at one of the edges, and one backbite adds one new edge and
removes the other old one; the ends are joined by the other new edge.

**Step 2: some tile is free.** Say that a note is passed to the right if the row goes from its tile with the edge `−a`
to its tile with the edge `+a`, and to the left if not. If a tile is not free, its edges are read in opposite
directions, and, for two rails as for two rungs, the corners `x` and `x + a` are passed one way, `x + b` and
`x + a + b` the other way. Suppose that no tile is free. Every edge is in a tile, so for every note, even or odd, a
step `a` keeps the way and a step `b` changes it. Go from `x` to `x + ab` by `b` steps `a`: the way is the same. Go
there by `a` steps `b`: it is the other, as `a` is odd. A contradiction.

**Step 3: the tiles hang together.** Two tiles **alternate** if their places alternate round the row. Join them then;
*the graph of all tiles is connected*. Suppose not. Two different components do not cross: all the places of one lie
between two neighbouring places of the other. For let `T` be a component and `t` a tile outside. No tile of `T`
alternates with `t`, so each has both its places on one side of `t`; tiles on different sides do not alternate, so, as
`T` is connected, all of `T` is on one side of `t`. So the two places of `t` lie in one arc between neighbouring
places of `T`. And a tile that alternates with `t` then has its places in the same arc. Among the arcs between two
neighbouring places of one component that hold at least one place, take one with the fewest. A component `R` with a
place in it has all its places there, and between them there is no other place, by the choice of the arc. So the
places of `R` follow each other on the row, and only the two notes at the ends of this stretch join a tile of `R` to a
tile outside.

Now count these notes in another way. Give a tile the name of its even note `x`. The even notes join the tiles `x` and
`x − p`, the odd ones `x` and `x + q`, with `p = a + b` and `q = b − a`; neither is 0 modulo `n`. The tiles `x`,
`x + p`, `x + 2p`, … come back to `x`; on such a round one leaves `R` as often as one enters it, and the same with
`q`. So the two notes are on one round, say of `p` (the other case is the same). Then no step `q` leaves `R` or enters
it. If the step from `x` to `x + p` leaves `R`, so does the one from `x + q` to `x + q + p`, by another note. In the
same way two notes at least enter `R`. That is four notes, not two. ∎

**Step 4: any two settled closed rows `A` and `B` are linked.** *What a turn does.* Turning a free tile `m` reads one
of the two arcs between its places backwards. A tile that alternates with `m` has one place on it: it becomes free if
it was not, and not free if it was. Two tiles that both alternate with `m` begin to alternate with each other, or
stop. Nothing else changes; `m` stays free. And if two tiles alternate and neither is free, turning both gives one
cycle: the first cuts the row in two cycles, and the second has one place on each.

Let `S` be the set of the tiles in which `A` and `B` differ; suppose it is not empty. If a tile of `S` is free in `A`,
turn it: `S` has one tile less. If none is, two tiles `e`, `f` of `S` alternate. For if not, some tile `s` of `S` has
no other place of `S` on one of the two arcs between its places; turning `s` closes this arc into a cycle, no other
tile of `S` touches it, and `B` is not one cycle.

*To turn both `e` and `f`.* By steps 2 and 3 there is a shortest path `r₁, …, r_k` of tiles, each alternating with the
next, from a tile `r₁` that alternates with `e` or `f` to a free tile `r_k`; neither `e` nor `f` is on it, as the part
after it would be a shorter one, and the last tile is free. As it is shortest, `r₁, …, r_(k−1)` are not free,
`r₂, …, r_k` do not alternate with `e` or `f`, and only neighbours on the path alternate.

1. *Out.* Turn `r_k`, then `r_(k−1)`, and so on to `r₁`. When `r_j` is turned, `j ≥ 2`, the only one of `e`, `f`,
   `r₁, …, r_(j−1)` that alternates with it is `r_(j−1)`. So `r_(j−1)` becomes free, and among these tiles nothing
   else changes, neither which are free nor which alternate. So each is free when its turn comes.
2. *The two.* If `r₁` alternates with one of `e`, `f` only, say `e`, then `e` is free now, `f` is not, and they still
   alternate: turn `e`, which frees `f`, and turn `f`. If `r₁` alternates with both, both are free now and no longer
   alternate: turn `e`, then `f`.
3. *Back.* Turn `r₁, r₂, …, r_k` in this order. After `r₁, …, r_(j−1)` are back, `j ≥ 2`, the row differs by `e` and
   `f` from the one that had `r_j, …, r_k` turned on the way out (from `A` itself at the end). In that one `e` and `f`
   alternate and are not free, so with both turned it is one cycle.

Every row on the way is one cycle, so every turn is a link. Now `S` has two tiles less. After finitely many rounds `A`
has become `B`. ∎

**Older work on steps 2 to 4.** Take the tiles as vertices and the notes as edges: a graph with four edges at each
vertex. A settled closed row is an Euler tour of it that passes each tile by its two rails or by its two rungs, never
from a corner to the opposite one.

- *Three ways through each vertex.* If all three are allowed, changes at one vertex link all Euler tours. This is
  Kotzig's theorem (A. Kotzig, "Eulerian lines in finite 4-valent graphs and their transformations", in: Theory of
  Graphs, Proc. Colloq., Tihany, 1966, Academic Press, 1968, pp. 219-230), as stated by L. Traldi, "On the linear
  algebra of local complementation", [arXiv:1101.1246v4](https://arxiv.org/abs/1101.1246v4), Theorem 7, p. 3. Turning
  a free tile is such a change. What it does to the graph of the tiles that alternate, with a loop at each free tile,
  is the local complement of Definition 10 there, p. 4.
- *Two ways.* If two are allowed at each vertex, the tours are the feasible sets of a delta-matroid: C. Chun, I.
  Moffatt, S. D. Noble, R. Rueckriemen, "Matroids, delta-matroids and embedded graphs", J. Combin. Theory Ser. A 167
  (2019), 7-59, [arXiv:1403.0920v3](https://arxiv.org/abs/1403.0920v3), pp. 17-18, who credit A. Bouchet. Its exchange
  axiom (Axiom 2.1, p. 4) links them by changes at one or two vertices. "If none is free, two tiles of `S` alternate",
  in step 4, is a case of it, proved here directly.
- *Two ways that respect directions of the edges.* Then no change at one vertex gives one tour (from Corollary 4.10
  there, p. 20). Changes at two vertices link all tours: R. Arratia, B. Bollobás, G. B. Sorkin, "The interlace
  polynomial of a graph", J. Combin. Theory Ser. B 92 (2004), 199-233,
  [arXiv:math/0209045v2](https://arxiv.org/abs/math/0209045v2), Lemma 4, p. 3, who credit E. Ukkonen and P. Pevzner.

Step 2 says that two odd steps are not of the last kind, and the round of step 4 makes a change at two tiles out of
changes at one tile, as backbites need. We did not find in these sources a condition under which changes at one vertex
are enough.

By computation (`scripts/backbite_two_odd.py`), step 1 was followed backbite by backbite, and step 4 turn by turn,
each turn tested to give one cycle, from every closed row with 8 to 14 notes, for every such pair of steps in both
orders (7 114 rows), and between 4 500 random pairs of closed rows with 16 to 90 notes. Steps 2 and 3 were tested at
every settled row that step 4 starts a round from.

**Where the two colours are used.** The tiles need them: "the tile of each even note" has no meaning without them.
Step 2 needs that `a` is odd; on other groups than the note clock it can fail, and "Steps that both change a colour"
below does without it. With `n` odd, or one odd and one even step, whether all closed rows are linked is OPEN.

### Steps that both change a colour (proved in Lean)

This goes beyond a note clock: it holds for grids closed up both ways, and on a note clock it is the theorem on two
odd steps.

**Theorem** (`backbiteLinked_of_oddSteps`, `Paths/BackbiteOddSteps.lean`). The notes are the elements of a finite
commutative group, and two steps `a` and `b` are given. Suppose that (`OddSteps`, `Paths/BackbiteTileGroup.lean`)

- the notes can be coloured with two colours, by a homomorphism to `Z/2`, so that `a` and `b` both change the colour;
- every note has four different neighbours: `a ≠ ±b`, `2a ≠ 0` and `2b ≠ 0`.

Then backbites link all rows. If the steps do not reach every note there is no row, and the theorem says nothing.

**What it contains.**

- Two odd steps on an even number of notes, `backbiteLinked_of_twoOddSteps`: the colour is even or odd
  (`TwoOddSteps.oddSteps`).
- Grids closed up in both directions, with an even number of columns and an even number of lines, four or more of each
  (`backbiteLinked_grid`): the colour is that of a chessboard.
- Three examples on groups that are not cyclic: the grid of 4 by 4; `Z/4 × Z/2` with the steps `(1, 0)` and `(1, 1)`;
  and `Z/6 × Z/3` with the steps `(1, 0)` and `(3, 1)`, where the second side is odd.

**Less is assumed than in our first proof for grids.** That one, on paper, asked for two colours, each changed by one
step only, and for `2(a + b) ≠ 0` and `2(a − b) ≠ 0`, so that two tiles share one note at most. One colour that both
steps change is enough (the sum of the two bits is one), and two tiles may share two notes. It also used *one-way
streets*: on such a grid each edge can be given a direction, so that every settled closed row, read one way, follows
them all, and then no tile can be turned alone. In Lean nothing is assumed on which tiles can be turned alone.

**Proof.** The tile of a note `x` of colour 0 is the cycle `x`, `x + a`, `x + a + b`, `x + b`; *settled*, *turning* a
tile, *free* and *alternate* mean the same as for two odd steps, above. Every row is linked to a settled closed row
(`Tiles.exists_settled`), so take two of these, and go from the first to the second by turning the tiles in which they
differ (`Tiles.linked_of_noGap`, `Paths/BackbiteTilePairRows.lean`).

1. *A tile in which they differ is free:* turn it.
2. *None of those is free.* Then two of them, `e` and `f`, alternate. Turn both, a **pair turn**. Each settled closed
   row comes with a function `S t` for each tile `t`, with values 0 and 1, which tells on which side of `t` a note lies.
   A pair turn gives `e` the function of `f` and `f` that of `e`, and adds to the others a correction by these two
   (`pairS`, `Sides.pair`, `Paths/BackbiteTilePair.lean`). A tile that was not free is not free after it.
3. *A pair turn is made of smaller turns* (`Sides.pairTurns`). The functions of `e` and `f` cut the notes into four
   regions. If `e` and `f` share no note, some tile `x` has an edge inside a given region and alternates with `e` or
   with `f`, say with `e`. If `x` is free, turn `x`, `e`, `f`, and `x` back: each is free when its turn comes
   (`Sides.round`). If not, turn `e` and `x` together, then `x` and `f`. Both pairs have a smaller region, so an
   induction on its number of notes ends.
4. *Two tiles that share a note:* open the row at this note. After one backbite at most two edges of the row are not in
   the new closed row, and `loopsLinked_two` links them (`IsRow.linked_pair`).

Step 3 uses that *no two notes cut the board* (`NoGap`, `OddSteps.noGap`): a set of tiles, not empty and not all,
has at least three notes in common with the others. The steps `a + b` and `a − b` lead from tile to tile, by notes of
colour 0 and of colour 1. Each leaves the set as often as it enters it. If both do, that makes four notes. If only one
does, the other step carries a note where it leaves to a second one, and there is one where it enters. If neither does,
the set has no note in common with the others, and no closed row could pass from one to the other. ∎

**Any board.** The proof uses the group and the colour only to find the tiles, so the theorem holds for every graph made
of tiles (`Tiles.backbiteLinked_of_noGap`, `Paths/BackbiteBoards.lean`): *let the edges of a finite graph be those of a
family of cycles of four notes, the tiles, such that every note is in exactly two tiles and two notes next to each other
on a tile are together in no other tile; if no two notes cut the board, backbites link all rows.* Such a board comes
from a graph `H` with four edges at each vertex, put in a cyclic order there: the notes are the edges of `H`, and two of
them are neighbours when they follow each other round a vertex. For a graph drawn in the plane this is its *medial
graph*. That no two notes cut the board says that `H` stays connected when two edges are taken out. Example, in Lean: the
cuboctahedron, with its six squares as tiles, from the octahedron (`backbiteLinked_cuboctahedron`). The statement was
not found in the sources we checked.

*Open: is the condition on cuts needed?* On two boards that two notes do cut, backbites still link all rows (by search,
`scripts/backbite_boards.py`): 12 notes, 3 584 rows, and 18 notes, 64 512 rows. There `H` is two or three triangles with two sides
doubled, joined in a ring by single edges. The proof stops at step 3, where no tile `x` need exist: two tiles can be joined by a
whole stretch of notes instead of one shared note, and the three backbites of a pair turn would need an edge at the
wrong end of that stretch.

*This is the whole open case for boards.* Four edges meet at each vertex of `H`, so every cut of `H` has an even number of
edges. So "no two notes cut the board" is the same as "at least four edges are needed to cut `H`", and for a connected
board the theorem leaves out only those that exactly two notes cut.

*More boards to try:* grids closed up with a flip (a Klein bottle) with even sides. They are boards too, and with these
tiles they are not graphs of two steps in a group.

**Sources.** That pair turns join all tours when the edges have directions is in R. Arratia, B. Bollobás, G. B.
Sorkin, "The interlace polynomial of a graph", J. Combin. Theory Ser. B 92 (2004), 199-233,
[arXiv:math/0209045v2](https://arxiv.org/abs/math/0209045v2), Lemma 4, p. 3, who credit E. Ukkonen and P. Pevzner; what
a turn of one free tile does to the tiles that alternate is in L. Traldi,
[arXiv:1101.1246v4](https://arxiv.org/abs/1101.1246v4), Definition 10, p. 4. The chain of pair turns at a common note,
and its use for backbites, are ours. The theorem was not found in the sources we checked.

By computation (`scripts/backbite_pair_turn.py`): on grids of 16 to 36 notes with even sides, with and without a
twist, every settled closed row follows the one-way streets and no tile can be turned alone; pair turns at a common
note, each done by three backbites, join all the settled closed rows (64 to 24 642 of them).

**Open.** One odd and one even step, or an odd number of notes: there is no such colour, so no tiles of this kind.
The same holds for a grid closed up both ways with an odd side, with the steps `(1, 0)` and `(0, 1)`. Grids that are
not closed up are another question, and nothing here touches it.

### A run of a closed row grows (paper proof, not in Lean)

**Lemma.** Let a closed row contain a piece `S` of `k` rails of one line, `k ≤ N − 2`. Then it is linked, by opening
it once and by one backbite, to a row that contains `S` and one more rail at an end of `S` chosen in advance.

Proof. Let `u` be this end of `S`, and `t` the next note of the line beyond `u`; it is not on `S`, as `S` has
`k + 1 ≤ N − 1` notes. If the rail `u t` is in the closed row, open it at an edge that is neither this rail nor in
`S`. Otherwise open the closed row at its other edge at `u`: the row begins with `u` and all of `S`. Add `u t` and
remove the edge before `t`. That edge is not in `S`, since `t` is not. ∎

By computation it held in 1 411 676 cases (7 to 16 notes; no script is kept).

So when `a` has no common divisor with `n` (one line), all rows are linked as soon as every row is linked to a
closed row that contains a longest run of the row: by turns, close and lengthen, up to the row that uses only the
step `a`, and all openings of that are linked.

### What is left, on two routes

**First route: closing and lowering.** (I) when the number of notes is odd or a step is even, and (II) for all steps,
as stated in "The reduction". For two odd steps nothing is left: "All rows are linked, for two odd
steps" takes the place of both. For the other steps (II) is even enough without the limit on the level. By computation
(II) holds for every pair of steps with 7 to 18 notes, for 1 017 689 openings of closed rows with more than `d` rungs.
Theorem 2 gives a row with two rungs fewer, but that row is open, and closing it again can cost rungs.

**Second route: closing without breaking a run. OPEN.** Let `n` be even, `a` and `b` odd, `a` with no common divisor
with `n`, and let a row contain a piece `S` of rails of the step `a`. All rows are linked for these steps ("All
rows are linked, for two odd steps"), but keeping `S` is a question of its own. *Then backbites that never remove an
edge of `S` lead to a closed row.* With the lemma above this would give all rows for these steps a second time. It
asks for more than that all rows are linked. The proof that every row closes does not carry over: an end that touches
`S` may not be free to move. That `S` is straight must be used: with a bent path of five edges in its place, some rows
do not close. On 12 notes with steps 1 and 5, keep the path 0 1 2 3 4 9 (four steps of 1, then one of 5): from the row
8 7 0 1 2 3 4 9 10 5 6 11, backbites that keep it reach one other row, and neither closes. On these 12 notes no bent
path of two to four edges does this (by computation; no script is kept).

**Two shortcuts that fail.**

- *A small limit on the rungs of open rows.* On 62 notes with steps 1 and 29, the row 0 1 2 3 4 5 6 7 36 35 34 33 32
  31 30 29 58 57 24 25 26 59 60 61 28 27 56 55 54 53 20 21 22 23 52 51 50 49 16 15 14 13 12 11 10 9 8 37 38 39 40 41
  42 43 44 45 46 47 48 19 18 17 has `R = 11` steps of 29. Backbites that never go above `R + 2` such steps reach 353
  rows. None of them is closed, and none has fewer than 11. With `R + 3` allowed, 7 backbites are enough. `R + 3`
  fails in the same way on 78 notes (steps 1 and 37, a row with `R = 15`, 1 557 rows reached), and `R + 4` on 168
  notes (steps 1 and 82, `R = 25`, 147 247 rows reached). So (I) is stated without a limit.
- *Several lines, one after the other.* The second route would extend to more lines if a row could always close
  while its full lines (all their `N − 1` rails in the row) stay full. It cannot. On 20 notes with steps 4 and 9
  there are four lines of five notes, and the row 1 17 13 9 5 14 10 6 2 18 7 3 19 8 12 16 0 4 15 11 has three full
  ones. Backbites that keep three full lines reach four rows, none of them closed.

### Tiles and a cycle, for steps 2 and an odd step on `4k` notes (paper proof, not in Lean)

After `BackbiteTwoOdd.lean` (even `n`, two odd steps), the remaining cases are `n` odd, and `n` even with one even step
and one odd step. The smallest open family of the second kind is `n = 4k` (`k ≥ 2`) with steps `a = 2` and `b` odd,
`1 ≤ b < 2k` (the two-line graphs that also contain the rows stopping bounded-extra shift elimination on `44`, `48`,
and `240` notes).

Call edges of step `±2` **rails**, edges `+b` from an even note to an odd note **`M₀` rungs**, and edges `-b` from an
even note to an odd note **`M₁` rungs**.

**Decomposition.** The `2n` edges partition into `k` vertex-disjoint (hence edge-disjoint) 4-cycles **tiles** covering
all `4k` notes, and one spanning cycle `F` of length `4k`:

- For `j = 0, …, k − 1`, the tile `T_j` is the cycle `4j`, `4j + 2`, `4j + 2 + b`, `4j + b` (two rails and two `M₀`
  rungs). The four residues modulo `4` are distinct since `b` is odd, so the `k` tiles are vertex-disjoint and cover
  all `4k` notes and `4k` edges.
- The remaining `4k` edges form a single cycle `F`: starting at `4j + 2`, the four steps
  `4j + 2 →(+2) 4j + 4 →(−b) 4j + 4 − b →(+2) 4j + 6 − b →(+b) 4(j + 1) + 2`
  advance `j` by `1` modulo `k` and visit four distinct residues modulo `4` (since `4 − b ≡ 2 + b (mod 4)` for odd
  `b`). Thus `F` alternates between the `2k` remaining rails (`F_even`) and all `2k` `M₁` rungs (`F_odd`).

Call a closed row `C` **`T`-settled** if it uses two opposite edges of every tile `T_j` (either both rails or both `M₀`
rungs). Every note lies in exactly one `T_j` and has two edges in `F`, so `C ∩ F` is a perfect matching of the single
cycle `F` — hence either `F_even` or `F_odd`.

**Theorem (second half: all `T`-settled closed rows are linked).** For every `k ≥ 2` and every odd `b` with
`1 ≤ b < 2k`, all `T`-settled closed rows of steps `2` and `b` on `4k` notes are linked by backbites.

*Proof.*

1. **`C ∩ F = F_even`.** Then `C` uses no `M₁` rungs, so it is a closed row of the pure prism `C_{2k} □ K_2` (rails and
   `M₀` rungs). All `T`-settled rows here have exactly one tile using its `M₀` rungs and `k − 1` using their rails
   (`0` gives the two cycles of even and odd notes; `m ≥ 2` gives `m` cycles). By `BackbiteLadder.lean`, all of them
   are linked to the closed row `C₀` with two `M₀` rungs (`0, 2, …, 4k − 2, 4k − 2 + b, …, b`).
2. **`C ∩ F = F_odd`.** Contract the `2k` edges of `F_odd`: the tiles `T_0, …, T_{k−1}` become the vertices of the
   4-regular circulant `Q = C_k(p, q)` with `p = (b − 1)/2` and `q = (b + 1)/2` (`q = p + 1`, `0 ≤ p < q ≤ k`).
   Checking the four corners of `T_j` modulo `4k`:
   - `4j − b = 4(j − q) + 2 + b` (joins `4j` in `T_j` to `4(j − q) + 2 + b` in `T_{j−q}`),
   - `4j + 2 − b = 4(j − p) + b` (joins `4j + 2` in `T_j` to `4(j − p) + b` in `T_{j−p}`),
   - `4j + 2b = 4(j + p) + 2` (joins `4j + b` in `T_j` to `4(j + p) + 2` in `T_{j+p}`),
   - `4j + 2 + 2b = 4(j + q)` (joins `4j + 2 + b` in `T_j` to `4(j + q)` in `T_{j+q}`).

   A `T`-settled closed row with `C ∩ F = F_odd` is an Euler tour of `Q` passing each `T_j` by its two rails
   (`{4j, 4j + 2}` and `{4j + b, 4j + 2 + b}`) or its two `M₀` rungs (`{4j, 4j + b}` and `{4j + 2, 4j + 2 + b}`).
   Write the four half-edges at `T_j` as `−q` (`4j`), `−p` (`4j + 2`), `+p` (`4j + b`), and `+q` (`4j + 2 + b`).
   - *All-rails cycle.* Choosing both rails in every `T_j` gives the cycle advancing
     `4j →(+2) 4j + 2 →(−b) 4j + 2 − b →(+2) 4j + 4 − b →(+b) 4(j + 1)`, which visits all `4k` notes (since
     `2 − b ≡ b (mod 4)`) and uses no `M₀` rungs. It is a closed row of the pure prism `C_{2k} □_{-b} K_2` (rails and
     `M₁` rungs), hence linked by `BackbiteLadder.lean` to the closed row `C₁` with two `M₁` rungs
     (`0, 2, …, 4k − 2, 4k − 2 − b, …, −b`). Opened at a rung, both `C₀` and `C₁` have one rung — the fewest possible —
     so `BackbiteFewestRungs.lean` links `C₀` and `C₁`.
   - *If `b = 1` (`p = 0`) or `b = 2k − 1` (`q = k ≡ 0 mod k`).* Then one step is a self-loop on every `T_j`, so
     turning any `T_j` only reverses the traversal of that self-loop edge relative to the rest of the tour and never
     disconnects it. Every tile is free, and turning the `M₀`-rung tiles one by one reaches the all-rails cycle.
   - *Otherwise `p, q ≢ 0 (mod k)`: some tile is free.* As in Step 2 of `BackbiteTwoOdd.lean`, suppose no `T_j` is
     free. Then in each `T_j` its two used edges are read in opposite directions: whether `T_j` uses its two rails or
     its two `M₀` rungs, it either enters on both of `±q` and leaves on both of `±p` (`way(T_j) = +1`), or enters on
     both of `±p` and leaves on both of `±q` (`way(T_j) = −1`). Every `+p` edge goes from `+p` to `−p` and every `+q`
     edge goes from `+q` to `−q`, so both steps `p` and `q` flip `way`. Going from `T₀` to `T_{pq}` by `q` steps of
     `p` flips `way` `q` times, while `p` steps of `q` flips it `p` times — impossible since `q = p + 1`.
   - *Otherwise `p, q ≢ 0 (mod k)`: the alternating graph is connected.* As in Step 3 of `BackbiteTwoOdd.lean`, if it
     were disconnected, a minimal-arc component would give a nonempty proper subset `R ⊊ V(Q)` with at most `2`
     boundary edges in `Q`.
     - If `2p ≢ 0`, `2q ≢ 0`, and `p ≢ −q (mod k)`, the `p`- and `q`-cycles are disjoint, each has length at least
       `3`, and each crosses the cut an even number of times. One step (say `q`) crosses `0` times, so `R` is a union
       of `q`-cycles; any `p`-edge leaving `R` then shifts along its whole `q`-cycle to give at least `3` leaving
       edges, hence at least `4` boundary edges (as the cut size is even).
     - If `p ≡ −q (mod k)` (i.e. `b = k`), `Q` is `C_k(p)` with doubled edges (`gcd(p, k) = 1` as `2p + 1 = k`), so
       every cut has size at least `4`.
     - If `2p ≡ 0 (mod k)` (`k = 2p`, `q = p + 1`, `p ≥ 2` since `q ≢ 0 mod k`), the `p`-edges are doubled matchings
       `j ↔ j + p`. If `R` cuts a `p`-pair (at least `2` edges), it must be a union of `q`-cycles: impossible if `p` is
       even (`gcd(p + 1, 2p) = 1`), and if `p ≥ 3` is odd the two `q`-cycles are even and odd indices, so every
       `p`-pair crosses between them (`2p ≥ 6` edges). If `R` cuts no `p`-pair, it is a nonempty proper union of
       `p`-pairs, and the quotient by `p`-pairs is a cycle with doubled edges, so the cut has size at least `4`. The
       case `2q ≡ 0 (mod k)` is symmetric.
   - *Linking to all-rails.* Step 4 of `BackbiteTwoOdd.lean` (turning one free tile, or two alternating tiles via a
     shortest path to a free tile and back) uses only the two previous bullets and reduces the number of tiles where `C`
     differs from the all-rails cycle until they agree. ∎

This bypasses the bounded-extra `m₁ + 1` traps on `44`, `48`, and `240` notes because landing in `F_odd` (`m₁ = 2k`) is
just as good as landing in `F_even` (`m₁ = 0`).

**Verified by script (not in Lean):** all assertions above — disjointness and coverage of `T_j`, `F` being one
alternating `4k`-cycle, the `Q = C_k(p, q)` half-edges, the `k` Hamiltonian cycles in `F_even`, the all-rails cycle and
every tile free in it, single-tile-flip connectivity of all `F_odd` `T`-settled cycles, and absence of `2`-edge cuts
in `Q` — were checked exhaustively for all `54` pairs `(k, b)` with `2 ≤ k ≤ 10` and `b` odd, `1 ≤ b < 2k`.

**First half: OPEN.** To complete `n = 4k`, `a = 2`, `b` odd, it remains to prove that every row of `C_{4k}(2, b)` is
linked to a `T`-settled closed row (equivalently, closed with `Φ(r) = ∑_v |1 − deg_T(v)| = 0`). Strictly monotone
`Φ`-descent can stall (for instance on `12` notes with step `3` at `Φ = 2`, and on the `44`- and `48`-note rows above
at `Φ = 6`), and a simple random walk along `F` hits closed rows with `deg_T(v) ∈ {0, 1}` everywhere (no `deg_T = 2`
corner to open at).

A two-stage `Φ`-bounded approach works on every row of the samples below (computed, **not** proved on paper). Run over
every row of the small note clocks, Stage 2 needs the bound `Φ ≤ 4` in place of `Φ ≤ 2`: see "Every row, 8 to 32
notes" below.

- *Stage 1 (`Φ > 0 → Φ = 0`).* Allowing `Φ ≤ Φ(r) + 2`, every one of `250` random rows (`25` each across `n = 12` with
  `b = 3, 5`; `n = 16` with `b = 3, 5`; `n = 20` with `b = 5, 7`; `n = 24` with `b = 5, 7`; `n = 44` with `b = 7`; and
  `n = 48` with `b = 5`) reached a strictly lower `Φ`, exploring at most `154` rows. Both the `44`-note `(2, 7)` and
  `48`-note `(2, 5)` rows that stop bounded-extra shift elimination dropped from `Φ = 14` straight to `Φ = 0` in `7`
  drops each.
- *Stage 2 (`Φ = 0` open → `T`-settled closed).* Write `Fe` and `Fo` for the numbers of edges of `F_even` and `F_odd`
  in `r`. At `Φ = 0`, if `min(Fe, Fo) = 0` then `r` uses `2k` `T`-edges and `2k − 1` edges of one `2k`-edge matching of
  `F`, so its two ends are automatically joined by the single missing edge of that matching — `r` is already a
  `T`-settled closed row. Dropping `min(Fe, Fo)` at `Φ ≤ 2` uses three local `F`-slides (and their `Fe ↔ Fo` mirrors):
  - *`C1` (1 move, `Φ = 0 → 0`):* if the front `f` has `Fe`-neighbour `v₁` and the used `Fo`-edge `v₁ v₂` has `v₂`
    before `v₁` in `r`, add `f v₁` and remove `v₁ v₂`. Then `f` moves to `v₂` and `Fo` drops by `1`.
  - *`C2a` (3 moves, `Φ = 0 → 2 → 2 → 0`):* if `w` (in `T(v₁) = (v₁, w, u, z)`) comes before `v₁` and `z` comes before
    `u` seen from `w`, do `(+f v₁, −v₁ w)`, `(+w u, −u z)`, `(+z v₁, −v₁ v₂)`. This flips `T(v₁)` and replaces
    `v₁ v₂ ∈ Fo` with `f v₁ ∈ Fe`.
  - *`C2b` (4 moves, `Φ = 0 → 2 → 2 → 0 → 0`):* in the cases checked (`n = 12, 16`), a 3-move flip of the tile
    `T(Fo_nbr[f])` reverses the middle stretch and turns `C2b` into `C1`.
  Among `60` random `Φ = 0` open rows for each of `9` pairs (`n = 12` with `b = 3, 5`; `n = 16` with `b = 3, 5`;
  `n = 20` with `b = 5, 7`; `n = 24` with `b = 5`; `n = 44` with `b = 7`; `n = 48` with `b = 5`), all `420` rows on
  `n = 12..24` dropped `min(Fe, Fo)` in at most `5` moves at `Φ ≤ 2` (`4` moves except `5` rows on `n = 20, b = 5`).
  The `3` rows on `n = 44, 48` that needed more than `6` moves all still dropped `min(Fe, Fo)` at `Φ ≤ 2`:
  - `n = 44, b = 7` (`Fe = 20, Fo = 1`): `26 24 22 29 31 33 35 37 39 41 43 36 34 32 30 28 21 19 17 15 13 11 9 7 5 3 1 38 40 42 0 2 4 6 8 10 12 14 16 18 20 27 25 23` reaches closed `T`-settled `(21, 0)` in `10` moves (`1 805` rows) by a 3-move periodic `F`-slide (`+26-19(Fo), -21-19(T3); +23-21(Fe), -21-28(Fo); +21-19(T3), -17-19(Fe)`, repeated on `17-24 / 28-26 / 26-24`, then finishing at `T5`).
  - `n = 48, b = 5` (`Fe = 18, Fo = 5`): drops to `(19, 4)` in `8` moves (`382` rows) and reaches closed `T`-settled `(23, 0)` in `17` moves (`22 967` rows).
  - `n = 48, b = 5` (`Fe = 16, Fo = 7`): drops to `(17, 6)` in `7` moves (`166` rows).

Further stress tests (all with **0 failures, 0 cuts**):

- *`n = 240, b = 53` row from `scripts/backbite_shift_elim.py` (which traps `m₁ + 1` in `107 520` rows).*
  Stage 1 (`Φ ≤ Φ(r) + 2`) drops `Φ = 70 → 0` in `35` drops (`max_states = 5 888`, `max_depth = 18`). Stage 2
  (`min(Fe, Fo)` at `Φ ≤ 2`) then walks from `(Fe = 39, Fo = 80)` straight to the closed `T`-settled row
  `(Fe = 0, Fo = 119)` in `F_odd` in `39` drops, every drop taking at most `7` moves and fewer than `500` rows.
- *SA hunts and full chains.* Stage 1 (`Φ ≤ Φ(r) + 2`) had `0` failures across SA hunts on `n = 12..80` (`15` restarts
  × `100` steps) and `n = 16, 24, 48, 120, 160, 240` (`12` restarts × `80` steps; `max_depth = 6`,
  `max_states = 517`). Full Stage 1 + Stage 2 chains passed `202 / 202` random rows across `n = 12..80`, and a Stage 2
  SA check (`40` rows × `9` pairs `n = 12..48`) had `0` failures (`max_depth = 25`, `max_states = 582` on `n = 48, b = 5`).
- *What the hardest corridors look like.* On `n = 240, b = 53`, the longest Stage 1 drops are sequences of `C1` steps
  (`+F, −F`) and `C2a` 3-move flips (`+F, −T; +T, −T; +T, −F`) along `F`, ending at a `deg_T = 2` defect. In Stage 2,
  even when all four slides (`{L, R} × {Fe, Fo}`) are `C2b`, a `2`-end `C1` corridor at `Φ = 2` closes it — for example
  on `n = 60, b = 7` (`Fe = 10, Fo = 19`),
  `10 8 6 4 2 9 16 18 11 13 20 22 15 17 24 26 19 12 5 3 1 59 57 55 53 46 39 32 25 23 30 37 44 51 49 47 45 38 31 33 40 42 35 28 21 14 7 0 58 56 54 52 50 48 41 34 27 29 36 43`
  drops to `Fe = 9` in `25` moves exploring only `79` rows: `L` enters `T₁₄` (`+10-3, -5-3`), walks `11` straight `C1`
  steps (`+Fe, −Fo`) along `F_pos = 10 → 12 → … → 32`, `R` walks `10` straight `C1` steps (`+Fo, −Fe`) along
  `F_pos = 47 → 49 → … → 5 → 7` back to `3`, then settles `T₁₄` and takes one `C1` step.

What remains open is proving that the `C1` / `C2a` `F`-walk (and the `Φ ≤ 2` `2`-end `C1` corridor when both ends hit
`C2b`) cannot cycle without hitting a `deg_T ≠ 1` defect (Stage 1) or returning to `T(v₁)` with smaller `min(Fe, Fo)`
(Stage 2).

**Every row, 8 to 32 notes: Stage 2 needs `Φ ≤ 4`.** A run over every row of the note clocks of this family with 8 to
32 notes, in place of samples, gives:

- Stage 1 (`Φ ≤ Φ(r) + 2`) holds for every row.
- Stage 2 with `Φ ≤ 2` stops on 32 notes with `b = 7`, on the open row
  `0 2 4 11 9 7 5 30 23 25 27 29 31 1 3 28 21 14 16 18 20 22 24 26 19 12 10 8 6 13 15 17` (`Φ = 0`, `Fe = 12`,
  `Fo = 3`): through rows with `Φ ≤ 2`, backbites at either end reach only 19 rows (a row and its reverse counted
  once), and none of them with `Φ = 0` has `min(Fe, Fo)` below 3. With `Φ ≤ 4` a `T`-settled closed row is reached,
  among about 2.1 million rows. Two programs written apart agree on this row.
- Stage 2 with `Φ ≤ 4` holds for every row tested.

So the statement left to prove for Stage 2 is the one with `Φ ≤ 4`; the samples with `Φ ≤ 2`, above and below, do not
meet this row.

**What breaks both `Φ ≤ 2` traps: a depth-`2` `T_j`-flip.** The `32`-note `(2, 7)` row (`19` rows at `Φ ≤ 2`) escapes
`min(Fe, Fo) = 3 → 2` at `Φ ≤ 4` in **`6` moves (`545` rows)**:

- `L +0−30(Fe), −5−30(T₇)` (`Φ = 2`), `L +5−12(Fo), −19−12(T₃)` (`Φ = 4`), `L +19−21(T₃), −14−21(T₃)` (`Φ = 4`),
  `L +14−12(T₃), −5−12(Fo)` (`Φ = 2`), `L +5−30(T₇), −0−30(Fe)` (`Φ = 0`): these five moves leave both endpoints `(0, 17)`
  and every tile except `T₃` unchanged, flipping only `T₃`.
- `R +17−19(Fe), −26−19(Fo)` (`Φ = 0`, `Fe = 13, Fo = 2`): flipping `T₃` turns this from a blocked `C2b` slide into a
  `1`-move `C1` drop. From there, `Φ ≤ 2` finishes `(13, 2) → (14, 1)` (`1` move) and `(14, 1) → (15, 0)` (`4` moves).

A random SA hunt found a second `Φ ≤ 2` trap on **`44` notes with `b = 9`**:
`36 38 40 5 3 1 43 34 25 27 29 31 33 35 37 39 41 32 23 14 16 18 20 22 13 15 24 26 17 19 28 30 21 12 10 8 6 4 2 0 42 7 9 11`
(`Fe = 14, Fo = 7`, `27` rows at `Φ ≤ 2`, none below `7`). It escapes by the same depth-`2` flip in **`6` moves
(`461` rows)**: `L` takes `+36−1(T₉), −3−1(T₉)` (`Φ = 2`), flips only `T₃` via `12 / 23 / 12` (`Φ = 4`), undoes
`3 / 1` (`Φ = 0`, endpoints `(36, 11)` unchanged), and `R +11−13(Fe), −22−13(Fo)` drops to `(15, 6)`; `Φ ≤ 2` then
walks straight to `(21, 0)` (`5` `C1` moves and a `4`-move finish).

Because a nested depth-`d` tile flip takes `Φ = 2d`, the bound `Φ ≤ 4` may likewise stop on larger note clocks (much as
`R + 2`, `R + 3`, `R + 4` do in "Two shortcuts that fail" above), so Stage 2 without a fixed `Φ` bound — allowing
arbitrary-depth tile flips — is the safer statement to aim to prove.

**Inductive depth-`d` `Order-2` tile-flip lemma (proved on paper).** For a row `r = v₀ … v_{n−1}` with a settled tile
`T_j = (w, a, x, y)` in order `v₀, …, x, y, …, a, w, …` (`a w, x y ∈ r`), the `3` backbites `v₀ → w`, `a → x`, `y → w`
flip only `T_j` to `{a x, y w}`, keep both endpoints `(v₀, v_{n−1})`, `r ∩ F`, and every other tile fixed, and peak at
`Φ(r) + 2`. Inductively, if `v₀ → w'` cuts `a' w' ∈ T_i` (`i ≠ j`) and the prefix `[a', …, v₀]` admits a depth-`(d − 1)`
`Order-2` flip of `T_j` that never touches `w'` or `v₀ w'`, then applying `v₀ → w'`, that flip, and `a' → w'` flips
only `T_j` while fixing `(v₀, v_{n−1})`, `r ∩ F`, and all other tiles, peaking at `Φ(r) + 2d`.

- Both `Φ ≤ 2` traps above (`C_32(2, 7)` and `C_44(2, 9)`) are broken by `C1` plus pure depth-`2` `Order-2` flips
  (`max_d = 1` exhausts at `1` row; `max_d = 2` drops `(12, 3) → (13, 2)` and `(14, 7) → (15, 6)`).
- A third `Φ ≤ 2` trap turned up on `52` notes with `b = 11` (`Fe = 20, Fo = 5`, `23` rows at `Φ ≤ 2`), also broken at
  `Φ ≤ 4` in `6` moves (`615` rows). Targeted SA hunts across `n = 32..64` found no `Φ ≤ 4` trap.
- Pure nested `Order-2` flips alone are not enough for all of Stage 2: on the `60`-note `(2, 7)` all-four-`C2b` row,
  they exhaust at `1` row for `max_d = 1, 2, 3`, whereas allowing `C1` steps inside the `Φ = 2` corridor closes it in
  `25` moves (`79` rows).

**Stronger clue: both stages appear to be geometry-free.** (For Stage 2 these tests use the bound `Φ ≤ 2`, which stops
on the 32-note row above; they were not run again with `Φ ≤ 4`.) Testing completely random 4-regular simple graphs
`G = F ⊔ (⨆_{j=0}^{k−1} T_j)` (a `4k`-cycle `F` plus `k` arbitrary vertex-disjoint `4`-cycles covering `V(F)`, with no
edge shared with `F`):

- *Stage 1 on random `F ⊔ (⨆ T_j)`:* `1 000 / 1 000` random graphs (`250` each at `n = 12, 16, 20, 24`) dropped all the
  way from a scrambled row to `Φ = 0` staying at `Φ ≤ Φ(r) + 2` (**`0` failures**, `max_depth = 4, 5, 5, 6`,
  `max_states = 103, 246, 306, 436`), without even requiring a `T`-settled closed row to exist. The same holds for
  other even `2`-factors `H` (single `n`-cycle, disjoint `C₆`s, mixed even cycles, and even when `F` is disconnected
  or has odd cycles such as `C₃ + C₃ + C₆` or `C₅ + C₇`; `0` failures, `1` cap cut at `n = 24` for a single cycle `H`),
  and in SA hunts on `H = ⨆ C₄` at `n = 16, 24, 32, 40` (`15 × 50` steps each, `0` failures, `0` cuts, `max_depth = 6`),
  whereas odd cycles in `H` (`C₃` components) fail immediately because `Φ = 0` is impossible.
- *Stage 2 on `C_{4k}(2, b)` vs random `F ⊔ (⨆ T_j)`:* on `C_{4k}(2, b)`, `599 / 599` random `Φ = 0` open rows
  (`n = 12, 16, 20, 24, 44, 48, 60`) dropped `min(Fe, Fo)` at `Φ ≤ 2` using only `F`-edges and **one** tile `T_j`
  (entered by `(+F, −T)`, `(+T, −F)`, or `(+T, −T)`), leaving all `k − 1` other tiles frozen (**`0` failures**,
  `max_depth = 30`); a further `1 559 / 1 559` steps across `n = 20, 24, 28, 32` also passed (`0` failures, `0` cuts,
  `max_depth = 21`). On random `F ⊔ (⨆ T_j)` graphs with at least one `T`-settled closed row, the `1`-tile lemma passed
  at `n = 12, 16` (`400 / 400`, `max_depth = 7, 10`; and `1 621 / 1 621` in a second run), **but fails at `n = 20`**:
  with `T = [[1, 4, 11, 14], [15, 8, 0, 9], [5, 2, 13, 18], [3, 16, 7, 10], [17, 12, 19, 6]]` and
  `r = 9 15 14 1 0 8 7 10 11 4 5 18 19 12 13 2 3 16 17 6` (`Fe = 8, Fo = 1`; `6` `T`-settled closed rows in `F_even`
  and `9` in `F_odd`), every single-tile `Φ ≤ 2` search exhausts with no drop (`1, 109, 256, 123, 21` states), while
  unrestricted `Φ ≤ 2` reaches closed `T`-settled `(Fe = 9, Fo = 0)` in `7` moves (`262` states) by flipping `T₁` in
  `4` moves (keeping `Fe = 8, Fo = 1`) and then `T₀` in `3` moves. Unrestricted `Φ ≤ 2` full-chain Stage 2 passed
  `998 / 1 000` random graphs (`200` each at `n = 12, 16, 20, 24, 28`, **`0` failures**, `2` cap cuts at `n = 28`,
  `max_depth = 14`).
- *Necessity of a `T`-settled closed row for Stage 2:* on `n = 12` with `T = [[2, 11, 5, 8], [10, 4, 9, 3], [6, 1, 7, 0]]`,
  the row `7 0 1 6 5 8 9 3 2 11 10 4` (`Fe = 4, Fo = 1`) has `0` `T`-settled closed rows and no `Φ ≤ 6` path to one.

**`F`-end lemma (proved on paper, zero exceptions).** For any simple graph `G` partitioned into `k ≥ 2` vertex-disjoint
`4`-cycles `T₀, …, T_{k−1}` (`H = ⨆ T_j`) and remaining edges `F = E(G) \ E(H)`, if a row `r = v₀ … v_{n−1}` has an
endpoint `u = v₀` with `deg_H(u) = 0`, then a **single backbite** from `u` lowers `Φ` by `2` (`Φ(r') = Φ(r) − 2`).

*Proof.* Let `T_j = (u, w₁, x, w₂)` be the `4`-cycle containing `u`. Since `deg_H(u) = 0`, neither `u w₁` nor `u w₂`
is in `r`, so `v₁` is joined to `u` by an edge of `F`, and the only possible edges of `r` in `T_j` are `w₁ x` and
`w₂ x`.

- If at least one of `w₁, w₂` (say `w = v_j`) is not joined to `x` in `r`, then `deg_H(w) = 0`. Because `G` is simple
  and `u v₁ ∈ F`, we have `2 ≤ j ≤ n − 1` (note `j = n − 1` is allowed in a backbite). Biting `u` to `v_j` removes
  `v_{j−1} v_j ∈ F` (leaving `deg_H(v_{j−1})` unchanged) and adds `u v_j ∈ T_j`, changing `deg_H(u)` and `deg_H(v_j)`
  from `0` to `1`, so `Φ` drops by `2`.
- Otherwise both `w₁ x` and `w₂ x` are in `r`, so `w₁, x, w₂` are consecutive along `r` as `v_{j−2}, v_{j−1}, v_j`
  (in either order) with `v_{j−1} = x`, `deg_H(x) = 2`, `deg_H(v_j) = 1`, and `4 ≤ j ≤ n − 1`. Biting `u` to `v_j`
  removes `x v_j ∈ T_j` and adds `u v_j ∈ T_j`, changing `deg_H(u)` from `0` to `1`, `deg_H(x)` from `2` to `1`, and
  leaving `deg_H(v_j) = 1`, so `Φ` again drops by `2`. ∎

Consequently, Stage 1 is fully reduced to showing that every row `r` with `Φ(r) > 0` and **both** endpoints having
`deg_H = 1` admits a `Φ ≤ Φ(r) + 2` backbite sequence reaching either smaller `Φ` or an endpoint with `deg_H = 0` at
`Φ = Φ(r)`. (The `F`-end lemma was also sanity-checked on `5 714 / 5 714` random `F`-end rows across `n = 8, 12, 16, 20`
with `0` failures.)

**Two further exact consequences (`HH`-neighbour and `F`-closed lemmas, proved on paper).** Keep the same setup:
`G` is any simple graph whose vertex set is partitioned into `k ≥ 2` vertex-disjoint `4`-cycles `T₀, …, T_{k−1}`
(`H = ⨆ T_j`), with `F = E(G) \ E(H)` and `Φ(r) = ∑_v |1 − deg_H(v)|`.

- *`HH`-neighbour lemma (at most `2` moves, never above `Φ(r)`):* let `r = v₀ … v_{n−1}` have `deg_H(v₀) = 1` and
  `Φ(r) = Φ₀ > 0`. If `v₀` has an `F`-neighbour `w = v_j ≠ v_{n−1}` with `deg_H(w) = 2`, then `2 ≤ j ≤ n − 2` (as
  `v₀ v₁ ∈ H` and `G` is simple) and `v_{j−1} w ∈ H`. Biting `v₀` to `w` adds `v₀ w ∈ F` and removes `v_{j−1} w ∈ H`,
  keeping `deg_H(v₀) = 1` and lowering `deg_H(w)` from `2` to `1`. If `deg_H(v_{j−1}) = 2` then `Φ` drops to `Φ₀ − 2`
  in one move; otherwise `deg_H(v_{j−1}) = 1` drops to `0`, so `Φ = Φ₀` with `F`-end `v_{j−1}`, and the `F`-end lemma
  drops `Φ` to `Φ₀ − 2` in one more move.
- *`F`-closed lemma (`Φ ≤ Φ(r) + 2`):* if `r = v₀ … v_{n−1}` has `Φ(r) = Φ₀ > 0` and `v₀ v_{n−1} ∈ F`, then backbites
  staying at `Φ ≤ Φ₀ + 2` lower `Φ` to `Φ₀ − 2`. *Proof.* If either end has `deg_H = 0`, apply the `F`-end lemma.
  Otherwise `deg_H(v₀) = deg_H(v_{n−1}) = 1`. Since `Φ₀ > 0`, let `i` (`1 ≤ i ≤ n − 2`) be the smallest index with
  `deg_H(v_i) ≠ 1`. Along the cycle `C = r ∪ {v₀ v_{n−1}}`, the edges before `v_i` strictly alternate `F` and `H`:
  `v_{n−1} v₀ ∈ F, v₀ v₁ ∈ H, v₁ v₂ ∈ F, …`. For each `t` with `2t + 1 < i`, starting from
  `r^{(t)} = v_{2t} v_{2t+1} … v_{2t−1}` (with `v_{−1} = v_{n−1}`, `Φ = Φ₀`), two `j = n − 1` backbites rotate the
  opening forward by two vertices: first `v_{2t−1}` bites `v_{2t}` (adding `v_{2t−1} v_{2t} ∈ F`, removing
  `v_{2t} v_{2t+1} ∈ H`, raising `Φ` to `Φ₀ + 2`), then `v_{2t}` bites `v_{2t+1}` (adding `v_{2t} v_{2t+1} ∈ H`,
  removing `v_{2t+1} v_{2t+2} ∈ F`, restoring `Φ = Φ₀`) to reach `r^{(t+1)} = v_{2t+2} … v_{2t+1}`. When `i = 2m` is
  even, `v_{i−1} v_i ∈ F` forces `deg_H(v_i) = 0`, so `r^{(m)}` has `F`-end `v_i` at `Φ = Φ₀` and the `F`-end lemma
  drops `Φ` to `Φ₀ − 2`. When `i = 2m + 1` is odd, `v_{2m} v_i ∈ H` forces `deg_H(v_i) = 2`; biting `v_{2m}` from
  `v_{2m−1}` (`j = n − 1`, removing `v_{2m} v_i ∈ H`) leaves `Φ = Φ₀` with `F`-end `v_{2m}`, and the `F`-end lemma
  drops `Φ` to `Φ₀ − 2`. ∎

- *Complete corollary for cubic `M ⊔ (⨆ T_j)`:* if `F = M` is a **perfect matching** (so `G` is any simple cubic graph
  partitioned into a matching `M` and `k ≥ 2` vertex-disjoint `4`-cycles; diagonals of `T_j` are allowed in `M`), then
  **every** row `r` is linked by backbites staying at `Φ ≤ Φ(r) + 2` to a `T`-settled closed row in `M` (`Φ = 0`).
  Indeed, if both ends have `deg_H = 1` and `v₀ v_{n−1} ∉ M`, then `v₀`'s unique `M`-neighbour `w ≠ v_{n−1}` has no
  `M`-edge in `r`, so `deg_H(w) = 2` and the `HH`-neighbour lemma drops `Φ` by `2` never above `Φ₀`; if
  `v₀ v_{n−1} ∈ M`, the `F`-closed lemma drops `Φ` by `2` at `Φ ≤ Φ₀ + 2`. At `Φ = 0`, all `4k` vertices have `deg_H = 1`,
  so `r` uses `2k − 1` of the `2k` edges of `M`, and the remaining edge joins its endpoints. (Contrast with `H = ⨆ C₆`
  or `H = C_n`, where the `F`-end lemma fails and `Φ ≤ Φ₀ + 2` fails in random tests: `2 / 120` on `C₆ + C₆`, `18 / 120`
  on `C₁₂`, `34 / 150` on `C₂₀`.) Both the cubic theorem (`1 000 / 1 000` rows across `n = 8..24`, `max_total_moves = 21`)
  and the `F`-closed lemma on random `4`-regular `F ⊔ (⨆ T_j)` (`827 / 827` rows across `n = 8..24`,
  `max_moves_per_drop = 18`) were sanity-checked constructively with `0` failures.

For `4`-regular `F ⊔ (⨆ T_j)` (including `C_{4k}(2, b)`), Stage 1 is now reduced to rows with `Φ(r) > 0`, both ends
having `deg_H = 1`, `v₀ v_{n−1} ∉ F`, and no `F`-neighbour of either end having `deg_H = 2`. In a quick coverage check
(`1 185` random rows across `C₁₆(2, 3)`, `C₂₀(2, 3)`, `C₂₄(2, 5)`, and random `F ⊔ (⨆ T_j)` on `16` notes), `C1` slides
alone already reach one of the three proved lemmas (`F`-end, `HH`-neighbour, or `F`-closed) on `1 179 / 1 185` rows
(`99.5%`, including `293 / 293` on random `16`-note graphs); every single miss (`3, 1, 2, 0`) has a `C1`-component of
size `1` (all four `F`-moves hit tile edges).

### Open rows: what is known, and where proofs break

**The state of (A).** By computation (`scripts/backbite_levels.cpp open`), on 7.7 million random rows of 13 layouts
of 24 to 60 notes, a way always exists; going no higher than the starting level is enough except for 5 434 rows,
which need one or two levels more (one search was cut). For (C), on 453 000 random closed rows of 11 layouts, there
is always a way at the starting level (`low`; one search was cut).

**A rule for two and three lines. OPEN.** Let a row have more than `d − 1` rungs. Use only the rails, the rungs of
the row itself, and all the rungs between two neighbouring lines, one of which is the line of an end. The rule says
that for at least one such pair of lines, backbites lead to a row of lower level, or to a closed row with at most
`max(G, 2(d − 1))` rungs, or to a row with `d − 1` rungs. There is no limit on the number of backbites nor on the
level on the way.

- On two and three lines there is no exception in 81 million rows (`ladder`): every row on 16 layouts of up to 27
  notes, and random rows on 51 layouts of up to 60 notes. Proved, it would give (A) there, by induction
  on the level.
- On four lines it fails. 24 notes in 3 layers of 8 with turn 4 (`ladder 8 3 4`): 0 8 16 4 12 20 21 1 9 17 18 6 5 13
  14 22 2 10 11 19 7 15 23 3. The row goes through the lines 0, 1, 2, 1, 2, 3: its spare rungs are between the two
  middle lines, and its ends are on the outer ones. Whichever pair of lines is chosen, the rows reached always cross
  between the middle lines at least twice. On two or three lines any two lines are neighbours, so there is no such
  middle.
- What the library has on two and three lines: all rows are linked for three lines without a shift, of nine notes or
  more (`BackbiteLayersThree.lean`), and for two lines without a shift (`BackbiteLadder.lean`). With a shift, two
  lines are the steps 2 and b, b odd; b = 3 is proved for every number of notes, and any b to 33 notes. The first
  steps left are 2 and 5.

**Two lines: when one backbite is enough** (paper proof). The lines alternate at each rung, so `e = 1` when `R` is
odd and `e = 0` when it is even, and the level `G` is always even. Let `G > 2`.

- If `R` is odd and the ends are joined by a rung, or `R` is even and they are joined by a rail, the row closes with
  `G` rungs.
- Let `R` be odd, `a` an end, and `y` a neighbour of `a` on its line that is not next to `a` in the row. If the row,
  read from `a`, comes to `y` by a rung, the backbite along `a y` removes that rung; `R − 1` is even, so the level
  falls by 2.
- Otherwise it comes to `y` by a rail. The backbite then moves the end by two notes along its line, and the only new
  rail at that end leads back.

**Where proofs break.** Three ways to prove (A), each with a row where it stops:

1. **Never going above the level.** It fails on 20 notes, steps 2 and 3: 0 2 5 3 1 19 17 14 16 18 15 13 11 8 6 4 7 9
   12 10. The row has 6 rungs (steps of 3) and both ends on one line. Without going above level 6, each end only
   moves by two notes and back: 4 rows. With level 8 allowed, 4 backbites lead to a row of lower level. (`way 20 1
   14`; `stuck`, on every row: for two steps that make two lines, none on fewer than 20 notes; on three lines or
   more, none on fewer than 30.)
2. **A fixed list of cases.** The shortest ways grow with the number of notes in the rows we found: 5 backbites on
   24 notes, 9 on 40, 15 on 60, 20 on 130, going at most four levels above the start (two lines). A higher level
   shortens some of these ways and not others. We have no proof that they grow without bound.
3. **A forced walk and a parity count**, after A. G. Thomason, "Hamiltonian cycles and uniquely edge colourable
   graphs", Ann. Discrete Math. 3 (1978), 259-268: keep one end, and allow only the rails, the rungs of the row, and
   two rungs more. It fails on 60 notes, steps 2 and 5: 5 3 1 59 57 55 53 51 49 47 52 54 56 58 0 2 4 6 8 10 15 13 11
   9 7 12 14 19 17 22 20 18 16 21 23 25 27 32 34 36 38 40 42 44 46 48 50 45 43 41 39 37 35 33 31 29 24 26 28 30.
   None of the 1 275 pairs of rungs leads to a better row, even with both ends free (`extra 12 5 2`). A forced walk
   stops at a note without a rung, and only a new rung there lets it go on.

What a proof needs is a quantity that improves along a way on which the level has to rise first, or an argument that
does not follow the way. For one given number of notes in a layer, the folding of `BackbiteFold.lean` should leave a
finite list of cases, as it did for three: steps 2 and 5 for every number of notes would be such a list.

**A different descent: drop one shifted matching (Shift Elimination). The rule as first stated stops on some rows,
from 44 notes on, and with one more edge allowed it stops on a row of 240 notes; with two more it is OPEN.** Nothing
here is proved. Instead of lowering the total number of rungs under a level bound, let `E` be the single shifted wrap
matching between the last line and the first, `E = {((d − 1, x), (0, x + s)) : x mod N}`. Removing `E` leaves the
unshifted cylinder `H = G \ E` (`C_N □ P_d`):

- For `d = 2`, `H` is the closed ladder `C_N □ K_2`, whose rows are already linked (`BackbiteLadder.lean`). A descent
  of this kind would settle all two-step note clocks with steps `2` and `b` (`b` odd) on every even number of notes,
  starting with `2` and `5`.
- For `d = 3`, `H` is `C_N □ P_3`, whose rows are already linked for `N ≥ 9` (`BackbiteLayersThree.lean`;
  `BackbiteAnySteps.lean` covers `n ≤ 33`). It would settle all three-line note clocks with any shift
  and `N ≥ 9`.

The reduction: if from every row with `m = |r ∩ E| > 0` backbites of `G` lead to a row with fewer edges of `E`, then,
repeating, they lead to a row without any. That is a row of `H`, and all rows of `H` are linked by backbites of `H`,
which are backbites of `G`. So all rows of `G` are linked.

The rule first tried: from a row `r` with `m = |r ∩ E| > 0`, perform only backbites that add edges of `H = G \ E`
(never adding an edge of `E`, with no level bound). Stop as soon as a move either cuts an edge of `E` (leaving `m − 1`
edges of `E`) or closes a cycle using an edge of `H` (reopening around its own edges at any edge of `r ∩ E` leaves `m
− 1` edges of `E`). The count `m` never rises, not even temporarily. Both closing-and-reopening and moving both ends
are needed: on `d = 2`, forbidding close-and-reopen leaves 4-state `H`-closed cycles around boxes of `C_N □ K_2` (33
found in random checks), and fixing one end stalls on `d = 2, N = 10, s = 3` (all 3 found stalls had `m = 1` and cut
the edge in 2–3 moves once the other end moved).

**Where it stops.** On these two rows no reachable move cuts an edge of `E` or closes the row. Here the even notes are
the first line, and `E` is the set of steps b from an odd note up to an even one.

- 44 notes, steps 2 and 7, `m = 4`, 256 rows reached: 43 41 4 2 9 11 13 6 8 10 12 5 7 0 42 40 3 1 38 36 34 32 39 37 35
  33 26 28 30 23 25 18 16 14 21 19 17 15 22 20 27 29 31 24.
- 48 notes, steps 2 and 5, `m = 6`, 576 rows reached: 32 34 29 27 25 23 18 20 22 17 12 14 16 21 19 24 26 31 33 28 30
  35 37 39 41 36 38 40 45 43 0 46 44 42 47 1 3 8 6 11 9 4 2 7 5 10 15 13.

`scripts/backbite_shift_elim.py examples` goes through all the rows reached. Each end is trapped on its own, in a
small region: 16 rows for each end, then 24 for each end. Traps at one end are common, so rows with both ends trapped
appear once the ring has room for two traps. By a search that traps one end and then the other, we found such rows on
46 notes (2 and 5), 60 (2 and 7, 2 and 11), 80 (2 and 9) and 120 (2 and 13), and none in the rings tried with 42 notes
or fewer, nor for the shift 3 on 20, 40, 52, 72 and 120 notes. The search takes rows at random, so it does not prove
that there are none there.

**One more edge allowed.** Let the number of edges of `E` rise to `m + 1` on the way, never more. This stops too: on
240 notes with steps 2 and 53 there is a row with `m = 28` from which 107 520 rows can be reached, none of them with
fewer edges of `E`, nor with as many and fewer other rungs, and none closes (`backbite_shift_elim.py long`). With `m +
2` allowed, 8 moves lead to a row with fewer. On smaller rings the form with `m + 1` had no exception: not on about 15
000 rows where the first rule stops, on 12 rings of 44 to 120 notes (7 moves or fewer), nor in a search for the
slowest rows, with over 70 million rows tried on rings of 16 to 80 notes. With one end kept fixed it already stops on
rings of 28 notes, on 40 to 760 rows. In the 240-note row the two ends form separate nested traps: one end reaches
616 rows (128 with `m = 28`, 488 with `m = 29`) touching 119 of the 240 notes, and the other reaches 596 rows (64 with
`m = 28`, 532 with `m = 29`) touching 107 notes. One-end traps are also reported on 3 lines
of 12 notes with shift 5, without extra edges: a single end trapped in 53 rows touching 29 of the 36 notes (no starting
row is given here, so this one cannot be replayed). **OPEN:** is there a number `b` such that `m + b` is always enough?
For `b = 2` we found no exception, not even with one end kept fixed.

**Counting the plain rungs too.** Let `m₁` be the number of edges of `E` in a row and `m₀` its number of other rungs.
Call a row **better** if it has fewer edges of `E`, or as many and fewer other rungs; also a closed row with at most
`m₁` edges of `E` and at least one, which can be opened there. If every row with `m₁ > 0` led to a better one, every
row would come to a row of `H`, since `(m₁, m₀)` goes down in the order that compares `m₁` first. This asks for less
at each round, and the row of 240 notes shows that one more edge of `E` on the way is not enough for it either.

**What one move can do** (paper proof). Let `x` be the end that moves, `w` the note it joins and `w⁻` the note before
`w` in the row read from `x`; the move adds `x w`, removes `w⁻ w`, and `w⁻` is the new end.

- `x w` is a rail: `w⁻ w` is the other rail at `w`, and no count changes; or a rung, and the row is better.
- `x w` is a rung of `H`: `w⁻ w` is a rail, and `m₀` goes up by 1; or an edge of `E`, and the row is better. It cannot be
  a rung of `H`, since `w` has only one.
- `x w` is an edge of `E`: `m₁` goes up by 1, and `m₀` stays or goes down by 1.

**Runs.** So let one end take the next rail in one direction again and again, with no more edges of `E` than at the
start. As long as the row is not better, each move takes the end two notes further along its line and changes no
count. The run stops only if the row closes, if it comes back to a row already met, or at a note whose next note in
the row is the next one of the line. In other words, from the end to that place the line is cut into pairs of notes.
Proof: at each move the note `w` has two edges in the row and not the rail to `x`; if one that is removed is not the
far rail, it is a rung. ∎ After an extra edge of `E` the same run may undo a zigzag, and `m₀` goes down by 1 at each
move. When an end takes the rung of `H` again and again, it makes a zigzag, and `m₀` goes up by 1 at each move.

**The ways are long, even when a run counts as one step.** Move by move, the slowest rows found with one more edge of
`E` need 5 moves on 32 notes, 6 on 48, 7 on 60, 8 on 80 and 11 on 120 (that row is in `backbite_shift_elim.py
examples`). With each run as one step, the most found is 6 on 80 notes, 7 on 120 and on 160, and 12 on 240, where a
row without any way was found next. Five counts that add the two kinds of rungs with weights (1 and 1, 2 and 1, 3 and
1, 3 and 2, 4 and 1) also need more moves on larger rings, 9 to 12 on 120 notes. These are searches for the slowest
rows, so the true numbers can be larger. A list of the situations around the two ends, for a fixed number of moves, is
therefore not expected to be complete: traps get larger as more is allowed.

Earlier checks of the first rule, on random rows and small rings, which did not meet such rows (no script is kept):

| Check | Rows tested | Failures | Max depth | Max states |
|---|---:|---:|---:|---:|
| Exhaustive `d = 2`, `N = 3, 4, 5` (`s = 1, 2`) | 780 | 0 | — | — |
| Random `d = 2`, `N = 6..30` (uniform) | 4 954 | 0 | — | 47 |
| Random `d = 2`, `N = 6..30` (mixed bias) | 2 499 | 0 | 8 | 262 |
| Random `d = 2`, `N = 12`, all shifts `s = 1..6` | 1 792 | 0 | 4 | 63 |
| Random `d = 2`, `m`-biased (`N = 10, 15, 20, 30`) | 1 600 | 0 | 6 | — |
| Random `d = 3` (`H = C_N □ P_3`), `N = 3..15` | 4 078 | 0 | 5 | 156 |
| Random `d = 4` (`H = C_N □ P_4`), `N = 4..8` | 1 332 | 0 | 4 | 80 |
| Random `d = 5` (`H = C_N □ P_5`), `N = 4, 5` | 550 | 0 | 4 | 138 |
| Pure-`E` zigzags `d = 2` (`N = 6, 10, 15, 20`) | 4 | 0 | 1 | 1 |
| `C_N □ K_2` + 1 arbitrary non-prism edge (`N = 6..16`) | 1 953 | 0 | 5 | 63 |
| Random 3-regular (`n = 10, 12, 14`) + 1 non-edge | 1 688 | 0 | — | — |

The number of moves is not bounded there either: by computation, the row made of two zigzags joined by one edge
outside the ladder needs `N / 2` moves on the closed ladder of `N` columns, for `N = 8, 12, …, 40`. Simulated
annealing pushing depth and component size on `d = 2` (`N = 6..40`) and `d = 3` (`N = 4..10`) also found no failure
(worst `depth = 7, states = 277` on `d = 2`; `depth = 4, states = 101` on `d = 3`). The three blocking rows above
clear in a few moves:

- `n = 20`, steps `2` and `3`: `m = 2`, wins in 3 moves (13 states).
- `n = 60`, steps `2` and `5`: `m = 5`, wins in 4 moves (40 states).
- `n = 24`, four lines (`ladder 8 3 4`): already has `m = 0`.

**Lexicographic tie-breaker on `d = 2`. It stops too.** From a stuck row as above, lower `m₀` as far as it goes with
these moves: `m₁` never falls and the row never closes, so the last row reached has no way on. The checks below did
not meet such a row. Write `m₁ = |r ∩ E|` and `m₀` for the number of vertical rungs of `H = C_N □ K_2`, and look for
`H`-backbites that either close a cycle in `H` or strictly lower `(m₁, m₀)` lexicographically. On the pure prism (`m₁
= 0`), at most 2 moves always suffice (`IsLadder.cases` in `BackbiteLadder.lean`; confirmed by random check on `N = 6,
8, 12, 20`). With `m₁ > 0`:

- Random `d = 2`, `N = 10..40` (3 985 rows): 3 864 win in 1 move (97.0%), 120 in 2, 1 in 3.
- Random `d = 2`, `N = 6..20`: 2 960 / 2 963 (99.90%) win in at most 2 moves; 2 967 / 2 968 (99.97%) in at most 3.
- Low-`m₁` check (`1 ≤ m₁ ≤ 5`, `N = 16, 20, 24`, `s = 5`, 3 412 rows) and SA hunts (`N = 10..40`): 0 failures, max 4
  moves.

The three 4-move rows found were `R/R → M₀/R → R/M₀ → R/M₀` (`N = 30, s = 5`, `(7, 16) → (7, 15)`) and `R/R → M₀/R →
R/R → R/M₁` with the last move at the opposite end (`N = 16, s = 5`, `(2, 4) → (1, 5)`; and `N = 24, s = 5`, `(3, 6) →
(2, 7)`). Where `IsLadder.cases` stops is the exact place where `M₁` edges break `IsLadder.around`: when every unused
rail `s − w` at an end cuts a rail `x − w`, the edge leaving `w` is either a vertical rung `M₀` (where the backward
walk can hit an `M₁` edge) or a shifted rung `M₁` (the new case). The rows above show that no bound on the number of
moves holds for all `N`.

## Computed, not proved

### The survey (`scripts/backbite.py`, `scripts/backbite_count.cpp`)

| Graph | Vertices | Neighbours | Paths | Groups under backbites |
|---|---|---|---|---|
| 12 notes, steps 3, 4 (square pads) | 12 | 4 | 4 128 | 1 |
| 12 notes, steps 3, 4, 7 (hexagonal pads) | 12 | 6 | 311 592 | 1 |
| 12 notes, steps 1, 2 | 12 | 4 | 3 240 | 1 |
| 24 triads of 12 notes (P, L, R) | 24 | 3 | 5 640 | 1 |
| triads of 7, 8, 9, 10, 15, 16, 17, 19 notes | 14 to 38 | 3 | 364 to 86 640 | 1 each |
| every two-step note graph, 5 to 14 notes (81 graphs) | | 3 or 4 | | 1 each |

Paths are counted once whatever the end they are read from. The script's checks: 2 520 paths on
the complete graph of 7 points; the moves listed by reversing a tail agree with the moves listed
from the definition.

One group under backbites in every case:

- every two-step note graph of 5 to 20 notes (248 graphs);
- every hexagonal-pad note graph (steps p, q and p + q, six different neighbours) of 7 to 13
  notes (35 graphs);
- every connected triad graph (any third and fifth) of the note clocks of 5 to 21 notes (585 graphs);
  on **24 notes**, the connected triad graphs fall into 11 kinds (the three steps of the chord
  round the note clock, up to multiplying the note clock by 5, 7, 11, ...), each with 48 triads and one
  group: between 13 872 paths (steps 1, 22, 1) and 1 916 928 (steps 1, 11, 12); the kind of
  third 9 and fifth 14 has 555 216. From the first path found, at most 29 to 35 moves;
- the graphs G_m of Wu and Peng for m = 1 to 9 (6 to 54 vertices, up to 1 390 608 paths); m = 20 is out of
  reach of enumeration;
- other graphs with the same symmetry at every vertex (`scripts/backbite.py`'s functions, a
  scratch run): the Petersen graph and the Coxeter graph, which have no Hamiltonian cycle (120
  and 8 400 paths), prisms, the cubes of dimension 3 and 4, grids on a torus up to 4 × 4, the
  Heawood, Möbius-Kantor, Desargues and dodecahedron graphs, the truncated tetrahedron and cube,
  the icosahedron, the cuboctahedron, the line graph of the Petersen graph, the Paley graph on 13
  points, two Cayley graphs of the permutations of 4 objects.

**Cycles as stations** (`--cycles`). Every path of the 24 triads is at most 4 backbites from one with joined
ends, and every path of the 12 notes on square pads at most 2. The Petersen and Coxeter graphs have no
Hamiltonian cycle and still one group.

### Two steps and three moves, on more notes (`scripts/backbite_steps.cpp`)

A *row* is a Hamiltonian path of the notes. The program keeps rows up to transposition, inversion and
reading backwards, about 4n times fewer, and checks that chains of backbites also give every transposition and
inversion. Pairs of steps are counted up to multiplying the note clock by a number coprime to n, the triples of
moves of the triads up to that and transposition.

| Graphs | Note clocks | Kinds | Linked | Largest |
|---|---|---|---|---|
| two steps, connected | 5 to 33 notes | 205 | all | 33 notes, steps 1 and 3: 3 621 122 rows up to symmetry |
| triads under three moves, connected | 5 to 31 notes | 136 | all | 30 notes: 394 368 paths up to symmetry |

- **On 24 notes**: 14 pairs of steps and 11 triples of moves, all linked, by enumeration and not by sampling.
- **What was already known**: the paper's Corollary 1.2 covers one pair for each n, steps 1 and 2 up to a multiplier (29 of
  the 205). The crossing property holds for 12 of the 205 pairs, none past 14
  notes, and for 2 of the 136 triples, on 5 and 7 notes. So the
  theorems on crossings, and those on degrees, say nothing for more notes: four neighbours are too few.
- **Closed rows are near.** From any row at most 8 backbites lead to one with joined ends when
  there are four neighbours (184 kinds). With three (one step is half the octave, 21 kinds) the number grows with n, to 14.
  These 21 kinds are now proved for all n (`BackbiteLadder.lean`, above), those of steps a and 3a, a and 4a, 2a and 3a, 3a and 4a too (`BackbiteOneThree.lean`, `BackbiteOneFour.lean`, `BackbiteTwoThree.lean`, `BackbiteThirdsAll.lean`), and so are 27 of the 136 kinds of triples,
  one for each n from 5 to 31.
- **No stuck half found** (`scripts/backbite_band.cpp`). The vertex-transitive counterexample above is made of two halves whose
  free end never leaves its half. The same was looked for on bands of consecutive notes: all paths of every band of
  the triads with moves 0, a, b (a at most 6, b at most 13) and up to 30 notes, and for two steps on bands of up to
  50 notes, with all paths where there are few enough and by random walks elsewhere. None, while the program finds those of the counterexample, of 26 paths, from 10 layers on. A band
  of another shape, or a longer one, is not excluded.
  - A follow-up check on **shifted triad bands** (`maj ∈ [0..L-1]`, `min ∈ [a..L-1+a]`, minimum internal
    degree 2) up to 48–64 vertices (`(0,1,2)`, `(0,1,3)`, `(0,1,4)`, `(0,1,5)`, `(0,2,3)`, `(0,2,5)`,
    `(0,2,7)`, `(0,3,4)`, `(0,3,5)`, `(0,3,7)`, `(0,4,7)`), `GP(*, k)` (`k = 2, 3, 4`, up to `L = 22..26`)
    and `Cay(D₄ × ℤ, {(s,0), (r,1), (r⁻¹,−1)})` (`L = 4..10`, 0 rooted paths) also found no closed half.
    For `rt = (a, 1)` on `(0,1,3)`, `(0,1,4)`, `(0,2,5)` at `L = 24..30`, every component avoids the low
    border and hits only 1 or 2 high-border vertices (`(0,2,5)`, `L = 30`, `rt = (2,1)`: 182 of 381
    components hit a single vertex in `{(27,0), (28,0), (29,0)}`).

### Thirds (3 and 4), and the other pairs of steps

**What is proved** (`scripts/backbite_cover.py`). Of the 184 pairs of steps with four neighbours on 5 to 33 notes, up to a multiplier, all have a proof: steps
1 and 2 (29, the paper), 1 and 3 (26), 1 and 4 (22), 2 and 3 (21), thirds (16 more), and 70 pairs one by one.

**Any two steps on at most 33 notes: proved** (`backbiteLinked_two_steps`, `Paths/BackbiteAnySteps.lean`). Whatever the two steps are, backbites link all rows.

- **One book for each pair** (`Paths/BackbiteRing.lean`, `Paths/BackbiteRings/`). This is what was done for thirds on 5 to 24 notes, for any two steps: a tree of cases read modulo n leads from any row to one with fewer
  jumps, or to the plain row, and two short lists of backbites link all plain rows. The search closed for every pair on at most 33 notes, with 167 to 47 808 cases each once made shorter; the kernel checks the books.
- **A few pairs stand for all** (`Paths/BackbiteKinds.lean`). Multiplying the notes by a unit modulo n, or turning a step round, changes nothing; and when the steps and n have a common divisor there is no row. With the
  families above and the half octave (`BackbiteLadder.lean`), 65 books are enough, and 29 short ones for steps 1 and 2.
- **What made the lists short.** The search asks first about notes near the end of the row. Near means few notes away for a small step like 1 and 5, but few *steps* away (of either kind) when both steps are far apart round the
  ring: for steps 5 and 7 on 24 notes the tree went from 97 413 cases to 440 (`NEAR=1` in `scripts/backbite_thirds.cpp`).
- **Finished lists made shorter** (`trim` in `scripts/backbite_thirds.cpp`). When every case is closed, those that were split by a question are tried again, now with nearly all the others to lead to, and small parts of the tree
  are searched again with a little chance in the choice of questions; a shorter part replaces the old one. The long lists came down to about a quarter: steps 3 and 5 on 32 notes from 193 239 cases to 47 808, all 65 lists
  together to about 389 000.
- **What it does not give.** The lists still grow with n, for steps 1 and 5 from 3 481 cases on 28 notes to 5 397 on 33, so this is not a way to all n.

**For every n at once: not found from a step of 5 on.** The method for thirds (below) was tried on other pairs. For steps 1 and 4 it closes (1 426 cases for the start, 314 for the sweep). For 1 and 6, 2 and 5, 4 and 5 the trees passed
75 000 cases, or came to a case without a question left, and stayed open. With two odd steps on an even number of notes the sweep cannot work as it is: the end near the block only reaches notes of its own colour,
odd or even, and the next note of the block may have the other. For the start, an induction on what is left of the row after a given note makes the tree for steps 1 and 3 close with 57 cases (computed, not in Lean).

Below, the steps of 3 are the *rails* and those of 4 the *jumps*; a *ring* is a ring of rails.

**Thirds: proved for every number of notes** (`backbiteLinked_three_four`, `Paths/BackbiteThirdsAll.lean`; the kernel checks the cases).

**On 44 notes or more** (`backbiteLinked_thirds_of_le`, `Paths/BackbiteThirdsLinked.lean`). The idea is to stop asking that every few backbites take a jump away.
A row may keep its jumps for a while, as long as it gets tidier in one place.

1. **The start.** A *block* is a run of consecutive notes in which every rail is in the row. From any row, backbites take a jump away or make a block of 12 notes with an end of the row near its top.
   Jumps cannot go down for ever, so a block always comes. (12 462 cases on paper, 2 332 entries in Lean, cut finer than this proof needs: see 25 to 43 notes below.)
2. **The sweep.** Backbites make the block longer, note by note, and an end of the row is again near its top. Jumps are not counted here. The rails taken away are only those just above the block, so the block may be
   as long as one likes: the same 6 128 cases serve for every n.
3. **The last notes.** When 21 notes or fewer are left free, the notes above them belong to the other end of the block, and their rails must stay. For each number of free notes, from 21 to 1, a few hundred more cases never touch them; most
   point back to the sweep.
4. **Nothing left free.** The row now has all its rails but the three that cross one place, the seam. If 3 does not divide n, the rails make one ring and the row has at most 2 jumps: `loopsLinked_two` finishes.
   If 3 divides n, there is one such row for each seam, up to its direction, and at most 5 backbites bring it to the next seam.

A case may be closed by another one, closed before, seen from another note or in the other direction (`Paths/BackbiteShare.lean`). This is what keeps the trees small: 43 000 operations in all. The trees come from
`scripts/backbite_thirds.cpp`; `scripts/backbite_thirds_cert.py` turns them into certificates.

**On 5 to 24 notes** (`backbiteLinked_thirds_of_le_24`, `Paths/BackbiteThirdsFew.lean`). Below 44 notes some cases of the start meet themselves round the ring, so each number of notes has its own tree
(`backbite_thirds ring n`), read modulo n: from any row to one with fewer jumps, or to the plain row, by rails from its first note, ring after ring. Two short lists of backbites then link all plain rows
(`Paths/BackbiteThirdsRing.lean`). 83 000 operations in all.

**On 25 to 43 notes** (`Paths/BackbiteThirdsWrap.lean`, `Paths/BackbiteThirdsFew25.lean` and the files after it). One tree for each number, as above, would take about a million operations.
But a case speaks only of a stretch of notes. It holds on n notes when its stretch, and those of the cases it needs, fit in the ring; each entry of the two books says from which n on (`least`). Only the
others are done again, modulo n, with the general tree as a guide (`backbite_thirds restart` and `resweep`), and they may refer to the general cases that hold. That leaves 3 cases on 43 notes and 819 on 25, 108 000 operations in all.

What was found on the way, before this proof:

- **Which rows never lose a jump** (`scripts/backbite_resist.cpp`). Every row was tried, for 11 pairs of steps, either step as the rail, on 18 to 26 notes (as far as each run went).
  Only the rows that have one jump fewer than there are rings: they have as few as a row can. For thirds the others need at most 4 backbites, up to 26 notes.
- **Rows that start with a jump: closed.** The tree of cases closes for every n large enough (3 as the rail, first step 4): 2 332 cases, 42 of them by induction, at most 5 backbites. Such
  a row loses a jump, or reaches one with no more jumps that starts with a rail. The second program accepts the tree.
  The same half closes for steps 1 and 5, 1 and 6, 1 and 7, 2 and 5, 2 and 7, with the smaller step as the rail; not for 3 and 5 (5 cases open at depth 40).
- **Rows that start with a rail: not closed by a tree that takes a jump away each time.** Open for steps 1 and 5. For thirds, with ten measures tried, at best 2 427 cases stay open at depth 20 and 5 791 at depth 26: going deeper does not close it.
- **Closed rows** (`scripts/backbite_cuts.cpp`). A row whose ends are a jump apart is a cycle, and can be cut at any jump. For thirds on 21 to 26 notes, only two cycles lose no jump by 5 backbites near any
  cut: one with 3 jumps on 21 notes, and one with 4 on 24, made of *squares*: rails s − 3 to s and s + 1 to s + 4 out, jumps s to s + 4 and s − 3 to s + 1 in. The turn-back of steps 2 and 3 is such a square. A square that can be undone and
  leave one cycle takes jumps away, and moving a square by one rail changes three edges: both steps are in Lean (`loopsLinked_two`, `BackbiteNear.lean`).
- **Why looking near one end is not enough** (`scripts/backbite_far_ends.cpp`). On 40 notes take the row 0, 4, 8, 5, 2, ..., 6, 3, 7, 10, ..., −6, −3, 1, −2, ..., 14, 11, with 4 jumps. Neither end alone,
  moved within 12 notes of where it is, takes a jump away in 6 backbites. The two together do it in two: from 0 to 3, which makes 6 the first note, then from 11 to 8, which takes out the jump from 4 to 8. A move at one end turns round
  the strand that passes the other end. In the rows tried on 40 to 62 notes (few jumps, a sample), at most 5 backbites that use both ends were enough.
- **A search near both ends** (`FAR=1` in `scripts/backbite_induction.cpp`). The last note is put far away, and the induction may use moves of either end. For steps 2 and 3 it closes for rows that start with a jump (2 324 cases, up to rows that start
  with a rail), against 106 cases for the search near one end; for rows that start with a rail 142 cases stay open at best. For thirds it did not end in 10 minutes.
  The two views multiply the cases. The proof above goes round this: it does not ask that a bounded number of backbites take a jump away.

### One end fixed, for every pair of steps (`scripts/backbite_one_end.cpp`)

A question that looks stronger, and that no case found so far answers with no: **hold the last note of a row and let only the first one make backbites.
Are all rows with that last note still linked?** The moving end keeps its colour, odd or even, when n is even and both steps are odd; then it can only stand on half of the notes.

| What | Range | Result |
|---|---|---|
| every pair of steps with four neighbours, all rows | 5 to 19 notes, 51 kinds | one group each; the end meets every note it can |
| the same, chosen pairs | 20 to 24 notes, 10 kinds, up to 208 240 rows | the same |
| random rows, a random walk of the end | 30 to 200 notes, 12 pairs of steps, and 7 graphs with steps up to 35; 20 100 rows | the end met every note it can, each time |

The kinds of 7 to 17 notes and eight of the chosen pairs were done by two programs that share no code; the 20 100 random rows are from one of them, and the other agrees on 600 rows of its own.

- **A strip instead of a ring.** Hold the end 0 and suppose the row begins 0, 1, 2, ..., i, by steps of 1. What is left is, once i ≥ k − 1, a strip of notes in a line with
  the steps 1 and k: n is gone, only the length of the strip counts. If the moving end can come to i + 1, one backbite makes i + 1 the next note.
- **k even** (2, 4, 6, 8): all rows of the strip that begin at its first note are one group in every strip tried with 2k + 1 further notes or more; with 2k further notes and k ≥ 4 there are several.
- **k odd** (3, 5, 7): the colours decide. With an odd number of further notes every group has a row that begins with a step of 1; with an even number some have none, because the end is
  never on the right colour. There the fixed end has to move too.
- **How far a proof is.** Not proved, for any k. An edge between two notes on which the end never stands is never made nor taken away. So if the end cannot stand on u, and u
  has two row neighbours v and w for good that both touch a note u', the end cannot stand on u' either: it would have to meet v before u and w before u. This carries the
  property from u to u' only in that case; the other cases are open. No bounded list of backbites is known to be enough: from random rows the end needs 1 to 9 backbites to come to u' in
  most cases, more in about 1 of 100.
- **An induction along the row does not work.** It would need: all rows of the strip with a given beginning stay linked by backbites that keep that beginning. For k = 2 this held in
  every strip tried; for k = 4 (17 and 21 further notes) and k = 6 (21) it fails for most beginnings (k = 4, 21 further notes, 14 of them left: 114 of 210 beginnings). Only the whole
  strip is linked, so the backbites have to undo the beginning on the way. Computed by one program.
- **What to expect.** For k large and n near k² the graph is a square grid on a torus. Whether backbites reach every path of such lattices is the question the paper starts from (p. 1), so a proof
  for all k at once would be a new result there, not an exercise.

**Closed rows and exchanges.** Two closed rows that differ by at most three steps are linked (`BackbiteNear.lean`). Such exchanges alone do not join all closed rows: of 20 graphs tried (10 to 24 notes) they fail on 5
(for instance steps 1 and 4 on 17 notes, two groups of 528). Exchanges of four steps join them in the four of these tried again; steps 1 and 4 on 20 notes was not.

### Every graph with four neighbours (`scripts/backbite_regular.cpp`, `scripts/backbite_two_doors.py`)

In a note graph with two steps every note has four neighbours. Is that alone what links the rows? **No**: it holds on
every graph up to 14 vertices, fails on one graph with 16 vertices, which has cut vertices, and on one with 22 vertices
that no single vertex disconnects.

**Words.** The *connectivity* of a graph is the least number of vertices whose removal disconnects it (counted here up
to 4); a *cut vertex* is one whose removal does. A set of edges whose removal disconnects the graph is an *edge cut*.
The graphs are all the connected graphs with four neighbours at every vertex, one of each shape, from nauty's `geng`
(B. D. McKay and A. Piperno, "Practical graph isomorphism, II", J. Symbolic Comput. 60 (2014) 94–112).

| Vertices | Graphs | Rows not all linked | With one end held, not all linked |
|---|---|---|---|
| 5 to 10 | 69 | none | none |
| 11 | 265 | none | 1, the one with a cut vertex |
| 12 | 1 544 | none | 2, the two with a cut vertex |
| 13 | 10 778 | none | 12: the 10 with a cut vertex, and 2 of the 109 of connectivity 2 |
| 14 | 88 168 | none | not run |
| 15, connectivity 1 or 2 only | 3 458 of 805 491 | none | not run |
| 16, connectivity 1 or 2 only | 22 414 of 8 037 418 | 1, with two cut vertices (8 groups of 1 296 rows) | not run |

So up to 14 vertices every such graph has its rows linked, cut vertex or not; among those that one or two vertices
disconnect, the first whose rows are not all linked has 16 vertices: three pieces in a chain, joined through two cut
vertices, and the part of a row in the middle piece (4 vertices, 8 ways) never changes. With one end held (the stronger
question of the section above) no graph of connectivity 3 or 4 fails up to 13 vertices.

**A graph with no cut vertex whose rows are not all linked (22 vertices).** One *side* has 11 vertices: a complete
graph on 5 vertices less the edge between a and b, a complete graph on 4 vertices x, y, z, w, and two *door* vertices:
p, joined to a, x and y, and q, joined to b, z and w. Two copies of the side are joined by the *door edges* p p′ and
q q′. Every vertex has four neighbours and the connectivity is 2. Its 93 312 rows are two groups of 46 656: the rows
through p p′ and the rows through q q′. The reason is short:

1. A side has no path through all its vertices from p to q: the five vertices hang on the rest by the edges a p and
   b q only, so such a path would be p, a, …, b, q and miss the four; and the four hang on the rest through p and q only.
2. So no row uses both door edges (between them it would go through all of one side, from its p to its q), and every
   row uses one.
3. A backbite adds an edge and removes an edge that has a vertex in common with it. The door edges have none, and are
   never both in a row: no backbite exchanges one for the other.

The same three lines hold for any graph with an edge cut of two edges with no common vertex that no row uses together.
The graph was found by looking for a **trap**: a graph H with four neighbours less one edge u v, and a group of its
rows from u, under backbites of the other end, in which that end never comes to v. Two such pieces glued by u u′ and
v v′ give a graph whose rows through u u′ stay through it. The smallest H with a trap have 11 vertices (42 choices
of H and u v, in two graphs; one of the two has no cut vertex, and gives the graph above).

**What it leaves.** The example has an edge cut of two edges. A note graph with two steps and four neighbours has
none: by its symmetry, at least four edges must be removed to disconnect it. No graph was found whose rows are not all
linked and that needs four edges to be disconnected:

- traps with a door of four edges (H less a vertex z, rows from a neighbour of z, the moving end never at a neighbour of
  z) exist from 11 vertices on, but in every one found H has a cut vertex (all graphs to 14 vertices; 1 954 choices of z
  and the neighbour on 14 vertices);
- for comparison, with **three** neighbours the rows fail to be linked much sooner, and connectivity does not prevent
  it: first on 12 vertices with a cut vertex (1 graph of 85), on 16 with connectivity 2 (3 of 1 046), on 18 with
  connectivity 3 (3 of 30 468). In these three the small groups have 64 rows: each end has 8 places of its own, and the
  two never meet, as in the vertex-transitive example of "A vertex-transitive graph whose paths are not all linked";
- adding a fourth neighbour to these six graphs (a perfect matching of the edges they lack; 300 choices for each on 16
  vertices, 150 on 18, taken at random) always gives linked rows: 1 350 graphs.

One reason to expect a difference between three and four neighbours: with one end held, a row has as many backbites as
its moving end has neighbours, less one. With three neighbours that is two, so the rows with a given held end form
rings and lines, and a ring can be short. With four it is three. This is a reason to look, not an argument: the traps
above are closed sets of rows with three backbites each.

Computed by one program; the 22-vertex graph by two that share no code (`scripts/backbite_two_doors.py` uses
`scripts/backbite.py`). Not proved, except the three lines above.

### The two stronger statements, to 10 vertices (`scripts/backbite_strong.cpp`)

Every connected graph of each size, from nauty's `geng` (for 10 vertices, the 2-connected ones with degrees
at least 2, which loses no graph with either hypothesis: both give a Hamiltonian cycle).

| vertices | graphs with a Hamiltonian path | Dirac | Ore | complete closure | crossing | not linked, among the last two |
|---|---|---|---|---|---|---|
| 5 | 18 | 3 | 5 | 7 | 7 | 0 |
| 6 | 91 | 19 | 21 | 45 | 32 | 0 |
| 7 | 734 | 29 | 68 | 352 | 113 | 0 |
| 8 | 10 030 | 424 | 503 | 5 540 | 730 | 0 |
| 9 | 248 427 | 1 165 | 4 942 | 157 016 | 6 274 | 0 |
| 10 | 9 707 466 (of 9 743 542 read) | 108 376 | 128 361 | 8 298 805 | 145 343 | 0 |

No counterexample to either statement. The crossing counts to 9 vertices agree with those of the outside
repository. Neither hypothesis gives the other.

### Past 10 vertices

Chosen graphs, no counterexample:

- **Regular graphs of degree under n/2**, 11 to 14 vertices: 3 936 440 graphs, 25 of them with the crossing
  property.
- **Symmetric graphs of degree under n/2** (`scripts/backbite_strong_samples.py symmetric`): note graphs on
  11 to 15 notes and Cayley graphs of the dihedral groups of order 12 and 14: 492 graphs, 107 with the
  crossing property.
- **Random graphs with as few edges as a hypothesis allows** (`backbite_strong_samples.py closure`,
  `scripts/backbite_crossing_minimal.cpp`): 95 500 samples on 11 to 16 vertices for the closure, 2 314 on 11
  to 13 for the crossing.
- **A cycle with chords** (`scripts/backbite_chords.cpp`): every one with 4 chords to 16 vertices, 5 to 16, 6
  to 14, 7 to 10, 8 to 9. The largest runs read 8 051 001 graphs (16 vertices, 5 chords; 141 740 with the
  crossing property) and 26 951 912 (14 vertices, 6 chords; 75 739).
- **Chords with long gaps** (`scripts/backbite_gaps.cpp`): to 25 vertices, 3 to 7 chords, the gaps between
  chord ends taken from short lists; 46 402 776 graphs in the largest run.

### The music graphs and the two statements (`scripts/backbite_crossing.py`)

On the hexagonal pads every path has a crossing. On the 12 notes by thirds, 744 of the 4 128 paths have none,
and 2 760 of the 5 640 on the 24 triads; their degrees are too small for the closure to add an edge. So
Theorems A and B follow from neither statement. Musically: on the hexagonal pads, any row of the 12 notes is
at most one backbite away from a row that closes into a loop; on the square pads and among the chords, some
are further.

### The closure step (`scripts/backbite_closure_step.cpp`)

A proof of the closure statement could go from the complete graph down, one edge at a time. The step: u and v
are not adjacent in G, their degrees add up to at least n, and backbites link all paths of G + uv; are those
of G linked? Every graph on the way is Hamiltonian (Bondy and Chvátal, (2.1), p. 112), so the step is only
needed for Hamiltonian G.

| vertices | graphs tried | paths not linked | of these Hamiltonian | pairs u, v tried | step fails |
|---|---|---|---|---|---|
| 7 | 853 connected | 43 | 0 | 24 | 2 |
| 8 | 11,117 connected | 630 | 0 | 490 | 16 |
| 9 | 261,080 connected | 12,269 | 0 | 11,367 | 272 |
| 10 | 9,743,542 two-connected | 12,203 | 267 | 211 | 0 |

(To 9 vertices, every graph whose paths are not linked; at 10, only the Hamiltonian ones.)

- Without a Hamiltonian cycle the step fails, first on 7 vertices (graph6 `F?zew` and `F?zmw`, u = 2, v = 6).
  None of the 290 failing graphs is Hamiltonian or has the crossing property.
- Every Hamiltonian graph to 9 vertices has all its paths linked. The first that fail are 267 graphs on 10
  vertices, and the step holds on them.
- Those 267 are of one kind. Two vertices a and a' of degree 2 share a neighbour h, and the path reads
  a, ..., a', h, .... The only backbite at a makes a' the end, and the only one at a' goes back. With such a
  *pocket* at both ends, a path reaches three others and no more. In a graph with a Hamiltonian cycle a
  pocket has at least two vertices between a and a', so two pockets need ten vertices.

### One rule for the crossings (`scripts/backbite_turn.cpp`)

P has J joints, and J − 1 joints are taken to be never too many. To *turn* the ring at an end of P is one
backbite along D.

- **Few orders need a crossing.** With blocks of 3 vertices or more, the edges of P and D are not enough for 12
  orders of 384 with 4 joints, 4 of 3 840 with 5, 8 of 46 080 with 6, 96 of 645 120 with 7 and 380 of
  10 321 920 with 8.
- **The rule.** Ask for the crossing of P. If nothing is won, turn one end ring, or both, and ask for the
  crossing of the new path. From 5 to 8 joints this always gives fewer joints or a longer common stretch.
  With 4 joints, 8 cases of 5 568 need another second path.

| joints | lengths | crossings of P | resist | one ring turned | two | left |
|---|---|---|---|---|---|---|
| 5 | all | 3 712 | 4 | 4 | 0 | 0 |
| 6 | all | 6 944 | 26 | 20 | 6 | 0 |
| 7 | all | 260 544 | 426 | 394 | 32 | 0 |
| 8 | 3 or more | 93 100 | 222 | 178 | 44 | 0 |

- So **7 joints are never too many either, by computation**, and 8 for blocks of 3 vertices or more.
- A cut at a joint never resists. The smallest case that resists has 5 joints and 21 vertices: with the blocks
  numbered 0 to 5 along P, D reads +0 −2 +5 +4 +3 +1 (−: against the direction of P), and the cut is inside
  block 2, the longest stretch. A second program that shares no code confirms this one.
- From 6 joints on, the cases that resist come in families that go on with J, for example D reading
  +0 +J ... +2 +1 with the cut in the first or the last block.

### Which graphs have a hub (`scripts/backbite_hub.cpp`)

The program asks a little more than the theorem: some backbites that never cut T, then a crossing that leaves
T whole, for every longest stretch T. All graphs with the crossing property:

| vertices | Ore's condition | graphs | two crossings on every path | a hub, no move first | a hub, one move | a hub, any number of moves |
|---|---|---|---|---|---|---|
| 9 | holds | 4 942 | 1 450 | 4 867 | 4 942 | 4 942 |
| 9 | fails | 1 332 | 5 | 1 299 | 1 332 | 1 332 |
| 10 | holds | 128 361 | 22 397 | not run | 128 361 | 128 361 |
| 10 | fails | 16 982 | 46 | 2 186 | 16 959 | 16 980 |

- The hypothesis covers graphs that Ore's condition does not, and to 10 vertices every graph with Ore's
  condition. That Ore's condition implies it for every size is not proved.
- **Two graphs on 10 vertices have the crossing property and no hub, as the program reads it**: graph6
  `IoCWw|~^w` and `IoCWw|~^o`. Five vertices all joined to each other, two more (8 and 9) joined to these
  five, and a path 1, 0, 2 whose ends 1 and 2 are joined to 8 and 9; in the first graph 8 and 9 are also
  joined. Degrees 2, 3, 3, 6 (five times), 8, 8, or 7, 7 in the second; 27 and 26 edges; 240 Hamiltonian
  cycles each; 5 280 and 4 800 Hamiltonian paths, one group.
- For each of the 240 cycles, 24 pairs of a path and a longest stretch T resist, such as the path
  0 1 9 2 8 4 6 3 5 7 with T = 9 2 for the cycle 0 1 8 3 4 5 6 7 9 2. The path has a single crossing, and it
  cuts T. In every case three backbites, on the way of which T is cut and put back, lead to a path that
  contains T and has a crossing elsewhere. The theorem allows that, so both graphs satisfy its
  hypothesis; the program does not look for it.
- On the hexagonal pads (14 306 Hamiltonian cycles) no cycle is a hub without a move first, 14 258 are with one
  move, all with two.
- For large graphs we expect the program's hypothesis to fail often: if T is long, both ends of a path can have
  all their neighbours in T. Not tested.

### The full graphs (`scripts/backbite_chain.cpp`)

Graphs with the crossing property on which Ore's condition fails. *Reached*: edges can be added one at a time,
keeping the crossing property, until Ore's condition holds; `BackbiteOre.lean` then links all paths.

| vertices | graphs | reached | full |
|---|---|---|---|
| 8 | 227 | 177 | 12 |
| 9 | 1 332 | 1 160 | 27 |
| 10 | 16 982 | 16 347 | 46 |

(The complete graph is not counted as full. A second program that shares no code, and searches
over sets of vertices and not over paths, finds the same 12, 27 and 46.)

- So on 10 vertices the crossing statement, for 145 343 graphs, comes down to 46.
- **In standard words**: the edge-maximal graphs with the crossing property. "Full" is our own word: no usual
  name was found, nor the notion in Mathlib, Tau Ceti or PaperLib. The same idea for another property: the graphs
  that are not Hamiltonian and become so with any edge more (L. Clark and R. Entringer, "Smallest maximally
  nonhamiltonian graphs", Period. Math. Hungar. 14 (1983), p. 57).
- **What they look like.** Many are made of three vertices joined in a triangle and three beads, each bead
  joined to its own two of the three; a bead is often a few vertices all joined to each other, or a path. This is so
  for 5 of the 12, 11 of the 27 and 17 of the 46. More generally, in 10 of 12, 22 of 27 and 39 of 46 one can
  take away k ≥ 3 vertices and leave exactly k pieces: every Hamiltonian cycle then goes in turn through the
  k vertices and the k pieces. (A Hamiltonian graph never leaves more than k pieces: V. Chvátal, "Tough
  graphs and Hamiltonian circuits", Discrete Math. 5 (1973), toughness p. 216 and Proposition 2.1, p. 219. So the
  toughness of these graphs is exactly 1, and the k vertices are a set that attains it. In Lean: `SimpleGraph.IsTough` and
  `IsHamiltonian.isTough_one` in PaperLib, AI-written and agent-reviewed, and
  `IsHamiltonian.card_connectedComponent_induce_compl_le` in Tau Ceti.)
- **The others** (2, 5 and 7) have no such place with k ≥ 3:

| graph6 | what it is |
|---|---|
| `G@UeF{`, `H?LTEB~`, `I?CidB?~w` | the wheel: a cycle and a vertex joined to all of it |
| `HBYKnB~`, `H_Ku^f~`, `I]?GX~N~w` | a full graph with one vertex fewer (`GBYKn?`, `G_Ku^c`, `H]?GX~N`), and a vertex joined to all of it |
| `GKL\][`, `IKKy\|^Nrw` | 4 (or 6) vertices all joined to each other, and two pairs of joined vertices outside, each of the four joined to half of them |
| `HKCiSNo` | 9 vertices, 14 edges: one vertex with four neighbours, the others with three |
| `HK_^J\|~` | 9 vertices, 22 edges: with its two pairs of twins merged, 7 vertices |
| `I@U^FB\`Fw` | a triangle, each corner joined to one of three separate vertices; three more vertices, two of them twins, joined to these three and to a tenth vertex, itself joined to the triangle |
| `I@rEN_~Nw` | 10 vertices, 25 edges: with its three pairs of twins merged, 7 vertices |
| `IKa@x\|^Vw` | a vertex joined to three separate vertices, which are joined to four others all joined to each other; two more joined vertices, each joined to its own two of the four |
| `IoCZC\|~^w` | 10 vertices, 27 edges: with its three twins and its two twins merged, 7 vertices |

- **Beads can have any size: twins** (`BackbiteTwins.lean`). Two vertices are twins when they are joined and have
  the same other neighbours. On a graph with the crossing property, if the paths are linked without one of two
  twins, they are linked with it (`CrossingProperty.backbiteLinked_of_twins`). So if H has at most 8 vertices,
  and every word in its vertices spelled by a path has a crossing (a finite check), backbites link all
  Hamiltonian paths of every graph got from H by replacing chosen vertices by groups of twins of any sizes
  (`IsBlowUp.backbiteLinked_of_card_le_eight`). Proved this way: **the triangle with three beads, of any
  sizes** (`backbiteLinked_ringThree`), and the same with four and four (`backbiteLinked_ringFour`).
- **More families of any size** (`BackbitePatterns.lean`, `BackbiteFamilies.lean`). A finite check on a small graph,
  proved correct in Lean, gives all the graphs got from it by replacing chosen vertices by groups of twins of any
  sizes. It has two parts: every word spelled by a path has a crossing; and the Hamiltonian cycles of
  the small graph lie within seven edges of a few of them, themselves in a chain with steps of at most seven. The small
  graph may have more than 8 vertices. Up to isomorphism the full graphs give seven such patterns with at most 8
  vertices: the rings of three and of four beads, and five others. With **the ring of five beads**
  (`backbiteLinked_ringFive`) they make eight families.
- **How many full graphs are reached in Lean** (which graph belongs to which family is found by
  `scripts/backbite_patterns.py`, not proved):

  | vertices | full | in one of the eight families | or a wheel | pass the check |
  |---|---|---|---|---|
  | 8 | 12 | 7 | 8 | 12 |
  | 9 | 27 | 10 | 11 | 27 |
  | 10 | 46 | 15 | 16 | 46 |

  The last column: the kernel ran the check on each graph, or on the graph with its twins merged, and accepted all
  85. For the graphs outside the families only the general theorem is kept in the library, not these runs, which take about
  ten minutes and settle one graph or one more family each. Reducing the 145 343 graphs on 10 vertices to these 46 is
  still a computation, so the crossing statement on 9 and 10 vertices is computed, not proved.
- **A centre** (`BackbiteCone.lean`), a vertex a joined to all the others. The Hamiltonian cycles are the
  Hamiltonian paths of the rest, closed through a, and a backbite of such a path is one of the cycle opened next to
  a. So if G has the crossing property and all paths are linked without a, they are linked in G. In particular
  **wheels of any size**. The crossing property has to be asked of G: when the graph without a has it, G
  has it for 648 of 730 graphs on 8 vertices and 6 060 of 6 274 on 9 (computed).
- **The reverse**: if G has the crossing property and its rest without a has a Hamiltonian path, are the paths of the
  rest linked? No counterexample when the rest has 8 vertices (1 286 graphs, 638 of them without the crossing
  property) or 9 (19 039 graphs, 12 979 without); computed, one program. Not proved.
- In 7 of the 12, 18 of the 27 and 31 of the 46, some vertex can be replaced by any number of twins with
  the crossing property kept (computed, one program). The crossing property does not always pass from a graph to
  the graph without a twin, nor back: twins do not reduce the crossing statement to graphs without twins.
- **Rings of any number of beads, by hand** (below). Among the 46: three with 4 beads and one with 5.
- **Adding an edge to a full graph.** An edge can always be added so that every path has a shadow and all paths
  stay linked, but the crossing property is lost, and with it the theorem for the next edge down.
- Before the shadows were taken from crossings, adding by degrees or by turning one stretch left 62, 199 and
  693 graphs. On all of these but 13 of the 693, whichever edge is added, all paths are
  linked in the larger graph; on the 13, all edges but one will do.
- Adding an edge can lose the crossing property even when the two degrees add up to n: on 10 vertices, for
  54 594 of the 229 624 pairs, in 15 326 graphs.
- The two graphs without a hub are reached. So on 10 vertices every graph with the crossing property has a hub or
  is reached.

### Rings of k beads, by hand

Take k ≥ 3 vertices h₁, ..., h_k, all joined to each other, the *hubs*, and k *beads* B₁, ..., B_k: B_i is a group
of vertices, of any size, all joined to each other and to h_i and h_{i+1} (h_{k+1} = h₁). *Backbites link
all Hamiltonian paths.* For k = 3, 4 and 5 this is proved in Lean; for all k the argument is on paper only.

1. **Every Hamiltonian path has a crossing.** Let s and t be its ends. Between two hubs the path stays in one
   bead, so it has k or k + 1 stretches in beads, never two in a row.
   - *k + 1 stretches.* Hubs and stretches alternate. Each inner stretch takes the bead between its two hubs, so the
     hubs come in the order of the ring, say h₁, ..., h_k, and B_k is left for the ends. If s and t are both in B_k,
     they are joined. If only s is, t is in B_{k−1} (it is next to h_k). Then s is joined to h_k and t to
     the vertex before h_k, which is in B_{k−1} too: a crossing. The case of t is the same.
   - *k stretches, a hub at one end.* The hubs come in the order of the ring again, the other end is in the bead
     left, and that bead is joined to the first hub: the ends are joined.
   - *k stretches, two hubs g, g' in a row.* The hubs before and after form two arcs of the ring. The ends s and t
     are in the two beads left, which lie between the arcs. The bead of s touches the first hub of the path, so
     its other hub is an end of the second arc; the bead of t touches the last hub, so its other hub is an
     end of the first. When both arcs have two hubs or more, s is thus joined to g' and t to g; when an arc
     has only one hub, both beads touch it, and the same holds. That is a crossing at g, g'.
2. **With beads of one vertex** there are 2k vertices, and each bead has two neighbours. A Hamiltonian cycle uses
   all 2k edges at the beads, so there is only one. Each path is one backbite from a path that closes into it, by
   1, and those are all linked.
3. **With larger beads**, take away one of two twins at a time (`CrossingProperty.backbiteLinked_of_twins`): by
   1, every graph on the way has the crossing property.

## Tried, and where it stopped

The programs of these attempts, and the two Lean reductions that nothing uses any more, are in the
repository's history (commit `eca7a25`).

- **Making one common stretch grow.** If a longest common stretch A of P and D can always be made longer while D
  stays fixed, the crossing statement follows. Only a crossing inside A can block. Cut in cases for every
  size of graph, 823 of 880 were closed by computer and 57 stayed open; random examples to 30 vertices never
  failed. One named path that contains A is not always enough (an example on 19 vertices).
- **Moving both paths.** Take two unlinked paths with a longest common stretch: every crossing on either side
  cuts it. 815 of 1 444 cases closed.
- **A walk that keeps only the path and D after each crossing.** It always ended on the sizes run (to 24
  vertices), but no quantity that decreases was found: the number of joints and the sum of the squares of the
  lengths both fail.
- **Taking one block out of an order** and lifting the solution of the smaller order. It fails for 16 orders
  with 5 joints, 16 with 6, 2 with 7, none with 8 and 16 with 9, and the failures look like an endless family.
- **The rank of sorting by reversals.** R. Brijder, "Sorting by reversals and the theory of 4-regular graphs",
  [arXiv:1701.07463v1](https://arxiv.org/abs/1701.07463) (2017), attaches to a signed permutation a graph whose
  rank over the field of two elements is 0 exactly at the identity (Lemma 8, p. 12), falls by one with a move
  at a looped vertex (Lemma 11, p. 13), and can be brought to 0 by such moves exactly when every component
  without a loop is a single vertex (Theorem 15, p. 14). A reversal needs two new edges; D gives one, and the
  crossing, which we do not choose, the other. So the rank need not fall, and it did no better than the
  number of joints.
- **Crossings on the paths linked to P only.** Not enough to exchange two steps: P = 0, 1, ..., 11 with the edges
  0-6, 1-9, 2-8, 2-10, 3-9, 5-11 has a crossing on every path linked to P, and P with the block 3..8 turned
  round is not linked to it. The hypothesis has to be on all Hamiltonian paths. On the 12-cycle with the
  chords 0-5, 0-7, 1-6, 3-9, 6-11, the 72 paths linked to the cycle all have a crossing, and two groups of 4
  paths, which reach no Hamiltonian cycle, stay apart.
- **Ore's condition as a step.** The outside proof uses the count of crossings for any order of the vertices,
  whether or not neighbours in that order are joined. Asked for all orders and all pairs of non-neighbours,
  that is Ore's condition again (our argument, on paper). With crossings of Hamiltonian paths only, its cases
  can be replaced by ours (`BackbiteOre.lean`); what is lost is the crossing property of the larger graph.

- **One step a third of the octave: ways left aside.** A longest climb, which settles the pairs of `BackbitePairs.lean`, leaves a case open
  with three notes in a layer: the turn at the end of the climb does not decide enough of the row. One list of cases for the whole ring of the last
  layers needs more than 12 000 questions; starting near a block needs a tenth of that. Folding the block one layer at a time works
  too, but asks for an induction where folding it at once needs none.

## Open

1. **The crossing statement.** One way: what is left is one step: with the crossing property, a path with J ≥ 7 joints is
   linked to one with fewer. By hand, a crossing that cuts P at a joint always wins. Two things are missing for
   every J: a reason why so few orders need a crossing (jumps of a fixed number of steps are not enough), and an
   argument for the turned ring when both crossings cut the longest stretch. Another way: only the
   full graphs are left (46 on 10 vertices). Every one of them passes the check above, so what is missing is a
   description of the full graphs of every size, or a reason why their Hamiltonian cycles stay close to a few.
2. **The closure statement.** The step above for Hamiltonian graphs, tested on 267 graphs only; proved when the
   smaller graph has the crossing property.
3. **Symmetric graphs of small degree.** Are all Hamiltonian paths linked for every connected two-step note graph
   (a circulant), and for every connected triad graph (a cubic Cayley graph of a dihedral group by three
   reflections)? Computed for every pair of steps to 33 notes and every triple of moves to 31; proved
   for any two steps to 33 notes (`BackbiteAnySteps.lean`), and
   for all n when one step is half the octave (`BackbiteLadder.lean`) or the two add up to it (`BackbitePairs.lean`), or when one step is a third of the octave (`BackbiteThirdOfOctave.lean`); the paper has steps a and 2a (Corollary 1.2).
   Proved for the triads when the three moves are equally spaced (`BackbiteLadderTriads.lean`). Proved
   for all n for steps a and 3a, a and 4a, 2a and 3a (`BackbiteOneThree.lean`, `BackbiteOneFour.lean`,
   `BackbiteTwoThree.lean`), a coprime to n, and for a few pairs on 12 to 18 notes (`BackbiteFew.lean`). Proved for thirds, steps
   3a and 4a, a coprime to n, for all n (`BackbiteThirdsAll.lean`; "Thirds" above). For the
   other pairs: "One end fixed" above, and the reduction to two statements in "Two steps: paper proofs towards all rows": every row is linked
   to a closed row, and every closed row above the least number of rungs is linked to a closed row with fewer (on
   paper, to an open row with two rungs fewer). For two odd steps on an even number of notes all rows are linked
   (`BackbiteTwoOdd.lean`), and more generally when both steps change a colour (`BackbiteOddSteps.lean`). For `n = 4k`,
   steps `2` and `b` odd, a tile-and-cycle decomposition links all `T`-settled closed rows on paper ("Tiles and a cycle,
   for steps 2 and an odd step on `4k` notes"); reaching a `T`-settled closed row from an arbitrary row remains open,
   as do the other non-bipartite pairs. No plan yet for the other triples of moves.
4. **For the site**: a corrected Lean statement of the conjecture, by GitHub issue, on the maintainer's go-ahead
   only.

## What others have done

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
  open: see "Two stronger statements" above.
- **An asymptotic form** (minimum degree at least (1/2 + γ)n, n large): E. Çam,
  [`the-arma-of-owl/kazazi-backbite-asymptotic`](https://github.com/the-arma-of-owl/kazazi-backbite-asymptotic),
  public since 26 November 2026, said formalised in Lean; also A. Garib (27 November, named
  there). The same page reports an **exhaustive check of Conjecture 7.8 up to 12
  vertices**, among them all 495 369 040 graphs on 12 vertices with minimum degree 6. Our
  hexagonal-pad note graph is one of those graphs, so that check (not ours, not verified)
  agrees with our count and with Theorem C.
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

- Among the sources of the move: M. L. Mansfield, "Monte Carlo studies of polymer chain dimensions in the melt",
  J. Chem. Phys. 77 (1982) 1554-1559, [doi](https://doi.org/10.1063/1.443937), p. 1555 and Fig. 1(c), names the
  backbite. In graph theory it is in L. Pósa, "Hamiltonian circuits in random graphs", Discrete Math. 14 (1976)
  359-364, p. 360, there called an allowable transformation, on a path of maximum length with one end fixed
  (Lemma 1, p. 360, is on the other ends reached); it is now known as a Pósa rotation (M. Krivelevich, "Long
  paths and Hamiltonicity in random graphs", [arXiv:1507.00205v1](https://arxiv.org/abs/1507.00205), p. 7).
  R. Oberdorf, A. Ferguson, J. L.
  Jacobsen and J. Kondev, Phys. Rev. E 74 (2006) 051801
  ([arXiv:cond-mat/0508094](https://arxiv.org/abs/cond-mat/0508094)), know no general proof that backbites reach
  every walk, and check open square grids from 3 × 3 to 6 × 6 (p. 5).
- Kazazi's thesis (arXiv:2601.06749): on the ladder m × 2 backbites link all Hamiltonian paths (Proposition 5.5,
  p. 134); on a polyomino of two offset 4 × 4 squares they do not (Example 6.9 and Fig. 6.3, pp. 195-196).
- Kleer, Patel and Stroh: with minimum degree at least n/2 + 7, exchanges of at most 10 edges link all
  Hamiltonian cycles (Theorem 3.1, p. 7). Bousquet and others: deciding whether two spanning trees of maximum
  degree d ≥ 3 are linked by edge exchanges is PSPACE-complete (Theorem 2, p. 4); d = 2 is left open (p. 29).
- Wu and Peng also study the repair of stuck paths in other cubic graphs,
  [doi:10.5281/zenodo.24621957](https://doi.org/10.5281/zenodo.24621957) (Theorem 2, p. 2).
- For symmetric graphs of small degree nothing else was found (web, zbMATH Open, OpenAlex). "Not found" is not
  "new".

So the degree conjecture is closed, by the outside proof as reported and by the one here, which Lean checks;
neither is refereed. What is ours alone is the symmetric side and the crossing statement for few joints.

## In the community's Lean libraries

- **The move exists, the question does not.** PaperLib (AI-written and agent-reviewed) has Pósa's rotation on
  lists, `SimpleGraph.posaRotateList` (`PaperLib/Combinatorics/SimpleGraph/PosaRotation/Basic.lean`); our backbite
  is that rotation read from the other end. No file found there, in Mathlib or in Tau Ceti says which paths
  are linked by rotations.
- **Used here**: Mathlib's `SimpleGraph`, `Walk.IsHamiltonian`, `circulantGraph`, Cayley graphs and
  `List.splitBy`; PaperLib's lemmas on path lists, left translations and generation of Cayley graphs
  (`CayleyHamiltonian.lean`), and the Hamiltonian cycles of circulants
  (`NoteGraphs.circulantGraph_isHamiltonian`).
- **Near it, not used**: PaperLib's equivalence between connected 2-regular graphs and cycle graphs
  (`GallaiTree.lean`), `CayleyHamiltonConnected.lean` and `AlspachCycle/CirculantHamiltonian.lean`.

## For Hearsight

- **Figure**: the 24 triads on the Tonnetz with a progression drawn through all of them; tap the last chord's
  neighbour to backbite and hear the ending reversed. The same on the pads for a row of 12 notes. Not started;
  to be heard before anything is said about how it sounds.
- **24 notes**: the question is the same on any note clock; first counts in the survey above.

## Not verified

- The site's Lean statement compares lists, and a list and its reverse are linked only when some backbite
  exists, so the complete graph on two vertices refutes it (that is the merged disproof); from three vertices up
  it says what the paper says (our argument, on paper). A corrected statement is drafted, not sent.
- The computed counts come from one program each, except where a second one is named.
