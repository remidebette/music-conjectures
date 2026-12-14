# alspach-hamilton-decomposition-abelian-cayley: a note graph split into closed tours

| | |
|---|---|
| Id on Left to Solve | `alspach-hamilton-decomposition-abelian-cayley` (open, Lean statement `OMA.S_alspach_hamilton_decomposition_abelian_cayley.main`; open batch PR #223471 covers k = 2, k ≥ 3 remains open; checked 2026-12-14) |
| State here | the hexagonal pads' decomposition proved in Lean (`MusicConjectures/Paths/HexTours.lean`, `isHamiltonDecomposition_hexNotes`, PaperLib's `IsHamiltonDecomposition`); the counts 126, 24, 14 306 and 171 888 computed only (`scripts/hamilton_tours.py`); nothing sent |

## The question (our words; the site's brief)

Take a finite group where the order of adding does not matter (the notes of a note clock, or a
product of note clocks) and a set of 2k steps closed under going backwards, so that every element has
2k neighbours. If the graph is connected, can its edges always be shared out among k closed
tours, each visiting every element once? This is B. Alspach's conjecture (Research problem 59,
Discrete Math. 50 (1984) 115; also Unsolved problem 4.5, Ann. Discrete Math. 27 (1985) 464, as
cited by Bryant and Dean, refs. [1], [2]). Known for 4 neighbours (J.-C. Bermond, O. Favaron and
M. Maheo, "Hamiltonian decomposition of Cayley graphs of degree 4", J. Combin. Theory Ser. B 46
(1989) 142-153, abstract p. 142). The brief also names J. Erde, F. Lehner and M. Pitz
(arXiv:1709.09463) and J. Erde and F. Lehner (arXiv:2006.09759), on infinite analogues.

On the site: the Lean statement asks, for a finite abelian group, a symmetric set
S of 2k elements without 0 and a connected Cayley graph, for k Hamiltonian cycles (Mathlib
walks) with no edge in two of them and every edge in one. Another contributor's notes there say
a reduction was sent that proves the case of 2 neighbours and isolates the case of 4 (the 1989
theorem, not formalized) and the open case of 6 and more. Not checked by us. Our hexagonal pads have 6 neighbours, the first case not settled in general.

### What is known

- The conjecture as stated in J. Erde, F. Lehner and M. Pitz, J. Combin. Theory Ser. B 140 (2020),
  [doi](https://doi.org/10.1016/j.jctb.2019.05.005), arXiv:1709.09463, Conjecture 1, p. 1; the
  same page 2 says the case of 4 neighbours is proved (Bermond, Favaron and Maheo) and some
  cases of 6 (J. Liu, extended by E. Westlund). Their own theorem is for infinite graphs.
- D. Bryant and M. Dean, J. Combin. Theory Ser. B 114 (2015),
  [doi](https://doi.org/10.1016/j.jctb.2015.05.007), arXiv:1408.5211, pp. 2-3: settled up to 5
  neighbours; many cases of 6 (M. Dean 2006, 2007; Westlund 2012, 2014; Westlund, Liu and
  Kreher 2009); groups of order p and p². Their main result: without commutativity it fails,
  for infinitely many Cayley graphs with 6 neighbours. They also report S. Wagon's check, which
  they repeated, that every connected vertex-transitive graph up to 31 vertices has a Hamilton
  decomposition except the line graphs of the Petersen and Coxeter graphs (p. 2).
- M. Dean, "Hamilton cycle decomposition of 6-regular circulants of odd order", J. Combin.
  Des. 15 (2007) 91-97, [doi](https://doi.org/10.1002/jcd.20118), abstract p. 91: every connected
  circulant with 6 neighbours on an **odd** number of vertices; extended to every abelian group
  of odd order by E. E. Westlund, J. Liu and D. L. Kreher, Discrete Math. 309 (2009) 5106-5110.
  Not our 12.
- **Our graph is covered, twice**:
  - M. Dean, "On Hamilton cycle decomposition of 6-regular circulant graphs", Graphs Combin. 22
    (2006) 331-340,
    [doi](https://doi.org/10.1007/s00373-006-0657-0), Main Theorem p. 331: a Cayley graph of an
    abelian group with 6 neighbours has a Hamiltonian decomposition as soon as one step goes
    round the whole group. On 12 notes the fourth (5) does.
  - E. Westlund, Discrete Math. 331 (2014) 117-132,
    [doi](https://doi.org/10.1016/j.disc.2014.05.003), Theorem 3.4 p. 119 (three steps, none its
    own opposite, with a condition on one of them, here the major third: it reaches only 3 of
    the 12 notes, and twice a minor third or twice a fourth is not among them). Page 118 lists
    the earlier theorems (Liu; Fan, Lick and Liu; Westlund 2012) and p. 119 what stays open
    with three steps: a step reaching a third of the group with another of odd index, and step
    sets holding a step equal to its own opposite.

So the existence of a splitting for the hexagonal pads is a known theorem (Dean 2006). What is
ours is the instance, its counts and the reading in music. A separate search found another
splitting (0 3 6 1 4 7 10 2 11 8 5 9, 0 4 8 1 5 2 9 6 10 3 11 7,
0 5 10 1 9 4 11 6 2 7 3 8; checked here: three tours, 36 different edges). PaperLib's
`HamiltonDecomposition` and `AlspachCycle/CirculantHamiltonian` are still to be read.

## In music (our reading)

The 12 notes on hexagonal pads: every note touches six others, a minor third, a major third and
a fourth away, up or down (steps 3, 4, 5). A closed tour is a twelve-tone row that returns to
its first note, moving only by those steps. A decomposition is **three such rows that together
use every pair of touching pads exactly once**: the whole keyboard's neighbour relation, played
as three melodies with no interval between two given notes repeated.

## Computed here (enumeration, not proved)

| Graph | Closed tours | Ways to split all edges |
|---|---|---|
| 12 notes, steps 3, 4 (square pads) | 126 | 24 (into two tours) |
| 12 notes, steps 3, 4, 5 (hexagonal pads) | 14 306 | 171 888 (into three tours) |

- The 126 agrees with `scripts/backbite.py --cycles`.
- In 24 of the 171 888 one tour is the circle of fourths (0 5 10 3 8 1 6 11 4 9 2 7), and the
  other two share out the thirds. These are exactly the 24 splittings of the square pads: no
  tour can be made of thirds alone (steps of 3 or of 4 alone close after 4 or 3 notes), so each
  of the two mixes six minor and six major thirds.
- One of them: 0 3 6 2 5 9 1 10 7 11 8 4 and 0 8 5 1 4 7 3 11 2 10 6 9, with the circle of
  fourths.
- To try on the pads (not yet heard): play the three rows one after the other; every pair of
  neighbouring pads is crossed once in all.

## What could be done here

- ~~**A checked instance in Lean**~~: **done** (`MusicConjectures/Paths/HexTours.lean`).
  `isHamiltonDecomposition_hexNotes`: the rows 0 3 6 2 5 9 1 10 7 11 8 4, the circle of fourths
  and 0 8 5 1 4 7 3 11 2 10 6 9 are a Hamilton decomposition of `circulantGraph {3, 4, 5}` on
  `ZMod 12` in the sense of PaperLib's `PaperLib.SimpleGraph.IsHamiltonDecomposition`
  (`HamiltonDecomposition/Basic.lean`: Hamiltonian cycle subgraphs, pairwise disjoint, with the
  graph as supremum; definitions read; AI-written, agent-reviewed); `card_edges`: 36 edges, 12
  per tour. By `decide +kernel`, a few seconds; axioms `propext`, `Classical.choice`,
  `Quot.sound`. The 126 closed tours of the square pads are proved too, as a count of edge sets
  (`BackbiteCycles.lean`, `card_hamCycles_thirds`).
- The counts 24 and 171 888 by certificate: not done (not cheap: 14 306 tours to list and
  their triples to check).
- **Other note clocks**: 24 notes with the steps of the quarter-tone pads; which step sets of small
  note clocks have a decomposition containing a one-step tour.
- **A figure for Hearsight**: the three tours drawn in three colours on the pads.

## Not verified

The site's Lean statement, as given in the brief, not compared line by line with the sources;
whether the counts are in the literature or the OEIS.
