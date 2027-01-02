# alspach-hamilton-decomposition-abelian-cayley: a note graph split into closed tours

| | |
|---|---|
| Id on Left to Solve | `alspach-hamilton-decomposition-abelian-cayley` (open, Lean statement `OMA.S_alspach_hamilton_decomposition_abelian_cayley.main`) |
| State here | the hexagonal pads' decomposition proved in Lean (`MusicConjectures/Paths/HexTours.lean`, `isHamiltonDecomposition_hexNotes`, PaperLib's `IsHamiltonDecomposition`); the counts 126, 24, 14 306 and 171 888 computed only (`scripts/hamilton_tours.py`). Four neighbours in every finite commutative group, and six when one step goes all round, proved in Lean (`KnownResultsPaperLib/Combinatorics/Graph/FourNeighboursAll.lean`, `DeanSix.lean`). Six neighbours on a note clock proved in Lean for every number of notes (`MusicConjectures/Paths/EvenNoteClock.lean`), and in every finite commutative group, steps equal to their own opposite included (`SixNeighboursAll.lean`, `AlspachSix.isHamiltonDecomposableInto`). Eight neighbours on every note clock (`EightNeighboursCyclic.lean`, `EightSteps.isHamiltonDecomposableInto_of_finite_cyclic`); in the other groups only in some cases, for example when the steps split into two parts that each generate the group, or when one step goes all round and the six others generate a subgroup of 19 elements or more, or of index 2 with 13 or more (`EightNeighbours.lean`); any even number when the number of elements is prime (`HamiltonUnion.lean`). Nothing sent |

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
walks) with no edge in two of them and every edge in one. In the repository
that collects its answers (lefttosolve2/open-math-agents), the merged PR #262949 has a Lean 4.33.1
proof for 4 neighbours, steps equal to their own opposite included (not compiled here). Our
hexagonal pads have 6 neighbours, the first case that the journals do not settle in general.

### What is known

- The conjecture as stated in J. Erde, F. Lehner and M. Pitz, J. Combin. Theory Ser. B 140 (2020),
  [doi](https://doi.org/10.1016/j.jctb.2019.05.005), arXiv:1709.09463, Conjecture 1, p. 1; the
  same page 2 says the case of 4 neighbours is proved (Bermond, Favaron and Maheo) and some
  cases of 6 (J. Liu, extended by E. Westlund). Their own theorem is for infinite graphs.
- D. Bryant and M. Dean, J. Combin. Theory Ser. B 114 (2015),
  [doi](https://doi.org/10.1016/j.jctb.2015.05.007), arXiv:1408.5211, pp. 2-3: settled up to 5
  neighbours (4: also C. Fan, D. R. Lick and J. Liu, Discrete Math. 158 (1996) 49-62, Theorem 3.6
  p. 56, with the cases where a step is its own opposite); many cases of 6 (M. Dean 2006, 2007;
  Westlund 2012, 2014; Westlund, Liu and
  Kreher 2009); groups of order p and p². Their main result: without commutativity it fails,
  for infinitely many Cayley graphs with 6 neighbours. They also report S. Wagon's check, which
  they repeated, that every connected vertex-transitive graph up to 31 vertices has a Hamilton
  decomposition except the line graphs of the Petersen and Coxeter graphs (p. 2).
- M. Dean, "Hamilton cycle decomposition of 6-regular circulants of odd order", J. Combin.
  Des. 15 (2007) 91-97, [doi](https://doi.org/10.1002/jcd.20118), abstract p. 91: every connected
  circulant with 6 neighbours on an **odd** number of vertices; extended to every abelian group
  of odd order by E. E. Westlund, J. Liu and D. L. Kreher, Discrete Math. 309 (2009) 5106-5110.
  Not our 12.
- **Five preprints of December 2026 claim more; they are not refereed, and we know of no confirmation.**
  - Q. Peng and P. Wu, "Hamilton decompositions of six-regular abelian Cayley graphs" (14 December
    2026), Theorem 1: every connected case with 6 neighbours. Their Lean package (repository
    `zxcipo753/alspach-six-regular-abelian-cayley`) proves this statement from five published
    theorems taken as hypotheses (4 neighbours; odd order; Dean 2006; Westlund 2012 and 2014). We
    did not compile it or check its proofs.
  - P. Wu and Q. Peng, "Hamilton decompositions of abelian Cayley graphs in all even valencies"
    (13 December 2026), Theorem A: every even number of neighbours from 4 on, when at most one step
    (counted with its opposite) can be left out with the rest still generating the group. It takes
    the cases of 6 and 8 neighbours from the two other preprints.
  - Q. Peng and P. Wu, "Hamilton decompositions of eight-regular abelian Cayley graphs"
    (zenodo.25152780), Theorem A p. 1: every connected case with 8 neighbours, with a proof that uses a
    computer. Its Lean package derives that statement from hypotheses that hold the finite lists and the
    constructions (p. 55).
  - P. Wu and Q. Peng, "Hamilton decompositions of all ten-regular abelian Cayley graphs"
    (doi:10.5281/zenodo.25169287, 14 December 2026), Theorem A p. 2: every case with 10 neighbours, with a
    proof that uses a computer.
  - P. Wu and Q. Peng, "Hamilton decompositions on cyclic groups of prime-power order and on odd prisms"
    (doi:10.5281/zenodo.25511163, 22 December 2026), Theorem A p. 1: every even number of neighbours on a
    note clock whose number of notes is a power of a prime.
- **Products of graphs.** L. Rutz, "Bermond's conjecture (1978) on Hamilton decompositions of Cartesian products"
  (doi:10.5281/zenodo.25690318, 27 December 2026), a preprint, not refereed, claims in Theorem 1.1 p. 1: if one graph
  splits into `r` Hamilton cycles and another into `s`, their product splits into `r + s`, with no other condition.
  R. Stong (1991, cited below) has conditions.

  Below, "not covered" means: by no published theorem in this list. If the first preprint is right,
  nothing with 6 neighbours is left open. Lean here proves that same statement, with no theorem taken as a
  hypothesis (`SixNeighboursAll.lean`, below).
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
`AlspachCycle/CirculantHamiltonian` has the case of 4 neighbours on an odd number of notes; it is not
used here.

**Tonnetz steps are always covered.** With steps `a`, `b`, `a + b` that generate the note clock, any two
of them give the third. An odd number of notes is Dean 2007; a step that goes all round is Dean
2006; otherwise the three steps reach parts of the note clock whose indices are at least 2 and have
no common factor two by two, so one of them is at least 5 and Westlund 2014, Theorem 3.4, applies to it.

## What stands and what is left open

Each count below is computed by a program, not proved.

**Proved in Lean, with no condition left:**

- *Four neighbours, every finite commutative group*, steps equal to their own opposite included:
  `FourSteps.isHamiltonDecomposableInto` (`KnownResultsPaperLib/Combinatorics/Graph/FourNeighboursAll.lean`). Known
  (Bermond, Favaron and Maheo; Fan, Lick and Liu, cited above).
- *Six neighbours, every finite commutative group*, steps equal to their own opposite included:
  `AlspachSix.isHamiltonDecomposableInto` (`MusicConjectures/Paths/SixNeighboursAll.lean`). Peng and Wu's preprint on
  six neighbours, not refereed, claims the same statement.
- *Eight neighbours, every note clock* (every finite cyclic group):
  `EightSteps.isHamiltonDecomposableInto_of_finite_cyclic` (`EightNeighboursCyclic.lean`). Peng and Wu's preprint on
  eight neighbours, not refereed, claims every finite commutative group; our statement overlaps with it on the note
  clocks.
- *Eight neighbours, every commutative group of at most 64 elements, when no step is its own opposite*:
  `EightSteps.isHamiltonDecomposableInto_of_card_le` (`EightNeighboursSmallGroups.lean`).
- *Any even number of neighbours when the number of elements is prime*
  (`KnownResultsPaperLib/Combinatorics/Graph/HamiltonUnion.lean`).

**Proved in Lean at any size, under a condition** (eight neighbours, groups that need not be cyclic; the list with
each condition is in "Proved in Lean here"): the theorems of `EightNeighbours.lean` (one step and the subgroup of the
six others: its index, the order of the step, the number of classes), two layers (`TwoLayerSwitched.lean`,
`TwoLayerParallel.lean`), the doubled cube (`DoubledCube.lean`), two steps with half of their subgroup each
(`CrossedHalves.lean`), even numbers of tours (`EvenTours.lean`, `EvenToursPair.lean`, `NoCommonColouring.lean`),
many short layers (`PlannedLayers.lean`), layers of 28 places or fewer (`OddLayersUpTo28.lean`).

**First theorem with steps equal to their own opposite, eight neighbours**:
`EightSteps.isHamiltonDecomposableInto_of_two_own_opposites` (`EightNeighboursOwnOpposites.lean`): two such steps
`a`, `b`, with `a` outside the subgroup of the six others and of `a + b`. The two steps then act as one step of order 4
in a group built beside the first one (`Paths.Root`), and the theorem for a step of order 4 applies.

**Open:**

- *Eight neighbours, no step its own opposite, groups that are not cyclic, 65 elements and more.* No theorem covers
  every choice. On random choices of steps that generate the group, 30 of about 10 500 are left by the theorems. Among
  them 11 have an even number of tours for every step that could serve; examples are a note clock of 84, 246 or
  410 notes times two. The others are not sorted by kind, only by group. The 28 choices left in the three samples up
  to 1 200 elements: six on the note clock of 14 notes times the one of 7 (98 elements); one each on 42 x 2 (84
  elements, the smallest), 33 x 3, 36 x 3, 60 x 2, 42 x 3, 66 x 2, 78 x 2, 18 x 9, 84 x 2, 90 x 2, 63 x 3, 48 x 4,
  50 x 5, 126 x 3, 78 x 6, 246 x 2, 130 x 2 x 2, 174 x 2 x 2, 150 x 5, 410 x 2, 116 x 4 x 2 and 282 x 2 x 2. The
  groups of 65 to 100 elements were sampled only: an exhaustive list of what is left there, as was made up to 64, is
  not done.
- *Routes that are planned and not started in Lean*, with what each would cost, so that one can be chosen:
  - *eight steps that are all their own opposites.* The group is then a product of 4 to 8 note clocks of two notes
    (16 to 256 elements), so this is a finite check. Taking a basis among the steps leaves about 4 600 choices of
    the other steps (330, 2 600, 1 600, 120 and 1 for 16, 32, 64, 128 and 256 elements; fewer up to the order of the
    basis). Needed: a search program for the four cycles, data files checked by the kernel, and a Lean proof that
    every choice is one of the list. No cycle was searched yet;
  - *six such steps and one ordinary step*: the scheme of `FourOwnOpposites.lean` (a start and a block of two
    layers for each kind of layer, each closing and each parity), with layers of 8 or 16 places and four cycles
    instead of three. The kinds of layers are not listed yet;
  - *the "two strands" route for an even number of tours when a colouring is in the way*: one lemma is written
    (`Strands.One.cut_same`, on a local branch, used by nothing). The rest is about 500 lines of Lean and would
    settle 3 of the 28 choices above (84 x 2, 246 x 2, 410 x 2). Set aside for its low return.
- *Eight neighbours, some step its own opposite.* Only the theorem above. On random choices in groups that are not
  cyclic (2, 4 or 6 such steps drawn with equal chance, which is not how often they occur), the rules tried settle
  1 604 of 2 412 choices with two such steps, 308 of 689 with four, 27 of 499 with six. What is left, by kind:
  - *two copies of a group joined by one such step* (that step is outside the subgroup of the seven others), the
    largest kind. A typical example: the note clock of 46 notes times two, three ordinary steps that generate
    the 46 notes, the half-turn 23, and the step that changes copy;
  - *both such steps inside the subgroup of the others*;
  - *six such steps and one ordinary step* (layers of 8 or 16 places);
  - *eight such steps* (groups of 16 to 256 elements, a finite check not made);
  - groups of fewer than 52 elements, not sorted.

  *The obstacle (reflection).* Two such steps `a`, `b` draw circles of four elements (0, `a`, `a + b`, `b`), as a step
  of order 4 does. The proof for a step of order 4 lifts three Hamilton cycles of the quotient to strands between the
  circles; once round a lifted cycle, the strands come back turned by a rotation of the circle. With `a` and `b` they
  can come back by a reflection instead, and no relabelling of the circles removes it unless `a` is outside the
  subgroup of the others. The theorem above is exactly the case where every return is a rotation.
- *Ten neighbours and more*: nothing here beyond the prime case. Three preprints of Wu and Peng, not refereed
  (listed above), claim parts of it: every case with ten neighbours; every even number of neighbours on note clocks of
  prime-power size; and every even number in any group when at most one step can be left out.

## Proved in Lean here

- **Six neighbours, in every finite commutative group** (`MusicConjectures/Paths/SixNeighboursAll.lean`,
  `AlspachSix.isHamiltonDecomposableInto`). Any set of six elements, without 0, that holds the opposite of each of its
  elements and generates the group: three Hamilton cycles, with no other condition. This is the case `k = 3` of Alspach's
  question. The unconfirmed preprint claims it, from published theorems; here every step is checked by Lean.
  - *Three ordinary steps* (`..._of_three_steps`). Draw an arrow from a step to another when the double of the second is a
    multiple of the first. A step without an arrow serves by itself (`IndexThree.lean`, `LiftedIndexFive.lean`), and so
    does one of index 1 or 2 (`DeanSix.lean`, `IndexTwoOutside.lean`). Otherwise there are two arrows in a row,
    `a → c → b`; each divides the index by 1 or 2, so `a` has index 4, and `IndexFour.lean` settles it.
  - *Steps equal to their own opposite*: two, four or six (`SquareBundleAll.lean`, `FourOwnOpposites.lean`,
    `SixOwnOpposites.lean`).
  - The items below are the theorems it rests on, the ones that came before it, and the counts made on the way.
- **Four neighbours** (`FourNeighbours.lean`, `isHamiltonDecomposableInto_two`): any finite commutative
  group, any `a`, `b` that generate it with `a`, `-a`, `b`, `-b` different. This is Bermond, Favaron and
  Maheo's theorem without the steps equal to their own opposite. The proof is our own: lay the
  group out in columns, exchange the two colours on one square per gap between columns, at heights
  0, 1, 0, 1, … then 0, 1, 2, …, and follow the ends (`SwitchedTorus.lean`).
- **Four neighbours, steps equal to their own opposite included** (`FourNeighboursAll.lean`,
  `FourSteps.isHamiltonDecomposableInto`): any set of four elements, without 0, that holds the opposite of each of its
  elements and generates the group. This is Theorem 3.6, p. 56, of Fan, Lick and Liu 1996.
  - *Two such steps `a`, `b`, outside the group of the others*: `0`, `a`, `a + b`, `b` is a circle of four. One ordinary step
    round it gives the same graph in another group, and the theorem above applies (their idea).
  - *One of them a multiple of the ordinary step `s`* (`MoebiusLadder.lean`): `a = n s` cuts the group into `n` layers of four
    places. One gap has no switch and the others one each, at two places in turn, so two layers can be added as a block.
    Their paper gives the switches by a figure; ours are our own.
  - *Four such steps*: the first item again, with the two steps chosen so that neither is the sum of the others.
- **Eight neighbours in two parts** (`EightNeighbours.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_parts`): the steps split into two parts, of 2 and 6 or of
  4 and 4 elements, that each generate the group. Each part gives its own Hamilton cycles by the
  theorems on this page, and they have no common edge (`HamiltonUnion.lean`). In the same way, any
  even number of neighbours splits when the number of elements is prime. Many sets have no such
  parts: on 14 notes, the steps 1, 2, 4 and 6.
- **Eight neighbours, one step all round** (`EightNeighbours.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_generator`): the multiples of `y` are the whole group, and
  nothing is asked of the six other steps. Let `H` be the subgroup that they generate. If `H` has 18 elements or fewer, the
  theorem on small subgroups below does it; the items here are for 19 or more. Examples: steps 1, 3, 6, 9 on 63 notes;
  steps 1, 2, 4, 6 on 14 notes.
  - *How*: `H` splits into three cycles (six neighbours), copied in each class of `H`. Each cycle gives two edges in
    a row, in turn from gap to gap, and one of the two orders keeps the steps `y` in one piece (`Strands.lean`). `ManyTours.lean`
    does this for any number of cycles; `LayerStages.State` now takes any number too.
  - *An even number of classes* (`EvenManyTours.lean`, `ThreeChords.lean`): one gap is left over, and each cycle gives one
    edge there. Draw `H` on a circle in the order of the multiples of `index · y`. The steps `y` stay in one piece if the
    three edges share no place and cross an even number of times. On 13 places or more there are always three such edges:
    without them, two edges of different cycles that do not cross cut the circle into parts of about the same size, which
    forces whole steps into one cycle until one cycle has too many edges. No list of cases is used.
  - *Source*: the third preprint above, Theorem 5.1 pp. 13–16, unconfirmed, joins the layers in the same way, and fills the gap
    left over with three edges too, for 19 places or more. Our proof does not rest on it.
  - *The number 19 comes from the proof*: the three pairs of edges must share no place, and choosing them one
    after the other can lose 18 places. By computer, on random splits of note clocks into three cycles (thousands for each
    size), there were always three such pairs from 12 notes to 21; none ever on 7 and 8 notes, and
    some splits had none on 9, 10 and 11. This is a sample, not a proof.
  - *Reach*: of the 4 120 271 choices of four steps on 9 to 100 notes that generate the note clock, none of them the half,
    3 490 124 split into two parts as above, and this adds 502 260 when `H` has 19 elements or more (13 if its index is 2).
    Of the 127 887 left, 112 489 have no step that goes all round, and in the 15 398 others `H` is small.
- **Eight neighbours, the multiples of one step have index 2, 3 or 4** (`EightNeighbours.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_index_le_four`): the six other steps generate a subgroup `H` of even index, with
  19 elements or more; if its index is 2, then 14, 15 or 20 are enough. Example: steps 2, 3, 4, 6 on 42 notes, with 3 as
  the step of index 3 and `H` the 21 even notes. Index 2 and 4 occur only in groups that are not note clocks.
  - *How*: the layers are joined as above, but the step `y` now makes two, three or four tours, one in each class of its
    multiples, and the three edges of the gap left over, one of each cycle, must join them.
  - *Three tours* (`ThreeTours.lean`): two of the cycles have edges without a common end that join the three classes. If not,
    every edge of a step `d` that leaves the class is in one cycle, and then an edge of another cycle does it. The third
    edge is taken outside the class where the first two meet, away from their ends; whatever it is, one tour is left.
  - *Four tours* (`FourTours.lean`): the three edges must form a tree on the four classes. Two steps lead round these classes.
    If there is no such tree, one cycle has nearly all the edges of these steps. The two others have edges without a
    common end that join different pairs of classes, and an edge of the first cycle completes the tree.
  - *Two tours* (`TwoTours.lean`): a cycle has as many edges inside the one class as inside the other. So either one edge
    across and one inside each class do it, or two cycles have only edges across. Then two of these, with an edge across of
    the third cycle, meet the two circles in opposite orders; otherwise their ends would climb too fast to fit.
  - *Reach on note clocks*: of the 127 887 choices on 9 to 100 notes that the two theorems above leave, this settles 40 725,
    and 87 162 are left.
  - *Reach in the other commutative groups* of 9 to 72 elements, steps equal to their own opposite left out: of 504 682
    choices of four steps that generate, 132 022 split into two parts, this settles 137 187, and 235 473 are left. In
    132 501 of these, the step makes too many tours for one edge of each cycle in each gap; in 54 202, any three steps
    already generate the group, so there are no layers.
  - *Known already among the choices left*: 189 of them, 21 on 49 notes and 168 in the group Z7 × Z7. B. Alspach, D. Bryant
    and D. L. Kreher, *Vertex-transitive graphs of prime-squared order are Hamilton-decomposable*, J. Combin. Des. 22
    (2014) 12–25, Theorem 4.3 p. 24, settle every connected vertex-transitive graph with p² vertices, p prime, for any
    number of neighbours. It is not in Lean here.
  - *Source*: Peng and Wu, *Hamilton decompositions of eight-regular abelian Cayley graphs* (zenodo.25152780), unconfirmed, Lemma 10.2
    pp. 26–27, joins two or four tours by the same plan, by hand from 13 places in each class and by computer below. Our
    proofs do not rest on it; they start at 7 and 5 places in each class and use no computer search.
- **Eight neighbours, the multiples of one step have index 3** (`EightNeighbours.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_index_three`): the six other steps generate a subgroup `H` with 19 elements or
  more, of any index but 1. For an even index this is the theorem above; for an odd index it is `OddThreeTours.lean`.
  - *How, for an odd index*: two gaps are filled together to join the three tours, the others two at a time. If a cycle goes
    through the three classes in two edges in a row, these two edges join the tours. If none does, each cycle turns
    somewhere: it comes into a class from a second one, stays inside for some edges, and leaves for the third. Not all
    turns are in one class, since some edge joins the two others. Two cycles that turn in different classes give four
    edges, two inside classes, that change nothing, and two to the third class, that join the tours. The cycles that are
    left take a path away from these places. No counting and no list of cases is used.
  - *Several tours at once* (`JoinTours.lean`): what one more exchange does when the steps up make several tours.
  - *Reach*: of the 235 473 choices left in the groups of 9 to 72 elements that are not note clocks, this settles 15 024, and
    220 449 are left. The smallest have 63 elements. On note clocks of 9 to 100 notes it settles none of the 87 162 left.
- **Eight neighbours, one cycle of the layers joins all the tours** (`EightNeighbours.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_index_le`): the six other steps generate a subgroup `H` of odd index `m`, with 24
  elements or more, and the multiples of `y` have index `n`, not larger than `m`; if `n` is even, one of the six is a
  multiple of `y`. For `n = 2`, 19 elements are enough. Example: steps 2, 3, 6, 9 on 60 notes, with `y = 2`.
  - *How* (`OneJoins.lean`): each cycle meets every class of the multiples of `index · y`, so one cycle has edges enough to join all
    the tours, one in each gap. An edge between two tours always makes one of them. The two other cycles fill the same
    gaps two at a time. The number of gaps used must then be even; if `n` is even, the cycle starts with an edge inside a
    class, which changes nothing.
  - *A limit of this way*: if every step of the six leaves a subgroup of index 2 of `H` that contains `index · y`, each
    edge changes the number of tours by one. Then `n` and `m` must be both even or both odd.
  - *Reach*: 7 914 more choices on note clocks of 9 to 100 notes, 79 248 left; 1 524 more in the other groups of 9 to 72
    elements, 218 925 left.
- **Eight neighbours, the others generate a small subgroup** (`EightNeighbours.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_small`): the six other steps generate a subgroup `H` with 18 elements or fewer, of
  index `m ≥ 2`, none of the six is its own opposite, and the multiples of `y` have index `n`, at most `3 m - 2`. Left out: `m`
  odd, and a subgroup of index 2 that holds `y` and none of the six. Examples: steps 2, 3, 6, 9 on 24 notes, with `y = 2`; steps
  1, 2, 4, 6 on 14; steps (0, 1), (0, 2), (1, 0), (1, 2) in the pairs modulo 3 and 6, with `y = (0, 1)`.
  - *A finite list for any number of layers* (`LayerBasesMany.lean`): cut the steps `y` open along the first gaps. What is left are
    strands, with their ends below and above. Two gaps put on top may leave the ends joined in the same pairs. Then they can be
    put on again, as often as we like. This is the method of `LayerBases.lean`, for three cycles in a layer.
  - *The list* (`ThreeLayers1.lean` to `ThreeLayers4.lean`, by `scripts/alspach_three_layers.py`): 1 101 certificates, for 7 to 18
    places, every three steps that generate the layer, every shift and both parities. Each starts with as few gaps as can be.
  - *The groups that are not cyclic* (`ThreeLayersGroup.lean`, `ThreeLayersPair.lean`, by `scripts/alspach_three_layers_group.py`):
    194 certificates more, for the pairs modulo 3 and 3, 2 and 6, 4 and 4, 2 and 8, 3 and 6, and the triples modulo 2, 2 and 4.
    The kernel checks that the automorphisms of the group take every choice to one of them. The other groups with 18 elements
    or fewer that are not cyclic have fewer than six elements that are not their own opposite (`ThreeLayersSmall.lean`).
  - *Both limits belong to this way of joining*: `m - 1` gaps with three exchanges each join at most `3 m - 2` tours, and in the
    case left out each exchange changes the number of tours by one, so that it never ends at one.
  - *Reach*: 20 413 more choices on note clocks of 9 to 100 notes, 58 835 left; 23 378 more in the other groups of 9 to 72
    elements, 195 547 left (steps equal to their own opposite are not counted). What is in the way, when each of the four steps is
    tried as `y`: on note clocks, 49 030 have only steps that make too many tours, or no layers. In the other groups, 54 202 have
    no layers at all: any three of the four steps generate the group. 132 501 have layers, but always too many tours; 7 160 have
    a subgroup of 19 elements or more, and 1 684 only the case left out for parity.
- **Eight neighbours, one step of order 3** (`EightNeighbours.lean`, `EightSteps.isHamiltonDecomposableInto_of_order_three`): `y`
  has order 3, and the six other steps are in six different classes modulo its multiples, none in the class of 0. Some of the
  six may be their own opposites, and they may generate the whole group. Examples: steps 3, 6, 8, 9 on 24 notes, with `y = 8`;
  steps (0, 1), (1, 0), (1, 1), (3, 0) in the pairs modulo 9 and 3, with `y = (3, 0)`, where any three steps generate.
  - *From the classes to the group* (`LiftedOdd.lean`, `exists_tour_of_sep`): there are seven classes or more, and the theorem
    on six neighbours gives three Hamilton cycles of the classes. Each lifts to one tour or to three.
  - *Exchanges* (`TripleTours.lean`): two edges of a lifted tour, one `y` apart, for two edges of `y`. With three places
    in a class, there is an exact rule: a cycle with exchanges lifts to one tour when two exchanges that come one after the
    other are at different heights. The tours of `y` become one when the exchanges join the classes along a tree.
  - *The tree* (`TriplePlans.lean`, `OrderThreeStep.lean`): the first cycle less an edge, if the two others lift to one tour each.
    If not, one or two classes leave that path, and each is joined to its two neighbours in another cycle; one edge of the
    path is left out for each. No computer search is used.
  - *Reach*: 4 111 more choices on note clocks of 9 to 100 notes, 54 724 left; 32 191 more in the other groups of 9 to 72
    elements, 163 356 left. Of these 32 191, 8 821 have no layers: any three of the four steps generate the group.
- **Eight neighbours, one step of odd order** (`EightNeighbours.lean`, `EightSteps.isHamiltonDecomposableInto_of_odd_step`): the
  same for `y` of any odd order `k`, when its multiples have index `3 k - 2` or more. For `k = 3` it is the item above, where the
  index is always enough. Example: steps 2, 4, 5, 14 on 70 notes, with `y = 14` of order 5.
  - *One bundle* (`BundleStrands.lean`): a cycle of the classes lifts to `g` tours, `g` a divisor of `k`. Exchanges on `g - 1`
    different tours make one of them, in any order of the columns. After that, in each free column there is a height where
    one more exchange keeps one tour: the tour passes the `k` places of a column up or down, and as `k` is odd two places next
    to each other are passed the same way. For an even `k` this can fail.
  - *The tree* (`BundleTree.lean`), with `g ≥ g' ≥ g''` tours in the three bundles: a path of `g'` classes in the second cycle,
    `g'' - 1` classes reached from it along the third, and the rest on the arcs of the first cycle, each hung at one end. The
    ends are chosen so that at most one arc hangs on each class, but two on one class and none on another.
  - *The heights* (`BundlePick.lean`, `BundleHeights.lean`): the first bundle, then the second, then the third. The numbers of
    squares that meet in a class leave a free height each time; for the last two squares of the third bundle, one of the
    first squares avoids one more height. No computer search is used.
  - *Reach*: 4 260 more choices on note clocks of 9 to 100 notes, all with `k = 5`, 50 464 left. None in the other groups of
    9 to 72 elements, which are too small. The order 7 begins at 133 elements.
  - *What this way does not give*: fewer than `3 k - 2` classes, but for the item after the next one. The even orders are the next item.
- **Eight neighbours, one step of even order 8 or more** (`EightNeighbours.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_even_step`): the same for `y` of even order `k ≥ 8`, when its multiples have index
  `3 k - 2` or more. Examples: steps 3, 8, 9, 24 on 192 notes, with `y = 24` of order 8; steps 4, 8, 10, 25 on 200 notes, with
  `y = 25` of order 8 and index 25.
  - *Many exchanges on one bundle* (`BundleChain.lean`): three exchanges in a row along the bundle, the middle one a height up,
    act like one. So exchanges can be added two by two, and one can slide along a tour. If the number of tours is odd, one
    exchange on each tour also gives one tour.
  - *Parity* (`BundleEven.lean`, `EvenOrderStep.lean`): a bundle with an even number of tours needs an odd number of exchanges.
    If that fails for the bundle with the most tours, and another bundle has an odd number of tours, that one takes one more
    exchange.
  - *An odd index and only even numbers of tours* (`EvenOrderAnyIndex.lean`): a tree on the classes has one exchange too few. Colour
    the classes with two colours along the tree. An odd cycle has two neighbours of the same colour, and one more exchange between
    them still leaves one tour of `y`. Which two neighbours they are does not depend on how the last arcs of the tree are hung
    (`ColumnTree.lean`), so these can then be chosen to leave room for the heights (`ColumnMarks.lean`, `ColumnRooms.lean`,
    `ColumnHeights.lean`).
  - *Tree and heights* (`BundleTreeAny.lean`, `BundleGrow.lean`): as for an odd order, with half as many tours as heights too.
  - *Reach*: of the choices of four steps on a note clock, none of them all round, that no earlier theorem settles, in
    random samples: 95 of 452 on 720 notes, 162 of 397 on 5 040, 17 of 91 on 30 030, 36 of 126 on 55 440, 12 of 56 on 180 180
    and 4 of 25 on 720 720.
  - *What this way does not give*: the order 6, and fewer than `3 k - 2` classes. The next item has a part of both.
- **Eight neighbours, one step of order 3 or more and 54 classes or more** (`EightNeighbours.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_many_classes`): the same for any `y` that is not its own opposite, when its multiples have index
  54 or more. The bound does not grow with `k`. Example: steps 4, 8, 12, 89 on 2 848 notes, with `y = 89` of order 32 and
  index 89.
  - *Few exchanges on the tree* (`ManyClasses.lean`): two of the three bundles have at most 8 exchanges each between classes of
    their own, whatever their numbers of tours. These are between classes of a set `S` with 17 elements or fewer. With exchanges of
    the first bundle they make a tree on the classes, the one of `ColumnRooms.lean`.
  - *A stack for the other tours* (`TowerSquares.lean`): the exchanges of a stack are between three classes in a row along the
    bundle, one at each height, in turn between the first two classes and between the last two. One of the two ways to start
    keeps one tour of `y`. Heights can be left out two by two.
  - *Which heights* (`NearbyHeights.lean`, `TowerBundles.lean`): the exchanges of the first bundle go up by one height from a class
    to the next, until there are as many as tours, and then down and up in turn. So in each of the three classes they touch two
    places next to one another, and the three classes give three pairs of neighbouring tours to avoid. The stack goes two tours at
    a time; if it starts at the right tour, it leaves out 8 tours, or 9 if their number is odd, and the tree takes these. The three
    classes are away from `S` and from the other stacks. For the first stack at most 3 · 17 = 51 places are bad. For the two others,
    a class of `S` that comes after another one of `S` along the bundle counts once and not three times, and this makes room for
    the stacks before, with 54 classes.
  - *Reach*, in random samples as above, of what the other theorems leave: 50 of 235 choices on 5 040 notes, 43 of 74 on 30 030,
    62 of 90 on 55 440, 33 of 44 on 180 180, 18 of 21 on 720 720, none on 720 notes.
  - *Fewer classes* (`LiftedTours.EnoughClasses`, `LiftedTours.TwoStacks`): 45 are enough if there are at least 17 more than the
    order `k` of `y`. Then the first bundle has an exchange in so many columns that it needs no stack, and room is left for the two
    others. A bundle of `g` tours has 8 exchanges of its own on the tree, 9 if `g` is odd, and never more than `g`. If this is at
    most `t` for every divisor `g` of `k`, then `4 t + 9` classes are enough, if there are at least `2 t - 1` more than `k`: 41 if
    every divisor of `k` is even or at most 8, and 33 for the order 6. Examples with `y = 41` and `y = 33`: the steps 2, 6, 12, 41 on
    656 notes, and 2, 6, 12, 33 on 198.
  - *Steps that share a class*: the same numbers of classes are enough in the theorems below that ask for 54 classes modulo `s`
    (`DoubledClass.lean`, `DoubledRows.lean`, `DoubledColumns.lean`, `DoubledSheet.lean`, `OneColumn.lean`, `EachGenerates.lean`,
    `TwoInOneClass.lean`); the last one leaves out 14, 15 and 25 classes, where rows of 5 or 7 places are too few for its proof.
  - *Reach of the two last items*, by a program: of the 5 002 choices of four numbers of classes left on the note clocks of 101 to
    1 593 notes, they settle 2 021, and 2 981 are left (2 154 up to 500 notes, 753 from 501 to 1 000, 74 above). Its answers on these
    2 021 were compared with the hypotheses of the theorems on 5 191 276 sets of steps, without a mistake.
  - *A step of order 3 with two others in one class* (`OrderThreeShared.lean`,
    `LiftedTours.isHamiltonDecomposableInto_of_shared_bundles`): the theorems on steps that share a class modulo `s`, but
    `EachGenerates.lean`, now ask for order 3 or more, not 4. With order 3 there may be no tour to spare, and the first exchanges
    need two classes in a row on one bundle, such that the neighbours of the first in a second bundle are not those of the other in
    the third. Two steps in one class can make these the same, but not along an edge of the step `a` that is alone in its class,
    unless `a` is `2 b` or `-2 b` up to a multiple of `s`; and then `b` reaches all classes, which `DoubledClass.lean` settles.
    Example: the steps 531, 59, 9 and 522 on 1 593 notes, with `s = 531`.
  - *Reach*, by the same program: of the 2 981 choices, 377 more are settled, and 2 604 are left (1 960 up to 500 notes, 617 from 501
    to 1 000, 27 above). Its answers on these 377 were compared with the hypotheses on 696 542 sets of steps, without a mistake.
  - *What this way does not give*: orders of 8 or more with fewer classes than that and fewer than `3 k - 2`; the order 6 with 13
    to 32 classes; the order 7 with fewer than 19 classes; steps that share a class modulo `y`.
  - *The order 6* (`OrderSixColumns.lean`): no tour is left for a stack, but for the first bundle, and the tree has less room.
    The classes reached from the path are in a row along the bundle 2, and five marks among six given classes leave room,
    whatever the order of the six around the bundle 0 (720 orders, a check by the kernel). Example: steps 2, 6, 12, 89 on
    534 notes, with `y = 89` of order 6 and index 89. In the samples above this settles 26 more of 357 choices on 720 notes,
    5 of 185 on 5 040, and none on the larger ones. The orders 3, 4, 5 and 7 come from the items before.
- **Eight neighbours, two steps in one class** (`TwinSteps.lean`): two steps `s` and `y` with the same multiples
  (`EightSteps.isHamiltonDecomposableInto_of_same_multiples`), or `y` with half the multiples of `s`, or a quarter, or one part in a
  larger power of 2 (`EightSteps.isHamiltonDecomposableInto_of_pow_two_multiples`). For the two others, neither `2 r` nor `2 t` is among the multiples of
  `s`, whose index is 3 or more. Nothing is asked of the size. Examples: steps 30, 42, 17, 20 on 102 notes; steps 45, 18, 8, 39 on
  108 notes; steps 8, 32, 5, 6 on 160 notes.
  - *Two bundles, two steps*: `r` and `t` make two Hamilton cycles of the classes modulo `s`, and each lifts to a bundle of tours. One
    bundle takes `s`, the other `y`; each pair is a graph with four neighbours, and splits.
  - *Half the multiples, or a quarter*: the bundle that takes `y` must have an odd shift. The two shifts have a known sum modulo 2. On a note clock
    of `n` notes with `g` the greatest common divisor of `s` and `n`, this works when `r + t` is odd, or when `g`, `r` and `t` are.
  - *Reach*, in random samples, of what the other theorems leave: 77 of 331 choices on 720 notes, 56 of 180 on 5 040, 8 of 31 on
    30 030, 21 of 28 on 55 440. When the greatest common divisors of the steps with `n` are drawn first, so that steps with few tours are
    not the only ones seen: 119 of 136 on 720 720 notes, 71 of 75 on 1 441 440, 44 of 47 on 3 603 600.
  - *What this way does not give*: `y` with a third or less of the multiples of `s` (`StepInside.lean` does, below, when there are
    many classes); `r` or `t` with its double among the multiples of
    `s`.
  - *Half the multiples, two even shifts* (`HalfSteps.lean`, `EightSteps.isHamiltonDecomposableInto_of_half`): no condition of parity,
    when the index of the multiples of `s` is 9 or more and the order of `y` is 5 or more. Example: steps 9, 12, 16, 18 on 108 notes.
    One bundle with `s` gives a Hamilton cycle and a cycle `K` that runs along two classes without a break, but for two edges one
    above the other (`QuietSquares.lean`). The other bundle with `y` falls into two halves; the same two cycles are taken in each, and
    `K` joins the two copies of each cycle by an exchange in one of the two classes (`TwoHalves.lean`). In the samples with the greatest
    common divisors drawn first this leaves 6 choices instead of 17 on 720 720 notes, 2 instead of 4 on 1 441 440, 2 instead of 3
    on 3 603 600.
  - *Fewer tours than layers* (`FewerTours.lean`, `EightSteps.isHamiltonDecomposableInto_of_hasRoom`): `y` has `n ≥ 2` classes, the
    six others generate a subgroup with `M` classes and 29 elements or more. If `n ≤ M - 3`, or `n ≤ M - 1` with `M` odd, a note clock is
    settled, unless `n` is even and none of the six is twice a note. Example: steps 4, 5, 10, 15 on 180 notes. The parity is corrected
    by an exchange at an edge whose two ends are passed in the same direction. The directions colour the places with two colours; the
    first exchange is chosen so that this is not a proper colouring of one of the cycles.
  - *Reach*: none of the choices drawn with the greatest common divisors first is left on 720 720, 1 441 440 and 3 603 600 notes
    (6, 2 and 2 before). Drawn evenly: 1106 instead of 1225 on 720 notes, 166 instead of 175 on 5040, 12 instead of 20 on 30 030,
    6 as before on 55 440. In those of the last two, each three of the steps generate a subgroup with few classes.
  - *Two steps that go up together* (`TwoStepsUp.lean`, `EightSteps.isHamiltonDecomposableInto_of_goUpTogether`): the difference of
    `x` and `x'` is in the subgroup `K` of the two other steps, so both lead from a layer of `K` to the same next one. If `x` has
    `n ≥ 2` classes, `x'` has `n' ≥ 2`, and `K` has `n + n' + 7` or more and 29 elements or more, a note clock is settled, unless `n` or
    `n'` is even and none of the four is twice a note. The gaps between layers are shared: the tours of `x` are joined in the first
    ones, those of `x'` in the others. Example: steps 3, 14, 28, 87 on 630 notes.
  - *Reach on large note clocks*: on six note clocks between 38 and 101 million notes, choices of steps that share a class were drawn.
    Of 443 that no earlier theorem settles, this one settles 279. In 136 of the others there are such steps, but `K` has too few
    classes; in 28 no two steps have their difference in the subgroup of the two others.
  - *Joins in the same gap* (`SharedGaps.lean`): all the cycles of a layer join tours in each gap, at edges that share no end; the last
    13 tours or fewer are joined by one cycle. So a step with `n ≥ 14` tours has room if the six others generate a subgroup with
    `M ≥ (n + 27) / 3` classes (`LayerStages.isHamiltonDecomposableInto_of_shared_gaps`), and two steps go up together if `K` has
    `(n + n' + 27) / 2` classes or more, with the same condition of parity. Examples: steps 21, 23, 42, 63 on 966 notes; steps 13,
    32, 64, 429 on 2080. How many edges are free: the
    places already used cut the cycle of a layer into as many pieces at most, so with more than twice as many tours as used places,
    one more edge leads from a tour to another. Of the 443 choices above, 344 are now settled. In 40 of the 99 others an even number of tours meets three odd
    steps; in 59 the subgroups have too few classes.
  - *One even step, and a step that fills its layers alone* (`OneEvenStep.lean`,
    `EightSteps.isHamiltonDecomposableInto_of_oneFills`): `y` has an even number `n` of tours; another step `b` generates alone the
    subgroup of the six others, and so do the four that are left; this subgroup has 29 elements or more, and `M > n` classes. Then
    a note clock is settled, even if none of the six is twice a note. Two numbers of classes without a common divisor: so `M` is
    odd. With one exchange of each cycle in each of the `M - 1` gaps between layers, the number of tours would stay even. One
    exchange more is made from the last layer back to the first, with the tour of `b`: it passes all its steps in the same direction,
    and its copies stay in one piece because `M` is odd. Example: steps 2, 3, 9, 15 on 210 notes. This settles the 40 choices above;
    59 of the 443 are left.
  - *Few layers, but long ones* (`Zigzag.lean`, `ZigzagTours.lean`, `EightSteps.isHamiltonDecomposableInto_of_longLayers`): one cycle
    makes nearly all the joins, in two gaps between three layers. Its edges go in the first gap and in the second one in turn, in the
    order in which it passes them; if their number is even, its three copies stay in one piece. For a step with `n` tours over `M`
    layers of `h` notes, this needs `h` to be about `6 n` or more, and `M ≥ 3` if `n` and `M` are odd, `M ≥ 4` and `n ≥ 11` if `M` is
    even, or `M ≥ 5` if `n` is even, with a step among the others that is twice a note. Example: steps 3, 5, 9, 12 on 150 notes. This
    settles 44 of the 59 choices left above; 15 of the 443 are left. In these, a zigzag would meet two layers only, or three with an
    even number of tours, or layers that are too short.
  - *A step that fills alone long layers, even two of them* (`AroundLayers.lean`, `FillingStep.lean`,
    `EightSteps.isHamiltonDecomposableInto_of_fillsLongLayers`): `y` has `n ≥ 3` tours, even or odd; another step `b` generates alone
    the subgroup of the six others, with `M ≥ 2` classes, and so do the four that are left. This subgroup has `5 n` notes or more, and
    `3 n + 26` or more if `M` is not 2. The tour of `b` joins all tours but one in a zigzag in two gaps: the one before the last
    layer, and the one from the last layer back to the first. So two layers are enough, where the zigzag above takes three. A part
    of the tour of `b`, moved by `y`, is again a part of it; that is what keeps its copies in one piece. Example: steps 2, 4, 6, 9 on 108
    notes. In any finite commutative group the same holds if `n` or `M` is odd.
  - *A step that fills alone long layers, where the two last fill one half* (`KeptSteps.lean`, `KeptLayer.lean`,
    `LayerStages.isHamiltonDecomposableInto_of_half_layers_group`): `y` has an odd number `n ≥ 3` of tours, `r` generates alone the
    subgroup `H` of the six others, with `M ≥ 2` classes, and the two last steps, `b` and `c`, generate half of `H` and are no
    multiples of `y`. `H` has `6 n` notes or more, and `3 n + 26` or more if `M` is not 2. `H` is itself two layers, and `r` goes from
    one to the other: the two cycles of `b` and `c` in each half are joined by one exchange each, and the climbing cycle keeps all its
    steps `r` but four. It then joins the tours as in the bullet above, from a start that these four places do not spoil. The two
    exchanges start next to each other, on chords that do not cross; there are always two such chords, since if not both cycles
    would lead equally far from every place, and have an edge in common. The last tour is joined with an edge of the two other cycles,
    found by counting. It holds in any finite commutative group. Example: steps 9, 2, 4, 8 on 108 notes.
  - *A step that makes two tours of each layer* (`KeptTwoTours.lean`, `LayerStages.isHamiltonDecomposableInto_of_two_tours_group`):
    the same with `H` generated by `b` and `c` together, by neither of them alone, and `r` generating half of `H`. The exchange that
    joins the two tours of `r` is the one of the step of index two with six neighbours (`IndexTwo.lean`), here used inside a layer.
    The climbing cycle then keeps all its steps `r` but two. It holds in any finite commutative group, unless `b` alone and `c` alone
    generate half of `H` too. Example: steps 9, 4, 6, 20 on 108 notes, with 4 as `r`.
  - *Reach*, by the program used above for the order 3: of the 2 604 choices it left, the first of these two settles 207 and the
    second 153 more, and 2 244 are left (1 709 up to 500 notes, 508 from 501 to 1 000, 27 above). Its answers on these 360 were
    compared with the hypotheses on 966 171 sets of steps, without a mistake.
  - *A step that is a multiple of another* (`StepInside.lean`, `EightSteps.isHamiltonDecomposableInto_of_multiple`), in any finite
    commutative group: `y` is a multiple of `s`, of order 3 or more, twice each other step is outside the multiples of `s`, and the
    index of these is at least the order of `s` plus `4 u - 2`, where the multiples of `s` are `u` times as many as those of `y`. One bundle with `s` gives a Hamilton cycle and a cycle `K` that runs
    along `s` in many classes, with one gap in each, at a place that can be chosen (`ManyQuiet.lean`). The other bundle with `y`
    falls into several parts, each the one before moved by `s` (`Tour.exists_parts` in `HalfSteps.lean`); the same two cycles are
    taken in each, and `K` joins the copies, one class for each join (`ManyParts.lean`). Example: steps 48, 240, 3, 8 on 1200 notes.
  - *Reach on a small number times a large prime*: the six note clocks above are products of small primes. Another sample took 13
    note clocks of about 60 million notes, each a number from 4 to 42 times a prime. It gives 536 choices that no other theorem here
    settles; this one settles 196. The others have a step of small order `s` and two steps in the same class modulo it, or three
    steps in one small subgroup and a fourth that goes through its classes. These kinds exist for every large prime.
  - *Two steps in one class modulo a third* (`DoubledClass.lean`, `EightSteps.isHamiltonDecomposableInto_of_doubled_class`), in any
    finite commutative group: `s` has 54 classes or more, `b - c` is a multiple of `s`, `s` and `b` generate the group, and `2 a`,
    `a - b` and `a + b` are no multiples of `s`. Modulo `s`, the class of `c` is a Hamilton cycle, and those of `a` and `b` make two
    more, which have edges in common with it. The bundles above them have no common edge, and are joined as for six different
    classes; for the orders 3 and 4 of `s`, the squares are chosen away from the common edges. Example: steps 100, 3, 1, 101 on 400
    notes. In the sample above this settles 137 of the 160 choices of this kind. The others have a class of `b` that does not
    generate the quotient, for example steps 15 000 085, 6 000 034, 4 687 290 and 10 312 795 on 60 000 340 notes: 5 divides `b`.
  - *The same, in rows* (`DoubledRows.lean`, `EightSteps.isHamiltonDecomposableInto_of_doubled_rows`), when the class of `b` does not
    generate the quotient. The classes modulo `s` make `g` rows of `q` classes, along `b`, and `a` goes from row to row. Each row gets a
    sign. Two ways go once along each row, one with `b` and one with `c`, backwards or forwards as the sign says; the third way takes the
    steps that are left. It meets every class once if the sum `n` of the signs is prime to `q - 2`, and the rows close if `g a - n b` is a
    multiple of `s`. So it is enough that `s` has order 4 or more and 54 classes or more, that `g` and `q` are 3 or more, and that there is
    such an `n = g - 2 u` from `-g` to `g`. For an odd `q` there is one when `g` is `q (q - 2)` or more. Example: steps 300, 1, 60 and 360
    on 1200 notes, 60 rows of 5 classes. In the sample above this settles 99 of the 203 choices that were left. Of the 104 others, 81 have
    three steps in a subgroup of 18 to 42 notes, and 23 have few rows (2 to 5) that are long.
  - *The same, in columns* (`DoubledColumns.lean`, `EightSteps.isHamiltonDecomposableInto_of_doubled_columns`), for few classes in a
    column along `a`. The classes modulo `s` make `Q` columns of `G` classes, and `b` and `c` go from column to column. Each column gets a
    sign. The first way goes on with `b`, but turns along the column instead of entering the place 0; the second does so with `c` and
    the place 1; the third enters each column at these two places only. The first two have `G - 1` strands, which turn by the sum `n` of
    the signs, and the third has two, which change places in each column. So it is enough that `Q` is odd, that `n` is prime to `G - 1`,
    and that `Q b - n a` is a multiple of `s`, with `G` and `Q` 3 or more, `s` of order 4 or more and 54 classes or more. For an odd `G`
    there is such an `n` when `2 Q` is `G (G - 1)` or more. Example: steps 93, 62, 15 and 201 on 372 notes, 31 columns of 3 classes.
    In the two samples counted below, this settles 45 of the 76 choices that are left. In 21 of the 31 others, `a` generates the
    quotient, so that there is one column only (next bullet); in 8, three steps are in a subgroup of 14 to 20 notes and the parity is wrong; in 2, `Q`
    is even.
  - *The same, when `a` reaches every class* (`OneColumn.lean`, `EightSteps.isHamiltonDecomposableInto_of_one_column`). The `g q` classes
    modulo `s` are the places of one long circle along `a`, and `b` and `c` are `g T` places on, so each makes `g` circles of `q` places. A
    stack of `g - 1` squares, one between each circle of `b` and the next, joins these circles into one, by exchanging two edges along
    `b` and two along `a` in each square. A second stack, beside the first, does so for `c`. The squares alternate between two columns
    `T` apart, and the long circle along `a` then stays in one piece. So each class has two edges of each of three colours, and each
    colour joins all classes. Conditions: `s` of order 4 or more and 54 classes or more, `T` prime to `q`, `g ≥ 2`, `q ≥ 8`,
    `2 T ≤ q - 2`, and `T ≥ 2`, or 1 if `g` is even. Example: steps 91, 122, 105 and 287 on 364 notes, with `g = 7`, `q = 13`, `T = 3`.
    This settles the 21 choices of the bullet above; 10 are left in the two samples.
  - *Three steps in a small subgroup* (`EightNeighboursSmallLayers.lean`, `EightSteps.isHamiltonDecomposableInto_of_few_notes`): three
    steps generate a subgroup of 28 notes or fewer, with `m ≥ 2` classes, and the fourth step goes through these classes and makes `k`
    tours, at most `3 m - 2`. Up to 18 notes this was known here, with one certificate for each shift, but for one case (next bullet).
    For 19 to 28 notes a certificate serves every shift with the same `k ≥ 2`
    (`LayersAnyShift.lean`): the exchanges of the base join the `k` tours whatever the shift is. A search found one for each of the 283
    choices of three steps up to a unit, each `k` and each parity of `m`, with as few gaps as can be. Example: steps 21, 40, 80 and 120
    on 840 notes. In two new samples, 19 973
    choices on large note clocks (about 60 000 000 notes, a multiple of a small number), older theorems leave 994. A step that is a
    multiple of another settles 296 of them, two steps in one class 257, the rows 211 and the small subgroups 154: 76 are left. A program
    counts this from the conditions of the theorems; it is no proof.
  - *The same, three odd steps* (`OddStepLayers.lean`, `LayerStages.settlesOdd_of`): `m` is odd, and the even notes of the subgroup hold
    the shift `m y` and none of the three steps. Then parity forbids one exchange for each tour in each gap between two layers: the
    steep steps cannot end as one tour. One exchange more, from the last layer back to the first and at an edge that the first tour
    runs the same way in both, joins the two steep tours that are left. A search found this for all 27 choices of three odd steps on
    12 to 28 notes up to a unit, and every even `k`. Example: steps 2, 89, 267 and 445 on 1246 notes.
  - *Another sample.* 556 254 choices on note clocks of 60 to 69 million notes, most of them a small number times one or two large
    primes; some have one, two or three steps of small order. The theorems above leave 5. In each of the 5, two steps are in one class
    modulo a step of order 4 or 6, and the next bullet settles them. A program counts this from the conditions of the theorems; it is
    no proof.
  - *Two steps in one class, on a sheet* (`DoubledSheet.lean`, `EightSteps.isHamiltonDecomposableInto_of_doubled_sheet`). As above,
    `s` has order 4 or more and 54 classes or more, and `b - c` is a multiple of `s`. The classes modulo `s` make `g` rows of `q` places
    along `b`, and `a` goes from row to row; it makes `h` circles, where `h` is the number of classes of the subgroup of `s` and `a`.
    Start from the rows of `b`, those of `c` and the circles of `a`. A square with two edges along `b` and two along `a` exchanges its
    edges between two of the three colours and joins two circles of each. Three patterns of squares join everything: for an odd `g ≥ 3`
    and `h ≥ 5` (`JoinedSheetOdd.lean`), for an even `g ≥ 4` and an odd `h ≥ 5`, and for `g = 2` and an odd `h ≥ 3`
    (`JoinedSheetEven.lean`). They stay in the first `h` columns, so it does not matter how the rows close up. The case where `g`
    and `h` are both even is not treated; it does not occur on a note clock. Example: steps 90, 5, 6 and 96 on 360 notes, `g = 6` and `h = 5`.
    For `h ≤ 4` see the next bullet.
  - *Two steps in one class, the other cases* (`TwoInOneClass.lean`, `EightSteps.isHamiltonDecomposableInto_of_two_in_class`). For four
    circles of `a` or fewer, the squares stay in the first 5 or 6 columns, and a circle may pass this strip several times
    (`FirstReturn.lean`, `JoinedSheetStrip.lean`). Five patterns are enough (`JoinedSheetFew.lean`): for 2 or 4 circles, for 3 circles or
    a shift by one place, and for a shift by two places. With the theorems above, this settles the whole kind on a note clock, if `s`
    has order 3 or more and 54 classes or more and `2 a`, `2 b`, `a - b` and `a + b` are no multiples of `s`, but for one case: rows of
    `q = 4` places, unless `g` and `h` are both odd. In that case a program finds no three Hamilton cycles on the classes for `g` from 3
    to 7, so another method is needed. Example: steps 99, 2, 9 and 108 on 396 notes, `g = 9`, `q = 11` and `h = 1`.
  - *Three steps that each generate the quotient* (`EachGenerates.lean`, `EightSteps.isHamiltonDecomposableInto_of_each_generates`):
    `s` has order 4 or more and 54 classes or more, and it generates the group with `a`, with `b` and with `c`. The three may be in one
    class. The bundles of tours have no common edge in the group, and this is all that the theorems on bundles ask. Example: steps
    88, 1, 89 and 177 on 1408 notes.
- **Eight neighbours on every note clock of more than 1 440 notes** (`LargeNoteClocks.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_many_notes`; for any finite cyclic group). Nothing is asked of the steps, only that they
  reach all notes.
  - *How*: take the step `a` with the most classes. If it has 54 or more, look at the three others modulo `a`. A step that is a
    multiple of `a`, or whose double is, has as many classes as `a`, or half as many, since no step has more. So few shapes are
    possible, and each is in one of the theorems above. The proof is a table of cases with divisors only (`StepIndices.lean` puts the
    conditions of the theorems in these words).
  - *The two cases that took a new look*: three steps with `4 M`, and `M`, `2 M` or `3 M` classes, where the last step takes the place
    of `a` if it has too many tours for these; and a step of order 3 with two others in one class, for which see
    `OrderThreeShared.lean` above.
  - *Checked first by program*: the table was run on 14 million choices, many made to meet its rare cases, before it was written in
    Lean.
  - *All steps with 53 classes or fewer* (`TourTable.lean`, `Four.of_few_tours`): the conditions of the theorems still hold when
    there are more notes. So for each choice of four numbers of classes it is enough to check the least number of notes above 1 440
    that they allow: 311 882 choices, checked by the kernel. Two steps without a common divisor carry the two others in nearly every
    case. If no two do, three steps leave long layers for the last one.
    For that least number itself, but not for more notes, a step with 45 classes or more, and at least 17 more than its order, is
    also used, and layers of 28 notes or fewer.
  - *Three layers and an even number of tours* (`EvenToursThreeLayers.lean`,
    `EightSteps.isHamiltonDecomposableInto_of_evenTours`): the last step has `n` classes, `n` even and 4 or more, the three others
    leave an odd number of layers, 3 or more, generate `6 n + 17` notes or more, and one of them has an even number of classes. They
    may be multiples of the last step. Three layers have three gaps, one for each cycle, and an even number of tours needs one
    exchange more. A cycle has room for it, unless all its joins lead from one colour of the tours to the other, for some colouring
    with two colours. If that happens for the three cycles, a second cycle has an edge between two tours of one colour of the first.
    It joins them there, and makes one more join elsewhere. The first cycle can go around that edge, but for one step, which is put
    in the other gap. Examples: the steps 14, 21, 6 and 12 on 504 notes; and 4, 6, 9 and 12 on 180 notes, where 12 is a multiple
    of 4. An earlier proof, for `11 n` notes and no multiples (`LeafTour.lean`), is no longer in Lean:
    this one covers it; it is in the git history.
  - *Five, seven or nine tours, an even number of layers* (`FewToursEvenLayers.lean`,
    `EightSteps.isHamiltonDecomposableInto_of_fewToursEvenLayers`): the last step has `n` classes, `n` odd and 5 or more, the three
    others generate `h` notes and leave an even number of layers, 4 or more, with `h > 40` and `h ≥ 6 n - 1`, and at most one of the
    three is a multiple of the last step. The three cycles make one exchange each in the last gap, at places that do not touch. The
    earlier proof found these places by counting tours, and needs 11 of them; here the edges between two tours are counted. If one
    of the three steps is a multiple of the last one, one of the exchanges waits until a single tour is left, and then changes
    nothing. Example: the steps 9, 30, 20 and 140 on 1800 notes.
  - *Where the bound comes from*: on 1 440 notes no theorem used here applies to the steps 45, 40, 24 and 2. The step 45 has 45
    classes and order 32, so 4 classes too few. The step 2 makes 2 tours
    only, but the three others reach all notes, so there are no layers to join them in.
  - *More tours than three cycles can join* (`RoundsThenZigzag.lean`, `EightSteps.isHamiltonDecomposableInto_of_rounds`): three
    cycles join a part of the tours in the last gaps, and one cycle joins the others in a zigzag in the two first gaps. Example:
    the steps 37, 74, 111 and 85 on 15 725 notes.
  - *Short layers, 5 or more* (`FreshPath.lean`, `ShortLayers.lean`, `TwoZigzags.lean`,
    `EightSteps.isHamiltonDecomposableInto_of_shortLayers`): no other step is a multiple of the last step `y`, and the layers have
    65 notes or more. With `n` tours and `M` layers it is enough that both are odd, `n ≥ 15` and `M ≥ 5`; or that only `M` is even,
    `n ≥ 17` and `M ≥ 6`; or that only `n` is even, `n ≥ 14`, `M ≥ 5` and one of the six is twice a note. The number of tours has no
    upper limit, unlike with long layers. One cycle joins the tours in a zigzag in the two first gaps, but for 8 or 9 of them, which
    it joins in a second zigzag in the two gaps that follow. Layers of 29 to 64 notes are enough if there are 11 of them or a few
    more. Example: the steps 33, 5, 10 and 15 on 495 notes.
  - *Steps in one class* (`FreshPath.lean`): in this theorem the other steps may share classes modulo `y`, if `y` has a few classes
    more (25 are always enough). The two cycles that begin need a path over three tours each, away from the tours already joined.
    There are few of these, each next to few others, so with enough tours one is next to none of them. The cycle passes there, and
    the path is where it reaches a third tour. Example: the steps 22, 20, 90 and 5 on 330 notes, where 20 + 90 is a multiple of 22.
  - *Short layers that one step fills alone* (`ShortLayersWrap.lean`,
    `EightSteps.isHamiltonDecomposableInto_of_filledShortLayers`): the same when none of the six is twice a note. The last step has
    17 tours or more, or 15 or more if the layers are an odd number; another step generates alone the subgroup of the six, and so do
    the four that are left. For an even number of tours, one exchange more is made from the last layer back to the first, as for
    *One even step* above; it joins two tours, and an odd number is left. The step that generates alone may be in the class of
    another one; so may the two last if the last step has classes enough. Examples: the steps 46, 27, 81 and 135 on 4 968 notes, and
    40, 51, 629 and 731 on 2 040 notes, where 51 + 629 and 731 - 51 are multiples of 40.
  - *Three steps that each fill the layers* (same file, `EightSteps.isHamiltonDecomposableInto_of_three_fill`): then the three may all
    be in one class modulo the last step. Example: the steps 52, 51, 2703 and 5355 on 10 608 notes, where 2703 and 5355 are 51
    modulo 52.
  - *Not covered*: note clocks of 101 to 1 440 notes, when no theorem above applies (settled by a finite check, see the next
    point), and groups that are not cyclic.
- **Eight neighbours on every note clock** (`EightNeighboursCyclic.lean`, `EightSteps.isHamiltonDecomposableInto_of_finite_cyclic`): eight
  steps that generate a finite cyclic group, without 0 and with the opposite of each one, split its graph into four Hamilton cycles,
  for every size. Up to 1 440 notes this rests on finite checks by the kernel; above, on `LargeNoteClocks.lean`.
  - *From 101 to 1 440 notes, the table* (`MiddleTable.lean`): the kernel goes through the 545 058 choices of four numbers of classes,
    2 or more each. For all but 2 330 of them one of the theorems above applies, with the steps in some order.
  - *The 2 330 choices left* (`ClockPatterns.lean`): not one of the theorems, but a pattern on fewer notes. Take `m` that divides the
    number `n` of notes and none of the four steps. On `m` notes the steps are smaller, and some may be equal, opposite, or their own
    opposites. Share out the edges there among four closed walks that each meet all `m` notes. Repeated `n / m` times, a walk goes
    through all `n` notes if its moves, added up on `n` notes, have the greatest common divisor `m` with `n`
    (`LiftedWalks.lean`, `FourWalks.Walks.lift`). One pattern serves many choices of steps, and many sizes. Example: the choice of
    104, 13, 4, 2 and 2 is settled on 8 notes.
  - *How `m` is chosen*: one `m` for each choice of numbers of classes, the smallest for which the search found patterns for all steps
    with these numbers. There are 99 values of `m`, from 4 to 736. Most are far below `n`; for 16 or 32 times a prime number, `m` is
    often all of `n`.
  - *The lists*: 20 513 patterns, about 470 000 sets of steps, in `Paths/ClockPatterns/`. A pattern is written as a base and three or
    so squares, as on 100 notes or fewer. `scripts/alspach_clock_patterns.js` finds and writes them. Its test with separate code (20
    sets of steps for each choice, on all `n` notes) passes, and it fails when one square or one order of the steps is changed.
  - *Not covered*: groups that are not cyclic.
- **Eight neighbours, two steps with half of the subgroup of both** (`CrossedHalves.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_crossed_halves`): twice `s` is a multiple of `c` and twice `c` a multiple of `s`, but
  neither is a multiple of the other. Neither is its own opposite, their subgroup `K` has 9 classes or more, and twice neither of
  the two other steps `a` and `b` is in `K`. This does not happen on a note clock. Example: the product of a note clock of 9 notes and the
  pairs of residues modulo 8 and modulo 2, with `s = (0, (1, 0))` and `c = (0, (1, 1))`.
  - *The way.* Modulo `K`, `a` and `b` make two Hamilton cycles; each is lifted to the group as a closed walk whose end is an
    element of `K` (`ClassWalks.lean`). One walk takes the step `s`, the other one `c`. A walk and its step make one piece or two
    halves, by its end (`WalkHalves.lean`), and each piece is a copy of a group with two steps, two Hamilton cycles by the theorem of
    Bermond, Favaron and Maheo. If both make one piece, nothing is left to do. If one makes two halves, a cycle of the other joins them
    (`MixedLayers.lean`). If both do, each pair of halves is joined by a cycle of the other (`HalvesPaired.lean`), or the two walks
    trade their steps.
  - *Shared work*: the lifts modulo one step (`LiftedOdd.lean`) and the parts of a bundle (`HalfSteps.lean`) are now cases of the
    lifts modulo a subgroup.
  - *Reach*, in four random samples of choices in groups that are not cyclic, computed by a program from the conditions of the
    theorems (not proved): 59 of 3 000 are left from 9 to 200 elements, 69 of 3 000 from 201 to 500, 35 of 2 500 from 501 to 1 200,
    and 4 of 1 500 from 1 000 to 4 000. That is 167; without this theorem 195 would be left. The conditions that the program uses
    were compared with a second program written from the Lean statements, on separate random choices, without a difference.
- **Eight neighbours, two steps in one class, a third step doubled modulo them** (`ZigzagWalks.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_zigzag_same_multiples`, `EightSteps.isHamiltonDecomposableInto_of_zigzag_half`): `y` has
  the same multiples as `s`, or one half of them, and twice a third step `t` is a multiple of `s`, where the theorems above ask that
  it is not. It is enough that `t` is not in the subgroup of `s` and `r + t`, and that neither `2 r` nor `2 t` is 0. Example: the
  product of a note clock of 78 notes and one of 2, with the steps `(6, 0)`, `(60, 0)`, `(13, 1)` and `(9, 0)`.
  - *The way.* Modulo `s`, the classes make a ladder whose rungs are the class of `t`, and its two Hamilton cycles use each rung
    twice. In the group the two edges of a rung are different, and the two closed walks are written down: `0, t, r + t, r + 2 t, ...`
    and the same walk moved by `t` (`ClassWalks.exists_walks_zigzag`, for any subgroup in place of the multiples of `s`). Both come
    back moved by the same element, so the two bundles of tours have the same shift, and the theorems for two steps in one class
    apply as they are (`TwinSteps.lean`, `HalfSteps.lean`).
  - *Reach*, in the same four random samples, computed by a program from the conditions of the theorems (not proved): 55 of 3 000
    are left from 9 to 200 elements, 60 of 3 000 from 201 to 500, 28 of 2 500 from 501 to 1 200, and 1 of 1 500 from 1 000 to 4 000.
    That is 144, where 167 were left before. The two new conditions were compared with a second program written from the Lean
    statements, on separate random choices, without a difference.
- **Eight neighbours, one step of order 4** (`EightNeighbours.lean`, `EightSteps.isHamiltonDecomposableInto_of_order_four`): the
  six others are in six different classes modulo `y`, none of them the class of 0, and there are 13 classes or more. With four
  heights only in each class, the exchanges are chosen in another order.
  - *Six edges first* (`BundleMates.lean`, `BundleMatching.lean`): the bundles 1 and 2 need 3, 1 or 0 exchanges each. They are
    put on edges with different ends, twelve classes at most; 13 classes are enough for that. Every second edge of each cycle
    puts the classes in pairs, but for one class if their number is odd. Going along the pairs of one cycle and of the other in
    turn, three pairs of the first meet at most four of the second, and three only if the way starts at the class that the
    second leaves out. It must not stop at the class that the first leaves out: at most 7 starts are bad. Exchanges of the bundle 0 complete these edges to a
    tree on the classes, and at most five of them have both ends among the twelve.
  - *Parity* (`BundleSquares.lean`): if every bundle has an even number of tours, a tree works only for an even number of classes.
    For an odd one, one more exchange is added between two classes of the same colour, when the tree is coloured with two
    colours. All edges of `y` in classes of one colour are passed the same way, so one tour of `y` is left, at any height.
  - *The heights of the six* (`BundleLabels.lean`): an exchange blocks one height in each of its two classes. A column of the
    bundle 0 with both ends blocked is bad when the two heights differ by 2. On average a third of them at most are bad, so
    some choice leaves at most one bad column, or two with the extra exchange.
  - *The bundle 0, column by column* (`BundleFill.lean`): four strands have eight ends, joined in one of 21 ways. The kernel
    checks a list of 311 sets of such pairings: whatever two free heights the next column has, a set of the list is reached.
  - *Reach*: 6 130 more choices on note clocks of 9 to 100 notes, 44 334 left; 51 320 more in the other groups of 9 to 72
    elements, all of 56, 64 or 72 elements, 112 036 left.
  - *Not covered here*: fewer than 13 classes (next item), and the even orders from 6 on.
- **Eight neighbours, a step of order 4, 5 or 6 with few classes** (`EightNeighboursFew.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_order_four_of_own`, `..._of_order_five_of_own`, `..._of_order_six_of_own`): the six
  others are in six different classes modulo `y`, none of them the class of 0, and no step is its own opposite. Then the orders 4
  and 5 are settled for every number of classes, and the order 6 for 12 classes or fewer.
  - *The group in numbers* (`SmallLifts.lean`): three steps and `y` satisfy three relations with small coefficients. For given
    order and number of classes there are finitely many such groups, fewer up to the order and the signs of the steps, and the
    kernel checks that the list has them all.
  - *The walks* (`FourWalks.lean`): for each group, four closed walks written as numbers. The kernel follows them and checks that
    each passes every element once and that no edge is used twice. `scripts/alspach_small_lifts.py` finds the walks and writes the
    lists: 492 groups for the order 4 and 7 to 12 classes, 822 for the order 5, 1464 for the order 6.
  - *Reach*: 759 more choices on note clocks of 9 to 100 notes, 43 575 left; 33 852 more in the other groups of 9 to 72 elements,
    78 184 left. Of these, 35 259 and 69 120 have no step with six different classes modulo it: that is the larger part.
  - *Not covered*: the even orders from 6 on, but for the order 6 with 12 classes or fewer; odd orders `k ≥ 7` with fewer than
    `3 k - 2` classes; steps that are their own opposites, when there are 12 classes or fewer.
- **Eight neighbours, a doubled cube** (`DoubledCube.lean`, `FourWalks.isHamiltonDecomposableInto_of_doubled_cube`): four steps
  that generate the group, twice each a multiple of twice the first one, whose multiples have 16 classes. This does not happen on a
  note clock. Example: the product of a note clock of 4 notes, or of 10, and three of 2 notes, with any four steps that generate it
  and are not their own opposites.
  - *The way.* Modulo twice the first step, each step is its own opposite and the classes are the 16 corners of a cube of dimension
    4, where a step and its opposite are two edges between the same corners. The cube splits into two Hamilton cycles. Each is
    walked twice, the second time with the opposite of every step, so the four walks share out the edges; the signs are chosen so
    that the moves of each walk add up to twice the first step, or to its opposite. The four walks then lift to four Hamilton cycles
    of the group (`LiftedWalks.lean`). The kernel checks the walks on the cube once, for all these groups.
  - *Reach*, computed by a program from the conditions of the theorems (not proved): in the sample of 3 000 random choices in
    groups of 9 to 200 elements that are not cyclic, 10 of the choices left are settled by this theorem; none in the three samples
    of larger groups, where such groups are rare. The condition was compared with a second program written from the Lean
    statement, on separate random choices, without a difference.
- **Eight neighbours, one step outside a subgroup of index 2, three steps inside** (`WalkSwitch.lean`, `SwitchedWalks.lean`,
  `TwoLayerWalks.lean`, `TwoLayerSwitched.lean`, `LayerStages.isHamiltonDecomposableInto_of_two_layers_switched`): the step `y` is
  outside a subgroup `H` of index 2 that the three other steps generate, so there are two layers, and `y` goes from one to the
  other and back, which moves the place by `2 y`. Each of the three steps generates `H` modulo the multiples of `2 y`; the classes
  of `H` modulo `2 y` are an odd number, and `2 y` has order 5 or more. Many choices left on the product of a note clock of `2 p`
  notes and one of `p` are of this kind. Example: the product of a note clock of 22 notes and one of 11, with the steps `(15, 10)`,
  `(20, 5)`, `(16, 0)` and `(0, 9)`.
  - *The way.* With two layers a cycle of a layer can make one exchange only in the gap between them, unless the step `2 y` takes
    the cycle to itself: then it can also make exchanges in the gap back. The cycles of a layer are therefore taken as lifts of
    closed walks modulo `2 y`, which `2 y` always takes to themselves. Such a lift is one cycle when the walk comes back moved by
    a generator of the multiples of `2 y`, and the walk of one step alone comes back moved by 0 here.
  - *A stretch walked the other way* (`ClassWalks.Walk.switch`, `ClassWalks.Walk.lift_switch`): to exchange two edges of a closed
    walk modulo a subgroup for two others gives a closed walk again, and its move after one round changes by an element that is
    read on the two new edges. The walks of the three steps exchange two squares (`ClassWalks.exists_three_walks`): the three new
    walks share out the edges of the three steps, and their moves are written down. The theorem asks that each generates the
    multiples of `2 y`.
  - *Two layers, three walks* (`LayerStages.isHamiltonDecomposableInto_of_three_walks`): the first walk gives a path through all
    classes but one, which `2 y` takes to another path of the same cycle; this is what `FillingStep.lean` asks for
    (`isHamiltonDecomposableInto_of_path`). The second walk gives an edge from the class left out, and the third an edge between two
    classes of the same colour, which exists because it goes round an odd number of classes.
  - *Reach*, in the same four random samples, computed by a program from the conditions of the theorems (not proved): 45 of 3 000
    are left from 9 to 200 elements, 39 of 3 000 from 201 to 500, 20 of 2 500 from 501 to 1 200, and 1 of 1 500 from 1 000 to 4 000.
    That is 105, where 134 were left before. Of the choices left on products of a note clock of `2 p` notes and one of `p`, about
    one half are settled; the others have a step among the multiples of `2 y`, or two steps in the same class modulo them, up to
    sign. The condition was compared with a second program written from the Lean statement, on separate random choices, without a
    difference.
- **Eight neighbours, one step outside a subgroup of index 2, steps in one class inside** (`ParallelWalks.lean`,
  `TwoLayerParallel.lean`, `LayerStages.isHamiltonDecomposableInto_of_two_layers_same_class`,
  `LayerStages.isHamiltonDecomposableInto_of_two_layers_two_same`): as in the entry above, but two of the three steps of `H`, or
  all three, are in the same class modulo the multiples of `2 y`, where the entry above asks for three different classes up to
  sign. Examples, on the product of a note clock of 14 notes and one of 7: the steps `(11, 0)`, `(10, 1)`, `(2, 1)` and `(0, 1)`,
  where the three last are in one class; and the steps `(9, 3)`, `(2, 2)`, `(4, 5)` and `(12, 2)`, where `(2, 2)` and `(4, 5)`
  are.
  - *The way.* Two steps `a`, `b` in one class give parallel edges modulo `2 y`: from the same place they lead to the same class.
    A closed walk that takes one of them can take the other instead, and its move after one round changes by `b - a`
    (`ClassWalks.Walk.parallel`, a stretch of one edge walked the other way). With three steps in one class, each walk gives its
    first edge to the next one (`ClassWalks.exists_walks_same_class`). With two, the walks of `a` and `b` exchange their first
    edges, and the walk of `a` then exchanges a square with the walk of the third step (`ClassWalks.exists_walks_two_same`). The
    moves are written down, and the theorems ask that each generates the multiples of `2 y`. The two layers then split as in the
    entry above (`LayerStages.isHamiltonDecomposableInto_of_subgroup_walks`, from any three such walks in `H`).
  - *Reach*, in the same four random samples, computed by a program from the conditions of the theorems (not proved): 38 of 3 000
    are left from 9 to 200 elements, 25 of 3 000 from 201 to 500, 16 of 2 500 from 501 to 1 200, and 1 of 1 500 from 1 000 to 4 000.
    That is 80, where 105 were left before. On the products of a note clock of `2 p` notes and one of `p`, with `p` prime, the
    choices left have a step among the multiples of `2 y`. The two conditions were compared with a second program written from the Lean
    statements, on separate random choices, without a difference.
- **Many short layers, exchanges named beforehand** (`PlannedLayers.lean`,
  `LayerStages.Planned.isHamiltonDecomposableInto_of_plan`, `LayerStages.Planned.isHamiltonDecomposableInto_of_plan_last`): three
  Hamilton cycles on the same places, an odd number of layers, and the steps up from layer to layer, which come back to the first
  layer moved by a shift. The theorems on short layers above choose their edges one gap after the other and ask for 29 places;
  here the layers may be shorter if they are many, and every edge is given in the hypothesis, as a *plan*.
  - *The plan.* Each cycle `r` has a number `lo r` of gaps, even, where it joins two steep tours at an edge of its own; the joins
    are checked on labels of the places, in the order of the gaps. From the gap `lo r` on, the cycle fills two gaps at a time at
    the two edges of a path of two edges: two such paths in turn, `A r` and `B r`, which share no edge. The three paths of a pair
    of gaps share no place, and the joins of the gaps where another cycle already follows its path avoid that path. One cycle may
    also join the two last tours in the gap from the last layer back to the first; this is needed when the layers have an even
    number of places, because `lo` is even and the joins are one fewer than the steep tours at the start.
  - *Why two paths in turn.* A cycle may not exchange the same edge in two gaps in a row, and the two edges of a path are used in
    an order that the proof chooses (`LayerStages.State.pair_at`): with two paths that share no edge, any order fits. The paths
    of two edges exchanged in turn are those of R. Stong, *Hamilton decompositions of cartesian products of graphs*, Discrete
    Math. 90 (1991) 169-190, Proposition 2, p. 175; the proof is by the exchanges of `LayerStages.lean`.
  - *The size.* With `N` places, no shift and `m` gaps besides the one back, the joins are `N - 1`, and each cycle makes at most
    `m` of them: `3 m ≥ N - 2`. For 16 and 20 places that is 7 layers or more, for 24 places 9, for 28 places 11. The plan does not
    depend on the number of layers: a plan for some number serves all larger odd numbers.
  - *Not yet in Lean*: the plans themselves. A program finds one for each of the 16 choices left, in the samples above, whose
    step `y` has only 0 in common with the subgroup of the three others, of 16 to 28 elements and odd index (computed, not
    proved): it tests the hypotheses of the Lean statement one by one and also follows the exchanges to count the cycles. The same
    on 400 random triples of Hamilton cycles on 13 to 28 places: a plan is found for 394, and none found fails.
- **Eight neighbours, layers of 19 to 28 places that are not cyclic** (`ThreeLayersUpTo28.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_small_not_cyclic`): six of the eight neighbours generate a subgroup `H` that is not
  cyclic, with 28 elements or fewer, of index `m ≥ 2`, and none of the six is its own opposite. The multiples of the last step
  `y` have an index of at most `3 m - 2`. Then there are four Hamilton cycles, unless `m` is odd and a subgroup of index 2 holds
  `y` and none of the six. This is the statement for 18 elements or fewer (`EightSteps.isHamiltonDecomposableInto_of_small`), with
  the same two limits; a cyclic `H` of 28 elements or fewer is `EightSteps.isHamiltonDecomposableInto_of_few_notes`. Example: the
  product of a note clock of 190 notes and one of 2, with the steps `(19, 1)`, `(152, 0)`, `(171, 0)` and `y = (110, 0)`: the
  three first ones generate 20 places, a product of note clocks of 2 and 10 notes, in 19 layers.
  - *The lists* (`ThreeLayersPair2x10.lean`, `2x12`, `2x14`, `2x2x6`, `3x3x3`, `3x9`, `5x5`, by
    `scripts/alspach_three_layers_group.py --more`): 1 285 certificates of the kind above (the three tours of a layer, the
    exchanges of the first gaps, a block of two gaps that repeats), for the seven groups of 19 to 28 elements that are not
    cyclic. The search is the one used up to 18 places; it answers in seconds. For the groups `5 × 5` and `3 × 3 × 3`, which have
    many automorphisms, there is a certificate for every shift, so that one automorphism for each choice of steps is enough.
  - *Every group* (`LayerStages.settlesLayer_or_isAddCyclic`): a finite commutative group with 28 elements or fewer is a product
    of at most four note clocks; it is cyclic, or one of the groups of the lists, up to the order of the factors and to joining
    two factors without a common divisor.
  - *Reach*, in the same four random samples, computed by a program from the conditions of the theorems (not proved): 33 of 3 000
    are left from 9 to 200 elements, 12 of 3 000 from 201 to 500, 9 of 2 500 from 501 to 1 200, and 1 of 1 500 from 1 000 to 4 000.
    That is 55, where 80 were left before. The condition was compared with a second program written from the Lean statement, on
    separate random choices, without a difference.
  - *Not covered*: the case left out for parity, in layers that are not cyclic. On the samples these are layers of 16 and of 24
    places with 7 to 25 layers. The next entry settles it.
- **Eight neighbours, layers of 28 places or fewer: no case left out for parity** (`OddLayersUpTo28.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_small_layers`): six of the eight neighbours generate a subgroup `H` with 28 elements
  or fewer, cyclic or not, of index `m ≥ 2`, and none of the six is its own opposite. If the multiples of the last step `y`
  have an index of at most `3 m - 2`, there are four Hamilton cycles. Example: the product of note clocks of 28 and 4 notes,
  with the steps `(7, 0)`, `(0, 3)`, `(14, 3)` and `y = (16, 0)`: 16 places in 7 layers, and the subgroup of the places whose
  two numbers add up to an even number holds `y` and none of the three others.
  - *The case that was left*: `m` odd, and a subgroup of index 2 that holds `y` and none of the six. There, one exchange for
    each tour in each gap always leaves an even number of steep tours. `OddStepLayers.lean` adds one exchange, from the last
    layer back to the first, and uses it on note clocks; its theorem holds for any group of places.
  - *The table* (`OddLayersGroup.lean`, `settlesOddLayer_of`): what the kernel checks of a list of certificates, as
    `ThreeLayersGroup.lean` does for the other case. It finds the shifts that need a certificate without a list of subgroups:
    it removes the sums of an odd number of the three steps, which no subgroup of index 2 can hold beside none of the steps.
  - *The lists* (`OddLayersPair2x6.lean` and eight other files, by `scripts/alspach_three_layers_group.py --odd`): 105
    certificates, for the nine groups of 28 elements or fewer that are not cyclic, have a subgroup of index 2 and six elements
    or more that are not their own opposite. The search answers in seconds. The list for the pairs modulo 2 and 6 is empty:
    this case does not occur there.
  - *Every group* (`LayerStages.exists_addEquiv_prod_zmod`): a finite commutative group with fewer than 32 elements is cyclic
    or a product of two, three or four note clocks, in the order of their sizes.
  - *Reach*, in the same four random samples, computed by a program from the conditions of the theorems (not proved): 30 of 3 000
    are left from 9 to 200 elements, 11 of 3 000 from 201 to 500, 8 of 2 500 from 501 to 1 200, and 1 of 1 500 from 1 000 to 4 000.
    That is 50, where 55 were left before. Most of them have two or three large layers.
- **Eight neighbours in any group: three statements made for note clocks** (`EightNeighboursSharedGroups.lean`): the theorems
  on two steps in one class modulo a third (`EightSteps.isHamiltonDecomposableInto_of_two_in_class_group`), on a step that
  fills alone the long layers of another one (`EightSteps.isHamiltonDecomposableInto_of_fillsLongLayers_group`) and on a step
  with short layers (`EightSteps.isHamiltonDecomposableInto_of_shortLayers_group`) were stated on a note clock. Their proofs
  use the note clock for two facts only: no step is its own opposite, and of two subgroups that generate everything one has
  an odd number of classes. With these two facts as conditions, the same proofs give the statements in every finite
  commutative group. Example: the product of note clocks of 30 and 3 notes, with the steps `(6, 0)`, `(5, 0)`, `(27, 1)` and
  `(15, 1)`: the step `(6, 0)` has order 5 and 18 classes, and the two last steps differ by twice it.
  - *Not covered*: a step that fills the long layers when it and the other step both have an even number of classes, which
    happens in groups that are not cyclic.
  - *Reach*, in the same four random samples, computed by a program from the conditions of the theorems (not proved): 28 of 3 000
    are left from 9 to 200 elements, 4 of 3 000 from 201 to 500, 7 of 2 500 from 501 to 1 200, and none of 1 500 from 1 000 to
    4 000. That is 39, where 50 were left before.
- **Eight neighbours in every commutative group of at most 64 elements** (`EightNeighboursSmallGroups.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_card_le`): eight steps, none its own opposite, that reach every element give four
  Hamilton cycles. It is a finite check, as for the note clocks of at most 100 notes.
  - *From a group to a product* (`GroupProducts.lean`): a finite commutative group is a product of note clocks whose sizes are
    powers of primes, taken in the order of their sizes (the structure theorem, from Mathlib). With at most 64 elements there
    are at most six factors. A product whose factors have coprime sizes is cyclic, and the check of the note clocks applies.
    The 53 others each have their files in `GroupLists/`; `GroupLists/Cases.lean` goes through all products.
  - *What the kernel checks* (`GroupSquares.lean`): the elements are numbered, and a choice of four steps is four numbers that
    come before their opposites. A choice that a listed automorphism takes to a choice with a smaller weight (the sum of the
    `2 ^ x` over its four numbers) needs nothing, by induction on the weight; nor does a choice inside a listed subgroup, which
    does not reach every element. Each other choice has a list of exchanges on squares, as for the note clocks, after which the
    kernel follows the four colours and finds four Hamilton cycles. An automorphism is checked on generators only.
  - *Size*: 9 361 lists in all, about a tenth of a second of kernel each; the groups with many lists are cut into several
    files. `scripts/alspach_small_groups.js` finds the lists by a random search and writes the files.
  - *Reach*, in the same four random samples, computed by a program from the conditions of the theorems (not proved): 19 of
    3 000 are left from 9 to 200 elements, 4 of 3 000 from 201 to 500, 7 of 2 500 from 501 to 1 200, and none of 1 500 from
    1 000 to 4 000. That is 30, where 39 were left before.
- **Eight neighbours, an even number of tours: the exact condition on colourings** (`NoCommonColouring.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_evenTours_sum`): the step `y` makes `n >= 4` tours, `n` even, over an odd number
  `M >= 3` of layers, the classes of the subgroup `H` of the six other steps. `FewerTours.lean` and `EvenToursThreeLayers.lean`
  ask that no colouring of `H` with two colours is kept by the first multiple of `y` in `H` and changed by each of the six
  steps, and get it from a step that is twice an element. Here it comes from the condition that is also necessary: one of the
  six is a sum of sums of two of them and of multiples of `y`. Then `H` needs 29 elements and `n < M`, or `6 n + 17` elements.
  - *Example*: in the product of the note clocks of 618 and 2 notes, four steps of orders 309, 206, 206 and 206. The first
    makes 4 tours over 3 layers of 412 places. None of the three others is twice an element, but modulo the multiples of the
    first they are the three elements other than 0 of a group of four, so each is the sum of the two others and of a multiple.
  - *Reach*, computed by a program from the conditions of the theorems (not proved): the four usual samples are unchanged, 30
    left. Of 4 000 choices in groups of 1 200 to 2 500 elements 5 are left where 7 were; with other draws, 13 where 15 were
    of 3 000 from 201 to 500 elements, and 5 where 7 were of 2 500 from 501 to 1 200.
  - *Not covered*: when such a colouring exists, for example two of the three steps in one class modulo the multiples of the
    first. For layers of at most 28 places `OddLayersGroup.lean` adds one exchange, from the last layer back to the first;
    for larger layers this is open here.
  - *When the colouring exists: a pair of edges is enough* (`EvenToursPair.lean`,
    `LayerStages.isHamiltonDecomposableInto_of_even_pair_group`): `n >= 4` tours, `n` even, over an odd number `M >= n - 1` of
    layers of 29 places or more. One of the three Hamilton cycles of the layer passes an edge `u v` and its image by `s`, the
    first multiple of `y` in `H`, the same way round, and `v - u` is no multiple of `y`. That cycle joins two tours at `u v`
    in the gap from the last layer back to the first; its copies stay in one piece because the number of layers is odd
    (`OneEvenStep.lean` proved this for a cycle that is the tour of one step). It joins the other tours in the first gaps, and
    the gaps left are filled two at a time.
  - *What is missing*: three Hamilton cycles of the layer with such a pair. The six-neighbour theorem gives three cycles and
    says nothing of their edges. Smallest case in the samples: the product of the note clocks of 84 and 2 notes, steps
    `(74, 0)`, `(81, 0)`, `(39, 0)`, `(51, 1)`. The first makes 4 tours over 3 layers of 56 places, and the three others
    all change the colour. There `s` is a multiple of each of the three, as in the 12 other sample choices of this kind
    (computed). A cycle made of the tours of one step, joined by exchanges, passes two edges of one tour the same way; to use
    it, the six-neighbour proof must keep track of that cycle.
- **Eight neighbours when some steps are their own opposite**: partly settled. On a note clock this does not happen: it
  has one such element at most, and eight is even. In the other groups a set of eight neighbours may hold two, four, six
  or eight of them (five to eight steps).
  - *Size*, computed (exact numbers of sets, and the share that reaches every element estimated on 300 random sets for each
    group): among the sets of eight neighbours that reach every element, in the groups that are not cyclic, those with such
    steps are 84 % from 9 to 64 elements, 45 % from 65 to 200, 22 % from 201 to 500 and 11 % from 501 to 1 200.
  - *What the theorems above already give.* Most of them choose one step `y` that is not its own opposite and ask nothing
    of that kind of the six others: the theorems stated for a set `S` in `EightNeighbours.lean` (two parts, index of the
    multiples of `y` at most 4, enough classes, order 3 or 4), and the theorems on layers stated for a set `L` of layer
    steps, which only need three Hamilton cycles in the layer; `AlspachSix.isHamiltonDecomposableInto` gives these with
    such steps too. The counts of this page left these sets out; they are counted here for the first time.
  - *Two such steps traded for one of order 4* (`EightNeighboursOwnOpposites.lean`,
    `EightSteps.isHamiltonDecomposableInto_of_two_own_opposites`): **52 elements or more; `a` and `b` are their own
    opposites and neither is in the subgroup that the six other steps generate; `a + b` is not one of the six, nor the
    difference of two of them.** The places `x`, `x + a`, `x + a + b`, `x + b` form a circle of four. In the group
    `Paths.Root (a + b)`, made of the subgroup of the six others and `a + b` with one new element `e` whose double is
    `a + b`, the step `e` goes once round each circle and gives the same graph (`Paths.Root.iso`). There `e` has order 4,
    and the theorem on a step of order 4 applies. The circle of four is the idea of Fan, Lick and Liu (Discrete Math. 158
    (1996), Case 2, p. 56), used for four neighbours in `FourNeighboursAll.lean`; the new group is written out here so
    that the order of `e` is known. Example: the product of note clocks of 30 and 2 notes twice, with the steps (1, 0, 0),
    (7, 0, 0), (11, 0, 0) and the two own-opposite steps (0, 1, 0), (0, 0, 1).
  - *Reach*, computed, not proved, on random sets that reach every element, in groups that are not cyclic (2 000 sets
    from 9 to 200 elements, 1 000 from 201 to 500, 600 from 501 to 1 200; a first count, with the theorems named in the
    two items above only). With two own-opposite steps: the earlier theorems settle 605 of 1 330, 365 of 673 and 240 of
    409; with the trade, 804, 481 and 319 (60 %, 71 % and 78 %). With four: 115 of 380, 87 of 192 and 50 of 117; with
    the trade, 141, 100 and 67. With six: 27 of 290, then none of 135 and of 74.
  - *What is left.* Two such steps when one is in the subgroup of the six others (then no step can be traded); one
    ordinary step over a layer made of six such steps (8 or 16 places in the samples, too small for most of the theorems
    on layers; six neighbours did the same thing with four such steps in `FourOwnOpposites.lean`); eight such steps, where the group has 16 to 256 elements and a finite check would do, as
    `SixOwnOpposites.lean` did for six.
  - *What six neighbours did* (`SixNeighboursAll.lean`): two such steps `a`, `b` make squares `0`, `a`, `a + b`, `b`, as one
    step of order 4 does in another group (`OwnOpposites.lean`), or blocks of two layers of four places
    (`TwoOwnOpposites.lean`); four make layers of 8 or 16 places (`FourOwnOpposites.lean`); six are a finite check
    (`SixOwnOpposites.lean`).
- **Eight neighbours, a step with two tours when the others generate everything** (`EightNeighboursTwoTours.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_two_tours`): the multiples of `y` are a subgroup `E` of index 2; `z` is outside `E`,
  has odd index `g` and order 6 or more; the two other steps are in `E` and generate it. On 30 notes: steps 2, 4, 5 and 6, with
  `y = 2` and `z = 5`. There are no layers here: leave out any step but 5, and the others still reach every note.
  - *Two circles* (`TwoTourStep.lean`): the two other steps split `E` into two Hamilton cycles (four neighbours). Each has its
    copy in `E` and one, moved by `z`, in the other half. So there are three pairs of circles, `y` being the third, and `z` joins
    the two halves, in `g` tours.
  - *Exchanges of squares* (`FreeSquares.lean`): two edges of a pair, one above the other, change places with two edges of `z`.
    Each pair must become one circle, and the `g` tours of `z` one tour.
  - *Which squares* (`TwoCircles.lean`, `TwoTourTree.lean`): the tours of `y` take `g - 2` squares in a row, of two kinds in
    turn; the first cycle takes one, which reaches the one class modulo `z` still missing. These `g - 1` squares lie along a tree
    on the classes, so `z` has one tour. The second cycle takes one square more, between two classes of the same colour. It starts
    in the class where the square of the first cycle starts, at another note. If this fails for three notes of the class, each of
    them asks the two others for edges that they cannot both have. Of three places for the row, one avoids the two notes that are
    left to avoid. The order 6 is used for the three notes and for the three places.
  - *Reach*: 24 726 more choices on note clocks of 9 to 100 notes, 18 849 left. None in the other groups: a cyclic subgroup of
    index 2 and another of odd index make the group cyclic.
  - *Not covered*: `z` of order 4; the two other steps generating only a part of `E`; no step with two tours.
- **Eight neighbours, a step with few, long tours** (`EightNeighboursLongTours.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_long_tours`): `s` makes `d ≥ 3` tours of `m` notes; each of the three other steps
  generates the group together with `s`, and they make `g 0`, `g 1`, `g 2` tours. Two of them may be in one class modulo `s`:
  the earlier theorems on three bundles do not allow that. On 56 notes: steps 7, 2, 4 and 12, with `s = 7`, where 2 and -12 differ
  by twice 7.
  - *Counting*: the bundle of the step `r` needs `g r - 1` exchanges of squares to become one tour, and a tree on the `d` classes has
    `d - 1`. So the sum of the `g r` must be `d + 2`, or a few more with squares that change nothing for `s`.
  - *Growing the tree* (`PlaceSquares.lean`, `GrowSquares.lean`): each step goes round all classes, so from the classes already
    joined, each of the three leads to another one. The square can stand at any note of its class, on a tour not used yet; each
    earlier square of another step takes at most one note away.
  - *One square more* when `d` is odd: the tree colours the classes with two colours; around an odd circle two neighbours have the
    same colour, and a square between them keeps one tour.
  - *Two squares more* (`AbsorbSquares.lean`, `PairOfSquares.lean`): two copies of one square, two notes apart along `s`, and
    between them a square to a third class. The three act on `s` as the first one alone. This is the relation `e f e = e` of
    H. N. V. Temperley and E. H. Lieb (Proc. Roy. Soc. London A 322 (1971) 251–280).
  - *When there is room* (`FewTours.lean`, `LongTours`): a condition on the numbers `d`, `m`, `g r` alone. It holds if the sum is
    `d + 2` or `d + 4`, or, for odd `d`, `d + 3` or `d + 5`, and `m ≥ (d + 3) g r` for each `r`.
  - *Reach*: 2 856 more choices on note clocks of 9 to 100 notes, 15 993 left, the first ones on 56 notes. None in the other groups
    of 9 to 72 elements.
  - *Not covered*: a sum less than `d + 2` or more than `d + 5`; an even `d` with an odd excess, where parity stands in the way of
    this method; short tours; a step that generates only a part of the group together with `s`.
- **Eight neighbours, a step with long tours, any number of tours for the others** (`EightNeighboursStacks.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_stacks` and `..._of_many_tours`): as above, `s` makes `d ≥ 3` tours of `m` notes and
  each of the three others generates the group together with `s`. Their numbers of tours `g r` add up to `d + 2` or more, without
  an upper bound; `d` is odd or the sum is even. On 270 notes: steps 5, 3, 6 and 9, with `s = 5`.
  - *Stacks* (`StackSquares.lean`): take three classes in a row along one step. Squares at an even number of heights in a row
    start in the first class and in the second, in turn. One of the two orders keeps one tour of `s`: for two squares by
    `Strands.one_or_one`, then two at a time by `e f e = e`. A stack of `k` squares joins `k + 1` tours of its step.
  - *Room* (`StackRoom.lean`, `StackTours.lean`, `Stacked`): the three stacks keep apart, and the squares of the tree are put
    around them, each on a tour chosen first. A condition on numbers alone; it holds if `m ≥ (d + 12) g r` for each `r`.
  - *Reach*: little. Nothing on up to 100 notes. Of 60 000 choices drawn at random on 201 to 400 notes, the other theorems left
    0.55 % and now 0.53 %; on 401 to 600 notes, 0.36 % and now 0.34 %. Most choices with room for stacks also have room for the
    theorem on two steps that generate the group, below.
  - *Not covered*: an even `d` with an odd sum; a sum less than `d + 2`; short tours.
- **Eight neighbours, two steps that generate the group, in a large group** (`EightNeighboursHost.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_large`): each step makes at most `t` tours, two of them generate the group, and the
  group has more than `t (12 t + 52)` elements. Nothing else is asked. So for given numbers of tours, only finitely many groups are
  left, if two steps generate. `EightSteps.isHamiltonDecomposableInto_of_room` has finer bounds: `a` and `b` generate the group,
  `c` and `d` generate a subgroup `K`. Its classes lie in `m₂` rows of `m₁`: `a` goes along a row, `b` from row to row. The
  subgroup must be large enough for the numbers of tours (the module has the bounds). Examples the earlier theorems leave: steps 2,
  4, 5 and 16 on 240 notes, one row of two classes; 4, 9, 6 and 30 on 900 notes, two rows of three classes, where only 4 and 9
  generate together and neither meets all the classes.
  - *Hosts*: `a` and `b` give two Hamilton cycles, `c` and `d` two cycles in each class of `K` (four neighbours, known). The cycle
    with most of the edges of step `a` trades some of them with the cycles of the classes, a square at a time, and so joins them.
    Only `2 (m₁ m₂ - 1)` squares are needed.
  - *A trade* (`EdgeColours.lean`): each colour keeps two edges at every note, and two tours of one colour become one. Without
    one of its edges a closed tour still joins the two ends of that edge.
  - *Two trades at once* (`HostLayers.lean`): one trade can cut the host in two. Of two trades in a row, taken in one order or in the
    other, one order keeps it in one piece (`Strands.one_or_one`). At a note `x`, each cycle of the class has two neighbours, and
    they give the two orders. Two gaps between classes are closed together.
  - *An odd number of gaps*: with an even number of classes, one gap is left for each of the two cycles. The other classes are joined
    first, and one class last: one cycle joins it from below, the other from above (`HostWrap.lean`). These are again two trades in a
    row. The cycles must share a step at the two ends of a turn, which fails near the switched squares of `c` and `d` only. The other
    way (`HostTurn.lean`) closes the first gap for both cycles, near `x` and near `x + m₁ a`, by moving an exchange along whole
    strands.
  - *Rows* (`HostGrid.lean`): the cycle of `a` joins the classes of each row, one row after the other. Then the cycle of `b` joins
    the rows. The trades of the first cycle do not cut the strands of the second.
  - *Room*: each pair of trades changes the colours at seven notes in three classes, so what is asked of `K` does not grow with
    `m₁` or `m₂`. A strand that is cut spoils three places: its own and those of its two neighbours in the cycle that is joined.
  - *Reach*: nothing on up to 100 notes, nor in the other groups up to 72 elements. Above that it settles most of what the other
    theorems leave, and more on larger note clocks. Of 12 000 choices of four steps drawn at random, none of which goes all round,
    the other theorems (but for `EightNeighboursStacks.lean`) leave 22 % on 300 notes, 25 % on 600 and 34 % on 2 520; with this one
    8 %, 4 % and 2 % are left.
  - *Not covered*: no two steps that generate (steps with 6, 10, 15 and 30 tours, on any multiple of 30); steps so short that they
    make more tours as the group grows.
  - *Not covered*: a small `K`; no two steps that generate the group, as always when three are needed; an even number of classes or
    rows with one of these differences.
- **Eight neighbours, two crossed pairs in a large group** (`EightNeighboursCrossed.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_crossed_large`): `a` and `b` generate a subgroup `H`, `c` and `d` a subgroup `K`,
  `a` and `b` are not in `K`, `c` and `d` are not in `H`, and the four generate the group. Each step makes at most `t` tours, and
  `H` and `K` have at most `m` classes each. The group has more than `4 m (3 m t + 4 t + 6 m² + 8 m)` elements. So no two steps
  need to generate the group. Nothing is asked of the numbers of classes, even or odd.
  `EightSteps.isHamiltonDecomposableInto_of_crossed` has finer bounds. Example: steps 10, 12, 15 and 45 on every multiple of 180
  from 30 780 notes on.
  - *Start*: `a` and `b` give two cycles in each class of `H`, `c` and `d` two in each class of `K` (four neighbours, known), so no
    colour is one tour yet.
  - *First round* (`StrandTrees.lean`, `ClassOrder.lean`, `StrandRound.lean`): a trade on a square of steps `a` and `c` joins two
    classes of `H` for one colour and two of `K` for the other, and the two joins are chosen on their own, since `H` and `K`
    meet in every class. The classes are numbered so that each but the first has a lower neighbour, along each of the two steps for
    half of them. The colours of `a` and `b` become one tour each, and the two others join the same classes of `K`.
  - *Second round* (`StrandLines.lean`): the colours of `a` and `b` are now hosts. Two trades in a row, in one of the two orders,
    keep a host in one piece, and join two classes for each of the two others, or three for one of them.
  - *Two classes of `H`* (`StrandLevel.lean`): then the two others have joined different classes, and a few pairs of trades make
    them agree first.
  - *Tours told by functions* (`StrandTours.lean`): the tours of a colour are kept as the set of functions with values yes or no
    that do not change along a tour. A trade between two tours halves it.
  - *Reach* (counted with coarser bounds; the finer ones are below, "Short steps"): of 40 000 choices of four steps drawn
    at random, none of which goes all round, the other theorems leave 0.57 % on 30 030 notes, 0.65 % on 55 440 and 0.62 % on
    180 180; with this one 0.48 %, 0.55 % and 0.40 %. On 720 720 notes (30 000 choices), 0.60 % and 0.31 %.
  - *Not covered*: in every way to make two pairs, a step of one pair in the subgroup of the other (steps with 6, 10, 15 and 30
    tours, on any multiple of 30). The next theorem takes these on note clocks.
- **Eight neighbours on a large note clock, whatever the steps** (`EightNeighboursLargeClocks.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_large_note_clock`; for any finite cyclic group,
  `EightSteps.isHamiltonDecomposableInto_of_large_cyclic`): each step makes at most `t` tours, the steps reach all notes, and the note
  clock has more than `54 t² (t + 3)` notes. Nothing else is asked. So for a given `t`, only finitely many note clocks are left. Steps
  that make more tours as the note clock grows are in the next item.
  - *Three cases*: two steps generate the group (above); two crossed pairs (above); or the next theorem.
  - *An odd number of classes* (`EightSteps.isHamiltonDecomposableInto_of_odd_large`, in any finite commutative group): `c` and `d`
    generate a subgroup `K` with an odd number of classes, neither `a` nor `b` is in `K`, and `d` goes through the classes of the
    subgroup `H` of `a` and `b`. The step `c` may be in `H`. Example: steps 6, 10, 15 and 30, on every multiple of 30 from 20 550
    notes on.
  - *Two joins at a time* (`PairJoins.lean`, `OddClasses.lean`): an odd number of classes takes an even number of joins. The colour of
    `d` joins its classes two at a time, along `a` or along `b`. The partner is the colour of `a` or of `b`: as long as it has two
    joins or more to make itself, each trade serves both; when it is one tour, it only helps. If the number of classes of `H` is even,
    one trade with each comes first, at two places chosen so that the rest is still made of pairs. Then the colour of `d` joins
    what is left of the colours of `a` and `b`, and these join the classes for the colour of `c`.
  - *Which pairs* (`StepShapes.lean`): only divisors are left. If `c` is in the subgroup of `a` and `b`, the numbers of classes for the
    three pairs among `a`, `b`, `d` are coprime two by two. So of the subgroups that could serve as `K`, one has an odd number.
  - *Reach*: of the random choices of the previous theorem, 0.44 % are left on 30 030 notes, 0.31 % on 180 180 and 0.18 % on 720 720.
    On 3 603 600 notes (20 000 choices), 0.54 % without this theorem and the previous one, and 0.045 % with them.
- **Eight neighbours, short steps** (`EightNeighboursLargeClocks.lean`, `EightSteps.isHamiltonDecomposableInto_of_orders`): the note
  clock (or finite cyclic group) has more than `336 m³` notes, any two of the steps reach at least one note in `m`, and each step
  comes back after at least `92 m²` times. The steps may make as many tours as they like. With a bound `t` on the numbers of tours,
  `EightSteps.isHamiltonDecomposableInto_of_cyclic` asks for more than `2 m (6 m t + 17 t + 16 m² + 68 m)` notes.
  - *How*: the two previous theorems, with a finer count of the *spoiled places*, where a trade cannot go because an earlier
    exchange was too near (`Few` and `Can` in `StrandWeb.lean`). They are counted for each colour on its own: a switched square of
    `a` and `b` spoils nothing for the colours of `c` and `d`. And they are counted in one class of `H ∩ K`, of `H` or of `K`, since
    a trade looks for its place in one class (`bill` in `CrossedPairs.lean`).
  - *Reach*: of 40 000 choices of four steps drawn at random, none of which goes all round, the theorems left 161 on 30 030 notes,
    192 on 55 440, 113 on 180 180 and 65 on 720 720. With the finer count 91, 126, 56 and 25 are left. On 5 040 notes it settles
    one choice of 398.
  - *Not covered*: steps that come back after few times compared with the numbers of classes, such as many steps of order 16, 36,
    1 260 and 1 260 on 5 040 notes.
- **Eight neighbours, two pairs with two classes each** (`PairedSteps.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_index_two`): `a` and `b` generate a subgroup `H` with two classes, `c` and `d` a
  subgroup `L` with two classes, and the four steps generate the group. Nothing is asked of the size. The smallest example has
  16 elements: triples modulo 4, 2 and 2, steps (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1).
  - *One trade for both pairs* (`PairedLayers.lean`): `a` and `b` give two cycles in each class of `H`, `c` and `d` two in each class
    of `L`. A trade on a square of one edge of each pair joins two classes of `H` for one colour, and two classes of `L` for the
    other. With as many classes on both sides, two trades for each new class are enough. No long cycle is needed at the start.
  - *Crossing* (`SwitchedCrossing.lean`): with two classes, either some step has both colours on its way out of `H ∩ L`, or each
    colour has all the edges of one step. If two colours of each pair share the same step, one of the two ways to match the colours
    gives both trades. If not, going along `b` or along `-b` does.
  - *Reach*: 24 543 more choices in the other groups of 9 to 72 elements, 53 641 left. No two steps generate the group in 24 829 of
    those left before, and this settles 14 047 of them. None on note clocks, which have only one subgroup with two classes.
  - *More classes*: the same steps work for any equal number of classes when both colours cross between enough classes. By
    computer, such cycles were found in all but 9 of the 318 pieces needed up to 72 elements, which would settle 6 842 more.
    There is no proof for every size.
- **Eight neighbours, two generating steps with two tours each** (`PairedGenerators.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_tours`): `a` and `b` generate the group, the multiples of each have two classes, `c` and
  `d` generate a subgroup `L` with two classes, and neither `a` nor `b` is in `L`. Nothing is asked of the size. The smallest example
  has 12 elements: pairs modulo 6 and 2, steps (1, 0), (1, 1), (2, 0), (2, 1).
  - *Start*: one colour has all the edges of step `a`, another all those of step `b`, so two tours each; `c` and `d` give two cycles
    in each class of `L`. Each long colour trades once, with one colour of `L`, and both become one tour
    (`exists_one_of_squares`). The trades exist by the crossing argument of the previous theorem.
  - *Reach*: 10 349 more choices in the other groups of 9 to 72 elements, 43 292 left. None on note clocks, for the same reason.
  - *Not covered*: the same shape when `a` or `b` makes four tours or more; the next theorem takes a part of it.
- **Eight neighbours, two generating steps with as many tours each** (`EqualTours.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_equal_tours`): `a` and `b` generate the group, the multiples of each have `m` classes,
  `m ≥ 4`, `c` and `d` generate a subgroup `L` with two classes, `b` is not in `L`, and `4 b ≠ 0`. If `a` is not in `L` either, `c` or
  `d` must join two classes of the multiples of `a` that are not neighbours along `b`. The smallest example has 32 elements: pairs
  modulo 8 and 4, steps (1, 1), (1, 0), (0, 1), (2, 0).
  - *First exchanges* (`TwoParts.lean`): `m - 2` squares of `a` and `b`, each in its own gap between classes, for `a` and for `b`.
    Each of the two colours is then in two parts.
  - *Last two*: each of these colours trades once with a colour of `L`, along the step `b`.
  - *Two chosen edges* (`TwoEdges.lean`, `ColourSwitch.splits_cross`, `ColourSwitch.splits_of_not_plain`): two different edges of
    the graph of two steps can be put in different cycles of a split into two Hamilton cycles. This is proved except for two edges
    of the same step when each step generates the group alone. The pattern of the four-neighbour theorem does not repeat itself, so a move of it
    does this.
  - *Reach*: 9 476 more choices in the other groups of 9 to 72 elements, 33 816 left. None on note clocks, where two steps that
    generate have numbers of tours without a common divisor.
  - *Not covered*: different numbers of tours for `a` and `b`; the next theorem takes a part of it.
- **Eight neighbours, two generating steps with even numbers of tours** (`EvenTours.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_even_tours`): `a` and `b` generate the group, the multiples of each have an even number
  of classes, `c` and `d` generate a subgroup `L` with two classes, neither `a` nor `b` is in `L`, and `c` is made of `2 a` and `2 b`.
  The smallest example has 24 elements: pairs modulo 12 and 2, steps (1, 0), (2, 1), (4, 0), (1, 1).
  - *Start*: the two Hamilton cycles of `a` and `b` (four neighbours), and two cycles in each class of `L`.
  - *Two trades that keep a tour whole* (`SameWay.lean`, `ColourSwitch.keep_switched`): each long cycle trades once with a colour of
    `L`. The colour of `L` becomes one tour. The long cycle stays one tour because it runs along the two edges it gives in the same
    way: with an even number of classes, its edges of step `a` go forward in every other class of the multiples of `a`, and backward
    in the others.
  - *Reach*: 6 446 more choices in the other groups of 9 to 72 elements, 27 370 left. None on note clocks, where two steps that
    generate cannot both make an even number of tours.
  - *Not covered*: `a` or `b` in `L`; an odd number of tours, where the direction of the edges depends on the switches.
- **Eight neighbours on every note clock of at most 100 notes** (`EightNeighboursClocks.lean`,
  `EightSteps.isHamiltonDecomposableInto_of_note_clock`; `..._of_small_cyclic_group` for cyclic groups): nothing is asked of the
  steps, only that they reach all notes. This is a finite check, not a proof for every size.
  - *What is checked* (`ClockSquares.lean`): multiplication by a unit brings one step to a divisor `d` of the number of notes, with
    `d` smallest. The kernel goes through the three other steps. It leaves out those that split into two pairs which each reach all
    notes, since a theorem for every size settles them. For the others it reads a list.
  - *A list is short*: start with one colour for each step, and exchange two colours on some squares, about 17 for one choice. The
    kernel follows the four walks that come out and checks that each meets all notes once and that no edge is used twice.
  - *How the lists were found*: by a random search (`scripts/alspach_note_clocks.py`, `.c`). With squares that never share an edge
    the search always succeeded, on 9 821 choices; 11 873 others are multiples of these by a unit.
  - *Reach*: the 15 993 choices on 9 to 100 notes that the theorems above left. None is left there.
  - *Not covered*: note clocks of 101 to 1 440 notes: see *Eight neighbours on every note clock*.
- **The small groups**, by computer: the theorems above except the last nine leave 19 choices in 5 groups up to 16 elements, 7 up to
  symmetry of the group; 450 in 14 groups up to 24 elements, 97 up to symmetry; 3 356 in 26 groups up to 32 elements, 223 up to
  symmetry. Steps equal to their own opposite are not counted. A list of small groups alone would not finish the
  problem: sets where any three steps generate are left too, and steps that make many tours of few layers, in groups of any size.
- **What the choices left have in common**, by computer, up to 72 elements. Other ways to use the steps were tried for each
  choice: (a) layers with enough gaps to join all tours; (b) three steps that still give six different neighbours modulo the
  multiples of the fourth, so that cycles could be lifted; (c) a step whose multiples meet the subgroup of the others only
  in 0; (d) two pairs of steps whose subgroups meet only in 0. None of these is a theorem here for eight neighbours; they
  say where one could work. They were counted before the theorem on index 3 and the ones after it.
  - *Note clocks*: of 21 360 left, 5 330 fit none of the four. The smallest are on 20 notes: steps 2, 4, 5, 6; 2, 4, 5, 8;
    2, 5, 6, 8; 4, 5, 6, 8.
  - *Other groups*: of 235 473 left, 59 654 fit none. The smallest is in the group of pairs `(i, j)`, `i` modulo 6 and `j`
    modulo 2: steps (1, 0), (1, 1), (2, 0), (2, 1), now settled by `PairedGenerators.lean`.
- **Six neighbours, one step all round** (`DeanSix.lean`, `isHamiltonDecomposableInto_of_generator`):
  `c` generates the group; nothing is asked of `a` and `b` together. This is Dean 2006, Main Theorem
  p. 331, by his construction: the multiples of `a` and `b` cut the group into layers, each split into
  two tours (four neighbours), and the layers are joined by exchanges along a W-path, a path
  of four edges that uses both colours (`WPath.lean`, `Layers.lean`). The easier case where `a` and `b`
  generate the group together is `SixNeighbours.lean`, `isHamiltonDecomposableInto_three`.
- **Tonnetz steps** (`isHamiltonDecomposableInto_tonnetz`): `a`, `b`, `a + b`, one of them going all
  round. So on every note clock with a prime number of notes (19 or 31, say), and for steps 3, 4 and 7 on
  the 12 notes and on every note clock of at least 15 notes that is not a multiple of 42.
- **Two families with no step that goes all round** (`MusicConjectures/Paths/WindowTours.lean`): steps 2,
  3, 6 on `6m` notes for `m ≥ 3`, and steps 3, 4, 6 on `12m` notes for `m ≥ 2`. Colour each edge by
  its step and change the colour of a few edges that start in a window of the first places;
  `Pattern.isHamiltonDecomposableInto` proves that one check on `n` notes settles every longer note clock
  whose extra notes are a common multiple of the steps. On up to 60 notes, neither family is covered by
  the refereed theorems compared here. Up to 31 notes there is the computation reported by Bryant and
  Dean, and the first preprint above, unconfirmed, claims every case with 6 neighbours.
- **54 more such families, by computer** (`scripts/alspach_families.py`, patterns in
  `scripts/alspach_patterns.json`): together they contain, up to multiplication of the steps by a unit,
  all 79 cases of the table below. Lean has no file for them: `EvenNoteClock.lean` proves every choice of
  three steps on every note clock.

- **Every layout on up to 36 notes** (`MusicConjectures/Paths/AllLayouts.lean`,
  `layouts_le_thirtySix`): any three steps with six different neighbours that together reach every
  note. `layouts_12` and `layouts_24` are the cases of 12 and 24 notes. A step going all round is Dean's
  theorem; for the 77 other choices, up to a unit, the kernel checks three tours each
  (`Layouts1.lean` to `6`, `scripts/alspach_layouts.py`). The same up to 48 notes would take 200
  certificates, up to 60 notes 440.
- **Steps `a`, `b`, `2b` with `b` of order 6, on any number of notes** (`SixLayers.lean`,
  `isHamiltonDecomposableInto_of_order_six`; on a note clock, steps `a`, `x`, `2x` on `6x` notes with `a`
  and `x` without a common factor). The multiples of `b` make layers of 6 notes; the exchanges
  between layers repeat every second layer. No step needs to go all round.
- **Layers of any size** (`AnyLayers.lean`, `isHamiltonDecomposableInto_of_layers`, for any finite
  commutative group). Two of the steps, `b` and `c`, reach a subgroup `H` of 17 elements or more with
  `x ≥ 3` classes, the layers. The steps `a` alone make `g` tours, one for each
  class of `x a` in `H`. If `g` is odd and `g ≤ x`, or if `g < x` and no homomorphism from `H` to `ZMod 2` sends `b`, `c` to
  1 and `x a` to 0, there are three tours. On a note clock of `x N` notes with steps `a`, `x p`, `x q`:
  `g = gcd(a, N)`, and it is enough that `p` or `q` is even (`isHamiltonDecomposableInto_clock`).
  - The proof is ours, on top of Dean's layers: exchanges first merge the tours of `a`; then the gaps
    are filled two at a time, because for three notes in a row on a tour one of the two orders of
    exchange always keeps one tour (`Strands.one_or_one`). Any two tours of a layer serve.
- **An exchange in the last gap** (`WrapLayers.lean`, `isHamiltonDecomposableInto_of_layers_wrap`, for
  any finite commutative group). An odd number `x ≥ 3` of layers of 17 elements or more, where parity
  stops the exchanges above: one exchange more, from the last layer back to the first, gives three
  tours. It needs `b` and `c` to have odd index in `H`, and `g ≤ x + 1` even. `ColumnTours.lean` and
  `TourDirection.lean` build the tour of a layer that runs two edges, `x a` apart, the same way.
- **More tours than layers** (`DoubleLayers.lean`, `isHamiltonDecomposableInto_of_layers_double`, for any
  finite commutative group). Two merges in one gap: `g ≤ 2x - 1` odd with `x a` of order 3 or more, or
  `g ≤ 2x - 2` even, without the parity obstruction, with `x a` of order 5 or more.
- **Small layers** (`SmallLayers.lean`, `isHamiltonDecomposableInto_clock_small`, note clocks only). Layers
  of 5 to 16 notes, `x ≥ 3` of them, and `g ≤ 2x - 1`. Cut open, the steps `a` have `2N` ends joined in
  pairs. A block of two gaps that leaves the pairs as they are can be repeated without end, so one
  certificate serves all numbers of layers of the same parity (`LayerBases.lean`). The kernel checks
  233 certificates (`SmallLayers1.lean` to `4`, `scripts/alspach_small_layers.py`).
- **As many layers as tours** (`isHamiltonDecomposableInto_clock_le`): steps `a`, `x p`, `x q` on `x N` notes,
  any `N`, `x ≥ 3`, `gcd(a, N) ≤ x`.
- **Six neighbours on any note clock** (`EvenNoteClock.lean`, `isHamiltonDecomposableInto_of_six`). For
  natural numbers `n`, `a`, `b`, `c` with `a`, `b`, `c` all different, `0 < a`, `2a < n` and the same for `b` and `c`, and
  `gcd(a, b, c, n) = 1`: `circulantGraph {a, b, c}` on `ZMod n` splits into three Hamilton cycles.
  `isHamiltonDecomposableInto_of_sixSteps` says it for elements of `ZMod n`: `±a`, `±b`, `±c` six different
  elements that generate. No other hypothesis; axioms `propext`, `Classical.choice`, `Quot.sound`.
  `exists_three_hamiltonian_cycles` (`SixWalks.lean`) states it with Mathlib's notions only: three
  Hamiltonian cycles as closed walks, no edge on two of them, every edge on one.
  - *An independent check.* `scripts/alspach_audit.py` follows the cases of the proof without reading Lean: up to 160 notes
    each of the 2 945 074 choices falls in one. For examples of each case it builds three tours, by lifting and exchanges
    where the proof does (places searched at random), and checks them from scratch.
  - *What is known.* For an odd `n` this is Dean 2007. For an even `n` the published pieces are Dean 2006 and
    Westlund 2012 and 2014 (the join is in the item on `NoteClockSix.lean` below, and for the rest the
    theorems on layers here). The preprint of Peng and Wu above claims the wider statement, for every finite
    commutative group, and is unconfirmed; Bryant and Dean report the computation up to 31 vertices. The
    proof here is ours.
  - *An even `n` and a step `s` with `d ≥ 4` tours*, `d` dividing neither `2r` nor `2t`. The parities decide which
    exchanges join the two bundles of the item below.
    - `s` odd: `LiftedEven.lean` (`r` and `t` even, `d ≥ 3`), `LiftedParity.lean` (one of them even, `d ≥ 5`; none,
      `d ≥ 7`).
    - `s` even, so `d` even. On the notes, a labelling modulo 2 that goes up by one with `s` shows that the
      shifts of the two bundles add up to `r + t` modulo 2, however the edges are shared
      (`ShiftParity.lean`). So with tours of `s` of even length, one bundle has an odd number of tours if `r` and
      `t` have different parities (`LiftedLong.lean`, `d ≥ 6`). If both are odd, the sharing can be chosen so that
      both bundles have an odd number (`OddSplit.lean`); then the gaps to fill are odd in number, and one exchange
      stands alone, the first or the last (`LiftedTwoOdd.lean`, `d ≥ 8`; the lone exchange is Liu's, 2003, as
      quoted by Westlund 2014, Theorem 4.8 p. 121). `LiftedEvenIndex.lean` puts these together.
    - `d` divides `r - t` or `r + t`: both steps go through the classes in the same order (`LiftedSameClass.lean`,
      `d ≥ 6`).
    - What is left has `d` = 4, 5 or 6. Then another step carries the exchanges, or `r` and `t` have a common factor
      `x ≥ 3` with `n` and the theorems on layers apply, but for steps 5, 6 and 10, 20 or 40 on 90 notes (up to a unit):
      three tours each, checked by the kernel (`NinetyLayouts.lean`).
- **Six neighbours on any note clock with an odd number of notes** (`OddNoteClock.lean`,
  `isHamiltonDecomposableInto_of_odd`). Three steps `a`, `b`, `c`, all different, with `0 < a`, `2a < n` and
  the same for `b` and `c`, and `gcd(a, b, c, n) = 1`, `n` odd: three tours. This is Dean 2007, p. 92, with a
  proof of our own. `isHamiltonDecomposableInto_of_not_even` puts it together with the next item: only `h4`
  with an even `n` is left out, and the item above settles it.
  - *The new part* (`LiftedOdd.lean`, `isHamiltonDecomposableInto_of_odd_index`), in any finite commutative
    group: `s` has odd order, its multiples have odd index `d ≥ 7`, `r` and `t` are not among them, `r ≠ ±t`,
    and the three generate the group. For `d ≥ 9` it is a case of Fan, Lick and Liu 1996, Theorem 3.15 p. 60;
    for groups of odd order, of Westlund, Liu and Kreher 2009.
  - *Why.* Modulo `s`, the edges of `r` and `t` make two Hamilton cycles of `d` classes (`FourNeighbours.lean`;
    one tour walked twice when `r = ±t` there). Each lifts to a bundle of `2k + 1` tours. If a bundle is one
    tour, the other and `s` have four neighbours, and the same theorem splits them. If not, exchange edges
    with those of `s` (`LiftedTours.lean`): in two gaps next to each other at the heights 0, 2, … and 1, 3, …,
    which joins the bundle, then in the other gaps in pairs, one undoing what the other does
    (`LiftedRows.lean`). The second bundle needs only its two gaps. The `d` tours of `s` become one
    (`LiftedColumns.lean`) when three classes in a row of one cycle lie well in the other. Since `d` is odd,
    the steps of one cycle read in the other cannot be even and odd in turn all the way round, and that gives
    the three classes (`LiftedChoice.lean`).
  - *The rest.* When no step has `d ≥ 7` as above, two steps have a common factor `x ≥ 3` with `n` and the third
    makes at most `2x - 1` tours: the theorems on layers.
- **Six neighbours on any note clock, but for one case** (`IndexTwoNoteClock.lean`,
  `isHamiltonDecomposableInto_of_not_index_four`). The statement of the next item without `h2`: if a step
  alone reaches every second note and the two others together reach every note, there are three tours
  (`IndexTwo.isHamiltonDecomposableInto_natCast`). This is Westlund 2012 on note clocks, with our own proof.
  Two tours share the edges of `r` and `t`. In one of them, find an edge from an even to an odd note that
  `s` moves to an edge passed the same way round, and exchange these two edges with the two edges `s`
  between them: the two tours of `s` become one, and the other stays one. If there were no such edge, `s`
  would turn the direction of every edge, and going on by `s` leads back after an odd number of turns
  (`IndexTwoColumns.lean`). When that count does not apply, a direct look at the tour finds the edge
  (`IndexTwoRows.lean`). In a finite commutative group, `IndexTwo.isHamiltonDecomposableInto` asks more than
  Westlund 2012: a step `r` or `t` that is not a multiple of `s` must make an odd number of tours, and
  the group must not have 12 elements. On note clocks the first always holds, and 12 notes are in
  `AllLayouts.lean`. The item below drops both conditions.
- **A step of index 2 in any finite commutative group** (`IndexTwoGroups.lean`,
  `IndexTwo.isHamiltonDecomposableInto_of_index_two`). `±s`, `±a`, `±b` are six different elements, `s`
  alone makes two tours, `a` and `b` generate the group: three Hamilton cycles, unless `a` alone and `b`
  alone make two tours each as well (then `IndexTwoAll.lean` settles it, below). This is Westlund 2012, Main result p. 3229, but for the case left
  out, with our own proof; the preprint of Peng and Wu above claims all of it, and is unconfirmed.
  - *What was missing* (`IndexTwoEven.lean`, `hasCross_of_even`): `a` and `b` both make an even number of
    tours, one of them 4 or more. Then the switches of `FourNeighbours.lean` never give the exchange.
    Each of the two tours that share out the edges of `a` and `b` runs along its step where a
    homomorphism to `ZMod 2` is 0 and against it where it is 1, whatever squares are switched
    (`IndexTwoPairs.lean`, `dir_of_next`), and with those switches `s` turns every edge.
  - *What works.* Two switched squares `s` apart, if only one of `a` and `b` leaves the multiples of `s`;
    `s + b` or `s - b` apart, if both do. Zigzags and a staircase fill all gaps between the columns but
    two. A switch at the height that this asks for cuts the tour across the columns in two parts, and a
    switch in the last gap, where the parts meet, joins them again (`exists_two_switches`).
  - *Count* (`scripts/alspach_index_two.py 72`). Of the 48 648 choices of three steps on products of two
    note clocks up to 72 elements, 4 235 are in the case that was missing; the script builds the two
    tours and finds the exchange for each.
- **Three steps of index 2, in any finite commutative group** (`IndexTwoAll.lean`,
  `IndexTwo.isHamiltonDecomposableInto_of_three`). Each of `s`, `a`, `b` alone makes two tours, `b` is not a multiple of
  `a`, and the six neighbours are different: three Hamilton cycles. This is the case that the item above leaves out, so with it all of
  Westlund 2012, Main result p. 3229, is in Lean, with our own proof. The colours of `a` and `b` are exchanged on three
  squares, and one exchange with `s` joins its two tours.
- **A step of odd order, in any finite commutative group** (`LiftedOddOrder.lean`,
  `LiftedTours.isHamiltonDecomposableInto_of_step_odd_order` and `..._same`). `s ≠ 0` has odd order; its index is 7 or more and
  `r`, `-r`, `t`, `-t` are different modulo `s`, or its index is 6 or more and `r = ±t` modulo `s`. Three Hamilton cycles. Each
  bundle then has an odd number of tours, so no parity stands in the way. For a group of even order the first is a case of
  Westlund 2014, Theorem 3.4 p. 119, with our own proof. The unconfirmed preprint claims both items.
- **A step of even order and even index beside a step of odd index, in any finite commutative group**
  (`LiftedOddStep.lean`, `LiftedTours.isHamiltonDecomposableInto_of_even_order`). `s` has even order and its
  multiples have even index 8 or more, the multiples of `r` have odd index, `r`, `-r`, `t`, `-t` are
  different modulo `s`, and the three generate the group: three Hamilton cycles. This is a case of
  Westlund 2014, Theorem 3.4 p. 119, with our own proof; the preprint of Peng and Wu above claims all of it,
  and is unconfirmed.
  - *Why.* The exchanges of the two items on even `n` need one bundle whose shift is odd. The bundle of the
    colour of `r` always has one, whatever squares are switched: with an even shift, a labelling modulo 2 that
    goes up with `s` could be constant on it, and its changes along `r` would add up to 0; but they add up
    to 1 round each of an odd number of cosets.
  - *What it covers.* With `s` as above, some step has odd index exactly when the elements whose order is a
    power of 2 form a cyclic group.
  - *Count* (`scripts/alspach_even_order.py 72`): 1 476 of the same 48 648 choices, none of them covered by
    the theorem on a step of index 2, or by those on a step of odd order or a step that generates.
- **A step of even order and even index, by one straight zigzag** (`LiftedStraight.lean`,
  `LiftedTours.isHamiltonDecomposableInto_of_straight`), in any finite commutative group, with no step of odd
  index needed. `s` is as in the item above, and `r`, `-r`, `t`, `-t` are different modulo `s`. Let `g = r + t`,
  and let `k` be the index of the subgroup `D` of `s` and `g`. If `k r - g` with `s`, and `k t - g` with `s`,
  give all of `D`, and the first tour below has an odd shift: three Hamilton cycles. Also a case of Westlund
  2014, Theorem 3.4 p. 119, with our own proof, and also claimed by the unconfirmed preprint.
  - *Why.* Switching squares, as in `FourNeighbours.lean`, cannot give an odd shift when no step has odd
    index: round a square the changes of a labelling modulo 2 add up to 0, so no switch changes the parity of
    a shift, and it stays that of the multiples of `r`, which is even. Exchange the two colours along the
    zigzag `r`, `t`, `r`, `t`, … through `D` instead. The two bundles then have a formula: the place `i` is
    `(i + 1) r - ⌊i/k⌋ g` in one and `i t - ⌊i/k⌋ g` in the other.
  - *Count* (the same script): no step of odd index and none of the theorems named above, 10 564 choices. For
    3 766 of them an odd shift is not excluded, and the straight zigzag settles 2 014; the script walks both
    tours.
- **A step of even order and even index, the classes not bipartite** (`LiftedOddRing.lean`,
  `LiftedTours.isHamiltonDecomposableInto_of_not_bipartite`), in any finite commutative group. `s` has even
  order 6 or more and even index 8 or more, `r`, `-r`, `t`, `-t` are different modulo `s`, the three generate
  the group, and no homomorphism to `ZMod 2` sends `s` to 0 and both `r` and `t` to 1: three Hamilton cycles.
  Nothing is asked of the shifts, which can both be even. Also a case of Westlund 2014, Theorem 3.4 p. 119,
  with our own proof, and also claimed by the unconfirmed preprint.
  - *Why it was missing.* When both shifts are even and the graph of the classes modulo `s` is bipartite, all the
    closed tours can be directed so that every exchange with `s` keeps the directions, and the count of tours
    then has the wrong parity (as in "Parity, and one exchange more" below). When that graph is not bipartite, some
    edge of the second tour joins two places of the first an even number of steps apart, and the directions
    do not fit there.
  - *What works.* Each tour gives away one whole gap, as for an odd number of classes (`LiftedZigzag.lean`). The
    first also makes one exchange in every other gap but one. The columns of `s` are then joined in a ring with
    an odd number of columns. Each is two arcs, which trade places from one column to the next, so an odd
    ring makes one tour (`OddRingRows.lean`). The heights are 0 and 1 in turn, but 0, 2, 1, 3 at the place
    where the second tour comes in; this is where the order 6 is used.
  - *Count* (`scripts/alspach_even_order.py 72`): 4 848 of the 10 564 choices of the item above, 4 032 of them
    not settled by the straight zigzag. The script also draws the exchanges on 150 small grids.
- **A step of even order and even index, the classes bipartite too** (`LiftedParallel.lean`,
  `LiftedTours.isHamiltonDecomposableInto_of_even_order_index`), in any finite commutative group. `s` has even order and
  even index 8 or more, `r`, `-r`, `t`, `-t` are different modulo `s`, and the three generate the group. Three Hamilton
  cycles, whatever the size, when the order of `s` is 6 or more; and when it is 4, if a homomorphism to `ZMod 2` sends `s`
  to 0 and both `r` and `t` to 1. Nothing is asked of the shifts. A case of Westlund 2014, Theorem 3.4 p. 119, with our own
  proof, and also claimed by the unconfirmed preprint.
  - *Why it was missing.* Both shifts even and the classes bipartite: exchanges of squares with `s` alone have the wrong
    parity (on paper).
  - *What works.* **One** whole gap, given by the first tour only. It is not made of squares, so the parity does not hold any
    more. The exchange of a whole gap, and an exchange between two columns that run the same way, are the method of Liu 2003,
    Lemma 3.18, as quoted by Westlund (Theorem 5.9 p. 123). The choice of the other exchanges is ours: pairs of them on the
    first tour, and on the second a block about one class and a lone one that joins the class after it.
  - *Why it is one tour of `s`.* Label the places so that the label is kept along the edges. The changes of the label up each
    column, added with signs, give zero at the lone exchange, and then no label changes (`ParallelRows.lean`, `ParallelColumns.lean`).
  - *Count* (`scripts/alspach_lattices.py 8 160`): with this theorem, the choices settled by patterns alone went from 124 to 18.
- **The same with a step of order 4** (`LiftedOrderFour.lean`, `LiftedTours.isHamiltonDecomposableInto_of_even_order_even_index`), in any
  finite commutative group. `s` has even order 4 or more and even index 8 or more, `r`, `-r`, `t`, `-t` are different modulo
  `s`, and the three generate the group: three Hamilton cycles. Nothing is asked of the shifts, nor of the graph of the classes.
  A case of Westlund 2014, Theorem 3.4 p. 119, with our own proof, and also claimed by the unconfirmed preprint.
  - *A picture for the tour of `s`.* Take the columns as points, the column 0 being also the last one, and the exchanges as
    lines between them. If the lines join all the points and make one cycle, of odd length, the columns are one tour: the changes of
    a label at the two exchanges of a column are opposite, so round an odd cycle each is its own opposite, and is 0.
  - *The rule.* The first tour gives its last gap away whole and makes pairs of exchanges. The second makes one exchange from the
    column 0 to a column of odd number, which closes the odd cycle. When its shift is 0 modulo 4 it needs two more: from the columns 1
    and 2, which hang by one line each. An edge of odd length always exists, so the classes need not be bipartite.
  - *Heights.* With 4 heights there is little room. That they can be chosen is a finite check, on heights modulo 4 and on which columns are
    next to which, done by the kernel (`fits_check`).
  - *Count*: with this theorem no choice in a product of two note clocks up to 240 elements rests on a pattern alone.
- **A step of index 6, of any order** (`LiftedIndexSix.lean`, `LiftedTours.isHamiltonDecomposableInto_of_index_six`), in any finite commutative
  group, with `r`, `-r`, `t`, `-t` different modulo `s`: three Hamilton cycles. A case of Westlund 2014, Theorem 3.4 p. 119, with our own proof, and
  also claimed by the unconfirmed preprint.
  - The classes modulo `s` are `ZMod 6`, and up to signs and order `r` is 1 and `t` is 2. So `6 r = a s`, `t = 2 r + b s`: the order of `s`, `a` and `b` say all.
  - The cycles `0 2 3 4 5 1` and `0 5 3 1 2 4` share out the edges between classes. The first climbs `a + 2 b`, the second 0.
  - `s` of even order: if `a` is odd, one shift is odd and the other even, and `LiftedLong.lean` ends the proof. If `a` is even, one square is enough
    (`LiftedOneSide.lean`, `LiftedOddLines.lean`).
  - `s` of odd order: the second tour goes through three given columns in two ways, whose ends are `b` and `-b` apart. Modulo an odd number one of the
    two is even, and then the exchanges fit.
  - **Together** (`isHamiltonDecomposableInto_of_even_index_six_le`): every step of even index 6 or more serves, of any order, when neither `2 r` nor `2 t` is a
    multiple of `s`.
- **A step of index 4, of any order** (`LiftedIndexFour.lean`, `LiftedTours.isHamiltonDecomposableInto_of_same_class_four` and
  `..._of_opposite_class_four`), in any finite commutative group, with `r - t` or `r + t` a multiple of `s`, `s` of order 3 or more, and `±s`, `±r`, `±t`
  six different elements that generate the group: three Hamilton cycles. The unconfirmed preprint claims it too.
  - `4 r = a s` and `t = r + b s`. The first tour takes `t` in every second gap, or in one gap of four, and the second takes the others. The shifts are
    `a + 2 b` twice, or `a + b` and `a + 3 b`. If the order `m` of `s` is odd, or `a` and `b` are not both even, one of the two ways gives shifts that are not
    multiples of `m`, with an odd greatest common divisor. If `m`, `a` and `b` are even, `LiftedSameClassEven.lean` ends the proof.
  - *One rule for the exchanges.* The larger bundle makes a block in the gaps 0 and 1, from the height 0, and one exchange more in the gap 3. The other
    makes a block in the gaps 2 and 3, from the height 0 too. The single exchange arrives in the column 0 just below the block of the second
    tour. Exchanging the two tours or starting one gap later changes the sign of `b`, and one of the two signs always leaves room.
  - *Why it is one tour of `s`.* The two blocks alone leave two pieces. The single exchange has an end in each piece, on both sides of one cut
    (`four_columns`).
  - **Together** (`isHamiltonDecomposableInto_of_even_index_four_le`): every step of even index 4 or more serves, of any order, when neither `2 r` nor `2 t`
    is a multiple of `s`.
  - *Count* (non-cyclic groups up to 200 elements): of the choices that in print rest on Westlund 2014 alone, those that Lean had only under conditions
    on numbers go from 378 to 39, all with steps of index 5. `LiftedIndexFive.lean`, next, proves these too.
- **A step of index 5, of any order** (`LiftedIndexFive.lean`, `LiftedTours.isHamiltonDecomposableInto_of_index_five`), in any finite commutative group,
  with `2 s ≠ 0`, `r` and `t` not multiples of `s`, `r ≠ t` and `r + t ≠ 0`: three Hamilton cycles. The unconfirmed preprint claims it too.
  - `5 r = a s` and `t = l r + w s`, where `l` is 1 or 2 up to signs. When `l = 1`, or when the tours of `t` can be chosen freely, the rule of `LiftedOdd.lean` for
    index 7 or more works at index 5 as it is.
  - *Otherwise the second tour goes two columns at a time.* Two blocks share their middle column, and their windows of heights do not meet, because each number
    of tours is at most half the order of `s` when neither shift is a multiple of that order.
  - *When `5 r = 0` and `s` has odd order*, tours through the classes in the orders 0, 1, 2, 4, 3 and 0, 2, 3, 1, 4 have the shifts `2 w` and `-w`. If `w s = 0`, the
    graph is that of a cycle times the complete graph on five elements, which `SmallLayersGroup.lean` settles.
  - *Check by computer before the proof*: the rule gives three single tours in the 15 655 cases tried, for orders 3 to 33, but in the 16 of the last kind.
  - **Together** (`isHamiltonDecomposableInto_of_index_four_le`): **every step of index 4 or more serves, even or odd, of any order, when `2 s ≠ 0`, neither `2 r` nor `2 t` is a
    multiple of `s`, `r ≠ t`, `r + t ≠ 0`, and the three generate the group.** For an odd index 5 or more (`..._of_odd_index_five_le`), it is enough that `r` and `t` are not multiples of `s`.
  - *Count* (non-cyclic groups up to 200 elements): 9 862 choices rest in print on Westlund 2014 alone, and 697 on the 2009 paper of Westlund, Liu and Kreher alone (Discrete
    Math. 309, 5106–5110, Main Theorem p. 5107: every group of odd order). Lean now proves all of them with no condition on numbers.
- **A step of index 2 with another among its multiples** (`IndexTwoBeside.lean`, `IndexTwo.isHamiltonDecomposableInto_of_mem`), in any finite commutative group: `±a`, `±b`, `±c` are six
  different elements that generate it, `a` has index 2 and `c` is a multiple of `a`. Three Hamilton cycles, with no other condition.
  - The classes of the subgroup of `b` and `c` are layers. In a layer the multiples of `a` are one half, so `a` makes two tours, and `c` is in that half, so no parity stands in the way. The
    theorems on layers then apply, whatever the size. For two layers of 6 to 18 places, the group is `ZMod 2 × ZMod (2 r)` with `r` from 3 to 9: 46 patterns
    (`TwoLayerSheets.lean`, `scripts/alspach_two_layers.py`).
  - *Count* (non-cyclic groups up to 200 elements): 6 500 choices were proved only under conditions on numbers. This theorem takes 4 504 of them; 1 996 are left. In those, by the
    constructions of the unconfirmed preprint: 824 have a step of index 2 with neither of the others among its multiples, 571 a step of index 3, 449 a step of index 4, and 152 only
    a layer of 16 places or fewer.
  - *Index 3, by the switching of the 2009 paper* (p. 5109, for odd order with both others of index 3): two pairs of exchanges on the same three classes, at heights that do not meet. Tried by
    computer on the choices left that have a step of index 3 and the two others outside its multiples: with longer blocks it gives three single tours in all 417 where both others make an
    odd number of tours, of odd or even order. In the 160 where one of them makes an even number, no place for the second block works; one exchange more is needed. The proof below
    goes another way and needs none of this.
- **A step of index 3, and every group of odd order** (`IndexThree.lean`), `±s`, `±r`, `±t` being six different elements that generate a finite commutative group:
  - `isHamiltonDecomposableInto_of_index_three`: `s` has index 3, and neither `r` nor `t` is a multiple of `s`. Three Hamilton cycles, with no other condition.
  - `isHamiltonDecomposableInto_of_cyclic_layer`: `r` is a multiple of `t`, and `s` has odd index, 3 or more and at most the index of `t`. The same, with no other condition.
  - `isHamiltonDecomposableInto_of_odd_card`: any group of odd order. This is the Main Theorem (p. 5107) of the 2009 paper of Westlund, Liu and Kreher; the proof is ours.
  - *Another step serves instead.* When neither of `r`, `t` is a multiple of the other, one of them of index 4 or more has neither `2 s` nor twice the third among its multiples, so
    `LiftedIndexFive.lean` applies to it. It could fail for both only if `2 r` were a multiple of `t` and `2 t` of `r`; the multiples of `s`, modulo those common to `r` and `t`, would then have
    two elements of order 2, and a cyclic group has one at most. When `r` is a multiple of `t`, the classes modulo `t` are cyclic layers, and `s` makes 3 tours, an odd number.
  - *Odd order*: a step with neither of the others among its multiples has index 3, or 5 or more, and serves. If there is none, one step has both others among its multiples and generates.
  - *Count* (non-cyclic groups up to 200 elements): 1 996 choices were left with conditions on numbers, 1 419 are now. All have even order: 904 have a step of index 2 with neither of
    the others among its multiples, and in the other 515 every step has even index 4 or more and twice another step among its multiples.
- **Every step of index 2** (`IndexTwoOutside.lean`, `IndexTwo.isHamiltonDecomposableInto_of_half`), in any finite commutative group: `±a`, `±b`, `±c` are six different elements that generate
  it and `a` has index 2. Three Hamilton cycles, with no other condition. The new part is when neither `b` nor `c` is a multiple of `a` (`..._of_outside`).
  - Let `H` be the subgroup of `b` and `c`, of index `x`. If one of them has three classes or more in `H`, `LiftedIndexFive.lean` applies to it. Otherwise both generate `H`, or each
    generates a half of it, and `a` makes two tours.
  - *An even number of layers*: `EvenLayers.lean`. *An odd number*: one exchange more is needed, on two edges of a layer that `x a` takes to one another. When each step generates a half, `x a`
    is in neither, and three switched squares give the two edges (`ColumnTours.hasPair_of_third_half`), with the third square of `ThreeSquares.lean`.
  - *A trap in the search*: asking that no two squares share a corner leaves out `c = ±b + j` with `2 j = 0`. Two squares may share a corner when it lies on the first step of one and on the
    second of the other, and `Valid` allows it.
  - *Count* (non-cyclic groups up to 200 elements): 515 choices are left with conditions on numbers, the last kind above.
- **A step of index 4 with the double of another among its multiples** (`IndexFour.lean`), in any finite commutative group: `±a`, `±b`, `±c` are six different elements that
  generate it, `a` has index 4 and `2 c` is a multiple of `a`. Three Hamilton cycles in both cases:
  - *`2 b` is a multiple of `a` too* (`IndexFour.isHamiltonDecomposableInto_of_klein`). If no other step serves by itself, `2 b` is a multiple of `c` and `2 c` one of `b`: in the layers of
    `b` and `c` each generates a half, and `x a` is in both halves. `ThreeSquares.lean` serves for an even number of layers, `WrapDouble.lean` for an odd number, and layers of
    8 places have the blocks of `BesideNoteClock.lean` and a pattern on 8 classes.
  - *`2 b - c` is a multiple of `a`* (`IndexFour.isHamiltonDecomposableInto_of_cyclic`). If no other step serves by itself, `c` is an even multiple of `b`. The layers are cyclic, `a` makes four
    tours, and no homomorphism to `ZMod 2` sends both `b` and `c` to 1, so parity does not stand in the way.
  - *Count* (non-cyclic groups up to 200 elements): the 515 choices left are all of these two kinds. Of the 27 867 choices of three steps, none is left with conditions on numbers.
- **One square at a single height** (`LiftedSwitchGroup.lean`, `LiftedOddLines.lean`, `LiftedOneSide.lean`), in any finite
  commutative group. The multiples of `s` have even index 6 or more, `2 s ≠ 0`, `r`, `-r`, `t`, `-t` are
  different modulo `s`, and the three generate the group. Let `a` be the index of the subgroup of `s, r` and `b`
  that of `s, t`. Three Hamilton cycles when `b` is odd, `b ≤ a`, and one of these holds:
  - a homomorphism to `ZMod 2` sends the three steps to 1, and `a` is odd or the order of `r` modulo `s` is even
    (`isHamiltonDecomposableInto_of_even_lines`; with `a` and `b` odd, `..._of_odd_lines` needs no order between
    them);
  - the same homomorphism exists, and the order `o` of `r` modulo `s` is odd, with `b < o`, or `o = 3` and `a ≥ 6`
    (`isHamiltonDecomposableInto_of_odd_order`);
  - a homomorphism to `ZMod 2` sends `s` to 1 and `r`, `t` to 0, and `a ≥ 2`
    (`isHamiltonDecomposableInto_of_one_side`).

  The order of `s` can be 4. Also cases of Westlund 2014, Theorem 3.4 p. 119, when the index is 8 or more, with
  our own proof, and also claimed by the unconfirmed preprint.
  - *Why it was missing.* Both shifts are always even here, and when the graph of the classes is bipartite no exchange of squares with `s`
    alone can leave three closed tours, by parity. (The two items above, with a whole gap, came later, for an index of 8 or more.)
  - *What works.* The two bundles also exchange the edges of **one** square of steps `r` and `t`, at one height
    only (`LiftedSwitch.lean`). If the second tour passes its two edges of the square the same way, it stays one
    tour, and the first can then take one exchange with `s` that has no partner. That exchange, put
    beside the square, cuts off a closed tour of four places, and the square joins it to the rest.
  - *Why there is such a square.* Lay the classes out in lines of the step `r`, with one switch between each line
    and the next, and none between the last and the first. If the three steps change side, the tour of the colour
    of `r` works: it runs through the lines in turn, one up and the next down, and one step `s` higher the other
    way. On lines of odd length it also changes its way once on each line, at a switch, and the switches are
    chosen so that the ways agree at some square. If only `s` does, the tour of the colour of `t` works: it crosses from the last line to the first at each
    place, and two crossings next to each other go the same way. They cannot alternate on a line of odd length.
    On a line of even length some place is touched by no switch, and following `t` from there shows the same.
  - *Count* (`scripts/alspach_even_order.py 72`): 3 994 and 4 712 of the 10 564 choices of the items above, 3 150
    of them not settled by those.
- **Two steps in the same class modulo the third, in any finite commutative group** (`LiftedSameClassAll.lean`,
  `LiftedTours.isHamiltonDecomposableInto_of_same_class_modulo` and `..._of_opposite_class_modulo`). The multiples of
  `s` have even index `d ≥ 6`, `s` has order 3 or more, `r - t` or `r + t` is a multiple of `s`, `±s`, `±r`, `±t`
  are six different elements that generate the group. Three Hamilton cycles. The unconfirmed preprint claims it too. The two
  tours go through the classes in the same order. If the order of `s` is odd, any shift does. If it is even, write `d r = c s` and
  `r - t = z s`:
  - *`c` odd* (`LiftedSameClass.lean`): the tours `0, r, 2 r, …` and `0, t, 2 t, …`, by the same proof as on note clocks.
  - *`c` and `z` even* (`LiftedSameClassEven.lean`): the same tours. The first exchanges with `s` in the gaps 2 to
    `d - 2`, an odd number of them; the first exchange cuts off a closed tour of six places. One square of `r` and
    `t`, at one height, joins it again, and the second tour passes the two edges of that square the same way since `z` is even.
    This part needs only `d ≥ 4`: at index 4 there is one exchange, and `LiftedIndexFour.lean` uses it for that index.
  - *`c` even, `z` odd* (`LiftedSameClassAll.lean`): one square always cuts the second tour in two, so that pattern
    fails. Instead the first tour takes `r` everywhere but `t` in one gap, and the second the others. With `d t = c' s`, the
    shifts are `c - z` and `c' + z`, both odd, and the first proof applies. Here the three steps are of different parity types (three different
    nonzero classes modulo the doubles), so an odd shift does help in that kind of choice.
  - *Count* (`scripts/alspach_groups.py 72`): 5 180 choices, 724 of them settled by no other theorem here.
- **Small index: one bundle that is a single tour, in any finite commutative group** (`LiftedWhole.lean`). If `r` and
  `t` make two bundles of tours modulo `s`, and the shift of one generates the multiples of `s`, that bundle is one
  Hamilton cycle and the other splits with `s` into two (`of_whole`, in the library before). No exchange is needed, so the
  index can be small. `s` has order `m ≥ 3`; `±s`, `±r`, `±t` are six different elements that generate the group.
  - *Same class* (`LiftedTours.isHamiltonDecomposableInto_of_whole_same_class`, `..._of_whole_opposite_class`): `r - t` or
    `r + t` is a multiple of `s`, of any index `d ≥ 3`. The first tour takes `t` (or `-t`) from `j` classes and `r` from the
    others; `(d - j) r ± j t = c s` with `c` prime to `m`, for some `j` from 0 to `d`.
  - *A step of order 2* (`LiftedTours.isHamiltonDecomposableInto_of_whole_zigzag`): `2 t` is a multiple of `s` but `t` is
    not, and `s` and `t` generate a subgroup of index `e ≥ 2`. The classes make `e` lines of two. The first tour takes `t`
    and `r` in turn, with `-t` for `t` on `j` of the lines, and the second takes `r` where the first takes `t`.
    `e r + (e - 2 j) t = c s` with `c` prime to `m`, for some `j` from 0 to `e`. The index is `2 e`.
  - The unconfirmed preprint claims these cases too. *Count* (`scripts/alspach_groups.py 72`): 8 467 and 10 087 choices, 1 260 and 364
    settled by no other theorem here.
  - *What it does not reach.* When `c` always has a common factor with `m`, or `r` or `t` is a multiple of `s`, or none of the
    steps is in a special place modulo another. In 148 choices more, of index 12 or 16, a search found one whole tour of
    another shape.
- **Small cyclic layers, in any finite commutative group** (`SmallLayersGroup.lean`,
  `LayerStages.isHamiltonDecomposableInto_of_small_layers`). The certificates of `SmallLayers.lean` speak of one layer,
  so they serve in any group when the layer is cyclic. The steps are `a`, `p e` and `q e`; `e` has order `N` from 5 to 16;
  the multiples of `e` are one layer of `x ≥ 3`; `x a = r e`, and the steps `a` make `gcd(r, N)` tours, from 2 to `2 x - 1`.
  Three Hamilton cycles, unless `N`, `r`, `x` are even and `p`, `q` odd. The unconfirmed preprint claims these cases too.
  *Count* (`scripts/alspach_groups.py 72`): 5 195 choices, 398 of them settled by no other theorem here.
- **Three whole tours kept by one translation, in any finite commutative group** (`LiftedThree.lean`,
  `LiftedTours.isHamiltonDecomposableInto_of_three_steps`). The three steps, up to sign, are in one class modulo an element
  `g` of index `d ≥ 3`, and this class generates the others; `g` does not need to be a step. The classes make a ring of `d`
  places, and each gap is crossed three times. Share out the three steps of each gap among three tours. If the three
  shifts are `c g` with `c` prime to the order of `g`, they are three Hamilton cycles. For `d = 3`, one share gives
  every tour the shift `s + r + t`. The unconfirmed preprint claims these cases too. *Count* (`scripts/alspach_groups.py 72`, index 3
  only): 6 414 choices, 783 of them settled by no other theorem here. They include all the choices left before it with a
  step of index 3.
- **Fixed patterns on a finite quotient, in any finite commutative group** (`LiftedPattern.lean`,
  `LiftedTours.Pattern.isHamiltonDecomposableInto`). A pattern is three closed walks on a finite group `Q` that share out its
  edges; the kernel checks it once. It serves every finite commutative group that maps onto `Q` with the multiples of
  one element `g` as kernel, if each walk comes back `c g` higher with `c` prime to the order of `g`. Three
  patterns on `ZMod 2 × ZMod 4`, found by a search, are in the file, with the three elements that must generate the
  multiples of `g`. A fourth one, on `ZMod 2 × ZMod 12`, has the steps `(0, 1)`, `(0, 2)`, `(1, 1)` there and asks only that
  `2 r - 4 t` generate the multiples of `g`; `(0, 1)`, `(2, 2)`, `(3, 1)` in `ZMod 6 × ZMod 12` are an example. The unconfirmed
  preprint claims these cases too. *Count* (`scripts/alspach_groups.py 72`): 1 387
  choices, 57 of them settled by no other theorem here. *What fails*: searches with 8 classes found patterns only for `g`
  of odd order, and shorter ones on samples with 12, 16 and 24 classes gave the same. The choices with a step of
  index 2 and only even shifts need another way where the group has no such quotient (next item).
- **An even number of layers, one exchange more, in any finite commutative group** (`EvenLayers.lean`,
  `LayerStages.isHamiltonDecomposableInto_of_layers_even`; `SmallLayersGroup.lean`,
  `isHamiltonDecomposableInto_of_small_layers_even`). `b` and `c` stay in a layer `H`, with `x` layers, and `a` goes from
  layer to layer. When `x` is even and a homomorphism `H → ZMod 2` sends `b`, `c` to 1 and `x a` to 0, one exchange of
  each colour in each gap leaves an even number of tours of `a`. One exchange more in the last gap mends that. The
  first colour stays in one piece if the two edges of this exchange are passed in opposite ways in the layer. If
  `b` and `c` each go all round `H`, one switched square in the layer gives such edges (`OppositePair.lean`). For
  layers of 17 places or more, `x a` must have index 2 in `H` and `b`, `c` must each generate `H`; for cyclic layers of 8 to
  16 places the kernel checks certificates, and only `x a = 0` is left out. The unconfirmed preprint claims these
  cases too. *Count* (`scripts/alspach_groups.py 72`): 4 612 choices, 3 716 of them settled by no other theorem here,
  with the next item. *What is left of this kind*: none of the choices counted.
- **An odd number of layers, steps of even index, in any finite commutative group** (`EvenColumns.lean`,
  `LayerStages.isHamiltonDecomposableInto_of_layers_wrap_even`). `WrapLayers.lean` needs `b` and `c` with an odd number of classes in
  the layer `H`. Here both numbers are even, and `x a` is an even multiple of `b` plus an even multiple of `c`. Then `x a` goes
  an even number of columns to the right, to a column passed the same way round, and the exchange in the last gap works.
  `H` has 17 places or more, and `a` alone makes an even number of tours, `x + 1` at most. The unconfirmed preprint claims
  these cases too. *Count* (`scripts/alspach_groups.py 72`): 108 choices, all of them also settled by another theorem here. Its weight is
  in larger groups (last lines of the count below). *What it does not reach*: `x a` an odd multiple of both, where the two
  columns are passed in opposite ways.
- **Two layers, in any finite commutative group.** When `H` has two classes and `a` alone makes two tours, few
  exchanges are needed, and `H` can be small.
  - `EvenLayers.lean`, the theorem of the item above, now takes `x = 2` with 8 places or more. It also takes `b` and `c` that make
    two tours each in `H`: one switched square joins the two tours of `b`, so one is passed upwards and the other downwards
    (`OppositePair.lean`, `exists_opposite_two`).
  - `TwoLayers.lean`, `LayerStages.isHamiltonDecomposableInto_of_two_layers`: `b` or `c` is a multiple of `2 a`, and `H` has 19 places or
    more. One exchange joins the two tours of `a`; a second one, between two places of the same tour, keeps it whole.

  The unconfirmed preprint claims these cases too. *Count* (`scripts/alspach_groups.py 72`): 5 959 choices for the second
  theorem, 496 of them settled by no other theorem here.
- **One exchange more, and up to twice as many tours as layers, in any finite commutative group** (`WrapDouble.lean`,
  `ThreeSquares.lean`). `b` and `c` stay in a layer `H`, with `x` layers; a homomorphism `H → ZMod 2` sends `b`, `c` to 1 and
  `x a` to 0. Each gap but the last can hold two exchanges that both join tours, so `a` alone can make any even number of
  tours up to `2 x`, not `x + 1`. The multiples of `x a` are three or more, and `H` has 17 places or more, unless there are `2 x` tours.
  - `x` odd: `isHamiltonDecomposableInto_of_layers_wrap_double`, with the pairs of edges of `ColumnTours.lean` and `EvenColumns.lean`.
  - `x` even: `isHamiltonDecomposableInto_of_layers_double_even`. The multiples of `b` are half of `H`, those of `c` another half,
    and `x a` is in both. The last exchange needs two edges, `x a` apart, passed in opposite ways. One switched square never
    gives them here. Three do: at 0, at `x a + b`, and at an odd multiple of `c`. The third square must stand between the
    pieces that the second one cuts, for the tours of `b` and for those of `c`. Along the odd multiples of `c`, from one side of
    the second square to the other, the piece changes, so some place serves (`exists_step`).

  The unconfirmed preprint claims these cases too. *Count* (`scripts/alspach_groups.py`): 606 choices on products of two note
  clocks, all settled by another theorem too, and 2 084 on products of three, settled by no other theorem here.
- **Layers with two steps of different even index, in any finite commutative group** (`SquarePairs.lean`,
  `LayerStages.isHamiltonDecomposableInto_of_layers_index_ne`). `b` and `c` have even indices in the layer `H`, not the same
  one. For `x` even, `x a` is an even multiple of `b` plus an even multiple of `c`; for `x` odd, an odd multiple of each. The
  bounds are those of the item above: `2 x` tours at most, `x a` of order 3 or more. The tour that follows `c` crosses each switched
  square twice, in opposite ways, so two squares `x a - c` or `x a + c` apart give the pair of edges (`pair_of_squares`).
  `IndexTwoEven.lean` already puts two squares at a chosen difference. This settles the odd multiples that `EvenColumns.lean`
  does not reach, but for equal indices. The unconfirmed preprint claims these cases too. *Count* (`scripts/alspach_groups.py 72 3`):
  1 620 choices on products of three note clocks, settled by no other theorem here.
- **Patterns on a finite quotient, 77 of them** (`QuotientPattern.lean`, `QuotientSheets1.lean`; the others are no longer in Lean, see below). The method of
  `LiftedPattern.lean`, with a check that passes once along each tour. A search exchanges the colours on the sides of a
  square until each colour is one tour (`scripts/alspach_lattices.py --search`). The three tours of a pattern come back
  equally high, by the same `v`. So it serves every group above the quotient whose kernel is generated by
  `v 0 s + v 1 r + v 2 t`, often infinitely many (`Sheet.Good.isHamiltonDecomposableInto`). `FourCubed.lean`: any three steps
  that generate `ZMod 4 × ZMod 4 × ZMod 4`. The unconfirmed preprint claims these cases too.
- **Small layers that are not cyclic, in any finite commutative group** (`SmallLayersGroup.lean`,
  `LayerStages.isHamiltonDecomposableInto_of_pair_layers`). The layer `H` is `ZMod k × ZMod M` with `(k, M)` one of (2, 4), (2, 6),
  (2, 8), (4, 4), (2, 10), and there are `x ≥ 3` layers. Any two steps that generate `H` serve, unless `2 x a = 0`; there the search
  found nothing. The kernel checks 52 certificates, up to automorphisms of `H` (`LayerTablePair.lean`,
  `scripts/alspach_pair_layers.py`). The checker of `LayerBases.lean` now works for any finite commutative group with
  numbered places (`Coding`). The unconfirmed preprint claims these cases too. *Count* (`scripts/alspach_groups.py 72`): 1 092
  choices, 199 of them settled by no other theorem here.
- **All the theorems together, on products of two note clocks** (`scripts/alspach_groups.py 72`, computation of the
  hypotheses, not proof). Of the 48 648 choices of three steps, the other theorems settle 47 060, and `LiftedOddOrder.lean` and `IndexTwoAll.lean` the
  1 588 others. None is left:
  - The count is for three steps with six different neighbours in products of two note clocks. Steps equal to their own
    opposite are not in it.
  - *Products of three note clocks* (`scripts/alspach_groups.py 72 3`): all 11 488 choices are settled (5 180 were left before
    `LiftedParallel.lean`, 100 before the second theorem of `BesideNoteClock.lean`).
- **Every group of up to 160 elements, up to symmetry** (`scripts/alspach_lattices.py 8 160`, computation of the hypotheses, not
  proof). The choice of `s`, `r`, `t` is known up to isomorphism by the lattice of the relations `x s + y r + z t = 0`. So the count is
  exact, over all groups that are not cyclic, with six different neighbours: 14 251 choices up to the order and the signs of the steps.
  The theorems settle all of them.
  - *From 161 to 200 elements*, 13 616 choices, and *from 201 to 240*, 19 635. The theorems settle all of them too.
- **Walks that close at different heights** (no longer in Lean, see below; it was `WalkSheet.lean`, `LiftedTours.Sheet.Each.isHamiltonDecomposableInto`). The patterns above are three closed
  walks on a finite quotient, and they ask that the three walks close with the same sum of steps. Nothing needs this: each sum must generate the
  kernel, and the three can differ. Smaller quotients then serve.
  - *A parity rule tells which quotients can serve.* Each step is taken once from each class, forwards or backwards. So the sum of the three heights
    has the parity of the number of classes in each step. When the kernel has even order, each height is an odd multiple of its generator, and so is
    their sum. This excludes most small quotients (`even` in `scripts/alspach_own_patterns.py`; used in the search, not proved in Lean).
  - The 30 patterns (they were in `WalkSheets1.lean` and `2`, no longer in Lean, see below; `scripts/alspach_walk_patterns.py`) serve the 35 choices that were left from 161 to 240 elements. 29 of
    them have 16 to 80 classes and serve infinitely many groups each. For `(1, 0, 7), (0, 8, 14), (0, 0, 28)`, with 224 elements, the pattern is on
    the group itself, and proves nothing above.
- **Blocks of layers that can be inserted, for every length** (`StepBlocks.lean`, `StepBlockCheck.lean`,
  `StepBlockStocks1.lean`). The group is cut into layers, copies of a group `H`; each step stays in its layer or climbs by one. A *start* is three tours on `n`
  layers. A *block* of `d` layers ends with the same colours as the start, and leads each strand to the place above the one where it
  enters. Then the block can be inserted any number of times, so `n + k d` layers have three tours for every `k`
  (`StepBlocks.isHamiltonDecomposableInto_of_block`). The number of tours of a step does not matter.
  - The kernel checked 30 such pairs, 18 of them still in Lean, with 8 to 44 places in a layer, a start of 2, 4 or 5 layers and a block of 2
    (`scripts/alspach_blocks.py`). Each serves an infinite family.
  - `BesideNoteClock.lean`: `ZMod 2 × ZMod 4 × ZMod n` for every even `n ≥ 4`, with `r` round the note clock of `n` notes, `4 s = 0` and
    `2 s + 2 t = 0`. And `ZMod 2 × ZMod 2 × ZMod (4 k)` for every `k ≥ 1`, with `r` of index 4 and `s`, `t` of order 4, where `2 k r = 2 s`: the start has
    2 layers.
  - *Why the exchanges of `LayerStages.lean` do not reach these.* When `x a` is 0 or its own opposite and `x` is even, parity stands in the way if
    each layer holds the same two tours. And `x a = 0` gives as many tours of `a` as places in a layer, while one exchange for each colour in
    each gap joins `2 x` tours at most.
  - *What is left.* The search is quick when the layers close where they start, and often fails otherwise. No argument here finds a start and a
    block for every `H`: a proof for all groups needs one that grows with `H` too.
  - The unconfirmed preprint claims all these cases.
- **Patterns no longer in Lean, because a theorem covers them.** Seven files were removed: `QuotientSheets2.lean`, `4` and `5`, `WalkSheets3.lean`, `StepBlockStocks2.lean`, `3` and `4`. For
  each of their 25 sheets, their walk and their 12 stocks, Lean checked that `isHamiltonDecomposableInto_of_index_four_le` gives three Hamilton cycles on every group it serves: one
  step has index 4 or more, and twice each other step is not a multiple of it, in the quotient and so above it. The files are in the git history just before the commit "Remove the
  patterns that the theorem on index 4 or more covers", and the patterns stay in the `.json` files of `scripts/`.
  - *Removed later*: `QuotientSheets3.lean`, `WalkSheet.lean`, `WalkSheets1.lean` and `WalkSheets2.lean`. Nothing used them once
    `AlspachSix.isHamiltonDecomposableInto` held for every group; they are in the git history, and the patterns stay in the `.json` files. They had been kept at first, as this check fails for the sheet 55 and the walks 3, 4, 6, 8, 10, 21 and 23, where no step meets that
    condition in the quotient. Other theorems serve every group above them with a kernel of 11 elements at most (computation, not proof). `QuotientSheets1.lean` and
    `StepBlockStocks1.lean` are used by `FourCubed.lean` and `BesideNoteClock.lean`.
- **Insertions in two directions** (`GridBlocks.lean`, `GridCheck.lean`, `GridQuads.lean`). The layer grows too. The places are a row, a column
  and a place of a fixed group `K`. Four pieces fit together: a start, columns to insert beside it, rows to insert above it, and a tile
  where the two cross. In the tile each strand goes straight across, upwards or to the side. Then any number of rows and of
  columns can be inserted (`GridBlocks.Pieces.isHamiltonDecomposableInto`), if rows and columns close where they start and no step goes up and to
  the side at once.
  - `ThreeNoteClocks.lean`: `ZMod k × ZMod n × ZMod m` with one step round each note clock, `k` from 3 to 6, `n` and `m` even, 4 or more. This is
    known in print, a case of Aubert and Schneider (Discrete Math. 38 (1982) 7–16, Théorème Principal B, pp. 8–9); the proof is our own.
  - `scripts/alspach_grid.py` finds the pieces from the tile, repeated. It has found none yet when `r` and `t` are free and `s + t` has order 2, 3
    or 4: for 2 and 3 tiles exist, but not the columns to go with them.
- **What stops the exchanges in 23 choices from 161 to 200 elements.** The walks above now serve them. *Layers*: for each step that gives 3 layers or more, the number of layers
  and the number of tours it makes. The exchanges of `LayerStages.lean` join `2 x` tours at most in `x` layers. *Closes*: the smallest layers,
  in 4 or more, that close where they start for some direction `z`, so that a block alone could serve (steps that climb 0 or 1).
  In 15 there are too many tours, in 5 too few layers, and in 1 parity stops the exchanges; 2 have none of these reasons. 19 close, 18 of
  them only in layers of 24 places or more, where the search reached its time limit with no start and block.

  | Group | Relations of `s`, `r`, `t` | Layers | What stops the exchanges | Closes |
  |---|---|---|---|---|
  | `8 × 24` | `(1, 0, 4), (0, 8, 8), (0, 0, 24)` | 4 layers, 8 tours; 8 layers, 8 tours | another reason | 8 layers of 24 |
  | `4 × 48` | `(1, 0, 6), (0, 8, 12), (0, 0, 24)` | 6 layers, 8 tours; 8 layers, 12 tours | another reason | none |
  | `4 × 48` | `(1, 2, 6), (0, 4, 28), (0, 0, 48)` | no step gives 3 layers | too few layers | none |
  | `4 × 48` | `(1, 2, 6), (0, 4, 44), (0, 0, 48)` | no step gives 3 layers | too few layers | none |
  | `4 × 48` | `(1, 2, 10), (0, 4, 44), (0, 0, 48)` | no step gives 3 layers | too few layers | none |
  | `4 × 48` | `(1, 3, 3), (0, 8, 12), (0, 0, 24)` | 3 layers, 8 tours | too many tours | 4 layers of 48 |
  | `8 × 24` | `(1, 3, 3), (0, 8, 16), (0, 0, 24)` | no step gives 3 layers | too few layers | 8 layers of 24 |
  | `4 × 48` | `(1, 3, 3), (0, 12, 0), (0, 0, 16)` | 3 layers, 16 tours | too many tours | 4 layers of 48 |
  | `4 × 48` | `(1, 3, 5), (0, 12, 8), (0, 0, 16)` | 3 layers, 8 tours | too many tours | 4 layers of 48 |
  | `4 × 48` | `(1, 3, 7), (0, 12, 0), (0, 0, 16)` | 3 layers, 16 tours | too many tours | 4 layers of 48 |
  | `2 × 2 × 48` | `(2, 0, 2), (0, 4, 6), (0, 0, 24)` | 4 layers, 12 tours | too many tours | 6 layers of 32 |
  | `2 × 4 × 24` | `(2, 0, 2), (0, 4, 12), (0, 0, 24)` | 4 layers, 24 tours | too many tours | 12 layers of 16 |
  | `2 × 2 × 48` | `(2, 0, 2), (0, 6, 8), (0, 0, 16)` | 6 layers, 16 tours | too many tours | 6 layers of 32 |
  | `2 × 2 × 48` | `(2, 0, 4), (0, 4, 6), (0, 0, 24)` | 4 layers, 12 tours | too many tours | 6 layers of 32 |
  | `2 × 2 × 48` | `(2, 0, 4), (0, 6, 8), (0, 0, 16)` | 4 layers, 12 tours; 6 layers, 16 tours | too many tours | 6 layers of 32 |
  | `2 × 2 × 48` | `(2, 0, 4), (0, 8, 6), (0, 0, 12)` | 8 layers, 12 tours | parity, `x a` its own opposite | 6 layers of 32 |
  | `2 × 2 × 48` | `(2, 0, 6), (0, 6, 8), (0, 0, 16)` | 6 layers, 16 tours | too many tours | 6 layers of 32 |
  | `2 × 2 × 48` | `(2, 0, 8), (0, 4, 6), (0, 0, 24)` | 4 layers, 12 tours | too many tours | 6 layers of 32 |
  | `2 × 2 × 48` | `(2, 0, 10), (0, 4, 6), (0, 0, 24)` | 4 layers, 12 tours | too many tours | 6 layers of 32 |
  | `2 × 4 × 24` | `(2, 2, 10), (0, 4, 0), (0, 0, 24)` | no step gives 3 layers | too few layers | 8 layers of 24 |
  | `2 × 4 × 24` | `(4, 0, 4), (0, 6, 4), (0, 0, 8)` | 4 layers, 24 tours; 6 layers, 16 tours | too many tours | 6 layers of 32 |
  | `10 × 20` | `(2, 0, 2), (0, 5, 10), (0, 0, 20)` | 5 layers, 20 tours | too many tours | 5 layers of 40 |
  | `10 × 20` | `(2, 0, 6), (0, 5, 10), (0, 0, 20)` | 5 layers, 20 tours | too many tours | 5 layers of 40 |
- **Six neighbours on any note clock, but for two published theorems** (`NoteClockSix.lean`,
  `isHamiltonDecomposableInto_of_not_westlund`). Three steps with six different neighbours that reach
  every note, on any number of notes, odd or even: three tours, unless
  - a step reaches every second note and the two others together reach every note
    (Westlund 2012, Main result p. 3229), or
  - a step reaches one note in `d ≥ 4`, and twice each of the two others is not among those
    (part of Westlund 2014, Theorem 3.4 p. 119).

  Why: let `x` be the common factor of two of the steps and `n`, and `d` that of the third with `n`. When
  neither case holds, some choice of the two has `x ≥ 3` and `d ≤ 4` (`exists_few_tours`). Then `d ≤ x`,
  or there are 3 layers and 4 tours, and the theorems above apply. Checked apart from Lean for all
  1 956 152 choices up to 400 notes with no step going all round and one step a divisor of `n`.

  **The statement in Lean.** For natural numbers `a`, `b`, `c`, all different, with `0 < a`, `2a < n` and
  the same for `b` and `c`, and `gcd(a, b, c, n) = 1`: `circulantGraph {a, b, c}` on `ZMod n` splits into
  three Hamilton cycles, if for each step `s` and the two others `r`, `t`
  - `h2`: not (`gcd(s, n) = 2` and `gcd(r, t, n) = 1`), and
  - `h4`: not (`4 ≤ gcd(s, n)`, `gcd(s, n)` does not divide `2r`, and does not divide `2t`).

  **The join with the papers**, hypothesis by hypothesis. `gcd(s, n)` is the index of the subgroup `⟨s⟩`.

  | Ours | As printed |
  |---|---|
  | `0 < s`, `2s < n`, all different | no step is 0, its own opposite, or the opposite of another |
  | `gcd(a, b, c, n) = 1` | the steps generate the group |
  | `gcd(s, n) = 2` | 2012: `⟨s⟩` has index two (so the order is even) |
  | `gcd(r, t, n) = 1` | 2012: `r` and `t` generate the group |
  | `4 ≤ gcd(s, n)` | 2014, Theorem 3.4 (1): `⟨s⟩` has index at least four |
  | `gcd(s, n)` divides neither `2r` nor `2t` | 2014: neither `2r` nor `2t` is in `⟨s⟩` |

  Each row says the same thing twice, so no excepted choice falls outside the printed hypotheses. Theorem
  3.4 is printed for an abelian group, but from Remark 5.14 on the paper takes an even order; for an odd
  number of notes the theorem to cite is Dean 2007. The index 3 part of Theorem 3.4 is not needed.
  `scripts/alspach_westlund.py 400` compares each row on every note clock up to 400 notes, with subgroups
  walked note by note: no difference. Of the 119 898 422 choices of three steps that reach every note
  (all counted, multiples of one another too), 32 707 899 are in the 2012 case, 33 656 236 in
  the 2014 case, 7 221 396 of them in both; 60 755 683 are in neither. A step goes all round in 113 818 175.

  **What follows.** Both exceptions are proved here on note clocks (the items above), so the theorem without
  them no longer rests on the papers.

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

### Six neighbours on every note clock of 7 to 60 notes

`scripts/alspach_six.py` takes every choice of three steps, none its own opposite, that generates the
note clock (up to multiplication by a unit), says which published theorem covers it, and looks for three
tours by random colour switches; each answer is checked again from scratch.

- **Note clocks**: 4 504 step sets, all split into three tours. 79 of them are not covered.
- **Products of two note clocks**, up to 48 elements: 7 890 step sets, all split; 1 425 not covered
  (some are the same graph in other names: symmetries are only partly removed).
- The 79 cases not covered:

| Notes | Steps |
|---|---|
| 18 | 2, 3, 6 |
| 24 | 2, 3, 6; 2, 3, 9; 3, 4, 6 |
| 30 | 2, 3, 6; 2, 3, 9; 2, 3, 12; 2, 5, 10; 2, 6, 9; 2, 9, 12; 3, 5, 10 |
| 36 | 2, 3, 6; 2, 3, 15; 3, 4, 6 |
| 40 | 2, 5, 10; 2, 5, 15; 4, 5, 10 |
| 42 | 2, 3, 6; 2, 3, 9; 2, 3, 12; 2, 3, 15; 2, 3, 18; 2, 6, 9; 2, 6, 15; 2, 7, 14; 2, 9, 12; 2, 9, 15; 2, 9, 18; 2, 12, 15; 2, 15, 18; 3, 7, 14 |
| 48 | 2, 3, 6; 2, 3, 9; 2, 3, 15; 2, 3, 18; 2, 3, 21; 2, 6, 9; 2, 9, 15; 2, 9, 18; 3, 4, 6; 3, 4, 18 |
| 50 | 2, 5, 10; 2, 5, 15; 2, 5, 20; 2, 10, 15; 2, 15, 20 |
| 54 | 2, 3, 6; 2, 3, 12; 2, 3, 15; 2, 3, 21; 2, 3, 24; 2, 6, 15; 2, 6, 21; 2, 9, 18; 2, 12, 15; 2, 12, 21; 2, 15, 21; 2, 15, 24; 2, 21, 24 |
| 56 | 2, 7, 14; 2, 7, 21; 4, 7, 14 |
| 60 | 2, 3, 6; 2, 3, 9; 2, 3, 18; 2, 3, 21; 2, 3, 27; 2, 5, 10; 2, 5, 25; 2, 6, 9; 2, 9, 18; 2, 9, 21; 3, 4, 6; 3, 4, 18; 3, 5, 10; 3, 5, 25; 3, 6, 8; 3, 8, 18; 4, 5, 10 |

The cases on 18, 24 and 30 notes are settled by the computation up to 31 vertices that Bryant and Dean
report; the first beyond it are on 36 notes. Steps 2, 3, 6 on `6m` notes look like one family.

## What could be done here

- ~~**A checked instance in Lean**~~: **done** (`MusicConjectures/Paths/HexTours.lean`).
  `isHamiltonDecomposition_hexNotes`: the rows 0 3 6 2 5 9 1 10 7 11 8 4, the circle of fourths
  and 0 8 5 1 4 7 3 11 2 10 6 9 are a Hamilton decomposition of `circulantGraph {3, 4, 5}` on
  `ZMod 12` in the sense of PaperLib's `PaperLib.SimpleGraph.IsHamiltonDecomposition`
  (`HamiltonDecomposition/Basic.lean`: Hamiltonian cycle subgraphs, pairwise disjoint, with the
  graph as supremum; AI-written, agent-reviewed); `card_edges`: 36 edges, 12
  per tour. By `decide +kernel`, a few seconds; axioms `propext`, `Classical.choice`,
  `Quot.sound`. The 126 closed tours of the square pads are proved too, as a count of edge sets
  (`BackbiteCycles.lean`, `card_hamCycles_thirds`).
- The counts 24 and 171 888 by certificate: not done (not cheap: 14 306 tours to list and
  their triples to check).
- ~~**One construction for a family not covered**~~: **done** for two families (`WindowTours.lean`, see
  "Proved in Lean here").
- ~~**More patterns for `WindowTours.lean`**~~: **done** by computer for the 79 cases of the table; in Lean
  they are cases of `EvenNoteClock.lean`.
  - A limit of any fixed pattern: when a step `s` has `gcd(s, n) > 1`, its colour starts as `gcd(s, n)`
    closed tours, and each must lose an edge. So a fixed list of changes can only serve step sets
    whose gcds with `n` stay bounded; a theorem for all steps needs a block of changes that repeats.
- ~~**A theorem in Lean for all note clocks**~~: **done** (`EvenNoteClock.lean`, see "Proved in Lean here").
  The counts from 37 to 150 notes, with no step going all round and one step a divisor of `n`
  (`scripts/alspach_exchanges.py --left 37 150`):

  | Notes | All | In Lean without `h4` | By the theorems on layers | By the lifted tours |
  |---|---|---|---|---|
  | odd | 7 285 | 481 | 3 458 | 3 346 |
  | even | 67 053 | 15 834 | 21 228 | 29 991 |

  The 29 991 are 26 204 by an odd step, 3 568 by a step with an even number of tours, 186 where the two
  other steps are in the same class, and 33 on 90 notes.

  - ~~*Odd number of notes*~~: **done** (`OddNoteClock.lean`). Dean's own proof (2007) rests on Dean 2006, which is in Lean (`DeanSix.lean`), on a theorem of Aubert and Schneider
    (Discrete Math. 38 (1982) 7–16, Théorème Principal B, pp. 8–9) on the product of a cycle with a graph that splits into two cycles, and
    on Fan, Lick and Liu 1996 for a step of smallest order. Westlund, Liu and Kreher (Discrete Math. 309
    (2009)) add the odd groups that are not cyclic, and quotients of 5 and 7 elements. The common idea,
    due to Liu: split the graph of `r` and `t` modulo `s` into two cycles (`FourNeighbours.lean` gives
    this), lift them, and join the tours of `s` along a path that uses both. Ours needs
    only three places in a row of one cycle, so `d = 7` is not apart, and the layers do `d = 5`.
  - ~~*Even number of notes*~~: **done**. Westlund's proof (2014, about ten pages) is the same lifting, with two
    numbers of tours that can each be even or odd, on top of Liu 1994 (the lifting, Theorem 5.4), Liu 2003 (even orders, with
    a longer path for `d ≥ 13`) and Fan, Lick and Liu 1996; then small and odd `d` apart, and 76 graphs by
    computer. The cyclic ones among those have 32 notes at most. Ours needs three graphs of
    90 notes by computer.
  - *Exchanges alone.* When `r` and `t` together reach every note, the exchange of `IndexTwo.lean` can be
    made `d - 1` times in a row. `scripts/alspach_exchanges.py` finds it for all 532 such choices among the
    odd ones left up to 117 notes, and for 921 of 934 among the even ones from 38 to 72 notes (exchanges
    drawn at random: the 13 others prove nothing). There is no proof of it, and the theorem does not
    need it.
  - Of the layers with `x ≥ 3` and `g ≤ 2x - 1` themselves, some are not in Lean when a layer has 17 notes or
    more, `g > x`, and the order `N / g` is small, or parity is in the way with `g > x + 1`
    (`scripts/alspach_layers.py --rule 40` lists them). Each choice of steps with such layers is settled by
    another pair of its steps, or by the lifted tours.
- **Three ordinary steps: proved at every size, or resting on patterns.** The steps `s`, `r`, `t` are none their own opposite, have six different
  neighbours and generate the group. The *index* of a step is the number of classes modulo its multiples.
  - *Proved at every size*, in any finite commutative group unless said:
    - every note clock (`EvenNoteClock.lean`, `OddNoteClock.lean`), and every group where one step generates (`DeanSix.lean`);
    - **every step of index 2** (`IndexTwoOutside.lean`, with `IndexTwoGroups.lean`, `IndexTwoAll.lean` and `IndexTwoBeside.lean`);
    - **a step of index 4 or more, when neither `2 r` nor `2 t` is a multiple of it** (`LiftedIndexFive.lean`; it holds the four items after the next one);
    - **a step of index 3 with neither of the others among its multiples, and every group of odd order** (`IndexThree.lean`);
    - a step of odd order and index 7 or more, `±r`, `±t` different modulo it, or index 6 or more and `r = ±t` modulo it (`LiftedOddOrder.lean`);
    - a step of even index 4 or more and `r = ±t` modulo it (`LiftedSameClassAll.lean`, `LiftedIndexFour.lean`);
    - a step of even order and even index 8 or more, `±r`, `±t` different modulo it, when another step has odd index (`LiftedOddStep.lean`), or when no
      homomorphism to `ZMod 2` sends `s` to 0 and `r`, `t` to 1, the order being 6 or more (`LiftedOddRing.lean`);
    - a step of even order 4 or more and even index 8 or more, `±r`, `±t` different modulo it (`LiftedParallel.lean`, `LiftedOrderFour.lean`);
    - `ZMod k × ZMod n × ZMod m` with one step round each, `k` from 3 to 6, `n` and `m` even (`ThreeNoteClocks.lean`).
    - `ZMod 2 × ZMod 4 × ZMod n`, `n ≥ 4` even, and `ZMod 2 × ZMod 2 × ZMod (4 k)`, with two steps of order 4 in a group of 8 (`BesideNoteClock.lean`);
    - three steps of index 3, none a multiple of another (`ThreeOfIndexThree.lean`, on the exchanges of `SquareSwitches.lean`): three squares, one for
      each pair of steps, at the places of Theorem 8, p. 9, of the unconfirmed preprint of Peng and Wu; the formal proof is our own.
      It asks no condition on the numbers. In every group tried, `LiftedWhole.lean` or `LiftedThree.lean` settles the same steps, under such a
      condition (`LiftedWhole.lean` alone up to 135 elements; it first fails at 3465): no group is known to need this theorem. `IndexThree.lean` rests on it, to ask no condition.
  - *Proved at every size under a condition on numbers*, to be tested for each choice: the theorems on layers (a bound on the number of tours, and parity), the
    straight zigzag and the single square (`LiftedStraight.lean`, `LiftedSwitchGroup.lean`, `LiftedOddLines.lean`, `LiftedOneSide.lean`), and the whole tours (`LiftedWhole.lean`, `LiftedThree.lean`: a shift
    prime to an order). Each serves infinitely many groups. That together they reach every choice of a kind is a count up to a size, not a theorem.
  - *Resting on finite patterns.* None of the 47 502 choices up to symmetry from 8 to 240 elements rests on the patterns on a finite quotient or the
    walks alone. `LiftedPattern.lean`, counted with the theorems, is a pattern on 8 or 24 classes that serves infinitely many groups.
  - *So*: up to 240 elements no choice is left, and above that, a choice outside the first list needs its conditions tested.
- **What other finite commutative groups still need.** The theorems for layers of 17 elements or more
  hold in any of them. Missing:
  - *Small layers that are not cyclic*, such as 3 × 3 or 2 × 8 elements. The certificates would work the same
    way; only cyclic layers are in the table. `SmallLayersGroup.lean` states it for any group.
  - *Parity with an even number of layers.* On a note clock `x` is then always odd. In a product it can be
    even; the first and the last layer are then run in opposite directions, and the exchange in the last
    gap cuts the tour instead of turning it.
  - *Parity with `b` or `c` of even index in `H`*: our tour of a layer with the pair of edges needs
    both odd.
  - *A step `s` of even order and even index, no step of odd index.* For an index of 8 or more and an order of 4 or more, `LiftedOrderFour.lean` settles it when
    `±r`, `±t` are different modulo `s`. Before it, `LiftedStraight.lean`,
    `LiftedOddRing.lean`, `LiftedSwitchGroup.lean`, `LiftedOddLines.lean` and `LiftedOneSide.lean` leave 1 368 choices up to 72 elements
    (`scripts/alspach_even_order.py 72`; the theorems on layers may settle some).
    - In 1 044, `s`, `r` and `t` are three different elements, none 0, of the group modulo its doubles. No square
      passed the same way was found by computer in any choice tried, so an odd shift seemed needed; one whole gap does instead (`LiftedParallel.lean`).
      When `r - t` or `r + t` is a multiple of one of the steps, of index 6 or more, `LiftedSameClassAll.lean` gives one: 468 of
      the 1 044 are left, and 48 after `LiftedWhole.lean` (`scripts/alspach_groups.py 72`).
    - In the other 324, one square at a single height was found by computer in the choices tried. In 260 no
      homomorphism to `ZMod 2` sends `s` to 1. In 56, `b` above is larger than `a`. In 8 the three steps change
      side, and `r` and `t` give 4 lines of length 3.
  - *Which sharings have an odd shift.* On paper (not in Lean): when `s` has even order and even index, no sharing of the classes
    modulo `s` has an odd shift if a map to `ZMod 2` takes `s` to 1 and `r` and `t` to the same value. By search, up to 40 elements,
    there is one in every other case.
  - *Steps equal to their own opposite*. On a note clock six neighbours never include one (it would
    make their number odd), but a product can have two, `a` and `b`, beside `s`, `-s`, `r`, `-r`. The edges of `a` and `b` form
    cycles of length 4, as those of a step `t` with `4 t = 0`, where `2 t` takes the place of `a + b`. When `s` and `r` reach neither `a`
    nor `b`, the graph is that of the three steps `s`, `r`, `t` of another group (`OwnOpposites.lean`,
    `isHamiltonDecomposableInto_iff_of_own_opposites`), so every theorem here applies. Example:
    `ZMod n × ZMod m × ZMod 2 × ZMod 2` with one step round each, `n` and `m` even, 4 or more (known in print, as a product of three cycles).
    - **Every finite commutative group** (`SquareBundleAll.lean`, `FibreSwitches.isHamiltonDecomposableInto_of_two_own_opposites`): **`±s`, `±r`, `a`, `b`, six
      different elements, none 0, that generate the group, with `2 a = 0` and `2 b = 0`, give three Hamilton cycles, with no condition on the size.** The next items
      are parts of the proof, then what came before it.
      - *The main step* follows Lemma 6, pp. 6-8, of the preprint of Q. Peng and P. Wu (December 2026, zenodo.25071137), not refereed, of which we know no confirmation. The
        formal proof and the numbers in it are our own.
      - *Four neighbours in the quotient by `K`* (`K` is `0`, `a`, `b`, `a + b`). The quotient splits into two Hamilton cycles `C` and `D` (`FourNeighbours.lean`). Cut `D` at one edge:
        its lift is four paths, and the edges along `a` at one end and along `b` at the other end make them one tour. The other edges are a *strip* along `C`: a circle of squares and four
        more edges between two fibres (`SquareBundle.lean`, `SquareBundleGroup.lean`).
      - *A strip splits into two Hamilton cycles* (`SquareBundle.exists_good`), when its two arcs have 2 fibres or more and not both 2. A gap with both colours can take two more squares: the
        first one leads the edges of each colour to other places, the second one leads them back. So 128 starts with arcs of 2 to 4 fibres serve for all sizes.
      - *The classes of `s` and `r` equal or opposite*: `TwoOwnOpposites.lean`, from 12 elements.
      - *A class that is its own opposite*, that of `r`, say: `r`, `a`, `b` reach 8 elements. `SmallTurnGroups.lean` serves for an index of 3 or more, and the kernel checks the 27 cases of 8 and 16
        elements.
    - *`r = s + x`, with `x` one of `a`, `b`, `a + b`* (`TwoOwnOpposites.lean`, `isHamiltonDecomposableInto_of_differ`): three Hamilton
      cycles in every finite commutative group of 12 elements or more; `-r` can take the place of `r`. The layers are the copies of
      `0`, `a`, `b`, `a + b`. Going round `0`, `a`, `a + b`, `b` is a permutation of the layer and not a step of the group, so
      `TurnBlocks.lean` states the insertion of blocks for steps that permute a layer. One block of 2 layers and starts of 3 and 4 layers
      serve for each `x` and each place where the layers close (`scripts/alspach_turns.py`, `TurnStocks.lean`).
      The two choices of this kind with 8 elements have 2 layers only: they are among the 27 cases of `SquareBundleAll.lean`.
    - *Small layers* (`SmallTurnGroups.lean`, `isHamiltonDecomposableInto_of_small_layers`): **`x = r` or `x = r - s`, and `x`, `a`, `b` reach a part `H` of 8, 12
      or 16 elements, of index 3 or more: three Hamilton cycles, whatever the index.** `H` and its copies are the layers. For each kind of `H`, each place
      where the layers close and each parity of their number, there is a start of 3 or 4 layers and a block of two: 348 pairs, found in a few minutes by
      `scripts/alspach_small_turns.py` and checked by the kernel (`SmallTurnStocks1.lean` to `10`).
      - *Blocks that shift.* When `r = s + x`, the strands of a block of two layers do not come back above the place where they entered, but `x` further:
        one layer up by `s` and one by `r` come to `2 s + x`. `ShiftBlocks.lean` allows this. A permutation `τ` of the layer that keeps each step, or turns it
        round, moves the colours of a good word to another good word (`TurnBlocks.Good.shift`). So the strands can leave at `τ`, and `k` blocks
        change the closing by `τ` as many times (`TurnBlocks.Good.repeat_shift`).
      - *Why the search failed before.* It counted wrong colours at the joint and tours at the same time. It is quick when it first reaches the wanted colours at the
        joint, and then only exchanges squares that leave them.
    - *Before that theorem: partial results, no longer needed.* They were our own arguments, in 27 Lean files, last in the git history just before the commit "Remove the
      partial theorems on two steps equal to their own opposite". All their results on these six neighbours are special cases of the theorem above.
      - *Switches along the fibres.* Each Hamilton cycle of the quotient lifts to 2 or 4 cycles, and exchanges of edges inside the fibres join them. This serves for `4 n` elements with `n` odd, 7 or
        more (`FibreOdd.lean`, kept: the theorem above uses its lifts).
      - *Why `n` even was hard that way.* On paper: the switches form a tree on the fibres, so there are `n - 1` of them. When every step changes the parity of the place, each switch changes the number
        of tours of two colours by one, and the count fits only for `n` odd. The strip of `SquareBundle.lean` has no such count: its two cycles are recoloured freely, not joined by switches.
      - *Families for `n` even*: a step of odd index with `a + b`; a step of even index, by a staircase of squares; one step on some classes and the other step elsewhere; a closed walk with one
        corner, with conditions on common factors and no rule for the general case.
      - *Layers of 17 places or more, and 122 patterns on finite quotients.* With the families, they left no choice up to 160 elements, but gave no argument for all sizes. That `±r`, `a`, `b` alone
        split into two tours stays in `OwnOppositeFour.lean` (known: Fan, Lick and Liu, Theorem 3.6 p. 56, above; the proof is our own), and layers with any steps in `StepSetLayers.lean`.
      - *The scripts of these searches* (`scripts/alspach_involutions.py`, `alspach_fibre_*.py`, `alspach_corner_*.py`, `alspach_own_patterns.py`) stay as a record.
    - *Four steps equal to their own opposite* (`FourOwnOpposites.lean`, `isHamiltonDecomposableInto_of_four_own_opposites`): **`±s`, `a`, `b`, `c`, `d`,
      six different elements that generate a finite commutative group, give three Hamilton cycles, whatever its size.** The four reach a layer of 8
      or 16 places. Up to the names, their sum is 0, or one is the sum of two others, or they have no relation. Going round the cycles of `a` and `b`,
      and round those of `c` and `d`, are two permutations of the layer (`FourOwnSteps.lean`). For each of the three kinds, each place where the
      layers close and each parity of their number, there is a start and a block of two layers: 64 pairs, found by `scripts/alspach_four_turns.py`
      and checked by the kernel (`FourOwnStocks1.lean` to `5`). The preprint claims this case too.
    - *Six steps equal to their own opposite* (`SixOwnOpposites.lean`, `isHamiltonDecomposableInto_of_six_own_opposites`): **six different elements, none 0,
      twice each of them 0, that generate the group, give three Hamilton cycles.** The group has 8, 16, 32 or 64 elements. Some of the six generate it
      with no relation between them, and the others are sums of these. The kernel has checked three tours for each choice of the others, 86 in all
      (`SixOwnStocks.lean`, written by `scripts/alspach_six_own.py`). The preprint claims this case too.
  - *The counting* of `exists_few_tours` uses that common factors describe the parts a step reaches; that is
    particular to note clocks. Of the products of two note clocks up to 48 elements, 1 425 choices are
    not covered by the refereed theorems compared; how many our theorems settle was not counted.
- **How far the site's statement is.** The problem on Left to Solve asks for every finite commutative group and every
  even number of neighbours. Its smallest open step about six neighbours takes all products of note clocks of prime
  power size, steps equal to their own opposite included. The theorem here gives the products that are one
  note clock, so it does not close that step. `exists_walks` (`SixWalks.lean`) turns our decompositions into closed
  walks, the shape of its conclusion.
- **A port to Lean 4.33.1**, the site's version, was not tried. The theorem uses 62 modules here (about 25 000 lines),
  and 4 of PaperLib and 11 of Tau Ceti, which the site does not have, for one equivalence: a Hamiltonian cycle is a
  connected subgraph where each note has two neighbours. That would be proved apart from them; the rest is a matter of names
  that changed in Mathlib.
- **What the kernel checks by computation** for the theorem on six neighbours, with the time to check the whole file on one
  desktop:

  | File (`MusicConjectures/Paths/` unless said) | `decide +kernel` | Seconds | What is checked |
  |---|---|---|---|
  | `Layouts1.lean` to `Layouts6.lean` | 22, 15, 10, 28, 9, 23 | 6, 6, 6, 15, 6, 14 | explicit tours, up to 36 notes |
  | `SmallLayers1.lean` to `SmallLayers4.lean` | 58, 60, 86, 41 | 7, 17, 26, 16 | layers of 5 to 16 notes |
  | `NinetyLayouts.lean` | 3 | 14 | explicit tours of three graphs on 90 notes |
  | `EvenNoteClock.lean` | 1 | 5 | the choices left on 90 notes are those three, up to a unit |
  | `WPath.lean` (`KnownResultsPaperLib/Combinatorics/Graph/`) | 2 | 6 | W-paths in short columns |
  | `WindowTours.lean` | 2 | 4 | the patterns of steps 2, 3, 6 and 3, 4, 6 |
  | `AnyLayers.lean`, `DoubleLayers.lean` | 2, 1 | 5, 5 | identities between truth values |

  The times are for one run of each file, some with other work on the machine, and include loading the imports. No file
  takes a minute. Small facts proved by a plain `decide` are not listed.
- **Up to 200 notes** (`scripts/alspach_layers.py --count 200`): the refereed theorems compared leave
  3 269 choices, and the theorems on layers settle all: 3 090 with `g ≤ x`, 175 by two merges in a gap,
  4 with small layers. No shape is left, so the window families have nothing to take away.
- **Parity, and one exchange more** (in Lean: `WrapLayers.lean` for odd `x`, `EvenLayers.lean` for even `x`; why the others fail is on paper). `x` layers of `N` notes, `N`
  even, both steps odd in the layer, the shift `s` (the sum of `x` steps `a`) even.
  - *Why the exchanges fail.* Direct every step `a` up from an even place and down from an odd place.
    This fits across the last gap too, because `s` is even. An exchange takes away the steps `a` at two
    places `t`, `t'` of a gap and puts in the edge `t t'` in both layers. The edge joins an even place to
    an odd one, so one of the two steps goes up and the other down, and the new edges can be directed
    to fit. In a set of closed tours, an exchange that keeps all directions always joins two tours or cuts one: the
    number changes by exactly one. It starts at `gcd(s, N)`, which is even, and there are `2(x - 1)`
    exchanges. So it stays even and never reaches 1. More exchanges in the same gaps do not help: the
    same argument in the two other colours shows that each needs `x - 1` exchanges plus an even number.
  - *What works.* Let one of the two colours have an exchange in the last gap as well, from layer `x - 1`
    back to layer 0. That is `2x - 1` exchanges, an odd number, so parity allows 1. That colour is by then
    one tour, which runs through the layers in alternate directions. If `x` is odd, the first and the
    last layer are run the same way. If moreover the edges `t t'` and `t + s, t' + s` are
    run the same way in the tour of the layer, the exchange turns one part around and leaves one tour.
    On a note clock `x` is always odd here: `a` is even, and shares no factor with `x`.
  - *Evidence.* `scripts/alspach_wrap.py 200` finds such exchanges for all 1 028 choices up to 200 notes
    where every pair of steps is stopped by parity (each answer is three tours, checked again). In all
    of them some pair has `gcd(s, N) ≤ 2x`, the bound for `2x - 1` exchanges.
  - *Not Westlund's obstacle.* E. E. Westlund (thesis *Hamilton decompositions of 6-regular abelian Cayley
    graphs*, Michigan Tech 2010, Open Problems 1 and 2, pp. 65-66; 2014, p. 119) divides the group by
    **one** step `c`, and needs the two others to give four different neighbours in the quotient.
    Problem 2 is when this fails for each step: twice another step is a multiple of `c`. Problem 1 is
    when `c` has index three, and stays unsolved if another step has odd index. We divide by **two** steps, so the
    quotient is a cycle, whatever the steps, and what can fail is the parity above. In the 3 269
    choices every step `c` has one of the two defects. All 1 028 stopped by parity have only the first; 69
    others have a step of the second kind.
- ~~**Dean 2006 in full**~~: **done** (`DeanSix.lean`, see "Proved in Lean here").
- **A figure for Hearsight**: the three tours drawn in three colours on the pads.

## Not verified

The site's Lean statement, as given in the brief, not compared line by line with the sources;
whether the counts are in the literature or the OEIS.
