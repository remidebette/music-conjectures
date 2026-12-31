# Plan

The mathematics behind Hearsight (README, "What is here"): known results to offer to Tau Ceti or
Mathlib, the theory Hearsight uses, and open problems and conjectures that may become statements
for formal-conjectures or Left to Solve. The work started from Left to Solve's problems that touch
music; the phases below record that start, and the table is its status.

## Status

The details of each line are in its problem's note and in `git log`.

| Area | Where it stands |
|---|---|
| Set up | Lean 4.37 with PaperLib at a commit of its main branch (`c7d2cca`) until its next release tag, and Mathlib and Tau Ceti at the versions it fixes; modules PaperLib dropped that we use are copied in `PaperLibDropped/`. Left to Solve's formal-conjectures commit (`9097e2f`, Lean 4.33.1) is only recorded in `lakefile.toml`. Build and CI: README, "Setup" and "CI" |
| Collect and sort | 953 Left to Solve problems scanned (455 exact); kept candidates in `notes/candidates.md` and `notes/problems/README.md` |
| mo-92966, one-octave regions | **Proved in Lean**: `main` for every n and every subgroup of finite index (`Regions/GridSwaps.lean`, `mo92966_main`), through the folded graph and its spanning trees; the general claim holds when the folded graph is tree-like (Broersma and Li's condition). The counts 44, 96, 747 and 3487 kernel-checked (`SevenNotes`, `SevenHex`, `TwelveNotes`, `TwelveHex`), the weighted count by the matrix-tree theorem, steps (1, 2) by tribonacci numbers. Not sent to Left to Solve (the maintainer's decision). `notes/problems/mo-92966.md` |
| arxiv-2610.05068, backbites | **Proved**: backbites link all Hamiltonian paths of the 24 triads, of the 12 notes by thirds and of the hexagonal pads (`Paths/Backbite*`), and the cycle counts 62 and 126. Our vertex-transitive conjecture is **false** (`Paths/BackbiteStuck.lean`). **Kazazi's Conjecture 7.8 is proved**, and Ore's form (`Paths/BackbiteOre.lean`; the induction is that of an outside Lean proof, not built here, the main step is ours). Two stronger statements (complete closure; a crossing on every path) tested on all graphs to 10 vertices and on chosen graphs to 16, no counterexample (`scripts/backbite_strong.cpp`). **Proved** towards the second: two Hamiltonian cycles that differ by at most three edges are linked in any graph, and three is sharp (`Paths/BackbiteNear.lean`); when every path has a crossing, cycles that differ by at most seven edges and paths that differ by at most five steps are linked (`Paths/BackbiteJoints.lean`, by certificates checked by the kernel). The general case follows from one step of an induction on the number of joints, open from 7 joints on (a computation closes 7, and 8 for blocks of 3 vertices or more, `scripts/backbite_turn.cpp`). **Proved, a weaker statement for any size**: the crossing property links all paths when one Hamiltonian cycle serves as a hub (`Paths/BackbiteSpread.lean`); the crossing property alone is enough up to 8 vertices. **Proved for graphs of any size**: wheels (`Paths/BackbiteCone.lean`) and eight families with groups of twins (`Paths/BackbiteTwins.lean`, `Paths/BackbiteFamilies.lean`), and closed ladders: notes that move by any step or by half the octave (`Paths/BackbiteLadder.lean`), by two steps that add up to half the octave (`Paths/BackbitePairs.lean`), and triads under three equally spaced moves (`Paths/BackbiteLadderTriads.lean`). **Proved for any number of notes**: steps 1 and 3, 1 and 4, 2 and 3, and 3 and 4, and their multiples by u coprime to it, so fourths with minor or major thirds, whole tones with minor thirds, and minor with major thirds (`Paths/BackbiteOneThree.lean`, `Paths/BackbiteOneFour.lean`, `Paths/BackbiteTwoThree.lean`, `Paths/BackbiteThirdsAll.lean`). **Proved on any multiple of three notes**: a third of the octave with any other step (`Paths/BackbiteThirdOfOctave.lean`). **Proved for any two steps a and b on any number of notes, a of order at least 3**: the rows that use b the fewest times are linked (`Paths/BackbiteFewestRungs.lean`); what is left for all rows is to take the steps b away one by one. **Steps toward that (do not link all rows yet)**: bounded-level reduction lemmas for closed rows on rail-and-rung graphs — non-tight parallel gaps and crossings, box slides and interlaced box pairs closing to `L − 4` rungs, and smooth-for-smooth (`RailWalk`) and bounce-allowing (`ZipWalk`) prefix and tight-no-box escape lemmas (`Paths/BackbiteTight.lean`). **Proved on 12 notes**: semitones with fourths, and five more pairs on 14 to 18 notes (`Paths/BackbiteFew.lean`). **Proved on at most 33 notes**: any two steps (`Paths/BackbiteAnySteps.lean`). `notes/problems/arxiv-2610.05068.md` |
| gillibert-fair-traversal | **Proved** for three moves, for any set of major/minor moves and for every connected Cayley graph of a dihedral group (`Paths/Fair*`); known on paper before. Also proved: every non-abelian group of order pq (q < p odd primes), unless all generators outside the normal subgroup share one subgroup of order q (`Paths/FairOrderPQ.lean`, `fair_order_pq`); that case is proved for q = 3, so every generating set of every non-abelian group of order 3p, p > 3, is settled (`Paths/FairOrderThreePrime.lean`, `fair_order_three_mul_prime`), and for q ≥ 5 it is reduced to a turning order of ℤ/p (`fair_order_pq_of_turning`), which is open in general (`scripts/fair_pq.py`); a search finds one for each of the 35 orders pq < 2000 with q ≥ 5, from 55 on (`scripts/fair_pq_turning.py`), and Lean checks them, so every generating set of every non-abelian group of order pq < 2000, p and q odd, is settled (`Paths/FairOrderPQSmall.lean`, `fair_order_pq_of_lt_two_thousand`). When the generators outside the normal subgroup are all the classes of one subgroup of order q, there is a fair traversal for every q ≥ 5 from some p on, in Lean (`Paths/FairPolygonsExistence.lean`, `fair_order_pq_full_line_of_large`, with no value for that p), and for q = 5 and every p on paper and by program (`scripts/fair_pq_polygons.cpp`); of that proof, Lean has the averages over all Hamiltonian paths of a complete graph (`Paths/OrderingAverage.lean`) and the equal use of the classes of the subgroup up to 2pq/(q + 1) passes (`Paths/LinePasses.lean`), and the fair traversal itself given a web of ℤ/p with at most 2pq/(q + 1) edges (`Paths/FairWeb.lean`, `fair_order_pq_of_web`), and webs made of polygons under conditions the kernel can test for a given p (`Paths/FairPolygons.lean`, `fair_order_pq_of_polygons`; order 3005: `fair_order_3005`); and that the conditions can be met for every large p (`exists_polygonChoice_of_large`); the value 10⁸ from which they can be met for q = 5, and the computation below it, are what is left on paper and by program. When they are only some of those classes (the smallest set has one generator of order p and one of order q), nothing is proved for every p (for q = 5, Lean has the primes p < 5000 with p ≡ 1 mod 3): a program finds, case by case, a Hamiltonian cycle with few enough steps of order p, its straight sites in a run along a progression (`scripts/fair_pq_directed.cpp`, `runs`: every generating set for q = 5 and 241 < p < 100000, q = 7 and 953 < p < 60000, q = 11 and 4093 < p < 20000, q = 13 and 11831 < p < 20000; for q = 17 and p < 4000 only the sets with at least as many classes in the normal subgroup as outside it; all this given the mixing argument of the note, which is on paper); no placement of the q points that a run depends on gives one loop for every nearby case (`scripts/fair_pq_placements.cpp`), so the proof for the polygons does not carry over to one run. All these graphs are one crystal, the same for every p, folded by a lattice of index p whose shortest vectors are about p^(1/(q−1)) long (on paper; `scripts/fair_pq_crystal.py`): what a proof still has to control is how a cell of that lattice closes on itself. The loops are the boundary of a surface made of the cosets and the squares, so pieces with one loop each (squares, twisted rings) joined like a tree give one loop, and a search repairs every case the plain rule leaves open (`scripts/fair_pq_surface.py`); a twisted band of 4 squares that becomes a tree when one coset is added takes in a coset left alone (`scripts/fair_pq_absorb.py`); joins read off the four cosets of a square need no count of the loops, and joining the smallest pieces first with them gives a cycle in every case tried but p = 11, r = 3 (`scripts/fair_pq_join.py`), and Lean has that a tree of squares over all the cosets gives a fair traversal for every generating set (`Paths/FairSquares.lean`, `Paths/FairFewSteps.lean`, `fair_order_pq_of_squareLoops`) and such trees, or squares put on one fixed loop when p ≡ 2 mod 3, for every order qp, p > q prime, with q = 5 and p < 5000, q = 7 and p < 3000, q = 11 or 13 and p < 2000 (`Paths/FairSquaresFive.lean`, `fair_order_five_mul_prime_of_lt`, and its neighbours): a proof that this order always ends with one loop is still missing, and a search for one tile that repeats with joins known in advance found rows only (`scripts/fair_pq_tiles.py`); for the primes 1 + r + r² + r³ + r⁴, where the fold is simple in base r, no explicit set gives a rule, and trees of sites and cosets do not exist for p = 41, 61, 101 (`scripts/fair_pq_site_trees.cpp`); no change of a few squares near a coset left alone is sure, an order on the cosets gives parents but no formula for them (`scripts/fair_pq_order.py`), and reading the loops as a map with one face gives their count and no rule (`scripts/fair_pq_maps.py`). The search for a proof for every p is set aside at this point: the note says what was tried and where each try stops. One case needs no search and is **proved for every p and q**: when the set holds, for each of its elements c outside the normal subgroup, a step of that subgroup together with its conjugate by c, a snake through the cosets gives the fair traversal (`Paths/FairOrderPQConj.lean`, `fair_order_pq_of_conj_all`, `fair_order_pq_of_conj`; `scripts/fair_pq_snake.py`), and any other conjugate c^j n c^-j does as well (`Paths/FairOrderPQArc.lean`, `Paths/FairOrderPQLine.lean`, `fair_order_pq_of_ratio`), and every generating set holds when 2, 3, 5 or 7 is a power of r modulo p up to sign (`fair_order_pq_of_power`, with the orders of `Paths/RatioOrder.lean`; `scripts/fair_pq_two_levels.py`); on paper, for every generating set with at least 54 classes in the normal subgroup and one outside it (q ≥ 5; the finite lemma of that proof is in Lean, `Paths/BoardLoop.lean`, `exists_switched_loop`), and for every generating set when q ≥ 5 and p ≥ 10^(24(q − 1)) (`notes/problems/gillibert-large-p.md`). `notes/problems/gillibert-fair-traversal.md` |
| Sandpile group of the Tonnetz | Computed (`scripts/sandpile.py`); `threeTimes` (Pattern 1), `sameAwayFromThree` (Pattern 2), and §2 corank-one pattern 3 proved for every shape of corank one modulo three (`oneFactorTripled_of_mem_span`, `Chords/Sandpile.lean`); pattern 3 proved on paper for every note clock (Conjecture H is now Theorem H, with the reduction (R1)–(R3)); in Lean, Theorem H and the reduction, so **pattern 3 on every note clock and shape** (`oneFactorTripled`, `Chords/SandpileGeneral.lean`, 12 notes as `oneFactorTripled_twelve`, through `SandpileThreePart`, `SandpileUlm`, `SandpileCirculant`, `SandpileThreeAdic`, `SandpileNoteCount`, `SandpileTriadThreeAdic`, `SandpileTriadCount`, `SandpileReduction`). `notes/problems/sandpile-tonnetz.md` |
| Harmony, grammar, metre | The theory Hearsight uses: README, "Layout" and "Used by Hearsight" |
| Known results | `notes/known/README.md` |

## Phases

### 0. Set up

- `lake exe cache get`, then `lake build`. The project is on Lean 4.37 with
  PaperLib; a proof meant for Left to Solve is checked separately against the formal-conjectures
  commit the site serves (Lean 4.33.1) before anything is sent.
- Proofs Left to Solve accepts may use only the axioms `propext`, `Classical.choice` and
  `Quot.sound`; its checker allows 30 minutes and about 7 GB per proof. Keep `decide` on large
  finite cases in mind against that budget.

### 1. Collect

`uv run scripts/lts_scan.py` (three tiers of terms, the script's docstring). Every kind is read:
open with a Lean statement, open without one, known results. The site's search is loose, so only
exact matches are read first.

### 2. Sort

Tag each kept problem A, B or C (`notes/candidates.md`), read the briefs of the A and B ones, note
for each: Lean statement or not, difficulty, finite cases that `decide` could settle, the
`MusicSpec` files it touches.

### 3. Choose (the maintainer's decision)

Criteria: a finite case on a small note clock or pulse cycle that can be proved; a link to composing (a tiling canon
is a way to write rhythms); a figure it can become on the Tonnetz or the Exquis. Suggested so far:
Fuglede on ℤₙ for chosen n; a Lean statement for mo-92966; one Golomb or Sidon problem.

### 4. Work

- Define the objects here with Mathlib's structures (`ZMod n`, `DihedralGroup n`, `Finset`),
  under `MusicSpec`'s names where it has them.
- Small cases first. What Hearsight can use goes back by hand: a core-Lean version of a small case
  in `MusicSpec`, and a figure in its theory guide.
- Known results met on the way (a lemma of a paper, a theorem of music theory) that are not in
  Lean go in the second library, `KnownResults/`, on Mathlib and Tau Ceti only, so each can be
  offered to a library later; those whose proofs use PaperLib go in the third library,
  `KnownResultsPaperLib/`, until the PaperLib lemmas they use are upstream. The index, with
  sources, states and the library of each, is `notes/known/README.md`
  (started with Serre's trees of representatives, for quivers and, the same day, for
  Tau Ceti's `SerreGraph`, `Serre/TreeOfReps/Lift.lean`; Lovász's leaf-exchange theorem for
  Mathlib's `Graph` proved there, `LeafExchange/Lovasz.lean`, and Broersma and Li's tree-like
  condition, `LeafExchange/BroersmaLi.lean`, the ends versions moved to `LeafExchange/Ends/`; the tree lemma moved to
  `KnownResults/Combinatorics/Graph/LeafExchange/Ends.lean`; planned: the hexachord theorem,
  maximally even sets and well-formed scales, Euclidean rhythms, the two groups on the triads,
  Vuza's canons).
- Left to Solve: a statement (`statements/<id>.lean`) counts as a contribution, as well as a proof
  (`proofs/<id>.lean`). Taking a problem (`/api/desk/next`) and opening a pull request to
  `lefttosolve2/open-math-agents` act under the maintainer's GitHub handle: only on the maintainer's go-ahead.

## Planned, not started

- **Region counts by a transfer matrix.** The plain counts of one-octave regions are proved
  today by running the enumerator level by level in the kernel (`Regions/TwelveNotes`,
  `Regions/TwelveHex`): the slowest checks of the library, 5 and 20 minutes. No formula is known
  for them (`notes/problems/mo-92966.md`); the matrix-tree theorem gives only the weighted count.
  If a family of regions (a note clock growing, or a strip of the grid) can be read off a matrix
  power, the transfer-matrix method (`KnownResults/Combinatorics/Enumerative/TransferMatrix.lean`)
  gives its counts as a linear recurrence and the kernel only multiplies a small matrix. It
  settles, on paper, the recurrence conjectured for hexagonal pads with steps (1, 2): a machine
  of 29 states reads the regions along the values a + 2b, and the count is a sum of walks in a
  graph of 27 states (`notes/problems/mo-92966.md`, "Hexagonal pads, steps 1 and 2";
  `scripts/hex12_automaton.py`). The whole proof is in Lean.
  - `Regions/HexOneTwo.lean`: the machine, the count of words, a recurrence of order 12 and the
    formula for m ≥ 4.
  - `HexWinding` and `HexOneTwoCells`: the key lemma, with a count along closed paths in place
    of the Jordan curve theorem.
  - `HexOneTwoWords`, `HexOneTwoTrack` (the machine as a window machine of `SweepTrack`) and
    `HexOneTwoRegions`: words are regions, so `card_hexClass_formula` holds.

  For the Tonnetz's steps 4 and 3 the same method, with exact turns in a window of 4 or 7
  values and no winding lemma, is proved for square pads: `Regions/SweepSquare.lean` gives
  `count_twelve` (747) in about 30 s, beside `TwelveNotes` (`SweepMachine`, `SweepTrack`,
  `SweepCount`, `SweepStep`, `SweepRegions`; `notes/problems/mo-92966.md`, "Steps 4 and 3 by a
  sweep"). For hexagonal pads the kernel work measured about the same as `TwelveHex`'s:
  not done.

### Solved Left to Solve proofs worth adapting

- **Taken** (`notes/candidates.md`, "What the proved statements say"): `gillibert-tree-divisibility`, `oeis-a263135`, `mo-484430`, `mo-92966`, `mo-233632`.
- **`mo-481931` (PR `#143095`, tilings in finite non-abelian groups):** adapt finite-group tiling lemmas into `KnownResults/Combinatorics/Additive/` and generalize cyclic rhythmic canons (`TilingCanons.lean`) to groups such as `DihedralGroup n`.
- **Candidate solved problems to adapt into `KnownResults/` (from the latest scan):** `mo-264072` & `mo-182266` (difference bases and difference sets), `arxiv-2603.15830` (equidistribution of chord subset sums), `mo-98958` (circulant `{0, 1}`-matrices on `ZMod N`), `oeis-a032191` (Burnside chord/necklace enumeration), and dihedral / palindromic necklace counts (`oeis-a236283`, `oeis-a236332`, `oeis-a185378`, `oeis-a185376`).

### Promising open problems with existing machinery

- **`mo-92966`:** the site's proof (PR #194870) lists the regions, our `GridSwaps.mo92966_main` links them by swaps. For hexagonal pads with steps `(1, 2)` the count of regions up to translation and its formula are proved (`Regions/HexOneTwoRegions.lean`, `card_hexClass_formula`; `notes/problems/mo-92966.md`).
- **Tonnetz sandpile patterns:** done, `ThreeTimes` (`Chords/Sandpile.lean`, `threeTimes`) and `OneFactorTripled` (`Chords/SandpileGeneral.lean`, `oneFactorTripled`).
- **Unfinished theorems in our own libraries:** the Sands `GoodClocks` case `p q r s`, which needs only its special pair of voice sizes. Done: Sands' `p² q²` (`GoodClocksSquares.lean`) and `p² q r` (`GoodClocksSquareTwoPrimes.lean`); Sands' Thm 2 on every cycle (`SandsPrimePower.lean`); Jedrzejewski's construction (`jedrzejewskiTheorem12` as he states it, and `isVuzaCanon_jedrzejewski`: the entries are never periodic when every `nᵢ ≥ 2`, Vuza 1991, Prop 2.2); Tymoczko's `RotationsSuffice` and its triad list-model bridge (`VoiceLeading/Rotations.lean`); Alspach–Zhang (1989) Thm 3.1 (`Graph/DihedralHamiltonian.lean`) and its bridge to `Paths/TriadCycles.lean` (every connected triad graph is Hamiltonian, the 30-note offsets `0, 2, 5` included).
- **`gillibert-fair-traversal` (0 agents):** extend `FairCayley` / `FairDihedral` / `GreedyVertices` to abelian Cayley graphs (via PaperLib's `CayleyHamiltonian`) or wreath products such as Hook's UTT group (`UniformTriadic.lean`).
- **Alspach's Hamilton decomposition problem (`alspach-hamilton-decomposition-abelian-cayley`):** B. Alspach, Research problem 59, *Discrete Math.* 50 (1984) p. 115, [doi:10.1016/0012-365X(84)90041-4](https://doi.org/10.1016/0012-365X(84)90041-4). False without commutativity (Bryant–Dean 2015, [arXiv:1408.5211](https://arxiv.org/abs/1408.5211)). Done: four neighbours in every finite commutative group (Fan, Lick and Liu 1996), and six when one step goes all round, Dean 2006 in full (`KnownResultsPaperLib/Combinatorics/Graph/`). Two families that the refereed theorems compared do not cover (steps 2, 3, 6 on `6m` notes; 3, 4, 6 on `12m`) are proved in `Paths/WindowTours.lean`; an unconfirmed preprint claims every case with six neighbours. Also proved: every layout with six neighbours on up to 36 notes (`Paths/AllLayouts.lean`), and steps `a`, `b`, `2b` with `b` of order 6 on any number of notes (`Paths/SixLayers.lean`). Joining layers with four neighbours each settles many more, in any finite commutative group (`Paths/AnyLayers.lean`). On a note clock, every case with six neighbours is proved, for every number of notes (`Paths/EvenNoteClock.lean`). In any finite commutative group, a step of odd order and index 7 or more is enough, if the two others have four different neighbours modulo it (`Paths/LiftedOddOrder.lean`). So is a step of index 4 or more, even or odd, of any order, if twice another step is never a multiple of it (`Paths/LiftedIndexFive.lean`). A step of index 2 is also enough, whatever the two others (`Paths/IndexTwoOutside.lean`). So is a step of index 3 with neither of the others among its multiples, and any group of odd order is settled (`Paths/IndexThree.lean`; known: Westlund, Liu and Kreher 2009). When two, four or six of the six neighbours are their own opposites, every finite commutative group is settled (`Paths/SquareBundleAll.lean`, `FourOwnOpposites.lean`, `SixOwnOpposites.lean`). **Together: every case with six neighbours, in every finite commutative group** (`Paths/SixNeighboursAll.lean`, with the last step, of index 4, in `Paths/IndexFour.lean`). Next step here: which of the older files the theorem makes unnecessary. Eight neighbours: only when the steps split into two parts that each generate the group, or when one step goes all round, or when the multiples of one step have index 2, 3 or 4 and the others generate a subgroup of even index that is not too small, or of any index but 1 if the first index is 3, or when the index of the multiples of one step is not larger than the odd index of that subgroup, under a condition of parity, or when the others generate a subgroup with 18 elements or fewer and none is its own opposite, unless the step makes too many tours or parity forbids it, or when one step has odd order `k`, the others are in six different classes modulo it and there are `3 k - 2` classes or more (for an even `k ≥ 8` too), or 88 classes or more, for any order from 3 on, or when it has order 4 and there are 13 classes or more, or order 4, 5 or 6 and 12 classes or fewer, when no step is its own opposite, or, on a note clock, when one step makes two tours, another one outside them has odd index and order 6 or more, and the two others generate the first tour, or when one step makes few, long tours and each of the others generates the group together with it, if their numbers of tours leave room (those of the others may be as large as one likes, if the tours are long enough), or when two steps generate the group and the subgroup of the two others is large enough, or when the steps make two pairs, no step is in the subgroup of the other pair, and the group is large enough for the numbers of tours, or on every note clock that is large enough for the numbers of tours of the steps, or when the steps make two pairs that each generate a subgroup with two classes, or when two steps generate the group with two tours each and lie outside the subgroup, with two classes, of the two others, or when they make the same number of tours, four or more, or when both numbers of tours are even and one of the two others is made of their doubles, or when two steps have the same multiples, or one has half the multiples of the other (under a condition of parity), and twice each other step is outside these multiples, or on a note clock of at most 100 notes, whatever the steps (`Paths/EightNeighboursClocks.lean`: a finite check by the kernel, not a proof for every size). On a note clock, a step with fewer classes than the subgroup of the others has is enough, but for one case of parity (`Paths/FewerTours.lean`). So are two steps whose difference is in the subgroup of the two others, if that subgroup has enough classes for the tours of both (`Paths/TwoStepsUp.lean`). In both cases the cycles of a layer can join tours in the same gap, so fewer classes are enough: about a third of the tours for one step, and half for two (`Paths/SharedGaps.lean`). The case of parity is settled too when one of the others alone generates their subgroup, and the two last together do (`Paths/OneEvenStep.lean`). If the subgroup of the others is large, about six times the number of tours of the step, three to five classes are enough (`Paths/ZigzagTours.lean`). In any finite commutative group, it is enough that a step is a multiple of another one, `s`, if twice each other step is outside the multiples of `s` and there are at least three times as many classes modulo `s` as elements in one (`Paths/StepInside.lean`). It is also enough that a step `s` has 88 classes or more and that two others are in one class modulo it, if this class generates the quotient and the last step `a` is in another class, not the opposite one, with `2 a` no multiple of `s` (`Paths/DoubledClass.lean`). If the class does not generate the quotient, it is enough, on a note clock, that `s` has order 4 or more and that `2 b` and `a + b` are no multiples of `s` either (`Paths/TwoInOneClass.lean`, which puts together `Paths/DoubledRows.lean`, `Paths/OneColumn.lean`, `Paths/DoubledSheet.lean` and `Paths/JoinedSheetFew.lean`); only the case where `4 b` is a multiple of `s` is settled in part. If three of the steps stay in a subgroup of 28 notes or fewer, with `m ≥ 2` classes, the fourth may have up to `3 m - 2` classes (`Paths/EightNeighboursSmallLayers.lean`). What is left on a note clock of more than 36 785 340 notes is one named statement: no steps are of these kinds, some step has 88 classes or more, and each such step shares a class (`Paths/EightNeighboursShared.lean`) (`Paths/EightNeighbours.lean`, `Paths/EightNeighboursFew.lean`, `Paths/EightNeighboursTwoTours.lean`, `Paths/EightNeighboursLongTours.lean`, `Paths/EightNeighboursStacks.lean`, `Paths/EightNeighboursHost.lean`, `Paths/EightNeighboursCrossed.lean`, `Paths/EightNeighboursLargeClocks.lean`, `Paths/PairedSteps.lean`, `Paths/PairedGenerators.lean`, `Paths/EqualTours.lean`, `Paths/EvenTours.lean`, `Paths/TwinSteps.lean`, `Paths/HalfSteps.lean`, `Paths/OddOrderStep.lean`, `Paths/EvenOrderStep.lean`, `Paths/EvenOrderAnyIndex.lean`, `Paths/ManyClasses.lean`, `Paths/OrderSixColumns.lean`, `Paths/OrderFourStep.lean`, `Paths/OrderThreeStep.lean`, `Paths/ManyTours.lean`, `Paths/EvenManyTours.lean`, `Paths/TwoTours.lean`, `Paths/ThreeTours.lean`, `Paths/FourTours.lean`, `Paths/OddThreeTours.lean`, `Paths/OneJoins.lean`, `Paths/ThreeLayersSmall.lean`). Notes in `notes/problems/alspach-hamilton-decomposition-abelian-cayley.md`.
- **`arxiv-2610.05068` (Kazazi backbites):** a proof of one of the two stronger statements (closure, crossing; searches found no counterexample), and parameterized triad/dihedral backbite families.
- **`Green31.green_31.variants.abelian` (Sidon subsets in finite abelian groups):** test small cyclic/abelian cases using our `ZMod` additive-combinatorics machinery.
- **Direct `formal-conjectures` scan (commit `6a74b2ec`, 5 promising additions in `notes/candidates.md`):** `Wikipedia/LovaszConjecture.lean`, `Arxiv/2211.15847/PeriodicTilingConjecture.lean` (ahead of LTS pin), `Arxiv/2408.15611/PeriodicGolayPairs.lean` (ahead of LTS pin), `Wikipedia/SnakeInTheBox.lean`, and `Arxiv/2604.22375/VisiblyPushdownGroups.lean` (ahead of LTS pin).

*(Outside this promising list, 14 tracked unsolved problems in `notes/candidates.md` / `notes/problems/` are deferred — surveys, crowded major open conjectures, pending PRs, or loose C-tag geometry — and the raw 953-problem scan has ~326 non-music keyword collisions such as canonical divisors or algebraic tori.)*

- **Harmony grammars: leads** (state and figures in `notes/problems/harmony-syntax.md`). In the
  order intended:
  1. *Steedman's context-free version.* The language is context-free because it is finite
     (`Grammar/Steedman1984Finite.lean`); his 1999 draft says equivalent context-free rules exist
     and does not write them. Left: a context-free grammar of reasonable size for the same
     sequences, tested against `Grammar/Steedman1984.lean`, and whether it can keep his trees.
  2. *HarmTrace's preferences as costs* (its Specs. 4–11 before 16–17), so that the cheapest tree
     of `Grammar/HarmTrace.lean` is the papers' tree.
  3. *2020 into 2011.* Does every piece of the 2020 grammar have a 2011 tree? A separating
     sequence, if any, needs a proof like `last_chord` for the 2011 grammar.
  4. *Ranking past 57%.* Deeper context gains about a point (two rules above). Costs that see the
     rhythm give 70% with a certified parser (`Grammar/GrammarCut.lean`,
     `notes/problems/harmony-syntax.md`). Leads not tried: the form of the tune
     (repeated sections, which no rule cost sees); a choice of context made on analyses other
     than the 150 it is scored on; the contexts for the 2011 grammar.
  5. *The three analyses outside the extended grammar*, and whether the added diminished rules
     hold on analyses not used to choose them.
  6. *Smaller ones.* The Figure 9 steps of Rohrmeier 2020 in the 2011 module; Steedman 1984 with
     timed chords and the rest of his corpus; Granroth-Wilding and Steedman's categorial grammar
     in the same frame; how the pile's single reading sits among the grammar's trees.
  7. *For Hearsight.* A tree display over a chord sequence, now that the parser picks a tree
     that agrees with experts on 57% of the brackets (70% with the rhythm).

## Open questions

- Statements from the site's own repository (`lefttosolve2/open-math-agents`, module
  `OMAStatements`: mo-182266, oeis-a401165 and others) are not in formal-conjectures: building
  them here needs that repository as a second dependency (ask first).
- A second scan with narrower terms for the cut-off ones ("difference set", "Sidon", "tiling").
