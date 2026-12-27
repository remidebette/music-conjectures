# alspach-hamilton-decomposition-abelian-cayley: a note graph split into closed tours

| | |
|---|---|
| Id on Left to Solve | `alspach-hamilton-decomposition-abelian-cayley` (open, Lean statement `OMA.S_alspach_hamilton_decomposition_abelian_cayley.main`) |
| State here | the hexagonal pads' decomposition proved in Lean (`MusicConjectures/Paths/HexTours.lean`, `isHamiltonDecomposition_hexNotes`, PaperLib's `IsHamiltonDecomposition`); the counts 126, 24, 14 306 and 171 888 computed only (`scripts/hamilton_tours.py`). Four neighbours, and six when one step goes all round, proved in Lean (`KnownResultsPaperLib/Combinatorics/Graph/FourNeighbours.lean`, `DeanSix.lean`). Six neighbours on a note clock proved in Lean for every number of notes (`MusicConjectures/Paths/EvenNoteClock.lean`). Nothing sent |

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
  neighbours (4: also G. Fan, D. R. Lick and J. Liu, Discrete Math. 158 (1996) 49-62, Theorem 3.6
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
- **Two preprints of December 2026 claim more; they are not refereed, and we know of no confirmation.**
  - Q. Peng and P. Wu, "Hamilton decompositions of six-regular abelian Cayley graphs" (14 December
    2026), Theorem 1: every connected case with 6 neighbours. Their Lean package (repository
    `zxcipo753/alspach-six-regular-abelian-cayley`) proves this statement from five published
    theorems taken as hypotheses (4 neighbours; odd order; Dean 2006; Westlund 2012 and 2014). We
    did not compile it or check its proofs.
  - P. Wu and Q. Peng, "Hamilton decompositions of abelian Cayley graphs in all even valencies"
    (13 December 2026), Theorem A: every even number of neighbours from 4 on, when at most one step
    (counted with its opposite) can be left out with the rest still generating the group.

  Below, "not covered" means: by no published theorem in this list. If the first preprint is right,
  nothing with 6 neighbours is left open.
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

## Proved in Lean here

- **Four neighbours** (`FourNeighbours.lean`, `isHamiltonDecomposableInto_two`): any finite commutative
  group, any `a`, `b` that generate it with `a`, `-a`, `b`, `-b` different. This is Bermond, Favaron and
  Maheo's theorem without the steps equal to their own opposite. The proof is our own: lay the
  group out in columns, exchange the two colours on one square per gap between columns, at heights
  0, 1, 0, 1, … then 0, 1, 2, …, and follow the ends (`SwitchedTorus.lean`).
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
- **54 families** (`MusicConjectures/Paths/WindowFamilies1.lean` to `6`, generated by
  `scripts/alspach_families.py`), each with its base number of notes and its period, such as steps 4, 5,
  10 on `30 + 20j` notes. Together they contain, up to multiplication of the steps by a unit, all 79
  cases of the table below (the four that a first search missed have a pattern in other steps: 2, 5, 10
  on 30 notes becomes 4, 5, 10). `UncoveredCases.lean` proves each of the 79 in Lean, through a unit
  (`settled_uncoveredCases`); that these 79 are what the refereed theorems compared leave is the
  script's finding, not a Lean fact. Beyond the table they cover little: up to 200 notes the refereed theorems compared leave
  3 269 choices, and the families leave 2 879 of them.

- **Every layout on up to 36 notes** (`MusicConjectures/Paths/AllLayouts.lean`,
  `layouts_le_thirtySix`): any three steps with six different neighbours that together reach every
  note. `layouts_12` and `layouts_24` are the cases of 12 and 24 notes. A step going all round is Dean's
  theorem; for the 77 other choices, up to a unit, the kernel checks three tours each
  (`Layouts1.lean` to `6`, `scripts/alspach_layouts.py`). The same up to 48 notes would take 200
  certificates, up to 60 notes 440.
- **Patterns that stretch in a step** (`StretchTours.lean`, `Pattern.stretch`): when the largest step
  `c` can be cut at `m` places `g + j c`, with no smaller step of changed colour across a cut, and
  `n - m c` and the smaller steps divide `M`, one certificate settles steps with `c + q M` on
  `n + q m M + j` notes. Example: steps 2, 3, `6q + 24` on `12q + 54 + j(6q + 24)` notes, for all `q` and
  `j`.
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
  - *Why it was missing.* Both shifts are always even here, and when the graph of the classes is bipartite no exchange with `s`
    alone can leave three closed tours, by the parity of the item above.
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
    This part needs only `d ≥ 4`: at index 4 there is one exchange. It settles 836 choices at index 4 that no other theorem here does.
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
- **Patterns on a finite quotient, 77 of them** (`QuotientPattern.lean`, `QuotientSheets1.lean` to `5`). The method of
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
  - *Products of three note clocks* (`scripts/alspach_groups.py 72 3`): of 11 488 choices, 6 308 are settled and 5 180 are
    left. `LiftedOddOrder.lean` and `IndexTwoAll.lean` settle none of these. In all of them, for each choice of the two steps that stay in
    the layer, a homomorphism to `ZMod 2` stands in the way. 1 792 are on `ZMod 4 × ZMod 4 × ZMod 4`, where the three steps are
    a basis: 4 layers, and 16 tours of the third step. In the 3 388 others,
    for every order of the steps with `x ≥ 2`, the third step makes more than `2 x` tours, or `x a` is 0 or its own opposite.
    `alspach_groups.py` does not try the patterns of `QuotientSheets1.lean` to `5`. They settle all the 5 180, which are 18 choices up to
    symmetry.
- **Every group of up to 160 elements, up to symmetry** (`scripts/alspach_lattices.py 8 160`, computation of the hypotheses, not
  proof). The choice of `s`, `r`, `t` is known up to isomorphism by the lattice of the relations `x s + y r + z t = 0`. So the count is
  exact, over all groups that are not cyclic, with six different neighbours: 14 251 choices up to the order and the signs of the steps.
  The theorems settle 13 633, the patterns alone 124, and `LiftedOddOrder.lean` and `IndexTwoAll.lean` the 494 others. None is left.
  - *From 161 to 200 elements*, 13 616 choices, and *from 201 to 240*, 19 635. The blocks below settle alone 22 and 18 of them, and the next item
    23 and 12. `LiftedOddOrder.lean` and `IndexTwoAll.lean` settle 470 and 553. None is left up to 240 elements.
- **Walks that close at different heights** (`WalkSheet.lean`, `LiftedTours.Sheet.Each.isHamiltonDecomposableInto`). The patterns above are three closed
  walks on a finite quotient, and they ask that the three walks close with the same sum of steps. Nothing needs this: each sum must generate the
  kernel, and the three can differ. Smaller quotients then serve.
  - *A parity rule tells which quotients can serve.* Each step is taken once from each class, forwards or backwards. So the sum of the three heights
    has the parity of the number of classes in each step. When the kernel has even order, each height is an odd multiple of its generator, and so is
    their sum. This excludes most small quotients (`even` in `scripts/alspach_own_patterns.py`; used in the search, not proved in Lean).
  - The 30 patterns (`WalkSheets1.lean` to `3`, `scripts/alspach_walk_patterns.py`) serve the 35 choices that were left from 161 to 240 elements. 29 of
    them have 16 to 80 classes and serve infinitely many groups each. For `(1, 0, 7), (0, 8, 14), (0, 0, 28)`, with 224 elements, the pattern is on
    the group itself, and proves nothing above.
- **Blocks of layers that can be inserted, for every length** (`StepBlocks.lean`, `StepBlockCheck.lean`, `StepBlockStocks1.lean` to
  `4`). The group is cut into layers, copies of a group `H`; each step stays in its layer or climbs by one. A *start* is three tours on `n`
  layers. A *block* of `d` layers ends with the same colours as the start, and leads each strand to the place above the one where it
  enters. Then the block can be inserted any number of times, so `n + k d` layers have three tours for every `k`
  (`StepBlocks.isHamiltonDecomposableInto_of_block`). The number of tours of a step does not matter.
  - The kernel checks 30 such pairs, with 8 to 44 places in a layer, a start of 4 or 5 layers and a block of 2
    (`scripts/alspach_blocks.py`). Each serves an infinite family.
  - `BesideNoteClock.lean`: `ZMod 2 × ZMod 4 × ZMod n` for every even `n ≥ 4`, with `r` round the note clock of `n` notes, `4 s = 0` and
    `2 s + 2 t = 0`.
  - *Why the exchanges of `LayerStages.lean` do not reach these.* When `x a` is 0 or its own opposite and `x` is even, parity stands in the way if
    each layer holds the same two tours. And `x a = 0` gives as many tours of `a` as places in a layer, while one exchange for each colour in
    each gap joins `2 x` tours at most.
  - *What is left.* The search is quick when the layers close where they start, and often fails otherwise. No argument here finds a start and a
    block for every `H`: a proof for all groups needs one that grows with `H` too.
  - The unconfirmed preprint claims all these cases.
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
- ~~**More patterns for `WindowTours.lean`**~~: **done** for the 79 cases of the table
  (`WindowFamilies1.lean` to `6`, see "Proved in Lean here").
- ~~**Patterns that stretch in a step**~~: **done** (`StretchTours.lean`). Seven of the 54 patterns
  stretch (`scripts/alspach_stretch.py`).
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
    - a step of index 2, when the two others generate the group (`IndexTwoGroups.lean`, `IndexTwoAll.lean`);
    - a step of odd order and index 7 or more, `±r`, `±t` different modulo it, or index 6 or more and `r = ±t` modulo it (`LiftedOddOrder.lean`);
    - a step of even index 6 or more and `r = ±t` modulo it (`LiftedSameClassAll.lean`);
    - a step of even order and even index 8 or more, `±r`, `±t` different modulo it, when another step has odd index (`LiftedOddStep.lean`), or when no
      homomorphism to `ZMod 2` sends `s` to 0 and `r`, `t` to 1, the order being 6 or more (`LiftedOddRing.lean`);
    - `ZMod k × ZMod n × ZMod m` with one step round each, `k` from 3 to 6, `n` and `m` even (`ThreeNoteClocks.lean`).
  - *Proved at every size under a condition on numbers*, to be tested for each choice: the theorems on layers (a bound on the number of tours, and parity), the
    straight zigzag and the single square (`LiftedStraight.lean`, `LiftedSwitchGroup.lean`, `LiftedOddLines.lean`, `LiftedOneSide.lean`), and the whole tours (`LiftedWhole.lean`, `LiftedThree.lean`: a shift
    prime to an order). Each serves infinitely many groups. That together they reach every choice of a kind is a count up to a size, not a theorem.
  - *Resting on finite patterns.* Up to 160 elements, 124 of the 14 251 choices up to symmetry are settled by the patterns of `QuotientSheets1.lean` to `5` and by no theorem above:
    - 104 are in products of three note clocks and 20 in products of two. All have an even number of elements, 16 the least, and all three steps have even index, 4 or more.
    - The least index of the three is 8 in 69 of them, 12 in 18, 16 in 15, 4 in 14, 6 in 6, 10 in 1 and 24 in 1.
    - From 161 to 240 elements, the blocks of layers (`StepBlockStocks1.lean` to `4`) settle 40 more alone and the walks of `WalkSheets1.lean` to `3` 35.
    - A pattern or a block often serves infinitely many groups, but no argument here finds one for each group. `LiftedPattern.lean`, counted with the theorems, is of this kind too.
  - *So*: up to 240 elements no choice is left, and above that, a choice outside the first list needs its conditions tested. The gap for every size shows most in products of three
    note clocks where the three steps have even index.
- **What other finite commutative groups still need.** The theorems for layers of 17 elements or more
  hold in any of them. Missing:
  - *Small layers that are not cyclic*, such as 3 × 3 or 2 × 8 elements. The certificates would work the same
    way; only cyclic layers are in the table. `SmallLayersGroup.lean` states it for any group.
  - *Parity with an even number of layers.* On a note clock `x` is then always odd. In a product it can be
    even; the first and the last layer are then run in opposite directions, and the exchange in the last
    gap cuts the tour instead of turning it.
  - *Parity with `b` or `c` of even index in `H`*: our tour of a layer with the pair of edges needs
    both odd.
  - *A step `s` of even order and even index, no step of odd index.* `LiftedStraight.lean`,
    `LiftedOddRing.lean`, `LiftedSwitchGroup.lean`, `LiftedOddLines.lean` and `LiftedOneSide.lean` leave 1 368 choices up to 72 elements
    (`scripts/alspach_even_order.py 72`; the theorems on layers may settle some).
    - In 1 044, `s`, `r` and `t` are three different elements, none 0, of the group modulo its doubles. No square
      passed the same way was found by computer in any choice tried, so an odd shift seems needed.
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
      different elements, none 0, that generate the group, with `2 a = 0` and `2 b = 0`, give three Hamilton cycles, with no condition on the size.** The items below on
      this kind of choice came first and are special cases.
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
    - *Every group of `4 n` elements, `n` odd and 7 or more* (`FibreOdd.lean`, `FibreSwitches.isHamiltonDecomposableInto_of_odd`): **`±s`, `±r`, `a`, `b`, six
      different elements that generate the group, give three Hamilton cycles.** Let `K` be `0`, `a`, `b`, `a + b`. The proof is our own:
      - The graph of the quotient by `K` has four neighbours. By the theorem of Bermond, Favaron and Maheo (above, in Lean in `FourNeighbours.lean`)
        it splits into two Hamilton cycles `C` and `C'` of `n` fibres. (If `s` and `r`, or `s` and `-r`, have one class, the item below applies.)
      - Each of them lifts to 2 or 4 cycles of the group (`FibreLift.lean`). A *switch* between two fibres takes two
        parallel edges of a lift and gives it two edges `z — z + a`, or two edges `z — z + b`, in exchange (`FibreSwitches.lean`).
      - A run of switches on `C`, along `a` and `b` in turn, joins all the fibres but one or three. When the number of switches is odd, one label can
        be chosen so that `C` is one tour (`FibreTours.lean`, `Keeps.one_long`).
      - Each fibre left out is joined by one switch on `C'`. One switch joins two lifts, three switches join four. The switches form a tree on the fibres,
        so the third colour is one tour too (`FibreTree.lean`).
      - *Why `n` is odd.* On paper: the tree has `n - 1` switches. When every step changes the parity of the place, each switch changes the number of tours of two colours by one, and
        the count fits only for `n` odd. For `n` even, this stands in the way in some of the choices left below.
    - *`n` even, a step of odd index with `a + b`* (`FibreEven.lean`, `FibreSwitches.isHamiltonDecomposableInto_of_index_odd`): **`±s`, `±r`, `a`, `b`, six
      different elements, generate a group of `4 n` elements, `n ≥ 6`; `2 s` and `2 r` are not in `K`; `s` and `a + b` generate a subgroup of odd index: three
      Hamilton cycles.** `r` can take the place of `s`. The unconfirmed preprint claims this case and the item above too.
      - Each lift closes after `n` fibres with a *shift* in `K`. A run of an even number of switches leaves a tour in one piece, for any labels, exactly
        when its shift is `a` or `b` (`Keeps.one_long_even`). One or three fibres are left out, as for `n` odd.
      - The hypothesis on the index gives such a shift for the tour of the colour of `s`, whatever squares of the quotient are switched (`odd_shift`; the
        count is that of `LiftedOddStep.lean`). In random samples no shift was `a` or `b` when it fails for both `s` and `r`.
    - *`n` even, a step of even index, the other index no larger* (`FibreStairs.lean`, `FibreSwitches.isHamiltonDecomposableInto_of_index_even`): **`±r`, `±s`, `a`, `b`, six different
      elements that generate a group of `4 n` elements, `n ≥ 8`; `2 r` and `2 s` are not in `K`; `r`, `a`, `b` generate a subgroup of even index `C`, and `s`, `a`, `b` one of index `D ≤ C`;
      `a` or `b` is a sum of steps `±r`, `±s`: three Hamilton cycles.** `D = 1` is the case where `s`, `a`, `b` generate the group. The unconfirmed preprint claims this case too.
      - *One square decides* (`FibreSquare.lean`, `isHamiltonDecomposableInto_of_square`). Both shifts are `0` or `a + b`. A run of an odd number of switches makes one
        tour of the first colour. Two switches leave two tours of the second one. An exchange of the edges of one square `z`, `z + s`, `z + s + r`, `z + r`, which
        alternate between the two, then joins these two and keeps the first colour in one tour. Give each lift a direction: one way for two of the four lifts of
        the quotient tour, the opposite way for the two others. Two edges can be exchanged if the new ones join the two starts and the two ends
        (`FibreExchange.lean`). The labels of all switches can be chosen around the square when `n ≥ 8` (`FibreLabels.lean`).
      - *The two edges on the second tour can point the same way or opposite ways.* The second case (`FibreOpposite.lean`, `isHamiltonDecomposableInto_of_opposite`) asks for other labels: one of the two
        switches leaves the fibre of a corner of the square and must keep its edge. When the shift is `a + b`, this works for one of the two orders of `a`, `b`.
      - *Such a square exists here.* Lay the quotient out in `C` columns, the classes modulo `r`, `L` places high. Switch one square between any two neighbour columns, at the heights
        `0, 1, 0, 1, …`, then up a staircase `0, 1, …, T - 2`, with `T` the even one of `D`, `D + 1`. One Hamilton cycle goes up the first column, down the second one, and so on (`first_stairs`),
        so its direction and lift are known on the first and the last column. In the other one, a row at the height `k` on the right of the staircase comes from the height `k + 2` on its left, for `k` up to
        `T - 3`; the two lowest rows on the left are joined, and so are the two highest ones on the right. If two neighbour rows always had the same mark at the end, going round would
        give a contradiction (`exists_row`, `exists_row_even`). So some two differ, and the square between them, from the last column to the first one, serves.
      - *When `s` and `r` have no common multiple outside `K`* (`of_product`), `C D = n` and the quotient is a product of two cycles. The square is then between the last column and the first one when `L r` is `0` or `a + b`.
        When `L r` is `a` or `b`, it is between the second column of the staircase and the third one: the first tour goes down the second column on its way out and up the third one on its way back, on
        opposite lifts (`exists_inside`). Columns of 3 places have their own proof (`SmallTurnGroups.lean`).
    - *`n` even, one step on some classes and the other step elsewhere* (`FibreDirect.lean`, `FibreSwitches.isHamiltonDecomposableInto_of_direct`): **`±s`, `±r`, `a`, `b`,
      six different elements that generate a group of `4 n` elements, `n ≥ 6`; `M` is the subgroup of `s - r`, `a`, `b`, and `i + j` its index; `i s + j r` and `a + b`
      generate `M`; so do `j s + i r`, `a`, `b`: three Hamilton cycles.** `-r` can take the place of `r`, by symmetry. The unconfirmed preprint claims this case too.
      - `s` and `r` go to the same next class modulo `M`. One tour takes `r` on `j` of the `i + j` classes and `s` on the others, the other tour the other step each time.
        After `i + j` steps they have moved by `i s + j r` and `j s + i r`, from any place. So both are Hamilton cycles of the quotient, and no square is switched.
      - The first one closes at `a` or `b`, and a run of switches finishes, as in `FibreEven.lean`. This is the swap of `s` and `r` that the item below describes, with a proof.
      - Choosing one of two steps at each place is the method of Trotter and Erdős for products of two directed cycles (J. Graph Theory 2, 1978, 137–142).
    - *`n` even, a diagonal and one corner* (`FibreCorner.lean`, `FibreSwitches.isHamiltonDecomposableInto_of_corner`): **`±s`, `±r`, `a`, `b`, six different
      elements that generate a group of `8 m` elements, `m` even; `d = s - r` generates with `a` and `b` a subgroup of index 2; `m d` is `0` or `a + b`;
      `l d + s + r` is `a` or `b`, with `0 < l < m - 1`; `m - l` is prime to `m - 1` and to `m + 1`: three Hamilton cycles.** `-r` can take the place of `r`, and `s` and `r`
      can be exchanged, by symmetry. The unconfirmed preprint claims this case too.
      - On the quotient by `K`, the edges of `s` have one colour and those of `r` the other one. The closed walk `s, -r, s, -r, …` (`l` times, a diagonal), then `s, r` (the corner),
        takes the two colours in turn, and the colours are exchanged along it.
      - The first colour then goes round `m - 1` places by `m - l` each time, and the second one round `m + 1` places by `m - l`, cut at two places and joined again. So the first one has
        `gcd(l - 1, m - 1)` cycles, and the second one `gcd(l + 1, m + 1) - 1`, or 1 when that gcd is 1 (checked for `r = q s` up to 60 classes,
        `scripts/alspach_corner_walks.py --count 60`; Lean has the case of one cycle, `isHamiltonDecomposableInto_of_corner_three` when `gcd(m - l, m - 1) = 1` and `gcd(m - l, m + 1) = 3` by switching `(l + 1) d`, `FibreCornerRedGenK1.lean`'s `isHamiltonDecomposableInto_of_corner_red_three` when `gcd(m - l, m - 1) = 3`, `gcd(m - l, m + 1) = 1`, and `3 min(inv, m + 1 - inv) < m + 1` by switching `(l + 1) d` and `(l + 2) d`, `FibreCornerBlue5.lean`'s `isHamiltonDecomposableInto_of_corner_blue_five` when `gcd(m - l, m - 1) = 1`, `gcd(m - l, m + 1) = 5`, and `3 min(inv, m - 1 - inv) < m - 1` by switching `(l + 1) d`, `(l + 2) d`, and `(l + 3) d`, `FibreCornerBlock.lean`'s `isHamiltonDecomposableInto_of_corner_blue_odd` for any odd `g ≥ 3` with `gcd(m - l, m - 1) = 1`, `gcd(m - l, m + 1) = g`, and `(g - 2) inv < m - 1` by switching `g - 2` consecutive squares, and `FibreCornerRedGen.lean`'s `isHamiltonDecomposableInto_of_corner_red_odd` for any odd `g ≥ 3` with `gcd(m - l, m - 1) = g`, `gcd(m - l, m + 1) = 1`, `d < inv`, and `g d < m + 1` (where `d = m + 1 - inv`) by switching `g - 1` consecutive squares, plus `FibreCornerRed3K3.lean`'s `isHamiltonDecomposableInto_of_corner_red_three_k3` for `gcd(m - l, m - 1) = 3`, `gcd(m - l, m + 1) = 1`, `d < inv`, `m + 1 < 3 d`, and `2 d < m + 1` by switching `3` consecutive squares, and `FibreCornerRed3K6.lean`'s `isHamiltonDecomposableInto_of_corner_red_three_k6` for `gcd(m - l, m - 1) = 3`, `gcd(m - l, m + 1) = 1`, `m + 1 < 3 inv`, `5 inv < 2 (m + 1)`, and `l + 6 < m` by switching `6` consecutive squares, and `isHamiltonDecomposableInto_of_corner_red_five_k5` for `gcd(m - l, m - 1) = 5`, `gcd(m - l, m + 1) = 1`, `6 inv < m + 1`, and `l + 5 < m` by switching `5` consecutive squares, a case of `FibreCornerRedGenK.lean`'s `isHamiltonDecomposableInto_of_corner_red_gen_k` to any odd `g ≥ 3` with `g % 3 ≠ 1`, `gcd(m - l, m - 1) = g`, `gcd(m - l, m + 1) = 1`, `(g + 1) inv < m + 1`, and `l + g < m` by switching `g` consecutive squares, and by `FibreCornerRedGenK1.lean`'s `isHamiltonDecomposableInto_of_corner_red_gen_k1` to any odd `g ≥ 3` with `g % 3 ≠ 2`, `gcd(m - l, m - 1) = g`, `gcd(m - l, m + 1) = 1`, `g inv < m + 1`, and `l + (g - 1) < m` by switching `g - 1` consecutive squares, plus `FibreCornerBlue5K4.lean`'s `isHamiltonDecomposableInto_of_corner_blue_five_k4` for `gcd(m - l, m - 1) = 1`, `gcd(m - l, m + 1) = 5`, `m - 1 < 3 inv`, `5 inv < 2 (m - 1)`, and `l + 4 < m` by switching `4` consecutive squares, and `FibreCornerTwinOdd.lean`'s `isHamiltonDecomposableInto_of_corner_red_three_blue_five` for the mixed family `gcd(m - l, m - 1) = 3`, `gcd(m - l, m + 1) = 5` (unconditionally, the case `g = 3` of the twin pairs below), and `FibreCornerRed5B3.lean`'s `isHamiltonDecomposableInto_of_corner_red_five_blue_three` for the mixed family `gcd(m - l, m - 1) = 5`, `gcd(m - l, m + 1) = 3` (unconditionally, by combining `red_constRedGen`, `no_sideRedGen`, and `blue_constBlue3K4` with `K = 4`), and `FibreCornerRed3B7.lean`'s `isHamiltonDecomposableInto_of_corner_red_three_blue_seven` for the mixed family `gcd(m - l, m - 1) = 3`, `gcd(m - l, m + 1) = 7` (unconditionally, by combining `red_constRed3K5`, `no_sideRed3K5`, and `blue_constBlock` with `K = 5`), generalized on the twin diagonal by `FibreCornerTwinOdd.lean`'s `isHamiltonDecomposableInto_of_corner_twin_odd` to **every** odd twin pair `gcd(m - l, m - 1) = g`, `gcd(m - l, m + 1) = g + 2` (`g ≥ 3` odd, `K = g`, unconditional), and on the reverse twin diagonal by `FibreCornerRevTwinOdd.lean`'s `isHamiltonDecomposableInto_of_corner_rev_twin_odd` to **every** odd reverse twin pair `gcd(m - l, m - 1) = g + 2`, `gcd(m - l, m + 1) = g` (`g ≥ 5` odd, `K = g + 1`, unconditional), settling 146 + 114 + 44 + 8 + 18 + 6 + 7 + 7 + 9 = 359 of the 440 quotients left up to `m = 200` with `s` and `r` exchanged).
      - The walk closes at `a` or `b`, so the first tour does too, and a run of switches finishes, as in `FibreEven.lean`.
    - *`n` even, the other shifts* (`scripts/alspach_fibre_squares.py`, random samples in groups of 24 to 96 elements, not proof). On paper: let `o` be the order of
      `s` modulo `K`. The shift of the tour of the colour of `s` is `o s` if the index of `s` modulo `K` is odd, and 0 if it is even; the same for `r`. What is left has the shifts
      `0, 0`; `0, a + b`; or `a + b, a + b`. From 104 to 120 elements, where 73 choices were left before `FibreEven.lean`, it settles 39. The 34 others are 17, 12 and 5 of these
      three kinds, `FibreStairs.lean` settles 24 of them, two with indices `5, 6`, and `FibreDirect.lean` the 10 others; two patterns of 40 classes (`OwnPattern.lean`) serve the two with `5, 6` too. None is left up to 120 elements.
      - *Shifts `0, 0` or `0, a + b`.* Exchange first the edges of one square `z`, `z + s`, `z + s + r`, `z + r` that alternate between the two
        tours. Each choice sampled had two cycles with a square of the right kind: its two edges point the same way in the tour with the run, and lie on two
        different lifts in the other tour, which then takes two switches (shift 0). That such a square exists is proved in `FibreStairs.lean`.
      - *Shifts `a + b, a + b`.* When the two cycles come from squares switched on the cosets of `s` and `r`, some choices have a square whose edges
        point the same way in at least one tour, and three tours were found for each of these. In the others every alternating square points in
        opposite ways in both tours. One such square changes both counts by one, so the parity does not move, and the search finds nothing.
        The swap below serves these.
      - *All the 34 have three tours, by computer* (`scripts/alspach_fibre_left.py 104 120`; three tours found and counted for each choice, no Lean
        proof). Which of two ways serves follows the indices of `s` and `r` modulo `K` in all 34:
        - *One index even at least*, 24 choices, all proved (`FibreStairs.lean`): the switches leave one tour of one colour and two of the other, and one alternating square,
          exchanged last, joins the two.
        - *Both indices odd*, 10 choices, all proved (`FibreDirect.lean`): exchange `s` and `r` along one class of the multiples of `s - r`, or of `s + r`, before the squares of the
          quotient are switched. The switches along the fibres are then enough. In each of the 17 choices with both indices odd or both even that
          were tried (24 to 72 and 104 to 120 elements), a run of switches then had a shift `a` or `b`, as in `FibreEven.lean`.
      - *What a proof needs.* For the swap: conditions on the group under which some `i`, `j` serve, in place of a test for each choice. For the square: that one of
        the right kind exists for some way to split the quotient, when the larger index is odd. It does not for every way: of the 39 choices with one index odd that were tried,
        3 had none in some of the 20 random ways.
      - *From 128 to 160 elements*, none of the 1,442 choices is left (474 of them have `n` odd). In the last 8 the larger index is odd. `FibreCorner.lean` settles three, with indices `1, 1` and `r` near `3 s` (2 choices, 128 elements) and
        `1, 3` (144). Five are settled one by one by patterns (`OwnPattern.lean`): `1, 1` with `r` near `5 s` (2 choices, 128 elements), `2, 3` (144), `1, 5` and `4, 5` (160).
      - *Why the older starts stop there.* For the starts of `FibreDirect.lean` with both shifts `0` or `a + b`, no alternating square is of the right kind. On paper: let `d = s - r`, `M` the subgroup of
        `d`, `a`, `b`, and `m = i s + j r`, `m' = j s + i r` the moves of the two tours after one turn through the `i + j` classes of `M`. Each tour commutes with the
        translations by `M`, so its marks of the two lifts change under `M` by a character, `χ` or `χ'`, with values `0` and `1`: `1` at `a` and at `b`, `χ(m) = 0`, `χ'(m') = 0`. In each tour the two edges of an
        alternating square go the same way, and their marks differ by `χ(d)` in the first tour and `χ'(d)` in the second. The square serves only if `χ(d) = 0` and `χ'(d) = 1`, or the other way round. Let `o` be the order of `d` modulo `K`.
        If `o` is odd, `χ(d)` and `χ'(d)` are both the mark of `o d`. If `o` is even, `o d` is `0` or `a + b`, since `χ(o d) = 0`; and `m`, `m'` generate `M` modulo `K`, so `m = c d + k` and `m' = c' d + k'` with `c`, `c'` odd and `k`, `k'` in `K`.
        Then `χ(d) = χ(k)` and `χ'(d) = χ(k')`. And `k - k'` is a multiple of `d` in `K`, because `m - m' = (i - j) d`, so it is `0` or `a + b`, and `χ(d) = χ'(d)`.
      - *Squares alone do not change this.* A square is a walk that closes at `0`, so exchanging the colours along it keeps the parity of each tour's shift. By computer (random walks from square to square, tens of
        thousands of pairs of Hamilton cycles for each choice), for the choices with both indices odd no pair reached from the start with one step in each colour has a square of the right kind.
        For those with indices `2, 3` and `4, 5`, almost every pair has one.
      - *What works, by computer* (`scripts/alspach_corner_walks.py 128 160`): exchange the colours along one closed walk made of a few runs of pairs `±s, ±r`. When the walk closes at `a` or `b`, so do both tours.
        Two runs or three give this for each of the six choices with both indices odd. For `2, 3` and `4, 5`, two runs and three runs give a square of the right kind.
        For `1, 1` with `r` near `5 s`, no pattern of 64 classes or fewer was found. There the three tours of the whole group, built from such a walk (`--patterns 128 160`), are the pattern, with 128 classes.
      - *What is missing for every size.* `FibreCorner.lean` needs `m - l` prime to two numbers. When it is not, start the walk with `t` pairs `s, -r`, then `s, r`, and close it with pairs `-s, r`. By computer some `t` from 1 to 11 gives two
        Hamilton cycles in each of the 440 cases with `m` up to 200 (`scripts/alspach_corner_walks.py --longer 200`), with no rule yet for `t`.
        - *A straight walk* (`scripts/alspach_corner_squares.py --straight 120`): start with the edges along `s - r` from an even place to an odd one in one colour and the others in the other colour, two closed tours. A walk
          that repeats two steps chosen among `s` and `r`, with at most one exception, gives one cycle in each colour in 152 of the 164 cases with `m` up to 120.
        - *A row of squares* (`--squares 120`): keep the walk of `FibreCorner.lean`, which leaves `p` and `q` cycles, and exchange `max(p, q) - 1` alternating squares too, equally spaced. This serves 79 of the 82
          cases with `l ≤ m / 2` (`s` and `r` exchanged give the others). Left: `m, l` = `54, 10`; `64, 14`; `120, 22`. There is no rule yet for the place of the squares.
      - *For `s - r` of a larger index with `a` and `b`*, there is no family yet.
    - *Count* (`scripts/alspach_involutions.py 8 72`, all commutative groups of 8 to 72 elements, up to symmetry): 683 choices. The item above
      settles 202 of them. The next numbers count by the other items alone.
      In 253, `s` and `r` reach neither `a` nor `b`: the theorems here settle 168 on the group with `t`, `LiftedOddOrder.lean` and `IndexTwoAll.lean` 5,
      and in 80 the group with `t` is a note clock. There the refereed theorems compared and the theorems on layers together settle
      every choice up to 200 notes (below), so none of the 253 is left.
      In the 430 others, `s` and `r` reach `a` or `b`: 198 reach one of them, 232 both. The next four items settle 64, 17, 212 and 137 of them (the patterns serve only 73 that `n` odd does not settle, and `FibreEven.lean` settles 39 of these, `FibreStairs.lean` 16 and `FibreDirect.lean` 6 more), and none is left.
    - *`r = s + x`, with `x` one of `a`, `b`, `a + b`* (`TwoOwnOpposites.lean`, `isHamiltonDecomposableInto_of_differ`): three Hamilton
      cycles in every finite commutative group of 12 elements or more; `-r` can take the place of `r`. The layers are the copies of
      `0`, `a`, `b`, `a + b`. Going round `0`, `a`, `a + b`, `b` is a permutation of the layer and not a step of the group, so
      `TurnBlocks.lean` states the insertion of blocks for steps that permute a layer. One block of 2 layers and starts of 3 and 4 layers
      serve for each `x` and each place where the layers close (`scripts/alspach_turns.py`, `TurnStocks.lean`).
      The two choices of this kind with 8 elements have 2 layers only, and are not settled here.
    - *Layers of any size* (`OwnOppositeLayers.lean`, `isHamiltonDecomposableInto_of_own_opposite_layers`): `r`, `a`, `b` reach a subgroup of 17 elements
      or more with `x ≥ 3` classes, and `s` alone makes `n` tours. The bounds on `n` are those of `AnyLayers.lean` and `DoubleLayers.lean`, up to
      `n = 2 x - 1`, and parity can stand in the way when `n` is even. `s` and `r` may reach `a` and `b`. The exchanges of those files use only
      two tours of a layer, so `StepSetLayers.lean` states them for any steps of a layer. That `±r`, `a`, `b` split into two tours is
      `OwnOppositeFour.lean` (known: Fan, Lick and Liu, Theorem 3.6 p. 56, above; the proof is our own).
      This settles 17 of the 430 up to 72 elements, and 50 of the 391 of the same kind from 76 to 100 elements, where 27 more have `r = s + x`.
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
      - This settles 212 of the 430 up to 72 elements. Left out: two layers, `H` of 4 elements (the item above on `r = s + x`), and `H` of 17 or more when parity
        or the number of tours stands in the way.
    - *Patterns on a finite quotient* (`OwnPattern.lean`, `OwnPatterns.Sheet.Good.isHamiltonDecomposableInto`): three closed walks on a finite group `Q`,
      checked once by the kernel, serve every finite commutative group that maps onto `Q` with the multiples of one element `g` as kernel, if the sum of
      moves of each walk generates these multiples. This is the method of `QuotientPattern.lean`, now with steps equal to their own opposite and
      walks that close at different heights. The 122 patterns of 8 to 128 classes (`OwnSheets1.lean` to `4`, found by `scripts/alspach_own_patterns.py`
      with the parity rule above) serve the 34 choices up to 72 elements, the 33 of the next item, and five from 128 to 160 elements, that no other theorem here settles.
    - From 76 to 100 elements there are 640 choices: 637 settled by these theorems, 257 of them because `n` is odd, 115 more by the small layers, 42 by `FibreEven.lean`, 24 by `FibreStairs.lean`, 4 by `FibreDirect.lean` and 5 by the patterns alone, 3 by `LiftedOddOrder.lean` and `IndexTwoAll.lean`, none left.
      Most patterns serve one choice of these sizes. So they settle sizes one by one, and give no argument for all groups.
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
