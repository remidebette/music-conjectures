# Learning fair tours

Start here to learn one question, with a tutor (a person or a program) or alone: a tour plays every
chord once, so it uses some moves more than others; can a list of tours, taken together, use every
move equally? The question is L. Gillibert's:

- **G**: L. Gillibert, *The Fair Traversal Conjecture*, note of 17 November 2026, 2 pages,
  [github.com/Gillibert/ConjecturesGillibert](https://github.com/Gillibert/ConjecturesGillibert/blob/main/fair_traversal_conjecture.tex)

The summaries are our own words. [`../problems/gillibert-fair-traversal.md`](../problems/gillibert-fair-traversal.md)
says what is proved, what is only computed and what is still open. It is a reference, not an
introduction.

## For the tutor

- Take the steps in order. Each has an idea, something to play, where to read, the Lean file, and
  a question with its answer. Move on when the question is answered without help.
- Play first, name second. Any keyboard will do.
- The docstring at the top of each Lean file says in plain words what it proves. Read it before the
  proofs, and never ask the learner to read a proof.
- What something sounds like is for the learner to say. Nothing here claims it.
- Do not give the answer with the question.

Lean paths are from `MusicConjectures/`.

## Step 1. A tour, and a fair list

**Idea.** Take the 24 major and minor triads and the three moves P (C major to C minor), L (C major
to E minor) and R (C major to A minor); each move keeps two notes and undoes itself. Draw a line
between two triads for each move: 36 lines, 12 of each kind. A *tour* plays the 24 triads once
each, every step a move, so it goes along 23 of the 36 lines. A list of tours, repeats allowed, is
*fair* when every line is used by the same number of tours of the list.

**Play.** C major, C minor (P), A♭ major (L), F minor (R), F major (P): the start of a tour.

**Read.** G p. 1 for the question, asked for every graph that looks the same from each of its
points. Lean: `fair_plr` in `Paths/FairTriads.lean`.

**Question.** A fair list has r tours and every line is in k of them. What ties r and k?
*Answer: 23 r = 36 k, so r is a multiple of 36.*

## Step 2. Transposing does half the work

**Idea.** Transpose or invert every chord of a tour and you get another tour, with the same moves
in the same order. The 24 ways of doing so carry any P line to any other P line twice over. So a
tour with p steps of P, taken in its 24 versions, uses every P line 2p times, and a list is fair as
soon as its tours, in all their versions, use P, L and R equally often in total. One tour cannot (23
is not a multiple of 3), three can: tours with 7, 8, 8 steps of P, L, R, with 8, 7, 8 and with 8, 8, 7.

**Play.** The five chords of step 1, then the same up a whole step: D major, D minor, B♭ major,
G minor, G major. Same moves, another tour's start.

**Read.** Lean: `card_translates` in `Paths/FairCayleyAverage.lean` (the count, for any group); `fair_triad` in
`Paths/FairClock.lean` (three such moves on a note clock of any size); `fair_dihedral` in
`Paths/FairDihedral.lean` (rotations allowed too).

**Question.** With those three tours in their 24 versions, how many tours are there and how often is
each line used? *Answer: 72 tours, each line 46 times (23 steps of each kind, twice over).*

## Step 3. Seven notes in three registers

**Idea.** A set of 21 sounds where the order of two moves matters: the seven notes of C major,
each in a low, a middle and a high register. The move c keeps the note and changes register (low to
middle, middle to high, high to low). The move n keeps the register and goes up the scale: by one
note in the low register, by two (a third) in the middle one, by four (a fifth) in the high one;
after B comes C again. The lines of n and the lines of c are 21 each. These moves make the group of
order 21 that is not commutative, and 21 = 3 × 7 is the smallest case of "order p q".

**Play.** C low to D low; C middle to E middle; C high to G high. Then from C low: c then n, and
n then c.

**Read.** [`../problems/gillibert-fair-traversal.md`](../problems/gillibert-fair-traversal.md),
"Groups of order pq". Lean: `fair_order_pq` in `Paths/FairOrderPQ.lean`.

**Question.** From C low, where do "c then n" and "n then c" end?
*Answer: E middle and D middle.*

## Step 4. Few jumps, many jumps

**Idea.** Call a step of n a *jump*. A tour of the 21 sounds has 20 steps. As in step 2, a tour
has 21 versions (shift every note along the scale; or change every register while doubling each
note's place counted from C), and a list is fair when its tours use n and c equally in total:
10 jumps a tour on average. Playing the low
register through, then the middle, then the high takes 18 jumps. The fewest is 6: play the three
registers of a note, jump, and so on. Then you arrive on a note in one register and leave it from
another, so two jumps in a row are never in the same register: a *turning order* of the seven
notes. Two tours of 6 jumps for one of 18 make the average 10.

**Play.** 18 jumps: C D E F G A B low, then B D F A C E G middle, then G D A E B F C high.
6 jumps: C low, middle, high; G high, low, middle; B middle, high, low; A low, middle, high;
E high, middle, low; F low, high, middle; D middle, high, low.

**Read.** The note, "One line outside N". Lean: `HasTurningOrder` and `exists_turning_order` in
`Paths/TurningOrder.lean`; `fair_order_three_mul_prime` in `Paths/FairOrderThreePrime.lean` (three
registers, any prime number of notes, any choice of moves).

**Question.** In the tour with 6 jumps, which jumps are fifths, and why can two jumps in a row not
be in the same register? *Answer: C to G and A to E, in the high register. Arriving and leaving in
one register plays that register only; the note's two other registers would need a second visit.*

## Step 5. Five registers: what is not known

**Idea.** With five registers or more (the smallest case is a note clock of 11 notes in five
registers, n going by 1, 3, 9, 5 and 4 notes), nobody has a rule that makes a turning order for
every size. One exists in every case with fewer than 2000 sounds, from tables checked in Lean.
The proof of fairness does not need the fewest jumps: for 11 notes in five registers the fewest is
10 and it can do with 18, so most notes may be visited twice. Tours within that allowance are
found by search in every case tried. Step 6 gives a rule for them when every change of register
is among the moves. With one size of change only, steps 7 to 9 say what is known: tables up to a
few thousand notes, a rule for some sizes and some choices of moves, and a proof on paper for
very many notes. In between, no proof says they always exist.

**Play.** Nothing new: go back to step 4 and play a tour of your own with 7 or 8 jumps, visiting
one note twice.

**Read.** The note, "A weaker target for q ≥ 5" and what follows it. Lean:
`fair_order_pq_of_turning` in `Paths/FairOrderThreePrime.lean` (fair as soon as turning orders
exist); `fair_order_pq_of_lt_two_thousand` in `Paths/FairOrderPQSmall.lean`.

**Question.** A tour that visits one note twice and the others once has how many jumps at least?
*Answer: one more than the fewest, each visit but the last being left by a jump.*

## Step 6. Closed walks, one jump in each register

**Idea.** Jump once in each register in turn, changing register after each jump. With seven
notes in three registers the jumps are 1, 2 and 4 notes, 7 in all, once round the scale: the
walk closes. Call it a *polygon*. There is one from each note, and every jump is on one polygon
only. With 11 notes in five registers the jumps are 1, 3, 9, 5 and 4 notes, twice round the note
clock (the 11 notes in a circle): the polygon from note 0 passes 1, 4, 2 and 7.

Now let every change of register be a move (from any register to any other), and take a set of
polygons that hangs together through shared notes, reaches every note, and has each note on one
polygon or on two. A tour follows it: arrive at a note by a jump, play its registers, leave by
another jump. A note on two polygons is visited twice, its registers shared between the two
visits. The more notes on one polygon only, the fewer jumps, and the proof of fairness needs
few enough of them. The rule: take the polygons from the notes 0, d, 2d, … up to some count,
for a well-chosen d. For five registers this gives a fair list for every number of notes that
five registers allow (a prime, one more than a multiple of 5): a proof on paper from 100 million
notes on, a program below, which for some small sizes takes other closed walks. For more
registers, it does from some number of notes on. The smallest case of the rule has 601 notes in
five registers, too many to play.

With one size of register change only (the moves n and c alone), there is still no rule. A
program finds a tour, written with two numbers, in every case tried but three small ones. Step 7
gives another kind of tour for these moves, and says how far Lean has checked it.

**Play.** The polygon from C, seven notes in three registers: C low to D low; D middle to
F middle (a third); F high to C high (a fifth); C low again. Then the one from D.

**Read.** The note, "Polygons along a progression" and "Straight sites in a run along a
progression". Lean: `fair_order_pq_of_polygons` and `fair_order_3005` in
`Paths/FairPolygons.lean` (601 notes in five registers); `fair_order_pq_full_line_of_large` in
`Paths/FairPolygonsExistence.lean` (every number of registers, from some number of notes on).

**Question.** Which notes does the polygon from D pass, and which note does it share with the
polygon from C? *Answer: D, E and G; they share D.*

## Step 7. Squares that join like a tree

**Idea.** Back to the moves n and c alone. Before any jump, each note is a small loop by itself:
its registers, low to middle to high and round again. Take two registers next to each other and
four notes that their two jumps join in a ring, here C, D, F and E for the low and middle
registers (a second, then a third, back a second, back a third). Give up the change between
these two registers at each of the four notes and take the four jumps of the ring: the four
small loops become one loop. Call this a *square*. A square whose four notes lie on four
different loops always makes one loop of them, so squares put in one after the other, each with
one note already reached and three new ones, end with one tour through every sound: a *tree of
squares*. It has four jumps for each square and one square for every three notes, few enough
for the proof of fairness whatever the number of registers.

So everything comes down to one question: is there a tree of squares over all the notes? It needs
the number of notes to be one more than a multiple of 3; for the other sizes the squares are put
on one small loop made in advance. A program finds one in every case tried, and Lean has checked
its answers for five registers up to 5000 notes, seven registers up to 3000, and eleven and
thirteen registers up to 2000: in all these cases every choice of moves has a fair list. Nobody
has a rule that makes the tree for every size. Seven notes in three registers are too few for
one: two squares would have to share one note, on two different pairs of registers there, and
cover the six others, and none do.

**Play.** One square, seven notes in three registers. The ring: C low to D low; D middle to
F middle; F low to E low; E middle to C middle. Then the loop it makes of C, D, E and F:
C high, C middle; E middle, E high, E low; F low, F high, F middle; D middle, D high, D low;
C low, and round again. It has four jumps and twelve sounds.

Name a square by its two registers and its first note: its ring goes one jump of the first
register on, one jump of the second register on, one jump of the first register back, and home.
Three squares make one loop of all 21 sounds, with twelve jumps: low and middle from C, middle
and high from A, high and low from D. It is not a tree, since the squares share notes.

A tree, on nineteen notes in three registers: number the notes 0 to 18, with jumps of 1, 7 and
11 notes in the low, middle and high registers. Put in, in this order, the squares on middle
and high from note 12, high and low from 4, middle and high from 6, high and low from 2, high
and low from 17, low and middle from 0. Each joins four loops, and the six leave one loop
through the 57 sounds, with 24 jumps.

**Read.** The note, "Joins that need no count", "Trees of squares in Lean" and "Trees that
multiplication by r carries to themselves". Lean: `IsSquareLoop.exists_isHamiltonianCycle` in
`Paths/FairSquares.lean` (squares that join like a tree give a tour);
`fair_order_pq_of_squareLoops` in `Paths/FairFewSteps.lean` (such a tour is enough for every
choice of moves); `fair_order_five_mul_prime_of_lt` in `Paths/FairSquaresFive.lean` (five
registers, fewer than 5000 notes).

**Question.** A tree of squares over 31 notes: how many squares, and how many jumps has its tour?
*Answer: 10 squares, since the first brings four notes and each of the others three; 40 jumps.*

## Step 8. Two sizes of jump in turn

**Idea.** In the tour with the fewest jumps (step 4), play the registers of one note upwards and
those of the next note downwards, and so on. Then every jump is taken in one of two registers,
the one where the walk through a note begins and the one where it ends, in turn. Call such a tour
a *snake*. Seen on the notes alone, it is an order of the notes whose steps have two sizes in
turn: the size of the jump in the one register and in the other. Such an order is known, for
every prime number of notes, in these cases:

- *One size.* Add a second jump to the moves: in each register it has the size that the first
  jump has one register higher. In the highest register it then has the size of the first jump
  in the lowest, and the order of the notes is the scale itself. The same works when the second
  jump is the first one moved by any number of registers: the walk turns between two registers
  that are no longer the lowest and the highest, and the registers it does not pass are played
  through at the end.
- *Sizes 1 and 2, 1 and 3, 1 and 5, 1 and 7.* Round a note clock with a prime number of notes
  there is an order of all the notes with steps of 1 and of 3 in turn, up or down: for seven
  notes 1, 2, 5, 6, 3, 4, 0. The same holds with 2, 5 or 7 in place of 3. With most other sizes
  it fails for many note clocks.

So when the jump is 2, 3, 5 or 7 times as large in one register as in another, the moves n and c
alone have a snake. With 11 notes in five registers the jump is 1 note in the lowest register
and 3 in the next, and the snake has 10 jumps, the fewest there can be (step 5). For five
registers this happens for 11, 31, 61, 71, 191, 521 and 2801 notes, and for no other prime
below 20000: a rule for some sizes, not for all.

A snake has few jumps, the tour that plays each register through has many, and a mixture gives a
fair list. For 11 notes in five registers and the moves n and c alone: 23 snakes of 10 jumps
for 17 tours of 50 jumps make 27 jumps on average, half of the 54 steps.

**Play.** Seven notes in three registers, the moves n and c alone; the jumps are taken in the
middle register (a third) and in the low one (a second) in turn: E low, high, middle; G middle,
high, low; F low, high, middle; A middle, high, low; B low, high, middle; D middle, high, low;
C low, high, middle. Then with a second jump, of a second in the high register: C low, middle,
high; D high, middle, low; E low, middle, high; and so on up the scale. Both, and 11 notes in
five registers, can be played on the page
[Two sizes of jump in turn](https://claude.ai/artifact/LxsgT5gJxAjxiUz1TjeMGp).

**Read.** The note, "A step of N together with its conjugate" and "Two levels whose steps are
in a good ratio". Lean: `fair_order_pq_of_conj_all` in `Paths/FairOrderPQConj.lean` (a second
jump that is the first moved by one register, for each change of register among the moves);
`fair_order_pq_of_ratio` in `Paths/FairOrderPQLine.lean` (moved by any number of registers, of
the same size or 2, 3, 5 or 7 times as large, whatever the other moves);
`fair_order_pq_of_power` there (every choice of moves when 2, 3, 5 or 7 is the size of the jump
in another register); `exists_ratio_order` there and `Paths/RatioOrder.lean` (the orders by 1 and
by κ in turn). The orders are also built by `scripts/fair_pq_two_levels.py`.

**Question.** A snake on 11 notes in five registers passes every register in every note. How
many jumps has it, and how many in each of its two registers?
*Answer: 10, one between each note and the next, and 5 in each, since they come in turn.*

## Step 9. Very many notes: a grid cut into bricks

**Idea.** For the moves n and c alone, and from them for every choice of moves, a proof on paper
gives a tour with few enough jumps for every number of notes from some size on: for five
registers, from a number with 97 digits. It jumps in three neighbouring registers only. With so
many notes, the three sizes of jump there are in no simple relation: no sum of a few jumps of
these sizes, up and down, comes back to the note it started from. So the notes within reach of
one note by a few such jumps lie like the points of a grid with three directions, one for each
of the three registers. The proof cuts all the notes into boxes of this grid, and each box into
bricks with sides of 3 to 6 notes. A table holds a loop through every sound of a brick, for each
way its faces may touch other bricks; two loops of bricks that touch are joined into one, and
bricks joined one after the other, along a tree as in step 7, leave one loop through every
sound. It has at most four jumps for every three notes, the share of a tree of squares.

This is a proof on paper, not in Lean. The table of loops is checked by program, and whole tours
are built by program for two sizes far below the bound (4,000,081 notes in five registers,
4,500,211 in eleven). The step that cuts the notes into boxes is the one that asks for so many
notes, and nothing was done to make that number small. Between the tables of step 7 and that
number, the question is open, apart from the sizes of step 8.

**Play.** Nothing new at this size. On seven notes, play a brick's worth of a grid with two
directions: from C low, a jump in the low register and a jump in the middle one in either order
lead to F; the square of step 7 is the loop round these four notes.

**Read.** [`../problems/gillibert-large-p.md`](../problems/gillibert-large-p.md), which can be
read alone: "Three layers" for the grid, "Bricks" for the table, "What was checked by program".
Program: `scripts/fair_pq_bricks.py`.

**Question.** Why does the grid picture need many notes? Take seven notes in three registers,
with jumps of 1, 2 and 4 notes: find two different ways of jumping that end on the same note.
*Answer: for instance two jumps of 1 and one jump of 2: on seven notes the grid folds onto
itself at once. With very many notes no short list of jumps does that.*
