# Learning Alspach's conjecture: tours that share out a keyboard

Start here to learn one question and what is known about it, with a tutor (a person or a program) or
alone: can all the moves between neighbouring notes be shared out among tours that each play every
note once? Asked by B. Alspach in 1984.

- **BFM**: J.-C. Bermond, O. Favaron and M. Maheo, *Hamiltonian decomposition of Cayley graphs of degree
  4*, J. Combin. Theory Ser. B 46 (1989) 142–153
- **D**: M. Dean, *On Hamilton cycle decomposition of 6-regular circulant graphs*, Graphs Combin. 22
  (2006) 331–340, doi:[10.1007/s00373-006-0657-0](https://doi.org/10.1007/s00373-006-0657-0)
- **BD**: D. Bryant and M. Dean, J. Combin. Theory Ser. B 114 (2015) 237–246,
  [arXiv:1408.5211](https://arxiv.org/abs/1408.5211)

The summaries are our own words. Something to play:
[Rows that use every neighbour pair once](https://claude.ai/artifact/PGZMhGoQ1sn8Gx3XMCqCBt),
a page of hexagonal pads with four views, called below by their names.
[`../problems/alspach-hamilton-decomposition-abelian-cayley.md`](../problems/alspach-hamilton-decomposition-abelian-cayley.md)
says what is proved, what is only computed and what is only claimed. It is a reference, not an
introduction.

## For the tutor

- Take the steps in order. Each has an idea, something to play, where to read, the Lean file, and
  a question with its answer. Move on when the question is answered without help.
- Play first, name second. Use hexagonal pads if you can, or a piano or a guitar.
- The docstring at the top of each Lean file says in plain words what it proves. Read it before the
  proofs, and never ask the learner to read a proof.
- What something sounds like is for the learner to say. Nothing here claims it.
- Do not give the answer with the question.

Lean paths are from `KnownResultsPaperLib/Combinatorics/Graph/` unless another folder is given. Notes are
numbered C = 0, C♯ = 1, …, B = 11. The tours below, and some on 18 and 24 notes, are in
[`alspach-tours.json`](alspach-tours.json), made by `scripts/alspach_tours.py`.

## Step 1. A keyboard as a web of moves

**Idea.** Choose a few steps, say a minor third (3) and a major third (4). Join two notes when one of these
steps, up or down, leads from one to the other. Every note then has four neighbours. A *tour* plays all
the notes once, moves only between neighbours, and ends one move away from where it began.

**Play.** View "Thirds only", row 1: C E♭ G♭ B♭ D♭ A F D B G E A♭, and back to C. Every move is a third.

**Read.** BD, pp. 2–3 of the arXiv version, for the question in general. Lean: `MusicConjectures/Paths/ThirdsTours.lean`.

**Question.** How many different moves by a third are there on 12 notes, counting up and down as one? How
many does one tour use? *Answer: 24, two for each note; a tour uses 12, half of them.*

## Step 2. Two tours share out the thirds

**Idea.** A tour leaves 12 thirds unused. Sometimes the unused ones form a tour too. Then the two tours
*share out* the thirds: each third is played exactly once in the two rows together.

**Play.** View "Thirds only", row 1 again, then row 2: C E D♭ F A♭ B E♭ G B♭ D G♭ A.

**Read.** Lean: `MusicConjectures/Paths/ThirdsTours.lean` (`isHamiltonDecomposition_thirds`).

**Question.** Why can no tour use minor thirds only? *Answer: C E♭ G♭ A is already back at C after four
notes. The minor thirds alone make three separate circles, the major thirds four.*

## Step 3. How to make them: exchange on a square

**Idea.** Colour the minor thirds blue and the major thirds red. The notes C, E♭, G, E form a square: C–E♭
and E–G are blue, C–E and E♭–G are red. Exchange the two colours on this square. Every note still has two
blue moves and two red ones, but the circles have changed: two blue circles have become one, and so have
two red ones. Choose a few such squares well, and one circle of each colour is left.

The square is C minor and C major played together: two triads that share the fifth C–G.

**Play.** The two blue circles C E♭ G♭ A and E G B♭ D♭. Then the one circle they become:
C E D♭ B♭ G E♭ G♭ A.

**Read.** BFM, Main Theorem p. 143: any two steps that reach every note work, on any note clock. Lean:
`ColourSwitch.lean` for the exchange, `SwitchedTorus.lean` for the choice of squares, `FourNeighbours.lean`
for the theorem (`isHamiltonDecomposableInto_two`). The choice of squares in Lean is our own.

**Careful.** The theorem in BFM speaks of every such web with four neighbours, but their section 2 takes two
steps, neither its own opposite. A step can be its own opposite: the tritone on 12 notes. G. Fan,
D. R. Lick and J. Liu treat those cases too (Discrete Math. 158 (1996) 49–62, Theorem 3.6 p. 56). Our Lean
theorem also leaves them out.

**Question.** Each exchange can join two circles at most. How many exchanges do you need at least to
make one circle of the major thirds on 12 notes? *Answer: three, since there are four circles.*

## Step 4. Hexagonal pads: add the circle of fifths

**Idea.** Add the fifth as a third step. Every note now has six neighbours, so three tours are needed. The
fifth goes through all 12 notes by itself: that is one tour. The thirds are already shared out in two.

**Play.** View "Fifths, then thirds": row 1 is C G D A E B F♯ C♯ G♯ D♯ A♯ F, rows 2 and 3 share the thirds.
Then view "Three mixed rows", where each row mixes fifths and thirds. In both views every pair of
neighbouring pads is crossed once in all.

**Read.** D, Main Theorem p. 331: three tours exist as soon as one step goes through all the notes. Lean:
`SixNeighbours.lean` (`isHamiltonDecomposableInto_three`) when the two other steps reach every note
together, as the thirds do; `DeanSix.lean` (`isHamiltonDecomposableInto_of_generator`) without that
condition. The mixed rows are in `MusicConjectures/Paths/HexTours.lean`.

**Question.** On 24 notes with steps 3, 4 and 7, which step goes through all the notes by itself?
*Answer: 7 only; 3 closes after 8 notes and 4 after 6.*

## Step 5. The Tonnetz is a good case

**Idea.** On the Tonnetz the third step is the sum of the two others: a minor third and a major third make a
fifth. So any two of the three steps give the third. It is then enough that one of them goes through
all the notes.

**Play.** View "Quarter tones, 24 notes": 3 + 4 = 7 again, and only row 1, by sevens, uses a single step.
On an instrument with 19 or 31 notes to the octave: go round by minor thirds, then by major
thirds, then by fifths. Each goes through all the notes.

**Read.** Lean: `SixNeighbours.lean` (`isHamiltonDecomposableInto_tonnetz`,
`isHamiltonDecomposableInto_thirds`).

**Question.** Why does every step go through all the notes on 31? *Answer: 31 is a prime number, so no
circle can close earlier.*

## Step 6. Where the published theorems stop

**Idea.** Take 18 notes and steps 2, 3 and 6. No step goes through all the notes, and none of the published
theorems we list reaches this case. Three tours exist all the same: a computer finds them quickly. We
found three tours for every choice of three steps up to 60 notes. That is a computation, not a proof for
all note clocks.

**Play.** Needs 18 notes to the octave, or a screen: the last example of
[`alspach-tours.json`](alspach-tours.json).

**Read.** BD pp. 2–3 of the arXiv version, for what was known in 2015 and for webs without commuting steps,
where the answer is no. The problem note names two preprints of December 2026; one claims every case
with six neighbours. They are not refereed, and we know of no confirmation.

**Question.** Why does the method of step 4 not work here? *Answer: it needs a step that goes through all the
notes. Here 2 closes after 9 notes, 3 after 6 and 6 after 3.*

## Step 7. On 12 and 24 notes, every choice of three steps works

**Idea.** On a piano or a guitar, choose any three steps. Two things are asked. The six moves (each step up
and down) must lead to six different notes: so the tritone is out, since up or down it is the same note.
And the steps together must reach every note: on 24 notes, 2, 4 and 6 would not do, they stay on every
second note. Then the moves can always be shared out among three tours, on 12 notes, on 24 (the quarter
tones), and on every number of notes from 7 to 36. This is proved, not only computed.

Most choices need no search: one of the steps goes round all the notes, as the fifth does, and step 4
applies. For the others the proof holds three written-out tours, and the computer checks them move by move.

**Play.** On 12 notes, take steps 2, 3 and 4: whole tones and both thirds, no fifth and no semitone. None of
them goes round alone (2 closes after 6 notes, 3 after 4, 4 after 3), and three tours exist all the same:

- C D E C♯ E♭ F G A B A♭ F♯ B♭
- C E♭ F♯ D F A C♯ B G B♭ A♭ E
- C A♭ F C♯ B♭ D B E♭ G E F♯ A

**Read.** Lean, in `MusicConjectures/Paths/`: `Layouts1.lean` (`layouts_12`), `Layouts2.lean` (`layouts_24`),
`AllLayouts.lean` (`layouts_le_thirtySix`, for 7 to 36 notes). `SmallLayouts.lean` says what is asked of
the three steps (`SixSteps`).

**Question.** On 12 notes, which steps go round all the notes by themselves? *Answer: the semitone and
the fifth; a fourth is a fifth the other way. So the only choice that needs tours of its own is 2, 3, 4.*

## Step 8. On every note clock

**Idea.** The same holds on any number of notes: three steps that lead to six different notes and together
reach every note always share out their moves among three tours. This is proved in Lean.

Think of 48 notes and steps 8, 3 and 6. Step 8 alone makes eight circles of six notes, the *classes*. Look
only at which class you are in: the steps 3 and 6 then make a small web of eight places with four neighbours
each, and step 3 of this path shares it out in two tours. Followed on the real notes, each small tour becomes
one long tour or a *bundle* of several, side by side. Exchanges on squares with a move by 8 on two sides then
join each bundle into one tour, and at the same time join the eight circles into one.

What makes it hard is counting: each exchange changes the number of tours by one at most, so an
even or an odd number of tours to join asks for different squares.

**Play.** Nothing yet: the views stop at 24 notes. On paper, write the eight circles of step 8 and follow
step 3 through them.

**Read.** Lean, in `MusicConjectures/Paths/`: `EvenNoteClock.lean` (`isHamiltonDecomposableInto_of_six`) for the
statement and the list of cases, `LiftedTours.lean` for the bundles, `ShiftParity.lean` for the counting. For
an odd number of notes the theorem is M. Dean's (J. Combin. Des. 15 (2007) 91–97); for an even number the main
case is E. E. Westlund's (Discrete Math. 331 (2014) 117–132, Theorem 3.4 p. 119). The proofs in Lean are our own.
The question for every web of commuting steps is wider; a preprint claims it for six neighbours, as step 6
says, and is unconfirmed.

**Question.** A bundle has four tours. Can three exchanges, each joining two of them, leave one tour? And can
four exchanges, each changing the number of tours by exactly one? *Answer: three can, 4, 3, 2, 1. Four cannot:
after an even number of such changes the number of tours is still even.*

## Step 9. More than one note clock at a time

**Idea.** A note clock is one circle: one step, the semitone, can reach everything. Now combine two choices
that do not mix, for example a note and one of two octaves, or a note and one of four instruments. A step may
change both at once. No single step reaches everything any more. In mathematics this is a finite commutative
group that is not cyclic, and Alspach's question is asked for all of them.

Three things change.

- *Layers.* Two of the steps stay in a part of the places, a layer, and the third climbs from layer to layer.
  Share out each layer among two tours, then exchange moves between neighbouring layers until three tours are
  left. This works best when the layers are large.
- *A block to repeat.* When the layers are small, find three tours on a few layers, and a block of two layers
  where each tour leaves above the place where it came in. The block can then be inserted again and again, as a
  repeated bar makes a piece longer without a change to its beginning or its end. A finite check then proves
  the result for every length.
- *Steps that are their own opposite.* On a note clock only the half turn, the tritone on 12 notes, leads to the
  same place up and down. With two octaves, "change octave" is another. Such a step gives one neighbour, not two,
  so six neighbours come from three steps when none is of this kind, four when two are, five when four are, and
  six when all are.

- *Look from above.* Put together the places that two steps of that last kind reach: they make groups of four.
  Seen from above, each group is one point, and each point has four neighbours most of the time. There two tours
  are known. Cut the second one at one move. Back in the places, it is four strands, and moves inside the groups
  at its two ends tie them into one tour. What is left is a ring of squares, which is shared out for a few small
  sizes. Two squares can then be put in where both colours pass: the first one mixes the strands and the second
  one brings them back. So the small sizes give all the others.

With two, four or six steps of that last kind, three tours always exist. With none, most cases are proved, and
the problem note says what is left. A preprint claims all of it, and is unconfirmed (step 6). The idea of the ring
of squares is from that preprint; the proof in Lean is our own.

**Play.** Take the notes C, E♭, G♭ and A in two octaves, eight places. The steps are "up or down a minor third"
and "change octave". Walk through all eight places and come back, with moves of both kinds.

**Read.** Lean, in `MusicConjectures/Paths/`: `StepBlocks.lean` for the block that repeats,
`SquareBundle.lean`, `FourOwnOpposites.lean` and `SixOwnOpposites.lean` for the last kind of step. Only the heads
of the files.

**Question.** A place has six neighbours, and two of the steps are their own opposite. How many steps are there
in all? *Answer: four. The two give one neighbour each, and the two others give two each.*

## After that

The problem note has every statement with its Lean name, the table of cases not covered, and
what could be done next.
