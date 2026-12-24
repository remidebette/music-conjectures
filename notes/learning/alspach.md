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

## After that

The problem note has every statement with its Lean name, the table of cases not covered, and
what could be done next.
