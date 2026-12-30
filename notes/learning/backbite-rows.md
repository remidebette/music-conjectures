# Learning the backbite and the crossing

Start here to learn how one move reshapes a row of all 12 notes into any other, when it cannot,
and what a crossing is, with a tutor (a person or a program) or alone. What is proved, what is only
computed and what is open is in [`../problems/arxiv-2610.05068.md`](../problems/arxiv-2610.05068.md),
which is a reference, not an introduction. A small page to play the rows is
[`backbite-rows.html`](backbite-rows.html) (phone-friendly; recorded piano, loaded from the web).

Sources:

- **K**: A. Kazazi, "Connectivity of the reconfiguration graph of Hamiltonian paths",
  [arXiv:2610.05068](https://arxiv.org/abs/2610.05068).
- **P**: L. Pósa, "Hamiltonian circuits in random graphs", *Discrete Mathematics* 14 (1976),
  359–364 (the move, p. 360, there called an allowable transformation; now known as a Pósa
  rotation).
- **O**: O. Ore, "Note on Hamilton circuits", *American Mathematical Monthly* 67 (1960), p. 55,
  Theorems 1 and 2 (the count, on a cyclic arrangement).
- **B**: J. A. Bondy and V. Chvátal, "A method in graph theory", *Discrete Mathematics* 15 (1976),
  p. 112, proof of (2.1) (the count along a path).

## For the tutor

- Take the steps in order. Each has an idea, something to play, the Lean file, and a question
  with its answer. Move on when the question is answered without help.
- Play first, name second: piano, guitar, or hexagonal pads; the page for the folds.
- Read the docstrings of `MusicConjectures/Paths/Backbite.lean` and
  `MusicConjectures/Paths/BackbiteCrossing.lean` before any proof, and never ask the learner to
  read a proof.
- What something sounds like is for the learner to say. Nothing here claims it.
- Do not give the answer with the question.

Notes are numbered from 0 = C on the 12-note clock (the notes of one octave counted round). A
**row** is all the notes in some order, each once, where every step is one of the allowed
intervals; the papers call it a *Hamiltonian path* of the graph whose points are the notes and
whose edges are the allowed steps. A row is not a melody: it has no rhythm and no repeated note.

## Step 1. A row

**Idea.** Choose the allowed steps, for example a minor or a major third up or down. A row visits
all 12 notes with such steps only.

**Play.** On the page, "12 notes by thirds", then Play. On a keyboard: C E♭ F♯ A, then find a
third that leaves this group of four.

**Lean.** `IsHamPath` in `Backbite.lean`; the count, `card_hamPaths_thirds` in `BackbiteNotes.lean`.

**Question.** With minor thirds alone, is there a row? *Answer: no. Minor thirds from C only
reach C, E♭, F♯ and A.*

## Step 2. The backbite

**Idea.** The last note of a row may also follow some earlier note x. Fold the end back there:
the row goes straight from x to the old last note, and the stretch after x is played backwards.
The note that came after x is the new last note. This is the backbite (K; the rotation of P).

**Play.** On the page, tap a note with a dashed ring, and play the row before and after.

**Lean.** `BackbiteAt` in `Backbite.lean`; `backbiteAt_iff_posaRotateList` says it is the
rotation of the community library.

**Question.** After a backbite onto x, which notes have kept their place in the row? *Answer:
the notes up to x. The others are the same notes in the opposite order.*

## Step 3. Linked rows

**Idea.** Two rows are linked when backbites, at either end, lead from one to the other. On the
thirds, on the hexagonal pads, and for the tours of the 24 major and minor chords by P, L and R
(each step changes one note of the chord), every row is linked to every other.

**Play.** On the page, "Count what these moves reach from here", in each of the first three
choices.

**Lean.** `backbiteLinked_thirds` (`BackbiteNotes.lean`), `backbiteLinked_plr`
(`BackbiteTriads.lean`), and the files under `BackbiteHex/` for the pads.

**Question.** Why does the count treat a row and its reverse as one? *Answer: the move may be
made at either end, so reading a row backwards changes nothing about what it can reach.*

## Step 4. Loops and crossings

**Idea.** A row loops when its last note can lead back to its first. A row has a **crossing**
when some note x of it can follow the last note while the note after x can precede the first.
Then the backbite onto x gives a row that loops.

**Play.** On the page, "12 notes, hexagonal pads": the two dotted lines are the crossing; press
"Close into a loop" and play the loop.

**Lean.** `HasCrossing` and `hasCrossing_of_endsJoined` in `BackbiteCrossing.lean`.

**Question.** A row already loops. Does it have a crossing? *Answer: yes: take x the note before
the last one. The two lines are then the last step of the row and the step that closes the loop.*

## Step 5. Enough neighbours give a crossing

**Idea.** If the first and the last note of a row have, together, at least as many neighbours as
there are notes, the row has a crossing (O, B): the notes after a neighbour of the first, and the
neighbours of the last, are too many to avoid each other. On the hexagonal pads each note has six
neighbours, and six and six make twelve.

**Play.** On the page, hexagonal pads, "Random move" many times: the dotted lines or the loop are
always there. On the thirds they are sometimes missing.

**Lean.** `SimpleGraph.Walk.IsHamiltonian.exists_adj_getVert_of_card_le_degree_add_degree`
(`KnownResults/Combinatorics/Graph/OreCrossing.lean`), `crossingProperty_of_ore`,
`crossingProperty_hexNotes`.

**Question.** On the thirds each note has four neighbours. Why does the argument stop? *Answer:
four and four make eight, fewer than twelve, so the two sets of notes can avoid each other.*

## Step 6. Pockets: rows that stay stuck

**Idea.** Two notes a and a' with only two neighbours each, sharing a neighbour h. In a row that
reads a, ..., a', h, ..., the only fold at the end a is onto h, and it makes a' the end; the only
fold there goes back. With such a pocket at both ends, a row reaches three others and no more.
The smallest graphs that have a loop and stuck rows are of this kind, on 10 points (267 of
them, by enumeration).

**Play.** On the page, "10 notes, stuck rows": fold, swap ends, fold, and count.

**Lean.** None: computed by `scripts/backbite_closure_step.cpp`.

**Question.** Has a stuck row of a pocket graph a crossing? *Answer: no. The first note has two
neighbours, the second note of the row and h, so x would be the first note or a'; the last note
would then have to be a neighbour of a or of a', which it is not.*

## Open

When every row of a graph has a crossing, are all its rows linked? No graph of up to 10 points
says no (enumeration). K asks it with more neighbours assumed (each note joined to at least half
of the notes), and that case has a proof elsewhere, described in the problem note.
