# Learning to count trees of triads, and the sandpile group

Start here to learn how many ways the triads can be joined with no loop, why that number is a
multiple of the number of triads, and how one small matrix describes a whole family of tunings, with
a tutor (a person or a program) or alone. What is proved and what is only computed is in
[`../problems/sandpile-tonnetz.md`](../problems/sandpile-tonnetz.md), a reference, not an
introduction.

The sources:

- **B**: N. Biggs, "Chip-firing and the critical group of a graph", *J. Algebraic Combin.* 9 (1999),
  25–45 (Theorem 4.2, p. 31; Theorem 7.3, p. 38).
- **G**: L. Gillibert, [*The Tree Divisibility Conjecture*](https://github.com/Gillibert/ConjecturesGillibert/blob/main/build/tree_divisibility_conjecture.pdf)
  (Conjecture 1 and Proposition 1, p. 1). Its proof is by yxchen-leo, for
  [Left to Solve](https://lefttosolve.com/p/gillibert-tree-divisibility).

## For the tutor

- Take the steps in order: an idea, something to play, a question with its answer.
- Play first, name second. What something sounds like is for the learner to say.
- Do not give the answer with the question, and never ask the learner to read a proof.

A **note clock** is the notes of one octave counted round. Two triads are *linked* when one P, L or R
move takes one to the other.

## Step 1. A tree of triads

**Idea.** Keep some links and drop the others, so that every triad can still be reached from every
other, in one way only. That is a *spanning tree*. It has one link fewer than there are triads: 23
links for the 24 triads.

**Play.** The six triads that hold C, in a ring: C, Am, F, Fm, A♭, Cm, and back to C. Now leave out
one link, say Cm to C, and play from C to Cm the long way round.

**Question.** How many spanning trees does this ring of six have on its own? *Answer: 6, one for each
link left out.*

## Step 2. The number of triads divides the number of trees

**Idea.** On 12 notes the 24 triads have 156,008,448 spanning trees, which is 24 × 6,500,352. This is
no accident: on every note clock with an even number of notes, the number of triads divides the
number of trees.

**Why.** Transposing, and swapping major with minor, takes any triad to any other. So no triad is
special, and each has the same share of all the links of all the trees. That gives the result up to a
factor 2. For the factor 2, look at one triad and a tree that leaves out one of its links: put that
link back, and take away the other link at that triad on the loop it closes. This pairs the trees
with a missing link two by two.

**Read.** G p. 1. Lean: the docstrings of
`KnownResults/Combinatorics/Graph/SpanningTreeDivisibility.lean` and
`MusicConjectures/Chords/SandpileTreeDivisibility.lean`.

**Question.** On a note clock with an odd number of notes, what is still sure? *Answer: the number of
notes divides the number of trees; the number of triads may not. With 5 notes and the moves 0, 1, 3
there are 1815 trees: a multiple of 5, not of 10.*

## Step 3. The sandpile group

**Idea.** Put counters on the notes. A note *fires* by giving one counter to each of its neighbours a
fifth, a major third or a minor third away. Call two arrangements the same when firings turn one into
the other. The arrangements whose counters add up to zero (some notes may owe some) then form a finite
group, the *sandpile group*, and it has as many elements as the graph has spanning trees.

**Play.** C, then its six neighbours: G and F (fifths), E and A♭ (major thirds), E♭ and A (minor
thirds). One firing of C reaches these six.

**Read.** B Theorem 7.3, p. 38. Lean: `Sandpile.lapNote` and `Sandpile.threeTimes` in
`MusicConjectures/Chords/Sandpile.lean`.

**Question.** On 12 notes the notes' group has 52,002,816 elements. How does that compare with the
number of trees of triads in step 2? *Answer: exactly a third.*

## Step 4. One matrix for every meantone tuning

**Idea.** Write the notes along the chain of fifths: F C G D A E ... In a meantone tuning four fifths
make a major third, so a fifth is 1 step along the chain, a major third 4 steps and a minor third 3
steps, on 12 notes, on 19 and on 31. The steps no longer depend on the number of notes. One fixed
8 × 8 matrix C then holds the pattern, and the group of the tuning with n notes comes from Cⁿ − 1.

**Play.** C G D A E: four fifths up, then C with that E.

**Read.** Lean: the docstring of `MusicConjectures/Chords/SandpileTemperament.lean`, which also has
chains of major thirds (magic tunings, 10 × 10) and of minor thirds (hanson tunings, 12 × 12).

**Question.** Why is the matrix 8 × 8? *Answer: the longest step along the chain is 4, and the matrix
needs twice that.*

**Question.** 53 notes to the octave have very good fifths and thirds. Can the meantone matrix be used
there? *Answer: no. The best fifth is 31 steps, and four of them make 18 steps, not the best major
third, 17: it is not a meantone tuning.*
