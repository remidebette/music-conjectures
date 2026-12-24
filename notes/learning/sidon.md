# No interval twice (Sidon sets)

Start here to learn what a Sidon set is, with a tutor (a person or a program) or alone: a chord in
which no interval occurs twice.

The sources:

- **BS**: L. Babai, V. T. Sós, "Sidon sets in groups and induced subgraphs of Cayley graphs", European
  J. Combin. 6 (1985), 101–114, [doi:10.1016/S0195-6698(85)80001-9](https://doi.org/10.1016/S0195-6698(85)80001-9).
- **G**: B. Green, "100 open problems", problem 31 and its comments,
  [pdf](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf).

## For the tutor

- Take the steps in order. Move on when the question is answered without help.
- Play first, name second: piano, guitar, or hexagonal pads; step 2 needs quarter tones.
- Read the docstring at the top of each Lean file before the proofs, and never ask the learner to
  read a proof.
- What something sounds like is for the learner to say. Nothing here claims it.
- Do not give the answer with the question.

Notes are numbered from 0 = C, in equal steps.

## Step 1. Every pair its own interval

**Idea.** Take the note clock: the 12 notes of an octave on a ring (or 24 with quarter tones). The
interval between two notes is the number of steps between them, the shorter way round: 1 to 6 on 12
notes, 1 to 12 on 24. A chord is a *Sidon set* when no interval occurs between two different pairs of
its notes.

**Play.** C D♭ E♭ G, pair by pair: half step, whole step, minor third, major third, fourth, tritone. All
six intervals, once each: an all-interval tetrachord. Up to transposition and mirror there is one
other, C D♭ E F♯. Then C7 (C E G B♭): the minor third comes twice, E–G and G–B♭. Play these two pairs
one after the other: the same interval, moved.

**Read.** BS Definition 1.1, p. 102. Lean: `Finset.IsBabaiSosSidon` in
`KnownResults/Combinatorics/Additive/BabaiSosSidon.lean`.

**Question.** Why is C, D, E not a Sidon set, although it has only three pairs and six intervals are
free? *Answer: C–D and D–E are both a whole step. In sums, C + E = D + D. The notion of Babai and Sós
forbids `a + b = c + c` for three different notes. It allows only `a + a = b + b`, which on a note
clock means that `a` and `b` are a tritone apart: one pair, counted once.*

## Step 2. The ceiling

**Idea.** A chord of `k` notes has `k (k − 1) / 2` pairs, and a clock of `n` notes (`n` even) has only
`n / 2` intervals. So on 12 notes a Sidon set has at most 4 notes (6 pairs for 6 intervals), and on 24
at most 5 (10 pairs for 12 intervals; 6 notes need 15). Both ceilings are reached.

**Play.** On 24 notes, the chord `{0, 1, 3, 7, 12}`. It has ten intervals out of twelve, none twice.

**Read.** BS Remark 3.3, p. 104.

**Question.** Which two intervals does `{0, 1, 3, 7, 12}` leave out? *Answer: 8 and 10 quarter tones, the
major third and the fourth.*

## Step 3. Other groups

**Idea.** Put any commutative group of `n` elements in place of the clock. The ceiling is still a constant
times `√n`. Whether every such group has a Sidon set of a fixed fraction of `√n` (Green asks for
`0.01 √n`) is open. It is known for note clocks and for some other families. For all groups together,
the known sets have a size of the order of `n^(1/3)`.

**Read.** BS Theorem 4.2, p. 105 (the cube root), Proposition 5.1, p. 106 (the parabola), Remarks 5.5–5.6,
p. 107 (note clocks, Singer's sets). Lean:

- `KnownResults/Combinatorics/Additive/BabaiSosSidon.lean`: how the notion compares with Tau Ceti's strict
  `Finset.IsSidon`, and how a set is carried from a subgroup, from a quotient, or along a map that
  keeps equal sums equal.
- `KnownResults/Combinatorics/Additive/SidonGreedy.lean`: a group of odd order `n` has one with
  `n ≤ #S ^ 3`.
- `KnownResults/Combinatorics/Additive/SidonCubeRoot.lean`: every group has one with `3 n ≤ 4 #S ^ 3`, so
  Green's `0.01 √n` is reached for `n` up to `5.625 · 10¹¹`.
- `KnownResults/Combinatorics/Additive/SidonNoteClock.lean`: every note clock has one with `n ≤ 8 #S ^ 2`, so
  `0.01 √n` is reached for every `n`. The notes of a small clock are read on a large one.
- `KnownResults/Combinatorics/Additive/SidonLargeSubgroup.lean`: from a subgroup or a quotient to the group.
- `KnownResults/Combinatorics/Additive/SidonBox.lean`: write the numbers of an integer Sidon set in a mixed
  radix: a product of `k` note clocks gets one with `n ≤ 2 ^ (k + 2) #S ^ 2`.
- `MusicConjectures/Chords/GreenSidon.lean`: these cases in the exact shape of Green's question, as
  formal-conjectures states it.
- `KnownResultsPaperLib/Combinatorics/Additive/ParabolaSidon.lean`: the points `(x, x²)` over a finite
  field of odd characteristic.
- `KnownResults/Combinatorics/Additive/SidonCubes.lean`: the points `(x, x³)` in characteristic two.
- `KnownResults/Combinatorics/Additive/SidonWittTwo.lean` and `SidonClocksOfFour.lean`: the Teichmüller
  lifts of Witt vectors of length two, a Sidon set of `2 ^ m` elements in `(ℤ / 4) ^ m`.
- `MusicConjectures/Chords/SidonClocksOfNine.lean`: half of the Teichmüller lifts in characteristic
  three, a Sidon set of `(3 ^ m + 1) / 2` elements in `(ℤ / 9) ^ m`.
- `KnownResultsPaperLib/Combinatorics/Additive/SidonElementary.lean`: so `F × F` has one of size `#F` for
  every finite field `F`, and a group with `p x = 0` for every `x` has one with `n ≤ p #S ^ 2`.

**Repair.** Green defines a Sidon set by "each sum is made at most once", which also forbids
`a + a = b + b`. Read that way, his question has a trivial answer, no: in a group where every element is
its own opposite, such a set has at most one element. The notion of Babai and Sós makes the question
real, and the formal statement in formal-conjectures uses it (`Green31.IsGroupSidon`).

**Question.** On 12 notes, is `{C, F♯}` a Sidon set for Babai and Sós? And in the strict sense? *Answer:
yes, it has one pair; no, since C + C = F♯ + F♯.*
