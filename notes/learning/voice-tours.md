# Learning voice-leading tours

Start here to learn one question and its answer, with a tutor (a person or a program) or alone: can you
play every chord of k notes once each, moving one voice a half step at a time? The answer is
T. C. Enns's:

- **E**: T. C. Enns, *Hamiltonian circuits and paths in subset graphs with circular adjacency*,
  *Discrete Math.* 122 (1993) 153–165, doi:[10.1016/0012-365X(93)90292-2](https://doi.org/10.1016/0012-365X(93)90292-2)

The summaries are our own words. [`../problems/voice-leading-tours.md`](../problems/voice-leading-tours.md) says
what is proved, what is only computed and what is still open. It is a reference, not an introduction.

## For the tutor

- Take the steps in order. Each has an idea, something to play, where to read, the Lean file, and
  a question with its answer. Move on when the question is answered without help.
- Play first, name second. Use a piano, a guitar (a half step is one fret) or hexagonal pads.
- The docstring at the top of each Lean file says in plain words what it proves. Read it before the
  proofs, and never ask the learner to read a proof.
- What something sounds like is for the learner to say. Nothing here claims it.
- Do not give the answer with the question.

Lean paths are from `MusicConjectures/`. Notes are numbered C = 0, C♯ = 1, …, B = 11, and the 12 notes
are read round a note clock, so B and C are neighbours.

## Step 1. A chord, and a move

**Idea.** A chord here is a set of k different notes of the note clock; a voice never doubles another.
A *move* takes one note of the chord a half step up or down, onto a note the chord does not already
have. A chord of k notes has at most 2k moves, fewer when two of its notes are neighbours.

**Play.** C E G, then each of its moves in turn, back to C E G after each: B E G, C♯ E G, C E♭ G,
C F G, C E F♯, C E A♭.

**Read.** E p. 153 writes a chord as a row of n zeros and ones (one for each note played); a move swaps
two neighbouring entries, the first and the last counting as neighbours. Lean: `MoveRel` and
`voiceGraph` in `VoiceLeading/VoiceTours.lean`.

**Question.** How many moves does C C♯ D have, and how many does C E G have?
*Answer: 2 (C down to B, D up to E♭) and 6.*

## Step 2. A tour, on a small scale

**Idea.** A *tour* plays every chord once, each step a move. A *closed tour* also comes back to its
first chord with one more move, so it can be played round and round. Try it first on five notes: take
the scale C D E G A as a note clock of five, and let a move be one step along the scale (A and C are
neighbours).

**Play.** All ten pairs of notes of the scale, once each: C D, C E, D E, D G, E G, E A, G A, C G, C A,
D A, and back to C D.

**Read.** E Fig. 1 p. 155 (this tour, written in zeros and ones). Lean: `hasClosedTour_five_two` in
`VoiceLeading/VoiceToursSmall.lean`.

**Question.** Check two steps of the list where a voice crosses from A round to C. Which are they?
*Answer: G A to C G, and D A to C D.*

## Step 3. Every three-note chord of the twelve notes

**Idea.** On 12 notes there are 220 chords of three notes: the 24 major and minor triads, the
diminished and augmented ones, and every cluster and spread in between. They have a closed tour. The
one in Lean starts G A B♭, G♯ A B♭, G♯ A B, G♯ A C, G♯ A C♯, G♯ A D, …

**Play.** Those first steps, slowly, listening to the voice that moves. Then find where a major or a
minor triad comes, and what comes just before and after it.

**Read.** E Thm 1 p. 154: a closed tour exists unless n and k are both even, or k is 2 or n − 2 with
n ≥ 7. Lean: `hasClosedTour_twelve_three` in `VoiceLeading/VoiceToursTwelve.lean`, the tour itself in
`VoiceLeading/Data/VoiceToursData.lean` (and the 792 five-note chords in
`VoiceLeading/VoiceToursTwelveFive.lean`).

**Question.** C C♯ D has two moves (step 1). What does that force in every closed tour?
*Answer: the tour comes in by one move and leaves by the other, so B C♯ D, C C♯ D, C C♯ E♭ (or the
reverse) are always played in a row. The Lean tour has them.*

## Step 4. Four notes: no tour at all

**Idea.** Add up the notes of a chord. A move changes the sum by 1, or by 11 when a voice crosses
between B and C: always by an odd amount, so the sum goes from even to odd or back at every move. A
tour alternates, so its even and odd chords differ by at most one. The 495 four-note chords split
255 even and 240 odd: a walk that never repeats a chord plays at most 481 of them, and no tour exists.
The same happens whenever n and k are both even.

**Play.** C E G B♭ (sum 21, odd). Move one voice and add again; move again. Seven chords in, count how
many of each kind you played.

**Read.** E Lemma 1 p. 154 (stated with a count of the extra steps any list of the chords needs), and
Thm 2 p. 164: a tour exists exactly when n and k are not both even. Lean: `neg_one_pow_adj` and
`no_tour_of_even` in `VoiceLeading/VoiceTours.lean`.

**Question.** How do the 66 two-note chords of 12 notes split, and how many must any walk leave out?
*Answer: 30 even and 36 odd; at most 30 + 31 = 61 are played, so at least 5 are left out.*

## Step 5. Two notes: a tour, but never back home

**Idea.** On an odd number of notes the pairs have a tour (step 2 was one), but from 7 notes up never
a closed one. A pair of neighbours, like C C♯, has only two moves, and a closed tour must use both.
Following these forced steps from C C♯ gives C D, C♯ D, C♯ D♯, D D♯, …: a ring of the half steps and
whole steps alone, which closes before it reaches any wider pair.

**Play.** That ring, from C C♯ until it comes back to C C♯.

**Read.** E Lemma 2 p. 154 (stated there, from Joichi and White) and Thm 1 p. 154. Lean:
`not_hasClosedTour_two` in `VoiceLeading/VoiceToursEnns.lean`.

**Question.** On 12 notes, how many pairs are in that ring, and how many does it leave out?
*Answer: 24 (12 half steps and 12 whole steps); 42 are left out.*

## Step 6. Voices in turn

**Idea.** Ask more: the voices, named in their order round the note clock, move strictly in turn (one,
two, three, one, …). This goes beyond Enns. For three voices it never works on any note clock of 5 notes
or more: proved in Lean for every size but 11, and 11 settled by a computer search.

**Play.** From C E G, move the lowest voice, then the middle one, then the top one, again and again, and
try to avoid every chord already played.

**Read.** [`../problems/voice-leading-tours.md`](../problems/voice-leading-tours.md), "Voices in turn". Lean:
`no_roundRobin_three` in `VoiceLeading/VoiceTurns.lean`.

**Question.** Without any counting of gaps, why can three voices in turn never make a closed tour on 12
notes? *Answer: the voices are back in their places only after a multiple of 3 steps, and 220 is not
a multiple of 3.*

## After that

[`../problems/voice-leading-tours.md`](../problems/voice-leading-tours.md) has every statement with its Lean
name and the sources. Enns's two theorems are now proved in Lean for every note clock (`ennsTours`,
`ennsClosedTours`, `VoiceToursFour`).
