# Learning the tightest families of triads

Start here to learn how many P, L, R links a family of triads can have, with a tutor (a person or
a program) or alone. The demo page is [`tight-triads.html`](tight-triads.html) (phone-friendly,
recorded piano). The proof is in `KnownResults/Combinatorics/Graph/HoneycombContacts.lean`, and its
form on triads in `MusicConjectures/Chords/TriadClusters.lean`.

The sources:

- **HH**: F. Harary, H. Harborth, "Extremal animals", *J. Combin. Inform. System Sci.* 1 (1976),
  1–8.
- **MRT**: G. Malen, É. Roldán, R. Toalá-Enríquez, "Extremal {p,q}-animals", *Ann. Comb.* 27
  (2023), 169–209, [arXiv:2109.05331](https://arxiv.org/abs/2109.05331).

## For the tutor

- Take the steps in order: an idea, something to play, a question with its answer.
- Play first, name second. What something sounds like is for the learner to say.
- Do not give the answer with the question, and never ask the learner to read a proof.

## Step 1. A link

**Idea.** On the Tonnetz a triad is a triangle whose corners are its three notes. Two triangles
with a common side share two notes, and one move takes one to the other: **P** (C to Cm), **L**
(C to Em) or **R** (C to Am). Call that a link. Every triad has exactly three.

**Play.** C, Cm, C, Em, C, Am, keeping the two shared notes down.

**Question.** Which two notes stay from C to Em, and which one moves? *Answer: E and G stay; C goes
down a half step to B.*

## Step 2. The ring around a note

**Idea.** Six triads hold the note C: C, Am, F, Fm, A♭, Cm. In that order each is linked to the next,
and the last to the first: six chords, six links. No six triads do better.

**Play.** The ring, holding C throughout. On the demo page: "Ring around C".

**Play.** The ring in two halves: F, Am, C, all in C major ("Major half"), then Fm, A♭, Cm, all in C
minor ("Minor half"). Then the whole ring, which crosses between them twice by P, at F–Fm and C–Cm.
Is there a home chord, or only a note that stays? The links do not say: they count shared notes, not
keys.

**Question.** Five chords of the ring, without the sixth: how many links? *Answer: four. Closing
the ring gives two links at once.*

## Step 3. Why there is a best number

**Idea.** N triangles have 3N sides. A side inside the family is shared by two of them, a side on
its outline belongs to one. So 3N = 2 × links + outline: most links means the shortest outline, and
the shortest outlines are as round as a triangular grid allows, close to a hexagon.

**Read.** MRT Corollary 1.8, p. 6 (numbering of arXiv version 1): the least outline of N triangles
is 2⌈(N + √(6N))/2⌉ − N. So the most links is 2N − ⌈(N + √(6N))/2⌉. This is HH, Theorem 4, p. 4, where
the sides are counted once each; MRT writes it for the outline and credits HH.

**Question.** The ring has 6 triangles. What is its outline, and how many links does the count
give? *Answer: outline 6, so (3 × 6 − 6) / 2 = 6 links.*

## Step 4. The open plane and the 12 notes

**Idea.** In the open plane a chord met again further on counts as another chord. On the 12 notes of
the octave the plane closes up: there are only 24 triads, and a strip that runs far enough meets its
own start. The hexatonic loop C Em E A♭m A♭ Cm, by L and P in turn, has 5 links in the open plane and
6 on 12 notes.

**Play.** "Hexatonic loop" on the demo page, then switch between the two Tonnetze.

**Question.** All 24 triads on 12 notes have 36 links. What is the most that 24 triads can have in
the open plane? *Answer: 30. (On 12 notes no triad is on an outline: 3 × 24 / 2 = 36.)*

## Step 5. What is proved, and what is computed

- Proved in Lean: the open plane, for every number of triads, whether or not the family is in one
  piece.
- Computed, not proved in Lean: the best numbers on 12 notes, by going through all 2²⁴ families
  (`scripts/tight_triads.py`).
  They agree with the open plane up to 8 triads and are larger from 9 on (10 against 9).

**Question.** On 12 notes, 16 families of six triads reach six links: 12 of them are the rings
around the 12 notes. What are the other four? *Answer: the four hexatonic loops.*
