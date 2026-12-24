# Learning the closed tours of a chord's web

Start here to learn why a chord's transpositions and the notes can be walked in one loop, with a
tutor (a person or a program) or alone. What is proved, what is only claimed and what is open is in
[`../problems/arxiv-2504.16205.md`](../problems/arxiv-2504.16205.md), which is a reference, not an
introduction. A small page to play the tours is [`chord-web-tour.html`](chord-web-tour.html)
(phone-friendly; recorded electric piano, piano, guitar and strings, loaded from the web).

The sources, read in this order:

- **BPŽ**: S. Bonvicini, T. Pisanski, A. Žitnik, "All generalized rose window graphs are
  hamiltonian", [arXiv:2504.16205](https://arxiv.org/abs/2504.16205).
- **AZ**: B. Alspach, C.-Q. Zhang, "Hamilton cycles in cubic Cayley graphs on dihedral groups",
  *Ars Combinatoria* 28 (1989), 101–108.
- **BPŽ2**: the same authors, [arXiv:2604.21607](https://arxiv.org/abs/2604.21607).

## For the tutor

- Take the steps in order. Each has an idea, something to play, where to read, the Lean file, and
  a question with its answer. Move on when the question is answered without help.
- Play first, name second: piano, guitar, or hexagonal pads; for 24 notes, the demo page.
- Read the docstrings of `MusicConjectures/Paths/ChordWebTours.lean` and
  `KnownResults/Combinatorics/Graph/CyclicHaarHamiltonian.lean` before any proof, and never ask the
  learner to read a proof.
- What something sounds like is for the learner to say. Nothing here claims it.
- Do not give the answer with the question.

Notes are numbered from 0 = C. A **note clock** is the notes of one octave counted round: 12 half
steps, or 24 quarter-tone steps. The papers call the web a *cyclic Haar graph*, the notes of the
chord its *spokes* or *offsets*, and a closed tour a *Hamiltonian cycle*.

## Step 1. The web of a chord

**Idea.** Move a chord to each of the 12 starting notes: its 12 transpositions. Write them in one
ring and the 12 notes in another, and join each transposition to the notes it holds. This is the
chord's web. Two transpositions that share a note meet at that note.

**Play.** C7 (C E G B♭), then F7, holding the C they share.

**Read.** BPŽ p. 2 (cyclic Haar graphs among the bicirculants). Lean: the namespace `ChordWeb` in
`MusicConjectures/Paths/ChordWebTours.lean`, where the vertex `(r, false)` is the chord moved up by
`r` and `(x, true)` is the note `x`.

**Question.** Which dominant seventh chords hold the note C? *Answer: four, one for each note of
the chord: C7 (its root), A♭7 (its third), F7 (its fifth), D7 (its seventh).*

## Step 2. A closed tour

**Idea.** A closed tour goes chord, note, chord, note, ..., uses every chord and every note
exactly once, and ends where it began. Each note of the tour is held from the chord before it into
the chord after it. With 12 chords and 12 notes, every note of the octave serves once as the held
note.

**Play.** On the demo page, C7, "Play the tour": C7 F7 B7 D7 E7 A7 E♭7 F♯7 A♭7 D♭7 G7 B♭7 and back
to C7, the held notes being C E♭ A D E G D♭ F♯ A♭ B F B♭.

**Read.** Lean: `ChordWeb.isTour_seventh` (this very tour, checked step by step).

**Question.** In that tour, which note is held from C7 into F7, and what is it in each chord?
*Answer: C; the root of C7 and the fifth of F7.*

## Step 3. When there is no tour

**Idea.** A tour needs the web to be **connected**: from any transposition, shared notes lead to
every other. If every step between two notes of the chord is a multiple of some divisor of 12, the
web falls into that many pieces and no tour exists.

**Play.** On the demo page, C°7: tap C°7, then D♭°7. They share no note, and no chain of shared
notes joins them.

**Read.** Lean: `TriadCycles.connected_triad_iff` for three notes; the hypothesis `hconn` of
`ChordWeb.web_isHamiltonian`.

**Question.** Into how many pieces does the web of the augmented triad C E A♭ fall? And the web of
C D F♯? *Answer: four (every step is a multiple of 4 half steps); two (every step is even: the two
whole-tone scales).*

## Step 4. Three notes are enough

**Idea.** For a chord of three notes with a connected web, a tour always exists (AZ). For a bigger
chord on 12 or 24 notes, three of its notes can be chosen whose own web is already connected. That
smaller web lives inside the big one and has the same chords and notes, so its tour is a tour of
the big web. The choice: one step of the chord that is odd, one that is not a multiple of 3; 12 and
24 have no other prime to care about.

**Play.** C7 without its seventh: C E G. On the demo page, tap the notes C, E, G and play the
tour; every step of it is also a step in the web of C7.

**Read.** BPŽ Proposition 5.1, p. 17 (the statement and this argument, for note clocks that are a
product of at most three prime powers); AZ Theorem 3.1, p. 105. Lean:
`SimpleGraph.isHamiltonian_cyclicHaar` in
`KnownResults/Combinatorics/Graph/CyclicHaarHamiltonian.lean`;
`ChordWeb.web_isHamiltonian_twelve` and `web_isHamiltonian_twentyFour`.

**Question.** Do the three notes C, E, B♭ of C7 connect the web on their own? *Answer: no. Their
steps are 4, 6 and 10 half steps, all even, so their web has two pieces. C, E, G do: 4 and 7.*

## Step 5. Quarter tones

**Idea.** Nothing in step 4 is special to 12. On 24 notes the chord 0, 7, 14, 20 (three stacked
neutral thirds of 7 quarter-tone steps) has a connected web of 24 chords and 24 notes, and a tour.

**Play.** On the demo page, "Quarter tones (24 notes)".

**Read.** Lean: `ChordWeb.isTour_neutralSeventh`.

**Question.** Why is this web connected? *Answer: 7 shares no factor with 24, so stepping by the
neutral third alone already reaches every note.*

## Step 6. Where three notes stop being enough

**Idea.** The argument of step 4 needs one step of the chord for each prime dividing the size of
the note clock, and picks at most two steps. With three primes a little more care still works, so it
covers every note clock of fewer than 210 notes. With four primes this argument fails: on 210
notes (2 × 3 × 5 × 7) the chord 0, 6, 20, 195 has a connected web, but any three of its notes
leave it in pieces. The tour is still there: a longer proof, which joins paths through parts of the web, gives one
for every connected web on every note clock.

**Read.** Lean: `ChordWeb.web_isHamiltonian_of_connected`, and the docstrings of
`KnownResults/Combinatorics/Graph/CyclicHaarAll.lean` and `HaarPaths.lean`. BPŽ2 Theorem 1.5, p. 3, and p. 24 for the first cases not settled there; BPŽ Conjecture
1, p. 2, for the question in full. Even note clocks are settled by B. Alspach, C. C. Chen, M. Dean,
*Ars Math. Contemp.* 3 (2010), Theorem 1.8, p. 31. A preprint, J. Chen, J. Ou, Y.-L. Qin, B. Xia,
K. Yuan, [arXiv:1810.13311](https://arxiv.org/abs/1810.13311), states a tour for every connected web on
every note clock (Theorem 1.3, p. 2); the Lean proof follows its strategy, with the changes listed in the
[problem note](../problems/arxiv-2504.16205.md).

**Question.** For 0, 6, 20, 195 on 210 notes, which prime divides every step among 0, 6, 20? Among
0, 6, 195? Among 0, 20, 195? Among 6, 20, 195? *Answer: 2; 3; 5; 7 (the steps there are 14, 189
and 175).*

## Printed statements to watch

None noted for these steps.
