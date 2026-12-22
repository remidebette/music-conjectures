# Learning when the web of shared notes fixes a chord

Start here to learn which note clocks let the web of shared notes between a chord's
transpositions fix the chord, with a tutor (a person or a program) or alone. What is proved and
what is computed is in [`../problems/bci-note-clocks.md`](../problems/bci-note-clocks.md), which is
a reference, not an introduction. A small page to listen to the pairs of chords below is
[`bci-web-demo.html`](bci-web-demo.html) (phone-friendly; recorded electric piano and other sounds, loaded from the web).

The sources, read in this order:

- **SAI**: A. Sattari, M. Arezoomand, M. A. Iranmanesh, "On BCI-groups and CI-groups",
  [arXiv:2003.06624](https://arxiv.org/abs/2003.06624).
- **DR**: T. Dobson, G. Robson, "On the BCI problem",
  [arXiv:2411.07652](https://arxiv.org/abs/2411.07652).
- **KK**: H. Koike, I. Kovács, "Isomorphic tetravalent cyclic Haar graphs",
  [arXiv:1212.3208](https://arxiv.org/abs/1212.3208).

## For the tutor

- Take the steps in order. Each has an idea, something to play, where to read, the Lean file, and
  a question with its answer. Move on when the question is answered without help.
- Play first, name second: piano, guitar, or hexagonal pads; for 18 and 24 notes, the demo page.
- Read the docstring of `MusicConjectures/Chords/BCINoteClocks.lean` before any proof, and never ask
  the learner to read a proof.
- What something sounds like is for the learner to say. Nothing here claims it.
- Do not give the answer with the question.

Notes are numbered from 0 = C on 12 notes; on 18 and 24 notes, from 0 = C in equal steps.

## Step 1. The web of a chord

**Idea.** Write a chord's 12 transpositions in one row and the 12 notes in another; join each
transposition to the notes it holds. Two transpositions that share a note meet at that note. This
is the web: for the C major triad, the transposition on F meets the one on C at the note C.

**Play.** C major, then each major triad that shares a note with it, holding the shared note.

**Read.** `notes/problems/orbit-covers.md` (the nerve of an orbit cover is the same web); DR
Definition 1.3, p. 3 (the Haar graph). Lean: `nerveIso_iff_blocks` in `Chords/OrbitCover.lean`.

**Question.** With how many major triads does C major share exactly one note, and with how many
two? *Answer: six (E♭, E, F, G, A♭, A), and none.*

## Step 2. What keeps the web

**Idea.** Transposing a chord, inverting it, or multiplying every note by a number coprime to the
note clock (on 12 notes by 5 or 7: the chromatic scale becomes the circle of fifths) renames the
transpositions and the notes, and keeps the web. These are the affine maps `x ↦ u x + t`.

**Play.** C–C♯–D, then multiply every note by 7: C–G–D.

**Read.** SAI p. 2 (the definition of a BCI graph). Lean: `AffineEquiv.nerveIso`.

**Question.** Multiply the major triad `{0, 4, 7}` by 5. Which chord comes out, and is its web
the same? *Answer: `{0, 8, 11}`, the notes A♭ B C, a minor third and a half step; its web is the
same as the major triad's.*

## Step 3. On 12 notes the web fixes the chord

**Idea.** On 12 notes no two chords share a web unless one is an affine image of the other: the
web shows the chord up to transposition, inversion and the circle of fifths (proved in Lean,
`isBCI_twelve`, by a computation the kernel checks). The web sees more than interval content: the
hexachords C C♯ D E F F♯ and C C♯ D D♯ E G♯ have the same interval content and different webs.

**Play.** The two hexachords, as clusters and spread out.

**Read.** SAI Theorem 4, p. 5, and Theorem 5, p. 8 (the cases known in print: primes, 4, 9 and
twice a prime). Lean: `triadNerveConverse` (`Chords/TriadThird.lean`), `tetradNerveConverse`
(`Chords/TetradNerve.lean`); `isBCI_twelve` (`Chords/BCITwelve.lean`), with the invariant of
`Chords/WebRefinement.lean`: mark a transposition, colour each block of the web from its
transpositions and each transposition from its blocks, and repeat.

**Question.** 12 is `4 · 3`. Is it covered by SAI's Theorems 4 and 5? *Answer: no; 12 is neither a
power of a prime nor twice a prime. Here it rests on a computation, checked in Lean.*

**Question.** The pentachords C C♯ D♯ F F♯ and C C♯ D E G have the same interval content. Are
their webs the same? *Answer: no (they are different affine classes, and 12 is BCI); colour
refinement from one marked transposition does not see the difference within three rounds, and
marking a second one does.*

## Step 4. Where it fails: 8, 18, 24

**Idea.** On 8 notes, `{0, 1, 2, 5}` and `{0, 1, 3, 4}` share a web; spread out, so do chords on
every multiple of 8, 24 among them. On 18 notes (third tones), `{0, 1, 4, 6, 12}` and
`{0, 4, 6, 7, 12}` share a web: both hold `{0, 6, 12}`, and the second moves the note 1 by a third
of the octave. 18 is the new case found here.

**Play.** On the demo page: the two 18-note chords, then the two 24-note chords `{0, 1, 2, 13}` and
`{0, 5, 7, 12}`.

**Read.** KK Theorem 1.1, p. 2. Lean: `not_isBCI_of_eight_dvd`, `not_isBCI_eighteen`,
`not_isBCI_twentyFour` in `Chords/BCINoteClocks.lean`.

**Question.** Why is no multiple of 18 BCI? *Answer: a note clock inside a BCI note clock is BCI
(`IsBCI.of_dvd`; SAI Lemma 1, p. 4), and 18 is not.*

## Step 5. The conjecture

**Idea.** BCI note clocks up to 30: all but 8, 16, 18, 24, 25, 27. Our conjecture: 9, and `k`,
`2 k`, `4 k` with `k` odd and squarefree. The "only if" half is proved in Lean: a note clock
outside the list has 8, 18, 27, `p²` or `9 p` notes inside it (`p ≥ 5` prime), and each of those
has a pair of chords with one web. On `p²` notes: the multiples of `p` with `{1, 1 + p}`, and the
multiples of `p` with `{1, 1 + 2 p}`; the renaming doubles each note's distance to its residue
modulo `p`. (It was known before but for 18, by another road: BCI implies CI, SAI Theorem 1, p. 2,
and Muzychuk's list of CI note clocks, SAI Theorem 3, p. 5.) The "if" half is known for the `n` with `gcd(n, φ(n)) = 1`
(15, 33, 35, …), through Pálfy's theorem on structures with a cyclic automorphism, and for the
odd products of two or three distinct primes (21, 39, 105, …), through Morris's theorem that the
dihedral groups of those orders twice over are DCI (J. Morris, arXiv:2311.12277, 2023, Theorem
1.2, p. 2; the web is a Cayley graph of the dihedral group on its reflections). In Lean: every
prime (`isBCI_prime`, `Chords/BCIPrime.lean`: Sylow's theorem makes the transpositions and their
renamed copy conjugate), every twice an odd prime (`isBCI_twicePrime`, `Chords/BCITwicePrime.lean`:
the same Sylow step on the even translations, and a count of the notes a bijection of order `p`
fixes), every product of two primes `q < p` (`isBCI_primeProduct`,
`Chords/BCIPrimeProductTheorem.lean`: the same Sylow step when `p²` does not divide the group of
renamings; when it does, a renaming that slides each class modulo `q` by its own multiple of `q`
leaves at most one class split, and such chords are matched class by class), every four times a
prime `p ≥ 5` (`isBCI_fourP`, `Chords/BCIFourPTheorem.lean`: the same two cases; with four
classes modulo 4 two split classes can remain, at distance 2, and then the even notes form a note
clock of `2 p` notes where `isBCI_twicePrime` applies), and every BCI note clock up to 15 by
computation (`Chords/BCISmall.lean`, `BCITwelve.lean`, `BCIFifteen.lean`). Open from 30 on: the
products of three or more primes, 30, 42, 60, 66, 70, …

Which chords share a web? On the note clocks up to 27 that are not BCI, almost every pair is a
*slide* (`nerveIso_slide_class`, `Chords/BCIWebMoves.lean`): keep a part of the chord that repeats
under a step `(1 - u) d`, and stretch the other notes, all in one class modulo `d`, by `u` around
their residue. Slides explain every pair on 8, 18, 25 and 27, all but one on 16 and all but nine on
24 (`scripts/bci_web_moves.js`). For the ten pairs left, the renaming is affine on each class
modulo 2 or 4 (`nerveIso_classAffine`), with different multipliers on different classes.

**Question.** Why does the Sylow argument work on 13 notes and not on 26? *Answer: on 13 notes
the transpositions form a group of order 13, and 13² does not divide 13!, so they are a Sylow
subgroup of any group of renamings that contains them, and any two such subgroups are conjugate.
On 26 notes the transpositions have order 26 and 13² divides 26!: nothing forces them to be
Sylow.*

**Read.** SAI Theorem 3, p. 5; DR Problem 2.13, p. 7. Lean: `BCINoteClockConjecture`;
`IsBCI.eq_nine_or_exists`, `not_isBCI_sq`, `not_isBCI_nine_mul` (`Chords/BCISlides.lean`).

**Question.** Is 36 BCI? And 60? *Answer: 36 is not (a multiple of 18); 60 = 4 · 15 with 15 odd and
squarefree, so the conjecture says yes, and nothing here proves it; `gcd(60, φ(60)) = 4`, so
Pálfy's theorem does not either.*

**Question.** On 49 notes, rename each note `r + 7 k` (`r` from 0 to 6) as `r + 14 k`. Where do the
notes of the chord {multiples of 7, 1, 8} go, and is the renaming a multiplication followed by a
transposition? *Answer: the multiples of 7 stay multiples of 7, 1 stays 1 and 8 = 1 + 7 goes to
1 + 14 = 15: the chord becomes {multiples of 7, 1, 15}, the second chord of the pair. The renaming
is not affine: it fixes 0 and 1, so it would have to be the identity, yet it moves 8.*
