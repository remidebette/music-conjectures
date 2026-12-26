# Music anchors

For each problem worked on here: what it says in music, where musicians or music theorists
have met the same thing, and the fields of mathematics it draws on. Kept short; the sources
are in the problem's own note. Nothing here names a recording.

Sections for further problems are in their own files here: `arxiv-2610.05068.md` (paths
through all chords and backbites), `gillibert-fair-traversal.md` (paths that use every move
equally), `maximally-even.md` (maximally even sets and well-formed scales),
`sandpile-tonnetz.md` (the sandpile group of the Tonnetz), `voice-leading-tours.md` and
`bci-note-clocks.md` (when the web of shared notes fixes a chord).

## mo-92966: one-octave regions and one-pad swaps

**In music.**
- *A one-octave region* is a set of touching pads holding each note once: on an isomorphic
  keyboard, one hand-sized patch from which every note can be played, each in one place.
- *It is a periodicity block.* In tuning theory (A. D. Fokker, 1969) the notes of a tuning
  sit on a grid whose directions are intervals, small intervals called unison vectors (commas)
  are treated as "the same note", and a scale is a block of the grid holding each note once.
  Fokker's blocks are parallelograms; ours may have any connected shape.
- *A swap is a move by a comma.* Replacing one pad by another pad of the same note moves one
  note of the scale by a unison vector. Tuning theorists know the move (P. Erlich, 1999: one
  note moved by a syntonic comma turns the just major scale into a just minor one), and wished
  for blocks that stay connected (P. Hahn, 1999; M. Battaglia, 2012).
- *The theorem in these words:* every connected block can be turned into every other by
  moving one note at a time by a comma, staying connected all the way. For the keyboard: any
  one-octave hand shape can be reached from any other by moving one finger to the same note
  elsewhere.
- *On the Tonnetz* (thirds and fifths, 12 notes) there are 747 such shapes with square pads
  and 3487 with hexagonal pads, up to sliding; for the 24 triads, 1 402 584.
- *To try on the pads* (not yet heard): hold one region, move one pad to its other copy, and
  listen to how the same twelve notes regroup into different chords under the hand.

**Words used elsewhere for the same things.** Region: periodicity block (tuning), connected
fundamental domain or tree of representatives (group theory), Schreier transversal (free
groups), exact polyomino (tilings), transversal or epimorphic scale (xenharmonic community).
Swap: transposing a note by a unison vector (tuning), leaf exchange of a spanning tree (graph
theory), vertex exchange or token jump (reconfiguration).

**Fields of mathematics.** Graph theory (spanning trees, cut vertices, blocks, leaf
exchanges); group actions on graphs and covering graphs (Bass-Serre theory, voltage graphs);
lattices and tilings of the plane by translation (polyominoes); combinatorial
reconfiguration; enumeration (linear recurrences, the matrix-tree theorem); topological
crystallography (periodic nets and their quotient graphs).

**Where Hearsight could use it.** The figure of the regions (planned); a "comma move"
view linking the regions to scales in just intonation; note clocks of 24 notes, where the theorem
holds unchanged.

## Rhythmic tiling canons and Vuza's 72 (known results)

Lean: `KnownResultsPaperLib/Combinatorics/Additive/TilingCanons.lean`; sources: `notes/known/tiling-canons.md`.

**In music.**
- *A rhythmic tiling canon* is one rhythm played by several voices, each entering later, so that
  every pulse of a cycle is struck by exactly one voice: `A ⊕ B = ℤ/n` (Amiot 2016, ch. 3). The
  same sum in pitch stacks one chord on its transpositions to fill the
  octave once: the augmented triad on four half steps (`{0, 4, 8} ⊕ {0, 1, 2, 3}`).
- *A periodic set* of notes is one a transposition keeps: on 12 notes these are Messiaen's modes
  of limited transposition. A canon whose
  rhythm or entries are periodic is built from a smaller canon; *Vuza canons* are those with no
  period in either voice, the canons that are not repetitions of a shorter idea.
- *72 pulses* is the shortest cycle that has a Vuza canon: six beats of twelve, or twelve of six;
  the one checked in Lean has a rhythm of 6 onsets and 12 voices. Composers have used them
  (Amiot and Andreatta discuss pieces built on them).
- *On the Exquis*: `{0, 2, 4}` stacked on `{0, 1, 6, 7}` (`isTiling_twelve`) lights one octave
  once, three whole steps in each of four places a half step and a tritone apart.

- *Pulse cycles of `p^k · q` pulses have no Vuza canon* (`isGoodClock_prime_pow_mul_prime` in
  `KnownResultsPaperLib/Combinatorics/Additive/GoodClocks.lean`): on 12, 24, 48 or 96 pulses (`2^k · 3`), 18 or 54
  (`3^k · 2`), 20 or 40 (`2^k · 5`), every rhythmic canon has a voice that repeats at a shorter
  period, so it is a smaller canon played again. A composer looking for a canon that never
  repeats within the cycle must leave these cycle lengths; 36 (`2² 3²`) is good too but not covered by
  this proof, and 72 is the first pulse cycle where it can be found.
- *To try* (not yet heard): on 12 pulses, the rhythm `{0, 3}` with entries `{0, 1, 2, 6, 7, 8}`
  tiles; the entries repeat after 6 pulses (half the cycle), which is what the theorem promises:
  the canon is a 6-pulse canon (`{0, 3}` with `{0, 1, 2}`) played twice.
- *Building a canon that never repeats* (Jedrzejewski's recipe, `VuzaConstruction.lean`, stated):
  on 72 pulses, the rhythm `{0, 8, 16, 18, 26, 34}` (two groups of three onsets 8 pulses apart,
  the second group 18 pulses later) entered at `{0, 1, 4, 7, 13, 24, 28, 37, 43, 48, 49, 52}`
  covers every pulse once, and neither the rhythm nor the entries repeat within the cycle. *To
  try* (not yet heard): at a fast tempo, one onset per pulse, as 6 hits on a pad entering 12
  times.

**Mathematical domains.** Factorisations of finite abelian groups (Hajós, Rédei, de Bruijn,
Sands; for cyclic groups found again by Vuza); cyclotomic polynomials and the zeros of the discrete Fourier transform (Coven–Meyerowitz,
Amiot's Fourier view); spectral sets and Fuglede's conjecture (Łaba, Kolountzakis–Matolcsi);
exact cover search (the script).

## Hexachord theorem (known result, `KnownResults/`)

Sources are in `known/hexachord.md`.

**In music.**
- *Interval content* of a chord: how many times each interval occurs between two of its
  notes. On twelve notes, a chord of six notes and the six notes it leaves out always have the
  same interval content (M. Babbitt's observation, published 1955; proofs in print by R. H. Fox
  1964, E. Regener 1974, H. J. Wilcox 1983; in crystallography A. L. Patterson stated it in 1944;
  Lewin's 1959 paper is about the intervals between two chords, not this). Twelve-tone composers
  use it when a row is split into two halves: both halves have the same intervals available.
- *For any chord*, the notes left out have the intervals of the chord plus a constant (12 minus
  twice the size of the chord, for each interval). The nine notes left out by a major triad hold
  each interval six more times than the triad does (12 − 2 × 3 = 6).
- *Z-related pairs* (A. Forte's name; E. Amiot, *Music Through Fourier Space* (2016), ch. 2, p. 28,
  also credits H. Hanson, 1960) are chords with the same interval content that are not
  transpositions or inversions of each other: the theorem gives many of them among
  hexachords.
- *To try on the pads* (not yet heard): play a six-note chord, then the six other notes, as
  slow arpeggios, and listen for whether the two share the same colour of intervals although
  they share no note. A whole-tone scale and the other whole-tone scale are the plainest case.

- *In Fourier space* (`KnownResults/Analysis/Fourier/ZModHexachord.lean`):
  each Fourier coefficient of a chord says how strongly it leans towards one even division of
  the octave (coefficient 6: the whole-tone scales, 4: the diminished sevenths, 3: the augmented
  triads, 2: the tritones, 1 and 5: chromatic clusters and stacks of fifths; the first four as
  in Lewin 1959 p. 301, which pairs each with one of his properties). The notes left out have the opposite coefficients,
  so the same sizes: a hexachord and its complement lean equally towards every division.
  The sizes are exactly what the interval content remembers (Lewin's lemma), and nothing else:
  the order of the notes on the note clock (the phases) is what interval content forgets.
- *Lewin's question* (1959): from a reference chord `P` and the list of intervals from
  `P` to an unknown chord `Q`, can `Q` be found? Yes, unless `P` has a zero coefficient that `Q`
  does not share; Lewin names the five ways a 12-note `P` can fail (it meets the two whole-tone
  scales equally, or the three diminished sevenths, the four augmented triads, the six tritones
  in a balanced way, or is one of a short exceptional list). *To try* (not yet heard): hold a
  reference chord such as C E G and play another chord against it; the intervals heard between
  the two chords already pin the second chord down.
- *The interval vector* (`KnownResultsPaperLib/Combinatorics/Additive/IntervalVector.lean`): six counts,
  semitone to tritone. The six notes C D E F G A have `⟨1, 4, 3, 2, 5, 0⟩` (many fourths and
  fifths, no tritone), and so do the six notes left out, C♯ D♯ F♯ G♯ A♯ B. *To try* (not yet
  heard): play the two as slow arpeggios; both should sound open and fifth-heavy, with no
  tritone in either.

**Words used elsewhere for the same things.** Interval content: interval function (Lewin),
difference function or autocorrelation of the indicator (additive combinatorics, signal
processing), Patterson function (crystallography), convolution `1_A ⋆ 1_{-A}` (Mathlib).
Same interval content: homometric sets (crystallography), Z-relation (music theory).

**Fields of mathematics.** Additive combinatorics (convolutions of sets); Fourier analysis on
finite abelian groups (the discrete Fourier transform of a set, its magnitudes); crystallography
and phase retrieval (homometric sets: what the X-ray pattern cannot tell apart); group theory
(the statement holds for every finite group); measure theory for the continuous forms.

## Transposition and P, L, R: dual groups (known result, `KnownResults/`)

Sources are in `known/triad-groups.md`.

**In music.**
- Two ways to move a major or minor triad. *Transposing or inverting* (T, I) applies the same map
  to every note, the way a fugue subject is moved. The *neo-Riemannian moves* keep two notes and
  move one by a semitone or a tone: P (C major ↔ C minor), L (C major ↔ E minor), R (C major ↔
  A minor). On the Tonnetz, P, L, R flip a triangle over one of its edges; T slides the whole
  picture, I mirrors it.
- *They commute.* Playing a chain of P, L, R moves and then transposing gives the same chords as
  transposing the starting chord and playing the same chain from there. So a chain is a shape
  that can be taken to any key, and the word "R then L" means the same thing from every chord.
- *Each move is decided by one chord.* Any recipe that moves all 24 triads and agrees with
  transposition and inversion is one of the 24 P, L, R combinations, and is known once one sees
  where it sends C major; the other way round, any recipe that agrees with every P, L, R move is
  a transposition or an inversion. Alternating R and L from C major passes through all 24 triads
  before coming back (C, a, F, d, B♭, ...): the chain the source uses to count the group.
- *To try on the pads* (not yet heard): play C, then R, L, R, L (C, a, F, d, B♭); then start the
  same four moves from D (D, b, G, e, C) and listen for the same shape a tone higher. Then play
  the first chain inverted about C (I applied to every chord: C major goes to F minor) and listen
  for the mirrored shape: major and minor swap, and the moves stay P, L, R.

**Words used elsewhere for the same things.** Dual groups (Lewin), commutant or centralizer
in the symmetric group (algebra), left and right regular actions of a group on itself (Cayley);
Schritte and Wechsel (Hook's uniform triadic transformations: the P, L, R group's two halves);
contextual inversions (P, L, R as inversions whose axis depends on the chord).

**Fields of mathematics.** Group theory (dihedral groups, group actions, centralizers in
symmetric groups, the left and right regular representations); combinatorics on the torus (the
Tonnetz as a tiling and its dual graph, a Cayley graph of the dihedral group of order 24).

## Other note clocks, other chords, and Hook's moves (known results, `KnownResults/`)

Sources are in `known/triad-groups.md`, section "Generalisation".

**In music.**
- *Any note clock, any chord.* The duality of the section above is not about 12 notes or about
  major and minor triads. Pick a note clock (24 quarter tones, 19 or 31 notes) and one chord shape
  that is not its own mirror image. Its transpositions and inversions give twice as many chords as
  there are notes. Moves that act the same in every key (transposition, inversion) and moves that
  mirror a chord about two of its own notes (the analogues of P, L, R) still commute, and each
  family still decides the other.
- *When the P, L, R analogues reach every chord.* Mirroring about two notes moves the chord by its
  own intervals, so the three moves reach every chord exactly when the chord's intervals, combined,
  give a single step of the note clock. In 12 notes the major triad has a major third (4) and a
  fifth (7), and 4 − (7 − 4) = 1: P, L, R reach all 24 triads. In 24 quarter tones the
  major triad is 0, 8, 14: every interval is an even number of quarter tones, so P, L, R never
  leave the semitone grid, and the 48 quarter-tone major and minor triads split into two worlds of
  24 that these moves never join; a quarter-tone shift (a Schritt by one step) is needed to cross.
  A triad with a wider third, 0, 9, 14 (a third of 450 cents), has an odd interval, and its
  three moves reach all 48.
- *A chord that is its own mirror.* The 24-note neutral triad (0, 7, 14: two equal thirds of 350
  cents, halfway between minor and major) is its own inversion: there is no "minor" version
  to move to, so its family has 24 chords, not 48, and the two groups are not the ones above.
  (In 12 notes, the augmented triad plays this role.)
- *Hook's moves: the same move in every key.* A uniform triadic transformation says, once for all
  major triads and once for all minor triads, where the root goes and whether the mode flips:
  "up a fifth, same mode" is `⟨+, 7, 7⟩`, L is `⟨−, 4, 8⟩` (C major to E minor, C minor to A♭
  major). Exactly these moves commute with transposition: a progression of them transposes as a
  whole. There are 288 on 12 notes (2 × 12 × 12), 1152 on 24 notes (2 × 24 × 24; the same number as Hook's larger 12-note group, by coincidence). Those that also commute with
  inversion are the Riemannian ones, whose major and minor root motions are opposite (L: +4 and
  −4, written 8): the P, L, R group again.
- *To try on the pads* (not yet heard): on the 24-note layout, play the quarter-tone major triad on
  C, then R, L, R, L as in 12 notes; the chain stays on the semitone pads. Then move one step of a
  quarter tone (a Schritt by 1) and play the same chain: a parallel world a quarter tone away.

**Words used elsewhere for the same things.** Generalized contextual groups (Fiore, Satyendra),
uniform triadic transformations and their wreath-product group (Hook), Riemannian UTTs,
Schritte and Wechsel; equal temperaments (for note clocks other than 12); neutral triad.

**Fields of mathematics.** Group theory (dihedral groups `D_n`, wreath products `ℤ/n ≀ ℤ/2`,
centralizers), additive subgroups of `ℤ/n` (which intervals generate the note clock).

## Voice-leading geometry: the k rotations, and even chords move least (known results, `KnownResults/`)

Lean: `KnownResults/Combinatorics/VoiceLeading/`; sources and tables: `known/voice-leading.md`;
computations: `scripts/voice_leading.py`.

**In music.**
- *A voice leading* joins two chords of the same size voice by voice: each note of the first
  chord goes to one note of the second. Its *size* (L1, the taxicab size) is the number of half
  steps all the voices move, added up; each voice takes the shorter way round the note clock.
  Two voices *cross* when the lower one ends above the higher one.
- *To connect two chords smoothly, try only the rotations.* List both chords upward from any
  note; the voice leadings without crossings send the first note to the first, second to second
  and so on, or the same shifted by one place round the chord: three ways for triads, four for
  seventh chords, instead of 6 or 24 pairings. A smallest voice leading is always among them
  (D. Tymoczko; proved here on the line of pitches, checked by the kernel for every pair of
  triads, computed for up to five notes on 12 and triads on 24). C major to A minor: C→C, E→E,
  G→A (one whole step in all).
- *Even chords move least to their own transpositions.* Moving a chord of `k` notes up by `x`
  half steps costs at least the distance of `k · x` from the nearest octave, whatever the voices
  do (proved here for every note clock); the most even chords (augmented triad, diminished
  seventh, pentatonic and diatonic scales) pay exactly that. Right behind come the nearly even
  chords: major and minor triads, dominant and half-diminished sevenths. This is why sequences
  of these chords can move by small steps.
- *Nearest to a dominant seventh* (C7 = C E G B♭, one voice a half step): C minor seventh, C7♭5,
  C6, C major seventh, C7♯5, C7sus4, the diminished seventh on C♯ (the root raised), and
  E G B♭ B; 29 more chords at two half steps.
- *On 24 notes (quarter tones)*, the chords that play the triads' role (nearly even, next to the
  augmented triad) are those with gaps of 7, 8 and 9 quarter tones (350, 400, 450 cents), such
  as 0, 7, 15 (R. Cohn's "parsimonious trichord" for 24 notes, J. Music Theory 41 (1997), Fig. 9c
  p. 18); the usual major and minor triads come after them, and the neutral triad (0, 7, 14) in
  between.
- *To try on the pads* (not yet heard): play C E G, then each of its three rotations into A
  minor (C→A E→C G→E; C→C E→E G→A; C→E E→A G→C) and listen for the one where the hand barely
  moves. Then from C7, play each of the eight chords one half step away and back.

**Words used elsewhere for the same things.** Voice leading: matching or assignment; L1 size:
taxicab or earth mover's distance, smoothness (Tymoczko), parsimony when counting moved voices;
crossing-free voice leading: scalar or interscalar transposition (Tymoczko), cyclically
monotone matching (optimal transport); maximally even: Clough and Douthett.

**Fields of mathematics.** The assignment problem and Monge arrays (combinatorial
optimisation), optimal transport on the line and the circle, majorization (Tymoczko's
"reasonable" sizes), orbifolds `Tⁿ/Sₙ` (the chord spaces of Tymoczko and of Callender, Quinn
and Tymoczko), additive combinatorics on `ℤ/n`.

## Scale steps: why falling thirds are smooth, and which way the voices go (known result, `KnownResults/`)

Lean: `KnownResults/Combinatorics/VoiceLeading/EvenTransposition.lean`; sources:
`known/voice-leading.md`.

**In music.**
- *Count in scale steps.* Inside a key, the chords of the scale are the triad (steps 0, 2, 4)
  and the seventh chord (steps 0, 2, 4, 6) moved along the 7 steps of the scale: a progression
  from I to vi moves the triad down 2 steps, I to IV down 4 (a falling fifth), I to ii up 1.
- *One number tells the voice leading.* For a chord of `k` notes spread evenly on a scale of
  `c` steps, moving it by `x` steps costs, at the least, the distance of `k · x` from the nearest
  multiple of `c`, and the voices can all move the way `k · x` leans. On 7 steps:

  | Move of the root | Triads (`3x`) | Seventh chords (`4x`) |
  |---|---|---|
  | falling third (I → vi) | 1: one voice up a step (G → A) | −1: one voice down (B → A) |
  | falling fifth (I → IV) | 2: two voices up | −2: two voices down |
  | rising step (I → ii) | 3: three voices up | −3: three voices down |
  | rising third, rising fifth, falling step | −1, −2, −3: voices down | 1, 2, 3: voices up |

- *This is the circle of thirds of functional harmony.* The moves called strong (falling
  third, falling fifth, rising step; Tymoczko 2011, p. 227, after Rameau, Schoenberg and
  Meeùs) are exactly those that move
  triads' voices up and seventh chords' voices down, by the fewest steps; Tymoczko builds his
  grammar of elementary tonal harmony on the chain of falling thirds I, vi, IV, ii, vii°, V
  (*A Geometry of Music*, 2011, pp. 226–235). It explains why a strong seventh-chord
  progression (as in a cycle of ii7 V7 Imaj7) lets every voice fall a step at a time, while
  the same triads want rising inner voices.
- *Other scales.* The same count works on the pentatonic scale (5 steps: a triad of steps
  0, 2, 3 or a pair of notes) and on the octatonic scale (8 steps: four notes 0, 2, 4, 6 are
  the diminished seventh, which moves by 2 steps at no cost).
- *To try on the pads* (not yet heard): play I vi IV ii V I in triads keeping each voice
  where it is unless the table says it moves, then the same in seventh chords, and listen to
  the inner voices rise in the first and fall in the second.

**Words used elsewhere for the same things.** Scalar transposition (Tymoczko); dominant and
subdominant progressions (Meeùs), prograde and retrograde (Quinn and Mavromatis); strong and
weak root progressions (Schoenberg).

**Fields of mathematics.** Maximally even sets (Clough and Douthett), Beatty sequences and
the J-function, the distance to the nearest integer in `ℤ/c`.

## Flips and the folded Tonnetz (ours, `MusicConjectures/`)

Lean: `MusicConjectures/Chords/FlipDistance.lean`; note: `problems/flip-distance.md`.

**In music.**
- *Two flips make one step of the root.* P, L and R each keep two notes of a triad and change
  its kind; two flips in a row bring the kind back and move the root by an interval of the
  triad: L then P takes C major to E major (a major third), R then L takes C major to F major (a
  fifth down), P then R takes C major to E♭ major (a minor third up).
- *So distances between triads are twice distances between notes.* On the Tonnetz folded onto
  the twelve notes (minor thirds, major thirds and fifths joined), every note is at most two
  steps from every other, so any major triad reaches any other in at most four flips, and any
  triad reaches any other in at most five. The far ones: from C major, B♭ minor; from C major to
  D major or B♭ major, four flips.
- *The same count holds on every note clock and for every chord shape without symmetry*: on 24
  quarter tones, the triad 0, 9, 14 (a 450-cent third under a perfect fifth) needs up to 9 flips;
  the 24-note major triad 0, 8, 14 never reaches the chords on odd roots.
- *To try on the pads* (not yet heard): on the Tonnetz layout, walk a root along the pads
  (a third, a third, a fifth) and play the two flips that each step asks for; the hand shape
  turns over and back at every step.

**Words used elsewhere for the same things.** Flips: contextual inversions, Wechsel (Hook),
parsimonious moves; the folded Tonnetz: the Tonnetz on a torus; the flip graph: the "chicken
wire" dual of the Tonnetz (Douthett and Steinbach).

**Fields of mathematics.** Dihedral groups generated by reflections and their word length,
Cayley graphs of `ℤ/n`, the triangular lattice modulo a sublattice.

## Unresolved dominants are a debt: harmony is not finite-state (ours, `MusicConjectures/`)

Lean: `MusicConjectures/Grammar/HarmonySyntax.lean`; note: `problems/harmony-syntax.md`.

**In music.**
- *Every chord leans on a later one.* In a generative grammar of harmony each chord is either a
  repetition of a later chord or prepares it (its dominant, a fifth above). In the rising chain
  C G D A E each chord waits for a later chord a fifth below it; only the closing falling chain
  A D G C pays those debts back.
- *The debt must be counted.* After a chain of rising fifths that has gone round the circle
  `k` times, the sequence can only close after a falling chain at least as long. A Markov table
  of any order, or any finite automaton, forgets how many turns were made, so it cannot accept
  exactly these sequences: this is proved for prolongation and applied dominants on any note
  clock.
- *With the plagal rule* (`IV/X X`), each chord of a rising chain of fifths is the subdominant
  of the next and is settled by it at once, so rising fifths stop counting; rising whole tones (C D E F♯ G♯ B♭, each a dominant of a chord never
  reached) still do, for every rule set tried (computed).
- *To try on the pads* (not yet heard): play C G D A E, then try to close in fewer chords than
  the falling fifths A D G C; then play the whole-tone chain and listen for how far away home is.

**Words used elsewhere for the same things.** Dependency, head, left branching (Rohrmeier);
the Chomsky hierarchy; regular language: finite-state, Markov of finite order; non-regular:
needs a counter or a stack.

**Fields of mathematics.** Formal languages (Myhill–Nerode), context-free grammars and their
parsers, potentials on trees.

## Tours that share out a keyboard (known results, `KnownResultsPaperLib/`)

Lean: `KnownResultsPaperLib/Combinatorics/Graph/FourNeighbours.lean` and `SixNeighbours.lean`; note:
`problems/alspach-hamilton-decomposition-abelian-cayley.md`.

**In music.**
- *A tour* is a row that plays every note once and returns to its first note, moving only by chosen
  steps: on the Tonnetz, by a minor third, a major third or a fifth, up or down.
- *Sharing out the keyboard.* On hexagonal pads each note touches six others. Three tours can
  share out these moves: every interval between two touching notes is played in exactly one of
  the three rows, once. With thirds only, two tours do it.
- *It does not depend on 12.* The same holds on every note clock for steps `a`, `b` and `a + b` as soon
  as one of the three goes through all the notes by itself, as the fifth does on 12 notes: always on 19
  or 31 notes, and with steps 3, 4 and 7 on 24.
- *Where the fifths go.* When the fifth goes all round, one of the three rows can be the circle of
  fifths, and the two others share out the thirds: that is how the proof goes.
- *To try on the pads* (not yet heard): on 12 notes, the circle of fifths, then
  0 3 6 10 1 9 5 2 11 7 4 8, then 0 4 1 5 8 11 3 7 10 2 6 9 (0 is C); each move between neighbouring
  pads comes once in the three.

**Words used elsewhere for the same things.** Tour: Hamiltonian cycle. Sharing out: Hamilton
decomposition. Note graph with fixed steps: circulant graph, or Cayley graph of a cyclic group.

**Fields of mathematics.** Graph decompositions; Cayley graphs of commutative groups; two-colourings
changed by local switches.
