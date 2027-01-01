# Learning Flieder's scales, chords and harmonic practices

Start here to learn the ideas of two papers by D. Flieder, with a tutor (a person or a program) or
alone:

- **S**: *A theory of scales and orbit covers*, [arXiv:2604.02373](https://arxiv.org/abs/2604.02373)
- **P**: *Mathematical principles of a generalized tonal practice*, [arXiv:2609.22975](https://arxiv.org/abs/2609.22975)

The summaries are our own words. [`../problems/orbit-covers.md`](../problems/orbit-covers.md) says what is proved, and which
printed statements needed a repair. It is a reference, not an introduction. To learn the
mathematics on its own (group actions, nerves, categories, grammars), take [`flieder-mathematics.md`](flieder-mathematics.md).

## For the tutor

- Take the steps in order. Each has an idea, something to play, where to read, the Lean file, and
  a question with its answer. Move on when the question is answered without help.
- Play first, name second. Use a piano, a guitar or hexagonal pads.
- The docstring at the top of each Lean file says in plain words what it proves. Read it before the
  proofs, and never ask the learner to read a proof.
- Where a step says **Repair**, the paper as printed does not hold. Teach the repaired statement, and
  show the counterexample: it is often the best exercise.
- What something sounds like is for the learner to say. Nothing here claims it.
- Do not give the answer with the question.

Lean paths are from `MusicConjectures/`. Degrees are counted from 0 in the mathematics, so degree 0 is
the first note of the scale.

## Step 1. A scale as a note clock, a chord as a shape

**Idea.** Number the seven degrees of a scale 0 to 6 and wrap round at the octave. A chord is a set of
degrees: `{0, 2, 4}` is root, third, fifth. Moving the shape along the seven degrees gives seven chords,
its *orbit cover*. In C major these are C, Dm, Em, F, G, Am and B°. The shape never changes, the
semitones do.

**Play.** The seven triads of C major, then the same seven shapes in C minor.

**Read.** S Def. 3.1. Lean: `Chords/OrbitCover.lean`.

**Question.** Which seven chords does `{0, 3}` give in C major, and which one sounds unlike the rest?
*Answer: the seven fourths; F–B is the augmented one.*

## Step 2. Five shapes of three notes, but only two kinds

**Idea.** Up to moving, seven degrees have five shapes of three notes: `{0,1,2}`, `{0,1,3}`, `{0,1,4}`,
`{0,1,5}`, `{0,2,4}`. Now also allow multiplying every degree by the same number. Only two kinds are
left. Thirds `{0,2,4}`, stacked fifths `{0,1,4}` and neighbours `{0,1,2}` are one kind; `{0,1,3}` and
`{0,1,5}` are the other.

**Play.** C–E–G, then C–G–D, then C–D–E: multiply the degrees by 2, then by 2 again.

**Read.** S Thm 3.1 (p. 10), Thm 4.1 (p. 14). Lean: `card_chordTypes_seven` in
`Chords/ChordTypeNecklace.lean`, `card_affineClasses_seven` in `Chords/OrbitCover.lean`.

**Question.** Multiply `{0, 2, 4}` by 3. Which shape do you get?
*Answer: `{0, 6, 5}`, three neighbours.*

## Step 3. Who shares notes with whom

**Idea.** Draw a dot for each chord of a cover and join two chords that share a note; fill in three that
share one. This is the *nerve*. For triads in thirds, roots a third apart share two notes, a fifth apart
one, a step apart none. All shapes of one kind have the same nerve, so a progression carried from thirds
to stacked fifths keeps the number of notes held at each change. In the other kind, any two chords
share exactly one note.

**Play.** C, Am, F, Dm, B°, G, Em, C: two notes held at every change.

**Read.** S §4 (pp. 11–14). Lean: `faceCount_tertian`, `faceCount_cluster`, `AffineEquiv.nerveIso` in
`Chords/OrbitCover.lean`; `Chords/NerveBetti.lean` counts the loops of the two nerves.

**Repair.** Having the same nerve does not always mean being of the same kind. It does for three notes
(`Chords/TriadThird.lean`). For four notes it fails exactly when 8 divides the number of degrees
(`Chords/TetradNerve.lean`).

**Question.** How many pairs of the seven triads in thirds share at least one note, and how many pairs of
chords of shape `{0, 1, 3}`? *Answer: 14, and all 21.*

## Step 4. Chords that settle the key

**Idea.** A set of chords is *cadential* when only one key holds them all. In C major the smallest such
sets are B° alone, or one of F and Dm together with one of G and Em.

**Why.** Put the keys in a row of fifths: B♭, F, C, G, D. A key is seven fifths in a row (F C G D A E B for C), so
each chord leaves a short run of neighbouring keys open. F and Dm leave B♭, F, C; C and Am leave F, C, G; G and
Em leave C, G, D; B° leaves C alone. C is settled when one chord closes each side. The argument never uses the
number of notes, so it holds in every tuning whose semitone is smaller than its tone.

**Careful.** The chords settle the seven notes, not the home. G, F and Dm leave only the notes of C major, and a
piece that rests on G with those chords is in G Mixolydian. The home comes from where the music starts and rests,
from the bass, and from how long each chord lasts. Play G F Dm G, then G F Dm C, and say which one sounds finished.

**Play.** C, Am, Em: say which keys it could be in. Add F and say again.

**Read.** P Def. 5.3 (p. 51), Example 5.3 (pp. 52–53); the notion is Mazzola's. Lean:
`Harmony/CadentialSets.lean`, `Harmony/CadentialFifths.lean` for the reason, then `Harmony/SettlingKeys.lean`
for major and harmonic minor together.

**Question.** Do F and G settle C major? And if harmonic minor keys are allowed too?
*Answer: yes; and still yes, since C harmonic minor has F minor.*

**Question.** You hear Am and C, again and again. Which keys stay open, and which single triad would settle it on G?
*Answer: F, C and G; D major, the only one of the three keys' triads that G alone has, besides B minor and F♯°.*

## Step 5. Altering notes, changing mode

**Idea.** Raising or lowering one note of a scale gives a new scale or a chord borrowed from another key:
F raised in C major turns Dm into D, a chord of G major.

**Play.** C, Dm, G, C; then C, D, G, C.

**Read.** P Def. 3.1 (p. 15), Example 5.4 (p. 56). Lean: `Harmony/AlteredScales.lean`,
`Harmony/AlteredChords.lean`, `Harmony/ModeMorphism.lean`.

**Repair.** Three sharps in a row can bring C major back to the same notes with every degree moved by
one, so the degrees have to be remembered, not only the notes (`sharp_three_cMajor`).

**Order.** Lowering notes one at a time reaches every scale that is nowhere higher, and nothing else
(`Harmony/DeformationOrder.lean`). Start from F Lydian and lower B, then E, A, D, G, C: you pass
through the seven modes on F in order.

**Question.** Which single note do you alter in C major to make the chord on the third degree major, and
in which key is that chord the fifth degree? *Answer: G raised; A minor (harmonic), or A major.*

## Step 6. Functions and a grammar: a harmonic practice

**Idea.** Give chords a function (tonic, subdominant, dominant) and rules that say how a phrase unfolds.
A *harmonic practice* is the scale, the chord shape, the functions and the rules together. Nothing in it
asks for a major scale or for thirds.

**Play.** A, D, G, C, all major: a chain of secondary dominants that the rules allow in C major.

**Read.** P §6 (pp. 69–106). Lean: `Harmony/HarmonicPractice.lean`, `Harmony/AlteredPractice.lean`
(`secondary_dominant_allowed`), `Grammar/FunctionalExpansion.lean`.

**Repair.** As printed, no chord belongs to two keys, so there is no pivot chord (`sigma_pivot`); compare
chords as sets of notes instead.

**Question.** A new key is recognised by its tonic chord. For which triad does this leave three possible
keys? *Answer: the augmented triad.*

## Step 7. Carrying a piece into another practice

**Idea.** A map between two practices that respects functions and rules sends every allowed progression to
an allowed progression. That is a way to compose: write in the practice you know, then carry it over.

**Play.** A progression you know in thirds, then the same one carried to stacked fifths, as in step 2.

**Read.** P §6.5.4 (pp. 99–106). Lean: `Harmony/PracticeMorphism.lean`, `Harmony/PracticeModulation.lean`,
`Harmony/SystemMorphism.lean`.

**Repair.** Secondary chords and modulations carry over only if tonic chords go to tonic chords
(`secondary_not_carried`, `KeyedPractice.Morphism.generates`).

**Question.** Carry the degrees 0, 4, 5, 3 (C, G, Am, F) by multiplying by 2. Where do the roots go?
*Answer: to 0, 1, 3, 6.*

## Step 8. Quarter tones

**Idea.** Halfway between C major and C minor lies a scale with its third, sixth and seventh a quarter tone
low. All the steps above still work on it.

**Play.** Needs an instrument with quarter tones: the triad with a third halfway between major and minor.

**Read.** P Def. 3.1 (p. 15). Lean: `Microtonal/NeutralDeformation.lean`, `Microtonal/HalfTonnetz.lean`,
`Microtonal/HalfTonnetzGeneral.lean`.

**See.** Draw the Tonnetz with steps half as long: 4, 3 and 7 quarter tones. Each major or minor triad is
then a large triangle cut in four, and the neutral triad is the side that C major and C minor share, with
the note in its middle. Play a pattern there, then double every interval: you hear it in the usual
Tonnetz.

**Question.** On 24 notes, how many steps is this neutral third, and what is it half of?
*Answer: 7, half of the fifth (14).*

**Question.** On 31 notes the fifth has 18 steps and the major third 10. Do you need more notes to halve
them? *Answer: no, 9 and 5. With an odd number of notes every interval has its half already: 9 is a
neutral third.*

## Step 9. Chords whose notes are all alike

**Idea.** Join every transposition of a chord to the notes it contains. In some chords no note plays a
special part in this network: a symmetry carries any note to any other. The reason is nearly always a
map "multiply by `r`, then transpose" that keeps the chord. This step goes beyond the two papers.

**Play.** C E♭ E G (both thirds at once), then C D E♭ F, then C D♭ F♯ G, then the diminished seventh
C E♭ F♯ A. Compare with C E G B, where the notes are not alike.

**Read.** [`../problems/symmetric-chords.md`](../problems/symmetric-chords.md). Lean:
`Paths/SymmetricTetrads.lean` (`isArcTransitive_tetrad_iff`, `isArcTransitive_twelve_iff`).

**Try.** Number C as 0. Multiply the notes of C E♭ E G by 5, add 4, and keep the remainder by 12: you
find the same four notes, with C and E exchanged, and E♭ and G exchanged.

**Question.** Which map keeps C E♭ E G and exchanges C with G? *Answer: the mirror `x ↦ 7 − x`, which
also exchanges E♭ and E.*

## After that

[`../problems/orbit-covers.md`](../problems/orbit-covers.md) has every statement with its Lean name. [`../problems/symmetric-chords.md`](../problems/symmetric-chords.md) has an open
question that grew out of step 3 and is settled for chords of three and four notes.
