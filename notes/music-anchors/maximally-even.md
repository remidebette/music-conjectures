# Music anchors: maximally even sets and well-formed scales

Same layout as the index, `notes/music-anchors/README.md`. Sources are in
`notes/known/maximally-even.md`. Nothing here names a recording. Scales below were computed
from the J-function `⌊c i / d⌋` (`python3 -c` one-liner), not heard.

**In music.**
- *Maximally even*: spread `d` notes round a note clock of `c` notes as evenly as whole steps allow. Every
  interval "two scale steps up" then comes in one size or two neighbouring sizes. On 12 notes:
  7 gives the major scale and its modes (steps 1 2 2 1 2 2 2 from the J-function), 5 the
  pentatonic (2 2 3 2 3), 6 the whole-tone scale, 8 the octatonic (1 2 1 2 …), 4 the diminished
  seventh, 3 the augmented triad.
- *Only one per size, up to transposition* (`exists_transpose`): there is no second "most even
  7-note scale" on 12 notes; the modes are the same scale started elsewhere.
- *Myhill's property* (two sizes for every interval) exactly when `c` and `d` share no factor:
  the diatonic (thirds major or minor, fifths perfect or diminished) and the pentatonic have it;
  the whole-tone scale (6 of 12) has one size for everything, the octatonic (8 of 12) mixes
  one-size and two-size intervals.
- *A stack of one interval*: when `c` and `d` are coprime, the scale is a stack of `d` copies of
  one interval, and that interval always spans the same number of scale steps: the fifth
  (7 semitones, always 4 scale steps) for the diatonic, the fourth or fifth for the pentatonic.
  This is Carey and Clampitt's well-formedness on a note clock.
- *On 24 notes (quarter tones)*: 7 notes give steps 3 3 4 3 4 3 4 quarter tones (three-quarter
  tones and whole tones), and the generating interval is 7 quarter tones, a neutral third
  (`7 · 7 = 49 ≡ 1` mod 24). 5 notes give steps 4 5 5 5 5.
- *Rhythms*: the same sets, with the note clock read as a pulse cycle (a bar of `c` pulses) and `d` onsets, are the
  Euclidean rhythms (Demaine et al.; Toussaint): 3 onsets in 8 pulses give 0 2 5 (steps 2 3 3,
  a rotation of the 3 3 2 pattern), 5 in 16 give steps 3 3 3 3 4.
- *To try on the pads* (not yet heard): play the 7-of-24 scale above on a quarter-tone layout,
  then stack neutral thirds from its lowest note and check that the stack lands on the same
  seven notes.

**Added** (pull request 15; computed, not heard).
- *Every mode is a rotation of one word* (`modeSteps_isRotated_lowerChristoffel` in
  `KnownResultsPaperLib/Combinatorics/MaximallyEven/ChristoffelScales.lean`): read the diatonic from each of its seven notes and
  the step pattern is always a rotation of H W W H W W W, the Christoffel word with two small and
  five large letters. The seven rotations are the seven church modes: from B Locrian
  (H W W H W W W), C Ionian (W W H W W W H, `ionian_steps`), D Dorian (W H W W W H W), E Phrygian
  (H W W W H W W), F Lydian (W W W H W W H), G Mixolydian (W W H W W H W), A Aeolian
  (W H W W H W W, `aeolian_steps`); Domínguez, Clampitt and Noll (2009, p. 483) give the same
  table of the seven modes as rotations of one Christoffel word. The same holds for every
  maximally even scale on every note clock:
  the pentatonic's five modes are the rotations of 2 2 3 2 3.
- *How many of each interval* (Thm 1.11, `card_span_eq_add_one`): write `c k = d q + r`; `r` of
  the `d` intervals spanning `k` steps are the larger size. Diatonic thirds (`k = 2`, `24 = 7·3 + 3`):
  three major, four minor; fifths (`k = 4`, `48 = 7·6 + 6`): six perfect, one diminished;
  seconds: five whole steps, two half steps. Pentatonic steps (`12 = 5·2 + 2`): two minor thirds,
  three whole steps.
- *How many maximally even scales per size on 12 notes* (Thm 1.9, `exists_transpose_lt`,
  `eq_of_transpose`): `12 / gcd(12, d)`. Sizes 1, 5, 7, 11: 12 each (the 12 major scales, the 12
  pentatonics); 2 and 10: 6 (tritones); 3 and 9: 4 (augmented triads); 4 and 8: 3 (diminished
  sevenths, octatonics); 6: 2 (whole-tone scales); 12: 1. A transposition by `12 / gcd` maps
  the scale onto itself: the octatonic comes back after 3 semitones, the whole-tone after 2.
- *To try on the pads* (not yet heard): play one diatonic set from each of its seven notes and
  listen for where the two half steps fall; then play the three octatonic scales and hear that
  a fourth transposition (up a minor third) gives the first one back.

**Words used elsewhere for the same things.** Maximally even set: balanced or Sturmian circular
word, Christoffel word (combinatorics on words), Beatty or mechanical sequence (number theory),
Euclidean rhythm, Bjorklund pattern (rhythm; timing of neutron accelerators), most even
distribution (scheduling, "just-in-time sequencing"). Spectrum: the set of sizes of a generic
interval (Clough's diatonic set theory). Generated scale: moment of symmetry (xenharmonic
community, E. Wilson), well-formed scale. Three gap theorem: Steinhaus problem,
three distance theorem.

**Fields of mathematics.** Combinatorics on words (Christoffel, Sturmian, balanced words);
elementary number theory (floor functions, Bézout, continued fractions); dynamics of circle
rotations (three gaps); discrete geometry (sums of distances on a circle); finite cyclic groups
(transposition, generators).
