# Music anchors: when the web of shared notes fixes a chord (BCI note clocks)

Same layout as the index, `notes/music-anchors/README.md`. Sources are in
`notes/problems/bci-note-clocks.md`. Nothing here names a recording. The chords below were
computed (`scripts/bci_note_clocks.js`), not heard.

**In music.**
- *The web of a chord*: play a chord in all its transpositions and note which transpositions share
  which notes. On 12 notes the C major triad shares one note with the major triads on E♭, E, F,
  G, A♭ and A, and none with the other five. The web records all of this at once, note by note:
  which transpositions hold each note.
- *What keeps the web*: transposing the chord, inverting it (major ↔ minor for triads), and on
  12 notes multiplying by 5 or 7, which turns the chromatic order into the circle of fifths
  (C–C♯–D into C–G–D). The theorem-like statement: on 12 notes nothing else does (proved in
  Lean, `isBCI_twelve`). Two chords with the same web are the same chord read through transposition,
  inversion or the circle of fifths.
- *The web sees more than the interval content.* Chords with the same interval content (Forte's
  Z-relation, A. Forte, 1973) have the same number of common notes with each transposition. The hexachords `{0, 1, 2, 4, 5, 6}` and `{0, 1, 2, 3, 4, 8}` (C C♯ D E F F♯ and
  C C♯ D D♯ E G♯) are such a pair and are not images of each other, so on 12 notes their webs
  differ: three transpositions at a time share notes in different ways.
- *Where it fails.* On 24 notes (quarter tones) the chords `{0, 1, 2, 13}` and `{0, 5, 7, 12}`
  have the same web; on 18 notes (third tones) `{0, 1, 4, 6, 12}` and `{0, 4, 6, 7, 12}`. Both
  18-note chords hold the "augmented triad" `{0, 6, 12}` of that note clock; the second moves one
  of the two other notes by a third of the octave. On every multiple of 8 notes, four-note chords
  that differ by moving one note half an octave can share a web (Koike and Kovács).
- *To try on the pads* (not yet heard): on a 24-note layout, for each of the 23 other
  transpositions of `{0, 1, 2, 13}`, count the notes it shares with the chord; do the same for
  `{0, 5, 7, 12}`. The two lists hold the same numbers in another order, and the two chords sound
  different.

**Words used elsewhere for the same things.** Web: cyclic Haar graph, bi-Cayley graph, the
bipartite graph of a 0–1 circulant matrix, the nerve of the orbit cover (Mazzola; Flieder).
Images of a chord: affine images, the "M-relation" with transposition and inversion on 12 notes
(set theory of chords). BCI: bi-Cayley isomorphism property; its cousin for Cayley graphs is
Ádám's conjecture and the CI property.

**Fields of mathematics.** Algebraic graph theory (isomorphisms of Cayley and Haar graphs,
circulant matrices); permutation groups and Schur rings over cyclic groups (Muzychuk's proof
for Cayley graphs); finite group theory.

**Where Hearsight could use it.** A figure of the web of a chord's transpositions, with the
statement that on 12 notes it identifies the chord; on 24 notes the pairs above as a warning.
