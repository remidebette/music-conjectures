# Music anchors: voice-leading tours

To be folded into `notes/music-anchors.md` (started on the branch of mo-92966) once that branch
is merged; same layout. Sources, with what was read of each, are in
`notes/problems/voice-leading-tours.md`. Nothing here names a recording.

**In music.**
- *A move* is the smallest voice leading: one voice moves a half step, the others hold. Chords
  joined by such moves form the graphs music theory draws as "parsimonious" or voice-leading
  graphs (J. Douthett, P. Steinbach, J. Music Theory 42 (1998); D. Tymoczko, *A Geometry of
  Music*, 2011: both recalled, not reread for this point).
- *A tour* plays every chord of k notes once by such moves. On 12 notes it exists for 3-, 5-,
  7- and 9-note chords and closes into a loop; for 2-, 4-, 6-, 8- and 10-note chords it cannot
  exist (T. C. Enns, Discrete Math. 122 (1993), Thm 1 p. 154 and Thm 2 p. 164, read by the bibliography search; the parity reason is short, below).
- *The parity reason, to say aloud:* colour a chord by whether the sum of its notes (C = 0 …
  B = 11) is even or odd. Every half step flips the colour, so a tour alternates colours, and
  it needs as many chords of each colour (give or take one). With four notes there are 255 of
  one colour and 240 of the other: no tour of the seventh-chord family, whatever the order.
- *Voices in turn* (our variant, open): the low, middle and high voice must move one after the
  other, like bells in change ringing or a hocket. Up to 9 notes it never works (computed).
- *To try on the pads* (not yet heard): play the first ten chords of a closed tour of the
  three-note chords (`python scripts/voice_tours.py show`), slowly, holding the common notes;
  listen for which voice moves and whether the clusters (three neighbouring notes) stand out.

**Words used elsewhere for the same things.** Tour: Hamiltonian path; closed tour: Hamiltonian
cycle; the graph: k-token graph or symmetric power of the cycle (graph theory), subset graph
with circular adjacency (Enns), the chords as tokens sliding on a cycle (reconfiguration); the
straight version: adjacent-interchange or homogeneous Gray code for combinations (combinatorial
generation); voices in turn: no standard name found.

**Mathematical domains.** Combinatorial Gray codes (Mütze's survey), token graphs, bipartite
parity arguments and q-binomials at q = −1, reconfiguration of tokens.
