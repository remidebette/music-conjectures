# Music anchors: arxiv-2610.05068, paths through all chords and backbites

Same layout as the index, `notes/music-anchors/README.md`. The sources are in
`notes/problems/arxiv-2610.05068.md`. Nothing here names a recording.

**In music.**
- *A path through all chords.* On the 24 major and minor triads, a Hamiltonian path is a
  progression that plays every triad once, each step a P, L or R (two notes kept, one moved by
  a step or a half step). There are 5 640 of them, 1 488 of which close into a loop (proved in
  Lean here); the loops are the 62 Hamiltonian cycles of the "chicken-wire torus" (proved in
  Lean here too; the torus: J. Douthett and P. Steinbach, J. Music Theory 42 (1998),
  pp. 246-249; the same 62, found by computer and sorted into eight classes: G. Albini and
  S. Antonini, MCM 2009, CCIS 38, pp. 5-7).
- *The one everybody knows* alternates L and R and goes round all 24 triads, by fifths with the
  relative chords in between (R. Cohn, J. Music Theory 41 (1997), p. 36; he shows a long
  stretch of it in a nineteenth-century symphony; called Hamiltonian by Douthett and Steinbach,
  p. 249).
- *A path through all notes.* On the 12 notes, a Hamiltonian path is a twelve-tone row whose
  successive notes are a third apart (square pads: 4 128 rows, proved) or a third, a fourth or
  a fifth apart (hexagonal pads: 311 592 computed, connectivity proved in `BackbiteHex`).
- *A backbite is a retrograde of the ending.* Keep the beginning of the progression; when the
  last chord is one move from an earlier chord, jump there and play what followed backwards.
  It is the serial composer's retrograde, applied to the tail only, and allowed only where the
  voice leading stays a single P, L or R.
- *The result in these words:* on the 24 triads, and on the 12 notes by thirds, every such
  progression (or row) can be turned into every other by retrogrades of endings (proved), and
  on the 12 notes on hexagonal pads too (proved). The same holds on every note and triad graph
  computed, note clocks of 24 notes included.
- *It is not a law of symmetric graphs:* on a long thin ring of 120 points a path can be stuck
  (proved in Lean here, `not_vertexTransitiveConjecture`, on a graph of P. Wu and Q. Peng). What keeps our chord graphs free is open.
- *To try on the pads* (not yet heard): play a path through the 24 triads; at the last chord,
  find an earlier chord one move away, jump to it and replay the ending backwards. Listen for
  whether the new ending sounds like the old one reversed or like a new phrase.

**Words used elsewhere for the same things.** Backbite: backbite move, an end attack made
inside one chain (Monte Carlo for dense polymers, M. L. Mansfield, J. Chem. Phys. 77 (1982),
p. 1555), Pósa rotation (graph theory, L. Pósa, "Hamiltonian circuits in random graphs", Discrete Math. 14 (1976) 359-364, p. 360,
there called an allowable transformation). Hamiltonian path: compact polymer, self-avoiding walk filling the
lattice (physics), snake (puzzles), row or complete chain of chords (music theory). All paths
linked: the move is ergodic or irreducible (physics, Markov chains), the reconfiguration graph
is connected (A. Kazazi, arXiv:2610.05068). Triad graph: dual of the Tonnetz, chicken-wire
torus, cubic Cayley graph of a dihedral group.

**Fields of mathematics.** Hamiltonian paths and cycles (Dirac and Ore conditions, rotation
and extension); Cayley and vertex-transitive graphs (Lovász's question on Hamiltonian paths,
dihedral groups); combinatorial reconfiguration; Markov chains on paths (ergodicity of Monte
Carlo moves, lattice polymers); proofs by checked certificates.

**Lean efforts on it** (none checked by us; details in the problem's note).
Kazazi's degree conjecture: a claimed complete proof in Lean (Estereg/math-results) and an
asymptotic form with exhaustive data to 12 vertices (E. Çam). Stuck rotations in cubic Cayley
graphs: Wu and Peng, Lean claimed. The Left to Solve statement of this problem was found
mis-stated. Mathlib has Hamiltonian walks (`SimpleGraph.Walk.IsHamiltonian`) and no backbite
or rotation. Ours: `MusicConjectures/Paths/Backbite*.lean`. Nothing has been proposed to any group;
that needs the maintainer's go-ahead (candidates: the corrected statement for Left to Solve, and the
stuck Hamiltonian path, to Wu and Peng or the Lean Zulip).

**Where Hearsight could use it.** A playable figure: a path through the 24 triads on the
Tonnetz, with the chords the last one can bite back to lit up; the same for a row on the pads.
