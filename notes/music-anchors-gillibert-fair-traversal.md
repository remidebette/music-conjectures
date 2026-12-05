# Music anchors: gillibert-fair-traversal, paths through all chords that use every move equally

To be folded into `notes/music-anchors.md` (started on the branch of mo-92966) once that branch
is merged; same layout. The sources, with what was read of each, are in
`notes/problems/gillibert-fair-traversal.md`. Nothing here names a recording.

**In music.**
- *A fair list of progressions.* On the 24 major and minor triads, a list of progressions, each
  playing every triad once by P, L and R steps, such that over the whole list every pair of
  neighbouring triads (C and Cm, C and Em, C and Am, …) is played as a step equally often. As
  practice: a set of exercises that does not favour any chord change.
- *Rings.* Two moves alternated make a ring of triads: L and R give the one long ring through all
  24 (by fifths with relative chords between: R. Cohn, J. Music Theory 41 (1997), recalled); P and
  L give the four hexatonic cycles of 6 triads, P and R the three octatonic cycles of 8 (Cohn,
  and J. Douthett and P. Steinbach, J. Music Theory 42 (1998), both recalled).
- *The snake.* Play one ring all the way round but for its last step, cross to the next ring by
  the third move, play that ring, and so on. Fixing P: the LR chain with one step left out (P never
  used). Fixing L: the three octatonic rings joined by two L steps. Fixing R: the four hexatonic
  rings joined by three R steps. Mixing the three snakes in the right amounts, and playing each in
  all 24 transpositions and inversions, uses every step equally (proof on paper in the note,
  checked by computer on every clock up to 150 notes and every triad shape).
- *Other clocks.* The same holds for any triad shape on any clock (24 notes included), as long as
  P, L and R reach all the triads.
- *To try on the pads* (not yet heard): play the three snakes from C. The P-snake never changes
  between major and minor on the same root; the R-snake stays inside each hexatonic ring (the
  "uncanny" sound Cohn describes, recalled) and jumps only three times. Listen to how differently
  the three move sets colour the same 24 chords.

**Words used elsewhere for the same things.** Fair list: a rational point of the Hamiltonian path
polytope, a uniform edge distribution, a fractional Hamiltonian decomposition (our words; no source
found using them). Ring structure: brick product (B. Alspach and C.-Q. Zhang, 1989, second hand),
honeycomb toroidal graph (Alspach, 2021, second hand). Triad graph: Haar graph of a cyclic group,
cubic Cayley graph of a dihedral group by three reflections, chicken-wire torus on 12 notes.
Perfect 1-factorization (A. Kotzig, second hand): every two moves already make one ring through
all triads; never on an even clock.

**Fields of mathematics.** Hamiltonian paths and cycles in Cayley graphs (Lovász's question,
dihedral groups); polyhedral combinatorics (the path polytope, linear programming duality:
fair iff every weighting has a heavy path); group actions and averaging; dimers and loops on the
honeycomb (a Hamiltonian cycle of a cubic graph is the complement of a perfect matching; our
remark, not used).

**Lean efforts on it** (found 2026-12-04, none checked by us). The site's Lean statement
(`OMA.S_gillibert_fair_traversal.main`, Mathlib's `SimpleGraph.Walk.IsHamiltonian`); G. Gillibert
(Georgesfrance) with Codex: generalized Petersen families, voltage bundles, the weighted criterion;
P. Master: parts of the abelian/Dedekind Cayley proof. Ours: not started (plan in the note).
Nothing has been proposed to any group; that needs the maintainer's go-ahead.

**Where Hearsight could use it.** A figure: the three snakes drawn on the Tonnetz from a chosen
triad, with the move counts, and a practice mode that walks the fair list.
