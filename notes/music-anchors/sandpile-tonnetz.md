# Music anchors: the sandpile group of the Tonnetz

Same layout as the index, `notes/music-anchors/README.md`. The sources are in
`notes/problems/sandpile-tonnetz.md`. Nothing here names a recording.

**In music.**
- *Spreading a chord.* Chips on the chords, one firing rule: a chord that holds more than three
  chips passes one to each of its three neighbours (P, L, R). The sandpile group is "which
  spreadings end the same way": a finite group of harmonic positions, of size
  156 008 448 on the 24 triads, 52 002 816 on the 12 notes of the hexagonal layout (computed, not
  proved). Each group element has exactly one *stable* representative that cannot fire any more
  (PaperLib's `q`-reduced divisors, from Biggs): a normal form of a chord distribution.
- *Counting the ways through the chords.* The order of the group is the number of spanning trees:
  the number of ways to pick 23 progressions among the 36 (P, L, R from each of the 12 major
  triads) that link all 24 triads without a loop — a "skeleton" of the chord space, and a
  practical thing to show: every spanning tree is one minimal set of moves a player needs to reach
  every triad from C.
- *Three times as many.* The triads of a note clock have exactly three times as many such skeletons as
  the notes of its hexagonal layout (156 008 448 = 3 × 52 002 816 on twelve notes; proved on paper
  for every note clock and every chord shape, see the problem note). The reason is musical: the triad
  graph *is* the note graph doubled — a major triad and the minor triad on the same root sit above
  the same note, and two of P, L, R take a major triad to a major triad a third or a fifth away:
  the note graph is the graph of **two-move progressions**. Looking at the roots only, you cannot
  tell a major triad from a minor one; the triad graph remembers it.
- *Quarter tones.* On the 24-note clock the usual triad (major third 8 steps, fifth 14) has all
  its steps even, so the chords split into two worlds that never meet: the 12-note harmony and its
  quarter-tone shadow. For connected harmony on 24 notes a chord must use an odd step — a neutral
  third (7 steps, 3½ semitones) is the smallest change that joins the two worlds. The groups of
  the nine connected shapes of 24 notes are in `scripts/sandpile.py --table`.
- *Never one cycle.* No triad graph of any note clock has a cyclic sandpile group (Estélyi, Karabáš,
  Mednykh, Nedela, arXiv 2206.01469, Cor. 4.6): the group always needs at least two
  independent generators, because the triads are a Cayley graph of a non-abelian (dihedral) group.
  The one-cycle case does happen when only two moves are kept: L and R alone give the single ring
  through all 24 triads, whose group is Z/24 (a cycle of `m` vertices has group Z/m: Corry and
  Perkinson, Problem 2.7 p. 40 of the authors' draft). So **P is what makes the harmonic space non-cyclic**.
- *To try on the pads* (not yet heard): put four chips on C, fire, and play the chords as the chips
  spread — one avalanche is a progression. Then the same from Am. Listen for whether the stable
  end position sounds like a cadence or like a cluster.

**Words used elsewhere for the same things.** Sandpile group = critical group = graph Jacobian =
Picard group of the graph (all in Biggs and in Corry–Perkinson). Chip configuration =
divisor; firing = a move in the abelian sandpile model; stable representative = `q`-reduced
divisor. Our triad graph: cubic Cayley graph of a dihedral group by three reflections (Alspach and
Zhang 1989), Haar graph of a cyclic group, bicirculant, **bipartite Levi graph of a {12₃}
configuration** (Boland and Hughston, arXiv 2505.08752, which presents the Tonnetz
that way and computes no Jacobian). With the chord shape whose three offsets are in arithmetic
progression (`0, 1, −1`: third 1, fifth 2, a shape with a repeated step) the triad graph is the
**Möbius ladder** on an odd note clock and the **prism** on an even one, whose groups are
published (Mednykh and Mednykh 2016; Dartois, Fiorenzi and Francini 2003; problem note, §7 of
"The factor three"). Our note graph is the triad graph's two-move graph (ours; it
is *not* a quotient of the triad graph, and the triad graph is *not* its double cover). Our note
graph: circulant graph `C_n(t, f − t, f)`, triangulated torus, chicken-wire torus on 12 notes.

**Fields of mathematics.** Chip-firing and the abelian sandpile model; the Jacobian of a graph as
the discrete analogue of the Jacobian of a Riemann surface (divisors, Riemann–Roch for graphs);
Smith normal form and invariant factors over ℤ; spectral graph theory (singular values of the
biadjacency matrix, Chebyshev closed forms for circulant tree counts); graph coverings and voltage
graphs (Reiner–Tseng: a double cover is a signed graph — which our pair of graphs turns out not
to be); Cayley graphs of dihedral groups.

**Where Hearsight could use it.**
- A *figure*: the 24 triads on the fixed Tonnetz grid, with a chip count on each chord; tap a
  chord to drop chips, watch an avalanche run and hear the chords it visits. The grid stays locked
  (the rule for every Tonnetz figure); only the counts and colours move.
- A *skeleton* figure: draw one spanning tree of the chord graph over the locked grid — "the 23
  moves that get you everywhere from C" — and let the user shuffle to another tree. The count
  (156 008 448) is the honest answer to "how many such sets of moves are there".
- A *definition for `MusicSpec`*: nothing yet. The group needs the Smith normal form over ℤ, which
  core Lean without Mathlib cannot carry at a sensible cost; the tree count of a shape is the
  portable part, and the factor three (triads versus notes) is a one-line statement that would
  belong in `MusicSpec` beside the Tonnetz files.
- *What changes on 24 notes*: the splitting above is the thing to show — a quarter-tone Tonnetz is
  two Tonnetze until a neutral third is allowed.

## Added: the factor three

Sources and proofs: `notes/problems/sandpile-tonnetz.md`, "The factor three". Nothing here has
been heard yet.

**In music.**
- *Chords and notes spread chips alike, except in threes.* Proved (in Lean, `sameAwayFromThree`):
  the chip-firing group of the 24 triads and that of the 12 notes of the hexagonal pads have the
  same structure for every prime other than 3, on every note clock and every chord shape. The reason
  is two translations, one each way: a chip distribution on the notes becomes one on the minor
  triads (`up`), and one on the triads becomes one on the notes by sending each major triad's
  chips to the three minor triads it touches and tripling the minor ones (`down`); doing both is
  the same as tripling.
- *The one extra three is the major/minor balance.* When the note clock's size is not a multiple of 3
  (12 is, so this is for other tunings, 7, 10, 19, 31 notes…), the triads' group is the notes'
  group plus exactly one `Z/3`, made by a single gesture: one chip on every major triad, one chip
  of debt on every minor triad. Three of these are nothing, because firing every major triad once
  moves three chips from each major to the minors. On 12 notes the same three is folded into the
  largest factor (2208 becomes 6624); proved on paper for every note clock whose size is not a multiple
  of 27, checked by computation up to the multiples of 729.
- *The Tonnetz folded along a mirror.* A pitch inversion (on 12 notes `x ↦ 7 − x`, which exchanges
  C major and C minor, G major and F minor, D major and B♭ minor…) turns every major triad into a
  minor one and commutes with P, L and R (that inversions commute with the neo-Riemannian moves is
  the duality of Crans, Fiore and Satyendra, Amer. Math. Monthly 116 (2009), Thm 6.1 in the arXiv
version 0711.1873: each of the T/I group and the PLR group is the centralizer of the other). Folding the triads along it pairs each major triad with its mirror minor: a graph on
  12 points where each of P, L, R is a reflection of the note clock. The triad graph is that folded
  graph "unfolded" (its bipartite double cover), and the note graph's Laplacian is the folded
  graph's Laplacian times its signless Laplacian. In words: the hexagonal pads are what two moves
  of the folded Tonnetz do.
- *To try on the pads* (not yet heard): pick the mirror axis between C and G (so `x ↦ 7 − x`),
  and play a progression together with its mirror image (each chord replaced by its inversion):
  the two progressions meet on the folded graph. Listen for whether the mirror progression sounds
  like the same harmonic gesture "upside down".

**Fields of mathematics.** Chip-firing; Smith normal form and its local (3-adic) version; group
rings of abelian groups over the 3-adic integers and their characters (the reason three moves and
the prime three fit together: `1 + u + 1/u = (u − 1)²/u` in characteristic three); bipartite
double covers and signed graphs (Reiner and Tseng); Young diagrams of finite abelian groups (one
box more).
