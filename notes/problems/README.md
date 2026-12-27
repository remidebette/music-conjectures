# One note per problem

Documents for the rows of [`../candidates.md`](../candidates.md), open and solved on Left to Solve. Each says what the problem asks in
plain words with a small example on a note clock or a pulse cycle, what the object is in music (established in the
literature, with the source, or our own reading), what it could give Hearsight (a figure, a
definition or theorem for `MusicSpec` and which file, something to try on the keyboard, what
changes on 24 notes), what could be proved, and what was not verified. The solved ones add what
their merged proof teaches.

Sources: the site's briefs (`out/lts/briefs/`, not committed), the statements and proofs of
`lefttosolve2/open-math-agents` (commit `430e492`, 2026-12-02), and small
brute-force counts in Python run for these notes (not committed; each document says which numbers
are computed and that they are not proved). Summaries are our own words; no problem text is copied.

Hearsight's spec files named below are those of `spec/lean/MusicSpec/` on Hearsight's `main`,
including `Torus.lean` and `Symmetric.lean`.

## Index

Tags as in `candidates.md` (A: music theory is the setting; B: about an object `MusicSpec` treats;
C: a figure at most). Statuses refreshed from Left to Solve.

| Id | The question, in one line | Tag | State | Use for Hearsight |
|---|---|---|---|---|
| [mo-92966](mo-92966.md) | Count the connected one-octave regions of a note grid | solved | formal statement proved on the site, its match with the question under review there, PR #194870; our own reading proved here (`mo92966_main`), not compared | A "one-octave hand shapes" figure; 747 square / 3487 hex regions on 12 (computed) |
| [mo-75325](mo-75325.md) | Ordered interval groups folded by the octave: what is known? | solved | formal statement proved on the site, its match with the question under review there, PR #312289 | `shortestDistance` is the Lee distance; state it for any note clock |
| [fuglede-dim-1](fuglede-dim-1.md) | Spectral sets of the line are exactly the tiles? | B | open; steps H1 and H3 proved on the site, H2 and H4 open; proved here on every pulse cycle whose length has at most two prime factors, and on several families with three, 360 included | Rhythmic canons: the 29 tiles of ℤ/12, all spectral (computed); `Symmetric.stacked` is the sum |
| [symmetric-chords](symmetric-chords.md) | Which chords have all their notes interchangeable? (our own conjecture, not on Left to Solve) | B | open; 3 notes proved | On 12 and 24 notes, P, L and R are never interchangeable (proved) |
| [bci-note-clocks](bci-note-clocks.md) | Which note clocks let the web of shared notes fix every chord? (our own conjecture, not on Left to Solve) | B | proved in Lean given one published theorem on permutation groups; with no hypothesis, the "only if" half, infinite families and all the numbers up to 200 ([the proof](bci-cyclic-step.md)) | On 12 notes the web of a chord's transpositions shows the chord; on 18 and 24 it does not |
| [mo-182266](mo-182266.md) | Bound the number of cyclic difference sets | solved | proved, PR #132810 (was B) | Flat-interval chords: none on 12 or 24 (11, 23 prime) |
| [mo-473013](mo-473013.md) | Which Ã₂ elements come from straight lines across hexagons | solved | formal statement proved on the site, its match with the question under review there, PR #295501 | Loose: pad geometry; pad reflections do not act on notes |
| [lonely-runner](lonely-runner.md) | Each runner on a circle is once far from all others | B | open, very crowded | Loose: a polyrhythm pulse-cycle figure |
| [oeis-a401165](oeis-a401165.md) | Every planar difference set is Singer's | B | open, too hard as stated | "Every interval once" chords on 7, 12, 13 |
| [mo-334883](mo-334883.md) | Shortest weighted Golomb rulers | solved | proved, `proofs/mo-334883.lean` (was B) | None (loose) |
| [Green31…abelian](https://lefttosolve.com/p/Green31.green_31.variants.abelian) | Abelian groups of order n have a Sidon subset of size ≥ 0.01√n | B | open, Lean statement (diff. 47); proved here for order ≤ 5.6 · 10¹¹, order ≤ 1250 × exponent, at most 11 cyclic factors, `p x = 0` with `p ≤ 10⁴`, `F × F`, `(ℤ/4)^m`, `(ℤ/9)^m`, `(ℤ/4)^a × (ℤ/2)^b` for `b ≤ 13` and `(ℤ/9)^a × (ℤ/3)^b` for `b ≤ 7` (`MusicConjectures/Chords/GreenSidon.lean`); groups left: [`green31-sidon-open-region.md`](green31-sidon-open-region.md) | Chords with no interval repeated (`Clock.lean`) |
| [arxiv-2610.05068](arxiv-2610.05068.md) | Are all Hamiltonian paths linked by backbites? | B | mis-stated version proved on the site (PR #39195); **the conjecture is proved here in Lean** (`Paths/BackbiteOre.lean`), nothing sent | Progressions through all 24 triads, rows of 12 notes on the pads; all linked on the Tonnetz graphs, and when every vertex has at least n/2 neighbours (proved) |
| [gillibert-fair-traversal](gillibert-fair-traversal.md) | Does every vertex-transitive graph have Hamiltonian paths using every edge equally? | B | open (implies Lovász); proved here for the dihedral groups, the groups of order 3p and those of order pq below 2000 | Every connected triad graph on every note clock is fair (proved in Lean, `Paths/FairDihedral.lean`) |
| [alspach-hamilton-decomposition-abelian-cayley](alspach-hamilton-decomposition-abelian-cayley.md) | Does every connected Cayley graph of an abelian group split into Hamiltonian cycles? | B | Lean statement; four neighbours, six neighbours on every note clock, and in any finite commutative group a step of index 2 when the two others generate the group and do not both have index 2, or when four or all six neighbours are their own opposites, or two of them in a group of four times an odd number (28 elements or more), proved in Lean; other groups with six neighbours claimed by an unconfirmed preprint (see the note) | Three twelve-tone rows sharing out the hexagonal pads' 36 neighbour pairs (`HexTours.lean`), and three tours on every note clock with Tonnetz steps, one of them going all round (`SixNeighbours.lean`; Dean 2006, proved in full in `DeanSix.lean`) |
| [arxiv-2504.16205](arxiv-2504.16205.md) | Is every connected bicirculant Hamiltonian, but for known exceptions? | B | open on the site; **proved here in Lean** (`BicirculantConjecture.lean`), nothing sent | Every connected web of a chord, triads included, closes into a tour, on any number of notes (`ChordWebTours.lean`) |
| [mo-233632](mo-233632.md) | How hard is it to decide that a shape tiles by a lattice | solved | formal statement proved on the site, its match with the question under review there, PR #180751 | Which layouts make a given pad patch one octave |
| [mo-133946](https://lefttosolve.com/p/mo-133946) | Periodic plane tilings by k squares of prescribed sizes | solved | formal statement proved on the site, its match with the question under review there, PR #178685 | Beside mo-92966 (tilings of the plane) |
| [oeis-a263135](https://lefttosolve.com/p/oeis-a263135) | Maximum neighbour contacts on vertices of a hexagonal tiling | solved | formal statement proved on the site, its match with the question under review there, PR #109736 | Hexagonal pad geometry (`Pads.lean`) |
| [mo-406910](mo-406910.md) | Index-p sublattices of ℤ² equidistributed as p grows? | solved | formal statement proved on the site, its match with the question under review there, PR #336902 | Background only |
| [mo-475817](mo-475817.md) | Lonely runners on a sphere | solved | formal statement proved on the site, its match with the question under review there, PR #149271 | None |
| [arxiv-2111.13688](arxiv-2111.13688.md) | A bound on how long until a runner is lonely | C | open, contains the lonely runner | None beyond the polyrhythm figure |
| [mo-350448](mo-350448.md) | Largest Sidon sets of finite groups about the square root of the order? | C | open (Babai–Sós) | Chords with no interval twice: 4 notes on 12, 5 on 24 (computed); a Sidon set is a looser thing |
| [wp-lander-s-conjecture](wp-lander-s-conjecture.md) | Difference sets force non-cyclic Sylow subgroups | refuted | formal statement **refuted** on the site, under review there, PR #330482 | Background only |
| [mo-326691](mo-326691.md) | Necklaces with the top letter at a given place | C | open; only a mis-stated version proved (PR #87338) | Little |
| [arxiv-1801.02164](arxiv-1801.02164.md) | A × B spectral iff A and B are | solved | marked known/solved on the site (was C) | None |
| [mo-484430](sandpile-tonnetz.md) | Jacobian / sandpile groups of Cayley graphs | solved | proved, PR #245473 | Sandpile groups of note and triad Tonnetz graphs (`Chords/Sandpile.lean`) |
| [mo-481931](https://lefttosolve.com/p/mo-481931) | Tilings in finite (not necessarily abelian) groups | solved | proved, PR #143095 | Group tilings beyond cyclic rhythmic canons |
| [oeis-a236283](oeis-a236283.md) | Orbits of 3-tuples on the n-gon under the dihedral group | solved | proved, PR #28566 | 74 three-note cells on 12 (not 12 trichords); Burnside method |
| [oeis-a236332](oeis-a236332.md) | The same for 4-tuples | solved | proved, PR #25427 | 868 four-note cells on 12 (29 tetrachords) |
| [oeis-a032191](oeis-a032191.md) | Necklaces with 6 black beads | solved | proved, PR #39754 | 80 hexachords up to transposition; the closed formula |
| [oeis-a185378](oeis-a185378.md) | Symmetric necklaces of 2n beads with no palindromic cut | solved | proved, PR #46300 | Rhythm axes through pulses: 62 on 12 pulses |
| [oeis-a185376](oeis-a185376.md) | Necklaces of 2n beads with a palindromic cut | solved | proved, PR #36271 | Palindromic bars: 34 on 12 pulses |
| [oeis-a203399](oeis-a203399.md) | Bracelet classes by orbit size | solved | **disproved**, PR #69705 | Orbit sizes need not divide n: compute them |
| [mo-264072](mo-264072.md) | Geometric difference bases of ℤ/p are near-optimal? | solved | **disproved** at p = 37, PR #76408 | Fewest notes holding every interval: the all-interval tetrachords |
| [mo-364129](mo-364129.md) | Rational relations among roots of unity kept by multipliers | solved | proved, PR #28444 | Fourier uniqueness; M5/M7 (circle of fifths) |
| [arxiv-2603.15830](arxiv-2603.15830.md) | k-subset sums mod n equidistributed when gcd(n, k) = 1 | solved | proved, PR #56303 | Transposing adds k·t to a chord's sum: a normal form |
| [mo-98958](mo-98958.md) | Circulant matrices of subgroups are singular | solved | proved, PR #87937 | Symmetric chords have zero Fourier coefficients |
| [arxiv-2607.26534](arxiv-2607.26534.md) | Fuglede on ℤ/N, N square-free with fast-growing primes | solved | proved, PR #51316 | Not 12 or 24; canon definitions and the dilation lemma |

## What the solved problems give us

The question was whether the 11 solved problems are of interest and what knowledge they give.
Short answer: **seven are worth taking (five topics below), four give method only.** None is useless
as mathematics; two of the four (the Fourier ones) give nothing a learner meets unless Hearsight
adds a Fourier view of chords.

**Of real interest**

1. **[mo-264072](mo-264072.md), difference bases.** A chord whose intervals reach every interval is a
   difference basis. On 12 notes the smallest have **4 notes**, and up to transposition and
   inversion there are exactly **two**: {0, 1, 3, 7} and {0, 1, 4, 6}, the all-interval
   tetrachords (computed here). Any note clock of n notes needs k notes with k(k − 1) ≥ n − 1: 3 on 7,
   4 on 12 and 13, **6 on 24** (reached). The merged proof's `IsDifferenceBasis` is a reusable
   definition. This is the most musical knowledge in the list: a playable fact, a bound that
   holds for every note clock size, and a figure.
2. **[oeis-a032191](oeis-a032191.md), hexachords.** The proved formula
   720·a(n) = (n−1)(n−2)(n−3)(n−4)(n−5) + [2|n]·15(n−2)(n−4) + [3|n]·80(n−3) + [6|n]·240
   counts 6-note chords (or 6-onset rhythms) up to rotation: **80 on 12**, 5620 on 24. Its proof
   (Burnside over the rotations, colorings fixed by a rotation of order d counted by C(n/d, 6/d))
   is the method for every "chords up to transposition" count; the divisor terms are exactly the
   symmetric chords.
3. **[oeis-a185378](oeis-a185378.md) and [oeis-a185376](oeis-a185376.md), symmetric rhythms.**
   On an even cycle, a rhythm that is its own retrograde has its mirror axes either through pulses
   or between them (then a bar started there is a palindrome). On 12 pulses: **62** symmetric
   rhythms with axes only through pulses, **34** with a palindromic bar. The proofs' vocabulary
   (axes, periods, stabilizers, `card_necklace_mul_stab`, `fold`) is what a rhythm module needs,
   and `Clock.lean`'s `flipThrough` already distinguishes the two kinds of axis by parity.
4. **[oeis-a203399](oeis-a203399.md), orbit sizes (a counterexample).** A rhythm or chord's orbit
   under rotation and retrograde has size p or 2p (p its period), which need not divide the cycle:
   (x x . x . .) three times on 18 pulses has 12 versions. A lesson for any catalogue: compute
   orbit sizes. On 12 pulses there are 224 bracelets (sizes from 1 to 24, computed here).
5. **[oeis-a236283](oeis-a236283.md) / [oeis-a236332](oeis-a236332.md), dihedral orbits of tuples.**
   Careful: these count **ordered** tuples with repeats, i.e. melodic cells, not chords: 74
   three-note and 868 four-note cells on 12 (290 and 6916 on 24). The set classes are 12 trichords
   and 29 tetrachords (19 and 43 up to transposition only; 48 and 256 on 24, computed here). The
   proofs give the Mathlib encoding of Hearsight's `shift` and `mirror` as a `DihedralGroup n`
   action on `ZMod n`, the names to use if `MusicSpec` ever moves to Mathlib.

**Method only**

- [arxiv-2603.15830](arxiv-2603.15830.md): transposing a k-note chord by t adds k·t to the sum of
  its notes; for k coprime to n (5- and 7-note scales on 12) each transposition class has one chord
  of each sum (66 five-note chords per sum on 12). A tidy normal form, free of the note clock's size.
- [arxiv-2607.26534](arxiv-2607.26534.md): Fuglede on square-free cyclic orders; 12 and 24 are not
  square-free, so no result for us, but its definitions (`Spectral`, `Tiles`, the mask polynomial
  and its cyclotomic factors, CRT levels) and the dilation lemma (multiplying a canon's entries by
  a number coprime to the number of voices keeps a canon, any N) are a ready toolkit for canons.
- [mo-364129](mo-364129.md): Fourier inversion on ℤ/N in Mathlib, with multipliers (M5/M7, the
  circle of fifths as multiplication by 7). Background for any Fourier view of chords.
- [mo-98958](mo-98958.md): the circulant matrix of a subgroup has two equal rows. True and easy;
  the deeper fact (invertible ⇔ no zero Fourier coefficient; 2592 of the 4095 chords on 12,
  computed) was not what was proved.

**Can Hearsight state the small cases in core Lean?** Yes for all the counts on 12 notes or 12
pulses (≤ 4096 subsets or words: `decide`), and for the facts free of the cycle size n with short proofs
(the difference-basis bound k(k − 1) ≥ n − 1; transposition adds k·t to a sum). The formulas for
every n need Burnside's lemma or cyclotomic polynomials, which core Lean lacks: they stay in
Mathlib, here.

## Ideas for Hearsight

Most promising first. Each needs ears or a decision from the maintainer before it goes into Hearsight
(by hand, in a Hearsight session, under its rules).

1. **"Every interval in four notes"** (from mo-264072, oeis-a401165, mo-350448). A figure in the
   theory guide: the note clock with {0, 1, 3, 7} and {0, 1, 4, 6} and their six interval lines, each a
   different length; playable, shown on the on-screen Exquis. Spec: on 12 notes by `decide`, "the
   smallest chords whose intervals reach every interval have 4 notes, and they are the
   transpositions and inversions of these two"; for any note clock, k(k − 1) ≥ n − 1 (`Clock.lean`). On
   24 notes: 6 notes. Extension: the largest chord with no interval twice between
   pairs has 4 notes on 12 (those two) and 5 on 24 (computed; [mo-350448](mo-350448.md) keeps the
   three meanings of "no repeat" apart).
2. **One-octave hand shapes** (mo-92966, mo-233632). A figure on the on-screen Exquis: regions of
   12 pads holding each note once (3487 with the six pad neighbours, 747 with four, computed), the
   `Torus.lean` rectangle among them; light a region on the device; play a key inside one region.
   Spec: `IsOctaveRegion` beside `Torus.pad_on_torus`, the 7-note count (44 / 96) as a first
   `decide` target. The converse question (for which steps is a given patch one octave) is a
   measure for `BestLayout.lean`.
3. **Rhythmic canons** (fuglede-dim-1, arxiv-2607.26534). A canon pulse cycle: a rhythm and its entries
   filling 12 pulses once; the same object in pitch (`Symmetric.stacked`: augmented triad + four
   half steps). Spec: the 29 tiles of ℤ/12 (computed, all spectral) by `decide`; the dilation lemma
   as a composing move (multiply the entries by 5 or 7).
4. **Symmetric rhythms and palindromic bars** (oeis-a185378, oeis-a185376, oeis-a203399). A rhythm
   pulse cycle with its mirror axes; through a pulse or between pulses (62 and 34 on 12 pulses); start the
   bar on a between-pulses axis and hear a palindrome. Spec: `Clock.flipThrough` with the parity of
   the axis; orbit × stabilizer = 2n on 12 by `decide`.
5. **Chord and motif catalogues by symmetry** (oeis-a032191, oeis-a236283, oeis-a236332). Counts on
   12 and 24 notes (trichords 12 / 48, tetrachords 29 / 256, hexachords 50 / 2920 up to
   transposition and inversion; 74 three-note and 868 four-note ordered cells on 12), with orbit
   sizes computed, never assumed. Spec: the 12-note counts by `decide`.
6. **Small facts free of the note clock's size, for the spec**: `shortestDistance` for any note clock (the Lee distance;
   mo-75325); transposition adds k·t to a chord's sum (arxiv-2603.15830); no flat-interval chord
   when n − 1 is prime, so none on 12 or 24 (mo-182266).
7. **Polyrhythm pulse cycle** (lonely runner family): dots at speeds 2, 3, 5 on one circle, sounding at
   0. A rhythm figure in its own right; the conjectures add nothing a learner needs.

Loose or no use: mo-473013 (pad reflections do not act on notes), mo-406910, mo-475817,
arxiv-2111.13688, wp-lander-s-conjecture, mo-326691, arxiv-1801.02164, mo-334883.
