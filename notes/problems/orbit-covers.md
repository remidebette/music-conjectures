# Orbit covers of a chord: what holds, what needed repair

Sources: D. Flieder, *A theory of scales and orbit covers*, arXiv:2604.02373 (S), and
*Mathematical principles of a generalized tonal practice*, arXiv:2609.22975 (P). The nerve of a
covering of a scale by chords is from G. Mazzola, *The Topos of Music* (Birkhäuser, 2002), §13.2,
doi:10.1007/978-3-0348-8141-8_13. Summaries are our own words.

Number the degrees of a scale by `ZMod n` (a note clock of scale degrees). The **orbit cover** of
a chord is the family of its translates: on 7 degrees, root-third-fifth gives the seven diatonic
triads. Its **nerve** records which chords share a degree.

## In Lean

| Statement | Source | Lean | State |
|---|---|---|---|
| A cover is PaperLib's development of a set | S Def. 3.1 | `OrbitCover.orbitCover_eq` | proved |
| An automorphism is a cover morphism iff an affine map sends `A` into `B` | P Thm 5.1, p. 45 | `OrbitCover.isMorphism_addEquiv_iff` | proved, for automorphisms |
| With every homomorphism allowed (P Def. 4.2) the "only if" fails | P Thm 5.1 | `OrbitCover.isMorphism_zero`, `not_affineInto_of_isMorphism` | counterexample |
| Five kinds of triad on 7 degrees up to translation | S Thm 3.1, p. 10 | `card_chordTypes_seven` (case `n = 7` of `mul_card_chordTypes`) | proved |
| Two kinds up to affine maps | S Thm 4.1, p. 14 | `card_affineClasses_seven` | proved |
| Faces of the two nerves: 7, 14, 7 and 7, 21, 7 | S p. 11 | `faceCount_tertian`, `faceCount_cluster` | proved |
| The second kind is the Fano plane | S p. 11 | `cluster_eq_translate_paley` (with PaperLib's `paleySevenDiffSet`) | proved |
| Affinely equivalent chords have isomorphic nerves | S Cor. 4.1; P Thm 4.1, p. 32 | `AffineEquiv.nerveIso` | proved, every `n` |
| Isomorphic nerves force affinely equivalent chords | same | `nerveIso_iff_affineEquiv_triad` (every `n`; on 7 degrees also `affineEquiv_of_faceCount_two_seven`); `nerveIso_eight`, `not_affineEquiv_eight` | proved for triads on every `n`; false on 8 degrees for four notes |
| The same fails for two chords of `m + 2` notes on `m³` degrees, for every odd `m ≥ 3` (5 notes on 27) | H. C. Jung, preprint, not refereed, doi:10.5281/zenodo.24981754, Thm 2 p. 5 | `exists_nerveIso_not_affineEquiv_cube` (`CubeNerves.lean`) | proved, with his construction |
| Mode morphisms `j ↦ (m / gcd n m) j` form a category | P Def. 2.2, p. 10 | `ModeMorphism.modeHom_comp_ne` | false: 2 → 4 → 2 |
| The pairs a region may expand to | P formula (42), p. 85 | `FunctionalExpansion.rule4_notMem_printed`, `rohrmeier_mem_repaired` | formula repaired |

## One frame, and the modules that are its special cases

The frame: a chord type `A` on the degrees `ZMod d`, its orbit cover, a scale `σ : ZMod d → ZMod N`
onto a note clock, and the vocabulary of the key on the note `t` (`OrbitCover.keyChords`). The
earlier modules stay as they are, since each computes in the form that suits its use; the bridge
says how to read a statement about the frame in each of them.

| Module | What it has | Its place in the frame | Bridge |
|---|---|---|---|
| `Modulation.lean` | triads two keys share, as root and quality on 12 notes | `pivotChords major12 tertian` | `card_pivotChords_twelve_eq_pivots` |
| `Pivots.lean` | the same on the chain of fifths, shapes `{0,1,4}`, `{0,3,4}`, `{0,3,6}`, on 12, 19, 31 notes and on the chain without end | `pivotChords` with keys counted by fifths; degree order and chain order differ by the unit 4 | `card_pivotChords_twelve_eq_shared`, `…_nineteen_…`, `…_thirtyOne_…`, `tertian_eq_image_chain` |
| `Modes.lean` | the seven modes as rotations of one scale, with their triads | a mode moves the tonic, not the cover | `orbitCover_translate`, `keyChords_relative` |
| `KnownResults/…/ChordDuality.lean`, `NeoRiemannian.lean` | exactly one transposition between two chords of a kind | a primitive cover has `n` different chords | `card_orbitCover_of_coprime`, `translate_injective_of_coprime`, `exists_unique_translate_tertian` |
| `KnownResults/…/ZModPeriodicSet.lean`, `GoodClocks.lean`, the canon files | a set equal to its own translate, by Fourier transform | the covers that are not primitive | `translate_eq_self_iff_dft`, `translate_eq_vadd` |
| `KnownResultsPaperLib/…/IntervalVector.lean` | interval content of a set | the edges of the nerve | `isFace_pair_iff_intervalClassCount` |
| PaperLib `nerve` | nerve of a family of sets | the nerve of the cover | `mem_nerve_iff_isFace` |
| PaperLib Dowker theorem | two complexes of one relation have the same homology | the nerve (chords as points) and the chord complex (degrees as points, as in a Tonnetz) | `coverRel`, `mem_dowkerLeft_coverRel`, `mem_dowkerRight_coverRel`, `nerveHomologyIso` |
| PaperLib `differenceSetDevelopment`, multipliers | development of a set in a group | the cover; affine maps of a chord onto itself | `orbitCover_eq`, `Finset.IsDifferenceSetMultiplier.affineEquiv_self` |
| `Rohrmeier2011.lean` (`fnDegs`) | which degrees carry tonic, subdominant, dominant function | a function assignment on the cover (P Def. 5.6) | not written; that module belongs to the grammar work |

PaperLib's necklaces: `ChordTypeNecklace.lean` gives the correspondence between chord types
(`ChordTypeCount.lean`) and binary necklaces, for every `k` (`chordTypeEquiv`): the number of different transpositions of a chord is the
period of its necklace (`card_orbitCover_eq_period`). So the number of types is known for every `k`
(`mul_card_chordTypes`; for `k` coprime to `n` it is `n.choose k / n`, and 5 triads on 7 degrees,
`card_chordTypes_seven`), and also how many have exactly `n / d` transpositions
(`card_chordTypes_with_transpositions`): none unless `d` divides `k`. On 12 notes:

| Notes | Types | 12 transpositions | fewer |
| --- | --- | --- | --- |
| 3 | 19 | 18 | 4: one (augmented triad) |
| 4 | 43 | 40 | 6: two (one is the French sixth), 3: one (diminished seventh) |
| 6 | 80 | 75 | 6: three, 4: one, 2: one (whole-tone scale) |

## The triad theorem by the rigidity of the Tonnetz

`MusicConjectures/Chords/TriadRigidity.lean`, `TriadEquallySpaced.lean`, `TriadOneThree.lean`,
`TriadTheorem.lean`, `TriadHalf.lean`, `TriadThird.lean`. A second route to Wiedemann and
Zieve's theorem for triads, without sums of roots of unity. **Proved on every number of
degrees** (`triadNerveConverse`, `nerveIso_iff_affineEquiv_triad`): two triads whose covers have
isomorphic nerves are affinely equivalent. The proof goes by five families of triads: general
position, three equally spaced notes, the shape `{0, a, 3a}`, two notes half the note clock
apart, two notes a third of the note clock apart.

The nerve of the cover of `{0, a, b}` is the quotient of the triangular lattice (the Tonnetz) by
the lattice `Λ` of the pairs `(i, j)` with `i a + j b = 0`: the chord of index `x` has the six
neighbours `x ± a`, `x ± b`, `x ± (b - a)`. Lengths are those of the triangular lattice,
`|(i, j)|² = i² + i j + j²`.

1. **General position** (`IsGenericTriad`): `Λ` has no vector of squared length at most 9 other
   than 0. No triad is in general position below 13 degrees (`isGenericTriad_thirteen`).
2. **Common neighbours** (`IsGenericTriad.common`): in general position two chords that meet
   have exactly the two common neighbours of the lattice.
3. **The other triad** (`hex_of_card_nbrs`): an isomorphism keeps the number of neighbours, six,
   so the six directions of the second triad are different and not zero. Nothing else is asked of
   the second triad.
4. **Parallelogram law** (`parallelogram`): the isomorphism sends the lattice parallelogram on
   two neighbouring directions to a parallelogram. The fourth corner on the side of the second
   triad is a common neighbour of two corners, so it comes from one of the two common neighbours
   on the first side; the wrong one would give a chord and its neighbour three common neighbours.
5. **Constant steps** (`line_of_steps`): three parallelograms show that the step of the
   isomorphism along `a`, and along `b`, is the same at every chord. So the isomorphism moves by
   a constant step `g'` along the multiples of `g = gcd(a, b)`, which carry the triad.
6. **The affine map** (`exists_unit_mul_eq`, `affineEquiv_of_nerveIso_line`): `g` and `g'` are
   killed by the same multiples, so `g' = u g` for an invertible `u`, and `x ↦ u x + c` sends the
   first triad onto the second. When `a` and `b` do not reach every index the isomorphism itself
   need not be affine (it may turn differently on each class of indices); the triads still are
   affinely equivalent.

**Triads not in general position**: `Λ` has a short vector. Up to the twelve presentations of a
triad (which note is called 0, the order of the other two, inversion) there are four families, by
the squared length of the short vector. Each needs its own argument. All triads on 12 notes are
of this kind. E. J. Catanzaro, "Generalized Tonnetze", J. Math. Music 5 (2011), arXiv:1612.03519,
Theorem 32 (p. 19 of the arXiv version) describes the complexes of the degenerate triads, which
are not tori.

- **3: three equally spaced notes, `{0, a, 2a}`. Proved**
  (`MusicConjectures/Chords/TriadEquallySpaced.lean`, `affineEquiv_of_nerveIso_equallySpaced`). Two
  consecutive chords of the cover share two degrees; three consecutive chords doing so force the
  second triad to be equally spaced too, with a step `c` (`equallySpaced_of_blocks`). The chords
  reached from one chord are those of its class modulo `a`, so `a` and `c` have the same order
  (`addOrderOf_le_of_steps`), hence differ by an invertible factor. When `3a = 0` every chord is
  repeated three times and the second triad divides the note clock in three as well. On 12 notes
  this covers `{0, 1, 2}`, `{0, 2, 4}`, `{0, 3, 6}` and `{0, 4, 8}`.
- **4: two notes half the note clock apart, `{0, h, b}`. Proved**
  (`MusicConjectures/Chords/TriadHalf.lean`, `affineEquiv_of_nerveIso_half`). The chords `x` and
  `x + h` share two degrees. Two chords of the second cover sharing two degrees make the second
  triad equally spaced (then the theorem for that family applies to it) or make it contain `h`
  too (`two_shifts_strong`). `h` is a multiple of `b` or of `b + h` (`half_mem_zmultiples`), so
  both triads can be written on a line; the third notes then have the same order, and the
  invertible factor between them keeps `h`. On 12 notes: every triad with a tritone.
- **7: the shape `{0, a, 3a}`, `a` of order at least 7. Proved**
  (`MusicConjectures/Chords/TriadOneThree.lean`, `affineEquiv_of_nerveIso_oneThree`). Every chord
  still meets six chords, but the chords `x` and `x + a` have four common neighbours. In a triad
  with six different directions two chords that meet have the two common neighbours of the
  lattice and at most one more, unless a lattice vector of squared length 7 is wound onto zero
  (`common_or_seven`); so the second triad has the same shape (`shape_of_seven`), and the lemma
  of the line concludes. For `a` of order 4 or 5 the triad is equally spaced; for order 6 it
  contains half the note clock.
- **9: two notes a third of the note clock apart, `{0, g, b}` (on 12 notes, the triads with a
  major third, the major and minor triads among them). Proved**
  (`MusicConjectures/Chords/TriadThird.lean`, `affineEquiv_of_nerveIso_third`). The chords `x`,
  `x + g`, `x + 2g` meet two by two without sharing a degree, so `x` and `x + g` have three
  common neighbours. In the second cover two chords that meet have three common neighbours only
  when the step between them is a third of the note clock, unless a vector of squared length 7
  is wound onto zero (`common_or_nine`; then the second triad has the shape `{0, a, 3a}` and the
  theorem for that shape applies to it). So the second triad contains a third `g'` of the note
  clock, and the isomorphism `e` moves by `g'` or `-g'` along `g` (`eq_or_eq_neg_of_third`: the
  note clock has only two thirds). The chord `x` has the degrees `x`, `x - g`, `x - b`; in its
  image the two degrees `g'` apart are known, so the third is: `e (x - b)` is `e x - c` or
  `e x + g' - c` according to the sign. Hence the sign is constant along `b`, the steps of `e`
  along `g` and `b` are constant, and the end of the general-position proof applies. The sign
  can change from one class of `x` modulo `g` and `b` to another; it does not matter.

**The lemma of the line** (`affineEquiv_of_nerveIso_of_same_shape`): two chords cut on the same
pattern of multiples, one on the multiples of `a`, the other on the multiples of `c`, with
isomorphic nerves, are affinely equivalent. The chords reached from one chord are those of its
class modulo `a`, so `a` and `c` have the same order. It holds for chords of any size and turns
each family lying on a line into one question: does the nerve force the shape?

**Assembly** (`MusicConjectures/Chords/TriadTheorem.lean`, `TriadHalf.lean`). A short vector has
squared length 1, 3, 4, 7 or 9 (`short_cases`); 1 would merge two notes, 4 gives two notes half
the note clock apart and 9 gives two notes a third of the note clock apart. So every triad is in
one of the five families, and the theorem follows (`affineEquiv_of_nerveIso_triad`,
`triadNerveConverse` in `TriadThird.lean`).

Literature. No proof of the triad theorem through the torus was found; the proofs found for all
`n` rest on Wiedemann and Zieve. Precedents for parts of this route, all for the torus map with
triangles of both orientations as faces, where here only one orientation is a face:

- A. Altshuler, "Construction and enumeration of regular maps on the torus", Discrete Math. 4
  (1973) 201–217, doi:10.1016/S0012-365X(73)80002-0, Theorem 2.1 (p. 205): the maps of the triads
  `{0, 1, m}` are isomorphic exactly under four congruences, which say that the triads are
  affinely equivalent; small exceptional `m` are excluded, as our short vectors are. This is the
  step from a map isomorphism to an affine map.
- S. Negami, "Uniqueness and faithfulness of embedding of toroidal graphs", Discrete Math. 44
  (1983) 161–180, doi:10.1016/0012-365X(83)90057-2, Theorem 4.1 (p. 175) and Theorem 4.3
  (p. 176): a graph isomorphism of 6-regular toroidal graphs extends to the maps, with three
  exceptions, all on fewer than 10 vertices. This is the step from the graph to the map, and it
  suggests that general position (13 degrees and more here) can be weakened.
- I. Z. Bouwer, T. B. Boreham and R. Frucht, in Lecture Notes in Math. 406 (1974),
  doi:10.1007/BFb0066443, Theorem 4.1 (p. 220): the classes of the triads `{0, 1, m}` for a prime
  number of degrees above 7, by a geometric argument.
- D. Marušič and T. Pisanski, "Symmetries of hexagonal molecular graphs on the torus", Croat.
  Chem. Acta 73 (2000) 969–981: these cubic graphs as hexagonal maps on the torus (Theorem 1,
  p. 974).

No geometric treatment of the triads not in general position was found.

## Four-note chords

For four notes the converse fails exactly when 8 divides the number of degrees (H. Koike and
I. Kovács, "Isomorphic tetravalent cyclic Haar graphs", Ars Math. Contemp. 7 (2014), 215–235,
arXiv:1212.3208, Theorem 1.1, p. 2, for connected graphs). **Proved here, with the exact list of
exceptions** (`TetradNerve.lean`, `nerveIso_tetrad_iff`). On every number of degrees, two chords of
four notes have the same nerve exactly when, up to affine maps,

- they are the same chord, or
- they are `{0, h, b, c}` and `{0, h, b, c + h}`, with `h` half the note clock (a tritone on 12
  degrees), and the intervals `c - b` and `c - b + h` close after the same numbers of steps
  (`HalfTwins`). One note has moved by half the note clock.

Pairs of the second kind are affinely equivalent when 8 does not divide the number of degrees, so
the nerve then determines the chord (`tetradNerveConverse_iff`). On 24 degrees, the quarter tones,
four pairs are left (`TetradTwentyFour.lean`, `nerveIso_twentyFour_iff`): `{0, 12, b, c}` and
`{0, 12, b, c + 12}` for `(b, c)` = `(1, 11)`, `(1, 3)`, `(1, 7)` and `(3, 9)`.

Koike and Kovács describe the exceptions in another way, for connected graphs: `{0, u, v, v + m}` and
`{0, u + m, v, v + m}` on `n = 2m` degrees, with conditions on `u` and `v`. The two lists agree on
every even number of degrees up to 64 (computed, not proved equal in Lean).

Their route goes through automorphism groups, and one case rests on a classification of symmetric
graphs (§4). The proof here goes through the equalities between sums of three notes:

- An equality between two sums of three notes is a linear relation between the three intervals of
  the chord, and there are 73 of them up to sign. `TetradPatterns.lean` searches all the ways they
  can hold together (`exists_pattern`). On every number of degrees, the chord has the equalities of
  one of 177 models, from `{0, 1, 2, 3}` on 5 degrees to `{0, 1, 4, 12}` on 32.
  The kernel runs the search in about a minute and a half.
- A nerve isomorphism renames the notes of each chord of the cover. From a chord to its neighbours,
  the renamings keep the numbers of walks of one and two steps between two notes, and fit together
  on the rings of six (`TetradNames.lean`, `steady`). Both conditions depend on the equalities only,
  so they are tried on the model. In 146 models only the identity is left, and an affine map sends
  one chord onto the other (`settled_of_steady`).
- The 31 models left are in `TetradFamilies.lean`. In 17 of them two notes are half the note clock
  apart and only these two can exchange their names. In 3 the chord has a period. In 6 it has the
  three thirds of the note clock, or three of its quarters, and the fourth note keeps its name, so
  the steps along that note give the affine map. The last 5 are small models such as `{0, 1, 2, 4}`
  on 7 degrees: two chords with the same one are multiples of two intervals of the same order.
- On `n = 8k` degrees, `{0, k, 2k, 5k}` and `{0, k, 3k, 4k}` have isomorphic nerves and are not
  affinely equivalent (`not_tetradNerveConverse`).

Where 8 comes in: with two notes half the note clock apart, in `{0, h, b, c}`, the nerve gives the
images of `b` and `c` only up to adding `h` (`TetradHalf.lean`, `affineEquiv_or_halfTwins`). The
walks on `b` and `c` close after as many steps as the order of `c - b`, which settles the choice
unless 8 divides `n` (`exists_unit_lift`). Conversely, move by `h` one chord out of two along the
steps of `c - b`: this is an isomorphism onto the nerve of the twin (`HalfTwins.nerveIso`).

Chords that repeat when shifted are settled on every number of degrees, also the multiples of 8
(`TetradPeriodic.lean`, `settled_of_period`). Up to a transposition such a chord is `{0, h, b, b + h}`,
with `h` half the note clock. The nerve keeps the number of degrees that can be reached from 0, and
this number gives `b` up to a unit and up to `h`.

B. Wiedemann and M. E. Zieve ("Equivalence of sparse circulants: the bipartite Ádám problem",
arXiv:0706.1567, Theorem 7.2, p. 16) prove the theorem for four notes when every prime factor of the
number of degrees is large enough, through vanishing sums of roots of unity. No other proof for four
notes was found (searched in December 2026).

On 12 degrees there are exactly 21 affine classes of four-note chords (`TetradTwelve.lean`,
`tetradReps`, `tetrad_cover`, `tetradReps_pairwise`), 18 with no period.

Computed, not proved (Python, not committed):

- For 5 to 17 degrees the only pairs of four-note chords with isomorphic nerves that are not
  affinely equivalent are on 8 and 16 degrees, as the theorem says.
- On 12 degrees, counts of shared degrees on up to five blocks at a time leave one pair of classes
  together, `{0, 1, 4, 7}` and `{0, 1, 3, 9}`. In the first cover the blocks sharing no degree with
  a given one are a whole tone away and close into two rings of six; in the second they are a
  fourth away and form one ring of twelve. This is the same phenomenon as on 44 degrees above.
- The route of the triad theorem (the lattice wound onto the note clock) does not carry over
  cheaply: the lattice is of rank 3, every four-note chord on 12 degrees has a vanishing vector
  of squared length at most 8 where the directions have squared length 2, and the degenerate
  families are many.
- For five notes on 12 degrees the numbers of chords reached in two or three steps leave two pairs of
  classes together among the 25 with no period; more invariants are needed there.

### Chords of any size

The proof of Koike and Kovács rests on classifications of symmetric graphs (edge-transitive
bicirculants, arc-transitive dihedrants of valency 4) that no Lean library holds. Another route,
for chords of any size with no period (`HexRigidity.lean`, `NoteCounts.lean`): a nerve isomorphism
renames the notes of each chord of the cover, and if the renaming is the same on all the chords
that can be joined, an affine map sends one chord onto the other (`affineEquiv_of_rename_const`).
**Proved here**, three cases where it is the same:

- `affineEquiv_of_nerveIso_hexRigid`: in every ring of six of the cover, opposite steps use the
  same note. This is the general position.
- `affineEquiv_of_nerveIso_noteCount`: the numbers of closed walks through each note
  (`noteCount`) tell the notes of the chord apart. The dominant seventh on 31 degrees is an
  example; on 31 degrees, a prime, `affineEquiv_of_nerveIso_prime` settles every chord anyway.
- `affineEquiv_of_nerveIso_pairRigid` (`PairCounts.lean`): no permutation of the notes that leaves
  one in place, other than the identity, keeps the numbers of walks between two notes
  (`PairRigid`). This takes in symmetric chords, such as the minor seventh on 31 degrees, where the
  symmetry leaves no note in place.

- `affineEquiv_of_nerveIso_ringRigid` (`RingRigidity.lean`), a fourth case that joins the first and
  the third: opposite steps use the same note in the rings of six whose opposite steps have the same
  numbers of closed walks and whose opposite corners have the same numbers of walks between their
  two notes (`RingRigid`). A nerve isomorphism sends each ring it uses to such a ring.

**Proved here: chords of any size on a prime number of degrees** (`PrimeChords.lean`,
`affineEquiv_of_nerveIso_prime`), from a theorem of PaperLib. The graph that joins the chords of the
cover to their degrees is a Cayley graph of the dihedral group: the rotations are the degrees and
the reflections are the chords. L. Babai (Acta Math. Acad. Sci. Hungar. 29 (1977), 329–336,
doi:10.1007/BF01895854) proved that for a prime `p` two isomorphic Cayley graphs of the dihedral
group of order `2p` differ by an automorphism of the group, and PaperLib has it as
`DihedralGroup.isDCIGroup_of_prime`. On the reflections such an automorphism is an affine map.
PaperLib also has Babai's criterion for any finite group
(`Group.isDCIGroup_iff_forall_conj_leftMulSubgroup`) and Schur rings (`Algebra/SchurRing`).

## The category of chords

`MusicConjectures/Chords/CoverCategory.lean` (P, Definition 5.2 and Proposition 5.3, p. 44). The category
with chords as objects and affine maps sending one chord into another as morphisms; isomorphic
objects are the affinely equivalent chords (`nonempty_iso_iff_affineEquiv`). P's Proposition 5.3,
that a morphism induces a well-defined bijection between the chords of the two covers, fails as
printed when a chord has a period (`not_wellDefined_four`, `not_injective_four`); it holds for
primitive covers (`Chord.Hom.translate_eq_of_translate_eq`, `Chord.Hom.translate_injective`).

`MusicConjectures/Chords/CoverFibration.lean` (ours; P does not state it). Forgetting the chords
is a functor `toAff` to the group of affine maps of the degrees, seen as a category with one
object. It is a Grothendieck opfibration and a Grothendieck fibration (`toAff_isOpfibered` with
PaperLib's `Functor.IsOpfibered`, `toAff_isFibered` with Mathlib's `Functor.IsFibered`): the
cocartesian lift of a map `g` at a chord `A` is the map onto the image `g(A)`, the cartesian
lift at `B` is the map from the preimage `g⁻¹(B)`. The fibre is the chords ordered by inclusion
(`nonempty_hom_over_id_iff`), and a morphism is cocartesian exactly when it is onto its target
(`isCocartesian_iff_image_eq`). The triad theorem reads: two triads are isomorphic in the
category exactly when their nerves are isomorphic (`nerveIso_iff_nonempty_iso_triad`). Both lifts
exist because every affine map is invertible; nothing here uses the size of the chords.

## Betti numbers of the two triad nerves on 7 degrees

`MusicConjectures/Chords/NerveBetti.lean` (S, §4, pp. 11–14). With PaperLib's nerve and its simplicial
Betti numbers over any division ring: the nerve of the seven stacked-third triads has Betti numbers
1, 1, 0 (`betti_tertian`: one piece, one loop), the nerve of the cover of `{0, 1, 3}` has 1, 8, 0
(`betti_cluster`). Three PaperLib statements carry the proof: a connected 1-skeleton gives
`b₀ = 1`; the top Betti number is the dimension of the kernel of the boundary map, which is zero
here because every triangle has an edge in no other triangle (`ker_boundary_eq_bot_of_free`,
`free_edge_seven`); the Euler–Poincaré formula then gives `b₁` from the face counts 7, 14, 7 and
7, 21, 7. The two nerves are therefore told apart by `b₁` alone.

## Cadential sets

`MusicConjectures/Harmony/CadentialSets.lean` (P, Definition 5.3, p. 51; Proposition 5.4, p. 52; Example
5.3, pp. 52–53). `IsCadential` on `keyChords`, `IsCadential.shift` (a cadential set moved to another
key stays cadential), and a reading on the degrees that the kernel can compute
(`isCadential_image_iff`). A major key has 5 minimal cadential sets of triads in thirds and 3 of
chords in fourths, on 12, 19, 24 and 31 notes alike.

Why the counts agree (`CadentialFifths.lean`, ours): with tones of `a` steps and semitones of `b`, the major
scale is seven fifths in a row, so the keys that hold a chord are neighbours on the line of fifths. F and Dm
leave the flat side open, G and Em the sharp side, C and Am both, B° neither. So the key is settled by B°, or
by one chord of the first pair with one of the second: 1 + 2 × 2. This holds in every tuning except when `b = a`
(seven equal steps) and `b = 2a` (the diminished triad divides the octave in three); for the chords in
fourths, except when `b = a` and `b = 3a`. Any tuning whose semitone is smaller than its tone has 5 and 3
(`card_minimalCadential_of_lt`).

With the 12 harmonic minor keys added to the 12 major ones (`SettlingKeys.lean`): 7 minimal sets of
triads settle a major key and 14 a harmonic minor one; 13 and 9 with seventh chords. The diminished
triad and the seventh chord on the fifth degree settle a major key alone among the major keys, and no
longer do among the 24. A key whose chords all belong to another key is never settled
(`not_settles_of_subset`).

## Scales, modes, chords, altered notes and functions in one category

P, §5 (pp. 33-69), stacks these layers by the Grothendieck construction. `HarmonicVocabulary.lean` has
the whole stack for scales of `d` degrees on `N` notes, built on Mathlib's construction. Four points
of the source had to be repaired:

- **The maps between scales lose the degrees** (p. 33, formula 12 p. 19). Three sharp alterations in a
  row bring C major back to the same notes with C moved to D, D to E, and so on
  (`AlteredScales.sharp_three_cMajor`): the map is the identity, the shift of the modes is not.
  Repaired by keeping the degrees; an alteration then extends in exactly one way to every key and
  every mode (`existsUnique_alteration`).
- **The families of alterations carried to another scale** (Definition 5.4 p. 54, formula 21 p. 57)
  contain the identity only when the change of scale was in the family (`id_mem_transport_iff`).
  Repaired by not asking for the identity.
- **The functions of new altered chords** (p. 68) depend on whether one changes scale in one step or
  in two (`extendPrinted_comp_ne`). Repaired by keeping the function of each chord apart from those
  of its alterations (`Functions`).
- **The bijection between the chords of two covers** (formula 25, p. 64) fails for the chord of all
  seven degrees, whose cover is a single chord (`card_orbitCover_full_seven`). Repaired by naming a
  chord by its degree (`degreeFunctor`).

`secondary_dominant` is his Example 5.4 (p. 56): raising F in C major turns D minor into D major, a
chord of G major.

The minimal cadential sets are a functor on the keys and the transpositions (§5.3.4,
`CadentialFunctor.lean`), and the maps between chord types do not carry them (his Example 5.3, p. 52,
`quartal_not_cadential`, in every tuning of the major scale). The stack restricts to a choice of modes, such as major and minor
(§5.3.3.1, `selectedFunctor` in `ModalSystems.lean`).

## Lowering and raising notes: the order of scales

P, §3.3 (pp. 14-25), in `DeformationOrder.lean`. His statements hold as printed: sharp deformations are the
flat ones in the reversed order (`gamma`, Proposition 3.1, p. 17), and going to the parallel minor comes back
after 28 times (`addOrderOf_parallelMinor`, Example 3.2, p. 19). He leaves the deformations without a
composition (p. 20), and two in a row need not make one: Lydian to Ionian and Ionian to Locrian do, Lydian to
Locrian does not (`not_flat_lydian_locrian`). **Proved here, not in the source**: with the notes written on an
endless keyboard, the scales reached by lowering notes one at a time are exactly the scales that are nowhere
higher (`Scale.reflTransGen_lowerOne_iff`), so the arrows compose to an order. Any two scales with as many notes
are joined by lowering then raising single notes (`Scale.connected`). Both ask that the scale leaves out some
note. Of the 32 flat deformations of the major scale, 6 (the trivial one included) give a major scale again, one
flat of the key signature at a time (`flat_major_iff`).

Computed, not proved: his Figure 3 (p. 24), the scales of 7 notes with no step above three semitones, has 38
scales up to transposition, joined in 117 pairs, and is connected with those scales alone.

## Harmonic practices

P, §6 (pp. 69-106), adds the chords in use, their functions and a grammar, for any scale and any chord
type. `HarmonicPractice.lean` and `PracticeMorphism.lean` check these steps:

- **The vocabulary is a disjoint union over the keys** (formula 29, p. 71), so no chord belongs to two
  keys and there is no pivot chord (`sigma_pivot`). Formula 36 (p. 81) needs them. Repaired by
  comparing chords as sets of notes.
- **A chord read as a new tonic is said to fix the new key** (p. 87). It does exactly when no
  transposition fixes the tonic chord (`existsUnique_key_iff`). It holds for the triads of the major
  scale, and fails for the mode on the third degree of harmonic minor, whose augmented tonic triad
  fits three keys (`three_keys_augmented`).
- **Functions are given to pairs of an alteration and a degree** (formula 32, p. 76), then read on the
  chords (p. 86). Two pairs can give one chord (`fifth_chord_two_alterations`), so the functions have
  to agree on them.
- **Combining two changes of system** (Definitions 6.7 and 6.8, pp. 94-97): the source does not say how
  the rotations combine. Adding them fails (`not_modeMap_add`); `modeMap_comp` gives the rotation that
  works. With it, the scale types with a chord type and a choice of modes form a category
  (`ModalSystems.lean`).
- **Progressions carry over.** A morphism of practices sends every progression of the first to a
  progression of the second (`Practice.Morphism.generates`), for phrases, regions, functions and
  chords. Secondary chords are outside it, and the example of the source shows why
  (`secondary_not_carried`).
- **Secondary chords and modulations carry over under one more condition** (`PracticeModulation.lean`,
  `KeyedPractice.Morphism.generates`): when a chord of a key is the tonic chord of another key, its
  image is the tonic chord of the image of that key. Transposing satisfies it (`transposeMorphism`).
  The definition of morphisms in the source does not ask for it.

- **Harmonic practices form a category, and the progressions they allow are a functor on it**
  (`PracticeCategory.lean`, `progressions`).
- **Altered chords in the grammar** (`AlteredPractice.lean`): `System.practice` builds the practice from
  the modes, the chord type, the alterations and the functions, with chords as sets of notes. It is
  the same in every key (`System.sameInEveryKey`). For the major and minor modes with the alterations
  of his Example 6.1 (p. 72), it allows A, D, G, C in C major, all four major
  (`secondary_dominant_allowed`).

- **From a map of the degrees to a morphism of practices** (`SystemMorphism.lean`): a map of the modes,
  tonics, altered degrees and functions that passes finite checks on one key gives his morphism of
  practices (`System.Hom.inside`), and the one that also carries secondary chords, modulations and
  pieces when it respects the tonic chords (`System.Hom.toMorphism`).
- **His Example 6.9** (pp. 101-106), from major and minor to two modes of melodic minor: all his
  checks hold (`melodicHom`), and the condition on tonic chords fails
  (`not_homeCompatible_melodicHom`).
- **His Example 6.6** (pp. 90-92): the progression of his Figure 19 is allowed
  (`variations_allowed`), without the tenths he adds to two chords.

A phrase may split into phrases, and a piece is one or more phrases in a row, each in its own key
(p. 83, `KeyedPractice.pieces`); morphisms carry pieces too. The expansions of a region (formula 42,
p. 85) are repaired in `FunctionalExpansion.lean`.

## The neutral scale between major and minor

`MusicConjectures/Microtonal/NeutralDeformation.lean` (P, Definition 3.1, p. 15). On 24 notes the heptatonic
neutral scale is halfway between the major scale and its parallel minor, degree by degree
(`neutral_halfway`), each half a flat deformation; lowering only the third and seventh gives the
fundamental scale of Arab theory. The neutral key has three minimal cadential sets of triads: the
two triads with a 13-step fifth, each alone, and the neutral triads on the fourth and fifth degrees
together (`minimalCadential_neutral`). The order of all deformations is above, under "Lowering and raising notes".

## A Tonnetz for 24 notes

`MusicConjectures/Microtonal/HalfTonnetz.lean`. Major and minor triads on 24 notes give two tori, the neutral
triad a strip. Asking instead for a lattice that holds the 12-note Tonnetz at double size forces
the steps to be half a fifth and half a major third: 7 or 19, and 4 or 16 (`halves`). With the
smallest steps the three directions are the whole tone 4, the neutral second 3 and the neutral
third 7: one torus on all 24 notes, 72 edges, 48 triangles `{x, x+4, x+7}` and `{x, x+3, x+7}`
(`torus_twentyFour`). Every major and minor triad is a triangle of side two
(`major_minor_double`, with `up_double`, `down_double`), the
neutral triad three notes in a row (`neutral_is_line`), the heptatonic neutral scale seven notes in
a row (`neutralScale_is_row`). Not done: the chord complex of this torus through `OrbitCover.coverRel`.

**In every tuning** (`Microtonal/HalfTonnetzGeneral.lean`; ours, no source found). Take `m` notes, a major
third of `T` steps and a minor third of `M`.

- **`m` odd** (19, 31): every interval has exactly one half in the tuning (`exists_unique_half`), so the
  half-size Tonnetz is already there. On 31 notes its steps are 5 and 4, and their sum is the neutral third
  9, half the fifth 18 (`thirtyOne`). On 19 notes they are 3 and 12, so it exists but is spread out.
- **`2 m` notes**: the thirds become `2 T` and `2 M`, and their halves are `T` or `T + m`, `M` or `M + m`
  (`double_eq_iff`). So the half-size Tonnetz has the old step numbers, read on a note clock twice as long:
  4, 3 and 7 on 24 notes. The lattice reaches all the notes unless both steps are even
  (`half_reaches_iff`): the four choices work when `m` is even, three of them when `m` is odd, and the
  fourth is the old Tonnetz again.
- It is a torus as soon as the old one is: `n` notes, `3 n` edges, `2 n` triangles, two on each edge
  (`card_triangles_general`, `card_edges_general`, `two_triangles_on_edge`, `SixNeighbours.of_cast`).
- Doubling every interval turns it into the old Tonnetz (`image_double`). The heptatonic neutral scale,
  played twice as wide, is a major scale (`neutralScale_double`).
- With `k` times as many notes, the lattice of `a ≡ T` and `b ≡ M` modulo `m` reaches everything
  exactly when no prime factor of `k` divides both steps (`fine_reaches_iff`).

## The converse of the nerve theorem

The faces of the nerve are the sets of chords inside a translate of `-A`
(`OrbitCover.isFace_iff_subset`), so an isomorphism of nerves is an isomorphism of two set systems
that both have the rotation of `ZMod n` as an automorphism. P. P. Pálfy, *Isomorphism problem for
relational structures with a cyclic automorphism*, European J. Combin. 8 (1987), 35–43,
doi:10.1016/S0195-6698(87)80018-5, Theorem A: every such isomorphism can be replaced by
multiplication by a unit exactly when `gcd n (φ n) = 1` or `n = 4`. So the converse holds on 7, 19
and 31 degrees for every chord. On 12 and 24 degrees the theorem does not decide it for chord
covers.

Computed, not proved (brute force in Python, not committed): no counterexample among chords with
`gcd n k = 1` for `n ≤ 11`; the only counterexample for `n ≤ 11` is the one on 8 degrees.

**Infinite families, in a preprint.** H. C. Jung, *Affinely inequivalent primitive orbit covers with isomorphic
nerves*, doi:10.5281/zenodo.24981754 (v1.0.1, 9 December 2026), not refereed, claims two families of pairs of chords
with isomorphic nerves and no affine map between them: `4t - 1` notes on `8t` degrees for every `t ≥ 2` (Theorem 1,
p. 3), and `m + 2` notes on `m³` degrees for every odd `m ≥ 3`, so 5 notes on 27 (Theorem 2, p. 5). They are further
counterexamples to the "only if" of Flieder's Corollary 4.1, which already fails on 8 degrees here.

## Open here

- The converse repaired: it holds on every number of degrees when the isomorphism respects
  transposition (`affineEquiv_of_nerveIso_step`).
- **Triads: known.** The nerve of the cover of `A` is the incidence structure of the translates of
  `-A`, that is the bipartite graph of a 0–1 circulant matrix (a cyclic Haar graph). For sets of at
  most three elements, isomorphic graphs force `B = c A + d`: D. Wiedemann and M. E. Zieve,
  "Equivalence of sparse circulants: the bipartite Ádám problem", arXiv:0706.1567, Theorem 1.1
  (p. 2; the equivalence `A = P B Q` there keeps rows and columns apart, as a nerve isomorphism
  does). The same paper has counterexamples for every larger size, and proves sizes 4 and 5 when
  all prime factors of `n` are large (§7, Theorem 7.2).
  So the converse holds for triads on every number of degrees. For four notes it fails exactly when
  8 divides the number of degrees (proved here, `tetradNerveConverse_iff`): H. Koike and I. Kovács, "Isomorphic tetravalent cyclic Haar
  graphs", Ars Math. Contemp. 7 (2014), 215–235, arXiv:1212.3208, Theorem 1.1 and the Remark
  after it (p. 2 of the arXiv version; for connected graphs, and for graph isomorphisms that may
  exchange the two sides, which changes nothing here since `-S` is an affine image of `S`). Our searches agree: no failure for triads on 3 to 12, 16, 19 and 24 degrees,
  failures for four notes on 8, 16 and 24 and none on 12. In Lean: `nerveIso_iff_blocks` (a nerve isomorphism of two chords of
  the same size is exactly their condition (2)), and the statement `TriadNerveConverse n`, proved
  for every `n` by another route (`triadNerveConverse`, section "The triad theorem by the
  rigidity of the Tonnetz" above). Their proof of (4) ⇒ (1) has three parts. The eigenvalues of
  the autocorrelation matrix (their §2; Mathlib has circulant matrices and the Fourier transform on
  `ZMod n`). Mann's theorem on minimal vanishing sums of roots of unity (their Lemma 5.1): this is
  in PaperLib, `rootsOfUnity.mann_minimalVanishingSum_pow_eq_one` with the decomposition into
  minimal blocks and `not_minimalVanishingSum_unit_four`, in
  `PaperLib.RingTheory.RootsOfUnity.MinimalVanishingSum`; the two refinements of their lemma (a
  sum of prime length, and of length one more than a prime) are not. And a case analysis on sums
  of twelve roots of unity (their §6) with an elementary lemma on triangles (Proposition 4.2),
  which is in no library. Not formalised here.
- The converse on 24 notes fails for a primitive cover: `nerveIso_twentyFour`,
  `not_affineEquiv_twentyFour` (chords of 5 notes; a search finds 9 such pairs among the 294 affine
  classes of 5-note chords). On 12 notes a search over chords of 3 to 7 notes finds no
  counterexample; that is computed, not proved in Lean. Chords of 7 notes on 24 were not searched.
- **Every chord at once: BCI note clocks.** For which `n` does the nerve fix every chord, of every
  size? This is the BCI property of `ZMod n`; see [`bci-note-clocks.md`](bci-note-clocks.md)
  (`MusicConjectures/Chords/BCINoteClocks.lean`): computed for every `n ≤ 30` (on 12 notes, every
  size of chord: yes; on 18 notes: no, by a pair of chords of five notes), with our conjecture for
  every `n`.
- Betti numbers of the two nerves on 7 degrees (one loop, eight loops) with PaperLib's
  `AbstractSimplicialComplex.bettiNumber`.
- The nerve of the 24 major and minor triads against the Tonnetz, through PaperLib's Dowker
  theorem (C. H. Dowker, *Homology groups of relations*, Annals of Math. 56 (1952), 84–95,
  doi:10.2307/1969768).
