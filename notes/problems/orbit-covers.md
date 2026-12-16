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
| Five kinds of triad on 7 degrees up to translation | S Thm 3.1, p. 10 | `card_translationClasses_seven` | proved |
| Two kinds up to affine maps | S Thm 4.1, p. 14 | `card_affineClasses_seven` | proved |
| Faces of the two nerves: 7, 14, 7 and 7, 21, 7 | S p. 11 | `faceCount_tertian`, `faceCount_cluster` | proved |
| The second kind is the Fano plane | S p. 11 | `cluster_eq_translate_paley` (with PaperLib's `paleySevenDiffSet`) | proved |
| Affinely equivalent chords have isomorphic nerves | S Cor. 4.1; P Thm 4.1, p. 32 | `AffineEquiv.nerveIso` | proved, every `n` |
| Isomorphic nerves force affinely equivalent chords | same | `nerveIso_iff_affineEquiv_seven`; `nerveIso_eight`, `not_affineEquiv_eight` | proved for triads on 7 degrees; false on 8 degrees |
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

PaperLib's necklaces: `ChordTypeCount.lean` proves that for `k` coprime to `n` the chord types
number `n.choose k / n` (`card_chordTypes_mul`) and that PaperLib's aperiodic necklaces of weight
`k` number the same (`card_aperiodic_necklaces_mul`). The bijection between the two (words are
indexed by `Fin n`, ours by `ZMod n`) and the count when `k` and `n` share a factor are not done.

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
  this covers `{0, 1, 2}`, `{0, 2, 4}`, `{0, 3, 6}` and `{0, 4, 8}`
  (`affineEquiv_of_nerveIso_twelve`).
- **4: two notes half the note clock apart, `{0, h, b}`. Proved**
  (`MusicConjectures/Chords/TriadHalf.lean`, `affineEquiv_of_nerveIso_half`). The chords `x` and
  `x + h` share two degrees. Two chords of the second cover sharing two degrees make the second
  triad equally spaced (then the theorem for that family applies to it) or make it contain `h`
  too (`two_shifts_strong`). `h` is a multiple of `b` or of `b + h` (`half_mem_zmultiples`), so
  both triads can be written on a line; the third notes then have the same order, and the
  invertible factor between them keeps `h`. On 12 notes: every triad with a tritone
  (`affineEquiv_of_nerveIso_tritone_twelve`).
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
arXiv:1212.3208, Theorem 1.1, p. 2, for connected graphs). **Proved here, for every number of
degrees** (`TetradNerve.lean`, `tetradNerveConverse_iff`), not by their route through automorphism
groups, where one case rests on a classification of symmetric graphs (§4). The proof goes through
the equalities between sums of three notes:

- An equality between two sums of three notes is a linear relation between the three intervals of
  the chord, and there are 73 of them up to sign. `TetradPatterns.lean` searches all the ways they
  can hold together (`exists_pattern`). Either the intervals are all multiples of one step that has
  at most 27 multiples, or the chord has the equalities of one of 63 models, from `{0, 1, 2, 3}` on
  13 degrees to `{0, 1, 4, 12}` on 32. The kernel runs the search in about a minute.
- The numbers of walks of one and two steps and the rings of six depend on these equalities only.
  Each model passes the third or the fourth test below, or has one of nine special forms, and each
  form is settled by its own theorem (`TetradModels.lean`, `patterns_check`,
  `settled_of_samePattern`).
- The chords on at most 27 equally spaced degrees come from a finite check (`TetradTo27.lean`) and
  `settled_spread` (`settled_of_fewNotes`).
- On `n = 8k` degrees, `{0, k, 2k, 5k}` and `{0, k, 3k, 4k}` have isomorphic nerves and are not
  affinely equivalent (`not_tetradNerveConverse`).

The finite check compares two counts. They are read on the walks from chord to chord in the cover,
for each number of steps: the number of closed walks, and for each interval the number of walks over
it together with the subgroup generated by all the intervals that have as many walks (`walkKey`). A
nerve isomorphism of two chords of four notes with no period keeps both, on any number of degrees
(`walkKey_eq_of_nerveIso`). The subgroups matter: on 44 degrees `{0, 1, 11, 33}` and `{0, 1, 12, 23}`
have the same numbers of walks up to a renaming of the intervals, for the 10 lengths tried
(computed), and the subgroups tell them apart.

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

### Towards every number of degrees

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
  example (`affineEquiv_of_nerveIso_seventh_thirtyOne`).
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

Computed, not proved (Python, not committed): for 5 to 44 degrees, the multiples of 8 left out, the
first and third cases together cover 1796 of the 2056 affine classes of four-note chords. The
chords left have a period, or a symmetry that leaves a note in place, or numbers of walks that
behave as if they had one (often with two notes half the note clock apart).

With the fourth case, walks of two steps leave no chord on the primes from 29 to 53. On numbers of
degrees with a small prime factor some chords are left whatever the length of the walks (6 steps at
most were tried): on 50 degrees 19 classes of 254, on 35 degrees 4 of 76. Many have two notes half
the note clock apart, or a third of it.

**Proved here: a finite check for each number of degrees** (`TetradClasses.lean`,
`tetradNerveConverse_of_classes`, and `TetradCounts.lean`, `tetradNerveConverse_of_counts`): a chord
is brought to `{0, g, b, c}` with `g` in a short list, the numbers of walks settle most of them, and
the classes left have a period or are told apart by the two counts above. It is run on the numbers
of degrees up to 27 that are neither prime nor multiples of 8 (`TetradTo27.lean`). Computed, not
proved: walks of 7 steps at most are enough for the two counts up to 52 degrees too.

The theorems below hold on infinitely many numbers of degrees. They settle the special forms.

**Proved here: chords with two notes half the note clock apart** (`TetradHalf.lean`,
`affineEquiv_of_nerveIso_tetrad_half`), on `n = 2h` degrees with 8 not dividing `n`, for a chord
`{0, h, b, c}` in which `h` is the only interval that occurs twice and `4 (c - b)` is not 0. A nerve
isomorphism then keeps the pairs `x`, `x + h`, of degrees and of chords, so only the notes `0` and
`h` can exchange their names. This gives the images of `b` and `c` up to adding `h`. Adding `h` to
the chord moves both at once and adding `h` to the multiplier can move `c - b`, so at most one
choice remains, between `c - b` and `c - b + h`. The walks that only use the notes `b` and `c` close
after as many steps as the order of `c - b`, and these two orders differ when the choice matters,
unless 8 divides `n` (`exists_unit_lift`). This is where the exception in the theorem of Koike and
Kovács comes from, for these chords.

Computed (Python, not committed): for even `n` from 6 to 72 the class of the triad `{0, b, c}` modulo
`h`, with its note `0` marked, and the order of `c - b` determine the chord exactly when 8 does not
divide `n`. This covers the half chords left out above too, where a nerve isomorphism is not yet
known to keep the pairs. On the composite `n` up to 45 not divisible by 8, the criteria with walks of
6 steps at most leave 212 classes with no period out of 1901. This theorem settles 66 of them.
`affineEquiv_of_nerveIso_tetrad_half_walks` asks less: the numbers of walks must tell `h` from the
other intervals. It settles 24 more (walks of 8 steps at most). Of the 122 left, 22 have two notes
half the note clock apart, 66 have two notes a third of it apart and 34 are others. Of the 22, 6
have `4 (c - b) = 0`, and in the 16 others walks of 8 steps do not tell `h` from another interval.

**Proved here: chords that contain all three thirds of the note clock** (`TetradThird.lean`,
`settled_triangle`): on `n = 3t` degrees, for every `n`, the nerve determines `{0, t, 2t, c}`. Three
chords of its cover have three degrees in common, and in a chord with no period this only happens
with thirds (`three_shifts`), so a nerve isomorphism keeps them. The note `c` then keeps its name
everywhere. This settles 21 of the 66 classes with two notes a third of the note clock apart, and
leaves 101 classes on the composite `n` up to 45. In 42 of the other 45, walks of 8 steps at most
tell the third from the other intervals (computed, not proved).

**Proved here: chords with one pair of notes a third of the note clock apart**
(`TetradThirdPair.lean`, `affineEquiv_of_nerveIso_thirdPair`): on `n = 3t` degrees, for every `n`, the
nerve determines `{0, t, b, c}` when the chord has no period, the numbers of walks tell `t` and `-t`
from the other intervals, at most two pairs of notes are `t` apart, and neither `2 (c - b)` nor
`3 (c - b)` is 0. A nerve isomorphism sends thirds to thirds and keeps or reverses their direction,
in the same way in all the chords that can be reached. So the renaming of the notes is constant.
Folding the note clock in three and counting the steps of `c - b` is not enough here: up to three
classes have the same fold and the same count.

**Proved here: from a small note clock to its multiples** (`TetradSubgroup.lean`, `settled_spread`):
if the nerve determines a chord of four notes `A` on `m` degrees, with 0 in `A`, and moves by the
notes of `A` reach every degree, it determines the chord `k A` on `k m` degrees. A nerve isomorphism restricts to the degrees that can be reached
from 0, and a unit of `m` degrees is the remainder of a unit of `k m` degrees. For example
`{0, 5, 10, 15}` on 25 degrees follows from `{0, 1, 2, 3}` on 5.

**Proved here: chords that repeat when shifted** (`TetradPeriodic.lean`, `settled_of_period`): on
every number of degrees, also the multiples of 8, the nerve determines a chord of four notes that a
transposition other than 0 leaves in place. Up to a transposition it is `{0, h, b, b + h}`, with `h`
half the note clock. The nerve keeps the number of degrees that can be reached from 0, and this
number gives `b` up to a unit and up to `h`.

Computed (Python, not committed), counting each class under the theorems on chords above and not the
finite check: on the composite `n` from 6 to 45 not divisible by 8, 35 of the 1901 classes are left.

Computed (Python, not committed): the symmetries of the cover that fix a chord exchange its notes.
In the 35 classes left, all four notes are exchanged in 14, three in 9, two pairs in 4, one pair in
5 and none in 3. These are the cases of the proof of Koike and Kovács (§4, pp. 15–19).

Computed (Python, not committed), for the numbers of degrees from 49 to 120 that are neither prime
nor multiples of 8: the classes left by the theorems on chords above form four families. With `k` the
quarter of the note clock: three notes on `0, k, 2k, 3k` and one other note (3 classes on each such
number of degrees), and `{0, 1, k, 2k + 1}`. With `k` the fifth: two pairs of notes, `k` apart and
`2k` apart. With `k` the seventh: three notes such as `0, k, 3k` (the Fano plane) and one other note
(3 classes). In each family the degrees and the chords fall into layers, one for each coset of the
subgroup of order 4, 5 or 7, and a nerve isomorphism on one layer should determine the next.

**Proved here: the four families**, for every number of degrees, also the multiples of 8 except for
the second one. `s` is the other note, or the interval between the two pairs. `CoverLayers.lean`
shows that a nerve isomorphism keeps the layers.

- Three quarters and one other note, when `8 s` is not 0 (`TetradQuarter.lean`,
  `settled_three_quarters`). The argument holds for a subgroup of at least four elements without its
  zero and one more note, whatever the size of the chord (`affineEquiv_of_nerveIso_punctured`).
- Two notes half the note clock apart and two notes a quarter apart, when the quarter is odd (so 8
  does not divide the number of degrees) and `8 s` is not 0 (`settled_half_and_quarter`).
- Two notes a fifth apart and two notes two fifths apart, when `10 s` and `15 s` are not 0
  (`TetradFifth.lean`, `settled_pairs_of_fifths`).
- Three notes `0, k, 3k` on the sevenths and one other note, when `14 s` and `21 s` are not 0
  (`TetradSeventh.lean`, `settled_line_of_sevenths`).

When one of these multiples is 0, the chord lives on at most 21 equally spaced degrees.

**Proved here: a third and two notes in line with it** (`TetradThirdLine.lean`,
`settled_third_line`): on `n = 3t` degrees, the chord `{0, t, x, -2x}`, when `12 x` and `18 x` are not
0. Walks of one and two steps do not tell `t` from `2x` and `2x + t`. Call two degrees near when they
have the numbers of walks of a third: two degrees a third apart have three common near degrees, the
other near pairs have at most two, so a nerve isomorphism still sends thirds to thirds.

Open: the theorem for four notes on the numbers of degrees from 49 on that are not prime, that 8 does
not divide and that have a prime factor up to 23. The finite check can be run on each of them, but
that does not give all of them. There the relations between the notes are no longer those of a chord
of integers, because an interval can vanish when it is multiplied by a small number.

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
chords in fourths, on 12, 19, 24 and 31 notes alike. Not done: why the counts agree (the proof is
one computation per note clock), and P's remark that cover morphisms do not carry cadential sets.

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
`quartal_not_cadential`). The stack restricts to a choice of modes, such as major and minor
(§5.3.3.1, `selectedFunctor` in `ModalSystems.lean`).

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
together (`minimalCadential_neutral`). Not done: P's order and quiver on deformations (§3.3.1–3.3.3).

## A Tonnetz for 24 notes

`MusicConjectures/Microtonal/HalfTonnetz.lean`. Major and minor triads on 24 notes give two tori, the neutral
triad a strip. Asking instead for a lattice that holds the 12-note Tonnetz at double size forces
the steps to be half a fifth and half a major third: 7 or 19, and 4 or 16 (`halves`). With the
smallest steps the three directions are the whole tone 4, the neutral second 3 and the neutral
third 7: one torus on all 24 notes, 72 edges, 48 triangles `{x, x+4, x+7}` and `{x, x+3, x+7}`.
Every major and minor triad is a triangle of side two (`major_corners`, `minor_corners`), the
neutral triad three notes in a row (`neutral_is_line`), the heptatonic neutral scale seven notes in
a row (`neutralScale_is_row`). Not done: the same for 2k notes in general (halving the Tonnetz of
k notes), and the chord complex of this torus through `OrbitCover.coverRel`.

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
- Betti numbers of the two nerves on 7 degrees (one loop, eight loops) with PaperLib's
  `AbstractSimplicialComplex.bettiNumber`.
- The nerve of the 24 major and minor triads against the Tonnetz, through PaperLib's Dowker
  theorem (C. H. Dowker, *Homology groups of relations*, Annals of Math. 56 (1952), 84–95,
  doi:10.2307/1969768).
