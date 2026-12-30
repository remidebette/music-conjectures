# Which note clocks let the shared-note web fix every chord (BCI note clocks)

Our own question, not on Left to Solve. The proof:
[`bci-cyclic-step.md`](bci-cyclic-step.md). Lean: `MusicConjectures/Chords/BCI*.lean`. Computation: `scripts/bci_note_clocks.js`,
`scripts/bci_families.js`. A guide for an outside reader: [`bci-readers-guide.md`](bci-readers-guide.md). Learning path: [`../learning/bci-note-clocks.md`](../learning/bci-note-clocks.md).
Music: [`../music-anchors/bci-note-clocks.md`](../music-anchors/bci-note-clocks.md).

## Status

**Our conjecture** (`BCINoteClockConjecture`): `ZMod n` is BCI exactly when `n = 9`, or `n` is `k`, `2 k` or `4 k` with
`k` odd and squarefree. It is the cyclic case of Dobson and Robson's Problem 2.13, and the BCI analogue of
Muzychuk's theorem on CI note clocks (section "What is known").

| part | state |
|---|---|
| "only if" | proved in Lean (`IsBCI.eq_nine_or_exists`) |
| "if", all the numbers up to 300, and infinite families (`p`, `2 p`, `4 p`, `p q`, …) | proved in Lean (`BCINumbers.lean`, `BCIFourPQ.lean`, `BCITwoTen.lean`) |
| "if", every number | proved in Lean given one published theorem, taken as a hypothesis: Theorem 1.8 (p. 593) of M. Muzychuk, "On the isomorphism problem for cyclic combinatorial objects", Discrete Math. 197/198 (1999), 589–606 (`bciNoteClockConjecture_of_minimalSolvable`) |
| "if", every number, from a more basic hypothesis | proved in Lean given the list of primitive groups with a full cycle: Theorem 1.2 (p. 160) of G. A. Jones, "Primitive permutation groups containing a cycle", Bull. Aust. Math. Soc. 89 (2014), 159–165 (`bciNoteClockConjecture_of_primitiveFullCycle`) |
| "if", every number, from published theorems on finite groups only | proved in Lean given the classification of finite simple groups, the orders of the sporadic groups, and the bound of A. Maróti, "On the orders of primitive groups", J. Algebra 258 (2002), 631–640, Theorem 1.1, for 2-transitive groups with one of eleven sporadic groups as normal subgroup (`bciNoteClockConjecture_of_classification`, `BCIChevalleyLie.lean`); from the classification alone in the separate project [`join/`](../../join/README.md) (`bciNoteClockConjecture_of_classificationStatement`), which CI does not build |
| "if", every number, with no hypothesis | open; 308 is the first number left |

What was not found in the papers below: in the "only if" half, 18; in the "if" half, `2 k` when `k` has two primes or
more, and `4 k`: 12, 20, 28, 30, 42, 44, …

## The question in plain words

Take a chord on a note clock of `n` notes and its `n` transpositions. Draw the **shared-note
web**: the transpositions in one row, the notes in another, each transposition joined to the
notes it holds. Two transpositions share a note when they meet at a note of the web. This is the
nerve of the orbit cover of [`orbit-covers.md`](orbit-covers.md), drawn as a graph (a cyclic Haar
graph, also called a bi-Cayley graph).

Transposing, inverting or multiplying a chord by a number coprime to `n` (on 12 notes: 1, 5, 7,
11, the circle of fifths) keeps the web. A note clock is **BCI** (bi-Cayley isomorphism) when
nothing else does: two chords with the same web are always such images of each other.

*Small example.* On 8 notes, `{0, 1, 2, 5}` and `{0, 1, 3, 4}` have the same web, and no
multiplication, transposition or inversion turns one into the other. So 8 is not BCI. On 12 notes
no such pair exists, for chords of any size (computed).

## What is known

Pages are those of the arXiv versions where there is one.

- A. Sattari, M. Arezoomand, M. A. Iranmanesh, "On BCI-groups and CI-groups", arXiv:2003.06624
  (2020).
  - Theorem 1 (p. 2): every BCI group is a CI group (a group where two Cayley graphs are
    isomorphic only through an automorphism; for `ZMod n`, Ádám's property).
  - Theorem 3 (p. 5), quoting M. Muzychuk (J. Combin. Theory Ser. A 72 (1995), 118–134; Discrete
    Math. 167 (1997), 497–510): `ZMod n` is CI exactly when `n` is 8, 9 or 18, or `k`, `2 k`, `4 k`
    with `k` odd and squarefree.
  - Theorem 4 (p. 5): among powers of a prime, the BCI cyclic groups have order 2, 4, 3, 9 or a
    prime `p ≥ 5`.
  - Theorem 5 (p. 8): `ZMod (2 p)` is BCI for every odd prime `p`.
  - Lemma 1 (p. 4): a characteristic subgroup of a BCI group is BCI; for `ZMod n`, every divisor
    of a BCI note clock is one.
  - Lemma 2 (p. 6): a set and its complement are BCI together.
  - Corollary 2 (c) (p. 4) leaves `ZMod 2 × ZMod 9 ≅ ZMod 18` among the possible BCI groups.
- M. Arezoomand, B. Taeri, "Isomorphisms of finite semi-Cayley graphs", Acta Math. Sin. (Engl.
  Ser.) 31 (2015), 715–730.
  - Theorem C (p. 718): a bi-Cayley graph is BCI exactly when the regular copies of the group in
    its automorphism group with the same orbits are conjugate there (with a condition on `S⁻¹`
    that holds in abelian groups); our proof uses
    the conjugacy half.
  - Example 4.5 (p. 726): over `ZMod (2 p)`, a bi-Cayley graph whose automorphism group has order
    not divisible by `p²` is BCI; they leave the general case open (p. 726).
  - Lemma 4.8 (p. 728): a bi-Cayley graph of an abelian group is a Cayley graph of the group
    generated by the translations and the swap of the two sides.
  - Corollary 4.9 (p. 728): `ZMod p`, `p` prime, and `ZMod 9` are BCI.
- W. Jin, W. Liu, "A classification of nonabelian simple 3-BCI-groups", European J. Combin. 31
  (2010), 1257–1264.
  - Lemma 2.7 (p. 1259): when `1 ∈ S`, the bi-Cayley graph of `S` is connected exactly when `S`
    generates the group.
  - Lemma 2.8 (p. 1259, proof p. 1260): two bi-Cayley graphs are isomorphic exactly when those
    on the subgroups generated by `S S⁻¹` and `T T⁻¹` are; for chords, the subgroup spanned by the
    intervals of the chord.
- T. Dobson, G. Robson, "On the BCI problem", arXiv:2411.07652 (2024).
  - p. 5: for abelian groups the BCI property and their "alternative" ABCI property agree (the
    map `(i, x) ↦ (i + 1, -x)` is an automorphism of every Haar graph of an abelian group).
  - Problem 2.13 (p. 7): determine all ABCI groups.
  - Corollary 4.24 (p. 16): in an abelian ABCI group every Sylow subgroup is cyclic or elementary
    abelian.
  - Corollary 5.9 (p. 20): for odd `n` and chords with `S = -S`, the isomorphism problem of the
    Haar graphs is solved.
- H. Koike, I. Kovács, "Isomorphic tetravalent cyclic Haar graphs", Ars Math. Contemp. 7 (2014),
  215–235, arXiv:1212.3208, Theorem 1.1 (p. 2): chords of four notes, failure exactly on the
  multiples of 8 (in Lean here: `tetradNerveConverse_iff`).
- P. P. Pálfy, "Isomorphism problem for relational structures with a cyclic automorphism",
  European J. Combin. 8 (1987), 35–43, main theorem: `ZMod n` is a CI group for every
  relational structure (any arity) exactly when `n = 4` or `gcd(n, φ(n)) = 1`. A shorter account of
  the proof: E. Dobson, "On the proof of a theorem of Pálfy", Electron. J. Combin. 13 (2006), #N16.
  **This gives the "if" half for those `n`** (15, 33, 35, 51, 65, 69, 77, 85, 87, 91, 95, …, and
  the primes), by the following step, ours as written here but immediate: the blocks of a chord
  (`blocks A`, the translates of `-A`) form a hypergraph on `ZMod n` that the translations keep,
  that is a relational structure with a cyclic automorphism; a nerve isomorphism of two chords of
  one size is an isomorphism of these hypergraphs (`NerveIso.blocks_image`); Pálfy's theorem then
  gives a multiplication `x ↦ u x` carrying one family of blocks onto the other, so `-u A` is a
  translate of `-B`, and `B` is an affine image of `A`.
- K. Koike, I. Kovács, D. Marušič, M. Muzychuk, "Cyclic groups are CI-groups for balanced
  configurations", Des. Codes Cryptogr. 87 (2019), 1227–1235, arXiv:1511.07285, main theorem
  (abstract, p. 1227): every cyclic group is BCI for chords whose differences are all distinct
  (configurations). Not for all chords.
- D. Wiedemann, M. E. Zieve, "Equivalence of sparse circulants: the bipartite Ádám problem",
  arXiv:0706.1567, Theorem 1.1 (p. 2): chords of at most three notes always (in Lean here:
  `triadNerveConverse`).
- J. Morris, "Dihedral groups of order 2pq or 2pqr are DCI", arXiv:2311.12277 (2023), Theorem
  1.2 (p. 2): for distinct odd primes `p`, `q`, `r`, the dihedral groups of order `2 p q` and
  `2 p q r` are DCI (two Cayley digraphs on the group are isomorphic only through an automorphism
  of the group). The web of a chord on `n` notes is a Cayley graph of the dihedral group of order
  `2 n` whose connection set is made of reflections, and the automorphisms of that group act on
  the reflections as `x ↦ u x + t`: so every odd `q p` and every odd `q p r` (105, 165, …) is BCI.
- I. Kovács, G. Somlai, "Dihedral groups of square-free order are DCI-groups", arXiv:2509.02778
  (2025, preprint), Theorem 1.3 (p. 2): for `n > 1` odd and squarefree the dihedral group of
  order `2 n` is DCI. By the same reflection argument as for Morris's theorem, every odd
  squarefree `n` is BCI (105, 165, 1155, …). For even `n > 2` the dihedral group is not DCI (their
  remark, p. 1); its CI property for `n` = 30 or 42 was not found, and their Section 4 assumes `n`
  odd (p. 9).
- E. Dobson, "On the Cayley isomorphism problem", Discrete Math. 247 (2002), 107–116,
  Theorem 22 (pp. 114–115): for `n = q₁ ⋯ q_s` a product of distinct primes with
  `gcd(n, φ(n)) = 1`, a prime `p` dividing `φ(n)` with `p < q₁` and `p q₁ ⋯ q_i < q_{i+1}`, and
  the group generated by the translations of `ZMod n` and a multiplier of order `p^r`, an
  isomorphism statement for graphs (CI when `p` is 2 or 3, a weaker form when `p ≥ 5`). With
  `p = 2`, `r = 1` and the multiplier `-1` the group is the dihedral group of order `2 n`, so this
  is a dihedral CI result for special `n`. The `n` there is odd, and `gcd(n, φ(n)) = 1` is already
  Pálfy's case: it says nothing about an even `n` such as 30, 42 or `4 p`.
- M. Muzychuk, "Ádám's conjecture is true in the square-free case", J. Combin. Theory Ser. A 72
  (1995), 118–134, Theorem 2.1 (p. 120): for squarefree `n`, two circulant graphs on `n` vertices
  are isomorphic only through a multiplication. The method (Section 3, pp. 124–134): Babai's reformulation
  (Theorem 3.1, p. 124: every automorphism group has its regular cyclic subgroups conjugate),
  then induction on the order of a 2-closed group `G ⊇ ZMod n` (Theorem 3.2, p. 124). The base is
  a primitive `G` (Lemma 3.1: by Burnside–Schur, 2-transitive or `n` prime). In the step, take a
  smallest block system with `k` blocks; for `k` prime the group is described as a wreath-type
  product and two regular cyclic subgroups are conjugated through the induction on the quotient
  (Theorem 3.4, Section 3.1); for `k` composite its Schur ring is a tensor product
  (Theorem 3.6, Section 3.2, pp. 131–134). The group of a web is not
  2-closed, so our proof does not follow this route.

So the cyclic BCI groups are known to lie among the CI ones. Which of those are BCI was not found
in these papers beyond the primes, 4, 9, `2 p`, through Pálfy's theorem the `n` with
`gcd(n, φ(n)) = 1`, and through Morris's theorem the odd products of two or three distinct
primes; the preprint of Kovács and Somlai gives every odd squarefree `n`.

**In Lean elsewhere.** PaperLib (AI-written, agent-reviewed) has CI groups for Cayley digraphs in
`PaperLib/Combinatorics/Digraph/CayleyIsomorphism/`: Babai's criterion and the prime case, and `ZMod 8`, `ZMod 9`,
`ZMod 18` are CI. It has nothing on Haar graphs or BCI. The theorem that BCI implies CI, Muzychuk's and Pálfy's
theorems are not in Lean; our proof does not need them.

## Computed (`scripts/bci_note_clocks.js`, every chord, `n` = 3 to 30)

Chords of at most `n / 2` notes, one per affine class (Lemma 2 above covers the rest). "Classes"
counts affine classes, "webs" the isomorphism classes of their webs; "sharing" counts the affine
classes whose web is shared with another class, by number of notes. An enumeration, not a proof;
the isomorphisms it finds are checked edge by edge, and those on 18, 25 and 27 again in Lean.

| n | classes | webs | BCI | sharing, by size | smallest example |
|---|---|---|---|---|---|
| 3–7 | 1, 3, 2, 7, 4 | same | yes | | |
| 8 | 14 | 13 | **no** | 4: 2 | `{0,1,2,5}`, `{0,1,3,4}` |
| 9 | 10 | 10 | yes | | |
| 10 | 26 | 26 | yes | | |
| 11 | 14 | 14 | yes | | |
| 12 | 95 | 95 | yes | | |
| 13 | 36 | 36 | yes | | |
| 14 | 145 | 145 | yes | | |
| 15 | 183 | 183 | yes | | |
| 16 | 410 | 383 | **no** | 4: 4, 5: 4, 6: 14, 7: 10, 8: 22 | `{0,1,2,9}`, `{0,3,5,8}` |
| 17 | 260 | 260 | yes | | |
| 18 | 1553 | 1546 | **no** | 5: 2, 6: 4, 7: 2, 8: 2, 9: 4 | `{0,1,4,6,12}`, `{0,4,6,7,12}` |
| 19 | 804 | 804 | yes | | |
| 20 | 4332 | 4332 | yes | | |
| 21 | 4433 | 4433 | yes | | |
| 22 | 11317 | 11317 | yes | | |
| 23 | 8384 | 8384 | yes | | |
| 24 | 54745 | 53624 | **no** | 4: 8, 5: 18, 6: 68, 7: 116, 8: 236, 9: 296, 10: 452, 11: 472, 12: 576 | `{0,1,2,13}`, `{0,5,7,12}` |
| 25 | 33780 | 33776 | **no** | 7: 2, 8: 2, 12: 4 | `{0,1,5,6,10,15,20}`, `{0,2,5,7,10,15,20}` |
| 26 | 124851 | 124851 | yes | | |
| 27 | 138766 | 138595 | **no** | 5: 3, …, 13: 49 | `{0,1,4,9,18}`, `{0,2,5,9,18}`, `{0,7,9,10,18}` |
| 28 | 468511 | 468511 | yes | | |
| 29 | 331184 | 331184 | yes | | |
| 30 | 2574542 | 2574542 | yes | | |

The BCI note clocks up to 30 are exactly 1–7, 9–15, 17, 19–23, 26, 28, 29, 30: the numbers 9
and `k`, `2 k`, `4 k` with `k` odd squarefree. In every example found one of the two chords
holds an equal division of the note clock: on 18 the "augmented triad" `{0, 6, 12}` with two
notes added, and the other chord moves one of those two notes by a third of the note clock
(`1 → 7`), like Koike and Kovács's half twins on multiples of 8, which move a note by half.

## Which chords share a web (`scripts/bci_web_moves.js`)

On the note clocks up to 30 that are not BCI, are the affine classes with one web linked by
slides? A *slide* (`nerveIso_slide`) keeps a chord `H` periodic under `(1 - u) d ℤ` and moves
the other notes, all in one class modulo `d`, from `r + d k` to `r + u d k` (`r` the residue, `u`
a unit). The script tries every slide on every affine image of a chord and of its complement,
checks that none changes the web, and joins the classes it links.

| n | webs shared by several classes | linked by the sliding pairs of one note | linked by slides | not linked |
|---|---|---|---|---|
| 8 | 1 | 1 | 1 | |
| 16 | 27 | 2 | 26 | `{0,1,2,5,8,10}`, `{0,2,3,7,8,10}` |
| 18 | 7 | 1 | 7 | |
| 24 | 1121 | 5 | 1112 | 9, among them `{0,1,2,5,8,10,16,18}`, `{0,2,3,7,8,10,16,18}` |
| 25 | 4 | 1 | 4 | |
| 27 | 87 | 1 | 87 | |

No slide changed a web. Sliding notes of two classes at once does change it (thousands of times
on 16), so the one-class condition is needed. The ten pairs left are not slides, nor reflections
of one parity class about another (tried as well: they keep the web, and link nothing new). For
each of them the renaming the isomorphism search finds is affine on each class modulo 2 or 4, on
the notes and on the transpositions: on 16, `{0, 1, 2, 5, 8, 10}` and `{0, 2, 3, 7, 8, 10}` are
linked by the renaming of the transpositions `x ↦ x`, `3 x + 6`, `x + 12`, `3 x + 14` and of the
notes `x ↦ 3 x + 2`, `x + 2`, `3 x + 10`, `x + 14` on the classes 0, 1, 2, 3 modulo 4; on 24, seven
of the nine are affine on each parity class (for instance `x ↦ 7 x`, `11 x + 22` on the
transpositions, `11 x + 2`, `7 x + 4` on the notes). Slides and affine maps are renamings of this
kind too.

So on the note clocks up to 27 every shared web is accounted for: by slides, and else by a renaming
affine on the classes modulo 2 or 4. This is not yet a conjecture to state: when `d` is `n` every
renaming is affine on each class, so the statement needs a bound on `d`, and these note clocks do
not fix one. A guess to test on 32 and beyond: `d` can be taken with `d²` dividing `n`. Not run on 32: the enumeration of every
chord of up to 16 notes is out of reach of the script.

**Smallest note clock where chords of `k` notes share a web without an affine map** (from the
table above, every `n ≤ 30`):

| k | 1, 2, 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|
| smallest `n` | none up to 30 | 8 | 16 | 16 | 16 | 16 |

**Difference sets** (`scripts/bci_difference_sets.js`). The primitive case leaves the chords that
are cyclic difference sets (`BCIPrimitive.lean`). On every note clock from 7 to 31, each
admissible size has a single affine class of difference sets, except `(31, 15, 7)`: there the
quadratic residues and the Singer difference set are two classes, and their webs differ. So no two
difference sets up to 31 notes share a web without an affine map. The script's bit masks stop at
32 notes; going to 100 needs a rewrite.

## Sliding pairs: one family of examples for every `p`

`scripts/bci_families.js sub N D K` lists, on `N` notes, the chords made of the multiples of
`N / D` and `K` more notes, and groups those with one web. With two more notes:

| N | classes | webs | pairs with one web |
|---|---|---|---|
| 25 | 4 | 3 | `{0,5,10,15,20} ∪ {1,6}`, `∪ {1,11}` |
| 49 | 6 | 4 | `{multiples of 7} ∪ {1,8}`, `∪ {1,15}`, `∪ {1,22}` |
| 121 | 10 | 6 | `{multiples of 11} ∪ {1,12}`, `∪ {1,23}`, …, `∪ {1,56}` |
| 27 | 10 | 8 | `{0,1,4,9,18}`, `{0,1,3,10,19}`, `{0,1,6,10,19}` |
| 45 | 25 | 23 | `{0,1,7,15,30}` with `{0,1,3,16,31}`; `{0,1,15,25,30}` with `{0,1,6,16,31}` |
| 63 | 33 | 30 | three pairs, for instance `{0,1,4,21,42}` with `{0,1,6,22,43}` |

Chords are shown by the script's representative of their affine class, so the subgroup may appear
transposed (`{0,1,3,16,31}` is `{0,15,30} ∪ {2,44}` moved up one note).

All are one shape. Let `H` be a subgroup inside the multiples of `d`, `j` a multiple of `d` and `u`
a unit. The chords `H ∪ {1, 1 + j}` and `H ∪ {1, 1 + u j}` have the same web when `(1 - u) c ∈ H`
for every multiple `c` of `d`: rename the note `r + d k` (`r` its residue modulo `d`) as
`r + u d k`, and the transposition `x` as `slideMap u (x - 1) + 1`. The extra note slides from
`1 + j` to `1 + u j` inside its class modulo `d`, and the subgroup does not notice. They are not
affine images of each other when `(1 - u) j ≠ 0` and `(1 + u) j + u j² ≠ 0`, both checked by
hand: an affine map must fix `H` and the two notes outside it.

- `p²` notes: `H` the multiples of `p`, `d = j = p`, `u = 2`.
- `9 p` notes: `H = {0, 3 p, 6 p}`, `d = 3`, `j = -3`, `u = 1 + p²` (`1` modulo `p`, `2` modulo 3).

In Lean: `nerveIso_slide`, `not_affineEquiv_slide`, `not_isBCI_sq`, `not_isBCI_nine_mul` (`BCISlides.lean`). A note
clock outside the conjecture has 8, 18, 27, `p²` or `9 p` notes inside it, and a divisor of a BCI note clock
is BCI (`IsBCI.of_dvd`).

## For Hearsight

On 12 notes, a figure of the web of a chord's transpositions shows the chord itself: two chords
whose webs look alike are the same chord seen through transposition, inversion or the circle of
fifths. On 24 notes it does not: `{0, 1, 2, 13}` and `{0, 5, 7, 12}` (and on 18 notes `{0, 1, 4,
6, 12}` and `{0, 4, 6, 7, 12}`) are told apart by their sound but not by their web. A candidate
for `MusicSpec`: the predicate `IsBCI` and the statement that 12 is BCI (`isBCI_twelve`); also
19 and 31 (`isBCI_prime`), 22 and 26 (`isBCI_twicePrime`), 15 and 21 (`isBCI_primeProduct`).
