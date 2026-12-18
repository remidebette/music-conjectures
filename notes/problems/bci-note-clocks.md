# Which note clocks let the shared-note web fix every chord (BCI note clocks)

Our own question, not on Left to Solve. Lean: `MusicConjectures/Chords/BCINoteClocks.lean`,
`MusicConjectures/Chords/BCISlides.lean`. Computation: `scripts/bci_note_clocks.js`,
`scripts/bci_families.js`. Learning path: [`../learning/bci-note-clocks.md`](../learning/bci-note-clocks.md).
Music: [`../music-anchors/bci-note-clocks.md`](../music-anchors/bci-note-clocks.md).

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

Sources here are the PDFs of the maintainer's library; pages are those of the arXiv versions.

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
- D. Wiedemann, M. E. Zieve, "Equivalence of sparse circulants: the bipartite Ádám problem",
  arXiv:0706.1567, Theorem 1.1 (p. 2): chords of at most three notes always (in Lean here:
  `triadNerveConverse`).

So the cyclic BCI groups are known to lie among the CI ones. Which of those are BCI was not found
in these papers beyond the primes, 4, 9 and `2 p`.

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

## The conjecture (ours)

**`ZMod n` is BCI exactly when `n = 9` or `n` is `k`, `2 k` or `4 k` with `k` odd and squarefree**
(`BCINoteClockConjecture` in Lean).

- *Only if.* **Proved in Lean** (`IsBCI.eq_nine_or_exists`). Known before but for 18, by another
  road: BCI implies CI (Theorem 1), and Muzychuk's list of CI note clocks leaves 8, 9 and 18 beyond
  the conjectured list. The proof here uses neither: a note clock outside the list has 8, 18, 27,
  `p²` or `9 p` notes inside it (`p ≥ 5` prime), and each of those has an explicit pair of chords
  with the same web (next section). What is ours is 18, the two families and a proof that rests on
  explicit renamings only.
- *If.* Known for the primes, 4, 9 and `2 p`; computed for every such `n ≤ 30` (12, 15, 20, 21,
  28, 30 among them); open as far as the papers above go. It is the cyclic case of Dobson and
  Robson's Problem 2.13, and the BCI analogue of Muzychuk's theorem.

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

Both checked numerically for `p` up to 13 (169 and 117 notes) before the general proof.

## In Lean (`MusicConjectures/Chords/BCINoteClocks.lean`, `BCISlides.lean`)

| Statement | Lean | State |
|---|---|---|
| The definition: same web (nerve isomorphism) and same size force an affine image | `IsBCI` | |
| BCI gives the triad and tetrad statements | `IsBCI.triadNerveConverse`, `IsBCI.tetradNerveConverse` | proved |
| No multiple of 8 is BCI | `not_isBCI_of_eight_dvd` (from `tetradNerveConverse_iff`) | proved |
| 24, with chords of five notes too | `not_isBCI_twentyFour` | proved |
| A divisor of a BCI note clock is BCI (Sattari et al., Lemma 1) | `IsBCI.of_dvd`, by spreading chords (`nerveIso_spread`, `AffineEquiv.of_spread`) | proved |
| 18, 25, 27 are not BCI | `not_isBCI_eighteen`, `not_isBCI_twentyFive`, `not_isBCI_twentySeven` | proved (`decide +kernel`, explicit renamings) |
| No multiple of 8, 18, 25 or 27 is BCI | `not_isBCI_of_dvd_of_mem` | proved |
| Complements (Sattari et al., Lemma 2) | `NerveIso.compl`, `AffineEquiv.compl` | proved |
| A sliding pair has one web, and no affine map between its chords | `nerveIso_slide`, `not_affineEquiv_slide`, `not_isBCI_slide` | proved, for every `n` |
| `p²` and `9 p` are not BCI, `p ≥ 5` prime | `not_isBCI_sq`, `not_isBCI_nine_mul` | proved |
| **The "only if" half** | `IsBCI.eq_nine_or_exists` | proved (axioms: `propext`, `Classical.choice`, `Quot.sound`) |
| The conjecture is its "if" half | `bciNoteClockConjecture_iff` | proved |
| The conjecture | `BCINoteClockConjecture` | stated; open: the "if" half |

**12 notes is BCI: computed, not proved in Lean.** The 95 affine classes up to 6 notes would each
need a certificate that no other class has its web. The cheap invariants do not separate them: the
numbers of notes shared by two and by three transpositions (`|A ∩ (A + d)|`,
`|A ∩ (A + d) ∩ (A + e)|`, as multisets) give 59 values for the 95 classes, so the search falls back
on exact isomorphism tests. A Lean proof would need a stronger invariant proved to be kept by nerve
isomorphisms, or a certificate of non-isomorphism per pair, checked over all 4096 chords; that is a
project of its own and was not started. Sizes 3 and 4 are proved (`triadNerveConverse`,
`tetradNerveConverse`); sizes 9 and 8 follow from them through `NerveIso.compl` and `AffineEquiv.compl` (not written as a theorem).

**Not in Lean.** BCI implies CI and Muzychuk's theorem; the proof of the "only if" half does not
need them. Open: the "if" half, starting with 12.

## For Hearsight

On 12 notes, a figure of the web of a chord's transpositions shows the chord itself: two chords
whose webs look alike are the same chord seen through transposition, inversion or the circle of
fifths. On 24 notes it does not: `{0, 1, 2, 13}` and `{0, 5, 7, 12}` (and on 18 notes `{0, 1, 4,
6, 12}` and `{0, 4, 6, 7, 12}`) are told apart by their sound but not by their web. A candidate
for `MusicSpec`: the predicate `IsBCI` and the statement that 12 is BCI, once proved.
