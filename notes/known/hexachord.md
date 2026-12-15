# The hexachord theorem and the complement theorem

| | |
|---|---|
| Kind | known result (crystallography 1944, music theory from 1955), formalised here |
| Lean | [`KnownResultsPaperLib/Combinatorics/Additive/HexachordTheorem.lean`](../../KnownResultsPaperLib/Combinatorics/Additive/HexachordTheorem.lean); Fourier form and Lewin's theorem: [`KnownResults/Analysis/Fourier/ZModHexachord.lean`](../../KnownResults/Analysis/Fourier/ZModHexachord.lean); interval vector: [`KnownResultsPaperLib/Combinatorics/Additive/IntervalVector.lean`](../../KnownResultsPaperLib/Combinatorics/Additive/IntervalVector.lean) |
| Index row | [`README.md`](README.md) |
| Anchors | [`../music-anchors/README.md`](../music-anchors/README.md), section "Hexachord theorem" |
| Offered | no (offering it is the maintainer's decision) |

## The statement, in our words

Take a finite group `G` (the note clock `ℤ_n` in music) and a set `s` of it. Its *interval
function* counts, for each `x`, the ordered pairs of `s` whose difference is `x`. Then the
complement of `s` has the interval function of `s` shifted by the constant `|G| - 2|s|`, at
every `x`. When `s` holds half the group the two are equal: on the twelve-note clock, a
hexachord and the six notes left out have the same interval content (Babbitt's case).

Proved in Lean, with only `propext`, `Classical.choice`, `Quot.sound` (CI's axiom check):

- `Finset.addConvolution_neg_compl_add`: the general form, for every finite group (not only
  commutative ones), every set and every `x`, including `x = 0`;
- `Finset.addConvolution_neg_compl_eq`: equal when `2|s| = |G|`;
- `ZMod.addConvolution_neg_compl_eq`: the hexachord theorem on every even note clock.

Added (section 2 lists them): the same theorem in Fourier space (complement
coefficients opposite off `0`, equal sizes everywhere for half the note clock), Lewin's lemma and
Lewin's 1959 theorem in Fourier form, and the usual six-entry interval vector with its
hexachord theorem.

The interval function is Mathlib's `s.addConvolution (-s)`
(`Mathlib/Combinatorics/Additive/Convolution.lean`, Dillies, Gvozdić, Mehta 2025), so no new
definition was needed. The proof is a count of pairs, the one of Wilcox (pp. 537-538) and
Regener (p. 203) below, written for every finite group.

## 1. What is known (sources)

Searched side by side in music theory, crystallography (homometric sets), additive
combinatorics (difference functions, autocorrelation) and Fourier analysis on finite groups.

- **Music theory.**
  - D. Lewin, "Re: Intervallic relations between two collections of notes", *J. Music Theory* 3
    (1959) 298-301, [jstor 842856](https://www.jstor.org/stable/842856). It is *not* the
    complement theorem: it defines the interval function `m` between two collections `P`, `Q`
    (p. 299: at `i`, the
    pairs `(x, y) ∈ P × Q` with `y` an interval `i` above `x`), asks whether `m` with respect to
    `P` determines `Q`, and answers yes when `Q` and `R` have at least the properties of `P`
    among five (whole-tone, diminished-seventh, augmented-triad, tritone, "exceptional"; p. 300).
    The sketch p. 301 is the Fourier argument: `m` is a convolution in the group algebra of the
    residues mod 12, its transform is `G · conj F`, and each property of `P` is the vanishing of
    coefficients of `P` (`F(6)`, `F(4)`, `F(3)`, `F(2)`, and `F(1)`, `F(5)` together). Formalised here in
    the Fourier form, for every note clock (`ZModHexachord.lean`). The earlier entry of this note,
    which called it the first statement of the complement theorem, was wrong. (The exceptional
    property is `F(1) = F(5) = 0`.)
  - D. Lewin, "The intervallic content of a collection of notes, intervallic relations between a
    collection of notes and its complement: an application to Schoenberg's hexachordal pieces",
    *J. Music Theory* 4 (1960) 98-101, [jstor 843053](https://www.jstor.org/stable/843053): the
    complement form on 12 notes. Wilcox (p. 538-539) quotes from it: if the interval function
    from `P` to its complement and the one from `Q` to its complement agree, `P` and `Q` have the
    same interval content.
  - M. Babbitt, "Some aspects of twelve-tone composition", *The Score and I.M.A. Magazine* 12
    (1955) 53-61: the hexachord theorem as a composer's observation (cited by Regener and by
    Andreatta-Guichaoua-Juillet p. 7). Andreatta-Guichaoua-Juillet (p. 7) name R. H. Fox,
    *Canad. Math. Bull.* 7 (1964) 623-626, for its first complete proof; Blau (p. 311) says
    Babbitt and Lewin proved it first, then Lewin and Fox by group theory.
  - E. Regener, "On Allen Forte's theory of chords", *Perspectives of New Music* 13 (1974)
    191-212, [jstor 832374](https://www.jstor.org/stable/832374): the general form on 12 notes
    (the complement has `12 - 2p` more of every directed interval, no special case for the
    tritone when intervals are directed) p. 202; the interval content at `d` is the number of
    common notes of the set and its transposition by `d`, and Lewin's 1959 interval function is
    the same count for two sets, p. 202; the proof p. 203: `M(A, B') = |A| - M(A, B)` for the
    common notes `M`, hence `M(A', B') = 12 - |A| - |B| + M(A, B)`, and with `B` a transposition of
    `A` the hexachord theorem and its extension, p. 204. An elementary printed proof of the general
    form, with Lewin's two-set complement form in it.
  - H. J. Wilcox, "Group tables and the generalized hexachord theorem", *Perspectives of New
    Music* 21 (1982/83) 535-539, [jstor 832891](https://www.jstor.org/stable/832891): on 12 notes,
    through the table of differences of a twelve-tone row, a rearranged table of `ℤ/12`
    (pp. 535-536). Every row and column of a group table holds each element once (his Theorem 1,
    p. 537), so a difference found `n` times inside the first hexachord is found `6 - n` times
    across and `n` times inside the second (p. 537); for `k` notes, `n + 12 - 2k` (p. 538); the
    same for two chords and their complements, and the result of Lewin 1960 above (pp. 538-539).
    He works in `ℤ/12` only, though the argument uses nothing else than the rows of a group
    table.
  - S. K. Blau, "The hexachordal theorem: a mathematical look at interval relations in
    twelve-tone composition", *Math. Magazine* 72 (1999) 310-313,
    doi:[10.1080/0025570X.1999.11996754](https://doi.org/10.1080/0025570X.1999.11996754).
    The theorem for interval multisets
    (unordered intervals 1 to 6) p. 310; history p. 311 (Babbitt and Lewin, then Lewin and
    R. Fox, the latter two by group theory; Lewin's papers do not print a proof of the hexachord
    theorem itself); a proof by swapping neighbouring notes round the note clock pp. 312-313; the
    general form p. 313 (on `N` notes, for a set of size `a`, the difference of the interval
    counts of set and complement does not depend on the set; Blau credits a different form of it
    to Lewin 1960 for `N = 12`). Our proofs go another way (counting, and Fourier).
  - E. Amiot, *Music Through Fourier Space* (Springer, 2016),
    doi:[10.1007/978-3-319-45581-5](https://doi.org/10.1007/978-3-319-45581-5): Thm 1.27 p. 17;
    Thm 2.26 p. 41 (Babbitt's theorem as homometry: same magnitudes of the Fourier coefficients);
    Thm 2.27 p. 41 (any subset of `ℤ_n`: the interval contents of set and complement differ by
    a constant); for the Fourier file: Def 1.22 p. 14, Prop 1.15 pp. 10-11, Thm 1.24-1.25
    pp. 15-16, Def 1.26 p. 16, Thm 1.27 and its proof p. 17, Thm 2.26-2.27 pp. 41-42. A slip in the proof p. 17: it
    says the complement's coefficient is opposite "even for the 0th coefficient" when
    `#A = n/2`; at `0` the two are equal (`n/2` each), the sizes agree, and the proof only needs
    that.
- **Crystallography.**
  - A. L. Patterson, "Ambiguities in the X-ray analysis of crystal structures", *Phys. Rev.* 65
    (1944) 195-201, doi:[10.1103/PhysRev.65.195](https://doi.org/10.1103/PhysRev.65.195): p. 198,
    for sets of `r` of the `n` points of a cycle ("cyclotomic sets", that is `ℤ/n`): (i) the
    complements of a homometric pair are homometric; (ii) for `n` even and `r = n/2`, a set is
    congruent to its complement or homometric to it. Stated, the proofs left for later. The
    earliest statement of the half-size theorem found here.
  - M. J. Buerger, "Proofs and generalizations of Patterson's theorems on homometric complementary
    sets", *Z. Kristallogr.* 143 (1976) 79-98, doi:[10.1524/zkri.1976.143.jg.79](https://doi.org/10.1524/zkri.1976.143.jg.79):
    Patterson's two theorems stated without proof there (pp. 80-81); proofs in any dimension,
    for periodic sets on the nodes of a lattice: Theorem (i) p. 89, Theorem (ii) p. 92. The proof
    of (ii), pp. 89-92, exchanges points of the set with points of the complement and checks
    that the difference of the two self-images stays zero: the swapping idea of Blau's later proof.
  - J. Rosenblatt, P. D. Seymour, "The structure of homometric sets", *SIAM J. Algebraic Discrete
    Methods* 3 (1982) 343-350, doi:[10.1137/0603035](https://doi.org/10.1137/0603035): finite
    multisets of `ℝⁿ`; two are homometric iff they are `P * Q` and `P * Q(-x)` up to a unit, for
    some `P`, `Q` with integer (possibly negative) coefficients, Thm 2.2 p. 344. Nothing on
    complements or on cyclic groups.
- **Generalisations.**
  - J. Mandereau, D. Ghisi, E. Amiot, M. Andreatta, C. Agon, "Z-relation and homometry in
    musical distributions", *J. Math. Music* 5 (2011),
    doi:[10.1080/17459737.2011.608819](https://doi.org/10.1080/17459737.2011.608819) (HAL
    hal-00664776; pages of the preprint): GIS on locally compact groups, Patterson function
    Def 3.4 p. 8, Z-relation Def 4.1 and homometry Def 4.3 p. 9; §7 assumes a finite Haar
    measure (compact groups, not necessarily commutative): Lemma 7.1 and Thm 7.2 p. 14 (for any
    integrable `E` with complement `1 - E`, the interval contents differ by `μ(G) - 2 Re ∫ E`, and
    agree iff `Re ∫ E = μ(G)/2`), Cor 7.3 and 7.4 p. 15 (a constant difference; complements of
    homometric functions are homometric). They cite a continuous version on the circle:
    B. Ballinger, N. Benbernou, F. Gomez, J. O'Rourke, G. Toussaint, "The continuous hexachordal
    theorem", MCM 2009, CCIS 38, 11-21.
  - M. Andreatta, C. Guichaoua, N. Juillet, *SIGMA* 20 (2024) 009,
    doi:[10.3842/SIGMA.2024.009](https://doi.org/10.3842/SIGMA.2024.009) (arXiv 2402.00507):
    history pp. 6-7; Thms 2.2-2.4 pp. 10-11; Example 4.3 pp. 15-16 (a finite group with its
    uniform measure and `f(x, y) = x · y` satisfies their condition (Ind), so the half-size
    statement holds for every finite group; they point to Fox and Wilcox for the group-table
    picture). Their theorems are about sets of half the measure.
  - The companion paper in *Rend. Sem. Mat. Univ. Padova* 152 (2024) 45-58,
    doi:[10.4171/RSMUP/150](https://doi.org/10.4171/RSMUP/150) ("New hexachordal theorems in
    metric spaces with a probability measure", CC BY): Thm 1.3 p. 46 (metric probability spaces
    with the constant volume condition), Thm 4.2 p. 52 and Thm 4.5 p. 54 (the characterisations
    restated as Thms 2.3-2.4 of the SIGMA paper).

## 2. Lean: what exists, what was written

Searched (text search of the sources at the v4.36.0 tags):

- **Mathlib**: no hexachord, homometric or Patterson. It has the convolution of finite sets
  of a group (`Finset.convolution` / `addConvolution`) with translation lemmas, which is the
  interval function; nothing on complements. Used as is.
- **Tau Ceti**: nothing on homometric sets or the hexachord theorem.
- **PaperLib** (v4.36.0): nothing named hexachord, homometric, Patterson or interval vector,
  but the general complement identity is there, for any finite additive group, on its own count
  of differences: `Finset.addDiffCount_compl_self_add_two_mul_card`
  (`PaperLib/Combinatorics/DifferenceSet/Supplementary.lean`, for difference families). Our
  statement on Mathlib's `addConvolution` is now proved by it (`addDiffCount_eq_addConvolution_neg`
  translates the counts), so the file and the interval vector moved to `KnownResultsPaperLib`;
  our own counting proof was removed. The Wiener–Khinchin identity on `ZMod ℓ` (the one-set
  form of Lewin's lemma) is `ZMod.dft_periodicAutocorr`
  (`PaperLib/Combinatorics/LegendrePair/Autocorrelation.lean`).
- **Other provers**: a web search found no formalisation (Lean, Coq, Isabelle).

Written here: the general complement theorem for every finite group and the hexachord theorem
on every even note clock (the file above), on Mathlib only.

Searched again for the follow-ups (text search of Mathlib v4.36.0): `ZMod.dft`
(`Mathlib/Analysis/Fourier/ZMod.lean`) has linearity, `dft_apply_zero`, inversion, `dft_comp_neg`,
but nothing on indicators of sets, on complements, or on the transform of a convolution of
sets; `AddChar.sum_eq_zero_iff_ne_zero` and `ZMod.isPrimitive_stdAddChar` give the vanishing of
the transform of the whole note clock; `AddChar.map_neg_eq_conj`, `Complex.conj_mul'` give the
conjugates and `|z|²`. No interval vector, interval class or homometry anywhere (Mathlib, Tau
Ceti, PaperLib file names).

Written (CI is the build check; see the PR for its state):

- [`ZModHexachord.lean`](../../KnownResults/Analysis/Fourier/ZModHexachord.lean), on
  `ZMod.dft`: `ZMod.dft_one_apply_of_ne_zero`; `ZMod.dft_indicator_compl_apply_of_ne_zero`
  (opposite coefficients off `0`, Amiot Prop 1.15); `ZMod.norm_dft_indicator_compl_of_ne_zero`
  and `ZMod.norm_dft_indicator_compl` (equal sizes, at every frequency when `2|s| = N`: Babbitt
  as homometry, Amiot Thm 2.26); `ZMod.dft_addConvolution_neg` (Lewin's lemma for two sets:
  the transform of `IFunc(A, B) = B ⋆ -A` is `conj 𝓕1_A · 𝓕1_B`);
  `ZMod.dft_addConvolution_neg_self` (`|𝓕1_A|²`, Amiot Thm 1.25);
  `ZMod.addConvolution_neg_self_eq_iff_norm_dft_eq` (same interval content iff same sizes,
  Amiot Def 1.26, both directions); `ZMod.eq_of_addConvolution_neg_eq` and
  `..._of_dft_ne_zero` (Lewin 1959 in Fourier form, every note clock; the translation into his five
  named properties on 12 notes is not written).
- [`IntervalVector.lean`](../../KnownResultsPaperLib/Combinatorics/Additive/IntervalVector.lean):
  `Finset.intervalClassCount s d` (two-note subsets of `s` a class `±d` apart, any group);
  equal to the ordered count when `d ≠ -d`, half of it for the tritone-like `d = -d ≠ 0`;
  `Finset.intervalClassCount_compl_eq` (half the group: set and complement agree at every class
  `d ≠ 0`); `Finset.intervalClassCount_compl_add` and
  `Finset.two_mul_intervalClassCount_compl_add` (any size: the complement has `|G| - 2|s|` more
  pairs at each class, half of that at a self-inverse class), and
  `Finset.intervalClassCount_compl_add_eq_of_card_eq` (so the difference depends only on the size:
  Blau's generalisation p. 313, on every finite group); `ZMod.intervalVector` (six entries on 12
  notes) and `ZMod.intervalVector_compl`;
  checks by `decide +kernel` that `{0, 2, 4, 5, 7, 9}` and its complement both have the vector
  `⟨1, 4, 3, 2, 5, 0⟩` (values computed here by a short script).

Still not written: the two-set *complement* form (Regener p. 203, Wilcox p. 538; Lewin 1960
for 12 notes: the interval function from `P` to `Qᶜ` is `|P|` minus that to `Q`, a one-line
corollary of `card_filter_add_mem`), and the items below.

The list (noted at the maintainer's request), with its state, each a candidate file of its own in `KnownResults/`:

- **Fourier form** (Amiot 2016, Thm 2.26 p. 41): for `x ≠ 0` the
  discrete Fourier coefficients of a set and of its complement are opposite, so their
  magnitudes agree (the sets are homometric); Mathlib has `ZMod.dft`. **Written**
  (`ZModHexachord.lean`).
- **The music theorists' interval vector**: unordered interval classes 1 to `n/2`, the half
  octave counted once; a corollary of the file above, with the complement form for it.
  **Written** (`IntervalVector.lean`), with the constant-difference form for any
  size (Blau p. 313).
- **Lewin's interval function between two sets** `A` and `B` (Lewin 1959:
  the paper is about recovering `Q` from it, not about complements). Lewin's lemma and his
  theorem in Fourier form **written** (`ZModHexachord.lean`); the complement form
  is in Lewin 1960, and in Regener p. 203 and Wilcox p. 538.
- **Infinite and continuous settings** (Mandereau et al. 2011, Thm 7.2 p. 14: compact groups
  through Patterson functions; Ballinger et al. 2009 on the circle; Andreatta-Guichaoua-Juillet
  2024, Thm 2.4 pp. 10-11, probability spaces): `ℤ` (the line of fifths) with finite sets
  and the circle of continuous pitch. Needs measure theory; the hardest of the list.
- **Weighted sets** (notes with durations or loudness, the "musical distributions" of
  Mandereau et al.): the same count for functions `G → ℕ` or `G → ℝ` with their complement
  `c - f`, a direct generalisation of the proof. Known: Mandereau et al., Lemma 7.1 p. 14, for
  `a - E` with any real `a`.
- **Examples on music's grids**, cheap to add as checks: the 24-note clock, the Tonnetz torus as
  `ZMod 3 × ZMod 4`, rhythm cycles (`ZMod 16`, eight onsets and their rests), and the group of
  the 24 transpositions and inversions (not commutative).

## Library reuse check

Every general definition or lemma of more than ten lines in this PR, searched again in the
sources at the v4.36.0 tags (Mathlib, Tau Ceti, PaperLib; `grep` on `dft`, `stdAddChar`,
`AddChar`, `Fourier`, `convolution`, `addConvolution`, `conv`, `homometr`, `hexachord`,
`interval vector`, `sym2`, `addEnergy`, `card_inter_vadd`, `sum_mulShift`). Classes: (a) exists
in a library `KnownResults` may import, should be used; (b) exists only in PaperLib (not
importable from `KnownResults`); (c) nothing found.

| Ours | Class | What exists, what would change |
|---|---|---|
| `ZMod.dft_one_apply_of_ne_zero` (9 lines) | (a), optional | Already built on Mathlib's `AddChar.sum_eq_zero_iff_ne_zero` and `ZMod.isPrimitive_stdAddChar`. Mathlib's `AddChar.sum_mulShift` (`Mathlib/NumberTheory/LegendreSymbol/AddCharacter.lean`, `∑ x, ψ (x * b) = if b = 0 then card else 0` for a primitive `ψ`) would shorten it to about four lines after rewriting `-(j * k)` as `j * -k` (as `Mathlib/NumberTheory/LSeries/ZMod.lean` l. 188 does). Not changed: no compiler here, the gain is a few lines. |
| `ZMod.dft_indicator_apply`, `dft_indicator_apply_zero`, `indicator_compl_eq_sub` | (c) | Short (under ten lines). Mathlib's `ZMod.dft` file has no lemma on indicators; Tau Ceti's `TauCeti/Analysis/Fourier/ZMod.lean` has `dft_comp_natCast_val` and `dft_apply_mem` only. |
| `ZMod.dft_addConvolution_neg` (Lewin's lemma, 35 lines) | (c) | No convolution theorem for `ZMod.dft` in Mathlib (its `Analysis/Fourier/FiniteAbelian/` has orthogonality and Pontryagin duality only), none in Tau Ceti. PaperLib has convolution theorems for measures (`latticeCharFun_conv` on `ℤ^d`, `fourier_convolution_real` on `ℝ^n`) and, on `ZMod ℓ`, the Wiener–Khinchin identity for one complex sequence (`ZMod.dft_periodicAutocorr`, `Combinatorics/LegendrePair/Autocorrelation.lean`, with its positive-frequency `posDFT`): the one-set case, not importable from `KnownResults`. The general lemma (transform of `f ⋆ g` is the product) would belong in Mathlib next to `ZMod.dft`; worth offering there (the maintainer's decision). |
| `ZMod.addConvolution_neg_self_eq_iff_norm_dft_eq`, `eq_of_addConvolution_neg_eq` | (c) | Use Mathlib's `ZMod.dft` as a `LinearEquiv` (injectivity) and `sq_eq_sq₀`, `mul_left_cancel₀`; nothing closer found. |
| `Finset.intervalClassCount` (definition, via `powersetCard 2`) | (c) | No interval vector anywhere. Mathlib's `Finset.sym2` (`Mathlib/Data/Finset/Sym.lean`) is the other natural home for unordered pairs (it includes the diagonal); `powersetCard 2` was kept since it excludes the diagonal and `card_pair` fits. |
| `intervalClassCount_eq_addConvolution_neg`, `two_mul_intervalClassCount_of_eq_neg` (45 and 55 lines) | (c) | Mathlib's `card_add_neg_eq_addConvolution_neg` is already used; no lemma relating ordered and unordered pairs at a given difference. |
| `intervalClassCount_compl_*`, Blau's form | (c) | Built on `HexachordTheorem.lean`, whose complement identity is PaperLib's. |
| (on `main`, not in this PR) `addConvolution_neg_self_eq_card_filter`, `card_filter_add_mem` in `HexachordTheorem.lean` | (a) | Mathlib's `Finset.card_inter_vadd` (`Mathlib/Combinatorics/Additive/Convolution.lean` l. 46, additive form of `card_inter_smul`): `#(A ∩ (x +ᵥ B)) = A.addConvolution (-B) x`, so the interval content at `x` is the number of common notes of `s` and its transposition by `x` (Lewin's reading). The first lemma could be stated through it, and the second is close to `Finset.card_vadd_finset` (additive form of `card_smul_finset`, `Mathlib/Algebra/Group/Action/Pointwise/Finset.lean` l. 203). Left for a separate change on `main`. |

Nothing in this PR depends on PaperLib. Class (b), found later: the complement identity
(`Finset.addDiffCount_compl_self_add_two_mul_card`) and the one-set Lewin lemma
(`ZMod.dft_periodicAutocorr`), both cited in the Lean files.

**Swaps done, statements unchanged.**
`ZMod.dft_one_apply_of_ne_zero` is now three lines: `-(j * k)` rewritten as `j * -k`, then
Mathlib's `AddChar.sum_mulShift` with `ZMod.isPrimitive_stdAddChar`. In `HexachordTheorem.lean`
(the file on `main`, changed in this PR): `Finset.addConvolution_neg_self_eq_card_filter` now goes
through Mathlib's `Finset.card_inter_vadd` (the count is `#(s ∩ (x +ᵥ s))`, which is `x +ᵥ` the
filter) and `Finset.card_vadd_finset`, instead of a hand-made bijection with `s × s`;
`Finset.card_filter_add_mem` is `Finset.card_vadd_finset` with `Finset.mem_neg_vadd_finset_iff`
(the filter is `-x +ᵥ s`). Restating the first lemma as "the number of common notes of `s` and
its transposition" was not done (statements kept).

## 3. Music anchors and fields

In [`../music-anchors/README.md`](../music-anchors/README.md), section "Hexachord theorem".
