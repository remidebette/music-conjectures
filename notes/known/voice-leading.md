# Voice-leading geometry on a note clock: sources, Lean, tables

Known results (not an open problem). Lean:
[`KnownResults/Combinatorics/VoiceLeading/`](../../KnownResults/Combinatorics/VoiceLeading/);
tables: `scripts/voice_leading.py`; music: `notes/music-anchors/README.md`, section "Voice-leading
geometry".

## Words

- A **chord** of `k` voices is `k` distinct notes of a note clock of `n` notes (`ZMod n`; 12 for
  the usual one, 24 for quarter tones). Listed **upward**: by residue, `0` to `n - 1`.
- A **voice leading** from chord `A` to chord `B` sends each note of `A` to one note of `B`, one
  to one (a *bijective* voice leading; doublings are left out), each voice moving the shorter
  way round the note clock (on the line of pitches, simply from one integer to another).
- Its **size in L1** (Tymoczko's "smoothness", the taxicab size) is the sum of the steps the
  voices move; **L2** adds their squares; **L∞** takes the largest.
- Two voices **cross** when the lower one ends above the higher one. A voice leading between
  chords listed upward is **crossing free** on the note clock exactly when it is a **rotation**:
  note `i` of `A` goes to note `i + r` of `B` (indices mod `k`); Tymoczko calls these *scalar
  and interscalar transpositions* (2011, §4.9, p. 145).
- A **Monge** array `f i j`: for `i ≤ i'`, `j ≤ j'`, `f i j + f i' j' ≤ f i j' + f i' j`.
- **Maximally even**: the notes spread as evenly as the note clock allows (Clough and Douthett;
  `notes/known/maximally-even.md`).

## Sources

The statements below are summaries written here.

- D. Tymoczko, *The geometry of musical chords*, Science 313 (2006) 72–74,
  https://doi.org/10.1126/science.1126287, and its supporting online material (29 pp.):
  - §2, p. 1: pitches as reals, pitch classes in ℝ/12ℤ, the displacement multiset; a size
    depends only on it.
  - §3, p. 2: a method of comparing voice leadings is a total preorder on multisets of
    displacements obeying the *distribution constraint* (moving a step of motion from a smaller
    displacement to a larger one never makes the voice leading smaller, and every size is
    nondecreasing in each displacement); Table S1, p. 3: L1 ("smoothness"), Lp, L∞, parsimony
    all obey it.
  - §4, **Theorem 1**, p. 4, proof pp. 4–5: for any such method there is a smallest bijective
    voice leading between two multisets of pitches that is crossing free (every smallest one,
    when the constraint holds strictly); the proof removes one crossing at a time and shows the
    number of crossings drops; p. 5: the result extends to pitch classes. Also p. 4: *strongly
    crossing free* (stays so whatever octave each voice is moved to).
  - §7, **Theorem 2**, p. 11, and its **Corollary**, pp. 11–12: no voice leading from a chord to
    its transposition by `x` is smaller than the least one from the evenly divided chord of the
    same size to its own; on `k` equally spaced notes, maximally even chords play that role. The
    proof bounds the sum of the displacements below by the distance of `k x` from 0. P. 13: this
    generalises a result of E. Agmon (Musikometrica 3, 1991) on the diatonic triads and seventh
    chords.
  - §8, pp. 13–14: a dynamic programme for the smallest voice leading (doublings allowed), one
    cyclic shift fixed at a time.
- D. Tymoczko, *A Geometry of Music: Harmony and Counterpoint in the Extended Common Practice*,
  Oxford University Press (2011): §2.7 "Voice-leading size", pp. 49–50 (the two requirements on a
  reasonable size; crossings never make a voice leading smaller); §4.9, pp. 144–146 (strongly
  crossing-free voice leadings are scalar or interscalar transpositions; repeatedly moving
  voices by octaves and removing crossings gives one that is at least as small, so a smallest
  voice leading between any two chords is such a transposition; examples Fig. 4.9.4, p. 146: C
  major to A minor, C major to C minor, the half-diminished seventh to the dominant seventh);
  Appendix A, pp. 397–400 (reasonable sizes are those compatible with the submajorization
  order, p. 398; they agree that more even chords have smaller voice leadings to their
  transpositions, p. 400).
  Also §4.3, p. 122 (evenness and scalar transposition); §7.1, pp. 226–230 (the thirds-based
  grammar: diatonic chords on a chain of falling thirds; strong and weak progressions, p. 227;
  fit to two corpora, p. 229); §7.2, pp. 231–235 (single-step voice leading along the circle
  of thirds; strong triad progressions voice-lead upward, p. 233; strong seventh-chord
  progressions downward, p. 235). Used in `EvenTransposition.lean`.
- C. Callender, I. Quinn, D. Tymoczko, *Generalized voice-leading spaces*, Science 320 (2008)
  346–348, https://doi.org/10.1126/science.1153021, with supporting material: the OPTIC
  framework (octave, permutation, transposition, inversion, cardinality); not used in the Lean
  here.
- J. Clough, J. Douthett, *Maximally even sets*, J. Music Theory 35 (1991) 93–173,
  https://doi.org/10.2307/843811: Def. 1.7 p. 96, J-function Def. 1.8 p. 100.
- I. Quinn, *General equal-tempered harmony*, Perspectives of New Music 44(2) (2006): chord
  qualities on any note clock; not used yet.
- R. Cohn, *Neo-Riemannian operations, parsimonious trichords, and their Tonnetz
  representations*, J. Music Theory 41 (1997) 1–66, https://doi.org/10.2307/843761: Def. 7
  p. 13 (on `3x + 3` notes, the *parsimonious trichord* `{0, x, 2x + 1}`, step intervals
  `x, x + 1, x + 2`: P and L move one voice by one step, R by two), Fig. 9c p. 18 (on 24 notes,
  `{0, 7, 15}`, steps 7, 8, 9).
- The Monge exchange is classical in the assignment problem: R. E. Burkard, B. Klinz, R. Rudolf,
  *Perspectives of Monge properties in optimization*, Discrete Appl. Math. 70 (1996) 95–161,
  https://doi.org/10.1016/0166-218X(95)00103-X (not in the books folder: to fetch if the Monge
  form is offered to a library). For optimal transport on the circle (where a cyclic shift
  should play the role of the rotations): J. Rabin, J. Delon, Y. Gousseau,
  *Transportation distances on the circle*, J. Math. Imaging Vision (2011), arXiv
  [0906.5499](https://arxiv.org/abs/0906.5499) (not in the books folder: to fetch; it may give a
  proof of `RotationsSuffice` shorter than Tymoczko's).

## Lean: what exists (Mathlib, Tau Ceti, PaperLib at v4.36.0)

- **Rearrangement inequality**: Mathlib `Mathlib/Algebra/Order/Rearrangement.lean`
  (`Monovary.sum_smul_comp_perm_le_sum_smul`, `Antivary...`): products only, so it gives the L2
  case (expand the square) and not L1. Not used: the Monge statement covers both.
- **Monge arrays, assignment problem, sorted matching, optimal transport on ℝ or ℤ**: nothing in
  Mathlib or Tau Ceti. PaperLib has couplings and quantile couplings on ℝ
  (`PaperLib/Probability/Coupling/ProductRearrangement.lean`: Fréchet–Hoeffding product
  rearrangement, measure-theoretic) and weak submajorization and majorization of vectors
  (`WeakSubmajorizes`, `Majorizes`,
  `PaperLib/Analysis/MeanInequalities/MajorizationSchur/HardyPolyaMuirhead.lean`), the order
  behind Tymoczko's reasonable sizes; neither gives the finite exchange statement, and
  `KnownResults/` cannot import PaperLib.
- **Circular distance**: Mathlib `ZMod.valMinAbs` (in `(-n/2, n/2]`), `natAbs_valMinAbs_le`
  (at most `n/2`), `natAbs_valMinAbs_add_le` (triangle inequality),
  `valMinAbs_natAbs_eq_min` (`= min a.val (n - a.val)`); used. `Finset.le_sum_of_subadditive`;
  used. `Mathlib/Order/Circular.lean` (cyclic betweenness `btw`, `sbtw`) would be the language for
  "crossing free on the circle"; not used yet.
- **Permutations**: `Equiv.swap`, `Finset.sum_eq_add_of_mem`, `Equiv.sum_comp`; used.
- **Hearsight's spec** (`/spec/lean/MusicSpec/`, core Lean, 12 notes): `shortestDistance`
  (`Pitch.lean`), `halfSteps` (the L1 size with the best of six orders, `Augmented.lean`) and
  `largestStep` (L∞, `Near.lean`), `orders3`. The name `shortestDistance` is kept; the list
  model of `Rotations.lean` follows `orders3`.

## What is in Lean

| Declaration | File | State |
|---|---|---|
| `IsMonge`, `sum_le_sum_perm_of_isMonge` (diagonal is cheapest for a Monge array, any finite linear order of voices) | `SortedMatching.lean` | proved |
| `sum_abs_sub_le_sum_abs_sub_perm`, `sum_sq_sub_le_sum_sq_sub_perm` (sorted is smallest on the line, L1 and L2: Tymoczko 2006 Thm 1 on the line) | `SortedMatching.lean` | proved |
| `shortestDistance`, `shortestDistance_nsmul_le_sum` (to a transposition by `x`, every voice leading moves at least the shortest distance from 0 to `k x`: Tymoczko 2006 Thm 2 / Cor., L1, every note clock) | `Transposition.lean` | proved |
| `MaximallyEvenReachesBound` (maximally even chords reach the shortest distance from 0 to `k x`) | `Transposition.lean` | proved for every maximally even chord on every note clock (`IsMaximallyEven.reachesBound`, `jFun_reachesBound` in `EvenTransposition.lean`); also kernel-checked for the diatonic, pentatonic and diminished seventh on 12 notes; the major triad does not (`majorTriad_not_reachesBound`) |
| `IsMaximallyEven.exists_rotation_oneWay` (a rotation reaching the bound with every voice moving in the direction of `(k x).valMinAbs`); on the 7 steps of a scale, `triad_strong_up` and `seventh_strong_down` (falling third, falling fifth, rising step: triads voice-lead up, seventh chords down; Tymoczko 2011, pp. 233, 235) | `EvenTransposition.lean` | proved |
| `RotationsSuffice n k` (on the note clock, the `k` rotations reach the least L1 and L2 sizes) | `Rotations.lean` | proved (`exists_rotation_sum_le`, `rotationsSuffice`, `rotationsSuffice_sq`) for all `n ≠ 0` and `0 < k`, and bridged to the triad list model (`rotationsSufficeTriads_eq_true`, `rotationsSufficeTriads_twelve`) without exhaustive search |

CI is the build check (written without a Lean toolchain at hand).

**How `RotationsSuffice` is proved.** Lift each voice `i` to `y₀ i = (a i).val + (b (σ i) - a i).valMinAbs`, sort the lifts via `Tuple.sort` (decreasing any Monge cost `φ (A i - y i)` by `sum_le_sum_perm_of_isMonge`), and whenever `y (k - 1) - y 0 ≥ n`, replace `(y 0, y (k - 1))` by `(y (k - 1) - n, y 0 + n)` and re-sort: this strictly lowers `∑ i, (y i).natAbs ^ 2` without increasing `∑ i, φ (A i - y i)` (by the Monge inequality). When `y (k - 1) - y 0 < n`, the monotone lift wraps at most once around the note clock and hence realizes a rotation `i ↦ i + r`.

## Tables (computed by `scripts/voice_leading.py`, nothing proved)

**Rotations suffice** (`rotations`; first chord through note 0, all second chords): no
counterexample in L1 or L∞ for 3, 4 and 5 notes on 12 notes (12 100, 81 675 and 261 360 pairs)
and 3 notes on 24 (512 072 pairs).

**Maximally even chords reach the bound** (`transpositions`): every J-set of every size on every
note clock up to 24 notes, every transposition: 4 899 cases, none missing (all matchings for up
to 7 notes; rotations only above, where reaching the proved lower bound is enough).

**Smoothness and evenness** (`smooth`). For each chord type (up to transposition), the number of
chords at L1 size 1 and at most 2, and the sum over the `n - 1` transpositions of the least size
to each (Tymoczko's measure; smaller means the chord moves to its transpositions more easily).
Maximally even types starred.

12 notes, 3 notes (19 types):

| type | size 1 | size ≤ 2 | to transpositions |
|---|---|---|---|
| *(0, 4, 8) augmented | 6 | 24 | 36 |
| (0, 3, 7) minor | 6 | 24 | 40 |
| (0, 3, 8) major | 6 | 24 | 40 |
| (0, 3, 6) diminished | 6 | 24 | 48 |
| (0, 2, 7) suspended | 6 | 21 | 48 |

12 notes, 4 notes (43 types):

| type | size 1 | size ≤ 2 | to transpositions |
|---|---|---|---|
| *(0, 3, 6, 9) diminished seventh | 8 | 40 | 32 |
| (0, 2, 5, 8) half-diminished / minor sixth | 8 | 37 | 38 |
| (0, 2, 6, 9) dominant seventh | 8 | 37 | 38 |
| (0, 2, 5, 9) minor seventh / major sixth | 8 | 37 | 40 |
| (0, 2, 6, 8) French sixth | 8 | 34 | 40 |

- Size 1 does not tell chords apart: every chord with no two notes a step apart has `2k`
  neighbours at size 1 (one voice moves one step, either way).
- Size at most 2 is largest exactly for the types whose notes are all at least 3 steps apart
  (3 notes: diminished, minor, major, augmented; 4 notes: the diminished seventh only;
  computed for 3 and 4 notes on 12 notes and 3 notes on 24; for 5 notes on 12, the pentatonic
  ties with (0, 2, 4, 6, 9)).
- The sum to the transpositions puts the maximally even type first (this is Tymoczko's
  Theorem 2 in action) and the major and minor triads, the dominant and half-diminished
  sevenths right behind: the nearly even chords.

24 notes (quarter tones), 3 notes (85 types) and 4 notes (446 types), first places by the sum
to the transpositions:

| 3 notes | to transpositions | 4 notes | to transpositions |
|---|---|---|---|
| *(0, 8, 16) augmented | 144 | *(0, 6, 12, 18) diminished seventh | 144 |
| (0, 7, 15), (0, 7, 16) | 148 | (0, 5, 11, 17), (0, 5, 12, 18) | 150 |
| (0, 6, 15), (0, 7, 14) | 156 | (0, 5, 11, 18), (0, 5, 12, 17) | 152 |

On 24 notes the role of the major and minor triads (nearly even, one step from the even chord)
is taken by **(0, 7, 15) and (0, 7, 16)**: gaps of 7, 8 and 9 quarter tones (350, 400 and 450
cents), nearer to the augmented triad than the usual triads are. These are Cohn's parsimonious
trichord on 24 notes and its mirror image (Cohn 1997, Fig. 9c p. 18), reached here by a
different measure. The usual minor and major
triads, (0, 6, 14) and (0, 6, 16) as types, come later (sum 160). The neutral triad (0, 7, 14) ties with (0, 6, 15) at 156. Not yet heard.

**Nearest to the dominant seventh** (`near`, C7 = {0, 4, 7, 10} on 12 notes): 8 chords at L1
size 1: C minor seventh {0, 3, 7, 10}, C7♭5 {0, 4, 6, 10}, C6 {0, 4, 7, 9}, C major seventh
{0, 4, 7, 11}, C7♯5 {0, 4, 8, 10}, C7sus4 {0, 5, 7, 10}, the diminished seventh {1, 4, 7, 10}
(C♯°7, root raised) and {4, 7, 10, 11}; 29 more at size 2.

## Next

- The statement for every reasonable size (Tymoczko's distribution constraint, PaperLib's weak
  submajorization) on the line and note clock (beyond Monge costs such as L1 and L2).
- Back to Hearsight: `halfSteps` and `largestStep` try six orders; three rotations suffice
  (proved here for every `n ≠ 0` in L1 and L2, and bridged to `triads n`).
