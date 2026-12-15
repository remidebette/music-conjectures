module

public import PaperLib.Combinatorics.DifferenceSet.Supplementary
public import Mathlib.Combinatorics.Additive.Convolution
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Defs

/-!
# The hexachord theorem: a set and its complement have the same intervals

In music: on the twelve-note clock, a chord of six notes and the chord of the six notes left out
have the same interval content. Every interval (counted with its direction, from one note of the
chord to another) occurs as often in one as in the other. More generally, a set `s` of a finite
group `G` and its complement have interval functions that differ by the constant
`|G| - 2 |s|`, so they are equal exactly when `s` holds half the group.

## Statement here

The interval function of a finite set `s` of an additive group is Mathlib's
`s.addConvolution (-s)` (`Mathlib/Combinatorics/Additive/Convolution.lean`): at `x` it counts the
pairs `(a, b)` of `s × s` with `a - b = x`, that is (`card_add_neg_eq_addConvolution_neg`) the
ordered intervals `x` inside `s`. Music theory's interval vector counts unordered interval
classes: for a class `k ≠ n/2` of the `n`-note clock its entry is this count at `k` (one ordered
pair for each unordered one); for the half octave it is half the count.

* `Finset.addDiffCount_eq_addConvolution_neg`: PaperLib's count of differences
  `Finset.addDiffCount A B x` (the pairs of `A × B` with difference `x`) is Mathlib's
  `A.addConvolution (-B) x`.
* `Finset.addConvolution_neg_compl_add`: for every finite group `G` (not necessarily
  commutative), every `s` and every `x`,
  `(sᶜ ⋆ -sᶜ)(x) + 2 |s| = |G| + (s ⋆ -s)(x)`, written in `ℕ` so that nothing is subtracted.
  It also holds at `x = 0`, where both sides count `|G| + |s|`.
* `Finset.addConvolution_neg_compl_eq`: when `2 |s| = |G|`, the two functions are equal.
* `ZMod.addConvolution_neg_compl_eq`: the hexachord theorem on every even note clock `ZMod n`, for
  every set of `n / 2` notes (Babbitt's case: `n = 12`, six notes).

The complement identity is PaperLib's `Finset.addDiffCount_compl_self_add_two_mul_card`
([`PaperLib/Combinatorics/DifferenceSet/Supplementary.lean`](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Combinatorics/DifferenceSet/Supplementary.lean),
release v4.36.0; AI-written and agent-reviewed), stated there for difference families on its own
count of differences, for every finite additive group. This file restates it on Mathlib's
`addConvolution` and draws the music statements: the `b` that `x` takes into `s` split into
those from `s` and those from its complement. The file moves to `KnownResults` once that lemma
is in Tau Ceti or Mathlib.

## Sources

* E. Amiot, *Music Through Fourier Space* (Springer, 2016),
  doi:[10.1007/978-3-319-45581-5](https://doi.org/10.1007/978-3-319-45581-5): Thm 1.27 p. 17,
  Thm 2.26 (Babbitt's theorem as homometry) and Thm 2.27 (for any subset of `ℤ_n` the interval
  contents of the set and its complement differ by a constant) p. 41. Ours is Thm 2.27
  extended to every finite group and to `x = 0`.
* J. Mandereau, D. Ghisi, E. Amiot, M. Andreatta, C. Agon, "Z-relation and homometry in musical
  distributions", *J. Math. Music* 5 (2011) 83-98,
  doi:[10.1080/17459737.2011.608819](https://doi.org/10.1080/17459737.2011.608819)
  (HAL hal-00664776; pages of the preprint): Lemma 7.1 and Thm 7.2 p. 14, for a group with a
  finite Haar measure (compact, not necessarily commutative) and any integrable function `E` with
  complement `1 - E`: the interval contents of `E` and `1 - E` differ by `μ(G) - 2 Re ∫ E`, and
  agree exactly when `Re ∫ E = μ(G)/2`; Cor 7.3 p. 15 (the difference is a constant). Ours is
  the case of a finite group, the counting measure and indicator functions.
* M. Andreatta, C. Guichaoua, N. Juillet, *SIGMA* 20 (2024) 009,
  doi:[10.3842/SIGMA.2024.009](https://doi.org/10.3842/SIGMA.2024.009): history pp. 6-7,
  Thms 2.2-2.4 pp. 10-11, Example 4.3 pp. 15-16 (a finite group with its uniform measure and
  `f(x, y) = x · y` satisfies their hypothesis, so their Thm 2.4 gives the half-size case,
  `addConvolution_neg_compl_eq`, for every finite group; their theorems are about halves only).
* A. L. Patterson, "Ambiguities in the X-ray analysis of crystal structures", *Phys. Rev.* 65
  (1944) 195-201, doi:[10.1103/PhysRev.65.195](https://doi.org/10.1103/PhysRev.65.195): p. 198,
  for `r` of the `n` points of a cycle (`ℤ/n`), the complements of two homometric sets are
  homometric, and for `n` even and `r = n/2` a set is congruent or homometric to its complement;
  stated with the proofs left for later. M. J. Buerger, "Proofs and generalizations of
  Patterson's theorems on homometric complementary sets", *Z. Kristallogr.* 143 (1976) 79-98,
  doi:[10.1524/zkri.1976.143.jg.79](https://doi.org/10.1524/zkri.1976.143.jg.79): proofs in
  every dimension, Theorem (i) p. 89, Theorem (ii) p. 92 (by exchanging points of the set with
  points of its complement, pp. 89-92).
* E. Regener, "On Allen Forte's theory of chords", *Perspectives of New Music* 13 (1974) 191-212,
  [jstor 832374](https://www.jstor.org/stable/832374): on 12 notes, the complement has `12 - 2p`
  more of every directed interval, p. 202; the proof pp. 203-204, through the number of common
  notes of two sets and of their complements (`12 - |A| - |B|` plus that of the sets).
* H. J. Wilcox, "Group tables and the generalized hexachord theorem", *Perspectives of New Music*
  21 (1982/83) 535-539, [jstor 832891](https://www.jstor.org/stable/832891): on 12 notes, through
  the table of differences of a twelve-tone row, pp. 536-538: every row of a group table holds each
  element once (his Theorem 1, p. 537), so an interval found `n` times among the `k` notes of a
  chord is found `n + 12 - 2k` times among the others (p. 538); the same for two chords and their
  complements, and a result of Lewin 1960, pp. 538-539.
* D. Lewin, "The intervallic content of a collection of notes, intervallic relations between a
  collection of notes and its complement: an application to Schoenberg's hexachordal pieces",
  *J. Music Theory* 4 (1960) 98-101, [jstor 843053](https://www.jstor.org/stable/843053): the
  complement form on 12 notes. His 1959 paper, *J. Music Theory* 3, 298-301,
  [jstor 842856](https://www.jstor.org/stable/842856), defines the interval function between two
  sets and is about recovering one set from it, not about complements (`ZModHexachord.lean`).

PaperLib's proof is the count of Wilcox (pp. 537-538) and Regener (p. 203), for every finite
group, not only `ℤ/12`.
-/

@[expose] public section

open scoped Pointwise

namespace Finset

variable {G : Type*} [AddGroup G] [DecidableEq G]

/-- PaperLib's count of the differences `x` between `A` and `B` is Mathlib's convolution of `A`
with `-B`. -/
theorem addDiffCount_eq_addConvolution_neg (A B : Finset G) (x : G) :
    addDiffCount A B x = A.addConvolution (-B) x := by
  rw [addDiffCount_def]
  exact card_add_neg_eq_addConvolution_neg A B x

variable [Fintype G]

/-- **The complement theorem** (Regener 1974, p. 204, and Wilcox, p. 538, on 12 notes; Amiot 2016,
Thm 2.27 p. 41, for `ℤ_n`; Mandereau et al., Lemma 7.1 p. 14, for compact groups), for every
finite group: the interval functions of a set and of its complement differ by
`|G| - 2 |s|`, at every `x`. Written without subtraction; PaperLib's
`addDiffCount_compl_self_add_two_mul_card`. -/
theorem addConvolution_neg_compl_add (s : Finset G) (x : G) :
    sᶜ.addConvolution (-sᶜ) x + 2 * s.card = Fintype.card G + s.addConvolution (-s) x := by
  simpa only [addDiffCount_eq_addConvolution_neg] using addDiffCount_compl_self_add_two_mul_card s x

/-- **The hexachord theorem for any finite group**: a set holding half the group and its
complement have the same interval function. -/
theorem addConvolution_neg_compl_eq (s : Finset G) (h : 2 * s.card = Fintype.card G) :
    sᶜ.addConvolution (-sᶜ) = s.addConvolution (-s) := by
  funext x
  have := addConvolution_neg_compl_add s x
  omega

end Finset

namespace ZMod

/-- **The hexachord theorem** (Babbitt; Amiot 2016, Thm 1.27 p. 17 and Thm 2.26 p. 41) on every
even note clock: on `ZMod n`, a set of `n / 2` notes and the notes left out have the same interval
function. Babbitt's case is `n = 12` with six notes. -/
theorem addConvolution_neg_compl_eq {n : ℕ} [NeZero n] (s : Finset (ZMod n))
    (h : 2 * s.card = n) : sᶜ.addConvolution (-sᶜ) = s.addConvolution (-s) :=
  Finset.addConvolution_neg_compl_eq s (by rw [ZMod.card]; exact h)

end ZMod
