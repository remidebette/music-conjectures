module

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

* `Finset.addConvolution_neg_self_eq_card_filter`: the count at `x` is the number of `b ∈ s` with
  `x + b ∈ s` (the notes of `s` that the interval `x` takes back into `s`).
* `Finset.addConvolution_neg_compl_add`: for every finite group `G` (not necessarily
  commutative), every `s` and every `x`,
  `(sᶜ ⋆ -sᶜ)(x) + 2 |s| = |G| + (s ⋆ -s)(x)`, written in `ℕ` so that nothing is subtracted.
  It also holds at `x = 0`, where both sides count `|G| + |s|`.
* `Finset.addConvolution_neg_compl_eq`: when `2 |s| = |G|`, the two functions are equal.
* `ZMod.addConvolution_neg_compl_eq`: the hexachord theorem on every even note clock `ZMod n`, for
  every set of `n / 2` notes (Babbitt's case: `n = 12`, six notes).

The proof counts: the `x + b ∈ s` with `b` in `s` or not add up to `|s|` (translation is a
bijection), and the `b ∉ s` with `x + b` in `s` or not add up to `|sᶜ|`.

PaperLib (Google DeepMind's formal-papers, AI-written, not importable from `KnownResults`) has the
same identity for every finite additive group, on its own count of differences:
`Finset.addDiffCount_compl_self_add_two_mul_card` in
[`PaperLib/Combinatorics/DifferenceSet/Supplementary.lean`](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Combinatorics/DifferenceSet/Supplementary.lean)
(v4.36.0), stated for difference families. This file is the Mathlib-only version, on Mathlib's
`addConvolution`; `KnownResultsPaperLib/Combinatorics/Additive/HexachordDiffCount.lean` shows that
the two statements follow from each other.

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

The count in the proof below is Wilcox's (pp. 537-538) and Regener's (p. 203): the elements that
`x` takes into `s` split into those from `s` and those from its complement. Written here for every
finite group, not only `ℤ/12`.
-/

@[expose] public section

open scoped Pointwise

namespace Finset

variable {G : Type*} [AddGroup G] [DecidableEq G]

/-- The interval function of `s` at `x` counts the `b ∈ s` that the interval `x` takes back into
`s`: the pair `(x + b, b)` is the one of `s × s` whose difference is `x`. -/
theorem addConvolution_neg_self_eq_card_filter (s : Finset G) (x : G) :
    s.addConvolution (-s) x = (s.filter fun b => x + b ∈ s).card := by
  -- Mathlib's `card_inter_vadd`: the count is `#(s ∩ (x +ᵥ s))`, the notes common to `s` and
  -- its transposition by `x` (Lewin's reading); that set is `x +ᵥ` the filter.
  rw [← card_inter_vadd, ← card_vadd_finset x (s.filter fun b => x + b ∈ s)]
  congr 1
  ext a
  simp only [mem_inter, mem_vadd_finset, mem_filter, vadd_eq_add]
  constructor
  · rintro ⟨ha, b, hb, rfl⟩
    exact ⟨b, ⟨hb, ha⟩, rfl⟩
  · rintro ⟨b, ⟨hb, ha⟩, rfl⟩
    exact ⟨ha, b, hb, rfl⟩

variable [Fintype G]

/-- Translating by `x` is a bijection: as many `b` of the group are taken into `s` as `s` has
elements. -/
theorem card_filter_add_mem (s : Finset G) (x : G) :
    (univ.filter fun b => x + b ∈ s).card = s.card := by
  rw [← card_vadd_finset (-x) s]
  congr 1
  ext b
  simp [mem_neg_vadd_finset_iff]

/-- **The complement theorem** (Regener 1974, p. 204, and Wilcox, p. 538, on 12 notes; Amiot 2016,
Thm 2.27 p. 41, for `ℤ_n`; Mandereau et al., Lemma 7.1 p. 14, for compact groups), for every
finite group: the interval functions of a set and of its complement differ by
`|G| - 2 |s|`, at every `x`. Written without subtraction. -/
theorem addConvolution_neg_compl_add (s : Finset G) (x : G) :
    sᶜ.addConvolution (-sᶜ) x + 2 * s.card = Fintype.card G + s.addConvolution (-s) x := by
  rw [addConvolution_neg_self_eq_card_filter sᶜ x, addConvolution_neg_self_eq_card_filter s x]
  -- The `b` taken into `s` by `x`, split by whether `b` is in `s`.
  have e1 : (univ.filter fun b => x + b ∈ s).filter (fun b => b ∈ s) =
      s.filter fun b => x + b ∈ s := by
    ext b
    simp only [mem_filter, mem_univ, true_and]
    exact and_comm
  have e2 : (univ.filter fun b => x + b ∈ s).filter (fun b => ¬ b ∈ s) =
      sᶜ.filter fun b => x + b ∈ s := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_compl]
    exact and_comm
  have h1 : (s.filter fun b => x + b ∈ s).card + (sᶜ.filter fun b => x + b ∈ s).card =
      (univ.filter fun b => x + b ∈ s).card := by
    rw [← e1, ← e2]
    exact card_filter_add_card_filter_not _
  -- The `b` outside `s`, split by whether `x` takes them into `s`.
  have e3 : (sᶜ.filter fun b => ¬ (x + b ∈ sᶜ)) = sᶜ.filter fun b => x + b ∈ s :=
    filter_congr fun b _ => by simp
  have h2 : (sᶜ.filter fun b => x + b ∈ sᶜ).card + (sᶜ.filter fun b => x + b ∈ s).card =
      sᶜ.card := by
    rw [← e3]
    exact card_filter_add_card_filter_not _
  have h3 : s.card + sᶜ.card = Fintype.card G := card_add_card_compl s
  have h4 : (univ.filter fun b => x + b ∈ s).card = s.card := card_filter_add_mem s x
  have h5 : (s.filter fun b => x + b ∈ s).card ≤ s.card := card_filter_le _ _
  omega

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
