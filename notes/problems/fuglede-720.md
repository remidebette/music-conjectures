# 60 onsets on 720 pulses

Part of [fuglede-dim-1.md](fuglede-dim-1.md). **Settled, in Lean**: `TilingCanons.fugledeOnClock_sevenTwenty`
(`MusicConjectures/Metre/SevenTwenty/SpectralSevenTwentyEqualThirds.lean`), with the three standard axioms and no
hypothesis. The other files named below are in the same folder. Two preprints of late December 2026, not refereed, claim families
of lengths that include this one (J. Liang, doi:10.5281/zenodo.25594049; S. Gengorō, doi:10.5281/zenodo.25688499; see
[fuglede-literature.md](fuglede-literature.md)). The proof here does not use them. The question was: does every
spectral rhythm of 60 onsets on 720 = 2⁴·3²·5 pulses tile? It is the only size that our general theorems leave on 720 pulses.
The proof rests on case trees that the kernel checks; no proof without cases is known to us.

`A` is such a rhythm and `B` a spectrum of it, both of size 60 = 2²·3·5.

## State in Lean

**First part**, `TilingCanons.fugledeOnClock_sevenTwenty_of_equalThirds` (`SpectralSevenTwenty.lean`): Fuglede's conjecture
holds on 720 pulses if `EqualThirds720` holds. It contains:

- the sizes other than 60;
- if `A` does not tile, both places in base 3 are linked, since with one place the question is that of 60 onsets on 240
  pulses (`linkedThree_of_not_isTiling`);
- then the pair is in one of the 38 patterns of class sizes, in one of the two orders (`exists_inPattern_of_not_isTiling`);
- for 35 patterns a case tree with integer certificates, checked by the kernel, leaves nothing. These trees do not use
  which of the two rhythms fails to tile, so they cover both orders.

**Second part, `equalThirds720 : EqualThirds720`**: patterns 33, 35 and 37, by finer counts (next section). There `B` has
20 onsets in each class modulo 3, and `A` has (12, 12, 36), (12, 24, 24) or (15, 15, 30). The case trees of the first part
are far too large there: an earlier run of
`fuglede_720_tree.py`, with the numbers `M_9` fixed one by one, closed all the choices of sizes, but 4.1 of its 4.4
million cases are in these three patterns. That run took `A` as the side that does not tile and the smaller sizes first,
so it covers one order only: it is not a proof of 720, even on paper.

## The last three patterns

Let `B` have 20 onsets in each class modulo 3 and `A` not, and let one of the two not tile. Read orders modulo 80 as
the order of the difference in the factor `ℤ/80`.

1. *`Φ_9` divides the mask of `A`* (`EqualThirds.occurs_nine`, `card_nine_eq`). By the section on full classes, `B`
   misses an order `d > 1` modulo 80. Two residues modulo 80 that differ by an order `d` cannot both occur, so at most 40
   residues occur, and two onsets of `B` agree modulo 80. Their difference has order 3 or 9, and 3 is excluded.
   So the three children modulo 9 of each class `A_s` have equal sizes: (4, 4, 12), (4, 8, 8) or (5, 5, 10).
2. *Two kinds of differences are missing* (`SpectralClassMissing.lean`). There is an order `d ∣ 80`, `d > 1`, such that `B`
   has a difference of order `d` or `3 d` and none of order `9 d`; and an order `e` such that `A` has a difference of
   order `e` and none of order `3 e`. Otherwise take one child in each class `A_s`: 20 onsets `X`, whatever the
   choice. `X` and a class `B_t` are a spectral pair, and both `A` and `B` tile.
3. *A binary place* (`SpectralBinaryPlace.lean`). `A` has a difference of order `16 m`, and one of order `8 m`, `m` odd.
   If not, that binary digit can be erased, and the question is that of 60 onsets on 360 pulses, where the sets with one
   spectrum have a common complement.
4. *Finer counts* (`SpectralClassForms.lean`, `SpectralClassCounts.lean`). The pairs are counted by order modulo 80 and by
   the two classes modulo 9: for `A`, same child of `A_s`, other child of `A_s`, or the classes `s ≠ t`; for `B`, same
   class modulo 9, same class modulo 3, or neither. For weights `w`, `w'` on the classes modulo 9 and an order `q ∣ 80`, the sum of
   `Â_w(ξ) · conj Â_w'(ξ)` over the frequencies `ξ` of order `q` is a combination of these counts by Ramanujan sums. It is at
   least 0 when `w = w'`, and it is 0 when an order that occurs on the other side makes one factor vanish.

**The contradiction** is found by computer and checked by the kernel. `scripts/fuglede_equal_thirds_search.py` looks for
sets of orders, present or absent, that facts 1 and 4 exclude, until no choice of orders satisfies facts 2 and 3, the
missing orders modulo 80 and 144 and the powers of 2 and 3. `scripts/fuglede_equal_thirds.py` gives each set a certificate in natural
numbers, on the counts of one side only, and writes a case tree on the orders whose repeated parts are proved once.

| Sizes of the children | Certificates | Case trees | Leaves | Kernel, one file |
|---|---|---|---|---|
| (4, 4, 12) | 764 | 3,297 | 21,387 | 53 s |
| (4, 8, 8) | 758 | 2,383 | 23,964 | 54 s |
| (5, 5, 10) | 1,085 | 3,114 | 31,275 | 77 s |

What made the difference with the earlier trees (facts 1 to 3 as extra rules on the counts by order alone did not close in
3,000 cases): the counts by class, contradictions learned from refuted choices instead of a tree split by split, and shared
parts.

## Why the known steps fail

| Step | What it would need | Here |
|---|---|---|
| Unused prime | an odd prime of 720 that does not divide 60 | 3 and 5 both do |
| Cofactor | 45, 80 or 144 divides 60 | none does |
| Erasing the digits in base 3 | cofactor 80 less than 3·20 | 80 > 60 |
| Erasing the digits in base 5 | cofactor 144 less than 5·12 | 144 > 60 |
| Keeping one digit in base 3 (`c p`, `p = 3`, `c = 20`) | `20 < 3 s` for each prime `s` of 20 | fails for 2 and for 5 |
| Keeping one digit in base 5 (`c = 12`) | nothing to drop: 5 divides 720 once | no use |
| The size `p q r` | 30 onsets | 60 = 2·(2·3·5) |
| Odd size, missing order | a size prime to 2 | 60 is even |
| Lemma 4 (interleaving) | that the rhythms tile, which is the question | circular |

**What would be enough.** If only one place in base 3 is linked ([fuglede-large-prime.md](fuglede-large-prime.md),
"Keeping one digit"), all is reduced to 60 onsets on 240 = 2⁴·3·5 pulses, and there 15 divides 60: the cofactor step
ends the proof. There are two places in base 3, so the question is whether both can be linked at once.

## Is it stated elsewhere?

Not in what we have at hand.

- Lean projects: `Er1c0v0/fuglede-cyclic-lean` has `(pqr)²` for every size (900, not 720) and any powers for the size
  `pqr` only (30, not 60); its transfer theorem has the condition that fails above. `kbtit25` has `p²q²r` and
  `p²q²r²`: 720 has 2⁴. Uyar's Theorem C asks for `3 > 2⁴`.
- Papers: T. Fallon, G. Kiss, A. Mayeli, G. Somlai, arXiv:2308.16277v4, have `p²q²r` with `r > p²q²`. Andersen's Theorem 6
  asks for at most one repeated odd prime power with `p > 2^(a-1)`, here `3 > 8`. One web search for `p^n q² r` and for the
  order 720 found nothing more.

## Counting pairs is not enough (computed)

`scripts/fuglede_pair_counts.py 720 60` asks for numbers of pairs by order, for `A` and `B`, that satisfy the
inequalities behind the former case tree for 360, and that rule out each standard complement. An integer program
solver finds some in 3 minutes, for example

- `A`: 2: 15, 3: 30, 5: 60, 8: 15, 12: 30, 15: 120, 18: 45, 72: 15, 80: 120, 90: 180, 144: 180, 240: 180, 360: 360,
  720: 420;
- `B`: 2: 10, 3: 60, 5: 80, 6: 20, 15: 160, 36: 60, 40: 60, 80: 20, 120: 120, 144: 180, 180: 300, 240: 40, 720: 660.

These are counts only: nothing says that a rhythm has them. But a case tree on these inequalities cannot close the
size, and another constraint is needed. The counts ignore the sizes of the classes modulo 3 and 9.

## The sizes of the classes modulo 3 and 9

On paper, checked by hand once. `A_s` is the part of `A` in the class `s` modulo 3, `A_(s,u)` its three children modulo 9;
the same for `B_t`, `B_(t,v)`.

**Three projections.** For a class `A_s` and a class `B_t`, the matrix `(1/60) Σ_(y in B_t) χ((a - a') y)` on `A_s` is a
projection `P_t`, and `P_0 + P_1 + P_2 = 1`. Up to a diagonal change of basis the entries between two different children of
`A_s` are the same for the three `t`. So on one child the diagonal blocks `E_t` have a sum equal to 1 and the same
`E_t - E_t²`. Three such matrices commute with that common matrix, and on each of its eigenspaces `E_t = λ + (1 - 2λ) R_t`,
`R_t` a projection, with `ΣR_t = (1 - 3λ)/(1 - 2λ)`, less than 1 unless `λ = 0`. So `λ` is 0 or 1/3. With
`m_s` the dimension of the part `λ = 1/3`:

    |A_(s,u)| · |B_t| = 20 m_s + 60 r,  r ≥ 0 an integer that depends on s, u, t,

with one `m_s` for the three children. The matrix lemma itself (`eigenvalues_mem` and `trace_eq_third_add_nat`:
three PSD Hermitian matrices summing to `1` with a common `E_t - E_t²` have eigenvalues in `{0, 1/3, 1}` and trace
`m / 3 + r`) is now **proved in Lean** in `MusicConjectures/Metre/SevenTwenty/ThreeProjections.lean` (pure Mathlib,
2.2 s, standard axioms), and its application to `720, 60` (`|A_{s,u}| · |B_t| = 20 m + 60 r`, with per-child `m`)
is **proved in Lean** in `MusicConjectures/Metre/SevenTwenty/SpectralSevenTwentyClasses.lean`
(`card_child_mul_card_eq_of_rowOrth_same_m`, and `exists_card_class_eq` in `SpectralSevenTwentyLinks.lean`, with **one common `m_s`** for all three children of each class `s` modulo 3,
proved via the triple-product identity `3 F_{u,u''} F_{u'',u'} = |A| F_{u,u'}` and trace cyclicity; 10 s,
standard axioms). The place 1 is linked when some `m_s` is positive. The same holds with `A` and `B`
exchanged, for the place 2. This contains the child cut. Moreover 60 divides `|A_s| · |B_t|`, and a class modulo 45 has at
most 4 elements, so a class modulo 9 at most 20. `scripts/fuglede_720_classes.py` lists the sizes left when both
places are linked: 38 patterns, up to the exchange of `A` and `B`.

## Full classes modulo 80 or 144: the rhythm tiles

A class of `A` or `B` modulo 80 has at most 3 elements, and one modulo 144 at most 5.

**If all the nonempty classes of `A`, or all those of `B`, modulo 80 have 3 elements, `A` tiles.** The elements of a class
differ by the order of a level of the other set in base 3; there is only one, 3 or 9, as 9 does not divide 60.

- *`B`, order 3.* `B` is `B'` with 0, 240, 480 added, `|B'| = 20`. Each `A_s` has 20 elements and spectrum `B'`; 3 does not
  divide 20, so both can be read modulo 80. Let `D` be the common complement in `ℤ/80` for the image of `B'`
  (80 has two prime factors: *Base* in [fuglede-large-prime.md](fuglede-large-prime.md)). Then the
  pulses equal to an element of `D` modulo 80 and to 0, 3 or 6 modulo 9 are a complement of `A`: a collision is between
  two elements of one `A_s`.
- *`B`, order 9.* The triples of `B` have the three residues modulo 3, and the three children of each `A_s` have equal
  sums at the characters of order 9 times a divisor of 80. Let `B'` be the 20 elements of `B` that are 0 modulo 3, one of
  each triple, and `X` one child of each `A_s`, chosen in any way: 20 elements too. For `y ≠ y'` in `B'`, `y - y'` has order
  `d` or `3 d` with `d ∣ 80`, `d > 1`. Adding elements of the two triples, there is a difference of order `9 d`, so the
  children of `A_s` have the same sum at `d`, and the sum over `X` is a third of the sum over `A`, which is 0. So `X`
  and `B'` are a spectral pair, and both can be read modulo 80. With `D` as before, take the residues 0, 1, 2 modulo 9:
  two elements that collide do not differ by an order 3 in base 3, so some choice of children keeps both.
- *`A`, order 3.* `A` is periodic, and a shorter cycle decides.
- *`A`, order 9.* Each `A_s` has the same image modulo 80, 20 elements; as before it is spectral there, with a complement
  `D`. The residues 0, 3, 6 modulo 9 with `D` give a complement of `A`.

**The same modulo 144, with 5 elements**: there is only one place in base 5, and `D` is taken in `ℤ/144`.

**So an order is missing.** By the reduction modulo 3, if each order `d > 1` that divides 80 is the order of a difference of
`A` modulo 80, all the classes of `B` modulo 80 have a multiple of 3 elements, so 3. So a rhythm that does not tile
misses an order modulo 80, and one modulo 144; and so does its spectrum. The mod-`p` cyclotomic reduction
(`dvd_card_class_of_cyclotomic_dvd`), the class-size bound mod 80 (`card_class_80_le_three`), and the
missing-order implications from non-full classes (`exists_missing_order_80_of_not_full`,
`exists_missing_order_144_of_not_full`) are now **proved in Lean** in
`MusicConjectures/Metre/SevenTwenty/SpectralSevenTwentyFullClasses.lean` (2.4 s, standard axioms).
The full-class tiling lemmas for order `p` (`isTiling_of_full_B_ord_p`, `isTiling_of_full_A_ord_p`),
all of modulo `144` (`isTiling_of_full_144_720`), and the resulting missing order mod `144` for a non-tiling
set (`exists_missing_order_144_of_not_tiling`) are now **proved in Lean** in
`MusicConjectures/Metre/SevenTwenty/SpectralSevenTwentyTiling.lean` (3.4 s, standard axioms).
All of modulo `80` (both order `3` and order `9`, for both `A` and `B`, `isTiling_of_full_80_720`) and the
resulting missing order mod `80` for a non-tiling set (`exists_missing_order_80_of_not_tiling`) are now
**proved in Lean** in `MusicConjectures/Metre/SevenTwenty/SpectralSevenTwentyOrd9.lean` (6.7 s,
standard axioms).

## Together, no case is left (computed)

`scripts/fuglede_720_counts.py` adds these conditions to the pair counts: the sizes of the classes modulo 3 and 9 with
both places linked, those modulo 5 and modulo the powers of 2 (`|A_u| · |B_r| = 12 m + 60 r` in base 5; 60 divides the
products in base 2), and a missing order modulo 80 for `A` and for `B`. The integer program solver answers that there
is no solution, in 7.5 minutes. With a missing order modulo 144 as well, it says the same in 5.5 minutes. On 40 spectral
pairs built at random the size conditions hold (`--check 40`).

If so, a rhythm of 60 onsets on 720 pulses that does not tile has at most one linked place in base 3; then it reads on
240 pulses, where the cofactor step gives a complement. So **every spectral rhythm of 60 onsets on 720 pulses would tile**.
This was not a proof: the solver gives no certificate. The proof is in "State in Lean" above.

Three controls:

- The solver also finds nothing without any missing order (`--exclude`, 9.5 minutes): the section on full classes may
  not be needed.
- When rhythms that tile are allowed (`--free --exclude`), it finds counts with both places linked in 2.5 minutes: the
  conditions do not contradict each other.
- On 60 spectral pairs built at random, the eigenvalues of the blocks `E_t` were computed: 0, 1/3 and 1 only, the same
  `m_s` for the three children, and the size equation holds. `m_s` was positive for 87 classes, all with `|B_t| = 20`. Of
  150 such pairs none has both places linked, so that case itself was not met on a real pair.

## The place in base 5, and Andersen's theorem

The equation in base 5, `|A_u| · |B_r| = 12 m + 60 r`, with one `m` for all classes, is a case of Andersen,
doi:10.5281/zenodo.25637946, Thm 1 p. 2: an odd prime `P` that divides the length once, and `P m₀` onsets. Here `P = 5`,
`m₀ = 12`. He adds that `m = 12` makes each class of `A` and each class of `B` a spectral pair of 12 onsets on 144
pulses; the classes of `A` then share a spectrum, so a complement (144 has two prime factors), and `A` tiles.

For `0 < m < 12` the sizes can be listed: 187 choices of `m` and of the two size patterns, up to exchange. In 149 of
them one of `A`, `B` has 12 elements in each class modulo 5; in the other 38 neither has, for example
`(6, 6, 6, 6, 36)` with `(10, 10, 10, 10, 20)`. In the exact tree (`fuglede_720_tree.py`), a split on these
patterns does not help: on one choice of sizes modulo 3 and 9 it takes 970 cases in all instead of 415.

What the other articles offer for this size, and the limits of pair counts, is in
[fuglede-literature.md](fuglede-literature.md).
