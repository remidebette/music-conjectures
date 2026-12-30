# Which abelian groups the Sidon cases leave open (Green 31, abelian version)

Left to Solve: [Green31…abelian](https://lefttosolve.com/p/Green31.green_31.variants.abelian).
Lean: `MusicConjectures/Chords/GreenSidon.lean` (the bridge) and the `Sidon*` files of
`KnownResults/Combinatorics/Additive/`.
Learning path: [`../learning/sidon.md`](../learning/sidon.md).
Plan toward a general proof: [`green31-sidon-plan.md`](green31-sidon-plan.md).

## The question in plain words

Take a finite abelian group `G` of order `n`. A **Sidon set** in `G` is a set where two sums
`a + b` and `c + d` are equal only for the same pair. On a note clock, it is a chord where no
interval comes back. B. Green asks if every `G` has a Sidon set of at least `0.01 √n` elements
(*100 open problems*, problem 31).

## What the Lean files prove

`GreenSidon.abelianStatement_of` gives the statement for `G` when one of these is true:

1. `n ≤ 562 500 000 000`.
2. `n ≤ 1250 · e`, where `e` is the exponent of `G`.
3. `G` is a product of at most 11 cyclic groups.
4. `p • x = 0` for all `x`, for a prime `p ≤ 10 000`.
5. `G` is `F × F` for a finite field `F`.
6. `G` is `(ℤ / 4) ^ m`, a product of clocks of four notes.
7. `G` is `(ℤ / 9) ^ m`, a product of clocks of nine notes.
8. `G` maps onto `(ℤ / 4) ^ a` and `n ≤ 10 000 · 4 ^ a`. So `(ℤ / 4) ^ a × (ℤ / 2) ^ b` for
   `b ≤ 13`.
9. `G` maps onto `(ℤ / 9) ^ a` and `n ≤ 2 500 · 9 ^ a`. So `(ℤ / 9) ^ a × (ℤ / 3) ^ b` for
   `b ≤ 7`.
10. `G` has a subgroup isomorphic to `F × F` for a finite field `F` of index at most `10 000`.
11. `G` has a subgroup `H` with `p • x = 0` for all `x ∈ H` (`p` prime) and `p · n ≤ 10 000 · |H|`.
    So `(ℤ / 4) ^ a × (ℤ / 2) ^ b` for all `b` when `a ≤ 12` (and `a = 13` with `b` odd via
    case 10), and `(ℤ / 9) ^ a × (ℤ / 3) ^ b` for all `b` when `a ≤ 7` (and `a = 8` with `b` even
    via case 10).
12. `G` maps onto `ℤ / (p ^ m - 1) × (ℤ / p) ^ m` (`p` prime, `m ≥ 1`) with
    `n ≤ 10 000 · (p ^ m - 1) ^ 2` (split torus / hyperbola).
13. `G` maps onto `ℤ / (p ^ m + 1) × (ℤ / p) ^ m` (`p` prime, `m ≥ 1`) with
    `n ≤ 2 500 · (p ^ m) ^ 2` (nonsplit torus / Cayley circle).
14. `G` maps onto the elliptic generalised Jacobian `GenJacTwo W` (for any affine Weierstrass
    curve `W` over a finite field `F`) with `n ≤ 2 500 · (|W.Point| - 1) ^ 2`.
15. `G` maps onto the untwisted product `W.Point × F` (for any affine Weierstrass curve `W` over
    a finite field `F` with `(|W.Point| : F) ≠ 0`) with `n ≤ 2 500 · (|W.Point| - 1) ^ 2`.

Case 6 uses Witt vectors of length two over a field `F` with `2 ^ m` elements. This group is
`(ℤ / 4) ^ m`. The Teichmüller lifts `τ x = (x, 0)` add as `τ a + τ b = (a + b, a b)`. The sum and
the product fix the pair `{a, b}`, so the `2 ^ m` lifts form a Sidon set (`SidonWittTwo.lean`,
`SidonClocksOfFour.lean`).

Case 7 uses Witt vectors of length two over a field `F` with `3 ^ m` elements, written out in
`MusicConjectures/Chords/SidonClocksOfNine.lean`. The carry of a sum is `-a₀ b₀ (a₀ + b₀)`, and the
group is `(ℤ / 9) ^ m`. The lifts add as `τ a + τ b = (a + b, -a b (a + b))`. A sum `a + b ≠ 0`
and the carry give the product, so the pair. The sum `0` gives only `b = -a`. So keep one element
of each pair `{x, -x}`, and `0`: the lifts of this half set form a Sidon set of `(3 ^ m + 1) / 2`
elements. This construction was not found in the literature.

Cases 8 and 9 lift a Sidon set along a map onto a quotient, as in Babai–Sós Corollary 5.7: pick
one element over each element of the set. The lift keeps the size, and the group is larger by the
order `k` of the kernel. So the bound `0.01 √n` holds when `√k ≤ 100` for `(ℤ / 4) ^ a`, and when
`√k ≤ 50` for `(ℤ / 9) ^ a`, whose set has about `√(9 ^ a) / 2` elements.

Cases 10 and 11 are the dual subgroup form of Babai–Sós Corollary 5.7: a Sidon set in a subgroup
`H ≤ G` is already a Sidon set in `G`, losing a factor `√[G : H]` (or `√(p · [G : H])` when
`H` is elementary abelian of odd rank). This closes the small-`a` side of the mixed-clock
families for arbitrarily large `b`: `(ℤ / 4) ^ a × (ℤ / 2) ^ b` for `a ≤ 12` (and `a = 13` when
`b` is odd) and `(ℤ / 9) ^ a × (ℤ / 3) ^ b` for `a ≤ 7` (and `a = 8` when `b` is even).

Cases 12 and 13 come from generalised Jacobians of `ℙ¹` with moduli of degree three
(Forey–Fresán–Kowalski, *IMRN* 2024), proved in `MusicConjectures/Chords/SidonTorus.lean`:

- Case 12 uses the hyperbola `{(x, x⁻¹) : x ∈ Fˣ}` in `Additive Fˣ × F ≃+ ℤ / (q - 1) × (ℤ / p) ^ m`
  (`q = p ^ m`). If `x₁ x₂ = x₃ x₄` and `x₁⁻¹ + x₂⁻¹ = x₃⁻¹ + x₄⁻¹`, multiplying the second by
  `x₁ x₂` gives `x₁ + x₂ = x₃ + x₄`, fixing `{x₁, x₂}`. This is a strict Sidon set of `q - 1`
  elements.
- Case 13 uses the norm-1 subgroup `T₁ = {u ∈ Kˣ | u ^ (q + 1) = 1}` of `K = F_{q ^ 2}` and the
  order-`q` additive subgroup `V = {v ∈ K | v ^ q + v = 0}`. On a half-set `H ⊆ T₁ \ {1}` (one
  element from each `{u, u⁻¹}`), `u ↦ (u, (u - 1)⁻¹ - (u₀ - 1)⁻¹)` lands in `Additive T₁ × V ≃+
  ℤ / (q + 1) × (ℤ / p) ^ m` and is a strict Sidon set of `⌈q / 2⌉` elements.

Both lift to bounded-kernel extensions and cover groups of arbitrarily high `p`-rank that none of
cases 1–11 reached (such as `ℤ / (2 ^ m - 1) × (ℤ / 2) ^ m` and `ℤ / (2 ^ m + 1) × (ℤ / 2) ^ m`
for `m ≥ 20`).

Cases 14 and 15 come from the genus-1 generalised Jacobian `J_{2O}(W)` of an arbitrary affine
Weierstrass curve `W` over a finite field `F`, proved in
`MusicConjectures/Chords/SidonElliptic.lean` (no `W.a₁ = 0` or `IsDedekindDomain` restriction, so
ordinary curves in characteristic `2` are included):

- Case 14 builds the abelian group `GenJacTwo W` on `W.Point × F` using the chord-slope `2`-cocycle
  (`pointSlope W P (-P) = -W.a₁` for `P ≠ 0`), proved via the `t¹`-to-`t⁰` coefficient ratio at
  `O`. On a half-set `H ⊆ W.Point \ {0}` picking one point from each `{P, -P}`, `P ↦ (P, 0)` is a
  Babai–Sós Sidon set with `|W.Point| - 1 ≤ 2 · |S|`. When `char(F) ∣ |W.Point|` and a `p`-torsion
  point `P` has `(p • ⟨P, 0⟩).val ≠ 0`, `⟨P, 0⟩` has exact order `p²` (non-split extension).
- Case 15 splits `GenJacTwo W ≃+ W.Point × F` canonically whenever `(|W.Point| : F) ≠ 0`
  (i.e. `char(F) ∤ |W.Point|`), transferring the same Sidon set to the untwisted product
  `W.Point × F`.

## The groups left

A group is left when all seventeen conditions are false. Condition 3 is false exactly when some prime
`p` has `p`-rank at least 12, that is, `G` holds `(ℤ / p) ^ 12`. So `p ^ 12` divides `n`.

- **The smallest order left is `562 500 001 792 = 2 ^ 11 · 274 658 204`.** It is the first
  multiple of `2 ^ 12` above the bound of condition 1. One group of this order is left:
  `(ℤ / 2) ^ 11 × ℤ / 274 658 204`. Its 2-rank is 12, its exponent is `n / 2048`, and it is not
  elementary.
- **Elementary groups.** `(ℤ / p) ^ k` is left only for `p > 10 000` and `k` odd, `k ≥ 13`. An
  even `k` is condition 5, `k ≤ 11` is condition 3.
- **Bounded exponent.** These families stay open in the literature:
  - `(ℤ / 4) ^ a × (ℤ / 2) ^ b` with `a ≥ 13` (`a ≥ 14` if `b` is odd) and `b ≥ 14`. For `b ≤ 13`
    it is case 8; for `a ≤ 12` it is case 11.
  - `(ℤ / 9) ^ a × (ℤ / 3) ^ b` with `a ≥ 8` (`a ≥ 9` if `b` is even) and `b ≥ 8`. For `b ≤ 7` it
    is case 9; for `a ≤ 7` it is case 11.
  - `(ℤ / p²) ^ k` for a prime `p ≥ 7` (the case `p = 5`, `(ℤ / 25) ^ k`, is now closed with
    `|S| ≥ 0.12 √n`, asymptotically `(0.125 - o(1)) √n`, for every `k ≥ 1` by
    `SidonClocksOfTwentyFiveCone.lean`, PR #305, improving `SidonClocksOfTwentyFive.lean`, PR #299,
    and extended to index-`≤ 144` subquotients in `SidonReduction.lean`, covering
    `(ℤ / 25) ^ k × (ℤ / 5) ^ b` for `b ≤ 3`).
  - `(ℤ / 8) ^ k`.

  In these groups no relative difference set with parameters `(n, n, n, 1)` exists (Zhou; Pott,
  Schmidt and Zhou). That rules out the analogue of the Teichmüller set, not a Sidon set of
  `c √n` elements.

All the orders left are above `5.6 · 10¹¹`. No computation can check the statement there group by
group. A proof for these groups needs a new construction, not a larger search.

## Computations (not in Lean)

- The half Teichmüller set of `GR(9, m)` was first checked by computer for `m ≤ 4`. It is now
  case 7, proved for every `m`.
- The same half set is not a Sidon set for `p ≥ 5`. The proof of case 7 shows why: for `p = 3` the
  carry is `-s P`, with `s = a + b` and `P = a b`, so `s ≠ 0` and the carry fix `P`. For `p = 5`
  the carry is `-s P (s ^ 2 - P)`, a quadratic in `P`: two products can give the same carry.
- The largest Sidon set in `(ℤ / 5) ^ 3` has 9 elements (exact search,
  `scripts/sidon_search.c exact 5 3 10 1`: no set of 10).
- For `(ℤ / 4) ^ a × (ℤ / 2) ^ (2 a) ≅ W₂(F_q) × F_q²` (`q = 2 ^ a`), testing the ansatz
  `f(x, y) = (τ(x) + (0, g(x, y)), y, h(x, y))`:
  - `g = y ^ 3, h = x y` has 12 collisions out of 120 distinct pairs for `q = 4` (168 / 2016 for
    `q = 8`), all on the bad direction curve `s ^ 2 + u ^ 3 = 0` (`s = x₁ + x₂`, `u = y₁ + y₂`).
  - `g = x y, h = y ^ 3` has 48 / 120 collisions for `q = 4` (952 / 2016 for `q = 8`).
  - No homogeneous cubic `g(s, u)` avoids all zeros of `s ^ 2 + g(s, u)` for `q = 4` or `q = 8`.
  - For quadratic `(g, h)` with polarisation `B`, the section is a Sidon set exactly when
    `C(z₁, z₂) = B(z₁, z₂) + (x₁ x₂, 0) ≠ 0` for all nonzero distinct `z₁, z₂`.
  - For `g = y ^ 3, h = x y`, the zeros of `C` are the pairs on a line through 0 of direction
    `(c, 1)`, `c ≠ 0`, at difference `(c ^ 3, c ^ 2)`: the curve `s ^ 2 = u ^ 3`.
  - `q = 4`: of all `2 ^ 24` quadratic sections, 9216 are Sidon sets. The simplest is
    `g = x y ^ 2, h = y ^ 3 + ω x y`, with `ω` a generator of `F₄`. So `(ℤ / 4) ^ 2 × (ℤ / 2) ^ 4`
    has a Sidon set of `16 = √n` elements. For `q = 2`, 2 of the 4 sections are Sidon sets.
  - Why `q = 4` works: for `g = x y, h = y ^ 3 + λ x y ^ 2`, the collisions are indexed by
    `r ∈ F_q \ {0}`. Every `r` collides except `1`, `κ` and `1 / κ`, with `κ = (1 + λ) / λ`, and
    `F₄` has no other nonzero element. The same shape leaves `q - 4` colliding values for larger
    `q`.
  - `q = 8`: these shapes fail with every coefficient, and so for `q = 16`. Annealing over all
    quadratic sections reaches 3 vanishing pairs out of 1953, never 0. An exact search does find
    one: `(ℤ / 4) ^ 3 × (ℤ / 2) ^ 6` has a Sidon set of `64 = √n` elements.
  - A simple formula for `q = 8`: the 64 points `(x, y ^ 3, y, y ^ 5 + x ^ 2 y ^ 2)` of
    `W₂(F₈) × F₈ ^ 2`, proved in Lean (`MusicConjectures/Chords/SidonWittSections.lean`,
    `WittTwo.exists_isBabaiSosSidon_pi_zmod_four_three_prod_two_six`, from the general criterion
    `WittTwo.isBabaiSosSidon_sectionFinset_iff` and `WittTwo.isBabaiSosSidon_sectionY3Y5`) and
    checked in `scripts/sidon_witt_sections.py`. It works
    because `Tr(r / (r ^ 2 + r + 1)) = 1` for every `r` of `F₈` outside `{0, 1}`. The same formula
    fails for `q = 4, 16, 32, 64, 128`.
  - So `q = 2, 4, 8` all have a quadratic section of `√n` elements. For `q = 16` it is
    undecided: an exact solver on the general quadratic case gave no answer in 3 hours. The next
    section excludes the sections with a symmetry.

### Quadratic sections with a symmetry, for 16, 32 and 64

The solution for `q = 8` has a symmetry of order 7. For `s ∈ F₈ˣ`, put `x ↦ s x` and
`y ↦ s ^ 3 y`. Then `g = y ^ 3` is multiplied by `s ^ 9 = s ^ 2`, and `h = y ^ 5 + x ^ 2 y ^ 2` by
`s ^ 15 = s ^ 8 = s`. This section looks for larger `q` with the same kind of symmetry.

**Setting.** `q = 2 ^ a`, `z = (x, y) ∈ F_q ^ 2`, and the section is the set of the points
`(x, g(z), y, h(z))` of `W₂(F_q) × F_q ^ 2`. The functions `g` and `h` are *quadratic*: sums of
the monomials `x ^ (2 ^ i + 2 ^ j)` and `y ^ (2 ^ i + 2 ^ j)` with `i ≠ j`, and
`x ^ (2 ^ i) y ^ (2 ^ j)`, with coefficients in `F_q`. (Terms additive in `z` change nothing.) The
*polarisation* of `g` is `B_g(z₁, z₂) = g(z₁ + z₂) + g(z₁) + g(z₂)`. Put

`C(z₁, z₂) = (x₁ x₂ + B_g(z₁, z₂), B_h(z₁, z₂))`.

The section is a Sidon set exactly when `C(z₁, z₂) ≠ 0` for all nonzero distinct `z₁, z₂` (in Lean:
`WittTwo.isBabaiSosSidon_sectionFinset_iff`, `MusicConjectures/Chords/SidonWittSections.lean`). The map
`C(z₁, ·)` is `F₂`-linear and `C(z₁, z₁) = (x₁ ^ 2, 0)`. So for a Sidon section `C(z₁, ·)` is
bijective when `x₁ ≠ 0`, and has kernel `{0, z₁}` when `x₁ = 0` and `z₁ ≠ 0`.

A *symmetry of order `R`*, for `R > 1` a divisor of `q - 1` and `s` of order `R` in `F_qˣ`, is
`(x, y) ↦ (s x, s ^ k y)` with `g ↦ s ^ 2 g` and `h ↦ s ^ m h`. The *weight* of a monomial is the
exponent of `s` it is multiplied by, modulo `R`: `g` has the monomials of weight 2, `h` those of
weight `m`. As `q - 1` is odd, so is `R`.

**Results.** No quadratic section with one of these symmetries is a Sidon set:

| `q` | Order `R` | `k`, `m` |
| --- | --- | --- |
| 16 | 15, 5, 3 | all |
| 32 | 31 | all |
| 64 | 63 | all |

The case `k = 0` is argument 1 below, for every `q`. The cases `k ≠ 0` are an exhaustive search
(`scripts/sidon_sections_kernel.cpp`): computed, not proved. For `q = 64` the smaller orders 21, 9,
7 and 3 are not searched, apart from what the arguments below give. Symmetries that fix `x` are not
covered.

**Argument 1: `k = 0` is impossible**, for every `q` and every `R`. Here a monomial in `y` alone has
weight 0.

- If `m ≠ 0`, neither `g` (weight 2, and `R` is odd) nor `h` has a monomial in `y` alone. So
  `C(z₁, z₂) = 0` for all `z₁ = (0, y₁)`, `z₂ = (0, y₂)`.
- If `m = 0`, a mixed monomial `x ^ (2 ^ i) y ^ (2 ^ j)` has weight `2 ^ i ≠ 0`, so
  `h(x, y) = e(x) + d(y)`. Take `z₁ = (x₁, 0)` with `x₁ ≠ 0`. Then `B_h(z₁, z₂) = B_e(x₁, x₂)` is
  `F₂`-linear in `x₂ ∈ F_q` and is 0 at `x₂ = x₁`, so it takes at most `q / 2` values. So
  `C(z₁, ·)` is not onto `F_q ^ 2`, and not bijective.

**Argument 2: order 3 with `k ≠ 0` and `m ≠ 0` is impossible**, for every `q = 4 ^ b`. Put
`w = s ^ k`, so `1 + w + w ^ 2 = 0`. Take `z₁ = (0, y)` and `z₂ = (0, w y)` with `y ≠ 0`, and write
`B` for `B_h` on the pairs with `x₁ = x₂ = 0`. The symmetry gives
`B(w y, w ^ 2 y) = s ^ m B(y, w y)`. Also `w ^ 2 y = y + w y`, and `B` is bilinear over `F₂` with
`B(u, u) = 0`, so `B(w y, w ^ 2 y) = B(w y, y) = B(y, w y)`. So `(s ^ m - 1) B(y, w y) = 0`, and
`B_h(z₁, z₂) = 0`. The same with weight 2 in place of `m` gives `B_g(z₁, z₂) = 0`. As
`x₁ x₂ = 0`, `C(z₁, z₂) = 0`.

With argument 1: a symmetry whose order is a multiple of 3 needs `k ≠ 0` and `m = 0` modulo 3.

**The search.**

- First `g` alone is filtered: the first component of `C(z₁, ·)` must have rank `a` over `F₂` for
  `x₁ ≠ 0`, and at least `a - 1` for `x₁ = 0`, `z₁ ≠ 0`. The `g` left are taken up to `x ↦ s x`, the
  Frobenius map, and additive changes `y ↦ A(y) + B(x)` that commute with the symmetry.
- For `m ≠ 0`, all `h` are tried, up to a scalar.
- For `m = 0`, the monomials of weight 0 are permuted by the Frobenius map. So a choice of `h` is the
  same as an `F₂`-linear map `L` to `F_q` on the span `V` of the vectors of their polarised values.
  Let `S ⊆ V` be the vectors at the pairs where the first component of `C` is 0. Then `h` works
  exactly when the kernel of `L` misses `S`. The search builds the `a` coordinates of `L` one by
  one: with `d` of them still to choose, some choice of the next is 0 on at most the fraction
  `(2 ^ (d - 1) - 1) / (2 ^ d - 1)` of what is left of `S`.
- For `q = 16` and `m = 0`: order 5 leaves 176 classes of `g` for `k = 0` and 52 for each other `k`,
  and for each of them one pair already excludes every `h`. Order 3 leaves 14 classes for each `k`,
  with 605 to 615 vectors in `S`, and the search finds no `L`.
- Controls: the same program finds the 9216 sections of `q = 4`, and the solutions of `q = 8` with
  their symmetry of order 7. `scripts/sidon_sections_check.py` shares no code with it. It repeats
  order 5 with `m = 0`, where one pair excludes every `h` for all but 15 360 of the `16 ^ 5` choices
  of `g`, for each `k ≠ 0`; the program excludes these too, without its filter. It also repeats the
  full order with `m = 0` for `q = 32` and `64`: there `g = c N` for one monomial `N`, `h` is made of
  the Frobenius conjugates of one monomial `M`, and for each `c` some pair with `B_M = 0` and
  `x₁ x₂ + c B_N = 0` excludes every `h`.

So a formula like the one for `q = 8` does not continue with its full symmetry to `q = 16, 32, 64`.
Quadratic sections without a symmetry stay undecided for `q ≥ 16`, apart from the next case.

**One fixed `g`: `g = y ^ 3` for `q = 16`.** No quadratic `h` makes the section a Sidon set, with no
symmetry assumed (`scripts/sidon_sections_fixed_g.cpp`: computed, not proved). Write
`C₁ = x₁ x₂ + B_g` for the first component of `C`.

- This `g` has a *rank property*: `C₁(z₁, ·)` has rank 4 over `F₂` for `x₁ ≠ 0`, and exactly 3 for
  `x₁ = 0`, `z₁ ≠ 0`. A Sidon section allows one linear relation on `C(z₁, ·)` when `x₁ = 0`, and
  `C₁` already uses it.
- So `h` works exactly when, for every nonzero linear form `f` on `F₂ ^ 4` and every linear form
  `μ` on it, the bilinear form `f(B_h) + μ(C₁)` on `F₂ ^ 8` is nondegenerate (no nonzero `z` is
  orthogonal to everything).
- Call an alternating form `w` *good* when `w + μ(C₁)` is nondegenerate for every `μ`. Of the
  `2 ^ 28` alternating forms on `F₂ ^ 8`, 798 are good. A working `h` needs a space of dimension 4
  whose nonzero elements are all good. There is not even one of dimension 2.
- Controls: for `q = 8` the same program finds 2 spaces of dimension 3, that is 336 choices of `B_h`,
  the same count as `scripts/sidon_sections_kernel.cpp`'s method. For `q = 4` it finds none, as does
  a test of every `h` directly in the group.

The same holds for every `g` that becomes `y ^ 3` under a change of variables that keeps the problem.

### Note clocks of 25 notes

`(ℤ / 25) ^ k` is open only for `k ≥ 12`: for `k ≤ 11` it is case 3. The searches below look at
small `k`, to see whether the size `c √n` survives where the half Teichmüller set fails. They
give lower bounds, not maxima. Scripts: `scripts/sidon_search.c` (local search, and an exact
search for small groups) and `scripts/sidon_teichmuller25.py`.

| Group | `√n` | Largest Sidon set found | Ratio | How |
| --- | --- | --- | --- | --- |
| `ℤ / 25` | 5 | 5, and no 6 | 1 | exact search |
| `(ℤ / 5) ^ 2` | 5 | 5, and no 6 | 1 | exact search |
| `(ℤ / 9) ^ 2` | 9 | 8, and no 9 | 0.89 | exact search |
| `(ℤ / 9) ^ 3` | 27 | 21 | 0.78 | local search; case 7 gives 14 |
| `(ℤ / 5) ^ 4` | 25 | 21 | 0.84 | local search; `F × F` gives 25 |
| `(ℤ / 25) ^ 2` | 25 | 20 | 0.80 | local search |
| `(ℤ / 25) ^ 3` | 125 | 66 | 0.53 | local search |

- The row `(ℤ / 5) ^ 4` calibrates the local search: it misses the known 25 by 4 at this size.
  So the 20 and 66 are lower bounds, and the true maxima can be larger.
- A Sidon set of `n` elements has distinct differences, so its size `t` satisfies
  `t (t - 1) ≤ n - 1`. That bounds the size by about `√n`: 25 for `(ℤ / 25) ^ 2`, 125 for
  `(ℤ / 25) ^ 3`.
- The Teichmüller set of `GR(25, m)` (Witt vectors of length two over `F_{5 ^ m}`):

  | `m` | Lifts | Half set Sidon? | Largest Sidon subset found by a greedy choice |
  | --- | --- | --- | --- |
  | 1 | 5 | yes, 3 elements | 3 |
  | 2 | 25 | no: 6 sums are made twice | 13 |
  | 3 | 125 | no: 148 sums are made twice | 43 |

  Its Sidon subsets fall from `0.6 √n` to `0.34 √n`, and the search finds larger sets elsewhere
  in the group. The full half-set of lifts fails, and these searches did not use the trace-slice
  condition. **Update (PR #299):** restricting the half-set to a single nonzero trace slice
  `S_c = {x ∈ half F : Tr(x²) = c}` kills every colliding sum for all `m ≥ 1`, giving a Sidon set
  with `|S| ≥ 0.08 √n` (asymptotically `(0.1 - o(1)) √n`) in `(ℤ / 25) ^ m` for every `m ≥ 1`
  (`MusicConjectures/Chords/SidonClocksOfTwentyFive.lean`).
- These numbers do not decide the question. Nothing here suggests that `c √n` fails for
  `(ℤ / 25) ^ k`, but the drop from `0.80` to `0.53` between `k = 2` and `k = 3` is at least
  partly the search losing power, as the calibration row shows.

Computed, not proved:

- **Shared sums of the lifts.** Write `s = w + w'` and `P = w w'` in `F_{5 ^ m}`. The carry is
  `-s P (s ^ 2 - P)`, so two pairs share a sum exactly when `w + w' = v + v' = s ≠ 0` and
  `w w' + v v' = s ^ 2`. This follows from the carry: `P (s ^ 2 - P) = P' (s ^ 2 - P')` gives
  `P = P'` or `P + P' = s ^ 2`. It was checked on all shared sums for `m = 1, 2`.
- **Subgroups of powers, with 0.** The fourth powers, with 0, form a Sidon set in `(ℤ / 25) ^ 3`
  (32 elements), and the sixth powers in `(ℤ / 49) ^ 3` (58 elements). The fourth powers fail in
  `(ℤ / 25) ^ 5`. No subgroup of small index works for `p = 5, m = 4`, nor for `p = 7, 11, 13,
  17` with `m = 3, 4`.
- **Sections.** A set `{τ(w) + p φ(w)}`, with `φ` quadratic, is never a Sidon set on the whole
  field, for any `p`: for each pair of differences, some sum `s` makes them collide.
- **Exact maxima.**
  - `(ℤ / 8) ^ 2` has at most 8 elements, which is `√n`. A set of 8 is unique up to invertible
    affine maps (1536 sets that contain 0). One of them is `(0, 0), (0, 1), (0, 4), (1, 0),
    (2, 1), (2, 3), (4, 7), (5, 4)`. It uses the allowed case `2 a = 2 b`, so it is not a Sidon
    set in the strict sense.
  - `(ℤ / 9) ^ 2` has at most 8, as the exact search above also finds.
- **Note clocks of eight notes.** The Teichmüller set of `GR(8, m)` is a Sidon set of `2 ^ m`
  elements, against `√n = 2 ^ (1.5 m)`. The set `T + 2 T` is not a Sidon set.

## Where the constants come from

The limits 11 and 1250 follow from two constants of the proofs.

| Limit | Comes from | Proof |
| --- | --- | --- |
| 11 cyclic factors | `N ≤ 4 · #A²` for a Sidon set `A ⊆ [0, N)` of integers, and a loss of 2 for each factor | `Nat.exists_isSidon_subset_range`, `SidonBox.lean` |
| `1250 · e` | `m ≤ 8 · #S²` on a note clock of `m` notes; `10 000 / 8 = 1250` | `ZMod.exists_isBabaiSosSidon_le_eight_mul_sq`, `SidonNoteClock.lean` |

Both constants come from Bertrand's postulate: a prime `q` with `√N ≤ q ≤ 2 √N`. A prime closer to
`√N` turns `4` into `1 + ε` and `8` into `2 + ε`. That moves the limits to about 13 factors and
`5000 · e`. Mathlib has no theorem on primes in short intervals, so the files keep Bertrand.
Either way the region left stays infinite: the loss of 2 for each factor stays.

## Open questions for this project

1. **Products.** Is there a product rule: a Sidon set in `G` and one in `H` give one in `G × H`
   with a loss that does not grow with the number of factors? Such a rule removes the limit of
   11 factors.
2. **Rank 12 at the prime 2.** Is there a direct construction for `(ℤ / 2) ^ 11 × ℤ / m`, from a
   Sidon set in `ℤ / m` and the cube set of `SidonCubes.lean`?
3. **Mixed note clocks of four and two notes.** `(ℤ / 4) ^ a × (ℤ / 2) ^ b` is the simplest family left. Is
   there a Sidon set of `c √n` elements with `c` independent of `a` and `b`? Case 8 lifts the set
   of the quotient `(ℤ / 4) ^ a` (stopping at `b = 13`), and case 11 embeds the `2`-torsion
   subgroup `(ℤ / 2) ^ (a + b)` (stopping at `a = 12`, or `a = 13` when `b` is odd). Both `a` and
   `b` large remains open.
4. **Note clocks of nine and 25 notes.** Answered: the half Teichmüller set of `GR(9, m)` is a
   Sidon set for every `m` (case 7). For `(ℤ / 25) ^ m`, the full half-set fails, but any nonzero
   `Tr(x²)` slice of it is a Sidon set of size `≥ 0.08 √n` (asymptotically `(0.1 - o(1)) √n`) for
   every `m ≥ 1` (`SidonClocksOfTwentyFive.lean`, PR #299), and index-`≤ 64` subquotients follow in
   `SidonReduction.lean`. The next open prime-square family is `(ℤ / 49) ^ m` (`p = 7`), where
   `Tr(x²)` slices already collide at `m = 4`.

## Sources

- B. Green, *100 open problems*, problem 31.
- L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114: Proposition 5.1 p. 106 (`F × F`), Corollary 5.4 p. 107
  (`(ℤ / m) ^ k`), Remarks 5.5–5.6 p. 107 (note clocks), Corollary 5.7 p. 107 (transfer).
- S. Eberhard, F. Manners, *The apparent structure of dense Sidon sets*, Electron. J. Combin.
  30(1) (2023), [arXiv:2107.05744](https://arxiv.org/abs/2107.05744), p. 8: a Sidon set of
  `2 ^ d` elements in `C₄ ^ d`.
- C. Kaspers, A. Pott, J. Combin. Des. 27 (2019),
  [arXiv:1807.02055](https://arxiv.org/abs/1807.02055), Proposition 5.8 pp. 15–16: the
  Teichmüller set of `GR(4, r)` is a `(2 ^ r, 2 ^ r, 2 ^ r, 1)` relative difference set relative
  to `2 GR(4, r)`.
- A. R. Hammons, P. V. Kumar, A. R. Calderbank, N. J. A. Sloane, P. Solé, *The `ℤ₄`-linearity of
  Kerdock, Preparata, Goethals, and related codes*, IEEE Trans. Inform. Theory 40 (1994),
  301–319: properties (P1)–(P3) of the Teichmüller set.
- Y. Zhou, J. Combin. Des., [arXiv:1211.2942](https://arxiv.org/abs/1211.2942), Theorem 1.1 p. 2.
- A. Pott, K.-U. Schmidt, Y. Zhou, survey, [arXiv:1401.3294](https://arxiv.org/abs/1401.3294),
  Theorem 3.4 p. 5.
