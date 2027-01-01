# Sidon sets above the cube root: a pairing coordinate, groups of odd order, and what resists

Companion to `green31-sidon-plan.md` and `green31-mixing-testbed.md`.
Checks: `scripts/sidon_pairing_check.py` (every set below, on small groups) and
`scripts/sidon_w3_orbits.cpp`.

A **Sidon set** here is one in the sense of Babai and Sós: a sum `a + b` determines the pair
`{a, b}`, except that two doubles `a + a = c + c` may agree. Every finite group of order `n` has
one of about `n ^ (1/3)` elements (Babai and Sós, by a greedy choice), and Green's problem 31 asks
for `c √n` in every finite abelian group. This note is about the step in between: an exponent
above `1/3`.

## Summary

- **Pairing coordinate.** If `X` and `Y` are Sidon sets in `K` and `H`, the product `X × Y` is not
  one in `K × H`: `(x, y) + (x', y') = (x, y') + (x', y)`. A third coordinate that tells the two
  sides apart repairs it: the points `(x, y, i(x) j(y))` in `K × H × F`, with `F` a finite field and
  `i`, `j` injective, form a Sidon set of `|X| |Y|` elements (theorem 1; when `K` or `H` has even
  order and `F` odd characteristic, one of the maps must also avoid opposite pairs).
- **Every abelian group of odd order `n`** has a Sidon set of at least `n ^ 0.3409 / 18` elements
  (theorem 2). The exponent is `0.34095…`, above `1/3 = 0.33333…`.
- **`(ℤ / 2) ^ (2 m) × (ℤ / 3) ^ (2 m)`**, the family of the mixing note, has a Sidon set of
  `2 ^ m · 3 ^ (⌈2 m / 3⌉ - 1)` elements for every `m`: exponent `0.398` in the limit, above the
  cube root for `m = 2` and from `m = 4` on. The searches of that note are larger for `m ≤ 3` (28 and 105 against
  12 and 24); this is a construction for every `m`.
- **Even order is not done.** For `(ℤ / 8) ^ k` and for `(ℤ / 4) ^ k × (ℤ / 2) ^ k` every method
  we have gives `2 ^ k = n ^ (1/3)` exactly. These two families are the obstacle to an exponent
  above `1/3` for all finite abelian groups. (In between, for `(ℤ / 4) ^ a × (ℤ / 2) ^ b` on the
  strip `1.75 a < b < 2.25 a` with `a = 4 t`, `MusicConjectures/Chords/SidonHermitian.lean` now
  proves `n ^ (13 / 32) = n ^ 0.40625`, strictly beating the `2`-torsion bound `n ^ (3 / 8)`; see
  [`green31-exotic-directions.md`](green31-exotic-directions.md).)
- **A logarithm for every abelian group** (Theorem 3 below): every finite abelian group of order
  `n ≥ 2` has a Sidon set of at least `c (n log n) ^ (1/3)` elements, `c > 0` an absolute constant
  (the Lean proof gives `1 / (165888 e)` for `n ≥ 65536 ^ 60`). The idea is that of Ajtai, Komlós and Szemerédi for the integers,
  run in a group with the theorem of Duke, Lefmann and Rödl. The exponent stays `1/3`, and the
  proof builds no set: every explicit construction here still gives `2 ^ k` for `(ℤ / 8) ^ k`.

Theorem 3 is proved on paper, given the cited theorem on hypergraphs; a second reading, given
this note and the statement of that theorem, found no error. It is in Lean, with the theorem on
hypergraphs proved there too for edges of 4 vertices: every finite abelian group of order
`n ≥ 65536 ^ 60` has a Sidon set of at least `(1 / (165888 e)) (n log n) ^ (1/3)` elements
(`Finset.exists_isBabaiSosSidon_mul_log_le_of_card`, `MusicConjectures/Chords/SidonLogProved.lean`).

Theorems 1 and 2 are proved below on paper and checked by computer on small groups. A second
reading, given only this note and its script, found no error in the proofs. Theorem 1 is in Lean
(`MusicConjectures/Chords/SidonPairing.lean`, with the mixed family stated for fields). Theorem 2 is
in Lean with a smaller exponent, `n ^ 672 ≤ 9 ^ 1288 * 4 ^ 1000 * |S| ^ 2000`, that is
`|S| ≥ n ^ 0.336 / 9` (`MusicConjectures/Chords/SidonOddOrder.lean`, on the intervals of
`MusicConjectures/Chords/SidonInterval.lean`): there the pairing uses one size of field only.

Neither theorem was found in the literature. The lower bound quoted for a general group is still
the cube root of Babai and Sós, with the constants of Godsil and Imrich (J. Byrne, M. Tait, *New
constructions and bounds for nonabelian Sidon sets with applications to Turán-type problems*,
[arXiv:2509.07750](https://arxiv.org/abs/2509.07750), Theorem 1 and the lines after it, p. 2), and
whether `c √n` holds in every finite group is asked there as an open question (Section 8,
Question 1, for `k = 2`). The same paper notes (p. 5) that a product of two of its nonabelian sets
is again one, which fails for Sidon sets of abelian groups: `(a, b) + (a', b') = (a, b') + (a', b)`.
The constructions in products of groups of D. Ruiz and C. Trujillo
(*Construction of `B_h[g]` sets in product of groups*,
[arXiv:1302.0071](https://arxiv.org/abs/1302.0071)) are the points `(x, x ^ 2, …, x ^ h)` over one
field (Theorem 1, p. 3), the digits of an interval in a base (Theorem 2, p. 5, the box used here),
images under homomorphisms (Lemma 1, p. 6, Theorem 3, p. 7) and the points
`(i, log_β (a - α ^ i))` of `ℤ/(q - 1) × ℤ/(q - 1)` (Proposition 1, p. 7), where the logarithm
turns a product inside one field into a sum: none takes two Sidon sets and combines them through a
product coordinate.

**Sizes.** The gain is in the exponent only, and it shows at sizes far beyond any group one meets.
For an abelian group of odd order, C. D. Godsil and W. Imrich (*Embedding graphs in Cayley
graphs*, Graphs and Combinatorics 3 (1987), Theorem 3.1, p. 42) find a Sidon set of `k` elements
as soon as `n ≥ (1/2 + 1/(2 k)) k ^ 3`, that is about `1.26 n ^ (1/3)` elements. Theorem 2 as
stated, `n ^ 0.34095 / 18`, is larger than that only for `n` above about `10 ^ 178` (`10 ^ 138`
with the constant `1/9` of its proof), and the Lean statement `n ^ 0.336 / 9` only above about
`10 ^ 395`. Below these sizes their cube root bound is the larger one.

## Theorem 1: the pairing coordinate

Let `K`, `H`, `M` be abelian groups, `X ⊆ K` and `Y ⊆ H` Sidon sets, and `β : X × Y → M` a map
such that

1. `β(x, y) + β(x', y') ≠ β(x, y') + β(x', y)` whenever `x ≠ x'` and `y ≠ y'`;
2. `β(x, y) + β(x, y') ≠ β(x', y) + β(x', y')` whenever `y ≠ y'`, `x ≠ x'` and `2 x = 2 x'`;
3. `β(x, y) + β(x', y) ≠ β(x, y') + β(x', y')` whenever `x ≠ x'`, `y ≠ y'` and `2 y = 2 y'`.

Then `S = {(x, y, β(x, y))}` is a Sidon set of `|X| |Y|` elements in `K × H × M`.

*Proof.* Let `p₁ + p₂ = p₃ + p₄` in `S`, with `pᵢ = (xᵢ, yᵢ, β(xᵢ, yᵢ))`. In `K`, either
`{x₁, x₂} = {x₃, x₄}`, or `x₁ = x₂`, `x₃ = x₄` and `x₁ ≠ x₃` (then `2 x₁ = 2 x₃`); the same in `H`.

- Both pairs agree. Then `{p₃, p₄}` is `{p₁, p₂}`, or it is `{(x₁, y₂), (x₂, y₁)}` with the two
  `y` exchanged. In the second case the third coordinates give equality in 1, so `x₁ = x₂` or
  `y₁ = y₂`, and the pair is again `{p₁, p₂}`.
- Doubles in `K`, pairs agree in `H`: the four points are `(x, y₁), (x, y₂), (x', y₁), (x', y₂)`
  with `x ≠ x'`, `2 x = 2 x'`. By 2, `y₁ = y₂`, so `p₁ = p₂` and `p₃ = p₄`, which is allowed.
- Pairs agree in `K`, doubles in `H`: the same with 3.
- Doubles in both: `p₁ = p₂` and `p₃ = p₄`. ∎

**The usual choice.** Let `M` be the additive group of a finite field `F`, and
`β(x, y) = i(x) j(y)` with `i : X → F` and `j : Y → F` injective. Condition 1 holds:
the difference of the two sides is `(i(x) - i(x')) (j(y) - j(y'))`.

- If `|K|` and `|H|` are odd, 2 and 3 are empty. One needs `|X| ≤ |F|` and `|Y| ≤ |F|`.
- If `F` has characteristic 2, conditions 2 and 3 are condition 1.
- If `|K|` is even and `F` has odd characteristic, 2 reads `(i(x) - i(x')) (j(y) + j(y')) ≠ 0`:
  the image of `j` must hold no pair `{z, -z}` with `z ≠ 0`, so `|Y| ≤ (|F| + 1) / 2`. The check
  script shows a collision when this is dropped. If `|H|` is even the same condition falls on
  `i`, by 3, and on both maps if both orders are even.

So a group that contains `K × H × F` gets `|X| |Y|` elements, at the price of the factor `F`,
whose order must be at least `max(|X|, |Y|)`. With `|X| = √|K|`, `|Y| = √|H|` and
`|F| = |X| = |Y|` this is `n ^ (2/5)`: for instance `{(x, x², y, y², x y)}` in `F ^ 5`, `F` of odd order.

**Why it does not reach `√n`.** The factor `F` only tells pairs apart; its own order is lost.
With `r` factors instead of two, one field coordinate per pair of factors is needed, and the
exponent falls back towards `1/3`.

## Theorem 2: odd order

Two tools from the repository:

- **Box** (`Finset.exists_isBabaiSosSidon_pi_zmod`). In `ℤ / d₁ × … × ℤ / d_k` the vectors with
  entries below `Lᵢ = ⌈dᵢ / 2⌉` add without wrapping, so a Sidon set of integers below
  `N = L₁ ⋯ L_k`, written in mixed radix, is a Sidon set of the group; there is one of at least
  `√N / 2` elements (`Nat.exists_isSidon_subset_range`).
- **Field** (`ParabolaSidon`). `{(y, y²)}` in `F × F`, `F` a finite field of odd order.

For odd `d ≥ 5`, `(d + 1) / 2 ≥ d ^ θ` with `θ = log 3 / log 5 = 0.6826…` (equality at `d = 5`,
and `log((d + 1) / 2) / log d` increases). For odd `d ≥ 9` the same holds with
`θ' = log 5 / log 9 = 0.7325…`. For `d = 3` the box gives only `2 = 3 ^ 0.6309…`, below the
`3 ^ (2/3)` that the cube root needs: **the factors `ℤ / 3` are the only obstacle in odd order.**

Let `G` have odd order `n`. Write it as a product of cyclic groups of prime power order, `a` of
them equal to `ℤ / 3`, and let `C` be the list of the factors of order prime to 3 (each at least
5). A factor `ℤ / 3` and a factor `ℤ / c` of `C` are together the cyclic group `ℤ / 3c`.

**Case A: `a ≤ |C|`.** Merge every `ℤ / 3` with a factor of `C`. All cyclic factors are now odd
and at least 5, and the box gives `|S| ≥ √N / 2 ≥ n ^ (θ / 2) / 2 = n ^ 0.3413 / 2`.

**Case B: `a > |C|`.** Merge `|C|` of them. Then `G = (ℤ / 3) ^ a' × K` with `a' ≥ 1`, where every
cyclic factor of `K` is an odd multiple of 3, at least 9. Put `h = 3 ^ a'`, `k = |K|`,
`β = θ' / 2 = 0.36624…`; the box gives a Sidon set `X₀ ⊆ K` with `|X₀| ≥ k ^ β / 2`. Three sets:

- **E** (box everywhere): at least `2 ^ (a' / 2) k ^ β / 2` elements.
- **F** (field alone): `3 ^ ⌊a' / 2⌋` elements, in `(ℤ / 3) ^ (2 ⌊a' / 2⌋) = F × F`.
- **P** (pairing): split `(ℤ / 3) ^ a' ⊇ (ℤ / 3) ^ (2 u) × (ℤ / 3) ^ c` with `u ≤ c`; take
  `Y = {(y, y²)}` in `F_{3^u} × F_{3^u}`, `M = F_{3^c}`, and `X ⊆ X₀` with
  `|X| = min(|X₀|, 3 ^ c)`. Theorem 1 gives `|X| 3 ^ u` elements.

With `h = n ^ t` and `x = β (1 - t)`, the exponents are, up to the constants,

```
E(t) = 0.31546 t + x          (0.31546 = log 2 / (2 log 3))
F(t) = t / 2
P(t) = (t + x) / 2            when t / 3 ≤ x ≤ t   (c = x, u = (t - x) / 2)
P(t) = x + t / 3              when x ≤ t / 3       (c = u = t / 3)
```

When `x > t`, `t` is below `0.268` and `E` alone is above `0.352`. `E` decreases and `P` increases; they cross at `t* = β / (1 + β - log 2 / log 3) = 0.4981`, where
both are `η = 0.34095…`. For `t ≤ t*`, `E ≥ η`; for `t* ≤ t ≤ 0.5235`, `P ≥ η`; beyond,
`max(P, F) ≥ 0.3436`. Rounding `u` and `c` down to integers costs at most a factor 9 in `P` (the factor 2 of `X₀` is
absorbed there, since `min(|X₀|, 3 ^ c)` loses at most a factor 3), `E` loses a factor 2 and `F` a
factor `√3`. So in every case `|S| ≥ n ^ 0.3409 / 9`, and in particular

```
|S| ≥ n ^ 0.3409 / 18.
```

**Remarks.**

- Without the pairing set `P`, the best of `E` and `F` falls to `0.3325` near `t = 0.665`, just
  below `1/3`. The pairing coordinate is what takes odd order over the cube root.
- The exponent is not optimised. `K` was treated by the box alone, although `(ℤ / 9) ^ m` has a
  set of `(3 ^ m + 1) / 2` elements (`SidonClocksOfNine`) and every `(ℤ / p) ^ (2 m)` has `p ^ m`.
- The worst case of the proof is `(ℤ / 3) ^ (2 b) × (ℤ / 9) ^ b`.

## The mixed family `(ℤ / 2) ^ (2 m) × (ℤ / 3) ^ (2 m)`

Take `X = {(a, a³)}` in `F_{2^m} × F_{2^m}` (`2 ^ m` elements), `u = ⌈2 m / 3⌉ - 1`,
`Y = {(y, y²)}` in `F_{3^u} × F_{3^u}`, and `M = F_{3^c}` with `c = 2 m - 2 u`. Since `3 u < 2 m`,
`3 ^ u ≤ 3 ^ (c - 1) ≤ (3 ^ c + 1) / 2`, and `2 ^ m ≤ 3 ^ c`; `j` is chosen without opposite
pairs. Theorem 1 gives a Sidon set of

```
2 ^ m · 3 ^ (⌈2 m / 3⌉ - 1)
```

elements: 12, 24, 144, 864, 1728 for `m = 2, …, 6`, against `n ^ (1/3)` = 11, 36, 119, 392, 1296.
The exponent tends to `log(2 · 3 ^ (2/3)) / log 36 = 0.3978`. The same recipe gives
`(ℤ / 6) ^ k` the exponent `0.3978` in the limit (for odd `k`, after dropping one factor `ℤ / 2`
and one factor `ℤ / 3`).

## What resists: `(ℤ / 8) ^ k` and `(ℤ / 4) ^ k × (ℤ / 2) ^ k`

In `(ℤ / 8) ^ k`, with `n = 8 ^ k` and `√n = 2 ^ (1.5 k)`:

| Method | Size |
| --- | --- |
| Greedy | about `2 ^ k` |
| Box `{0, 1, 2, 3} ^ k` | `2 ^ k / 2` |
| Quotient `(ℤ / 4) ^ k`, or subgroup `2 G ≅ (ℤ / 4) ^ k` | `2 ^ k` |
| Teichmüller set of the Galois ring of `8 ^ k` elements | `2 ^ k` |
| Two-orbit set `T* ∪ 5 T* ∪ {0}` (`SidonTwoOrbits.lean`) | **`2 · 2 ^ k - 1`** |
| Quadratic polynomials in the group `1 + t F_q[t] / t⁵ ≅ (ℤ / 8) ^ k × (ℤ / 2) ^ k`, cut to one coset | about `2 ^ k / 2` |
| Pairing inside `(ℤ / 8) ^ k` | at most `2 ^ (6 k / 7)` |

All stop at exponent `1/3` (`n ^ (1/3) = 2 ^ k`). The same happens in `(ℤ / 4) ^ k × (ℤ / 2) ^ k`
(quotient `(ℤ / 4) ^ k`, subgroup `(ℤ / 2) ^ (2 k)`, pairing: `2 ^ k` each; two-orbit set
`{(τ t, 0)} ∪ {(τ t, t)}` in `SidonTwoOrbits.lean`: **`2 · 2 ^ k - 1`**), and near these:
`(ℤ / 8) ^ c × (ℤ / 2) ^ a`
with `a` small against `c` (below: exponent `(1 + β) / (3 + β)` for `a = β c`), or `a` close to
`3 c`. A few more factors `ℤ / 4` or the right number of
`ℤ / 2` lift the exponent; these families themselves do not move.

What was tried for `(ℤ / 8) ^ k = W₃(F_q)`, `q = 2 ^ k`, without result:

- **Fibres over `G / 2G`.** One needs `√q` Sidon sets in `(ℤ / 4) ^ k` with pairwise disjoint
  differences and `q ^ (3/4)` elements each. Every family built from additive sections over
  subspaces, from multiples `u T` of the Teichmüller set, or from a pairing into a Galois ring has
  total size at most about `q`.
- **Sections `(a, b, φ(a, b))`.** Two full curves `b = b₀`, `b = b₁` always collide in `q / 2`
  places, and for a family of curves the collisions are as many as for a random set, which
  deletion brings back to `q`.
- **Unions of orbits of the Teichmüller units.** At most 2 orbits for `q = 8` and `q = 16`
  (exhaustive, `sidon_w3_orbits.cpp`): `2 (q - 1)` elements.

More attempts, with the same outcome (checks: `scripts/sidon_even_core_check.py`):

- **A larger group with a Sidon set of full size.** If `G` is a subgroup of index `I` of a group
  `U` that has a Sidon set `S`, one coset of `G` holds at least `|S| / I` elements of `S`, and
  moving it into `G` gives a Sidon set of `G`. With `|S|` about `√|U|` this passes the cube root
  of `|G|` exactly when `I < |G| ^ (1/3)`. For `G = (ℤ / 8) ^ k` inside
  `U = 1 + t F_q[t] / t⁵ ≅ (ℤ / 8) ^ k × (ℤ / 2) ^ k`, with `S` the `(q² - q) / 2` irreducible
  monic quadratics, the index is `q = |G| ^ (1/3)`: equality, and nothing is gained. It is not a
  matter of choosing the subgroup: the subgroups of `U` isomorphic to `(ℤ / 8) ^ k` are the
  kernels of `u ↦ M(a₃ + a₁ a₂ + a₁³) + L(a₁)`, for `u = 1 + a₁ t + a₂ t² + a₃ t³ + a₄ t⁴`, `M`
  and `L` additive and `M` invertible, and each of their cosets holds at most `q - 1` of the
  quadratics (one for each value of `a₁ ≠ 0`). An overgroup of index below `q ^ (1 - δ)` with a
  Sidon set of full size would be enough; none was found.
  The same count does give the groups in between: `(ℤ / 8) ^ k × (ℤ / 2) ^ b`, `0 ≤ b ≤ k`, has
  a Sidon set of at least `(q² - q) / 2 ^ (k - b + 1)` elements, about `2 ^ (k + b - 1)`, which is
  above its cube root `2 ^ (k + b / 3)` as soon as `b ≥ 2`, by a factor `2 ^ (2 b / 3 - 1)`. For
  `b = β k` the exponent is `(1 + β) / (3 + β)`: above `1/3` for every `β > 0`, and `1/3` at
  `β = 0`.
- **Cubes in the Galois ring.** In `R × R`, `R` the Galois ring of `8 ^ k` elements, the points
  `(x, x³)` are `q³ = √|R × R|` in number, and for `x + y = u + v` the cubes agree,
  `x³ + y³ = u³ + v³`, exactly when `(x + y)(u - x)(v - x) = 0`. Four points in one class modulo
  2 always satisfy it, so in each class the points must come from a Sidon set of
  `(ℤ / 4) ^ k`: at most about `q` of the `q²`, and `q²` in all, the cube root again. Changing
  the second coordinate inside a class leads to the family `(ℤ / 4) ^ k × (ℤ / 2) ^ k`, which is
  why the two families go together.
- **Graphs of functions.** No function `ℤ / 4 → ℤ / 4` or `ℤ / 8 → ℤ / 8` has a graph that is a
  Sidon set (exhaustive), in contrast with `x ↦ x³` on a field of characteristic 2.

- **Sets of `√n` elements with a formula.** For `k = 2 m`, `r = 2 ^ m`, take `x` in `F_q` and `t`
  in the subfield `F_r`: `r³ = √n` points of `W₃(F_q)`. In the set `(x, ω t, 0)`, `ω` outside
  `F_r`, the sum of two points gives back the two `x` and the two `t`, except on a thin set of
  pairs, but not which `t` goes with which `x`: the collisions are the rectangles
  `{x₁, x₂} × {t₁, t₂}`, and a subset without rectangles has about `2 q` points. A third
  coordinate that tells the two matchings apart, such as `x t`, removes them and brings as many
  others: for `r = 8`, between 31 856 and 37 024 collisions for the four such sets tried, against
  about 32 640 for a random set of that size (`scripts/sidon_w3_families.py`). A set with fewer
  collisions than a random one by a power of `r` would pass the cube root after deletion; none of
  these has that.
- **No set of the plane type.** `green31-sidon-open-region.md` records that `(ℤ / 8) ^ k` has no
  relative difference set with parameters `(n, n, n, 1)`, the kind of set that gives `√n` in
  `(ℤ / 4) ^ k`. So a Sidon set of `c √n` elements here cannot be of that kind.

- **Progressions with short sides.** A box in other generators, `{Σ xᵢ gᵢ : 0 ≤ xᵢ < aᵢ}` with
  all the sums of two of its points distinct as sums of digits, holds a Sidon set of about the
  square root of its size. A generator with `aᵢ ≥ 3` cannot be told from its translates modulo 8,
  so more generators than `k` must have `aᵢ = 2`: `d` such generators give `2 ^ d` points with
  `3 ^ d` sums, in a group of at least `3 ^ d` elements, and `2 ^ d < (3 ^ d) ^ (2/3)`.
- **Lifting from exponent 4.** The set `T + 4 G`, `T` the Teichmüller set, has `q² = n ^ (2/3)`
  elements, and the sum of two of its points gives the two elements of `T` and the sum of the two
  elements of `4 G ≅ (ℤ / 2) ^ k`. A Sidon set inside it is a choice of subsets `W_t` of
  `(ℤ / 2) ^ k`, one for each `t`, with pairwise disjoint differences: at most about `q`
  elements in all.

- **Projecting a longer Teichmüller set.** The check matrix of the codes over `ℤ / 8` of Ilyas and
  Yamada lists the Teichmüller elements of a Galois ring under a row of ones, so it is the set
  `T` above. In the Galois ring `R` of `8 ^ (3 j)` elements `T` has `2 ^ (3 j)` elements, and its
  image in a quotient `R / K ≅ (ℤ / 8) ^ (2 j)`, `K` a free submodule of rank `j`, would be a
  Sidon set of `√n` elements if no two sums of pairs came to agree modulo `K`. By computer
  (`scripts/sidon_teichmuller_projection.py`), for `j = 1` none of 400 submodules gives a Sidon
  set (at least 4 agreeing pairs of sums), and for `j = 2` the image has between 414 and 954
  agreeing pairs of sums over 120 submodules, where a random set of that size has about 528:
  the projections collide as random sets do.
- **Words over a Sidon alphabet.** The digits `0, 1, 3` have distinct sums below 8, so a set of
  words over them whose sums (digit by digit) tell the pairs apart is a Sidon set of
  `(ℤ / 8) ^ m`. Random words with deletions give about `(27 / 5) ^ (m / 3) ≈ 1.75 ^ m` of them
  (two pairs agree in one position with probability `5 / 27`). A local search
  (`scripts/sidon_alphabet_words.cpp`, lower bounds only) reaches 6, 12, 22, 41, 74, 136 for
  `m = 2, …, 7`, a growth of about 1.83 for each letter, against `2 ^ m`; the same search
  without the restriction reaches 40 in `(ℤ / 8) ^ 4`.

- **The elements of norm one.** For `k = 2 t`, `r = 2 ^ t`, let `R` be the Galois ring of
  `8 ^ k` elements, `σ` its automorphism of order 2, and `U` the group of the `x` with
  `x σ(x) = 1`: it has `(r + 1) r²` elements, about `√n`. In a field the elements of norm one
  form a Sidon set, because `σ` turns `x + y = z + w` into `1 / x + 1 / y = 1 / z + 1 / w`, so
  that the two pairs have the same sum and the same product (the argument of
  `SidonHermitian.lean`). In `R` the same argument shows that two elements of `U` in different
  classes modulo 2 are determined by their sum; by computer, for `t = 1, 2` no sum of such a
  pair occurs twice among all pairs of `U`. All the collisions are between pairs in one class
  modulo 2, and there are many: the largest Sidon subsets found in `U` have exactly `r`
  elements in each of the `r + 1` classes, 20 for `t = 2` and 72 for `t = 3`, that is
  `r² + r`, the cube root again (search with restarts; lower bounds). What is left is the
  question of the first item of this list, sets inside the classes modulo 2 with all sums
  distinct, with the collisions between classes removed.
- **The plane question behind the Hermitian sets.** By `SidonMixing.lean`, a set `W` of the
  plane over the field `K` of `h = r²` elements with no four distinct points on a line of sum
  zero gives a Sidon set of `h² |W|` elements in `(ℤ / 4) ^ a × (ℤ / 2) ^ (2 a)`, `h² = 2 ^ a`;
  the Hermitian curve gives `|W|` about `h ^ (5/4)` (`SidonHermitian.lean`), and a line holds
  at most about `√(2 h)` points of `W`, so `|W| ≤ √2 · h ^ (3/2)`, which would be the exponent
  `7/16` in place of `13/32`. Four attempts at more than `h ^ (5/4)` (our remarks):
  - *Maximal arcs.* The arcs of Denniston of degree `r` have about `h ^ (3/2)` points and meet
    every line in 0 or `r` points, but these `r` points form a coset of a subgroup: every line
    is bad. After a projective map that sends a line missing the arc to infinity, for
    `h = 16` only 13 of the 221 lines that meet the 52 points are bad, all parallel; for
    `h = 64` it is 2873 of 3705. The sections are then images of subgroups under
    `x ↦ 1 / x`, and these are Sidon sets only for the subgroups that come from the subfield
    of `r` elements, as on the Hermitian curve.
  - *Quadrics.* Write the plane as a space of dimension 4 over the subfield `E` of `r`
    elements; the lines over `K` are then planes over `E`, in `r² + 1` directions. A set `W`
    given by one equation of degree 2 over `E` has about `r³ = h ^ (3/2)` points, and its
    section by such a plane is a conic: a Sidon set when it is an ellipse (the argument of the
    elements of norm one), and not when it is a parabola or contains a line, since `x ↦ x²`
    is additive. The quadratic part of the equation has a nonzero zero `x` (theorem of
    Chevalley and Warning, a form of degree 2 in 4 variables), and in the direction of the
    line `K x` it is not anisotropic: the sections there are not ellipses. So a quadric always
    has a bad direction, as the Hermitian curve has its vertical lines, and the loss of a
    factor `√r` on that direction is the same. (On paper. The case where the sections in that
    direction are hyperbolas, which are Sidon sets for `r` an odd power of 2, was not worked
    out to the end: pairs of lines occur among them.)
  - *Search.* A local search over all subsets of the plane (`h = 16`: three runs of one
    minute; `h = 64`: one run) finds 52 points for `h = 16`, each time, and 235 for `h = 64`,
    against 51 and 261 from the Hermitian curve with points added, and bounds 96 and 724.
    With the 9 points known for `h = 4`, the sizes 9, 52, 261 grow like `h ^ (5/4)` or a
    little less, not like `h ^ (3/2)`.
  - *Graphs of powers, thickened.* The sets `{(x, x ^ d + g s)}`, `x` in `K` and `s` in a set
    `S` of `r` elements (the subfield, or a random set), `g` a constant, have `h ^ (3/2)` points.
    For `d = 3`, the cube whose graph is a Sidon set, and for `d = 7` (`h = 16`) and
    `d = 5, 11` (`h = 64`), there are more than a hundred quadruples of sum zero on a line for
    `h = 16` and about ten thousand for `h = 64`, and removing points one at a time until none
    is left keeps 36 to 43 points for `h = 16` and 178 to 207 for `h = 64`, less than the
    search above. Only `d = r + 1` with `S` the subfield
    and `g` outside it stands out (48 and 256 points kept): this is the Hermitian curve again,
    `x ^ (r + 1)` being the norm.
- **Codes with letters in `ℤ / 4` and `ℤ / 2`.** The columns of the check matrix of an additive
  code of large minimum distance form a set of Sidon type in `(ℤ / 4) ^ a × (ℤ / 2) ^ b`, and the
  Preparata code over `ℤ / 4` gives the set of full size in `(ℤ / 4) ^ a` (`b = 0`). Mixed letters
  bring nothing: by Borges, Phelps, Rifà and Zinoviev no code with the parameters of the
  Preparata code and distance 5 is additive, and an additive one of distance 6 has all its
  letters in `ℤ / 4`. No construction with `b > 0` beyond those above was found in the
  literature, and none over `ℤ / 8` longer than the Teichmüller set.

### Why exponent 8

Every construction above ends at the cube root exactly, and for one reason each time: 8 is the modulus
where the two kinds of construction both stop.

| Factor `ℤ / d` | Digits `⌈d / 2⌉` of the box | `d ^ (2/3)` | Above the cube root by |
| --- | --- | --- | --- |
| 2 | 1 | 1.59 | fields of characteristic 2: `(x, x³)` |
| 3 | 2 | 2.08 | fields of characteristic 3: `(x, x²)` |
| 4 | 2 | 2.52 | the Teichmüller set: the carry of `ℤ / 4` is the product |
| 5, 7, 9, 11, … | 3, 4, 5, 6, … | 2.92, 3.66, 4.33, 4.95, … | the box |
| 6 | 3 | 3.30 | the pairing coordinate, on `ℤ / 2 × ℤ / 3` |
| 8 | 4 | 4 | nothing: the box gives the cube root exactly |
| 16, 32, … | 8, 16, … | 6.35, 10.08, … | the box |

The box in `(ℤ / d) ^ k` holds a Sidon set of about `⌈d / 2⌉ ^ (k / 2)` elements, so it passes
the cube root exactly when `⌈d / 2⌉ > d ^ (2/3)`: for every odd `d ≥ 5` and every power of two
from 16 on, and with equality at `d = 8`. Below that the box fails and algebra takes over: a
field for 2 and 3, and for 4 the fact that adding two Teichmüller elements of `ℤ / 4` produces
their product as the carry, so that a sum gives both symmetric functions of the pair. In
`(ℤ / 8) ^ k` there are three layers, `G / 2 G`, `2 G / 4 G` and `4 G`, each a copy of `F_q`. A
set of `√n` elements has dimension one and a half over `F_q`, and the sets with a formula found
so far have dimension 1 (the Teichmüller set, `q` elements) or need a fourth layer (the
quadratics in `(ℤ / 8) ^ k × (ℤ / 2) ^ k`); a set of the plane type is excluded
(`green31-sidon-open-region.md`). So `(ℤ / 8) ^ k` is too large for the algebra that works for 2
and 4, and too small for the box that works from 16 on. A factor `ℤ / 16`, a share of factors
`ℤ / 2`, or any cyclic factor of odd order next to it is enough to leave the cube root.

Small cases do not show an obstruction: the largest Sidon set of `(ℤ / 8) ^ 2` has 8 elements,
which is `√n`, and `(ℤ / 8) ^ 3` has one of 18. The 1536 sets of 8 elements of `(ℤ / 8) ^ 2` that
contain 0 all have 4, 2, 2 and 0 elements in the four classes modulo 2
(`scripts/sidon_z8_squared.cpp`).

Nor do they suggest a counterexample to `c √n`. The same local search with the same time
(`scripts/sidon_local_search.cpp`, lower bounds only) reaches 18 in `(ℤ / 8) ^ 3` and in
`ℤ / 512`, and 40 in each of `(ℤ / 8) ^ 4`, `(ℤ / 4) ^ 6`, `(ℤ / 16) ^ 3` and `ℤ / 4096`, where
`√n = 64`; `(ℤ / 4) ^ 6` and `ℤ / 4096` are known to have Sidon sets of about 64 elements. At
these sizes `(ℤ / 8) ^ k` does not fall behind the groups where `√n` is reached, and the search
is too weak to tell them apart. A counterexample would need an upper bound below `√n` by a
factor that grows with `k`, and no method for that is known here: the only upper bound used in
this note is the count of sums, `|S|² ≤ 2 n`.

## Theorem 3: a logarithm above the cube root

**Theorem 3.** There is a constant `c > 0` such that every finite abelian group `G` of order
`n ≥ 2` has a Sidon set, in the sense of Babai and Sós, of at least `c (n log n) ^ (1/3)`
elements.

For the integers below `n` this is the theorem of Ajtai, Komlós and Szemerédi. The statement for
every finite abelian group was not found in the literature; the idea is theirs (a random sample,
then a theorem on sparse graphs, here replaced by one on hypergraphs), with one count that has to
be made in the group. It uses a theorem on *independent sets* of a hypergraph (sets
of vertices containing no edge): Duke, Lefmann and Rödl, Theorem 3. For a hypergraph with `N`
vertices, all edges of 4 vertices, every vertex in at most `t³` edges, and at most `N t ^ (7 - j - γ)`
pairs of edges with exactly `j` common vertices, for `j = 2, 3` and some `γ > 0`, it gives an
independent set of at least `c₀ (N / t) (log t) ^ (1/3)` vertices, for `t` large.

**What must be avoided.** Call a *bad triple* three distinct elements `a, c, d` with
`2 a = c + d`, and an *edge* four distinct elements that split into two pairs with the same sum.
A set with no bad triple and no edge is a Sidon set in the sense of Babai and Sós: in
`a + b = c + d`, either the four are distinct (an edge), or `a = b` and `c ≠ d` or the reverse (a
bad triple), or the pairs are equal, or `a = b` and `c = d`, which is allowed.

**Counts in `G`.** Choosing the first elements fixes the last one, so:

- at most `n²` bad triples, and at most `n³ / 8` edges (an edge comes from at least 8 ordered
  triples `a, b, c` with `d = a + b - c`);
- three elements lie in at most 3 edges (the fourth is `a + b - c`, `a + c - b` or `b + c - a`),
  so at most `n³ / 2` pairs of edges have exactly 3 common elements;
- two elements lie in at most `3 n / 2` edges (`n / 2` with the two in the same pair, `n` with
  the two in different pairs), so at most `3 n⁴` pairs of edges have exactly 2 common elements.

This is all the proof uses of the group: nothing on its exponent or its number of factors.

**Proof.** Let `n ≥ n₀`, an absolute constant fixed by the steps below. Take each element of `G`
independently with probability `p = n ^ (-2/3 + ε)`, `ε = 1/12`. The sample has about `p n` elements, and on average at most `p³ n²` bad triples,
`p⁴ n³ / 8` edges, `p⁵ n³ / 2` pairs of edges with 3 common elements and `3 p⁶ n⁴` with 2. With
positive probability the sample has at least `p n / 2` elements and each of the four numbers is
at most 8 times its average (Chebyshev for the first, Markov for the others). Fix such a sample.

- Remove one element of every bad triple: at most `8 p³ n²` elements, a vanishing share of
  `p n` since `p² n = n ^ (-1/6)`.
- The degrees add up to 4 times the number of edges, at most `4 p⁴ n³`. Remove the elements in
  more than `32 p³ n²` edges: at most `p n / 8` of them.

At least `p n / 4` elements remain; keep `N = ⌈p n / 4⌉` of them. They hold no bad triple, and
each is in at most `t³` edges for `t = 32 ^ (1/3) p n ^ (2/3)`, about `3.2 n ^ ε`. Passing to a
subset only lowers the degrees and the numbers of pairs of edges. The two conditions on pairs of edges hold with
`γ = 1`: `N t³ ≥ 8 p⁴ n³ ≥ 4 p⁵ n³`, and `N t⁴ ≥ 24 p⁵ n ^ (11/3) ≥ 24 p⁶ n⁴` because
`p ≤ n ^ (-1/3)`. The theorem gives a set with no edge and at least

`c₀ (N / t) (log t) ^ (1/3) ≥ c₀ (n ^ (1/3) / 13) (ε log n) ^ (1/3)`

elements. Below `n₀` one element is a Sidon set, which lowering `c` covers. ∎

If the cited theorem is read as asking for many vertices compared with `t`, apply it to `m`
disjoint copies of the hypergraph: the degrees are the same, the number of vertices and of pairs
of edges are multiplied by `m`, and one copy holds at least the average share of the independent
set. So only `t` large is needed.

A variant needs less of the cited paper. With `ε = 1/20` the pairs of edges with 2 or 3 common
elements are few compared with the sample (`p⁵ n³ = n ^ (-1/12)` and `p⁴ n²` per element), so one
element of each can be removed, and what is left has no two edges with two common elements:
Theorem 2 of the same paper then applies. That paper proves its Theorem 2 and states its
Theorem 3 without proof, so this variant is the one that rests on a proved statement.

**Remarks.**

- The gain is a power of `log n`, so for `(ℤ / 8) ^ k` it is a factor of order `k ^ (1/3)` over
  `2 ^ k`: the first lower bound here that is above `n ^ (1/3)` by more than a constant for that
  family, and no change of the exponent.
- The proof gives no set: it is an existence argument. Its constant is explicit only in the Lean
  proof below, and small.
- In Lean, given the hypergraph theorem (`MusicConjectures/Chords/SidonLog.lean`): the theorem
  on sparse hypergraphs is a hypothesis there, `Finset.SparseLinearIndep c t₀`, never an axiom,
  and `Finset.exists_isBabaiSosSidon_mul_log_le` gives, for every finite abelian group of order
  `n ≥ (max 5 t₀) ^ 60`, a Sidon set of at least `c / 18 * (n log n) ^ (1/3)` elements. The file
  follows the variant above with the rate `n ^ (-37/60)`: the counts in the group, the removal
  of one element of every bad triple and of every pair of edges with two common elements, and
  the arithmetic are proved; the averaging over random subsets uses PaperLib's weights
  (`PaperLib/Combinatorics/Hypergraph/Uniform.lean`, AI-written and agent-reviewed). The
  hypothesis bounds the number of edges instead of the largest degree; it follows from the
  cited Theorem 2 by keeping the half of the vertices that lie in the fewest edges, and this
  step is proved too: `Finset.SparseLinearIndepDeg c t₀` is Theorem 2 as cited, for edges of 4
  vertices, `Finset.SparseLinearIndepDeg.sparseLinearIndep` deduces the other form with `c / 4`,
  and `Finset.exists_isBabaiSosSidon_mul_log_le_of_deg` is theorem 3 given Theorem 2 alone,
  with `c / 72`.
- The hypergraph theorem is in Lean too, for edges of 4 vertices
  (`KnownResultsPaperLib/Combinatorics/Hypergraph/`, `notes/problems/green31-hypergraph-theorem.md`):
  `SparseHypergraph.exists_subset_card_ge_of_linear` is Theorem 2 as cited, with the constant
  `1 / (2304 e)` from `t = 16 ^ 4` on, so `Finset.sparseLinearIndepDeg` holds and
  `Finset.exists_isBabaiSosSidon_mul_log_le_of_card`
  (`MusicConjectures/Chords/SidonLogProved.lean`) is theorem 3 with no hypothesis, for
  `n ≥ 65536 ^ 60`. The proof of the hypergraph theorem follows Verstraëte and Wilson
  (arXiv:2409.19908), not the first proof of Ajtai, Komlós, Pintz, Spencer and Szemerédi. No
  theorem of this kind on hypergraphs was found in Mathlib, Tau Ceti, PaperLib, cslib or
  cslib-frontier. PaperLib has the graph case
  (`PaperLib/Combinatorics/ExtremalGraphTheory/LocallySparseIndep.lean`, AI-written and
  agent-reviewed: Shearer's bound for triangle-free graphs and one for graphs with few
  triangles), which is what the proof of Ajtai, Komlós and Szemerédi uses. Their proof does not
  carry over: its graph lives on a random part of a Sidon set of about `√n` elements given in
  advance (pp. 3–5), which removes the coincidences among new elements, and such a set is what
  `(ℤ / 8) ^ k` lacks.
- **Every finite group, abelian or not.** The proof of theorem 3 uses of the group only four
  counts, so it holds in a group `G` of order `n` that need not be abelian, for Sidon sets of the
  first kind in the sense of Babai and Sós (Definition 1.2, p. 102: no `x y = z w` with at least
  three of `x, y, z, w ∈ S` different). Their Theorem 4.2 (p. 105) gives about `n ^ (1/3)`
  elements in every group, by deletion. What changes in the counts:
  - an *edge* is a set of four different elements `a, b, c, d` with `a b = c d`; there are at
    most `n ^ 3`, since `d = c⁻¹ a b`;
  - a *bad triple* is `{a, c, d}` with `a a = c d`, as before, or `{a, b, c}` with
    `a b = c a`, that is `c = a b a⁻¹`, which does not exist in an abelian group; at most
    `2 n ^ 2` in all;
  - an edge through three given elements `p, q, r` has for fourth element `q r p⁻¹`,
    `p⁻¹ q r` or `p q r⁻¹` for some order of the three (solve `a b = c d` for each of the four
    places): at most 81 edges, counted without care, instead of 3. So there are at most
    `324 n ^ 3` pairs of edges with three common elements and `1296 n ^ 4` with two.

  These are the orders of magnitude of the abelian case, so the same rate `n ^ (-37/60)` and the
  same arithmetic give the same bound. In Lean: `MusicConjectures/Chords/SidonLogGroup.lean`
  (`Finset.IsMulBabaiSosSidon`, the counts, and `Finset.exists_avoiding_mul_log_le`, the part of
  the argument that does not see the group), and
  `Finset.exists_isMulBabaiSosSidon_mul_log_le_of_card`
  (`MusicConjectures/Chords/SidonLogProved.lean`): every finite group of order
  `n ≥ 65536 ^ 60` has a Sidon set of the first kind of at least
  `(1 / (165888 e)) (n log n) ^ (1/3)` elements. No lower bound with a logarithm for every finite
  group was found in the literature: Byrne and Tait (Theorem 1, p. 2) give the bound of Babai
  and Sós with the constants of Godsil and Imrich as the general one. Sidon sets of the second
  kind (`x y⁻¹ = z w⁻¹`, Definition 1.3, p. 102) are not treated here; in an abelian group the
  two kinds agree.

### What thinning a larger set can give

Theorem 3 thins a random subset of the whole group. Starting from another set does not help,
whatever the set. Let `T` be a subset of `N` elements of an abelian group of order `n`, and
`r(x)` the number of pairs `(a, b)` of `T` with `a + b = x`. The `r(x)` add up to `N ^ 2` over
the `n` elements `x`, so by the Cauchy–Schwarz inequality their squares add up to at least
`N ^ 4 / n`: this is the number of `(a, b, c, d)` in `T` with `a + b = c + d`. At most `7 N ^ 2`
of them have two equal entries, and four different elements give at most 8 of them, so `T`
contains at least `(N ^ 4 / n - 7 N ^ 2) / 8` edges, which is at least `N ^ 4 / (16 n)` when
`N ≥ 4 √n`.

- Removing one element per edge from a random part of `T` keeps about `N ^ (4/3) / E ^ (1/3)`
  elements, `E` the number of edges: at most `(16 n) ^ (1/3)`.
- The theorem on sparse hypergraphs, with `t ^ 3` of the order of `E / N` edges through an
  element, gives about `(N / t) (log t) ^ (1/3)`: at most a constant times `(n log n) ^ (1/3)`.

So these two tools reach the cube root, with the logarithm, and no further, from every starting
set of more than `4 √n` elements; and a starting set of fewer elements is already of the size
looked for. A Sidon set of `c √n` elements in `(ℤ / 8) ^ k` has to be built, not cut out of a
larger set by counting alone. (Our remark; the inequality is the usual lower bound on the
additive energy of a set.)

### What the digits of infinite Sidon sequences give

An infinite Sidon sequence of integers met the same wall: the greedy choice has about `x ^ (1/3)`
terms below `x`, and Ruzsa passed it with `x ^ (√2 - 1 + o(1))` (`√2 - 1 = 0.414…`). His
sequence starts from a set that is Sidon for free, the numbers `log p`, `p` prime (a product of
two primes gives back the two primes). He writes `α log p` in base 2 for a real `α` taken at
random, keeps its digits down to a place that depends on the size of `p`, cuts them into blocks
and leaves an empty place between blocks, so that adding two terms never carries from a block
to the next (pp. 64–66, Lemma 2.2); the exponent comes from balancing the quadruples that
collide after the cut against the size of the set ((2.19), p. 71). Cilleruelo gets the same
exponent with the digits `log_g p` modulo `q_j`, discrete logarithms of `p` modulo a list of
primes `q_j`, written in a mixed base (§2.1, p. 4); his finite model is the Sidon set
`{log_g p : p ≤ √q}` of `ℤ / (q - 1)` (p. 2).

For `(ℤ / 8) ^ k` neither brings anything (our remarks, on paper):

- **Blocks without carries are the box.** A digit that never carries modulo 8 is one of
  `0, 1, 2, 3`, so a set built from such blocks lies in `{0, 1, 2, 3} ^ k`, the box of the table
  above, and a Sidon set of integers below `4 ^ k` written in base 4 already fills it up to
  `2 ^ k / 2`. Cutting the digits is what lets one sequence serve every length at once; one
  finite group has one length, and for it the cut only removes elements. What the box can hold
  at most is the question of the `B₂` codes of coding theory: sets of words over the letters
  `0, …, q - 1` whose sums of two words, taken letter by letter in the integers, are all
  distinct. Their rate is `log |S| / (k log q)`. A Sidon set of integers below `q ^ k` written
  in base `q` has rate `1/2` in the limit, and for `q = 4` the rate is at most `0.5789` (Della
  Fiore and Dalai, Theorem 3.2, p. 5): at most about `2.23 ^ k = n ^ 0.386` in the box, so the
  box can pass the cube root but never reach `√n`. Passing it is as hard as a question on
  words of `0` and `1`: writing each letter `0, 1, 2, 3` as `a + 2 b` with `a` and `b` in
  `{0, 1}` turns a Sidon set of the box into one of `{0, 1} ^ (2 k)` of the same size (equal
  sums of the `a` and of the `b` give equal sums of the letters), so a Sidon set of
  `(2 + ε) ^ k` points of the box is a set of words of `0` and `1` of rate above `1/2`. No
  construction of rate above `1/2` was found in the literature, for `q = 2` or `q = 4`.
  For words of `0` and `1` the rate `1/2` is that of the points `(x, x³)` over a field of `2 ^ r`
  elements (Lindström 1969, p. 405), the rate is at most `0.57525…` (Cohen, Litsyn and Zémor,
  Theorem 1, p. 155), which with the remark above gives `n ^ 0.3835` for the box, and Lindström
  asks for a proof that it is exactly `1/2` (1972, p. 264); if it is, the box stops at the
  cube root.
  In Lean (`MusicConjectures/Chords/SidonNoCarry.lean`): a Sidon set of the box is one of
  `(ℤ / 8) ^ k` (`Finset.IsBabaiSosSidon.image_natCast_zmod_eight`), and the passage to words of
  `0` and `1` with the bound it carries (`Finset.IsBabaiSosSidon.image_binaryDigits`,
  `Finset.IsBabaiSosSidon.card_le_of_binary`).
- **Searches by computer** (lower bounds only, except where said; every set rechecked by a
  second program). In the box `{0, 1, 2, 3} ^ k`, sums in the integers:

  | `k` | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
  | --- | --- | --- | --- | --- | --- | --- | --- | --- |
  | largest set found | 3 | 6 | 14 | 26 | 53 | 99 | 192 | 353 |
  | `2 ^ k` | 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256 |

  The values for `k ≤ 3` are exact (exhaustive search). From `k = 3` on the best sets are unions
  of orbits of the cyclic shifts of the letters. The Sidon sets of integers of Bose and Chowla
  written in base 4 give 3, 5, 10, 18, 36, 67, 131 for `k = 1, …, 7`. The ratio to `2 ^ k` stays
  between 1.4 and 1.75 and does not grow. In `(ℤ / 8) ^ k`, sums modulo 8:

  | `k` | 2 | 3 | 4 | 5 | 6 |
  | --- | --- | --- | --- | --- | --- |
  | largest set found | 8 | 18 | 41 | 88 | 189 |
  | `2 ^ k` | 4 | 8 | 16 | 32 | 64 |
  | `√n` | 8 | 22.6 | 64 | 181 | 512 |

  For `k ≥ 4` the best sets are unions of orbits of the Frobenius map of the Galois ring of
  `8 ^ k` elements; a search without symmetry gives 18, 38, 77, 155. The ratio to `2 ^ k` grows,
  from 2 to 2.95, and the sizes are within 3 % of `1.6 · 2 ^ k · k ^ (1/3)` for `k ≥ 3`, a
  constant times `(n log n) ^ (1/3)`: the growth of Theorem 3, not a larger exponent. The same search in `(ℤ / 4) ^ 6`, where a Sidon
  set of 64 elements exists, finds only 37, so searches of this kind do not see the sets of
  full size even where they exist, and these numbers say nothing against `c √n`.
- **Shifted copies of one Sidon set.** For words of `0` and `1` the constant, not the rate, has
  been improved: a Lean proof on Left to Solve (`proofs/oeis-a309370.lean` of
  `lefttosolve2/open-math-agents`, against the asymptotic `2 ^ (n / 2 + 1)` conjectured in
  OEIS A309370) takes a Sidon set `T` of `ℤ / (64 ^ k - 1)` with about `8 ^ k` elements, its
  seven shifts by the multiples of `D = (64 ^ k - 1) / 7`, written in base 2, and three more
  letters that name the shift: `6 · 8 ^ k` words of length `6 k + 3` for `k ≥ 1024`, where the
  conjecture allows `√32 · 8 ^ k`. Two copies collide rarely because few pairs of numbers that
  differ by a multiple of `D` add without carries: the number of such pairs grows, for each
  binary digit, by less than `√8`, the value at which the copies of `T` would start to collide
  (their bound gives `22.5 ^ (1/3) = 2.823` against `√8 = 2.828`). With `|J|` shifts named by
  `t` letters the gain is `|J| / 2 ^ (t / 2)`, so a set of shifts of size `2 ^ (ρ P)` with
  `ρ > 1/2` among the numbers of period `P` in base 2, all of whose differences stay below
  `√8`, with `P` growing with the length, would give a rate above `1/2` (our remark). The
  growth for a shift is the largest eigenvalue of a product of two matrices, one for each
  digit, read off the two inequalities of that proof; for a shift with random digits it is
  `2.92`, above `√8`, and it is lowest, `2.56`, for the alternating digits `0101…`. A search
  for the largest set of shifts of period `P` with all differences below `√8` (greedy, 300
  starts) finds 7, 5, 6, 7, 5, 6, 5, 11, 7, 6 shifts for `P = 3, …, 12`, against `2 ^ (P / 2)`
  from 2.8 to 64: the seven shifts of period 3 are the best case, and nothing grows. No gain
  in the rate this way, for these two matrices.
- **Discrete logarithms land in cyclic groups.** The digits of Cilleruelo form a homomorphism
  into a product of the cyclic groups `ℤ / (q_j - 1)`. To land in `(ℤ / 8) ^ k` one can keep
  only the class of `p` modulo eighth powers at `k` primes, or of `P_j(c)` for `k` polynomials
  over a field `F_q` with `8 ∣ q - 1`, which gives a set `S` of `q` elements. The number of
  `a + b = c + d` in `S` is then `8 ^ (-k)` times the sum, over the characters `χ` of
  `(ℤ / 8) ^ k`, of `|Σ_{s ∈ S} χ(s)| ^ 4`. The trivial character gives `|S| ^ 4 / n`, the count
  of the previous subsection. For `|S| = c √n`, a Sidon set needs the fourth powers of the other
  sums to add up to `(2 - c²) |S| ² n` to the first order, where a random set of that size has
  `2 |S| ² n`: the saving looked for is in the constant. Weil's bound gives `D √q` for each sum,
  with `D` the degree of the product of the `P_j`, which grows with `k`: the right order, and
  nothing on the constant. So nothing shows that such a set collides less than a random one,
  and thinning a set that collides as a random one gives the cube root. The sets of full size
  in fields are those where these sums are known exactly, not only bounded.

### What the proofs of the Riemann hypothesis give

Two proofs of the Riemann hypothesis checked in Lean were read for methods: the one of Alpöge
with Claude, in the shorter version of Sernau and others (its reading guide), and the manuscript
of OpenAI for the zeta functions of all number fields (its introduction, pp. 1–6). Neither is
refereed. Both carry to the integers the method of Stepanov for curves over a field of `Q`
elements: a nonzero function that vanishes to order `r` at each of the `N` points, with poles of
total degree `D`, gives `r N ≤ D`, and with `Q = r²` Bombieri gets `N ≤ Q + (2 g + 1) √Q`
(manuscript, (1.1), (1.3), (1.9), pp. 2 and 4). For the integers the function becomes a
nonzero integer, or a tensor, divisible by a high power of many primes, and bounded in size;
the main terms cancel, and the square root is the balance between the multiplicity gained and
its cost. In Alpöge's proof the multiplicity is the length `m` of a chain of theta lifts
(theorems A, B and C of the guide and its main inequality); in the manuscript it comes from the
Frobenius map at one auxiliary prime `q`: a digit `b` in base `q` has `b ^ m ≡ b` modulo `q`
when `m` is a power of `q`, so a high digit can be made an exact `m`-th power without the low
digits telling it ((1.13), (1.14), p. 5).

For this note (our reading):

- **No step here waited for the Riemann hypothesis.** The sets of full size in this repository
  rest on the bound of Weil for curves over finite fields, which is the theorem that the method
  of Stepanov proves.
- **The obstacle is not an estimate of that kind.** As said above for the discrete logarithms,
  a set of `c √n` elements is a Sidon set when a fourth moment of character sums is
  `(2 - c²) |S| ² n` and not `2 |S| ² n`: the saving is in a constant, and a square-root bound
  on each sum, however sharp its error term, does not give it. What is missing is an exact
  count, as in the fields.
- **The digit that is its own power is the Teichmüller digit.** In the Galois ring of `8 ^ k`
  elements the elements with `x ^ q = x`, `q = 2 ^ k`, are the Teichmüller set; the sets built
  on it are those of the attempts above (orbits, sections, lifting from exponent 4), and they
  stop at the cube root or at a constant times it.
- **Not tried: the other direction.** The method of Stepanov gives upper bounds on a number of
  points, by a rank that increases when one passes from residues to integers ((1.11), p. 4),
  which is how a carry appears there. Whether such an argument bounds the Sidon sets of
  `(ℤ / 8) ^ k` below `c √n`, which would answer the question in the negative, was not examined
  here; the searches above (8, 18, 41, 88, 189 for `k = 2, …, 6`) neither support nor exclude
  it, since the same search misses the sets of full size of `(ℤ / 4) ^ k`.

The collection that holds the manuscript has no entry on Sidon sets (its list of contents was
searched for the word).

### The other direction: an upper bound below `√n`?

A first look at the direction left open above (our remarks; nothing here is a proof of an upper
bound beyond counting).

- **Counting.** In a Sidon set `S` of `N` elements, in the sense of Babai and Sós, of a group
  of order `n` with `t - 1` elements of order 2, an element `x` with `2 x ≠ 0` is a difference
  `a - c` of at most one ordered pair of `S`, and an element of order 2 of at most two (`a - c`
  and `c - a`, since `a + a = c + c` is allowed): `N (N - 1) ≤ n + t - 2`. For `(ℤ / 8) ^ k`,
  `t = 2 ^ k`: at most 3, 8, 23, 64 elements for `k = 1, 2, 3, 4`. Counting in the classes
  modulo a subgroup gives the same bound: by the Cauchy–Schwarz inequality it says that
  a set near the bound is spread evenly over the classes. Since the numbers of elements in the
  classes are integers it can exclude a little more, next to the bound only (below: 23 for
  `k = 3`).
- **The two notions differ here.** The table of searches above was computed with the strict
  notion, where the sums `a + a` are distinct too; its sets are Sidon sets in the sense of
  Babai and Sós, and its values stay lower bounds. With the notion of Babai and Sós itself, a
  search over all subsets finds 3, 8 and 21 elements for `k = 1, 2, 3` (the same search with
  the strict notion: 3, 7, 18), against the bounds 3, 8, 23; for `k = 3` the search stopped
  before the end, and 21 is the maximum by the complete search by class sizes further down.
  The set of 21 found has 7 pairs `{a, a + e}`, one for each
  element `e` of order 2, and classes modulo 2 of sizes 7, 2, 2, 2, 2, 2, 2, 2.
- **Three orbits.** A search over the unions of orbits of the Teichmüller units in the Galois
  ring finds `3 (q - 1)` elements for `q = 8` and `3 (q - 1) + 1` for `q = 16` and `q = 32`
  (21, 46, 94; the strict notion had 18, 41, 88): three orbits, and 0. Two of the orbits are
  paired by the elements of order 2 (`2 a = 2 c` for `q - 1` pairs), which the strict notion
  forbids. This is a better constant than `2 · 2 ^ k - 1` (`SidonTwoOrbits.lean`), and still a
  multiple of the cube root.
- **Three orbits, proved for odd `k`.** With `T*` the Teichmüller set without 0, the set
  `T* ∪ 5 T* ∪ 6 T*` is a Sidon set in the sense of Babai and Sós, of `3 (2 ^ k - 1)` elements,
  for every odd `k` (`SidonThreeOrbits.lean`,
  `SidonTwoOrbits.exists_isBabaiSosSidon_pi_zmod_eight_of_odd`). In the Witt coordinates over
  the field `F` of `2 ^ k` elements the three orbits are `(t, 0, 0)`, `(t, 0, t ^ 4)` and
  `(0, t, t ^ 2)`, `t ≠ 0`; comparing the sums of two elements by the number of them in the third
  orbit leaves two conditions on `F`: `a ^ 2 + a b + b ^ 2 ≠ 0` for `a, b ≠ 0` (no element of
  order 3) and `a ^ 4 + a ^ 3 b + a ^ 2 b ^ 2 + a b ^ 3 + b ^ 4 ≠ 0` for `a ≠ b` (no element of
  order 5). Both hold for odd `k`. For even `k` the first fails and so does the set:
  `2 (ω, 0, 0) = (0, 1, 1) + (0, ω, ω ^ 2)` when `ω ^ 2 + ω + 1 = 0`. The element 0 cannot be
  added to this set (`0 + (0, t ^ 2, t ^ 4) = (t, 0, 0) + (t, 0, t ^ 4)`); the sets of
  `3 (q - 1) + 1` elements found for `q = 16, 32` use other multipliers.
- **Three orbits for the other `k`.** A second family does not depend on the parity of `k`:
  `T* ∪ (1 + 4 c) T* ∪ 2 T*`, in Witt coordinates `(t, 0, 0)`, `(t, 0, γ t ^ 4)` and `(0, t, 0)`,
  `t ≠ 0`, with `γ` the fourth power of the residue of `c`. It is a Sidon set in the sense of
  Babai and Sós, of `3 (2 ^ k - 1)` elements, as soon as `γ ≠ 0`, `x ^ 2 + x + γ ^ 2` has no
  root in `F` (`γ` has absolute trace 1) and `x ^ 3 + x + γ` has no root in `F`
  (`SidonThreeOrbitsTwist.lean`, `SidonTwoOrbits.exists_isBabaiSosSidon_pi_zmod_eight_of_twist`,
  with the two conditions written without division). The number of such `γ` is 0 for
  `k = 2, 3` and 4, 6, 12, 22, 32, 90, 180, 342, 696 for `k = 4, …, 12`
  (`scripts/sidon_three_orbits_twist.py`, which also checks the set itself for `k ≤ 6`), near
  `2 ^ k / 6`.
- **A twist exists for every even `k ≥ 4`, so the constant 3 holds for every `k ≥ 3`.** (Our
  argument, on paper; the Lean file takes `γ` as given.) Let `k` be even, `q = 2 ^ k`, so that
  `3 ∣ q - 1` and `F` has elements that are not cubes.
  1. *If `w ∈ F` is not a cube, then `γ = w + 1 / w` is not 0 and `x ^ 3 + x + γ` has no root
     in `F`.* Let `x ∈ F` be a root and `v` a root of `v ^ 2 + x v + 1` in the field of `q ^ 2`
     elements, so `x = v + 1 / v` and, in characteristic 2,
     `x ^ 3 + x = v ^ 3 + 1 / v ^ 3 = w + 1 / w`: then `v ^ 3` is `w` or `1 / w`. Either
     `v ∈ F`, and `w` is a cube, or the other root `1 / v` is `v ^ q`, so `v ^ (q + 1) = 1`;
     with `v ^ (3 (q - 1)) = 1` and `gcd (3 (q - 1), q + 1) = 1` (`q ≡ 1` modulo 3) this gives
     `v = 1` and `w = 1`, a cube. And `γ = 0` only for `w = 1`.
  2. *For `k ≥ 6` some non-cube `w` has `Tr (w + 1 / w) = 1`.* Fix a non-cube `θ`; every
     `θ c ^ 3`, `c ≠ 0`, is a non-cube. On `F \ {0}` the function `c ↦ Tr (θ c ^ 3 + 1 / (θ c ^ 3))`
     is the polynomial with the `2 k` monomials `θ ^ (2 ^ i) c ^ (3 · 2 ^ i)` and
     `θ ^ (- 2 ^ i) c ^ (- 3 · 2 ^ i)`, `0 ≤ i < k`, exponents modulo `q - 1`. These exponents
     are distinct and not 0: `3 · 2 ^ i ≡ ± 3 · 2 ^ j` would make `m = (q - 1) / 3` divide
     `2 ^ i ± 2 ^ j`, a number below `q + 1` with at most two binary digits 1 or with its digits 1
     in one block shorter than `k`, while `m = 1 + 4 + … + 4 ^ (k / 2 - 1)`, `2 m` and `3 m = q - 1`
     have at least three separate digits 1, or `k` in a block. So the polynomial is not 0 and has
     degree at most `q - 2`: it does not vanish on all the `q - 1` elements `c ≠ 0`, and it takes
     the value 1.
  3. For `k = 4` the count above gives four `γ`. The count also confirms step 1 and its converse
     for even `k ≤ 12`: the suitable `γ` are exactly the `w + 1 / w` of trace 1 with `w` not a
     cube.

  With `SidonThreeOrbitsTwist.lean` for even `k ≥ 4` and `SidonThreeOrbits.lean` for odd `k`,
  `(ℤ / 8) ^ k` has a Sidon set in the sense of Babai and Sós of `3 (2 ^ k - 1)` elements for
  every `k ≥ 3`; the step from `γ` given to `γ` found is in Lean for no `k` yet. (For odd `k`
  the same family works when a `γ` exists, which the count gives for `5 ≤ k ≤ 11`: there every
  element is a cube, and the number of `γ` is `(C - S' + 3 S) / 6`, with `C` the number of
  points `x ≠ y` of the conic `x ^ 2 + x y + y ^ 2 = 1` and `S`, `S'` the sums of
  `(-1) ^ Tr (x ^ 3 + x)` over `F` and over these points.)
- **Three orbits and 0: where the constant 3 stands.** `SidonThreeOrbitsAll.lean` takes the
  set `{0} ∪ {(t, 0, 0)} ∪ {(t, 0, b t ^ 4)} ∪ {(0, s, α s ^ 2)}` (`t, s ≠ 0`), of
  `3 · 2 ^ k - 2` elements, proves it a Sidon set in the sense of Babai and Sós under trace
  conditions on `α` and `b` and the absence of a root of `y ^ 3 + y = (α + b) / (α + 1) ^ 3`,
  and proves that such a pair exists for every `k ≥ 8`
  (`SidonThreeOrbitsAll.exists_isBabaiSosSidon_pi_zmod_eight_three_orbits_of_eight_le`; the
  existence uses the Hasse bound for elliptic curves, from cslib-frontier). For the small `k`,
  by computation (`scripts/sidon_three_orbits_zero.py`, which also checks the sets directly):
  the number of pairs `(α, b)` with these conditions is 0, 4, 20, 60, 322 and 1504 for
  `k = 3, ..., 8`, and for `k = 3, 4, 5` they are exactly the pairs for which the set is a
  Sidon set (none for `k = 3`). Together with the two families above, in `(ℤ / 8) ^ k`:

  | `k` | elements | status |
  |---|---|---|
  | 3 | 21 = `3 (2 ^ k - 1)` | Lean (`SidonThreeOrbits.lean`); 22 is not reached by this family |
  | 4, 5, 6, 7 | `3 · 2 ^ k - 2` = 46, 94, 190, 382 | Lean (`SidonThreeOrbitsSmall.lean`, one pair `(α, b)` checked for each `k`) |
  | `k ≥ 8` | `3 · 2 ^ k - 2` | Lean (`SidonThreeOrbitsAll.lean`) |

  So `3 · 2 ^ k - 2` is in Lean for every `k ≥ 4`
  (`SidonThreeOrbitsAll.exists_isBabaiSosSidon_pi_zmod_eight_three_orbits`, in
  `SidonThreeOrbitsSmall.lean`).

  Without the element 0, `3 (2 ^ k - 1)` is in Lean for every odd `k`, and for even `k ≥ 4`
  given a twist `γ`, whose existence is proved above without the Hasse bound. All of this is a
  constant 3 on the cube root of `n`, not a gain in the exponent.
- **All unions of three orbits, and none of four.** A complete list of the sets `T* ∪ b T* ∪ c T*`
  that are Sidon sets in the sense of Babai and Sós, up to the choice of `b` and `c` in their
  orbits: 1, 8, 42, 294 and 6204 of them for `k = 3, 4, 5, 6, 7` (0, 4, 35 and 246 of the first
  four counts still accept the element 0). For even `k` they exist too, with other multipliers
  than 5 and 6: for `k = 4`, six of the eight have one orbit in `2 R` and one of units. No
  union of four orbits that contains `T*` is such a set for `k ≤ 7`; for `k ≤ 6` there is not
  even a set of four orbits whose three triples with `T*` all are. So the constant 3 is the end
  of this family in the range computed, and a constant growing with `k` would have to come from
  sets that are not unions of orbits of the Teichmüller units. (`k = 8` was not finished.)
- **A count class by class, and why `3 · 2 ^ k - 2` is the end of this shape.** Let `S` be a
  Sidon set in the sense of Babai and Sós in `G = (ℤ / 8) ^ k`, `q = 2 ^ k`, and for each of the
  `q` classes `x` of `G` modulo `2 G` let `m_x` be the number of elements of `S` in it. Then

  `∑_x m_x (m_x - 1) ≤ q ^ 2 + q - 2`.

  Proof. Two different elements of `S` in one class differ by a nonzero element of `2 G`, a
  group of `q ^ 2` elements. If `a - a' = c - c'` with `a ≠ a'` in one class and `c ≠ c'` in one
  class, then `a + c' = c + a'`, so by the Sidon property `(a, a') = (c, c')` or
  `(a, a') = (c', c)`; the second means `2 (a - a') = 0`. So the ordered pairs give different
  differences, except that a pair and its reverse give the same one when it has order 2. There
  are `q ^ 2 - q` elements of `2 G` of order 4 and `q - 1` of order 2, hence
  `∑_x m_x (m_x - 1) ≤ (q ^ 2 - q) + 2 (q - 1)`. ∎

  **Consequence.** If one class holds `q` elements of `S` (the most a class can hold), then
  `#S ≤ 3 q - 2`. Indeed the other `q - 1` classes then satisfy `∑ m_x (m_x - 1) ≤ 2 q - 2`,
  and `m ≤ 1 + m (m - 1) / 2` for every `m`, so they hold at most `2 (q - 1)` elements. The
  three-orbit sets with 0 have exactly this shape (`q` elements in `2 G`, two in every other
  class) and reach `3 q - 2` for `k ≥ 4`: they are the largest sets with a full class, and all
  their differences fill `2 G` exactly. With a class of `q - j` elements the same count leaves
  room for about `q √(2 j + 2)` elements elsewhere, so a set clearly above `3 q` must have no
  class close to full, and about `√q` elements in most classes. The count is not found in the
  literature searched for this note.
  In Lean: `MusicConjectures/Chords/SidonClassCount.lean`, the count as
  `Finset.IsBabaiSosSidon.card_pairs_le` and the consequence as
  `Finset.IsBabaiSosSidon.card_le_three_mul_two_pow_sub_two` (the general form, for any group
  cut into classes, is `Finset.IsBabaiSosSidon.card_le_of_full_class`).

  What was tried for such sets in `(ℤ / 8) ^ 4` (64 elements allowed, 46 known), without
  result: four elements above each class, taken on a line of the affine plane over the field of 4
  elements, or given by polynomials of low degree; unions of orbits of a unit of order 3 or 5;
  free search with at most 3 or 4 elements in a class. None passes 41. The set of 46 is rigid:
  starting from it, removing up to 16 random elements and filling again gave back the same set
  in each of 4 million trials (`scripts/sidon_babai_sos_restart.cpp`). Whether `(ℤ / 8) ^ 4`
  has a Sidon set of 47 elements is the smallest question that would tell whether the constant 3
  can be passed.

  Three other kinds of search, none better. (1) Swaps at a fixed size: keep `N` elements, count
  the forbidden coincidences of sums, and replace an element that takes part in one by the
  element that leaves the fewest, with a list of recent moves that may not be undone
  (`scripts/sidon_swap_search.cpp`). It finds 8 in `(ℤ / 8) ^ 2` at once, but not 20 in
  `(ℤ / 8) ^ 3` nor 42 in `(ℤ / 8) ^ 4` in some minutes (it stays at one or two coincidences).
  (2) The question as a satisfiability problem, one variable for each element and for each pair
  (`scripts/sidon_sat.py`): the solver proves in 11 seconds that `(ℤ / 8) ^ 2` has no set of 9,
  and gives no answer for 19 in `(ℤ / 8) ^ 3` after 200 seconds. (3) A smooth search
  (`scripts/sidon_smooth_search.py`): each element has a weight between 0 and 1, and the weights
  move uphill for `∑ w - λ V(w)`, where `V` is the polynomial in the weights, of degree 1 in each,
  that counts the forbidden coincidences when the weights are 0 or 1; `V` and its gradient are
  computed by Fourier transforms on the group, which is the view of a set by its Fourier
  coefficients (a Sidon set is one whose coefficients have a fourth moment as small as can be).
  Rounded and filled, the result has 16.3 elements on average in `(ℤ / 8) ^ 3` (best 17) and 36.3
  in `(ℤ / 8) ^ 4` (best 38), against 15.9 and 35.8 for a filling in random order: a small gain,
  far from 21 and 46. The function has no slope at large scale: its smooth maximum is the
  constant weight, and below it every maximal Sidon set is a local maximum.

  Three ways of moving by larger steps, in `(ℤ / 8) ^ 4`. (1) A symmetry applied to a part of the
  set (`scripts/sidon_partial_symmetry.cpp`): a class modulo `2 G`, a few classes, or the
  elements with a given digit at a given place are replaced by their image under a random
  affine map, the clashing images are dropped and the set is filled again. From the set of 46,
  none of a million such moves gave a set of 46 other than the one it started from; from random
  fillings the sizes reached are 40 and 41. (2) One pattern for all slices
  (`scripts/sidon_slice_pattern.cpp`): a set `B` of `m` elements of `(ℤ / 8) ^ 3` and, for each
  value `d` of the last digit, the slice `{(A_d b + t_d, d) : b ∈ B}` with `A_d` invertible; the
  search is over `B`, the `A_d` and the `t_d`. It finds sets of 24 and 32 (`m = 3, 4`), and for
  `m = 5` (40 elements) it stays at 14 coincidences. (3) Sets kept by a chosen symmetry `x ↦ A x`,
  that is unions of its orbits, filled and refilled orbit by orbit
  (`scripts/sidon_orbit_unions.cpp`). This one finds 46 again, both for `A` of order 15 (the
  units of the field of 16 elements) and for its cube, of order 5. For the other symmetries tried
  the largest sets found have: 44 for `A` of order 7 (a unit of the field of 8 elements on three
  digits, the fourth digit fixed; three runs, each 44); 43 for the cyclic shift of the four
  digits, and for `A` of order 3 without fixed point; 42 for `x ↦ 5 x`; 41 for `A` of order 3
  with a fixed plane and for the exchange of the digits in two pairs; 31 or fewer for `x ↦ 3 x`
  and for three symmetries of order 6 and 14. The set of 44 is of another shape than the set of
  46: six orbits of 7 elements and two fixed elements, with 9 elements in the class of `2 G`, 3
  in seven classes, 2 in seven classes and one class empty, so it uses 128 of the 270 allowed by
  the count class by class. One such set, as words of four digits:

  `0555 4153 1565 7635 4435 7575 2705 3005 2422 2002 0662 4202 2622 0022 0000 7043 1523 3273 4033
  7133 6703 6642 1224 4574 4764 5734 2074 7454 1724 0002 3014 1764 5264 0174 0764 5374 2474 7206
  2376 2726 1116 2276 1636 1346`

  with `A` the matrix of rows `(0, 1, 1, 0)`, `(7, 1, 2, 0)`, `(7, 7, 1, 0)`, `(0, 0, 0, 1)`.

  Groups with two generators give nothing more in `(ℤ / 8) ^ 4` (order 21 on three digits: 24;
  the unit of order 5 with the Frobenius map: 41; the unit of order 3 with it: 43). In
  `(ℤ / 8) ^ 5`, where the count allows 181 and the three orbits with 0 give 94, the same search
  finds 94 again for the units of the field of 32 elements (order 31), and **sets of 93 of
  another shape** for four other symmetries, in each run: the cyclic shift of the five digits,
  the Frobenius map of the field of 32 elements, and a unit of the field of 16 elements, or its
  cube, on four digits with the fifth fixed. With the shift, the 32 classes modulo `2 G` hold 3
  elements (15 classes), 4 (10 classes), 1 (6 classes) and 2 (1 class): no class is crowded, and
  the set uses 212 of the 1054 allowed by the count class by class, where a set with a full
  class uses all of it. So sets of about `3 · 2 ^ k` elements exist in the spread shape that a
  larger set must have. Continuing from these sets without any symmetry (removing a few elements
  and filling again) did not give 94 in some minutes; a free search from nothing reaches 87 in
  the same time. A unit of order 7 on three digits gives 71, and the groups of order 21 tried
  give 27. In `(ℤ / 8) ^ 3` the shift of the three digits gives 21. One set of 93 kept by the
  shift of the digits, as words of five digits:

  `26341 12634 41263 34126 63412 71761 17176 61717 76171 17617 22222 56750 05675 50567 75056`
  `67505 66666 70705 07057 70570 05707 57070 26706 67062 70626 06267 62670 56240 05624 40562`
  `24056 62405 41530 04153 30415 53041 15304 54473 35447 73544 47354 44735 57642 25764 42576`
  `64257 76425 41115 11154 11541 15411 54111 54453 35445 53544 45354 44535 67541 16754 41675`
  `54167 75416 62303 23036 30362 03623 36230 04526 60452 26045 52604 11111 45260 74030 07403`
  `30740 03074 40307 37721 13772 21377 72137 77213 55251 15525 51552 25155 52515 76452 27645`
  `52764 45276 64527`

  **In `(ℤ / 8) ^ 6` the same search passes the three orbits.** There the count allows 512 and
  the three orbits with 0 give 190. Write the group as the ring `R = (ℤ / 8)[x] / (x⁶ + x + 1)`
  (a word is the list of the coefficients of `1, x, …, x⁵`), in which `x` has order 252, and
  let `ξ = x ^ 4`, of order 63. Among the sets kept by the multiplication by `ξ³` (order 21)
  the search found a Sidon set of **210** elements in one run of three (the two others stopped at
  190); among those kept by `ξ³` and by the square of the Frobenius map of `R` (the ring map
  with `ξ ↦ ξ²`), a set of **211**; among those kept by `ξ⁷` and the Frobenius map, a set of 208.
  The three were checked by a separate program. So `3 · 2 ^ k - 2` is not the maximum for
  `k = 6`: 211 is `3.29 · 2 ^ 6`. None of them has a full class modulo `2 G`: the set of 210
  has 6 elements in 21 classes and 2 in 42, and no element in `2 G`; the set of 211 has 22
  elements in `2 G`, and 4 or 5 in each other class. The set of 210 is also a Sidon set in the
  strict sense (the doubles `a + a` are different too). No formula was read out of these sets:
  in the coordinates `a = t₀ + 2 t₁ + 4 t₂` with `t_i` zero or a power of `ξ`, the orbits show no
  visible rule, as for the sets of 93 above. That a search does better than the three orbits for
  larger `k` agrees with what random sets give, about `(n log n) ^ (1/3)`: the free search
  reaches 41 of 46 for `k = 4` and 87 of 94 for `k = 5`. The set of 211, as words of six digits:

  `000000 121110 036543 714514 661440 522361 621673 353264 263454 207760 532160 440533 160247`
  `512245 514552 515002 571136 461533 100342 775025 401052 075650 323760 733322 522773 600722`
  `116431 040570 732767 044705 105424 450113 057333 150113 360662 657324 742674 533636 716604`
  `433673 250636 346372 243173 665672 730340 645340 437001 606043 060335 267240 524605 502342`
  `522503 307535 513174 026263 005644 107367 737661 663735 637203 674321 355606 043457 350003`
  `200171 355623 047524 276301 775174 724005 345171 107325 471423 326566 774742 646265 347116`
  `152352 401631 505745 704727 703713 776001 301156 104220 705226 526060 126434 367546 767644`
  `326244 657216 656652 360153 264560 346272 147160 701066 161542 173760 564772 174464 064776`
  `516547 442341 057212 252014 300375 642746 562272 164577 066724 332473 206356 233517 735016`
  `377324 552513 231452 622745 655344 142136 770602 532321 052474 442352 572527 606167 610315`
  `215175 152713 314666 211277 037544 174073 373540 120516 131276 314357 215564 353472 410731`
  `431651 714215 417735 435055 470311 026000 022660 406260 246442 060200 622606 464620 266426`
  `244422 064042 246464 442002 466606 064022 404062 046602 464444 040024 266666 246026 664420`
  `763760 166373 200762 400534 732327 000745 145464 110557 031214 720226 253724 342234 614676`
  `777366 033237 346772 752204 556035 057737 137636 050113 055001 626751 644445 767512 250121`
  `647555 110176 643646 142703 740764 625215 371062 623034 445722 350702 103347 362621 770003`
  `715152 753461 723711`

  Longer runs. In `(ℤ / 8) ^ 6`, with the group of order 42 generated by `ξ⁹` (order 7) and the
  Frobenius map, five runs gave 218, 217, 217, 217 and 211; with `ξ³` alone two more runs gave
  211, with `ξ³` and the Frobenius map 211, with `ξ⁷` and the Frobenius map 208 again, with `ξ⁹`
  and the square of the Frobenius map 203, with `ξ²¹` and the Frobenius map 196. The set of 218
  has 8 elements in `2 G`, 6 in 14 classes and 3 in 42 classes, and its doubles are different.
  In `(ℤ / 8) ^ 7` (the count allows 1448, the three orbits with 0 give 382) the sets kept by the
  units of the field of 128 elements stop at 382 (two runs), and those kept by the Frobenius
  map alone reach **395**, with at most 9 elements in a class; four more runs from that set did
  not improve it, but these runs are short for that size (about 3000 moves each). In
  `(ℤ / 8) ^ 5` four more runs of the same length gave 93 each. The sets of 218 and 395 are in
  `scripts/sidon_orbit_unions_sets.txt`, and `scripts/sidon_check_words.py` checks them. So for
  `k = 6, 7` the largest sets known are 218 and 395, that is `3.41 · 2 ^ 6` and `3.09 · 2 ^ 7`.

  A faster version of the program (a bit for each sum that is taken, and for each orbit the
  element that blocked it at its last test) makes about 13 times more moves at `k = 7` and
  reaches `k = 8`. In `(ℤ / 8) ^ 7` two more starts with the Frobenius map, with about 68000
  moves each, gave 395 again, each time a different set. In `(ℤ / 8) ^ 8` the count allows 4096
  and the three orbits with 0 give 766. Write `R = (ℤ / 8)[x] / (x⁸ + x⁴ + x³ + x² + 1)`, `ξ` for
  the unit of order 255 that is a power of `x`, `σ` for the Frobenius map (`σ ξ = ξ²`). The sets
  kept by a power of `ξ` and by `σ`, in runs of the same length:

  | kept by | order of the group | largest set found |
  |---|---|---|
  | `ξ` and `σ⁴` | 510 | 766 |
  | `ξ³` and `σ` | 680 | **936** (three runs of three) |
  | `ξ³` and `σ²` | 340 | 936 |
  | `ξ³` alone | 85 | 851 (two runs) |
  | `ξ⁵` and `σ` | 408 | 919 (two runs) |
  | `ξ⁵` and `σ²` | 204 | 868 |
  | `ξ¹⁵` and `σ` | 136 | 834 |
  | `ξ¹⁷` and `σ` | 120 | 870, 871 |
  | `ξ⁵¹` and `σ` | 40 | 826 |
  | `ξ⁸⁵` and `σ` | 24 | 823 |

  So for `k = 8` the largest set known has 936 elements, `3.66 · 2 ^ 8`. One of the sets of 936
  has a short description. Let `C` be the group of the 85 cubes `ξ ^ (3 j)` and
  `u = 1 + 2 ξ¹²⁷ + 4 ξ¹⁸⁶`. The set is

      {0}  ∪  2 (T* \ C)  ∪  5 C  ∪  ⋃ over i = 0..7 of σ ^ i (ξ C u),

  that is 0 and eleven orbits of `C`, where the three orbits with 0 are 0 and nine orbits of
  `C`. It has 171 elements in `2 G`, 4 in each of the 170 classes of the units that are not
  cubes, and 1 in each of the 85 classes of the cubes, and its doubles are different. The sets
  of 919 are 0 and eighteen orbits of the group of the 51 fifth powers (the three orbits with 0
  are fifteen of them). The analogous sets do not exist for smaller `k`: for `k = 6` the sets
  kept by `ξ³` stop at 211, below `11 · 21 + 1 = 232`, and for `k = 4` those kept by the cubes
  stop at 46, below 56. The set of 936 is in `scripts/sidon_orbit_unions_sets.txt` too. The
  largest sets known for `k = 3, …, 8` are then 21, 46, 94, 218, 395 and 936.

  The description of the set of 936 has one parameter, the unit `u = 1 + 2 ξ ^ a + 4 ξ ^ b`. A
  complete test of all `(a, b)` (a digit may also be 0), for the shape
  `{0} ∪ 2 (T* \ C) ∪ 5 C ∪ ⋃ over i < k of σ ^ i (ξ C u)` with `C` the cubes
  (`scripts/sidon_teichmuller_table.py`, `scripts/sidon_cube_orbits_shape.cpp`): for `k = 8`
  exactly four pairs give a Sidon set, `(127, 186)`, `(223, 174)`, `(247, 171)`, `(253, 234)`,
  which are the images of one of them by `σ²` and give the same set; for `k = 6` fifteen pairs do,
  and the set has 190 elements, as many as the three orbits with 0; for `k = 4` and for
  `k = 10` (where the set would have 4434 elements) none does. So this shape is special to
  `k = 8`.

  The search itself goes on for more digits (the program takes `K ≤ 10`; `ξ` and `σ` as above
  in `(ℤ / 8)[x] / (x⁹ + x⁴ + 1)` and `(ℤ / 8)[x] / (x¹⁰ + x³ + 1)`). In `(ℤ / 8) ^ 9` the count
  allows 11585 and the three orbits with 0 give 1534: with `ξ⁷` (order 73) and `σ`, a group of
  order 657, five runs gave 1899, 1971, **2045**, 1899 and 1971; with `ξ⁷` and `σ³` 1826, with
  `ξ⁷` alone 1680, with `ξ⁷³` and `σ` 1716, with `ξ` and `σ³` 1534. In `(ℤ / 8) ^ 10` the count
  allows 32768 and the three orbits with 0 give 3070: one run with `ξ¹¹` (order 93) and `σ`, of
  90 moves only, gave **3814**, and one with `ξ³` and `σ`, stopped early, 3752. The sets of 2045
  and 3814 are in `scripts/sidon_orbit_unions_sets.txt`. The runs are short for these sizes, so
  these are not the ends of the search. Divided by `2 ^ k · k ^ (1/3)`, the largest sets known
  for `k = 6, …, 10` give 1.87, 1.61, 1.83, 1.92 and 1.73: the sizes follow
  `(n log n) ^ (1/3)`, with a larger constant than random sets (1.6 for `k = 3, 4, 5`), and show
  no gain in the exponent.
- **Blocks of a difference family, one per class.** In a Sidon set of `(ℤ / 8) ^ k` the
  elements of one class modulo `2 G` are `r + 2 b` with `b` in a set `B` of `(ℤ / 4) ^ k`, and
  the differences inside the classes must all be different: the sets `B` form a family with
  all differences different (a difference family, relative to the elements of order 2, with
  `λ = 1`). For a set of about `√n` elements it would have `2 ^ k` blocks of about `2 ^ (k/2)`
  elements. No such family was found in the literature for `(ℤ / 4) ^ k` or `(ℤ / 8) ^ k`; one
  with these sizes can be built in the Galois ring `GR(4, 2 m)`: the blocks `u T'`, with `T'`
  the Teichmüller set of the subring `GR(4, m)` (a relative difference set: C. Kaspers,
  A. Pott, on disjoint difference families, Proposition 5.8, pp. 15–16) and `u` over the units
  modulo those of the subring, which gives `2 ^ m (2 ^ m + 1)` blocks of `2 ^ m` elements whose
  differences are the units, each once (checked by computer for `m = 2`: 20 blocks of 4, 240
  differences). Test in `(ℤ / 8) ^ 4`: the candidates are all translates `y + 2 u T'`
  (327680 sets of 4; `scripts/sidon_difference_family_blocks.py`), and the search removes and
  adds whole candidates as it does orbits. It reaches 32 elements, and 33 when any 3 elements
  of a block may be taken, against 46 known and 41 for the free search. The condition between
  different classes, which the family does not see, is what stops it.
- **Three more tests, none better.**
  *Graphs of functions.* A set of `√n` elements in `(ℤ / 8) ^ (2 m)` could be the graph
  `{(x, f(x))}` of a function on `(ℤ / 8) ^ m`. For `m = 1` no function `ℤ / 8 → ℤ / 8` has a
  Sidon graph (complete search): a Sidon set with different first digits has at most 7
  elements, where the maximum in `(ℤ / 8) ^ 2` is 8. For `m = 2` the orbit search restricted to
  sets with different first two digits gives 39 to 41 with no symmetry, as the unrestricted
  one, and 42 at best with a symmetry (a unit of order 3 of `GR(8, 2)` on both halves, with
  or without the Frobenius map), against 46.
  *Lifting from `(ℤ / 4) ^ k`.* Take a Sidon set `T` of `2 ^ k` elements modulo 4 (the
  Teichmüller set) and above each `t` the elements `t + 4 b`, `b` in a set `B_t` of
  `(ℤ / 2) ^ k`. The union is a Sidon set exactly when the sets of sums of two different
  elements of the `B_t` are disjoint, so the `B_t` have 2 elements for at most `2 ^ k - 1`
  values of `t` and the set has at most `2 · 2 ^ k - 1` elements: the two-orbit sets. More
  generally a Sidon set of `(ℤ / 8) ^ k` has at most `2 ^ k - 1` pairs of elements that are
  equal modulo `4 G`.
  *Symmetries of order a power of 2.* The 1536 sets of 8 elements of `(ℤ / 8) ^ 2` that
  contain 0 are one orbit of the affine group, and the group of affine maps that keep one of
  them has order 8 (with orbits of 4, 2, 1 and 1 elements on the set); its differences miss 9
  elements of the group, one of order 2 and a coset of a subgroup `ℤ / 4 × ℤ / 2` made of
  elements of order 8. The orbit search with linear maps `1 + 4 B` or `1 + 2 B` (random `B`,
  one or two maps) in `(ℤ / 8) ^ 3` gives 19 at best, and 21 only with `x → 5 x`: no set of 22.
  For comparison, the differences of the set of 46 in `(ℤ / 8) ^ 4` are all 255 elements of
  `2 G` and 1800 of the 3840 others.
- **Blocks with their own centres, and a remark on repairing.** A set of `N` elements with `E`
  coincidences `a + b = c + d` holds a Sidon set of about `N (N / E) ^ (1 / 3)` elements (keep
  each element with the same probability, then delete one element per coincidence left). Every
  set has at least `N ^ 4 / n - 2 N ^ 2` coincidences (Cauchy–Schwarz on the numbers of ways to
  write each sum), so this passes the cube root only from a set of at most about `√n` elements
  with fewer coincidences than a random one by a power of `n`: the problem again, not an easier
  one. Two shapes of blocks that no single group keeps were tried
  (`scripts/sidon_translated_orbits.cpp`).
  *Translated orbits.* A union of `m` sets `u T* + x` has about `m` elements in each class
  modulo `2 G`, the spread that the count by classes asks for, and `m` near `2 ^ (k / 2)` would
  give `√n`. A complete search: among all the translates of all the orbits of `T*`, 25 fit with
  `T*` for `k = 3` and 76 for `k = 4`; there are 1 and 8 unions of three blocks that contain
  `T*`, as many as without translation, and no union of four. With cosets of the subgroups of
  order 3 or 5 of `T*`, each translated on its own, a random greedy search in `(ℤ / 8) ^ 4`
  gives 34 to 38, the same as with single elements (34 to 37).
  *Two fixed digits and a free one.* Inside `T + 2 A + 4 G`, with `A` a set of 2, 3 or 4
  elements of `T`, the search that removes and refills gives 17 or 18 for `k = 3` and 37 for
  `k = 4`, against 21 and 46.
- **Is there a second equation, as for `(ℤ / 25) ^ m`?** In `(ℤ / 25) ^ m` the Teichmüller set has
  `√n` elements, a sum is written in at most two ways, and the two ways are tied by one more
  equation, `a² + b² + d² + e² = 0` on the residues; a set where the trace of `x²` is a fixed
  nonzero value has no solution of it, so a constant part of the Teichmüller set is a Sidon set
  (`MusicConjectures/Chords/SidonClocksOfTwentyFive.lean`). For `(ℤ / 8) ^ k` two things are
  missing. The Teichmüller set has only `n ^ (1 / 3)` elements, so the starting set must have
  `2 ^ (3 k / 2)` elements chosen in another way; and with residues of characteristic 2 an
  equation with four plus signs is the coincidence `a + b = d + e` itself, so the rule would
  have to count modulo 4 or 8. Tests (`scripts/sidon_sum_slices.py`), for `k` even, on the sets
  `{x + 2 y + 4 g(x, y)}` with `x, y, g` Teichmüller elements and `(x, y)` in a set of
  `2 ^ (3 k / 2)` pairs (the incidences of points and lines of the affine plane over the field
  of `2 ^ (k / 2)` elements, which hold no rectangle; `2 ^ (k / 2)` orbits of the Teichmüller
  units; a Hermitian curve; a product) and `g` a monomial `x ^ i y ^ j`:
  - *Sums written in at most two ways.* None of 1183 sets has this for `k = 4` (at least 3 ways)
    or `k = 6` (at least 4), and their numbers of coincidences are those of a random set of the
    same size (`N ^ 4 / (8 n)`), so the first condition of the argument already fails.
  - *Slices.* For `k = 8` (sets of 4096, about 2 million coincidences) the slices where the
    trace of `β F` is a fixed value modulo 8 or 4, with `F` the element, its square or cube, or
    `x²`, `x³`, `x⁵`, `x y`, `y²`, `y³`, have at least 0.56 times the coincidences of a random
    subset of the same size (linear ones 4 to 8 times more, quadratic ones about twice more),
    where a rule that works would leave none.
  - *Why unions of orbits stop at a few.* For elements with Witt coordinates `(x, λ x², 0)` a
    coincidence between four orbits `λ₁, …, λ₄` gives, besides `x₁ + x₂ = x₃ + x₄`, the conic
    `(λ₁ + λ₄) x₁² + (λ₂ + λ₄) x₂² + (λ₃ + λ₄ + 1) x₃² + x₁ x₂ + x₁ x₃ + x₂ x₃ = 0` (checked on
    4515 coincidences for `k = 4`), then one equation of degree 4. A conic over a finite field
    always has points, and it is degenerate only when `λ₁ + λ₂ + λ₃ + λ₄ = 0`, so nothing forbids
    a common point: each choice of four orbits has a coincidence with a probability that does
    not go to 0.

  No source checked writes the addition of three-digit Witt vectors for such sets; the nearest
  is the hand computation of the third digits of `1 + ξ ^ a + ξ ^ b` by Ilyas and Yamada (proof of
  Theorem 4, p. 10). On the other side, no bound below `√n` is known for these groups: the count
  of differences, the count by classes above and the programs with two and three points all allow
  `√n`, and the arguments that exclude exact sizes need exact values of character sums.
- **Sets written with formulas: curves, maps from a cube, tori.** Forey, Fresán and Kowalski show
  that a curve, less the support of a modulus, is a Sidon set (or a symmetric one) in its
  generalized Jacobian as soon as that group has dimension at least 2 (Theorem 1, p. 1), of size
  about the order of the group to the power 1 over the dimension (p. 4); the classical sets of
  size `√n` are the cases of dimension 2 (p. 5 for the line with a modulus of degree 3, where
  characteristic 2 gives the Witt vectors of length 2, that is `(ℤ / 4) ^ k`). With `F` the field
  of `q = 2 ^ k` elements, `(ℤ / 8) ^ k` is the group `W₃(F)` of Witt vectors of length 3, of
  dimension 3, with coordinates `(x, y, z)` standing for `[x] + 2 [√y] + 4 [z ^ (1 / 4)]` (`[·]`
  the Teichmüller lift) and the sum
  `(x₁ + x₂, y₁ + y₂ + x₁ x₂, z₁ + z₂ + y₁ y₂ + x₁ x₂ (y₁ + y₂) + x₁ x₂ (x₁² + x₂²))`. In this
  reading the Teichmüller set `(x, 0, 0)` is the curve, and `n ^ (1 / 3)` is what a curve gives
  in dimension 3; a set of `√n` elements needs "dimension one and a half": for `k = 2 f`, three
  parameters in the field `F₀` of `2 ^ f` elements. Tests (`scripts/sidon_formula_families.py`):
  - *Maps of degree 3 from a cube.* A map from `(ℤ / 2) ^ a` to a group of exponent 8 that is a
    polynomial in the sense of Tao and Ziegler takes, up to a translation, values of order 8 only
    from degree 3 on (Lemma 1.7 (vi), p. 3). Such a map of degree at most 3 into `(ℤ / 8) ^ k` is,
    up to a constant, `∑ aᵢ xᵢ + 2 ∑ bᵢⱼ xᵢ xⱼ + 4 ∑ cᵢⱼₗ xᵢ xⱼ xₗ` on the points with coordinates
    0 and 1 (our own computation of the general form); the
    Teichmüller set is one, with `a = k`. Modulo 2 it is linear, so its image, when it has
    `2 ^ a` elements and meets every class, has `2 ^ (a - k)` elements in each class modulo 2: it
    is a union of `2 ^ (a - k)` blocks with one element per class, and `√n` asks for
    `2 ^ (k / 2)` blocks. For a map of degree 2 the second difference is a map `B(u, v)`, additive
    in each variable, and a Sidon image needs `B(u, v) ≠ 0` for `u ≠ v` nonzero. As
    `2 B(u, v) = B(2 u, v) = 0`, the values of `B` are elements of order 2, a group
    `(ℤ / 2) ^ k`, and `v ↦ B(u, v)` has its kernel inside `{0, u}`: so `a ≤ k + 1` and the image
    has at most `2 ^ (k + 1)` elements. For the blocks
    `(x, λ x ^ (2 ^ e), μ x ^ (2 ^ m + 2 ^ n))` (mode `blocks`; the orbits of the Teichmüller
    units with 0 are `e = 1`, `m = n = 1`): 52 of them are Sidon sets together with the
    Teichmüller set for `k = 3`, 108 for `k = 4`, 586 for `k = 5`; no union of the Teichmüller set
    with two of them is a Sidon set for `k = 3, 4`; for `k = 5` there are 15, all made of orbits
    (the sets of 94 elements above), and none with three.
  - *Four blocks given by formulas.* A coincidence between four different blocks, each a curve
    `x ↦ (x, α(x), β(x))`, is a system of three equations in four unknowns of `F`: a curve, with
    about `q` solutions expected unless it has none for a reason of its own. For orbits the
    equations are homogeneous and the system has finitely many solutions up to scaling, which is
    why three orbits can live together and each further one adds conditions that fail with a
    probability bounded below.
  - *Classes on a set with distinct sums.* Let `A` be a set of elements of `F` whose sums of two
    are distinct, and take the elements `(x, y, f_x(y))` with `x` in `A` and `y` in a set `Y`.
    The first coordinate of a sum then gives the two classes, and for `f_x(y) = h(y) + L(g(x), y)`
    with `h` quadratic and `L` additive in each variable, a coincidence between two pairs with two
    different classes on each side is a zero `M(σ, δ) = L(γ, δ)` with `δ ≠ 0`, where
    `M(σ, δ) = σ δ + B(σ, δ)`, `B` the polar form of `h`, and `γ = g(x₁) + g(x₂)`; inside one
    class it is a zero `M(σ, δ) = 0` with `σ ≠ 0`. When `Y` is a subspace `V` and the values of
    `g` are a subspace `C`, the set has none of these coincidences exactly when the map
    `(V ⊕ C) × V → F`, `((σ, γ), δ) ↦ M(σ, δ) + L(γ, δ)`, has no zero divisor, which forces
    `dim V + dim C ≤ k`: at most `2 ^ k` elements again. (Our own argument. Mode `reduction`
    builds the case `h = 0`, `L(γ, δ) = γ δ²`, `V = F₀`, `C = θ F₀` for `k = 4, 6, 8` and finds no
    coincidence with two classes on both sides; the 1, 6 and 44 that it finds are between a pair
    in one class and a pair in another, which the argument does not treat.) Without subspaces, a count of the differences
    inside the classes allows at most `2 ^ (5 k / 4)` elements on `2 ^ (k / 2)` classes, and sets
    in general position give `2 ^ k`.
  - *Three parameters.* For `k = 2 f` the sets `{(x, y(x, w), z(x, w)) : x ∈ F, w ∈ F₀}` have
    `2 ^ (3 k / 2)` elements. With `y` and `z` sums of three and four monomials `c xⁱ wʲ` and a
    search on the coefficients and exponents that lowers the number of coincidences (mode
    `families`), the fewest found are 413 for `k = 4` and 32 117 for `k = 6`, where a random set
    of the same size has about 512 and 32 768: no family of this shape leaves the level of a
    random set.
  - *Groups of points over a fixed field.* `(ℤ / 8) ^ k` is also the group of the points of the
    torus of dimension `k` over the field of 9 elements, and `(ℤ / 8) ^ (2 g)` that of the points
    over the field of 49 elements of the `g`-th power of a supersingular elliptic curve with 64
    points. The classical set `{(x, 1 - x)}` (7 elements for `k = 2`) is a line in the first.
    There the field cannot grow, only the dimension: for `m` parameters the products
    `ℓᵢ(t) ℓᵢ(u)` of `k` linear forms determine the pair `{t, u}` by linear algebra only when the
    squares of the forms span the quadratic forms, `k ≥ (m + 1)(m + 2) / 2 - 1`, which gives
    `9 ^ m` elements in a group of about `8 ^ (m² / 2)`; with about `2 m` forms the equations are
    as many as the unknowns and nothing makes their solutions fewer than for a random set.
    Eberhard and Manners list the genus 2 case (their Construction G, p. 14), of size about
    `√n / 2`, and conjecture that a Sidon set of size `(1 - o(1)) √n` comes from a projective
    plane on which the group acts (Conjecture 5.1, p. 10); an abelian relative difference set
    with parameters `(q, q, q, 1)`, `q` even, exists only in a power of `ℤ / 4` (Zhou,
    Theorem 1.1, p. 2).
  - *Sum and product in a ring.* The sets `{(u, u)}` in `K* × K`, for a field `K` (the fourth of
    the classical constructions listed by Eberhard and Manners, pp. 2–3), are Sidon sets because
    a sum gives `u + v` and `u v`. For a ring `K` whose additive group is a power of
    `ℤ / 8` a second way to write a sum is a zero `(t - u)(t - v) = 0`, and every such ring has
    at least as many pairs `(a, b)` with `a b = 0` as it has elements (each `a` in the radical is
    killed by at least as many elements as the residue ring has), so for a set that fills a
    constant part of the units one expects at least the number of coincidences of a random set.

  - *Codes over* `ℤ / 8`*.* A Sidon set of `(ℤ / 8) ^ k` is the set of columns of a check matrix
    of a linear code over `ℤ / 8` with no word `(+1, +1, -1, -1)`; a code of minimum Lee distance
    at least 5 is a special case, and a lattice packing of Lee spheres of radius 2 (Leung and
    Zhou, p. 4), with `N ≤ 8 ^ (k / 2) / √2`. The longest linear code of this kind in the sources
    checked is the one of the Teichmüller set (Ilyas and Yamada, Theorem 4, p. 9); Calderbank
    and Sloane call the growth of the minimum Lee distance of the lifted BCH codes one of the
    main unsolved questions (§4, p. 9). Codes that are not linear reach about `8 ^ (k / 2) / 3`
    (the construction of Orlitsky, binary BCH codes read through the Gray code, as described by
    Roth and Siegel, pp. 2 and 9 of the authors' version), so the count is of the right order for
    codes without a check matrix; and no lattice tiles by these spheres in dimension 3 or more
    (Leung and Zhou, Theorem 1.1, p. 3). Nothing found on linear codes of length a constant
    times `8 ^ (k / 2)`, in either direction.
    A binary Sidon set can be carried to `(ℤ / 8) ^ k` digit by digit, through a set `I` of
    `ℤ / 8` and an injective map `φ` from `I` to a power of `ℤ / 2` such that `x + y = z + w`
    implies `φ(x) + φ(y) = φ(z) + φ(w)`: the image of a Sidon set of `(ℤ / 2) ^ (2 k)` under the
    inverse of `φ` on each digit is then a Sidon set. The largest such `I` have 4 elements, for
    example `{0, 1, 3, 4}` with `φ` onto `(ℤ / 2) ²` (mode `digits`; two elements of the same
    parity and a midpoint cannot all be in `I`), so two bits per digit out of three: `2 ^ k`
    elements once more. No map loses nothing, because in `(ℤ / 2) ^ j` a coincidence
    `a + b = c + d` also gives `a + c = b + d`, and in `ℤ / 8` it does not.

  The common point: each construction that reaches `√n` elsewhere uses, at the last step, that a
  product is zero only when a factor is (a field, or a map additive in each variable without
  zero divisors). On `(ℤ / 8) ^ k` every ring has `2 · 4 = 0`, and a map without zero divisors
  into `(ℤ / 2) ^ k` has a first variable of dimension at most `k`, which is `n ^ (1 / 3)`. The
  one way out named by these tests is a family whose systems of coincidences have solutions
  over a larger field only, as for the power functions `x ^ (2 ^ i + 1)` in `(ℤ / 2) ^ (2 k)`,
  where the extra solutions exist only when `i` and `k` have a common factor; no such family
  was found for `W₃`.
- **The same search in `(ℤ / 2) ^ 4 × (ℤ / 3) ^ 4`.** In this group of 1296 elements, written
  `(ℤ / 6) ^ 4`, a Sidon set has at most 36 elements and 28 are known
  (`green31-mixing-testbed.md`). The search among unions of orbits
  (`scripts/sidon_orbit_unions_mixed.cpp`) finds 28 again, with the cyclic shift of the four
  digits, and nothing larger: 26 with no symmetry, 26 with an element of order 5 acting on both
  parts (the units of the fields of 16 and 81 elements), 24 with order 3 on the part of order
  16, 21 or less with orders 15 and 25, and 6 as soon as `x → -x` on the part of order 81 is in
  the group (then `x + (-x) = 0` for every `x`). The set of 28:
  `5022 0225 2502 4415 2222 4154 2250 1544 5441 3335 3353 1112 1121 1211 2111 5333 3533 1150 0115
  5011 1501 3333 2110 0211 1021 1102 3030 0303`.
- **The same search in `(ℤ / 4) ^ k × (ℤ / 2) ^ k`.** There the counting bound is
  `N (N - 1) ≤ n + 4 ^ k - 2`: 9, 24 and 66 for `k = 2, 3, 4`, and the two-orbit set has 7, 15
  and 31 elements. For `k = 2` the maximum is exactly 8 (complete search). A random search
  (`scripts/sidon_babai_sos_mixed.cpp`) finds 20 for `k = 3` and 42 for `k = 4`, so the two-orbit
  set is not the largest, as in `(ℤ / 8) ^ k`. But the sets found show no structure, and for
  `k = 3` no union of orbits of the units of the field, acting by
  `t · (c₀, c₁, x) = (t c₀, t² c₁, t ^ w x)` for any `w`, has more than 15 elements
  (`scripts/sidon_mixed_orbits.py`): the three-orbit sets of `(ℤ / 8) ^ k` have no counterpart of
  this kind there.
- **Exact search.** A search of all sets that contain 0 and a given element of order 8 (every
  set of more than 8 elements can be moved to one) did not finish for the sizes 19 to 23 in
  `(ℤ / 8) ^ 3` (90 seconds and 30 to 100 million nodes each).
  An estimate of the whole search by random descents (Knuth's method) gives about `3 · 10 ^ 16`
  nodes for 23 and more than `3 · 10 ^ 17` for 22: out of reach in this form. The class sizes
  decide both sizes (the next two points): 23 by a proof, 22 by a search a million times smaller.
- **A set of 22 has no symmetry of order 3 or 7.** A complete search among the sets that are
  kept by an automorphism of order 7, or by one of order 3, finds 21 and no more
  (`scripts/sidon_babai_sos_symmetric.cpp`: 899 and 6.5 million nodes; the unions of orbits of
  multiplication by the Teichmüller unit, and of the Frobenius automorphism, of the Galois
  ring). This covers every map `x ↦ A x + b` of order 3 or 7, since the group of these maps has
  `512 · 168 · 2 ^ 18` elements, so its subgroups of order 3 are conjugate, and so are those of
  order 7. The set `T* ∪ 5 T* ∪ 6 T*` of 21 elements has both symmetries (and `x ↦ 5 x`). So a
  set of 22 elements, if there is one, is kept only by a group of maps whose order is a
  power of 2. The same search for two maps of order 2 (`x ↦ 5 x`, `x ↦ 3 x`) did not finish in
  9 minutes (19 and 15 elements reached); `x ↦ -x` keeps at most 2 elements.
- **Class sizes exclude 23 for `k = 3`.** (Our argument. In Lean:
  `MusicConjectures/Chords/SidonClassProfile.lean`,
  `Finset.IsBabaiSosSidon.card_le_twenty_two`, which counts by the seven halves of the group
  that contain `2 G` instead of by the eight classes: each half holds 9 or 14 of the 23
  elements, and no eight class sizes fit all seven. The argument by classes follows; it is on
  paper, and the enumeration agrees.) Let `m_x` be the number of elements of `S` in the class
  `x` of `G / 2 G = (ℤ / 2) ^ k`.
  The ordered pairs of `S` whose difference is in the class `c` number `Σ_x m_x m_(x + c)`. For
  `c ≠ 0` the `4 ^ k` elements of the class have order 8 and each is a difference once at most:
  `Σ_x m_x m_(x + c) ≤ 4 ^ k`; for `c = 0`, `Σ_x m_x (m_x - 1) ≤ 4 ^ k + 2 ^ k - 2`
  (`SidonClassCount.lean`). Their sum is the counting bound. For `k = 3` and `N = 23` the left
  sides add to `23 · 22 = 506` and the right sides to 518: write `e_c ≥ 0` for what is missing in
  the class `c`, so `Σ_c e_c = 12`. For `λ ≠ 0` in `(ℤ / 2) ^ 3` put
  `f(λ) = Σ_x (-1) ^ (λ · x) m_x`, an odd integer since `N` is odd. Then
  `f(λ) ^ 2 = Σ_c (-1) ^ (λ · c) Σ_x m_x m_(x + c) = 29 - Σ_c (-1) ^ (λ · c) e_c`, a number
  between 17 and 41, so `f(λ) = ± 5` for each of the seven `λ`. Hence
  `8 m_x = 23 + 5 t_x` with `t_x` a sum of seven signs: `t_x` is 5 or -3 and `m_x` is 6 or 1,
  so three classes have 6 elements and five have 1, and `Σ_x m_x ^ 2 = 113`. But
  `8 Σ_x m_x ^ 2 = 23 ^ 2 + 7 · 25` gives 88. So `(ℤ / 8) ^ 3` has no Sidon set of 23 elements in
  the sense of Babai and Sós. The enumeration of all lists of eight
  class sizes agrees: none for 23, 18,188 for 22 (37 up to order, from `8, 2, 2, 2, 2, 2, 2, 2`
  to `3, 3, 3, 3, 3, 3, 2, 2`), and for `k = 2` none for 9 (`scripts/sidon_class_profiles.py
  classes`).
- **A complete search by class sizes finds no set of 22 for `k = 3`: the maximum is 21.**
  (Computed, by two programs written apart; not in Lean.) A set of 22 elements has one of the 18,188
  lists of class sizes above. An affine map of `G / 2 G = (ℤ / 2) ^ 3` lifts to an affine map of
  `G`, which carries Sidon sets to Sidon sets and moves the classes accordingly, so one list in
  each orbit of lists is enough: 46 orbits (`scripts/sidon_cube_class_cases.py orbits`). Four
  classes hold at most 18 elements (`Σ_x m_x (m_x - 1) ≤ 70`), so the classes that are not empty
  do not lie in a plane, and each orbit has a list in which the classes of 0, `e₁`, `e₂`, `e₃` are
  not empty. For such a list take `s₀, …, s₃` in these four classes: the matrix `M` with columns
  `sᵢ - s₀` is the identity modulo 2, and `x ↦ M⁻¹ (x - s₀)` keeps every class and sends the
  four elements to 0, `e₁`, `e₂`, `e₃`. So it is enough to go through the sets with the given
  list that contain 0, `e₁`, `e₂`, `e₃`. `scripts/sidon_cube_class_search.cpp` does it: a node
  is a partial set with the exact set of elements that can still join it, it branches on the
  next element of one class in increasing order, and it stops when a class has fewer free
  elements than it still needs. The class is the one with the fewest free elements that can
  come next, or the fewest free elements per element still needed (which gives trees 2 to 20
  times smaller for the lists in the middle); the size of each tree was estimated beforehand by
  random descents (Knuth 1975) to choose the list of the orbit and the rule.
  The 46 cases take `1.63 · 10 ^ 11` nodes in all, from `4 · 10 ^ 5` for the orbit of
  `8, 2, 2, 2, 2, 2, 2, 2` to `5.5 · 10 ^ 10` and `6.5 · 10 ^ 10` for the two flattest,
  `3, 3, 3, 3, 3, 3, 3, 1` and `3, 3, 3, 3, 3, 3, 2, 2`, and no case holds a set of 22
  (`scripts/sidon_cube_class_search_22.tsv`: the list searched, the rule, the branches and the
  nodes of each case; `sidon_cube_class_cases.py check` verifies that every orbit has its case
  and `run` runs them again). With the three-orbit set of 21 elements, the maximum for
  `(ℤ / 8) ^ 3` is 21, two below the counting bound. Controls of the program, none of which
  shares code with it:
  - the number of sets it finds equals a count straight from the definition
    (`scripts/sidon_cube_class_count.py`) for five small lists, with both rules: 3,328 for
    `2, 1, 1, 0, 2, 0, 0, 0`; 167,664 for `2, 2, 1, 0, 1, 1, 0, 0` and for
    `1, 2, 2, 1, 1, 0, 0, 0`; 1,608 for `3, 1, 1, 0, 1, 0, 0, 0`; 170,332 for
    `2, 2, 2, 0, 1, 0, 0, 0`;
  - asked for 21 elements, it finds every normal form of the three-orbit set: that set has class
    sizes `7, 2, 2, 2, 2, 2, 2, 2` in some order, and its 1,152 images that contain 0, `e₁`,
    `e₂`, `e₃`, listed from its frames by `scripts/sidon_cube_normal_forms.py`, are over 8 lists;
    the search finds these 1,152 sets and no other. So the sets of 21 elements with these class
    sizes are all images of the three-orbit set under affine maps of `G`. (The other class
    sizes for 21 elements are searched below.)

  A second complete search, by a program written apart from the first, from the mathematical
  description only (`scripts/sidon_cube_class_search2.cpp`), finds no set of 22 either: the 46
  orbits in `9.9 · 10 ^ 10` nodes (`scripts/sidon_cube_class_search2_22.tsv`, which
  `sidon_cube_class_cases.py check` accepts too). It keeps a set as one 64-bit word per class and
  the forbidden elements as `P + P - P`, updated by translations of whole sets, and it chose its
  own list in each orbit and its own rule among five. It passes the same two kinds of control
  against a count of its own from the definition: six small lists, four of them among those
  above, and the sets of 21 elements, 64 for `2, 2, 2, 2, 2, 7, 2, 2` and 224 for
  `7, 2, 2, 2, 2, 2, 2, 2`, as the first program finds. The two programs rest on the same
  reductions (the lists of class sizes, their orbits, the normal form), which are proved above.
  What is missing for more than "computed" is a proof: the Lean proof stops at `#S ≤ 22`.
- **The set of 21 elements is the only one, up to affine maps.** (Computed with the second
  program, once.) The same search for 21 elements, over the 86,032 lists of class sizes in 142
  orbits, takes `2.1 · 10 ^ 11` nodes (`scripts/sidon_cube_class_search2_21.tsv`, the cases as
  arranged in `scripts/sidon_cube_class_search2_plan_21.txt`). It finds sets for one orbit only,
  that of `7, 2, 2, 2, 2, 2, 2, 2`: 64 sets for its list, each of them Sidon by the definition
  and all of them images of one another under affine maps of the group. By the control above
  these are images of the three-orbit set. So every Sidon set of 21 elements of `(ℤ / 8) ^ 3` is
  the image of `T* ∪ 5 T* ∪ 6 T*` under an affine map of the group.
- **Small groups: a gap to the counting bound is the rule, and says nothing here.** The largest
  Sidon sets of the abelian 2-groups of order 64, 128 and 256, against the counting bound
  `N (N - 1) ≤ |G| - 1 + t`, with `t` the number of elements of order 2
  (`scripts/sidon_two_group_max.cpp`, table and sets in `scripts/sidon_two_group_max_results.txt`;
  computed, by complete searches over the lists of class sizes of a quotient; the program
  agrees with a plain enumeration on the 12 groups of order 16 and 32, and each set listed is
  Sidon by the definition). Types are written by their cyclic factors. A second program,
  written apart from the first (`scripts/sidon_two_group_max2.cpp`), gives the same values for
  all the groups of order 64 and 128 and for 11 of those of order 256, among them all those of
  exponent at most 8; it did not finish `32·2³`, `16·4·2·2` and `16·2⁴`, whose values below
  rest on the first program alone, nor the eight groups that the first did not settle.
  - Order 64 (all 11 types): the seven of rank at most 3 reach the bound 8; `8·2·2·2` and
    `4·4·2·2` have 8 of 9, `4·2⁴` 8 of 10, `2⁶` 9 of 11.
  - Order 128 (all 15 types): `64·2` and `16·8` reach 11; the cyclic group and `32·4` have 10
    of 11; `32·2·2`, `16·4·2`, `8·8·2`, `8·4·4`, `16·2³`, `8·4·2·2`, `4·4·4·2` have 11 of 12;
    `8·2⁴` and `4·4·2³` 11 of 13; `4·2⁵` 12 of 14; `2⁷` 12 of 16.
  - Order 256 (14 of 22 types settled, among them all those of exponent at most 8):
    `(ℤ / 4) ^ 4` reaches 16, with one element in each class modulo `2 G`, so that every element
    of order 4 is a difference exactly once; `16·4·4`, `8·8·4`, `32·2³`, `16·4·2·2`, `8·8·2·2`,
    `8·4·4·2` have 14 of 16; `16·2⁴` 15 of 17; `8·4·2³` and `4·4·4·2·2` 14 of 17; `8·2⁵` and
    `4·4·2⁴` 16 of 18; `4·2⁶` 16 of 20; `2⁸` 18 of 23. Not settled: 14 or 15 for `32·8`,
    `16·16`, `32·4·2`, `16·8·2`; 14 to 16 for the cyclic group, `128·2`, `64·4`, `64·2·2`.

  In every settled case the maximum is between `0.87 √n` and `1.13 √n`. The gap is largest
  where the elements of order 2 are most numerous, and it is there in cyclic groups too (10 of
  11 for 128 elements), which have Sidon sets of about `√n` elements (point (1) of "What a proof
  of an upper bound" below). So the two elements missing in `(ℤ / 8) ^ 3` are no sign of an
  upper bound below `c √n`.
- **In `(ℤ / 8) ^ 4`, no set of more than 46 elements has a symmetry of order 5 or 7.**
  (Computed, one program: `scripts/sidon_invariant_orbit_search.cpp`.) Let an affine map of odd
  prime order `p` keep a Sidon set of `G = (ℤ / 8) ^ 4`. It has a fixed point, since `4096` is 1
  modulo 3, 5 and 7, so after a translation it is linear; and the linear maps of odd order of
  `G` are, up to conjugacy, those of `(ℤ / 2) ^ 4` (the maps that are the identity modulo 2 form
  a 2-group), where the subgroups of order 3, 5 and 7 form four classes. So the map is, in
  suitable coordinates, one of four: the multiplication by a unit of order 5 of the Galois ring
  of `8 ^ 4` elements; by a unit of order 3 of that ring (no fixed point but 0); by a unit of
  order 7 of the Galois ring of `8 ^ 3` elements on three digits, the fourth digit fixed; a map
  of order 3 on two digits, the two others fixed. The sets kept by the map are the unions of
  its orbits, and a complete search over these unions, with exact forbidden elements, gives:
  - order 15 (the Teichmüller units): the largest sets have 46 elements; there are 512, all
    images of one another under the units and the automorphisms of the ring;
  - order 5: the largest sets have 46 elements (`3.0 · 10 ^ 9` nodes; the sets of 46 were not
    counted);
  - order 7: the largest sets have 44 elements; there are 24,576, in 4 classes under the maps
    that commute with the symmetry (the search without the reduction by these maps,
    `1.8 · 10 ^ 8` nodes, gives 44 too);
  - order 3: not finished. With a fixed plane, the estimate by random descents is about
    `2 · 10 ^ 10` nodes to exclude more than 46 (largest set found: 41); without fixed point,
    about `10 ^ 15`, out of reach of this program (largest set found: 46, the one of order 15).

  Controls: in `(ℤ / 8) ^ 2` with a map of order 3 the search agrees, size by size, with the
  enumeration of all `2 ^ 22` unions of orbits from the definition (largest 7); in
  `(ℤ / 8) ^ 3` with the units of order 7 it gives 21; each set reported is Sidon by the
  definition. So a Sidon set of more than 46 elements of `(ℤ / 8) ^ 4`, if there is one, has no
  affine symmetry of order 5 or 7: the search by unions of orbits, the only one that reached
  46, cannot pass it with these symmetries.
- **The same count does not decide 22, and gives nothing for larger `k`.** One digit finer, with
  the classes modulo `4 G` (at most `2 ^ k` ordered pairs for each class but 0, at most
  `2 (2 ^ k - 1)` inside the classes), lists of class sizes exist for 22 elements (`finer 3 22`).
  For `k = 5` a list of class sizes modulo 2 exists at the counting bound 181 (`find 5 181`):
  the exclusion of 23 uses that only 12 differences may be missing. In general, for a set of
  `c √n` elements and any subgroup `H`, the pairs counted in a class of `G / H` are on average
  `c ^ 2` times what the class allows, whatever the size of `H`: for `c < 1` fixed these counts
  have room at every scale, and passing to a subgroup or to a quotient does not help.
- **In the literature.** Babai and Sós write that they know no class of groups where fewer than
  about `√n` elements are forced (Remark 3.3, p. 105). The bound 23 for `(ℤ / 8) ^ 3` is the
  count of differences (Bajnok, Proposition C.7, p. 152, for the strict notion), and which
  powers of a cyclic group reach that count is asked there as an open problem (Problem C.22,
  p. 155). The bounds found with a constant below that count sort the elements by the classes
  of a subgroup, as above, in groups that are not abelian (Byrne and Tait, Propositions 5 and 6,
  pp. 16 and 18). The nearest count found in print is that of Haanpää and Östergård
  (Theorem 2, pp. 146–147): ordered pairs by their difference, the elements of order 2 apart,
  one difference at a time and not class by class, for sets in which only the sums of two
  different elements must be distinct (with that notion every abelian group of order 64 has a
  set of 9 elements and none of 10, Tables 1 and 2, pp. 151–152, against 8 here and 7 for the strict notion
  in `(ℤ / 8) ^ 2`). The exclusion of 23 by the class sizes was not found in the sources
  checked.
- **What a proof of an upper bound below `c √n` would have to use** (our reading). (1) The three
  digits: the cyclic group of order `8 ^ k`, `(ℤ / 4) ^ (3 k / 2)` and `(ℤ / 2) ^ (3 k)` (`k`
  even) have the same order and Sidon sets of about `√n` elements, so an argument that does not
  tell `(ℤ / 8) ^ k` from them fails. (2) More than pairs: every count of differences, with or
  without characters, is satisfied by the numbers that a set of `0.01 √n` elements would give
  (above, and the two-point and three-point programmes of `green31-exotic-directions.md`). (3) A
  way to pass from a thin set to a full one: none was found. A product of two Sidon sets is not
  a Sidon set (`(a, b) + (a', b') = (a, b') + (a', b)`), so a set of small density in one group
  gives nothing in a power of it; and a Sidon set may be spread evenly over the classes of
  every subgroup, so a set that is not spread gives no gain either.
- **Other ways to a contradiction, tried and left.** (a) *Parity.* Where the sums of two
  elements with a given sum of classes must fill a whole class of `4 G`, the sum of all of them
  is the sum of all elements of `(ℤ / 2) ^ k`, which is 0: a condition without unknowns, of the
  kind that forbids planar functions on groups of even order. It needs a class that is full, so
  again a set next to the counting bound. For sets that are the image of `(ℤ / 2) ^ a` under a
  map of degree at most 3 the coincidences are the solutions of `k` equations of degree 2 and `k`
  of degree 3 in `4 a` unknowns; the divisibility of the number of solutions that follows
  (Chevalley–Warning) is met by the `2 ^ (2 a)` solutions that are no coincidence. (b) *Digit by
  digit.* Counting what the sum of two elements tells about them, one digit at a time, gives
  the counting bound with equality allowed at each digit. (c) *The step from two digits to
  three as a condition on the third digit.* For a set known modulo 4, the third digits
  `z_a ∈ (ℤ / 2) ^ k` must make `z_a + z_b + z_c + z_d` differ from a carry for each coincidence
  `a + b = c + d` modulo 4: conditions "not equal to", which a relation among them cannot
  contradict when `k ≥ 2`, unless a whole class is filled as in (a). (d) *Sets given by one map of
  degree 3 on a cube.* A search on the coefficients (`scripts/sidon_cube_degree3.cpp`) finds a
  Sidon set for `a = k + 1 = 4` (16 elements, checked by a separate program) and stops at 1
  coincidence for `a = k + 1 = 5`, 12 for
  `a = k + 1 = 6`; for `a = k + 2` it stays at 361 (`k = 4`) and 797 (`k = 5`), where a random
  set of that size has about 500 and 1000. The Teichmüller set with one translated copy `(1 + 2 c) T + g` of
  it, an image of this kind with `a = k + 1`, is a Sidon set for no `c` and `g` when `k = 3, 4`
  (`scripts/sidon_two_blocks.py`). The search is too weak to conclude: the question
  whether such an image has at most `2 ^ (k + 1)` elements stays open, and would be a proof of
  the obstacle for sets given by formulas.
- **Reading.** In the three cases where the maximum is known, it is at or near the counting
  bound (3 of 3, 8 of 8, 21 of 23, the last by the search above), and a gap of that size is
  common among the 2-groups of order up to 256 (the table above), so the small cases give no sign
  of an upper bound below `c √n`; and no argument beyond counting was found. Since the question allows
  `c = 0.01`, such an argument would have to hold far from the sets of full size, where the
  known obstructions (the relative difference sets of `green31-sidon-open-region.md`) say
  nothing.

Programs: `scripts/sidon_babai_sos_search.cpp` (all subsets, either notion),
`scripts/sidon_babai_sos_exact.cpp`, `scripts/sidon_babai_sos_symmetric.cpp`,
`scripts/sidon_babai_sos_orbits.py`,
`scripts/sidon_babai_sos_orbit_triples.cpp` (the complete list of unions of three and four orbits),
`scripts/sidon_babai_sos_mixed.cpp`, `scripts/sidon_mixed_orbits.py`,
`scripts/sidon_babai_sos_restart.cpp`,
`scripts/sidon_swap_search.cpp`, `scripts/sidon_sat.py`, `scripts/sidon_smooth_search.py`,
`scripts/sidon_partial_symmetry.cpp`, `scripts/sidon_slice_pattern.cpp`, `scripts/sidon_orbit_unions.cpp`,
`scripts/sidon_check_words.py`,
`scripts/sidon_teichmuller_table.py`, `scripts/sidon_cube_orbits_shape.cpp`,
`scripts/sidon_difference_family_blocks.py`, `scripts/sidon_translated_orbits.cpp`, `scripts/sidon_sum_slices.py`, `scripts/sidon_formula_families.py`,
`scripts/sidon_class_profiles.py`, `scripts/sidon_cube_degree3.cpp`, `scripts/sidon_two_blocks.py`,
`scripts/sidon_two_group_max.cpp` and `scripts/sidon_two_group_max2.cpp` (the table of the 2-groups
of order up to 256), `scripts/sidon_invariant_orbit_search.cpp` (the sets kept by a map of odd order),
`scripts/sidon_three_orbits_twist.py` (the twists `γ` of the second family) and
`scripts/sidon_three_orbits_zero.py` (the pairs `(α, b)` of the family with 0).

## Where this stands

For `(ℤ / 8) ^ k`, the case that resists, with `q = 2 ^ k` and `n = 8 ^ k`.

- **Proved in Lean.** The count class by class and its consequence, at most `3 q - 2` elements
  for a set with a full class modulo `2 G`; the count of the pairs between classes,
  `∑_x m_x m_(x+c) ≤ 4 ^ k` for `c ≠ 0`, and the counting bound `N (N - 1) ≤ |G| - 1 + t` for
  every finite commutative group; both counts, inside the classes and between them, for the
  cosets of any subgroup of any finite commutative group, stated with a homomorphism
  (`MusicConjectures/Chords/SidonClassCount.lean`); at
  most 22 elements in `(ℤ / 8) ^ 3` (`MusicConjectures/Chords/SidonClassProfile.lean`).
- **Computed.** The largest Sidon set of `(ℤ / 8) ^ 3` has 21 elements (two programs written
  apart) and is the only one up to affine maps (one program). The largest Sidon sets of the
  abelian 2-groups of order 64 and 128, and of 14 of the 22 of order 256 (two programs for 37
  of these groups). In `(ℤ / 8) ^ 4`, no set of more than 46 elements among those kept by a map
  of order 5, 7 or 15.
- **Open, from the cheapest.**
  1. The eight groups of order 256 that are not settled, and a second program for `32·2³`,
     `16·4·2·2`, `16·2⁴` and for the uniqueness of the set of 21.
  2. In the groups `8·8·2`, `16·4·2` and `32·2·2` of order 128 the largest set has 11 elements
     and the counting bound allows 12. Whether the counts inside and between the cosets of
     their subgroups exclude 12 was not tested. A program that lists the ways of sharing 12
     elements among the cosets of each subgroup that all the counts allow would say; an
     exclusion found this way can be written in Lean, as was done for 23 elements in
     `(ℤ / 8) ^ 3`.
  3. In `(ℤ / 8) ^ 4`, the sets kept by a map of order 3: with a fixed plane the search is about
     `2 · 10 ^ 10` nodes, once the program holds its list of cases in less memory; without
     fixed point it is about `10 ^ 15` nodes and needs another method.
  4. A proof that 22 elements are impossible in `(ℤ / 8) ^ 3`: the search is `10 ^ 11` nodes and
     gives no argument. The sets of 21 elements all have the class sizes 7, 2, 2, 2, 2, 2, 2, 2;
     an argument could start from the class sizes that the counts leave for 22 elements (46
     lists up to affine maps) and from the counts for the cosets of `4 G`, which the search
     did not use.
  5. Whether `(ℤ / 8) ^ 4` has a Sidon set of 47 to 64 elements. No exact method used here
     reaches these sizes. By the count class by class a set of 64 elements has
     `∑ m_x ^ 2 ≤ 334`, against 256 for 4 elements in every class, so it is spread over the
     classes, unlike every set of 46 built so far. Two things were not tried. A search that
     fixes first how many elements each class modulo `2 G` gets, the spread lists first: the
     complete search of `(ℤ / 8) ^ 3` is far too large here, so it would be a search by trial.
     And the counts for the cosets of `4 G`, which has 16 elements, all but zero of order 2:
     a set of 64 elements has `∑ m (m - 1) ≤ 30` over these 256 cosets, and each non-zero
     difference of two cosets is used by at most 16 ordered pairs, so its picture modulo
     `4 G` is nearly a set of 64 points of `(ℤ / 4) ^ 4` with every difference at most 16
     times. Which such pictures exist, and which lift, was not looked at.
  6. The question itself, `c √n` elements for every `k`. The largest sets known follow
     `(n log n) ^ (1/3)`; the small cases give no sign of an upper bound below `c √n`; and
     neither direction has an idea left here that was not tried (the sections above and
     `green31-exotic-directions.md` say which, and why each stopped).

## Sources

- L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114: Proposition 4.1, p. 105 (the cube root bound); Remark 3.3, p. 105
  (no class of groups known where fewer elements are forced).
- C. D. Godsil, W. Imrich, *Embedding graphs in Cayley graphs*, Graphs and Combinatorics 3
  (1987), 39–43: Theorem 3.1, p. 42 (the constants, and the one for abelian groups of odd order).
- A. Forey, J. Fresán, E. Kowalski, *Sidon sets in algebraic geometry*, arXiv:2301.12878, p. 8
  (the cube root as the best general lower bound) and §8, question (3), p. 16.
- A. Forey, J. Fresán, E. Kowalski, *Sidon sets in algebraic geometry* (the same paper): Theorem 1,
  p. 1, the sizes, p. 4, the case of genus 0, p. 5.
- S. Eberhard, F. Manners, *The apparent structure of dense Sidon sets*, Electron. J. Combin. 30
  (2023), no. 1, arXiv:2107.05744: the classical constructions, pp. 2–3, Conjecture 5.1,
  p. 10, Construction G, p. 14 (pages of the arXiv version).
- T. Tao, T. Ziegler, *The inverse conjecture for the Gowers norm over finite fields in low
  characteristic*, Ann. Comb. 16 (2012), 121–188, arXiv:1101.1469: Lemma 1.7 (vi), p. 3 (pages of
  the arXiv version).
- Y. Zhou, `(2ⁿ, 2ⁿ, 2ⁿ, 1)`*-relative difference sets and their representations*, J. Combin.
  Des. 21 (2013), 563–584: Theorem 1.1, p. 2 (after Ganley, and Blokhuis, Jungnickel and Schmidt).
- A. R. Calderbank, N. J. A. Sloane, *Modular and p-adic cyclic codes*, Des. Codes Cryptogr. 6
  (1995), 21–35, arXiv:math/0311319: §4, p. 9 (pages of the arXiv version).
- R. M. Roth, P. H. Siegel, *Lee-metric BCH codes and their application to constrained and
  partial-response channels*, IEEE Trans. Inform. Theory 40 (1994), 1083–1096: pp. 2 and 9 of the
  authors' version (Orlitsky's construction and its redundancy).
- K. H. Leung, Y. Zhou, *No lattice tiling of* `ℤⁿ` *by Lee sphere of radius 2*, J. Combin. Theory
  Ser. A 171 (2020), arXiv:1808.08520: Theorem 1.1, p. 3, and p. 4 (pages of the arXiv version).
- N. Ilyas, M. Yamada, *Generalized extended Hamming codes over Galois ring of characteristic*
  `2 ^ n`, arXiv:1310.5225 (Gakuto Int. Ser. Math. Sci. Appl. 34 (2011), 139–150): Definition 6, p. 4
  (the check matrix), Theorem 4, p. 9 (minimum Lee weight 6).
- J. Borges, K. T. Phelps, J. Rifà, V. A. Zinoviev, *On* `ℤ₄`*-linear Preparata-like and
  Kerdock-like codes*, IEEE Trans. Inform. Theory 49 (2003), 2834–2843: Lemma 3.5 and
  Theorem 3.6, p. 2837.
- M. Ajtai, J. Komlós, E. Szemerédi, *A dense infinite Sidon sequence*, European J. Combin. 2
  (1981), 1–11: Theorem, p. 1 (`(n log n) ^ (1/3) / 1000` for the integers), Lemma 2, p. 2.
- R. A. Duke, H. Lefmann, V. Rödl, *On uncrowded hypergraphs*, Random Structures Algorithms 6
  (1995), 209–212: Theorem 2, p. 210, Theorem 3, p. 211.
- B. Bajnok, *Additive combinatorics: a menu of research problems*, arXiv:1705.07444,
  Conjecture C.29, p. 157 (`c √n` for abelian groups of odd order); Proposition C.7, p. 152
  (the count of differences); Problem C.22, p. 155 (the powers of a cyclic group that reach it).
- H. Haanpää, P. R. J. Östergård, *Sets in abelian groups with distinct sums of pairs*, J. Number
  Theory 123 (2007), 144–153: Theorem 2, pp. 146–147 (the count of ordered pairs by their
  difference); Tables 1 and 2, pp. 151–152 (the largest sets in the groups of order at most 183,
  for their notion).
- D. E. Knuth, *Estimating the efficiency of backtrack programs*, Math. Comp. 29 (1975),
  121–136: Section 3, pp. 125–128, with Theorem 1, p. 127 (the estimate of the size of a search
  tree by random descents: its expected value is the size of the tree).
- J. Verstraëte, C. Wilson, *Independent sets in hypergraphs*, arXiv:2409.19908: Theorem 1,
  p. 2 (the theorem on hypergraphs with no cycle of length 3, whose proof the Lean follows).
- I. Z. Ruzsa, *An infinite Sidon sequence*, J. Number Theory 68 (1998), 63–71: pp. 64–66 and
  Lemma 2.2 (the digits kept), (2.19), p. 71 (the exponent).
- J. Cilleruelo, *Infinite Sidon sequences*, Adv. Math. 255 (2014), 474–486, arXiv:1209.0326:
  p. 2 (the finite model, Theorems 1.1 and 1.2), §2.1, p. 4 (the construction).
- S. Della Fiore, M. Dalai, *A note on* `2̄`*-separable codes and* `B₂` *codes*, arXiv:2106.13196:
  Theorem 3.2, p. 5 (the upper bound on the rate, `0.5789` for four letters).
- B. Lindström, *Determination of two vectors from the sum*, J. Combin. Theory 6 (1969),
  402–407: p. 405 (the construction of rate `1/2`), Theorem 3, p. 403.
- B. Lindström, *On* `B₂`*-sequences of vectors*, J. Number Theory 4 (1972), 261–265: p. 264 (the
  question on the rate).
- G. Cohen, S. Litsyn, G. Zémor, *Binary* `B₂`*-sequences: a new upper bound*, J. Combin. Theory
  Ser. A 94 (2001), 152–155: Theorem 1, p. 155.
- OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions* (manuscript of 11
  December 2026, in the collection `github.com/openai/math`): §1.2, pp. 1–6 (the method of
  Stepanov carried to the integers, (1.1)–(1.14)).
- L. Sernau and others, *GRH for Dirichlet L-functions, in Lean 4* (`github.com/lsernau/grh-lean`,
  commit `72fead1`), after L. Alpöge with Claude: the reading guide `grh/GUIDE.md`, sections 1
  and 2 (theorems A, B, C and the main inequality).
- E. Bombieri, *Counting points on curves over finite fields*, Séminaire Bourbaki 1972/73,
  Exp. 430 (1974), 234–241, as used in the manuscript above, §1.2.1.
