# Testbeds for Green's Problem 31: mixing two primes, few collisions, embeddings

Companion to [`green31-sidon-plan.md`](green31-sidon-plan.md), directions 2, 3 and 4, and to
[`green31-sidon-open-region.md`](green31-sidon-open-region.md).
Lean: `MusicConjectures/Chords/SidonMixing.lean`.

A **Sidon set** here is one in the sense of Babai and Sós: a sum `a + b` determines the pair
`{a, b}`, except that two doubles `a + a = c + c` may agree. Green asks for `c √n` elements in
every abelian group of order `n`, with one constant `c`.

## Summary

- **Mixing 2 and 3.** In `(ℤ / 2) ^ (2 m) × (ℤ / 3) ^ (2 m)`, with `√n = 6 ^ m`, there are Sidon sets of
  6, 28 and 105 elements for `m = 1, 2, 3`. All are above what fibering can give. The ratios to `√n`
  are 1, 0.78 and 0.486. The first is exact, the others are lower bounds from searches that weaken with
  size. They decide nothing about a constant, and no general construction was found there (`green31-above-cube-root.md` has one of
  `2 ^ m · 3 ^ (⌈2m / 3⌉ - 1)` elements for every `m`: above the cube root for `m = 2` and `m ≥ 4`, below these searched sets for
  `m ≤ 3`). The linear
  programme of Delsarte's method gives the upper bound `6 ^ m` and no better.
- **Sections with few collisions.** For every `q = h ^ 2`, `h = 2 ^ s`, one quadratic section of
  `W₂(F_q) × F_q ^ 2` has all its collisions in a single direction (proved in Lean). For `q = 16` it
  leaves a Sidon set of 144 points out of `√n = 256`. The fraction left tends to 0 when `q` grows, so
  this is not a set of `c √n` elements.
- **Embedding a dense part.** If a dense part of a group embeds in another group so that sums are
  respected, the target has almost the same 2-torsion and 3-torsion. So for the groups above the
  target is again a group of the same kind, up to bounded index, and this route is circular.

The theorem and the family were not found in the literature.

## Mixing two primes: `(ℤ / 2) ^ (2 m) × (ℤ / 3) ^ (2 m)`

The order is `n = 36 ^ m`. Each factor has a Sidon set of the size of its square root, `2 ^ m` and
`3 ^ m`: the graphs `{(a, a ^ 3)}` in `F_{2 ^ m} ^ 2` and `{(b, b ^ 2)}` in `F_{3 ^ m} ^ 2`.

**Baseline: a graph over a product.** Take the points `(a, a ^ 3, b, b ^ 2)` for `(a, b)` in a set
`T ⊆ F_{2 ^ m} × F_{3 ^ m}`. If `T` holds a rectangle `(a, b), (a, b'), (a', b), (a', b')`, with `a ≠ a'` and
`b ≠ b'`, then `(a, b) + (a', b') = (a, b') + (a', b)` is a collision. So `T` has no rectangle. Two
columns `b ≠ b'` share at most one `a`, so if column `b` has `d_b` points, `∑ d_b (d_b - 1) / 2` is at
most the number of pairs of `a`. This gives at most 4, 15 and 54 points for `m = 1, 2, 3`, and
these are reached. A better set must leave this form.

**Counting bound.** In a Sidon set of `t` elements the differences `a - b`, `a ≠ b`, are distinct, except
that one of order 2 can occur twice. So `t (t - 1) ≤ n - 1 + (4 ^ m - 1)`, which gives `t ≤ 6 ^ m`
for `m = 1, 2, 3`.

**The linear programme gives the same bound.** Let `N(g)` be the number of ordered pairs `(x, y)` of
the set with `x - y = g`. Besides `N(g) ≤ 1`, or `N(g) ≤ 2` when `g` has order 2, the sum
`∑ N(g) χ(g)` is `|∑ χ(x)| ^ 2 ≥ 0` for every character `χ`: the linear programme of Delsarte's
method. Averaging over the automorphisms `GL(2 m, 2) × GL(2 m, 3)` keeps every constraint, so `N`
may be taken constant on the three classes of nonzero elements: `x₁` on the `a = 4 ^ m - 1` elements
`(u, 0)`, `x₂` on the `b = 9 ^ m - 1` elements `(0, v)`, `x₃` on the others. With `A ∈ {a, -1}` and
`B ∈ {b, -1}` for the four classes of characters, a set of `t` elements gives a solution of

```
0 ≤ x₁ ≤ 2,   0 ≤ x₂ ≤ 1,   0 ≤ x₃ ≤ 1,
a x₁ + b x₂ + a b x₃ = t (t - 1),
t + A x₁ + B x₂ + A B x₃ ≥ 0   for the four (A, B).
```

For `t = 6 ^ m` and every `m` there is one: `x₁ = 0`, `x₃ = 1`,
`x₂ = (4 ^ m + 9 ^ m - 6 ^ m - 1) / (9 ^ m - 1)`, where the four values of the last line are
`36 ^ m`, `6 ^ m - x₂ - 4 ^ m + 1`, `4 ^ m` and `6 ^ m - x₂ + 1`. For `t = 6 ^ m + 1` the counting
bound already fails. So this programme gives exactly `6 ^ m`: it sees no obstruction from mixing the
orders 2 and 3. A bound below `√n` needs more than it has, such as the integrality of `N` or
conditions on three points.

| `m` | Order | `√n` | Graph over a product | Fibering, `2 ^ (m / 2) 3 ^ m` | Largest Sidon set found | Ratio to `√n` |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 36 | 6 | 4 | 4.2 | 6, exact | 1 |
| 2 | 1296 | 36 | 15 | 18 | 28 | 0.78 |
| 3 | 46656 | 216 | 54 | 76.4 | 105 | 0.486 |

Script: `scripts/sidon_mixed_groups.cpp`. The sets of 27 and 105 were checked directly in the group
with separate code.

- **`m = 1`** is an exhaustive search. One set of 6 is `(0, 0), (1, 0), (2, 0), (0, 1), (0, 3), (3, 4)`, with an
  element of `(ℤ / 2) ^ 2` written as a number with 2 binary digits, and one of `(ℤ / 3) ^ 2` as a number
  with 2 digits in base 3.
- **`m = 2`**: annealing without symmetry finds 27, and no 28 in 2 minutes on 8 seeds; a set of 28,
  stable under a cyclic shift of the four coordinates, is checked in
  `MusicConjectures/Chords/SidonReduction.lean`. With `u + 16 v` for `(u, v)`, one
  set is 115, 117, 178, 221, 238, 278, 379, 454, 466, 521, 543, 547, 773, 871, 903, 908, 937, 1015, 1037,
  1065, 1104, 1112, 1134, 1249, 1259, 1260, 1283.
- **Structure for `m = 2`.** The sets of 24, 26 and 27 examined look irregular. One of 27 has 1 to 4
  points over each of 14 elements of the 2-part, and 1 to 5 over each of 22 elements of the 3-part, so
  it is no graph over either part. No stabiliser was computed.
- **Sets with a symmetry.** See the group as `F_{4 ^ m} × F_{9 ^ m}`, and ask for sets stable under
  `(u, v) ↦ (α u, β v)`. For `m = 2`, order 5 gives 26 (five orbits of 5 and the point 0). For `m = 3`,
  order 7 gives 105, fifteen orbits of 7. When `β ^ i = -1` for some `i` with `α ^ i = 1`, the sets are
  tiny (6 and 9): two pairs `P, -P` have the same sum 0.

**Equations over `ℤ / 6` do not mix.** A subset of `(ℤ / 6) ^ (2 m)` cut out by polynomial equations over
the ring `ℤ / 6 = F₂ × F₃` is a product `A × B`, with `A` its solutions modulo 2 and `B` modulo 3. With two
elements in each, it holds a rectangle. So an equation that mixes the primes must use a map that is
not a polynomial over `ℤ / 6`.

## Sections of `W₂(F_q) × F_q ^ 2` with few collisions

The group has order `n = q ^ 4`, with `q = 2 ^ a`. A section is the set of the `q ^ 2 = √n` points
`(x, g(z), y, h(z))`, `z = (x, y) ∈ F_q ^ 2`, with `g` and `h` quadratic. Let `B_g`, `B_h` be the
polarisations. A **bad pair** is a pair `{v, w}` of nonzero distinct elements of `F_q ^ 2` with
`x_v x_w + B_g(v, w) = 0` and `B_h(v, w) = 0`. The section is a Sidon set exactly when there is no bad
pair (`WittTwo.isBabaiSosSidon_sectionFinset_iff`).

**What `O(√n)` collisions means.** The condition on `{v, w}` does not depend on a base point. So a
bad pair gives a collision on each parallelogram `z, z + v, z + w, z + v + w`, and there are `q ^ 2 / 4`
of them. With `k` bad pairs there are `k q ^ 2 / 4` collisions. So `O(√n)` collisions means that `k`
stays bounded when `q` grows. A subset of the section is a Sidon set exactly when it holds none of
these parallelograms.

**Least `k` found** (`scripts/sidon_bad_pairs.cpp`). A random pair `(g, h)` has `k` near `q ^ 2 / 2`.

| `q` | Sections searched | Least `k` |
| --- | --- | --- |
| 4 | `g` and `h` with one or two monomials | 0 |
| 8 | the same | 0 |
| 16 | the same | 15 |
| 16 | all quadratic `h`, `g = y ^ 3`, by annealing | 55 |
| 16 | all quadratic `g` and `h`, by annealing | 57 |
| 32 | `g` with one monomial, `h` with one or two | 155 |

Annealing is weak here: for `q = 8` it stops at 3, where 0 exists. So 55 and 57 say little.

**Largest Sidon subset found** (`scripts/sidon_section_deletion.cpp`, each checked in the group):

| `q` | Section | `k` | Sidon subset | Part of `√n` |
| --- | --- | --- | --- | --- |
| 16 | `g = x y`, `h = y ^ 5 + c x y ^ 4` | 15 | 144, exact for this section | 0.562 |
| 16 | `g = y ^ 3`, `h = y ^ 5 + x ^ 2 y ^ 2` | 75 | 112 | 0.438 |
| 32 | `g = x ^ 4 y`, `h = y ^ 3 + x ^ 2 y ^ 4` | 155 | 343 | 0.335 |
| 32 | `g = y ^ 3`, `h = y ^ 5 + x ^ 2 y ^ 2` | 620 | 227 | 0.222 |
| 64 | `g = x y`, `h = y ^ 9 + c x y ^ 8` | 189 | 1472 | 0.359 |

### A family with all bad pairs on one line

Let `q = h ^ 2` with `h = 2 ^ s`, write `σ y = y ^ h`, and take `c ∈ F_q` with `c σ(c) = 1`, `c ≠ 1` (there are
`h` of them). The section is `g = x y`, `y σ(y) + c x σ(y)`.

**Theorem** (`WittTwo.fst_eq_zero_of_normSection`). Every bad pair `{v, w}` of this section has
`x_v = x_w = 0`.

*Proof.*

1. If `y_v` or `y_w` is 0, the two equations give `v = 0` or `w = 0`. Otherwise put `a = x_v / y_v` and
   `b = x_w / y_w`. The first equation is `a b + a + b = 0`.
2. The second says that `y_v σ(y_w) (1 + c a)` equals `σ(y_v) y_w (1 + c b)`. Multiply each side by its
   image under `σ`: `1 + c a` and `1 + c b` have the same norm `u σ(u)`. Replace `b` by `a / (a + 1)`.
3. Let `n = a σ(a)`, `t = c + σ(c)` and `s = a + σ(a) + c a + σ(c a)`, all fixed by `σ`. Step 2 becomes
   `t n ^ 2 + t n s + s ^ 2 = 0`.
4. If `s ≠ 0`, then `(t n ^ 2 + c s ^ 2) (t n ^ 2 + σ(c) s ^ 2) = 0`. Applying `σ` to the factor that is 0
   gives `c = σ(c)`, so `c ^ 2 = 1` and `c = 1`, which is excluded. So `s = 0`, then `n = 0` and `a = 0`,
   and `b = 0`. ∎

For `h = 2, 4, 8, 16, 32`, these `c` are the only ones with this property
(`scripts/sidon_norm_sections.py`: computed, not proved).

**What is left after deletion.** On the line `x = 0`, the pair `(0, y), (0, y')` is bad exactly when
`y σ(y') + σ(y) y' = 0`, that is, when `y' / y ∈ F_h`. So each `x` can be treated alone. Let `W ⊆ F_q` hold no
parallelogram `y, y + v, y + w, y + v + w` with `w / v ∈ F_h`. The points with `y ∈ W` form a Sidon set of
`q |W|` elements (`WittTwo.exists_isBabaiSosSidon_normSection`), and the largest `W` gives the
largest Sidon subset of the section.

| `h` | `q` | Largest `W` found | Part of `√n` |
| --- | --- | --- | --- |
| 2 | 4 | 4, exact | 1 |
| 4 | 16 | 9, exact | 0.562 |
| 8 | 64 | 23 | 0.359 |
| 16 | 256 | 54 | 0.211 |

- **`h = 4` is exact.** The bad parallelograms are the lines of `F₁₆` seen as an affine plane over `F₄`. A
  set that meets every line of an affine plane over a field of `r` elements has at least `2 r - 1`
  points (Jamison; Brouwer and Schrijver). So `W` misses at least 7 points and has at most 9.
- **The fraction tends to 0.** On each line of `F_q` over `F_h`, `W` has no four distinct points of sum 0.
  So the sums of its pairs there are distinct and not 0: `t` points on the line satisfy
  `t (t - 1) / 2 ≤ h - 1`. The `h` lines of one direction cover `F_q`, so `|W| ≤ h t`, about
  `√2 · h ^ (3 / 2)`. The Sidon subset has at most about `√(2 / h) · √n` elements, a loss of order
  `n ^ (1 / 16)` at least.
- **Explicit lower bound (proved in Lean: `MusicConjectures/Chords/SidonHermitian.lean`).** For
  `h = r ^ 2`, `r = 2 ^ t`, restricting the Hermitian curve `u + u ^ r = v ^ (r + 1)` on each
  vertical line to a translate of a cubic Sidon set in `𝔽_r` yields `|W| = r ^ 2 · 2 ^ ⌊t / 2⌋`
  and `|S| = 2 ^ (6 t + ⌊t / 2⌋)` — exponent **`13 / 32 = 0.40625`** (beating the `2`-torsion
  bound `n ^ (3 / 8)` across the strip `1.75 a < b < 2.25 a`). See
  [`green31-exotic-directions.md`](green31-exotic-directions.md).

## Embedding a dense part into another group

**The idea.** Let `A ⊆ G`, and let `φ : A → H` be injective with `φ(a) + φ(b) = φ(c) + φ(d)` whenever
`a + b = c + d` in `A` (an injective *Freiman homomorphism of order 2*). If `T ⊆ φ(A)` is a Sidon set in
`H`, then `φ⁻¹(T)` is one in `G`. The hope is an `H` of order at most `C |G|` with a known Sidon set of
order `√|H|`, for instance a cyclic one, and an `A` with `|A| = δ |G|`, `δ` and `C` constant. Write `G[r]`
for the elements with `r g = 0`.

**2-torsion** (`IsAddFreimanHom.card_filter_two_nsmul_le`, `IsAddFreimanHom.card_mul_card_two_torsion_le`).
If `2 a = 2 b`, then `a + a = b + b`, so `2 φ(a) = 2 φ(b)`. So `φ` maps the points of `A` in a coset of
`G[2]` into one coset of `H[2]`. Averaging over the cosets gives `|H[2]| ≥ δ |G[2]|`.

**3-torsion** (`IsAddFreimanHom.card_filter_three_nsmul_le`). If `3 d = 0` and `b`, `b + d`, `b + 2 d` are in
`A`, then each of these points, taken twice, is the sum of the other two. This gives
`3 (φ(b + d) - φ(b)) = 0`. So `|H[3]|` is at least the number of `d ∈ G[3]`, 0 included, for which the
line `b, b + d, b + 2 d` is in `A`. Three consequences, not in Lean:

- If `A` holds a coset of a subgroup `K ≤ G[3]`, then `|H[3]| ≥ |K|`.
- If `δ > 1 / 2`, then `|H[3]| ≥ (2 δ - 1) |G[3]|`. Some coset of `G[3]` has a part at least `δ` of its points
  in `A`. For `b` there, `b + d` is outside `A` for at most a part `1 - δ` of the `d`, and so is `b - d`.
- For every `δ > 0`, `|H[3]| ≥ (δ / 3) ^ C₃ |G[3]|` with `C₃ ≈ 13.9`. In such a coset, the triples `(x, x, x)`
  with `x ∈ A` are disjoint solutions of `x + y + z = 0`. So the triangle removal lemma of Fox and Lovász
  (Theorem 1) gives at least `(δ / 3) ^ C₃ |G[3]| ^ 2` solutions in `A`, and some `b` is in at least
  `(δ / 3) ^ C₃ |G[3]|` of them.

**What follows for the testbed** `G = (ℤ / 2) ^ (2 m) × (ℤ / 3) ^ (2 m)`. Fix `δ` and `C`, with
`|A| ≥ δ |G|` and `|H| ≤ C |G|`.

- `H` holds `K = H[2] × H[3] ≅ (ℤ / 2) ^ s × (ℤ / 3) ^ t`, with `2 ^ s ≥ δ 4 ^ m` and `3 ^ t ≥ c(δ) 9 ^ m`. So the
  index of `K` in `H` is bounded, and `s` and `t` differ from `2 m` by a bounded amount. In particular `H`
  is not cyclic, nor of bounded 2-rank or 3-rank, once `m` is large.
- If `H` has a Sidon set of `c √|H|` elements, one coset of `K` holds a constant part of it, and a
  translate of that part is a Sidon set in `K`. So the route needs a Sidon set of `c' √|K|` elements in
  a group `K` of the same kind as `G`. It is circular.
- For `G = (ℤ / 2) ^ k` alone, the first statement is enough: `H[2]` has bounded index in `H`.

**Numbers for `m = 1`** (`scripts/freiman_embedding.py`), `G = ℤ / 6 × ℤ / 6`:

| Target | Largest `A` | Why no more | A set that reaches it |
| --- | --- | --- | --- |
| cyclic | 18 of 36 | at most 2 points in each of the 9 cosets of `G[2]` | `ℤ / 6 × {0, 1, 2}`, in `ℤ / 6 × ℤ / 5` |
| `ℤ / N × (ℤ / 2) ^ 2` | 24 of 36 | at most 6 of the 9 points in each of the 4 cosets of `G[3]` (all subsets tried) | `G[2] × (ℤ / 3 × {0, 1})`, in `(ℤ / 2) ^ 2 × ℤ / 3 × ℤ / 5` |

For a cyclic target and any `m`, the first bound gives at most `2 · 9 ^ m` of the `36 ^ m` points.

**What stays open.**

- A map defined only on a set of about `C √n` points, not on a dense part. This is as hard as the
  question itself: the image of a Sidon set is under no constraint.
- A map with collisions, or with some equations `a + b = c + d` broken, when their number is under
  control. The bounds above use every equation `a + a = b + b` and every line, so they do not apply.

## What this says for the plan

- **Direction 2.** Sets above the fibering bound exist for `m = 1, 2, 3`, so fibering is not the limit.
  The best set for `m = 3` has a symmetry of order 7, the only prime that divides both
  `4 ^ 3 - 1` and `9 ^ 3 - 1`.
- **Direction 4.** An embedding of a dense part cannot leave the family of the testbed.
- **Direction 3.** The natural target is a family of sections with `k` bounded. None was found: in the
  family above `k = (q - 1) (h - 2) / 2`.

## Sources

- L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114.
- J. Fox, L. M. Lovász, *A tight bound for Green's arithmetic triangle removal lemma in vector
  spaces*, Adv. Math. 321 (2017), 287–297, [arXiv:1606.01230](https://arxiv.org/abs/1606.01230),
  Theorem 1.
- R. E. Jamison, *Covering finite fields with cosets of subspaces*, J. Combin. Theory Ser. A 22
  (1977), 253–266, [doi](https://doi.org/10.1016/0097-3165%2877%2990001-2).
- A. E. Brouwer, A. Schrijver, *The blocking number of an affine space*, J. Combin. Theory Ser. A 24
  (1978), 251–253, [doi](https://doi.org/10.1016/0097-3165%2878%2990013-4).
