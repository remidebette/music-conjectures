# Which abelian groups the Sidon cases leave open (Green 31, abelian version)

Left to Solve: [Green31…abelian](https://lefttosolve.com/p/Green31.green_31.variants.abelian).
Lean: `MusicConjectures/Chords/GreenSidon.lean` (the bridge) and the `Sidon*` files of
`KnownResults/Combinatorics/Additive/`.
Learning path: [`../learning/sidon.md`](../learning/sidon.md).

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
    case 10), and `(ℤ / 9) ^ a × (ℤ / 3) ^ b` for all `b` when `a ≤ 7` (and `a = 8` with `b` odd
    via case 10).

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
`b` is odd) and `(ℤ / 9) ^ a × (ℤ / 3) ^ b` for `a ≤ 7` (and `a = 8` when `b` is odd).

## The groups left

A group is left when all eleven conditions are false. Condition 3 is false exactly when some prime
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
  - `(ℤ / 9) ^ a × (ℤ / 3) ^ b` with `a ≥ 8` (`a ≥ 9` if `b` is odd) and `b ≥ 8`. For `b ≤ 7` it
    is case 9; for `a ≤ 7` it is case 11.
  - `(ℤ / p²) ^ k` for a prime `p ≥ 5`.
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
- The largest Sidon set in `(ℤ / 5) ^ 3` has 9 elements (exhaustive search).
- For `(ℤ / 4) ^ a × (ℤ / 2) ^ (2 a) ≅ W₂(F_q) × F_q²` (`q = 2 ^ a`), testing the ansatz
  `f(x, y) = (τ(x) + (0, g(x, y)), y, h(x, y))`:
  - `g = y ^ 3, h = x y` has 12 collisions out of 120 distinct pairs for `q = 4` (168 / 2016 for
    `q = 8`), all on the bad direction curve `s ^ 2 + u ^ 3 = 0` (`s = x₁ + x₂`, `u = y₁ + y₂`).
  - `g = x y, h = y ^ 3` has 48 / 120 collisions for `q = 4` (952 / 2016 for `q = 8`).
  - No homogeneous cubic `g(s, u)` avoids all zeros of `s ^ 2 + g(s, u)` for `q = 4` or `q = 8`.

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
3. **Mixed clocks of four and two.** `(ℤ / 4) ^ a × (ℤ / 2) ^ b` is the simplest family left. Is
   there a Sidon set of `c √n` elements with `c` independent of `a` and `b`? Case 8 lifts the set
   of the quotient `(ℤ / 4) ^ a` (stopping at `b = 13`), and case 11 embeds the `2`-torsion
   subgroup `(ℤ / 2) ^ (a + b)` (stopping at `a = 12`, or `a = 13` when `b` is odd). Both `a` and
   `b` large remains open.
4. **Clocks of nine.** Answered: the half Teichmüller set of `GR(9, m)` is a Sidon set for every
   `m` (case 7). The next family is `(ℤ / 25) ^ m`, where this set fails.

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
