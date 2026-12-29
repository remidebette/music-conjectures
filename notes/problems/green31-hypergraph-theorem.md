# Independent sets in sparse hypergraphs, with explicit constants

Theorem 3 of [green31-above-cube-root.md](green31-above-cube-root.md) rests on a theorem about
hypergraphs that is in none of the Lean libraries. This note writes its proof with every
constant explicit, as the text the Lean follows. The result is known (sources at the end); the
proof below is the one of Verstraëte and Wilson, with three changes that make it shorter to
check: the average of the weight exponent is bounded by an entropy inequality instead of a tail
estimate, the ratio of the two local sums is bounded by the cruder `2 exp(ψ*)` instead of a quantity
close to `1 + 1/(2^r − 1)`, and no
limit is taken.

Words. A *hypergraph* is a finite set of vertices with a family of *edges*, here sets of `r + 1`
vertices, `r ≥ 2`. It is *linear* when two edges have at most one common vertex. A *3-cycle* is
three edges `e, f, g` and three distinct vertices `a ∈ e ∩ f`, `b ∈ f ∩ g`, `c ∈ g ∩ e`. A set
of vertices is *independent* when it contains no edge; `α` is the largest size of one. The
*degree* of a vertex is the number of edges through it.

## Statement

**Theorem H.** Let `H` be a linear hypergraph with `n` vertices, edges of `r + 1` vertices,
no 3-cycle, and every degree at most `d`. Put `δ = (log d / (r d)) ^ (1/r)`. If `d ≥ 16 ^ r` and
`δ ≤ 1/r`, then

    α(H) ≥ n δ / (2656 r²).

For `r = 3` the conditions hold from `d = 4096` on, and the bound is
`α ≥ n (log d / (3 d)) ^ (1/3) / 23904`.

## Notation

For a set `I` of vertices and `2 ≤ k ≤ r`, `∂_k I` is the set of `k`-subsets of `I` contained
in an edge (in exactly one, the hypergraph being linear). Put `c_k = (r − k + 1) δ ^ (r − k + 1)`
and

    Z(I) = ∑_{k=2..r} c_k |∂_k I|,        w(I) = exp(−Z(I)).

Averages `E` are over the independent sets `I`, with probability `w(I) / ∑_J w(J)`. For a
vertex `v`, with `A = d ^ (1/r)`,

    X_v(I) = A                                                  if v ∈ I,
    X_v(I) = ∑_{k=1..r} δ ^ (r − k) · #{k-subsets f of I : f ∪ {v} inside an edge}   otherwise,

and `X = ∑_v X_v`. Let `m = α(H)`.

## Upper bound: `E(X) ≤ 4 m log d / δ`

1. *Pointwise.* `X(I) ≤ (A + r d δ ^ (r−1)) |I| + Z(I) / δ`. The vertices of `I` give `A |I|`.
   For `k = 1` the pairs (`v ∉ I`, `u ∈ I` in a common edge) number at most `r d |I|`. For
   `k ≥ 2`, a `k`-subset `f` of `I` lies in one edge, and `v` is one of the at most `r − k + 1`
   other vertices of that edge, so the sum over `v` is at most `(r − k + 1) |∂_k I|`, and
   `δ ^ (r−k) (r − k + 1) = c_k / δ`.
2. *The average of `Z`.* `E(Z) ≤ log N`, `N` the number of independent sets. Indeed with
   `P(I) = w(I) / W`, `Z(I) = −log P(I) − log W`, `W ≥ w(∅) = 1`, and
   `∑ P log (1 / (N P)) ≤ ∑ P (1 / (N P) − 1) = 0`.
3. *Counting.* An independent set has at most `m` elements, so
   `N ≤ ∑_{j ≤ m} C(n, j) ≤ (e n / m) ^ m` (multiply by `x ^ m`, `x = m / n ≤ 1`, and compare
   with `(1 + x) ^ n ≤ e ^ m`).
4. *A first lower bound for `m`.* `m ≥ (r / (r + 1)) n / A`: a random subset at the rate
   `1 / A` has on average `n / A` elements and contains at most `(n d / (r + 1)) A ^ (−r−1)`
   edges, and removing one vertex of each leaves an independent set. So `log (e n / m) ≤
   2 + (log d) / r`.
5. *Together.* `E(X) ≤ m (A + r d δ ^ (r−1)) + m (2 + (log d) / r) / δ`. By the choice of `δ`,
   `r d δ ^ (r−1) = log d / δ` and `A = (log d / r) ^ (1/r) / δ ≤ log d / δ`; and `2 ≤ log d`.
   The sum is at most `(3 + 1/r) m log d / δ`.

## Lower bound: `E(X_v) ≥ log d / (664 r²)` for every vertex `v`

Fix `v`. Let `e_1, …, e_D` be the edges through `v`; they meet only in `v`. Let `N` be the
union of the `e_i ∖ {v}`. For an independent set `I` put `I_v = I ∖ (N ∪ {v})`. We bound the
average of `X_v` over the independent sets with a given `I_v = J`.

6. *An edge not through `v` has at most one vertex in `N`.* Two of them in the same `e_i`
   contradict linearity; in two different `e_i, e_j` they give a 3-cycle with `v`.
7. *The sets with `I_v = J`.* Let `J` be independent and disjoint from `N ∪ {v}` (otherwise
   no independent set has `I_v = J`). Call `x ∈ N` *free* when `J ∪ {x}` is independent, and let `ω_i`
   be the set of free vertices of `e_i ∖ {v}`. By 6, the independent sets with `I_v = J` are
   exactly the sets `J ∪ S_1 ∪ … ∪ S_D` with `S_i ⊆ ω_i` arbitrary, and those sets with `v`
   added whenever no `S_i` has `r` elements (such an `S_i` is all of `e_i ∖ {v}`).
8. *Their weights.* For `x` free let `a_x = ∑_{k=2..r} c_k · #{(k−1)-subsets f of J : f ∪ {x}
   inside an edge}`. For `s ≥ 0` let `φ(s) = ∑_{k=2..r} c_k C(s, k)` and
   `ψ(s) = ∑_{k=2..r} c_k C(s, k − 1)`. By 6 and linearity, a `k`-subset of `I` inside an edge
   and not inside `J` is either inside some `S_i ∪ {v}`, for one `i` only, or one free vertex of
   `I` with `k − 1 ≥ 1` vertices of `J`; not both, the first kind having no vertex in `J`. Hence

       Z(J ∪ ⋃ S_i) = Z(J) + ∑_i (∑_{x ∈ S_i} a_x + φ(|S_i|)),
       Z(J ∪ ⋃ S_i ∪ {v}) = the same + ∑_i ψ(|S_i|).

   With `u(S) = exp(−∑_{x ∈ S} a_x − φ(|S|))`, `W_i = ∑_{S ⊆ ω_i} u(S)` and
   `W_i⁺ = ∑_{S ⊆ ω_i, |S| < r} u(S) exp(−ψ(|S|))`, the total weight of the sets without `v` is
   `w(J) ∏ W_i` and of those with `v` is `w(J) ∏ W_i⁺`. Let `p = ∏ W_i⁺ / (∏ W_i⁺ + ∏ W_i)`
   and `q = 1 − p`: the chances of `v ∈ I` and `v ∉ I` given `I_v = J`. Then
   `q / p = ∏ W_i / W_i⁺`, and `p > 0`. Note `a_x ≥ 0`, `φ ≥ 0`, so `u ≤ 1`, and `W_i⁺ ≥ u(∅) = 1`.
9. *The average of `X_v` given `J`.* When `v ∉ I`, `X_v = ∑_i ∑_k δ ^ (r−k) C(|S_i|, k) ≥
   ∑_{i : S_i ≠ ∅} δ ^ (r − |S_i|)`, and the `S_i` are independent with law `u(S) / W_i`: as a
   finite identity, `∑_{(S_i)} ∏_i u(S_i) ∑_i g(S_i) = ∏_i W_i · ∑_i (∑_S u(S) g(S)) / W_i`. So

       E(X_v | J) ≥ p A + q ∑_i (1 / W_i) ∑_{∅ ≠ S ⊆ ω_i} u(S) δ ^ (r − |S|).

10. *Two bounds.* For `1 ≤ s ≤ r`, `ψ(s) = ∑_{j=1..min(s, r−1)} (r − j) δ ^ (r − j) C(s, j) ≤
    r δ ^ (r − s) (1 + δ) ^ s`. Put `K = r (1 + δ) ^ r` and `ψ* = r δ (1 + δ) ^ r`; as `δ ≤ 1`,
    `ψ(s) ≤ ψ*` for `s < r`.
    - `W_i ≤ 2 exp(ψ*) W_i⁺`. If `|ω_i| < r` every term of `W_i⁺` is at least `exp(−ψ*)` times
      that of `W_i`. If `|ω_i| = r` the one missing term is `u(ω_i) ≤ 1 = u(∅)`.
    - `W_i − W_i⁺ ≤ K ∑_{∅ ≠ S ⊆ ω_i} u(S) δ ^ (r − |S|)`, from `1 − exp(−ψ) ≤ ψ`, and from
      `1 ≤ K` for the term with `|S| = r`.
11. *The logarithm appears.* `log (q / p) = ∑_i log (W_i / W_i⁺) ≤ ∑_i (W_i − W_i⁺) / W_i⁺`, and
    by the two bounds of 10, with `C = 2 exp(ψ*) K`, each term is at most
    `C (1 / W_i) ∑_{∅ ≠ S ⊆ ω_i} u(S) δ ^ (r − |S|)`. So

        E(X_v | J) ≥ p A + (q / C) log (q / p),    and also    E(X_v | J) ≥ p A.

12. *Whatever `p` is.* If `p ≥ A ^ (−1/2)` then `E(X_v | J) ≥ A ^ (1/2) ≥ log d / (2 r)`. If
    not, `p ≤ 1/4` (as `A ≥ 16`), `q ≥ 1/2` and `q / p ≥ A ^ (1/2) / 2`, so `E(X_v | J) ≥
    (log d / (2 r) − log 2) / (2 C) ≥ log d / (8 r C)`, using `d ≥ 16 ^ r`. As `δ ≤ 1/r`,
    `(1 + δ) ^ r ≤ e`, `ψ* ≤ e`, and `C ≤ 2 r e ^ (1 + e) ≤ 83 r`. In both cases
    `E(X_v | J) ≥ log d / (664 r²)`. The average over `J` gives the bound for `E(X_v)`.

## End of the proof

`n log d / (664 r²) ≤ E(X) ≤ 4 m log d / δ`, so `m ≥ n δ / (2656 r²)`.

## From linear hypergraphs to hypergraphs without 3-cycles

The hypergraph of theorem 3 is linear after the first sampling, but it has 3-cycles. They are
removed by a second sampling, as Duke, Lefmann and Rödl do. A linear hypergraph with `n`
vertices, edges of `r + 1` vertices and degrees at most `D` has at most `n D² r²` 3-cycles
(a vertex, two edges through it, a vertex in each, and the edge through these two if there is
one), each on `3 r` vertices. A random subset at the rate `p` has on average `p n` elements, at
most `n D² r² p ^ (3r)` 3-cycles inside it and at most `(n D / (r + 1)) p ^ (r + 1)` edges. With
`p = (4 r² D²) ^ (−1 / (3r − 1))`, removing one vertex of each 3-cycle leaves on average at
least `3 p n / 4` vertices. Taking the average of the number of vertices kept minus
`(r + 1) / (4 p ^ r D)` times the number of edges kept, which is at least `p n / 2`, gives one
subset `X'` with at least `p n / 2` vertices and at most `4 p ^ r D |X'| / (r + 1)` edges:
theorem H, in its form with the number of edges (keep the half of the vertices of
least degree), applies with a degree of the order of `D ^ ((r − 1) / (3r − 1))`, whose
logarithm is a fixed fraction of `log D`, and `p n` divided by the `r`-th root of that degree
is `n / D ^ (1/r)`. Where that degree is below the threshold of theorem H, the theorem is used with
the threshold as `d`, at the cost of a constant.

## In Lean

For edges of 4 vertices (`r = 3`), everything is proved, with standard axioms only.

| Step | Content | Where |
|---|---|---|
| a | theorem 3 given the theorem for linear hypergraphs, number of edges | `MusicConjectures/Chords/SidonLog.lean` |
| b | from the largest degree to the number of edges | `SidonLog.lean` (`Finset.SparseLinearIndepDeg.sparseLinearIndep`) |
| d | points 1 to 5: the upper bound | `KnownResultsPaperLib/Combinatorics/Hypergraph/LocallySparseUpper.lean`, on `KnownResults/Combinatorics/Hypergraph/SparseIndepBounds.lean` |
| e | points 6 to 8: the independent sets with a given part away from a vertex, and their weights | `LocallySparseFibre.lean`, `LocallySparseWeights.lean` |
| f | points 9 to 12 and the end | `LocallySparseLower.lean` (on `KnownResults/Combinatorics/Hypergraph/SparseIndepOdds.lean`), `LocallySparseIndep.lean` |
| c | from no 3-cycle to linear: the second sampling | `LinearIndep.lean` (on `RandomSubset.lean`) |
| | theorem 3 with no hypothesis | `MusicConjectures/Chords/SidonLogProved.lean` |

The statements:

* `SparseHypergraph.IsLocallySparse.exists_indepSets_card_ge`: edges of 4 vertices, linear, no
  3-cycle, at most `t³` edges through each vertex, `t ≥ 16`: an independent set of at least
  `(1 / (288 e)) (n / t) (log t)^(1/3)` vertices.
* `SparseHypergraph.exists_subset_card_ge_of_linear`: the same for linear hypergraphs (3-cycles
  allowed), from `t ≥ 16⁴`, with `1 / (2304 e)`.
* `Finset.exists_isBabaiSosSidon_mul_log_le_of_card`: every finite abelian group of order
  `n ≥ 65536^60` has a Sidon set of at least `(1 / (165888 e)) (n log n)^(1/3)` elements.

For edges of any size `s ≥ 2`, the case with no 3-cycle is proved too, in files beside the
first ones (`UniformSparseUpper.lean`, `UniformSparseWeights.lean`, `UniformSparseLower.lean`,
`UniformSparseIndep.lean`, namespace `UniformSparse`). The lemmas around one vertex are shared:
they are stated for `SparseHypergraph.IsCycleFree` (linear, no 3-cycle, edges of any sizes).

* `UniformSparse.exists_indepSets_card_ge_of_cycleFree`: edges of `s ≥ 2` vertices, linear, no 3-cycle, at
  most `t^(s−1)` edges through each vertex, `t ≥ 16` and `s² 2^s log t ≤ t`: an independent set
  of at least `c (n / t) (log t)^(1/(s−1))` vertices, `c = 1 / (16 e s² 2^s (s + 2))`. For
  `s = 2` this is a graph with no triangle and degrees at most `t`.

There the exponent is `∑ (s − k) δ^(s−k) |∂ₖ I|` over `2 ≤ k < s`, a part of `j` vertices on an
edge counts for `δ^(s−1−j)`, and point 10 is used with `K = s² 2^s` (each of the fewer than `s`
terms of the cost of a part is at most `s 2^s` times what the part counts for) and `ρ = 2e`. The
second sampling, which removes the 3-cycles of a linear hypergraph, is in Lean for edges of 4
vertices only.

The Lean proof takes two shortcuts with respect to the points above, and its constants are its
own:

* Points 6 to 8 use only that what a set `T` of neighbours of `v` adds to the exponent is a sum
  over the edges through `v` (each new pair or triple inside an edge lies on one of them), not
  the explicit values `u`, `φ`: the factor of a part `S` on an edge is
  `exp(−(Z(J ∪ S) − Z(J)))`, and with `v` it is `0` for the whole edge and otherwise at least
  the same factor times `exp(−ψ(|S|))`, `ψ(s) = 2δ² s + δ C(s, 2)`.
* Point 10 is used with `K = 3` and `ρ = 2e`, so the average of `X_v` is at least
  `log A / (48 e)` with `A = t`, and `δ = (log t)^(1/3) / t`.
* The second sampling takes the rate `1 / (2 s³)` with `s = t^(1/4)`: at most `16 n t⁶` 3-cycles,
  each on 9 vertices; the part kept has at least `n / (4 s³)` vertices of degree at most `s³`,
  and the theorem without 3-cycles applies with `s` in place of `t`.

## Sources

* J. Verstraëte, C. Wilson, *Independent sets in hypergraphs*, arXiv:2409.19908: Theorem 1,
  p. 2 (the statement, with constants in the limit of large degree); section 3, pp. 4–8 (the
  weights, the quantity `X_v`, Claims 1–5); the last remark of section 4, p. 9 (linear
  hypergraphs by sampling).
* R. A. Duke, H. Lefmann, V. Rödl, *On uncrowded hypergraphs*, Random Structures Algorithms 6
  (1995), 209–212: Theorem 2, p. 210, and its proof by sampling, pp. 210–211.
* M. Ajtai, J. Komlós, J. Pintz, J. Spencer, E. Szemerédi, *Extremal uncrowded hypergraphs*,
  J. Combin. Theory Ser. A 32 (1982), 321–335 (the first proof, for hypergraphs without cycles
  of length 2, 3 or 4).
* J. B. Shearer, *On the independence number of sparse graphs*, Random Structures Algorithms 7
  (1995), 269–271 (the method, for graphs).
* Y. Caro, Zs. Tuza, *Improved lower bounds on k-independence*, J. Graph Theory 15 (1991),
  99–107 (bounds of the kind of point 4).
