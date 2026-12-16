# Schur rings over the finite cyclic groups

**Aim.** A Lean proof of the classification of K. H. Leung and S. H. Man: a Schur ring over a finite
cyclic group is trivial, an orbit ring, a tensor product, or a wedge product (generalised wreath
product) of smaller ones. Stated in A. Misseldine, "Counting Schur rings over cyclic groups",
arXiv:1508.03757, Theorem 3.3, p. 10, and, split by the radical, in S. Evdokimov and I. Ponomarenko,
"Schurity of S-rings over a cyclic group and generalized wreath product of permutation groups",
arXiv:1012.5393, Theorem 4.1, p. 12.

**Words.** The *basic sets* of a Schur ring are the parts of its partition. An *A-set* is a union of
basic sets, an *A-subgroup* a subgroup that is an A-set. The *radical* of a set is the group of
elements that keep it when they multiply it.

## In Lean

| Result | Where |
|---|---|
| Prime order: every Schur ring is an orbit ring | `KnownResultsPaperLib/Algebra/SchurRing/CyclicPrime.lean`, `isOrbit_of_card_prime` |
| Automorphisms permute the basic sets; two elements of the same order in one basic set are exchanged by an automorphism that keeps it | same file |
| Schur's theorem on `p`-th powers, for `p` dividing the order | `KnownResultsPaperLib/Algebra/SchurRing/PrimePowerMap.lean`, `card_pow_eq_modEq` |
| Primitive rings over a cyclic group of composite order are trivial (it contains step 1 below) | `KnownResultsPaperLib/Algebra/SchurRing/CyclicPrimitive.lean`, `isTrivial_of_primitive_of_not_prime` |
| Dense rings (every subgroup is an A-subgroup): each basic set is one orbit of the automorphisms that keep it | `KnownResultsPaperLib/Algebra/SchurRing/CyclicDense.lean`, `mem_basicSet_iff_of_isDense` |
| The number of nonzero terms of a vanishing sum of `p ^ r`-th roots of unity is a multiple of `p` | `KnownResults/NumberTheory/ShortCyclotomicSum.lean`, `IsPrimitiveRoot.dvd_card_of_sum_eq_zero` |
| The sum of the primitive roots of unity over a free orbit is not zero, and two free orbits of one group with the same sum are equal (Proposition 2.10 below) | `KnownResults/NumberTheory/OrbitSum.lean`, `ZMod.orbitSum_ne_zero`, `ZMod.mem_of_orbitSum_eq` |
| Dense rings, `x` and `y` of coprime orders: an automorphism that keeps the basic set of `x * y` keeps that of `x`; being a union of cosets of the group of order `q` passes from `x * y` to `x`, and back when `q ^ 2` divides the order of `x` and `q` is prime to the number of units modulo that of `y` | `KnownResultsPaperLib/Algebra/SchurRing/CyclicCoprime.lean` |
| **Dense rings, any order**: the orbit ring of a group of automorphisms, or a wedge product | `KnownResultsPaperLib/Algebra/SchurRing/CyclicDenseOrbit.lean`, `isOrbit_or_isWedgeProduct_of_isDense`; with `CyclicFree.lean`, `CyclicCharacter.lean` and `CyclicWedge.lean` |
| A ring that is trivial on a subgroup `H ≠ 1` of composite order is trivial, a tensor product or a wedge product | `KnownResultsPaperLib/Algebra/SchurRing/CyclicTrivialSplit.lean`, `IsTrivialOn.isTrivial_or_isTensorProduct_or_isWedgeProduct`; with `CyclicTrivialSubgroup.lean` |
| Rings with an A-subgroup of order 2, when the squares of a basic set of elements of order 8 times an odd number are periodic and the set is not: an A-subgroup of odd order contains the eighth powers | `KnownResultsPaperLib/Algebra/SchurRing/CyclicEight.lean`, `exists_odd_of_eight`; with `CyclicPeriodic.lean` |
| Rings that are not dense, when every A-subgroup other than `1` contains one of prime order: wedge products | `KnownResultsPaperLib/Algebra/SchurRing/CyclicNonDense.lean`, `isWedgeProduct_of_not_isDense` |
| **The classification**: every Schur ring over a finite cyclic group, in characteristic 0, is trivial, an orbit ring, a tensor product or a wedge product | `KnownResultsPaperLib/Algebra/SchurRing/CyclicClassification.lean`, `isTraditional_of_isCyclic` |
| Arc-transitive circulants: complete, an orbit of automorphisms, a tensor product, or a lexicographic product by an empty digraph | `KnownResultsPaperLib/Combinatorics/ArcTransitiveCirculant.lean`, `Digraph.isArcTransitive_cayley_iff_of_isCyclic`; with `KnownResultsPaperLib/Algebra/SchurRing/PermGroup.lean` |
| Kovács's sharper statement: complete, normal, a tensor product with a complete digraph on more than 3 vertices, or a lexicographic product by an empty digraph | `KnownResultsPaperLib/Combinatorics/NormalCirculant.lean`, `Digraph.isArcTransitive_cayley_iff_kovacs`; the normal case rests on `KnownResults/RingTheory/ZMod/DifferencesUpToMultipliers.lean` |
| The list of all the connected arc-transitive circulants | `KnownResultsPaperLib/Combinatorics/CirculantList.lean`, `Digraph.isArcTransitive_cayley_iff_isListedCirculant` |

## Checked by computer

All Schur rings on 2 to 32 degrees were listed (Python, not committed). On each of them the
classification holds, and the radical of the basic set of a generator decides: it is not trivial
exactly for the wedge products, and when it is trivial the ring is trivial, an orbit ring or a tensor
product.

## A direct proof for powers of an odd prime (on paper; step 1 is in Lean)

Let `G` be cyclic of order `p^k`, `P` its subgroup of order `p`, `x` a generator, `X` its basic set
and `H` the automorphisms that keep `X`. The generators in `X` are the orbit `Hx`. For an A-set `D`,
let `D[p]` be the set of elements that are the `p`-th power of a number of elements of `D` not
divisible by `p`: it is an A-set, inside the subgroup `G^p`.

**1. Primitive rings.** If `k ≥ 2` and the only A-subgroups are `1` and `G`, the ring is trivial.
For a basic set `Y ≠ {1}`, `Y[p]` generates an A-subgroup of `G^p`, so `Y[p] ⊆ {1}` and the part of
`Y` outside `P` is a union of `P`-cosets. The radical of `Y` is an A-subgroup, so it is trivial, and
`Y` meets `P`. All elements of `P` but `1` have the same order, so all these `Y` are images of one
another: `r` sets with `b` elements in `P` and `a` outside, `a ≥ p` and `b ≤ p − 1`. In the product of
`Y` and its inverse, an element of `P` has a coefficient at least `a`, and so has every element but
`1`, which has `a + b`. Counting, `(a + b)² ≥ (a + b) + r (a + b) a`, so `b − 1 ≥ (r − 1) a`, and
`r = 1`. This needs only that `p²` divides the order of the cyclic group.

**2. `p` does not divide the order of `H`.** Then two elements of `Hx` with the same `p`-th power are
equal, so `x^p ∈ X[p]`, `G^p` is an A-subgroup and `X = Hx`. Let `B` be the basic set of `x^p`; it is
inside `X[p] = Hx^p`. The number of ways to write `x^(1+p)` as a product of an element of `B` and an
element of `X` is the same for its images by `H`. Only `x^p · x` can occur, since `H` is faithful
modulo `p`; so `H` keeps `B`, and `B = Hx^p`. Going down the layers, the ring is the orbit ring of
`H`.

**3. `p` divides the order of `H`.** Then `Hx` is a union of `P`-cosets. Let `U` be the largest proper
A-subgroup.

- If `U` has index `p`, then `X = Hx`, the radical `L` of `X` is an A-subgroup with `P ≤ L ≤ U`, and
  the ring is a wedge product.
- Otherwise the quotient by `U` is primitive, so trivial by 1. If `U = 1` the ring is trivial. If not,
  the image of `X` is everything but `1`, so `H` maps onto the automorphisms of `G/U`. The
  automorphisms of `G` form a cyclic group, so `H` is all of them: `X` is a union of layers, each of
  order at least `p²`, and `P` is in its radical. Every basic set outside `U` contains a generator, so
  it is an image of `X`, and the ring is a wedge product.

## The general route

Leung and Man's proof covers every order, so it is the one the Lean follows.

- **Dense rings** ("On Schur rings over cyclic groups, II", J. Algebra 183 (1996) 273–285). Each
  basic set is an orbit (Proposition 2.2). The sum of the `n`-th roots of unity over an orbit is zero
  exactly when the orbit is a union of cosets of a subgroup of prime order (Proposition 2.10). From
  this, the basic set `D` of a generator decides: if `D` is such a union, the ring is a wedge product
  (Theorem 3.4); if not, it is an orbit ring (Theorem 3.6).
- **The other rings** ("On Schur rings over cyclic groups", Israel J. Math. 106 (1998)): a tensor
  factor of rank 2 (Theorems 3.4 and 3.5) or a wedge product (Corollary 4.3, Theorem 4.5).

## Left

Nothing for the classification itself, nor for Theorems 1 and 4 of Kovács on arc-transitive circulants.
A possible next step: Schur rings over dihedral groups.

**With reflections.** No classification of all the arc-transitive Cayley graphs of dihedral groups is
known. The case of three reflections, which contains the triad graphs, is proved:
`KnownResults/Combinatorics/Graph/ArcTransitiveHaar.lean`, after D. Marušič and T. Pisanski, Croat.
Chem. Acta 73 (2000) 969–981. The case of four reflections, for chords of four notes, is I. Kovács,
B. Kuzman, A. Malnič, "On non-normal arc-transitive 4-valent dihedrants", Acta Math. Sinica (English
Series) 26 (2010) 1485–1498, Theorem 1.1, pp. 1486–1487: not written.
