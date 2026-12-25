module

public import KnownResults.Combinatorics.Graph.CutBlocksData
public import KnownResults.Combinatorics.Graph.CutRangeData
public import KnownResults.Combinatorics.Graph.CutSmallCheck
public import KnownResults.Combinatorics.Graph.CutTail
public import KnownResults.Combinatorics.Graph.HaarCovering

/-!
# Every connected cyclic Haar graph is Hamiltonian

* `CyclicCut.hasManyCuts`: the count of cyclic permutations that `HaarCovering.lean` needs. The kernel checks
  the moduli below 2000 by a recurrence, and those up to `1201²` by reduced fractions in short intervals;
  from `1200²` on, a written estimate does.
* **`SimpleGraph.isHamiltonian_cyclicHaar_of_connected`**: a connected cyclic Haar graph on `ZMod n`, for any
  `n ≥ 2` and any set of offsets, has a Hamilton cycle.

**Source.** J. Chen, J. Ou, Y.-L. Qin, B. Xia and K. Yuan, "Hamilton cycles in generalized dihedral
Cayley graphs and digraphs", preprint, [arXiv:1810.13311](https://arxiv.org/abs/1810.13311) (v3),
Theorem 4.2, pp. 17–18 (generalized dihedral groups of abelian groups of odd order) and Proposition 3.2,
p. 5. For even `n`: B. Alspach, C. C. Chen and M. Dean, Ars Math. Contemp. 3 (2010), Theorem 1.8, p. 31.
The proof here treats odd and even `n` together.
-/

@[expose] public section

/-- **For every modulus from 3 on, one of three successive shifts has many cuts.** -/
theorem CyclicCut.hasManyCuts : HasManyCuts := by
  refine hasManyCuts_of_cutCount fun m hm a => ?_
  rcases Nat.lt_or_ge m 2000 with h1 | h1
  · exact enough_of_lt_2000 hm h1 a
  rcases Nat.lt_or_ge m 23328 with h2 | h2
  · exact enough_of_le_23327 h1 (by omega) a
  rcases Nat.lt_or_ge m 1440000 with h3 | h3
  · exact enough_of_range (by omega) (by omega) a
  · exact enough_of_large h3 a

/-- **Every connected cyclic Haar graph is Hamiltonian**, for every `n ≥ 2` and any set of offsets. -/
theorem SimpleGraph.isHamiltonian_cyclicHaar_of_connected {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {S : Set (ZMod n)} (hconn : (cyclicHaar S).Connected) : (cyclicHaar S).IsHamiltonian :=
  isHamiltonian_cyclicHaar_of_hasManyCuts CyclicCut.hasManyCuts hn hconn
