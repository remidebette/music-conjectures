module

public import MusicConjectures.Paths.Data.SquareLoopSeven
public import MusicConjectures.Paths.FairSquaresTables

/-!
# Fair traversals for every generating set of the groups of order `7 p`, `p < 3000`

Gillibert's question (`notes/problems/gillibert-fair-traversal.md`, "Joins that need no count") for
the non-abelian groups of order `7 p`, `p` prime. The tables of `Data/SquareLoopSeven.lean`, found by
`scripts/fair_pq_join.py`, have loops made of squares over all the cosets for the 61 primes
`p < 3000` that are `1` modulo `7` and have `7 p > 2000`; the kernel tests them here
(`FairSquaresTables.lean`). The smaller orders are in `FairOrderPQSmall.lean`.

* `fair_order_seven_mul_prime_of_lt`: every set that generates a non-abelian group of order `7 p`,
  `7 < p < 3000` prime, gives a Cayley graph with a nonempty list of Hamiltonian paths using every
  edge equally often.

Ours (no source): the statement, the tables and the proofs.
-/

@[expose] public section

namespace FairOrderPQ

open Finset

namespace Seven

open SquareLoopSeven

/-- All the tables. -/
def tables : List (List (ℕ × List (ℕ × List ℕ))) :=
  [loops1, loops2, loops3, loops4, loops5, loops6]

theorem loops1_ok : loops1.all (loopTableOk 7 start) = true := by decide +kernel
theorem loops2_ok : loops2.all (loopTableOk 7 start) = true := by decide +kernel
theorem loops3_ok : loops3.all (loopTableOk 7 start) = true := by decide +kernel
theorem loops4_ok : loops4.all (loopTableOk 7 start) = true := by decide +kernel
theorem loops5_ok : loops5.all (loopTableOk 7 start) = true := by decide +kernel
theorem loops6_ok : loops6.all (loopTableOk 7 start) = true := by decide +kernel

/-- Every table passes the test. -/
theorem tables_ok : ∀ l ∈ tables, l.all (loopTableOk 7 start) = true := by
  simp only [tables, List.forall_mem_cons]
  exact ⟨loops1_ok, loops2_ok, loops3_ok, loops4_ok, loops5_ok, loops6_ok, by simp⟩

/-- The tables leave out no prime. -/
theorem tables_complete : primesOk 7 285 3000 tables = true := by decide +kernel

end Seven

/-- **Fair traversals for the groups of order `7 p`, `7 < p < 3000` prime.** Let `G` be a
non-abelian group of order `7 p`, `7 < p < 3000` a prime, and `S` any set that generates `G`.
Then `mulCayley S` has a nonempty list of Hamiltonian paths that use every edge the same positive
number of times. -/
theorem fair_order_seven_mul_prime_of_lt {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p : ℕ}
    (hp : p.Prime) (hqp : 7 < p) (hlt : p < 3000) (hG : Fintype.card G = 7 * p)
    (hnc : ¬ ∀ a b : G, a * b = b * a) (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k :=
  fair_order_pq_of_tables (by decide) (by norm_num) Seven.tables_ok Seven.tables_complete
    (by norm_num) hp hqp hlt hG hnc S hS

end FairOrderPQ
