module

public import MusicConjectures.Paths.Data.SquareLoopEleven
public import MusicConjectures.Paths.FairSquaresTables

/-!
# Fair traversals for every generating set of the groups of order `11 p`, `p < 2000`

Gillibert's question (`notes/problems/gillibert-fair-traversal.md`, "Joins that need no count") for
the non-abelian groups of order `11 p`, `p` prime. The tables of `Data/SquareLoopEleven.lean`, found by
`scripts/fair_pq_join.py`, have loops made of squares over all the cosets for the 23 primes
`p < 2000` that are `1` modulo `11` and have `11 p > 2000`; the kernel tests them here
(`FairSquaresTables.lean`). The smaller orders are in `FairOrderPQSmall.lean`.

* `fair_order_eleven_mul_prime_of_lt`: every set that generates a non-abelian group of order `11 p`,
  `11 < p < 2000` prime, gives a Cayley graph with a nonempty list of Hamiltonian paths using every
  edge equally often.

Ours (no source): the statement, the tables and the proofs.
-/

@[expose] public section

namespace FairOrderPQ

open Finset

namespace Eleven

open SquareLoopEleven

/-- All the tables. -/
def tables : List (List (ℕ × List (ℕ × List ℕ))) :=
  [loops1, loops2]

theorem loops1_ok : loops1.all (loopTableOk 11 start) = true := by decide +kernel
theorem loops2_ok : loops2.all (loopTableOk 11 start) = true := by decide +kernel

/-- Every table passes the test. -/
theorem tables_ok : ∀ l ∈ tables, l.all (loopTableOk 11 start) = true := by
  simp only [tables, List.forall_mem_cons]
  exact ⟨loops1_ok, loops2_ok, by simp⟩

/-- The tables leave out no prime. -/
theorem tables_complete : primesOk 11 181 2000 tables = true := by decide +kernel

end Eleven

/-- **Fair traversals for the groups of order `11 p`, `11 < p < 2000` prime.** Let `G` be a
non-abelian group of order `11 p`, `11 < p < 2000` a prime, and `S` any set that generates `G`.
Then `mulCayley S` has a nonempty list of Hamiltonian paths that use every edge the same positive
number of times. -/
theorem fair_order_eleven_mul_prime_of_lt {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p : ℕ}
    (hp : p.Prime) (hqp : 11 < p) (hlt : p < 2000) (hG : Fintype.card G = 11 * p)
    (hnc : ¬ ∀ a b : G, a * b = b * a) (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k :=
  fair_order_pq_of_tables (by decide) (by norm_num) Eleven.tables_ok Eleven.tables_complete
    (by norm_num) hp hqp hlt hG hnc S hS

end FairOrderPQ
