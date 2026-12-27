module

public import MusicConjectures.Paths.Data.SquareLoopFive
public import MusicConjectures.Paths.FairSquaresTables

/-!
# Fair traversals for every generating set of the groups of order `5 p`, `p < 5000`

Gillibert's question (`notes/problems/gillibert-fair-traversal.md`, "Joins that need no count") for
the non-abelian groups of order `5 p`, `p` prime. The tables of `Data/SquareLoopFive.lean`, found by
`scripts/fair_pq_join.py`, have loops made of squares over all the cosets for the 146 primes
`p < 5000` that are `1` modulo `5` and have `5 p > 2000`; the kernel tests them here
(`FairSquaresTables.lean`). The smaller orders are in `FairOrderPQSmall.lean`.

* `fair_order_five_mul_prime_of_lt`: every set that generates a non-abelian group of order `5 p`,
  `5 < p < 5000` prime, gives a Cayley graph with a nonempty list of Hamiltonian paths using every
  edge equally often.

Ours (no source): the statement, the tables and the proofs.
-/

@[expose] public section

namespace FairOrderPQ

open Finset

namespace Five

open SquareLoopFive

/-- All the tables. -/
def tables : List (List (ℕ × List (ℕ × List ℕ))) :=
  [loops1, loops2, loops3, loops4, loops5, loops6, loops7, loops8, loops9, loops10, loops11,
    loops12, loops13]

theorem loops1_ok : loops1.all (loopTableOk 5 start) = true := by decide +kernel
theorem loops2_ok : loops2.all (loopTableOk 5 start) = true := by decide +kernel
theorem loops3_ok : loops3.all (loopTableOk 5 start) = true := by decide +kernel
theorem loops4_ok : loops4.all (loopTableOk 5 start) = true := by decide +kernel
theorem loops5_ok : loops5.all (loopTableOk 5 start) = true := by decide +kernel
theorem loops6_ok : loops6.all (loopTableOk 5 start) = true := by decide +kernel
theorem loops7_ok : loops7.all (loopTableOk 5 start) = true := by decide +kernel
theorem loops8_ok : loops8.all (loopTableOk 5 start) = true := by decide +kernel
theorem loops9_ok : loops9.all (loopTableOk 5 start) = true := by decide +kernel
theorem loops10_ok : loops10.all (loopTableOk 5 start) = true := by decide +kernel
theorem loops11_ok : loops11.all (loopTableOk 5 start) = true := by decide +kernel
theorem loops12_ok : loops12.all (loopTableOk 5 start) = true := by decide +kernel
theorem loops13_ok : loops13.all (loopTableOk 5 start) = true := by decide +kernel

/-- Every table passes the test. -/
theorem tables_ok : ∀ l ∈ tables, l.all (loopTableOk 5 start) = true := by
  simp only [tables, List.forall_mem_cons]
  exact ⟨loops1_ok, loops2_ok, loops3_ok, loops4_ok, loops5_ok, loops6_ok, loops7_ok, loops8_ok,
    loops9_ok, loops10_ok, loops11_ok, loops12_ok, loops13_ok, by simp⟩

/-- The tables leave out no prime. -/
theorem tables_complete : primesOk 5 400 5000 tables = true := by decide +kernel

end Five

/-- **Fair traversals for the groups of order `5 p`, `5 < p < 5000` prime.** Let `G` be a
non-abelian group of order `5 p`, `5 < p < 5000` a prime, and `S` any set that generates `G`.
Then `mulCayley S` has a nonempty list of Hamiltonian paths that use every edge the same positive
number of times. -/
theorem fair_order_five_mul_prime_of_lt {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p : ℕ}
    (hp : p.Prime) (hqp : 5 < p) (hlt : p < 5000) (hG : Fintype.card G = 5 * p)
    (hnc : ¬ ∀ a b : G, a * b = b * a) (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k :=
  fair_order_pq_of_tables (by decide) (by norm_num) Five.tables_ok Five.tables_complete
    (by norm_num) hp hqp hlt hG hnc S hS

end FairOrderPQ
