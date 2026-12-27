module

public import MusicConjectures.Paths.Data.SquareStartData
public import MusicConjectures.Paths.FairOrderPQSmall
public import MusicConjectures.Paths.FairSquaresFive
public import MusicConjectures.Paths.FairSquaresStart

/-!
# Fair traversals for every generating set of the groups of order `5 p`, `p < 5000`

Gillibert's question (`notes/problems/gillibert-fair-traversal.md`, "Joins that need no count") for
the non-abelian groups of order `5 p`, `p` prime. `FairSquaresFive.lean` has the primes that are `1`
modulo `3`, with trees of squares. For the others no tree reaches all the cosets, and the squares
are put on a loop that is not a tree (`FairSquaresStart.lean`): the word `SquareStartData.start` of
70 letters, five squares on 14 cosets, the same for every `p` and `r` here. The tables of
`Data/SquareStartData.lean`, found by `scripts/fair_pq_join.py`, have the squares to add for the 74
primes `400 < p < 5000` that are `2` modulo `3` and `1` modulo `5`; the kernel tests them here
(`grownOk`). The smaller primes are in `FairOrderPQSmall.lean`.

* `hasSquareLoop_five_of_two`: the loops over all the cosets.
* `fair_order_five_mul_prime_of_lt`: every set that generates a non-abelian group of order `5 p`,
  `5 < p < 5000` prime, gives a Cayley graph with a nonempty list of Hamiltonian paths using every edge
  equally often.

Ours (no source): the statements, the tables and the proofs.
-/

@[expose] public section

namespace FairOrderPQ

open Finset SquareStartData

/-- The test of an entry: five squares in the word, and the listed ones put on it. -/
def startTableOk (a : ℕ × List (ℕ × List ℕ)) : Bool := tableOk a.1 5 (grownOk a.1 5 5 start) a.2

/-- All the tables. -/
def startTables : List (List (ℕ × List (ℕ × List ℕ))) :=
  [grown1, grown2, grown3, grown4, grown5, grown6, grown7]

theorem grown1_ok : grown1.all startTableOk = true := by decide +kernel
theorem grown2_ok : grown2.all startTableOk = true := by decide +kernel
theorem grown3_ok : grown3.all startTableOk = true := by decide +kernel
theorem grown4_ok : grown4.all startTableOk = true := by decide +kernel
theorem grown5_ok : grown5.all startTableOk = true := by decide +kernel
theorem grown6_ok : grown6.all startTableOk = true := by decide +kernel
theorem grown7_ok : grown7.all startTableOk = true := by decide +kernel

/-- Every table passes the test. -/
theorem startTables_ok : ∀ l ∈ startTables, ∀ a ∈ l, startTableOk a = true := by
  simp only [startTables, List.forall_mem_cons, ← List.all_eq_true]
  exact ⟨grown1_ok, grown2_ok, grown3_ok, grown4_ok, grown5_ok, grown6_ok, grown7_ok, by simp⟩

/-- The tables leave out no prime: a number from `400` to `4999` that is `2` modulo `3` and `1` modulo
`5` has a divisor `d` with `2 ≤ d < 71`, or has a table. -/
theorem startTables_complete : ((List.range 5000).all fun p => Nat.blt p 400 || !(p % 3 == 2) ||
    !(p % 5 == 1) || ((List.range 71).any fun d => Nat.blt 1 d && p % d == 0) ||
      startTables.any fun l => l.any fun a => a.1 == p) = true := by
  decide +kernel

/-- **Loops over all the cosets for `q = 5` and `p ≡ 2` modulo `3`.** For such a prime `p`,
`400 ≤ p < 5000`, and `r ≠ 1` with `r ^ 5 = 1` modulo `p`, there is a loop made of `(p + 1) / 3`
squares over all the cosets, for `r` or for `r⁻¹`. -/
theorem hasSquareLoop_five_of_two {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2) (hle : 400 ≤ p)
    (hlt : p < 5000) (r : ZMod p) (hr1 : r ≠ 1) (hr : r ^ 5 = 1) :
    HasSquareLoop p 5 r ∨ HasSquareLoop p 5 r⁻¹ := by
  have hp' : Fact p.Prime := ⟨hp⟩
  have hp5 := mod_five_of_pow_eq_one hp hr1 hr
  have h := List.all_eq_true.1 startTables_complete p (List.mem_range.2 hlt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq, List.any_eq_true,
    Bool.and_eq_true, Nat.blt_eq, hp3, hp5, ne_eq, not_true_eq_false, or_false, not_lt.2 hle,
    false_or, List.mem_range] at h
  rcases h with ⟨d, h1, h2, h3⟩ | ⟨l, hl, a, ha, rfl⟩
  · rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h3) with rfl | rfl <;> omega
  · exact hasSquareLoop_of_tableOk Nat.prime_five
      (fun _ _ h1 h2 h3 => hasSquareLoop_of_grownOk (by decide) le_rfl (by omega) h1 h2 h3)
      (startTables_ok l hl a ha) r hr1 hr

/-- **Fair traversals for the groups of order `5 p`, `5 < p < 5000` prime.** Let `G` be a
non-abelian group of order `5 p`, `5 < p < 5000` a prime, and `S` any set that generates `G`. Then `mulCayley S` has
a nonempty list of Hamiltonian paths that use every edge the same positive number of times. -/
theorem fair_order_five_mul_prime_of_lt {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p : ℕ}
    (hp : p.Prime) (h5 : 5 < p) (hlt : p < 5000) (hG : Fintype.card G = 5 * p)
    (hnc : ¬ ∀ a b : G, a * b = b * a) (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  rcases Nat.lt_or_ge p 400 with h | h
  · exact fair_order_pq_of_lt_two_thousand hp Nat.prime_five h5 (by norm_num) (by omega)
      (hG.trans (mul_comm _ _)) hnc S hS
  have h3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h3 with h3 | h3 | h3
  · rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h3) with h4 | h4 <;> omega
  · exact fair_order_five_mul_prime hp h3 hlt hG hnc S hS
  · exact fair_order_pq_of_squareLoops hp Nat.prime_five h5 (by norm_num) (hG.trans (mul_comm _ _))
      hnc S hS (hasSquareLoop_five_of_two hp h3 h hlt)

end FairOrderPQ
