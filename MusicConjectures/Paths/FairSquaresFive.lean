module

public import MusicConjectures.Paths.Data.SquareTreeData
public import MusicConjectures.Paths.FairSquaresCheck
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Fair traversals for every generating set of the groups of order `5 p`, `p < 5000`, `p ≡ 1` mod 3

Gillibert's question (`notes/problems/gillibert-fair-traversal.md`, "Joins that need no count") for
the non-abelian groups of order `5 p`. `FairFewSteps.lean` gives fair traversals from trees of
squares over all the cosets, and such a tree has `(p - 1) / 3` squares: it can exist only when `p`
is `1` modulo `3`. The tables of `Data/SquareTreeData.lean`, found by `scripts/fair_pq_join.py`, have
the trees for the 80 primes `p < 5000` that are `1` modulo `3` and modulo `5`, from `31` on; the
kernel tests them here (`tableOk`).

* `hasSquareLoop_five`: the trees.
* `fair_order_five_mul_prime`: every set that generates a non-abelian group of order `5 p`, `p < 5000`
  prime and `1` modulo `3`, gives a Cayley graph with a nonempty list of Hamiltonian paths using
  every edge equally often. The primes that are `2` modulo `3` are in `FairSquaresFiveAll.lean`.

Ours (no source): the statements, the tables and the proofs.
-/

@[expose] public section

namespace FairOrderPQ

open Finset SquareTreeData

/-- All the tables. -/
def squareTables : List (List (ℕ × List (ℕ × List ℕ))) :=
  [trees1, trees2, trees3, trees4, trees5, trees6, trees7]

theorem trees1_ok : (trees1.all fun a => tableOk a.1 5 (treeOk a.1 5) a.2) = true := by decide +kernel
theorem trees2_ok : (trees2.all fun a => tableOk a.1 5 (treeOk a.1 5) a.2) = true := by decide +kernel
theorem trees3_ok : (trees3.all fun a => tableOk a.1 5 (treeOk a.1 5) a.2) = true := by decide +kernel
theorem trees4_ok : (trees4.all fun a => tableOk a.1 5 (treeOk a.1 5) a.2) = true := by decide +kernel
theorem trees5_ok : (trees5.all fun a => tableOk a.1 5 (treeOk a.1 5) a.2) = true := by decide +kernel
theorem trees6_ok : (trees6.all fun a => tableOk a.1 5 (treeOk a.1 5) a.2) = true := by decide +kernel
theorem trees7_ok : (trees7.all fun a => tableOk a.1 5 (treeOk a.1 5) a.2) = true := by decide +kernel

/-- Every table passes the test. -/
theorem squareTables_ok : ∀ l ∈ squareTables, ∀ a ∈ l, tableOk a.1 5 (treeOk a.1 5) a.2 = true := by
  simp only [squareTables, List.forall_mem_cons, ← List.all_eq_true]
  exact ⟨trees1_ok, trees2_ok, trees3_ok, trees4_ok, trees5_ok, trees6_ok, trees7_ok, by simp⟩

/-- The tables leave out no prime: a number below `5000` that is `1` modulo `3` and modulo `5` is
`1`, has a divisor `d` with `2 ≤ d < 71` other than itself, or has a table. -/
theorem squareTables_complete : ((List.range 5000).all fun p => !(p % 3 == 1) || !(p % 5 == 1) ||
    p == 1 || ((List.range 71).any fun d => Nat.blt 1 d && Nat.blt d p && p % d == 0) ||
      squareTables.any fun l => l.any fun a => a.1 == p) = true := by
  decide +kernel

/-- A residue of order `5` modulo `p` makes `p` a number that is `1` modulo `5`. -/
theorem mod_five_of_pow_eq_one {p : ℕ} (hp : p.Prime) {r : ZMod p} (hr1 : r ≠ 1) (hr : r ^ 5 = 1) :
    p % 5 = 1 := by
  have hp' : Fact p.Prime := ⟨hp⟩
  have h0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at hr
    exact zero_ne_one hr
  have h1 : 5 ∣ p - 1 := by
    rw [← orderOf_eq_prime hr hr1 (hp := ⟨Nat.prime_five⟩)]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)
  have := hp.two_le
  omega

/-- **Trees of squares for `q = 5`.** For a prime `p < 5000` that is `1` modulo `3`, and `r ≠ 1` with
`r ^ 5 = 1` modulo `p`, there is a tree of squares over all the cosets, for `r` or for `r⁻¹`. -/
theorem hasSquareLoop_five {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hlt : p < 5000) (r : ZMod p)
    (hr1 : r ≠ 1) (hr : r ^ 5 = 1) : HasSquareLoop p 5 r ∨ HasSquareLoop p 5 r⁻¹ := by
  have hp' : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hp5 := mod_five_of_pow_eq_one hp hr1 hr
  have h := List.all_eq_true.1 squareTables_complete p (List.mem_range.2 hlt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq, List.any_eq_true,
    Bool.and_eq_true, Nat.blt_eq, hp3, hp5, ne_eq, not_true_eq_false, false_or, hp.ne_one] at h
  rcases h with ⟨d, -, ⟨h1, h2⟩, h3⟩ | ⟨l, hl, a, ha, rfl⟩
  · rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h3) with rfl | rfl <;> omega
  · exact hasSquareLoop_of_tableOk Nat.prime_five
      (fun _ _ h1 h2 h3 => hasSquareLoop_of_treeOk hp2 (by decide) (by norm_num) h1 h2 h3)
      (squareTables_ok l hl a ha) r hr1 hr

/-- **Fair traversals for the groups of order `5 p`, `p < 5000` and `p ≡ 1` modulo `3`.** Let `G` be a
non-abelian group of order `5 p`, `p < 5000` a prime that is `1` modulo `3`, and `S` any set that
generates `G`. Then `mulCayley S` has a nonempty list of Hamiltonian paths that use every edge the
same positive number of times. -/
theorem fair_order_five_mul_prime {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p : ℕ}
    (hp : p.Prime) (hp3 : p % 3 = 1) (hlt : p < 5000) (hG : Fintype.card G = 5 * p)
    (hnc : ¬ ∀ a b : G, a * b = b * a) (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  have h5 : 5 < p := by
    have := hp.two_le
    by_contra h
    obtain rfl : p = 4 := by omega
    exact absurd hp (by decide)
  exact fair_order_pq_of_squareLoops hp Nat.prime_five h5 (by norm_num) (hG.trans (mul_comm _ _))
    hnc S hS (hasSquareLoop_five hp hp3 hlt)

end FairOrderPQ
