module

public import Cui.A11.PrefixTable

/-!
# Marginals and the additive count table

Summing a row difference uses the whole alphabet, including vacant labels.
Only the size of the opposite alphabet is cancelled in the field.
-/

@[expose] public section

namespace A11.Sync
open Prefix Classical Finset

variable {J K : Type*} [Field K] [Fintype J]
    {Y : J → ℕ} {y : J} {p q t v : ℕ}

theorem table_swap (K : Type*) [Field K] (Y : J → ℕ) (y : J) (p q t v i j : ℕ) :
    table K Y y p q t v i j = table K Y y q p v t j i := by
  unfold table
  congr 1
  ext z
  simp [and_comm]

theorem marginal_sum (K : Type*) [Field K] (Y : J → ℕ) (y : J) (p q t v i : ℕ)
    (hq : 0 < q) :
    marginal K Y y p q t v i = ∑ j ∈ range q, table K Y y p q t v i j := by
  let d := fun z => Y z / q^v % q
  have hm : ∀ z ∈ (univ : Finset J), d z ∈ range q :=
    fun z _ => mem_range.mpr (Nat.mod_lt _ hq)
  unfold marginal table size total
  rw [← sum_fiberwise_of_maps_to (g := d) hm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases e : Y z / q^v % q = j <;> by_cases h : Y z / p^t % p = i <;>
    by_cases m : z ∈ piece Y p t y <;> by_cases n : z ∈ piece Y q v y <;>
    simp [d, e, h, m, n]

/-- If the p marginal is constant, every fixed-q slice of the additive
table is constant in the p digit as well. -/
theorem uniform_table (nq : (q : K) ≠ 0)
    (add : ∀ i i' j j' : ℕ, i < p → i' < p → j < q → j' < q →
      table K Y y p q t v i j - table K Y y p q t v i' j =
      table K Y y p q t v i j' - table K Y y p q t v i' j')
    (unif : ∀ i i' : ℕ, i < p → i' < p →
      marginal K Y y p q t v i = marginal K Y y p q t v i')
    (i i' j : ℕ) (hi : i < p) (hi' : i' < p) (hj : j < q) :
    table K Y y p q t v i j = table K Y y p q t v i' j := by
  have hq : 0 < q := (Nat.zero_le _).trans_lt hj
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ nq
  calc
    _ = ∑ _k ∈ range q, (table K Y y p q t v i j - table K Y y p q t v i' j) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    _ = ∑ k ∈ range q, (table K Y y p q t v i k - table K Y y p q t v i' k) :=
      sum_congr rfl fun k hk => add i i' j k hi hi' hj (mem_range.mp hk)
    _ = _ := by
      rw [sum_sub_distrib, ← marginal_sum K Y y p q t v i hq,
        ← marginal_sum K Y y p q t v i' hq, unif i i' hi hi', sub_self, mul_zero]

end A11.Sync
