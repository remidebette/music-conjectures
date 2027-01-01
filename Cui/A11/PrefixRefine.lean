module

public import Cui.A11.PrefixMargin
public import Cui.A11.DigitTest

/-!
# From a uniform marginal to a uniform child

All slices here are taken at actual representatives. Empty cells still
take part in the digit equalities.
-/

@[expose] public section

namespace A11.Sync
open Prefix

variable {J K : Type*} [Fintype J] [Field K]
    {Y : J → ℕ} {y : J} {p q t v : ℕ}

omit [Fintype J] in
theorem part_center (Y : J → ℕ) (y : J) (p t : ℕ) (hp : p.Prime) :
    part Y y p t (dig Y p t y) = piece Y p (t+1) y := by
  ext z
  exact (next_iff hp).symm

theorem table_part (K : Type*) [Field K] (Y : J → ℕ) (y : J) (p q t v i j : ℕ) :
    table K Y y p q t v i j = size K (part Y y p t i ∩ part Y y q v j) := by
  unfold table
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, part, dig]
  exact and_and_and_comm

theorem marginal_part (K : Type*) [Field K] (Y : J → ℕ) (y : J) (p q t v i : ℕ) :
    marginal K Y y p q t v i = size K (part Y y p t i ∩ piece Y q v y) := by
  unfold marginal
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, part, dig]
  exact and_right_comm

theorem uniform_refine (hq : q.Prime) (nq : (q : K) ≠ 0)
    (add : ∀ i i' j j' : ℕ, i < p → i' < p → j < q → j' < q →
      table K Y y p q t v i j - table K Y y p q t v i' j =
      table K Y y p q t v i j' - table K Y y p q t v i' j')
    (unif : Uniform K Y y p q t v) : Uniform K Y y p q t (v+1) := by
  intro i hi i' hi'
  have e := uniform_table nq add (by
    intro a b ha hb
    rw [marginal_part, marginal_part]
    exact unif a ha b hb) i i' (dig Y q v y) hi hi' (Nat.mod_lt _ hq.pos)
  rw [table_part, table_part, part_center Y y q v hq] at e
  exact e

theorem center_table (K : Type*) [Field K] (Y : J → ℕ) (y : J) (p q t v : ℕ)
    (hp : p.Prime) (hq : q.Prime) :
    table K Y y p q t v (dig Y p t y) (dig Y q v y) =
      size K (piece Y p (t+1) y ∩ piece Y q (v+1) y) := by
  rw [table_part, part_center Y y p t hp, part_center Y y q v hq]

end A11.Sync
