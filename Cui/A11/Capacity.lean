module

public import Cui.Triple.Nonstar

/-! Lower bound from parity alone, allowing arbitrary behaviour off J. -/

@[expose] public section

namespace A11
open TriplePriority.Nonstar Finset

variable {α : Type*} {p : ℕ}

/-- At a balanced level every odd node has p odd children. At any other
level we keep just one odd child. The leaves need not be singletons. -/
theorem parity_capacity (s : Finset α) (d : ℕ → α → Fin p)
    (odd : s.card % 2 = 1) (J : Finset ℕ)
    (balanced : ∀ i ∈ J, Balanced s d i) : p ^ J.card ≤ s.card := by
  classical
  have aux (n i : ℕ) (S : Finset ℕ)
      (sub : S ⊆ J) (bounds : ∀ j ∈ S, i ≤ j ∧ j < i+n)
      (x : α) (hx : x ∈ s) (ho : (node s d i x).card % 2 = 1) :
      p ^ S.card ≤ (node s d i x).card := by
    induction n generalizing i S x with
    | zero =>
      have e : S = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => by
        have := bounds j hj
        omega
      rw [e, card_empty, pow_zero]
      omega
    | succ n ih =>
      have step (k : Fin p) (hk : (child s d i x k).card % 2 = 1) :
          p ^ (S.erase i).card ≤ (child s d i x k).card := by
        obtain ⟨y,hy,hy'⟩ := child_witness hk
        rw [← next_node hy'] at hk ⊢
        refine ih (i+1) (S.erase i) ((erase_subset ..).trans sub) ?_ y hy hk
        intro j hj
        obtain ⟨hne,hmem⟩ := mem_erase.mp hj
        have := bounds j hmem
        omega
      by_cases hi : i ∈ S
      · have le := sum_le_sum (s := (univ : Finset (Fin p)))
          (fun k _ => step k (all_odd hx ho (balanced i (sub hi)) k))
        rw [child_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
          ← pow_succ', card_erase_add_one hi] at le
        exact le
      obtain ⟨k,hk⟩ := odd_child ho
      have le := step k hk
      rw [erase_eq_of_notMem hi] at le
      exact le.trans (card_le_card (filter_subset ..))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
  have h := aux (J.sup id + 1) 0 J (Subset.refl _) (fun j hj =>
    ⟨Nat.zero_le _, by simpa using Nat.lt_succ_of_le (le_sup (f := id) hj)⟩)
    x hx (by simpa using odd)
  simpa using h

end A11
