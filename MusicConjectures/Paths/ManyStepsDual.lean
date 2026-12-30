module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Dual weighting inequality for `≥ 54` classes in `N` and one class on the line

Formalizes the dual weighting step of `notes/problems/gillibert-fair-traversal.md` ("Many steps
in N: every p, with one class on the line"), complementing `BoardLoop.lean`, `BoardSwitching.lean`,
and `BoardPacking.lean`:

* `exists_small_subset`: for any nonnegative `f : α → ℝ` on a finite set `s` and any `k ≤ s.card`,
  there is a subset `t ⊆ s` of size `k` such that every `u ∈ t` satisfies
  `((s.card + 1 - k : ℕ) : ℝ) * f u ≤ ∑ v ∈ s, f v`.
  (In particular, for `k = 10` and `s.card = A ≥ 10`, the 10 smallest values satisfy
  `(A - 9) * f u ≤ ∑ f`.)
* `beta_ratio_le_forty_five`: for `p ≥ 218`, `q ≥ 5`, and `63 * β ≥ (q - 1) * (2 * p - 57)`,
  we have `(p * q - 1 - β) ≤ 45 * β`.
* `many_steps_dual_nonpos`: if `F : α → ℝ` on `A ≥ 54` classes (with `A ≤ (p - 1) / 2`) and
  `Y : ℝ` satisfy:
  - `q * (p - 1) * F u + (q - 1) * Y ≤ 0` for every `u`, and
  - for any `S` of size `10`, there exist `u, v ∈ S` such that
    `(p * q - 1 - β) * max (F u) (F v) + β * Y ≤ 0` (with `63 * β ≥ (q - 1) * (2 * p - 57)`),
  then `(∑ u, F u) + Y ≤ 0`!

Ours (no source): the Lean formalization.
-/

@[expose] public section

namespace ManyStepsDual

open Finset

/-- On any finite set `s` of size at least `k`, there is a subset `t ⊆ s` of cardinality `k`
every element of which satisfies `(s.card + 1 - k) * f u ≤ ∑ v ∈ s, f v`. -/
theorem exists_small_subset {α : Type*} [DecidableEq α] (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∀ (k : ℕ) (s : Finset α), k ≤ s.card →
      ∃ t ⊆ s, t.card = k ∧ ∀ u ∈ t, ((s.card + 1 - k : ℕ) : ℝ) * f u ≤ ∑ v ∈ s, f v := by
  intro k
  induction k with
  | zero =>
    intro s _
    exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ k ih =>
    intro s hs
    have hne : s.Nonempty := card_pos.1 (by omega)
    -- Pick a minimum element `u₀ ∈ s` with respect to `f`.
    obtain ⟨u₀, hu₀, hmin⟩ := exists_min_image s f hne
    -- Apply IH to `s.erase u₀` for size `k`.
    have hcard_e : (s.erase u₀).card = s.card - 1 := card_erase_of_mem hu₀
    have hk_le : k ≤ (s.erase u₀).card := by omega
    obtain ⟨t', ht'_sub, ht'_card, ht'_bd⟩ := ih (s.erase u₀) hk_le
    have hu₀_not : u₀ ∉ t' := fun h => (mem_erase.1 (ht'_sub h)).1 rfl
    refine ⟨insert u₀ t', insert_subset hu₀ (ht'_sub.trans (erase_subset _ _)), ?_, ?_⟩
    · rw [card_insert_of_notMem hu₀_not, ht'_card]
    · intro u hu
      have hsub_eq : s.card + 1 - (k + 1) = (s.erase u₀).card + 1 - k := by omega
      rcases mem_insert.1 hu with rfl | hu'
      · have hsum_ge : (s.card : ℝ) * f u ≤ ∑ v ∈ s, f v := by
          calc (s.card : ℝ) * f u
              = ∑ _v ∈ s, f u := by rw [sum_const, nsmul_eq_mul]
            _ ≤ ∑ v ∈ s, f v := sum_le_sum fun v hv => hmin v hv
        have hle : ((s.card + 1 - (k + 1) : ℕ) : ℝ) ≤ (s.card : ℝ) := by
          exact_mod_cast (by omega : s.card + 1 - (k + 1) ≤ s.card)
        calc ((s.card + 1 - (k + 1) : ℕ) : ℝ) * f u
            ≤ (s.card : ℝ) * f u := mul_le_mul_of_nonneg_right hle (hf u)
          _ ≤ ∑ v ∈ s, f v := hsum_ge
      · have hsum_le : ∑ v ∈ s.erase u₀, f v ≤ ∑ v ∈ s, f v :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun x _ _ => hf x
        rw [hsub_eq]
        exact (ht'_bd u hu').trans hsum_le

/-- The exact arithmetic bound for `p ≥ 218`, `q ≥ 5`:
if `63 * β ≥ (q - 1) * (2 * p - 57)`, then `p * q - 1 - β ≤ 45 * β`. -/
theorem beta_ratio_le_forty_five {p q β : ℝ}
    (hp : 218 ≤ p) (hq : 5 ≤ q)
    (hβ : (q - 1) * (2 * p - 57) ≤ 63 * β) :
    p * q - 1 - β ≤ 45 * β := by
  have h1 : 63 * (p * q - 1) ≤ 46 * (q - 1) * (2 * p - 57) := by
    have hdiff : 46 * (q - 1) * (2 * p - 57) - 63 * (p * q - 1) =
        (29 * p - 2622) * (q - 5) + (53 * p - 10425) := by ring
    have ha : 0 ≤ (29 * p - 2622) * (q - 5) :=
      mul_nonneg (by linarith) (by linarith)
    have hb : 0 ≤ 53 * p - 10425 := by linarith
    linarith
  have h2 : 46 * (q - 1) * (2 * p - 57) ≤ 46 * (63 * β) := by linarith
  linarith

/-- **Dual weighting inequality for `≥ 54` classes in `N` and one class on the line.**
If `F : α → ℝ` (with `A = Fintype.card α`, `54 ≤ A`, `2 * A ≤ p - 1`) and `Y : ℝ` satisfy the
level-walk inequality on every class and the switched-board inequality on some pair inside every
10-element subset, then `(∑ u, F u) + Y ≤ 0`. -/
theorem many_steps_dual_nonpos {α : Type*} [Fintype α] [DecidableEq α]
    {p q β : ℝ} (hp : 218 ≤ p) (hq : 5 ≤ q)
    (hA54 : 54 ≤ Fintype.card α) (hAp : 2 * (Fintype.card α : ℝ) ≤ p - 1)
    (hβ : (q - 1) * (2 * p - 57) ≤ 63 * β)
    (F : α → ℝ) (Y : ℝ)
    (hlevel : ∀ u : α, q * (p - 1) * F u + (q - 1) * Y ≤ 0)
    (hboard : ∀ S : Finset α, S.card = 10 →
      ∃ u ∈ S, ∃ v ∈ S, (p * q - 1 - β) * min (F u) (F v) + β * Y ≤ 0) :
    (∑ u : α, F u) + Y ≤ 0 := by
  set X : ℝ := ∑ u : α, F u
  by_cases hY : Y ≤ 0
  · -- Sum the level-walk inequalities over all `u : α`.
    have hsum : q * (p - 1) * X + (Fintype.card α : ℝ) * ((q - 1) * Y) ≤ 0 := by
      have h := sum_le_sum fun u (_ : u ∈ (univ : Finset α)) => hlevel u
      simpa [X, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] using h
    have hcoeff : (Fintype.card α : ℝ) * (q - 1) ≤ q * (p - 1) := by
      have hp1 : 0 ≤ p - 1 := by linarith
      have hq1 : 0 ≤ q - 1 := by linarith
      have hA_le : (Fintype.card α : ℝ) ≤ p - 1 := by linarith
      nlinarith
    have hpos_qp : 0 < q * (p - 1) := mul_pos (by linarith) (by linarith)
    have hterm : q * (p - 1) * Y ≤ (Fintype.card α : ℝ) * ((q - 1) * Y) := by
      have : (Fintype.card α : ℝ) * ((q - 1) * Y) = ((Fintype.card α : ℝ) * (q - 1)) * Y := by ring
      rw [this]
      exact mul_le_mul_of_nonpos_right hcoeff hY
    have htot : q * (p - 1) * (X + Y) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right htot hpos_qp
  · -- Case `Y > 0`: every `F u < 0`; put `f u = -F u > 0`.
    have hYp : 0 < Y := lt_of_not_ge hY
    have hFneg : ∀ u : α, F u < 0 := fun u => by
      have h1 : 0 < (q - 1) * Y := mul_pos (by linarith) hYp
      have h2 : q * (p - 1) * F u < 0 := by linarith [hlevel u]
      have hqp : 0 < q * (p - 1) := mul_pos (by linarith) (by linarith)
      exact neg_of_mul_neg_right h2 hqp.le
    let f : α → ℝ := fun u => -F u
    have hf_nn : ∀ u, 0 ≤ f u := fun u => by simp only [f]; linarith [hFneg u]
    have hsum_f : ∑ u : α, f u = -X := by simp [f, X, sum_neg_distrib]
    obtain ⟨S, _, hScard, hSbd⟩ := exists_small_subset f hf_nn 10 univ (by
      simpa using (by omega : 10 ≤ Fintype.card α))
    obtain ⟨u, huS, v, hvS, hbv⟩ := hboard S hScard
    have hA9_pos : (0 : ℝ) < (Fintype.card α : ℝ) - 9 := by
      have : (54 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hA54
      linarith
    have hA9_ge45 : (45 : ℝ) ≤ (Fintype.card α : ℝ) - 9 := by
      have : (54 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hA54
      linarith
    have hcast_eq : (((univ : Finset α).card + 1 - 10 : ℕ) : ℝ) = (Fintype.card α : ℝ) - 9 := by
      rw [card_univ]
      rw [show Fintype.card α + 1 - 10 = Fintype.card α - 9 by omega, Nat.cast_sub (by omega)]
      norm_num
    have hfu : ((Fintype.card α : ℝ) - 9) * f u ≤ -X := by
      have h := hSbd u huS; rw [hcast_eq, hsum_f] at h; exact h
    have hfv : ((Fintype.card α : ℝ) - 9) * f v ≤ -X := by
      have h := hSbd v hvS; rw [hcast_eq, hsum_f] at h; exact h
    have hmax_le : ((Fintype.card α : ℝ) - 9) * (-min (F u) (F v)) ≤ -X := by
      have hneg : -min (F u) (F v) = max (f u) (f v) := by
        simp only [f]; rcases le_total (F u) (F v) with h | h <;> simp [h]
      rw [hneg]
      rcases le_total (f u) (f v) with h | h
      · simpa [max_eq_right h] using hfv
      · simpa [max_eq_left h] using hfu
    have hratio : p * q - 1 - β ≤ 45 * β := beta_ratio_le_forty_five hp hq hβ
    have hβ_pos : 0 < β := by
      have : 0 < (q - 1) * (2 * p - 57) := mul_pos (by linarith) (by linarith)
      linarith
    have hstep1 : β * Y ≤ (p * q - 1 - β) * (-min (F u) (F v)) := by linarith
    have hmin_nn : 0 ≤ -min (F u) (F v) := by
      rcases le_total (F u) (F v) with h | h
      · simp [min_eq_left h]; linarith [hFneg u]
      · simp [min_eq_right h]; linarith [hFneg v]
    have hstep2 : (p * q - 1 - β) * (-min (F u) (F v)) ≤ (45 * β) * (-min (F u) (F v)) :=
      mul_le_mul_of_nonneg_right hratio hmin_nn
    have hstep3 : 45 * (-min (F u) (F v)) ≤ ((Fintype.card α : ℝ) - 9) * (-min (F u) (F v)) :=
      mul_le_mul_of_nonneg_right hA9_ge45 hmin_nn
    have hβ_le : β * Y ≤ β * (-X) := by
      calc β * Y ≤ (45 * β) * (-min (F u) (F v)) := hstep1.trans hstep2
        _ = β * (45 * (-min (F u) (F v))) := by ring
        _ ≤ β * (((Fintype.card α : ℝ) - 9) * (-min (F u) (F v))) :=
            mul_le_mul_of_nonneg_left hstep3 hβ_pos.le
        _ ≤ β * (-X) := mul_le_mul_of_nonneg_left hmax_le hβ_pos.le
    have hY_le : Y ≤ -X := le_of_mul_le_mul_left hβ_le hβ_pos
    linarith

end ManyStepsDual
