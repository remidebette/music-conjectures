module

public import KnownResults.Combinatorics.Hypergraph.SparseIndepBounds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Union

/-!
# Independent choices on disjoint sets, and the odds of a vertex

Two more steps of the proof of Verstraëte and Wilson (see `SparseIndepBounds.lean`) that need
no hypergraph.

* `Finset.sum_powerset_biUnion_prod`: for pairwise disjoint sets `ω i`, a sum over the subsets
  `T` of their union of a product of functions of the parts `T ∩ ω i` is the product of the
  sums over the subsets of each `ω i`. (The parts of a random subset are independent.)
* `Real.log_div_mul_le_of_prod`: the bound for one vertex `v`. The edges through `v` are
  indexed by `i ∈ s`; `W i` and `Wp i` are the total weights of the choices on the edge `i`
  without and with `v`, and `G i` the weighted gain. If `Wp i ≤ W i ≤ ρ Wp i` and
  `W i - Wp i ≤ K G i`, then
  `log A / (8 ρ K) * (∏ W + ∏ Wp) ≤ A * ∏ Wp + ∏ W * ∑ G i / W i`.

## Sources

* J. Verstraëte, C. Wilson, *Independent sets in hypergraphs*, arXiv:2409.19908: section 3,
  Claims 3 to 5, pp. 5–8.
* `notes/problems/green31-hypergraph-theorem.md`, points 8 to 12 (the proof followed here).
-/

@[expose] public section

namespace Finset

section Product

variable {α : Type*} [DecidableEq α]

private lemma union_inter_left_of_disjoint {A U S T : Finset α} (hAU : Disjoint A U)
    (hS : S ⊆ A) (hT : T ⊆ U) : (S ∪ T) ∩ A = S := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨h | h, hA⟩
    · exact h
    · exact absurd (hT h) (Finset.disjoint_left.mp hAU hA)
  · intro h
    exact ⟨Or.inl h, hS h⟩

private lemma union_inter_right_of_disjoint {A U S T : Finset α} (hAU : Disjoint A U)
    (hS : S ⊆ A) (hT : T ⊆ U) : (S ∪ T) ∩ U = T := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨h | h, hU⟩
    · exact absurd hU (Finset.disjoint_left.mp hAU (hS h))
    · exact h
  · intro h
    exact ⟨Or.inr h, hT h⟩

/-- A sum over the subsets of a disjoint union, as a double sum. -/
theorem sum_powerset_union_of_disjoint {R : Type*} [AddCommMonoid R] {A U : Finset α}
    (hAU : Disjoint A U) (g : Finset α → R) :
    ∑ T ∈ (A ∪ U).powerset, g T = ∑ S ∈ A.powerset, ∑ T ∈ U.powerset, g (S ∪ T) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun T => (T ∩ A, T ∩ U)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro T _
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro p hp
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    exact Finset.mem_powerset.mpr (Finset.union_subset_union hp.1 hp.2)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    show T ∩ A ∪ T ∩ U = T
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro h
      rcases Finset.mem_union.mp (hT h) with hA | hU
      · exact Or.inl ⟨h, hA⟩
      · exact Or.inr ⟨h, hU⟩
  · intro p hp
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    exact Prod.ext (union_inter_left_of_disjoint hAU hp.1 hp.2)
      (union_inter_right_of_disjoint hAU hp.1 hp.2)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    show g T = g (T ∩ A ∪ T ∩ U)
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro h
      rcases Finset.mem_union.mp (hT h) with hA | hU
      · exact Or.inl ⟨h, hA⟩
      · exact Or.inr ⟨h, hU⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1

/-- **Independent choices.** For sets `ω i`, `i ∈ s`, pairwise disjoint, and functions `f i` of
a set, the sum over the subsets `T` of the union of the `ω i` of `∏ i ∈ s, f i (T ∩ ω i)` is
`∏ i ∈ s, ∑ S ⊆ ω i, f i S`. -/
theorem sum_powerset_biUnion_prod {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (s : Finset ι) (ω : ι → Finset α)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (ω i) (ω j)) (f : ι → Finset α → R) :
    ∑ T ∈ (s.biUnion ω).powerset, ∏ i ∈ s, f i (T ∩ ω i) =
      ∏ i ∈ s, ∑ S ∈ (ω i).powerset, f i S := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (ω i) (ω j) := fun i hi j hj hij =>
      hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hAU : Disjoint (ω a) (s.biUnion ω) := by
      rw [Finset.disjoint_left]
      intro x hxa hxU
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxU
      have hne : a ≠ j := fun h => ha (h ▸ hj)
      exact Finset.disjoint_left.mp
        (hdisj a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) hne) hxa hxj
    rw [Finset.biUnion_insert, sum_powerset_union_of_disjoint hAU, Finset.prod_insert ha,
      ← ih hdisj', Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.mem_powerset] at hS hT
    rw [Finset.prod_insert ha, union_inter_left_of_disjoint hAU hS hT]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' : (S ∪ T) ∩ ω j = T ∩ ω j := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hxj⟩
        · exact absurd (Finset.mem_biUnion.mpr ⟨j, hj, hxj⟩)
            (Finset.disjoint_left.mp hAU (hS h))
        · exact ⟨h, hxj⟩
      · rintro ⟨h, hxj⟩
        exact ⟨Or.inr h, hxj⟩
    rw [hj']

end Product

end Finset

namespace Real

/-- **The bound for one vertex.** Let `Wp i ≤ W i ≤ ρ * Wp i`, `0 < Wp i` and
`W i - Wp i ≤ K * G i` for `i ∈ s`, with `A ≥ 16`, `ρ ≥ 1`, `K ≥ 1`. Then
`log A / (8 ρ K) * (∏ W + ∏ Wp) ≤ A * ∏ Wp + ∏ W * ∑ G i / W i`. -/
theorem log_div_mul_le_of_prod {ι : Type*} (s : Finset ι) (W Wp G : ι → ℝ) {A ρ K : ℝ}
    (hA : 16 ≤ A) (hρ : 1 ≤ ρ) (hK : 1 ≤ K) (hWp : ∀ i ∈ s, 0 < Wp i)
    (hle : ∀ i ∈ s, Wp i ≤ W i) (h1 : ∀ i ∈ s, W i ≤ ρ * Wp i)
    (h2 : ∀ i ∈ s, W i - Wp i ≤ K * G i) :
    Real.log A / (8 * (ρ * K)) * (∏ i ∈ s, W i + ∏ i ∈ s, Wp i) ≤
      A * ∏ i ∈ s, Wp i + (∏ i ∈ s, W i) * ∑ i ∈ s, G i / W i := by
  have hρ0 : 0 < ρ := by linarith
  have hK0 : 0 < K := by linarith
  have hC : 1 ≤ ρ * K := by nlinarith
  have hC0 : 0 < ρ * K := by linarith
  have hW : ∀ i ∈ s, 0 < W i := fun i hi => lt_of_lt_of_le (hWp i hi) (hle i hi)
  have hG : ∀ i ∈ s, 0 ≤ G i := fun i hi => by
    have h := h2 i hi
    have h' := hle i hi
    by_contra hneg
    rw [not_le] at hneg
    nlinarith [mul_pos hK0 (neg_pos.mpr hneg)]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∏ i ∈ s, W i := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∏ i ∈ s, Wp i := ⟨_, rfl⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ, Γ = ∑ i ∈ s, G i / W i := ⟨_, rfl⟩
  rw [← hP, ← hQ, ← hΓ]
  have hP0 : 0 < P := by
    rw [hP]
    exact Finset.prod_pos hW
  have hQ0 : 0 < Q := by
    rw [hQ]
    exact Finset.prod_pos hWp
  have hΓ0 : 0 ≤ Γ := by
    rw [hΓ]
    exact Finset.sum_nonneg fun i hi => div_nonneg (hG i hi) (hW i hi).le
  have hPQ : 0 < P + Q := by linarith
  have hPQ' : P + Q ≠ 0 := hPQ.ne'
  -- the logarithm of the odds
  have hlog : Real.log (P / Q) ≤ ρ * K * Γ := by
    rw [Real.log_div hP0.ne' hQ0.ne', hP, hQ, Real.log_prod fun i hi => (hW i hi).ne',
      Real.log_prod fun i hi => (hWp i hi).ne', ← Finset.sum_sub_distrib, hΓ, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hw := hW i hi
    have hwp := hWp i hi
    have h3 : Real.log (W i) - Real.log (Wp i) ≤ W i / Wp i - 1 := by
      rw [← Real.log_div hw.ne' hwp.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hw hwp)
    have h4 : W i / Wp i - 1 = (W i - Wp i) / Wp i := by
      rw [sub_div, div_self hwp.ne']
    have h5 : (W i - Wp i) / Wp i ≤ K * G i / Wp i :=
      div_le_div_of_nonneg_right (h2 i hi) hwp.le
    have h6 : K * G i / Wp i ≤ ρ * K * (G i / W i) := by
      rw [div_le_iff₀ hwp]
      have h7 : ρ * K * (G i / W i) * Wp i = K * G i * (ρ * Wp i / W i) := by
        ring
      rw [h7]
      have h8 : 1 ≤ ρ * Wp i / W i := (one_le_div hw).mpr (h1 i hi)
      have h9 : 0 ≤ K * G i := mul_nonneg hK0.le (hG i hi)
      nlinarith [mul_nonneg h9 (sub_nonneg.mpr h8)]
    linarith
  -- the odds
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = Q / (P + Q) := ⟨_, rfl⟩
  have hp0 : 0 < p := by
    rw [hp]
    exact div_pos hQ0 hPQ
  have hQ0' : Q ≠ 0 := hQ0.ne'
  have h1p : 1 - p = P / (P + Q) := by
    have h : P / (P + Q) + Q / (P + Q) = 1 := by rw [← add_div, div_self hPQ']
    rw [hp]
    linarith
  have hodds : (1 - p) / p = P / Q := by
    rw [h1p, hp]
    field_simp
  have h1p0 : 0 ≤ 1 - p := by
    rw [h1p]
    exact (div_pos hP0 hPQ).le
  have hy1 : p * A ≤ p * A + (1 - p) * Γ := by nlinarith [mul_nonneg h1p0 hΓ0]
  have hy2 : p * A + (1 - p) / (ρ * K) * Real.log ((1 - p) / p) ≤ p * A + (1 - p) * Γ := by
    rw [hodds]
    have h3 : Real.log (P / Q) / (ρ * K) ≤ Γ := by
      rw [div_le_iff₀ hC0]
      linarith
    have h4 : (1 - p) / (ρ * K) * Real.log (P / Q) = (1 - p) * (Real.log (P / Q) / (ρ * K)) := by
      ring
    rw [h4]
    linarith [mul_le_mul_of_nonneg_left h3 h1p0]
  have hmain := Real.log_div_le_of_odds hp0 hA hC hy1 hy2
  have e1 : Q / (P + Q) * (P + Q) = Q := by field_simp
  have e2 : P / (P + Q) * (P + Q) = P := by field_simp
  have h3 : (p * A + (1 - p) * Γ) * (P + Q) = A * Q + P * Γ := by
    rw [h1p, hp]
    calc (Q / (P + Q) * A + P / (P + Q) * Γ) * (P + Q)
        = A * (Q / (P + Q) * (P + Q)) + P / (P + Q) * (P + Q) * Γ := by ring
      _ = A * Q + P * Γ := by rw [e1, e2]
  rw [← h3]
  exact mul_le_mul_of_nonneg_right hmain hPQ.le

end Real
