module

public import KnownResultsPaperLib.Combinatorics.Hypergraph.UniformSparseUpper
public import KnownResultsPaperLib.Combinatorics.Hypergraph.LocallySparseWeights
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Independent sets of sparse hypergraphs, edges of any size: the weights around one vertex

`LocallySparseWeights.lean` treats edges of 4 vertices. Here the edges have `s` vertices. For a
linear hypergraph with no 3-cycle (`SparseHypergraph.IsCycleFree`), a vertex `v`, and a set `J`
away from `v` and its neighbours, the weight `exp (-expo I)` of `I = J ∪ T`, `T` a set of
neighbours of `v`, is a product over the edges through `v`:

* `UniformSparse.exp_neg_expo_union`:
  `exp (-expo (J ∪ T)) = exp (-expo J) * ∏ e, partWeight J (T ∩ ω e)`;
* `UniformSparse.expo_insert_le`: adding `v` raises the exponent by at most
  `∑ e, cost s δ |T ∩ ω e|`, with `cost s δ j = ∑ k, (s - k) δ ^ (s - k) C(j, k - 1)`;
* `UniformSparse.sum_partGain_le_gain`: what `v` counts for is at least the sum over the edges
  through `v` of `partGain`, which is `δ ^ (s - 1 - j)` for a part of `j ≥ 1` vertices.

The second half compares, for one edge, the sum `W` of the factors over the subsets `S` of its
free part, the sum `W⁺` of the factors with the cost of `v` (and `0` for the whole edge), and
the sum `G` of the factors times `partGain`: `0 < W⁺ ≤ W ≤ 2 e W⁺` and `W - W⁺ ≤ s² 2 ^ s G`,
for `0 ≤ δ ≤ 1 / (s² 2 ^ s)`.

## Sources

* J. Verstraëte, C. Wilson, *Independent sets in hypergraphs*, arXiv:2409.19908: section 3.3
  and Claims 3 and 4, pp. 5–7.
-/

@[expose] public section

open Finset

open SparseHypergraph (indepSets shadow link edgesAt nbhd IsCycleFree mem_edgesAt shadow_mono
  notMem_nbhd)

namespace UniformSparse

variable {V : Type*} [DecidableEq V]

/-- What adding the vertex costs in the exponent, for a part of `j` vertices on an edge through
it: `(s - k) δ ^ (s - k)` for each set of `k` vertices that appears, `2 ≤ k < s`. -/
noncomputable def cost (s : ℕ) (δ : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico 2 s, ((s - k : ℕ) : ℝ) * δ ^ (s - k) * (j.choose (k - 1) : ℝ)

/-- What a part of `j` vertices on an edge through `v` counts for: `δ ^ (s - 1 - j)` for
`1 ≤ j < s`, and `0` for `j = 0`. -/
noncomputable def partGain (s : ℕ) (δ : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 s, δ ^ (s - 1 - k) * (if j = k then 1 else 0)

/-- The constant `s² 2 ^ s` that compares `cost` and `partGain`. -/
noncomputable def ratio (s : ℕ) : ℝ := (s : ℝ) ^ 2 * 2 ^ s

lemma one_le_ratio {s : ℕ} (hs : 1 ≤ s) : 1 ≤ ratio s := by
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h2 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := one_le_pow₀ h1
  have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
  have h4 := mul_le_mul h2 h3 zero_le_one (by linarith)
  rw [one_mul] at h4
  exact h4

lemma cost_nonneg (s : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (j : ℕ) : 0 ≤ cost s δ j :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hδ0 _)) (Nat.cast_nonneg _)

lemma cost_zero (s : ℕ) (δ : ℝ) : cost s δ 0 = 0 := by
  unfold cost
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk2 := (Finset.mem_Ico.mp hk).1
  rw [Nat.choose_eq_zero_of_lt (by omega : 0 < k - 1), Nat.cast_zero, mul_zero]

lemma partGain_zero (s : ℕ) (δ : ℝ) : partGain s δ 0 = 0 := by
  unfold partGain
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk1 := (Finset.mem_Ico.mp hk).1
  have h : ¬ (0 : ℕ) = k := by omega
  simp only [h, ↓reduceIte, mul_zero]

lemma partGain_of_pos {s j : ℕ} (δ : ℝ) (hj : 0 < j) (hjs : j < s) :
    partGain s δ j = δ ^ (s - 1 - j) := by
  unfold partGain
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    have h : ¬ j = k := fun h => hkj h.symm
    simp only [h, ↓reduceIte, mul_zero]
  · intro h
    exact absurd (Finset.mem_Ico.mpr ⟨hj, hjs⟩) h

/-- The cost of a part of `j ≤ s - 2` vertices is at most `s² 2 ^ s δ ^ (s - 1 - j)`. -/
lemma cost_le_mul {s : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {j : ℕ} (hj : j + 2 ≤ s) :
    cost s δ j ≤ ratio s * δ ^ (s - 1 - j) := by
  have hp0 : 0 ≤ δ ^ (s - 1 - j) := pow_nonneg hδ0 _
  have hterm : ∀ k ∈ Finset.Ico 2 s,
      ((s - k : ℕ) : ℝ) * δ ^ (s - k) * (j.choose (k - 1) : ℝ) ≤
        (s : ℝ) * 2 ^ s * δ ^ (s - 1 - j) := by
    intro k hk
    obtain ⟨hk2, hks⟩ := Finset.mem_Ico.mp hk
    by_cases hkj : k - 1 ≤ j
    · have h1 : ((s - k : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s k
      have h2 : δ ^ (s - k) ≤ δ ^ (s - 1 - j) := pow_le_pow_of_le_one hδ0 hδ1 (by omega)
      have h3 : (j.choose (k - 1) : ℝ) ≤ 2 ^ s := by
        have h4 : j.choose (k - 1) ≤ 2 ^ j := Nat.choose_le_two_pow j (k - 1)
        have h5 : (2 : ℕ) ^ j ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast h4.trans h5
      have h6 := mul_le_mul (mul_le_mul h1 h2 (pow_nonneg hδ0 _) (Nat.cast_nonneg s)) h3
        (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg s) hp0)
      linarith
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) hp0
  have hn0 : 0 ≤ (s : ℝ) * 2 ^ s * δ ^ (s - 1 - j) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) hp0
  have hcard : (#(Finset.Ico 2 s) : ℝ) ≤ s := by
    rw [Nat.card_Ico]
    exact_mod_cast Nat.sub_le s 2
  have h7 : cost s δ j ≤ ∑ _k ∈ Finset.Ico 2 s, (s : ℝ) * 2 ^ s * δ ^ (s - 1 - j) :=
    Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at h7
  have h8 := mul_le_mul_of_nonneg_right hcard hn0
  have h9 : (s : ℝ) * ((s : ℝ) * 2 ^ s * δ ^ (s - 1 - j)) = ratio s * δ ^ (s - 1 - j) := by
    unfold ratio
    ring
  linarith

/-- For a part of at most `s - 2` vertices and `δ ≤ 1 / (s² 2 ^ s)`, the cost is at most 1 and
at most `s² 2 ^ s` times what the part counts for. -/
lemma cost_le {s : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ * ratio s ≤ 1) {j : ℕ} (hj : j + 2 ≤ s) :
    cost s δ j ≤ 1 ∧ cost s δ j ≤ ratio s * partGain s δ j := by
  have hr : 1 ≤ ratio s := one_le_ratio (by omega)
  have hδ1 : δ ≤ 1 := (le_mul_of_one_le_right hδ0 hr).trans hδ
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [cost_zero, partGain_zero, mul_zero]
    exact ⟨zero_le_one, le_refl 0⟩
  · have hc := cost_le_mul hδ0 hδ1 hj
    rw [partGain_of_pos δ hj0 (by omega)]
    refine ⟨hc.trans ?_, hc⟩
    have h1 : δ ^ (s - 1 - j) ≤ δ ^ 1 := pow_le_pow_of_le_one hδ0 hδ1 (by omega)
    rw [pow_one] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ ratio s)
    linarith [mul_comm δ (ratio s)]

/-- The factor of the part `S`: `exp` of minus what `S` adds to the exponent of `J`. -/
noncomputable def partWeight (E : Finset (Finset V)) (s : ℕ) (δ : ℝ) (J S : Finset V) : ℝ :=
  Real.exp (-(expo E s δ (J ∪ S) - expo E s δ J))

/-- The factor of the part `S` when the vertex is added: `0` when `S` contains `R` (the edge
minus the vertex), and otherwise the factor of `S` times `exp (-cost s δ |S|)`. -/
noncomputable def partWeightWith (E : Finset (Finset V)) (s : ℕ) (δ : ℝ) (J R S : Finset V) :
    ℝ :=
  if R ⊆ S then 0 else partWeight E s δ J S * Real.exp (-cost s δ #S)

section Factors

variable {E : Finset (Finset V)} {s : ℕ} {δ : ℝ} {J : Finset V}

lemma expo_mono (hδ0 : 0 ≤ δ) {I I' : Finset V} (h : I ⊆ I') :
    expo E s δ I ≤ expo E s δ I' := by
  unfold expo
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hδ0 _))
  exact_mod_cast Finset.card_le_card (shadow_mono k h)

lemma partWeight_pos (S : Finset V) : 0 < partWeight E s δ J S := Real.exp_pos _

lemma partWeight_le_one (hδ0 : 0 ≤ δ) (S : Finset V) : partWeight E s δ J S ≤ 1 := by
  unfold partWeight
  have h := expo_mono (E := E) (s := s) hδ0 (Finset.subset_union_left (s₁ := J) (s₂ := S))
  have h1 : Real.exp (-(expo E s δ (J ∪ S) - expo E s δ J)) ≤ Real.exp 0 :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_zero] at h1
  exact h1

lemma partWeight_empty : partWeight E s δ J ∅ = 1 := by
  unfold partWeight
  rw [Finset.union_empty, sub_self, neg_zero, Real.exp_zero]

lemma partWeightWith_of_subset {R S : Finset V} (h : R ⊆ S) :
    partWeightWith E s δ J R S = 0 := by
  simp only [partWeightWith, h, ↓reduceIte]

lemma partWeightWith_of_not_subset {R S : Finset V} (h : ¬ R ⊆ S) :
    partWeightWith E s δ J R S = partWeight E s δ J S * Real.exp (-cost s δ #S) := by
  simp only [partWeightWith, h, ↓reduceIte]

lemma partWeightWith_nonneg (R S : Finset V) : 0 ≤ partWeightWith E s δ J R S := by
  by_cases h : R ⊆ S
  · rw [partWeightWith_of_subset h]
  · rw [partWeightWith_of_not_subset h]
    exact mul_nonneg (partWeight_pos S).le (Real.exp_pos _).le

lemma partWeightWith_le (hδ0 : 0 ≤ δ) (R S : Finset V) :
    partWeightWith E s δ J R S ≤ partWeight E s δ J S := by
  by_cases h : R ⊆ S
  · rw [partWeightWith_of_subset h]
    exact (partWeight_pos S).le
  · rw [partWeightWith_of_not_subset h]
    have h1 : Real.exp (-cost s δ #S) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (by linarith [cost_nonneg s hδ0 #S])
    rw [Real.exp_zero] at h1
    have h2 := mul_le_mul_of_nonneg_left h1
      (partWeight_pos (E := E) (s := s) (δ := δ) (J := J) S).le
    rw [mul_one] at h2
    exact h2

variable {R ω : Finset V}

omit [DecidableEq V] in
/-- A part of the edge that does not contain all of it has at most `s - 2` vertices. -/
private lemma card_add_two_le (hR : #R + 1 = s) (hω : ω ⊆ R) {S : Finset V} (hS : S ⊆ ω)
    (hn : ¬ R ⊆ S) : #S + 2 ≤ s := by
  have hss : S ⊂ R := Finset.ssubset_def.mpr ⟨hS.trans hω, hn⟩
  have h := Finset.card_lt_card hss
  omega

/-- The parts that do not contain the whole edge: their factors add up to at least 1, the
factors of all parts to at most 1 more, and their factors with the vertex to at least
`exp (-1)` times as much. -/
private lemma sum_filter_bounds (hδ0 : 0 ≤ δ) (hδ : δ * ratio s ≤ 1) (hs : 2 ≤ s)
    (hR : #R + 1 = s) (hω : ω ⊆ R) :
    ∃ N : ℝ, 1 ≤ N ∧ ∑ S ∈ ω.powerset, partWeight E s δ J S ≤ 1 + N ∧
      Real.exp (-1) * N ≤ ∑ S ∈ ω.powerset, partWeightWith E s δ J R S := by
  refine ⟨∑ S ∈ ω.powerset.filter (fun S => ¬ R ⊆ S), partWeight E s δ J S, ?_, ?_, ?_⟩
  · have hmem : (∅ : Finset V) ∈ ω.powerset.filter (fun S => ¬ R ⊆ S) := by
      refine Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset ω, fun h => ?_⟩
      have h1 := Finset.card_le_card h
      rw [Finset.card_empty] at h1
      omega
    have h := Finset.single_le_sum (f := partWeight E s δ J)
      (fun S _ => (partWeight_pos S).le) hmem
    rw [partWeight_empty] at h
    exact h
  · have hsplit := Finset.sum_filter_add_sum_filter_not ω.powerset (fun S => R ⊆ S)
      (partWeight E s δ J)
    have hfull : ∑ S ∈ ω.powerset.filter (fun S => R ⊆ S), partWeight E s δ J S ≤ 1 := by
      have hsub : ω.powerset.filter (fun S => R ⊆ S) ⊆ {R} := by
        intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        exact Finset.mem_singleton.mpr (Finset.Subset.antisymm (hS.1.trans hω) hS.2)
      have h := Finset.sum_le_sum_of_subset_of_nonneg (f := partWeight E s δ J) hsub
        (fun S _ _ => (partWeight_pos S).le)
      rw [Finset.sum_singleton] at h
      exact h.trans (partWeight_le_one hδ0 R)
    linarith
  · have hsplit := Finset.sum_filter_add_sum_filter_not ω.powerset (fun S => R ⊆ S)
      (partWeightWith E s δ J R)
    have hfull : 0 ≤ ∑ S ∈ ω.powerset.filter (fun S => R ⊆ S), partWeightWith E s δ J R S :=
      Finset.sum_nonneg fun S _ => partWeightWith_nonneg R S
    have hnf : Real.exp (-1) *
        ∑ S ∈ ω.powerset.filter (fun S => ¬ R ⊆ S), partWeight E s δ J S ≤
        ∑ S ∈ ω.powerset.filter (fun S => ¬ R ⊆ S), partWeightWith E s δ J R S := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS => ?_
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      rw [partWeightWith_of_not_subset hS.2, mul_comm (Real.exp (-1))]
      have hc := (cost_le hδ0 hδ (card_add_two_le hR hω hS.1 hS.2)).1
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (partWeight_pos S).le
    linarith

/-- `0 < W⁺`. -/
theorem sum_partWeightWith_pos (hδ0 : 0 ≤ δ) (hδ : δ * ratio s ≤ 1) (hs : 2 ≤ s)
    (hR : #R + 1 = s) (hω : ω ⊆ R) : 0 < ∑ S ∈ ω.powerset, partWeightWith E s δ J R S := by
  obtain ⟨N, hN, -, h⟩ := sum_filter_bounds (E := E) (J := J) hδ0 hδ hs hR hω
  have h1 : 0 < Real.exp (-1) * N := mul_pos (Real.exp_pos _) (by linarith)
  linarith

/-- `W⁺ ≤ W`. -/
theorem sum_partWeightWith_le (hδ0 : 0 ≤ δ) (R ω : Finset V) :
    ∑ S ∈ ω.powerset, partWeightWith E s δ J R S ≤ ∑ S ∈ ω.powerset, partWeight E s δ J S :=
  Finset.sum_le_sum fun S _ => partWeightWith_le hδ0 R S

/-- `W ≤ 2 e W⁺`. -/
theorem sum_partWeight_le_mul (hδ0 : 0 ≤ δ) (hδ : δ * ratio s ≤ 1) (hs : 2 ≤ s)
    (hR : #R + 1 = s) (hω : ω ⊆ R) :
    ∑ S ∈ ω.powerset, partWeight E s δ J S ≤
      2 * Real.exp 1 * ∑ S ∈ ω.powerset, partWeightWith E s δ J R S := by
  obtain ⟨N, hN, hW, h⟩ := sum_filter_bounds (E := E) (J := J) hδ0 hδ hs hR hω
  have h1 := mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le
  have h2 : Real.exp 1 * (Real.exp (-1) * N) = N := by
    rw [← mul_assoc, ← Real.exp_add]
    norm_num
  rw [h2] at h1
  linarith

/-- `W - W⁺ ≤ s² 2 ^ s G`. -/
theorem sum_partWeight_sub_le (hδ0 : 0 ≤ δ) (hδ : δ * ratio s ≤ 1) (hs : 2 ≤ s)
    (hR : #R + 1 = s) (hω : ω ⊆ R) :
    ∑ S ∈ ω.powerset, partWeight E s δ J S - ∑ S ∈ ω.powerset, partWeightWith E s δ J R S ≤
      ratio s * ∑ S ∈ ω.powerset, partWeight E s δ J S * partGain s δ #S := by
  have hr : 1 ≤ ratio s := one_le_ratio (by omega)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun S hS => ?_
  rw [Finset.mem_powerset] at hS
  have hp := partWeight_pos (E := E) (s := s) (δ := δ) (J := J) S
  by_cases h : R ⊆ S
  · have hSR : S = R := Finset.Subset.antisymm (hS.trans hω) h
    have hz : s - 1 - #R = 0 := by omega
    rw [partWeightWith_of_subset h, hSR,
      partGain_of_pos δ (by omega : 0 < #R) (by omega : #R < s), hz, pow_zero, mul_one,
      sub_zero]
    rw [hSR] at hp
    have h1 := mul_le_mul_of_nonneg_right hr hp.le
    linarith
  · rw [partWeightWith_of_not_subset h]
    have hc := (cost_le hδ0 hδ (card_add_two_le hR hω hS h)).2
    have he : 1 - Real.exp (-cost s δ #S) ≤ cost s δ #S := by
      have := Real.add_one_le_exp (-cost s δ #S)
      linarith
    have h1 := mul_le_mul_of_nonneg_left (he.trans hc) hp.le
    linarith

end Factors

variable {E : Finset (Finset V)} {s : ℕ} {v : V} {J T : Finset V}

/-- **The exponent of `J ∪ T`, edge by edge.** -/
theorem expo_union (hE : IsCycleFree E) (ω : Finset V → Finset V)
    (hω : ∀ e ∈ edgesAt E v, ω e ⊆ e.erase v) (hT : T ⊆ (edgesAt E v).biUnion ω) (s : ℕ)
    (δ : ℝ) :
    expo E s δ (J ∪ T) = expo E s δ J +
      ∑ e ∈ edgesAt E v, (expo E s δ (J ∪ (T ∩ ω e)) - expo E s δ J) := by
  have hs : ∑ e ∈ edgesAt E v, (expo E s δ (J ∪ (T ∩ ω e)) - expo E s δ J) =
      ∑ k ∈ Finset.Ico 2 s, ((s - k : ℕ) : ℝ) * δ ^ (s - k) *
        ∑ e ∈ edgesAt E v, ((#(shadow E k (J ∪ (T ∩ ω e))) : ℝ) - #(shadow E k J)) := by
    unfold expo
    simp only [← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [hs]
  unfold expo
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hE.card_shadow_union (X := J) ω hω hT k]
  ring

/-- **The weight of `J ∪ T` is a product over the edges through `v`.** -/
theorem exp_neg_expo_union (hE : IsCycleFree E) (ω : Finset V → Finset V)
    (hω : ∀ e ∈ edgesAt E v, ω e ⊆ e.erase v) (hT : T ⊆ (edgesAt E v).biUnion ω) (s : ℕ)
    (δ : ℝ) :
    Real.exp (-expo E s δ (J ∪ T)) =
      Real.exp (-expo E s δ J) * ∏ e ∈ edgesAt E v, partWeight E s δ J (T ∩ ω e) := by
  have h : ∏ e ∈ edgesAt E v, partWeight E s δ J (T ∩ ω e) =
      Real.exp (∑ e ∈ edgesAt E v, -(expo E s δ (J ∪ (T ∩ ω e)) - expo E s δ J)) := by
    rw [Real.exp_sum]
    rfl
  rw [h, ← Real.exp_add, expo_union hE ω hω hT s δ, Finset.sum_neg_distrib, neg_add]

/-- **Adding `v` raises the exponent by at most the costs of the parts.** -/
theorem expo_insert_le (hE : IsCycleFree E) (hJN : Disjoint J (nbhd E v))
    (ω : Finset V → Finset V) (hω : ∀ e ∈ edgesAt E v, ω e ⊆ e.erase v)
    (hT : T ⊆ (edgesAt E v).biUnion ω) (s : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    expo E s δ (insert v (J ∪ T)) ≤
      expo E s δ (J ∪ T) + ∑ e ∈ edgesAt E v, cost s δ #(T ∩ ω e) := by
  have hs : ∑ e ∈ edgesAt E v, cost s δ #(T ∩ ω e) =
      ∑ k ∈ Finset.Ico 2 s, ((s - k : ℕ) : ℝ) * δ ^ (s - k) *
        ∑ e ∈ edgesAt E v, ((#(T ∩ ω e)).choose (k - 1) : ℝ) := by
    unfold cost
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  rw [hs]
  unfold expo
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := hE.card_shadow_insert_le_sum hJN ω hω hT k
  have r : (#(shadow E k (insert v (J ∪ T))) : ℝ) ≤
      #(shadow E k (J ∪ T)) + ∑ e ∈ edgesAt E v, ((#(T ∩ ω e)).choose (k - 1) : ℝ) := by
    exact_mod_cast h
  have p := mul_le_mul_of_nonneg_left r
    (mul_nonneg (Nat.cast_nonneg (s - k)) (pow_nonneg hδ0 (s - k)))
  linarith

/-- **What `v` counts for.** For `J` away from `v` and its neighbours and `T` a set of
neighbours of `v`, with parts `ω e ⊆ e ∖ {v}` on the edges through `v`:
`∑ e, partGain s δ |T ∩ ω e| ≤ gain v (J ∪ T)`. -/
theorem sum_partGain_le_gain (hE : IsCycleFree E) (hvJ : v ∉ J) (ω : Finset V → Finset V)
    (hω : ∀ e ∈ edgesAt E v, ω e ⊆ e.erase v) (hTN : T ⊆ nbhd E v) (s : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) (A : ℝ) :
    ∑ e ∈ edgesAt E v, partGain s δ #(T ∩ ω e) ≤ gain E s δ A v (J ∪ T) := by
  have hv : v ∉ J ∪ T := fun h => by
    rcases Finset.mem_union.mp h with h1 | h1
    · exact hvJ h1
    · exact notMem_nbhd (hTN h1)
  have hlink : ∀ k : ℕ, ∀ e ∈ (edgesAt E v).filter fun e => #(T ∩ ω e) = k,
      T ∩ ω e ∈ link E v k (J ∪ T) := by
    intro k e he
    rw [Finset.mem_filter] at he
    have heD := mem_edgesAt.mp he.1
    unfold link
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨fun x hx => Finset.mem_union_right _ (Finset.mem_inter.mp hx).1, he.2⟩,
      e, heD.1, heD.2, fun x hx => ?_⟩
    exact (Finset.mem_erase.mp (hω e he.1 (Finset.mem_inter.mp hx).2)).2
  have hsum : ∑ e ∈ edgesAt E v, partGain s δ #(T ∩ ω e) =
      ∑ k ∈ Finset.Ico 1 s,
        δ ^ (s - 1 - k) * (#((edgesAt E v).filter fun e => #(T ∩ ω e) = k) : ℝ) := by
    unfold partGain
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, Finset.sum_boole]
  have hgain : gain E s δ A v (J ∪ T) =
      ∑ k ∈ Finset.Ico 1 s, δ ^ (s - 1 - k) * (#(link E v k (J ∪ T)) : ℝ) := by
    simp only [gain, hv, ↓reduceIte]
  rw [hsum, hgain]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk1 := (Finset.mem_Ico.mp hk).1
  have c : #((edgesAt E v).filter fun e => #(T ∩ ω e) = k) ≤ #(link E v k (J ∪ T)) :=
    Finset.card_le_card_of_injOn (fun e => T ∩ ω e) (hlink k) (hE.inter_injOn ω hω T hk1)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast c) (pow_nonneg hδ _)

end UniformSparse
