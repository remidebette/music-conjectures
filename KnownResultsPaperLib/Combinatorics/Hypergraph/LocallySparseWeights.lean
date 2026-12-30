module

public import KnownResultsPaperLib.Combinatorics.Hypergraph.LocallySparseFibre

/-!
# Independent sets of sparse hypergraphs: the weights around one vertex

For a linear hypergraph with edges of 4 vertices and no 3-cycle, a vertex `v`, and a set `J`
away from `v` and its neighbours (`LocallySparseFibre.lean`), the weight `exp (-expo I)` of
`I = J ∪ T`, `T` a set of neighbours of `v`, is a product over the edges through `v`:

* `IsLocallySparse.exp_neg_expo_union`:
  `exp (-expo (J ∪ T)) = exp (-expo J) * ∏ e, partWeight J (T ∩ ω e)`;
* `IsLocallySparse.expo_insert_le`: adding `v` raises the exponent by at most
  `∑ e, cost δ |T ∩ ω e|`, with `cost δ s = 2 δ² s + δ C(s, 2)`.

The second half compares, for one edge, the sum `W` of the factors over the subsets `S` of its
free part, the sum `W⁺` of the factors with the cost of `v` (and `0` for the whole edge), and
the sum `G` of the factors times `partGain`: `0 < W⁺ ≤ W ≤ 2 e W⁺` and `W - W⁺ ≤ 3 G`, for
`0 ≤ δ ≤ 1/3`.

## Sources

* J. Verstraëte, C. Wilson, *Independent sets in hypergraphs*, arXiv:2409.19908: Claims 3 and 4,
  pp. 6–7.
* `notes/problems/green31-hypergraph-theorem.md`, points 7 to 10 (the proof followed here).
-/

@[expose] public section

open Finset

namespace SparseHypergraph

variable {V : Type*} [DecidableEq V]

/-- What adding the vertex costs in the exponent, for a part of `s` vertices on an edge through
it: `2 δ²` for each pair and `δ` for each triple that appears. -/
noncomputable def cost (δ : ℝ) (s : ℕ) : ℝ := 2 * δ ^ 2 * s + δ * (s.choose 2)

/-- The factor of the part `S`: `exp` of minus what `S` adds to the exponent of `J`. -/
noncomputable def partWeight (E : Finset (Finset V)) (δ : ℝ) (J S : Finset V) : ℝ :=
  Real.exp (-(expo E δ (J ∪ S) - expo E δ J))

/-- The factor of the part `S` when the vertex is added: `0` when `S` contains `R` (the edge
minus the vertex), and otherwise the factor of `S` times `exp (-cost δ |S|)`. -/
noncomputable def partWeightWith (E : Finset (Finset V)) (δ : ℝ) (J R S : Finset V) : ℝ :=
  if R ⊆ S then 0 else partWeight E δ J S * Real.exp (-cost δ #S)

lemma cost_zero (δ : ℝ) : cost δ 0 = 0 := by
  unfold cost
  have h : Nat.choose 0 2 = 0 := by decide
  rw [h]
  push_cast
  ring

lemma cost_one (δ : ℝ) : cost δ 1 = 2 * δ ^ 2 := by
  unfold cost
  have h : Nat.choose 1 2 = 0 := by decide
  rw [h]
  push_cast
  ring

lemma cost_two (δ : ℝ) : cost δ 2 = 4 * δ ^ 2 + δ := by
  unfold cost
  have h : Nat.choose 2 2 = 1 := by decide
  rw [h]
  push_cast
  ring

lemma partGain_zero (δ : ℝ) : partGain δ 0 = 0 := by norm_num [partGain]

lemma partGain_one (δ : ℝ) : partGain δ 1 = δ ^ 2 := by norm_num [partGain]

lemma partGain_two (δ : ℝ) : partGain δ 2 = δ := by norm_num [partGain]

lemma partGain_three (δ : ℝ) : partGain δ 3 = 1 := by norm_num [partGain]

lemma cost_nonneg {δ : ℝ} (hδ0 : 0 ≤ δ) (s : ℕ) : 0 ≤ cost δ s :=
  add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg δ)) (Nat.cast_nonneg _))
    (mul_nonneg hδ0 (Nat.cast_nonneg _))

/-- For a part of at most 2 vertices and `δ ≤ 1/3`, the cost is at most 1 and at most 3 times
what the part counts for. -/
lemma cost_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 3) {s : ℕ} (hs : s ≤ 2) :
    cost δ s ≤ 1 ∧ cost δ s ≤ 3 * partGain δ s := by
  have hsq : δ ^ 2 ≤ δ * (1 / 3) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hδ hδ0
  have hsq0 : 0 ≤ δ ^ 2 := sq_nonneg δ
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · rw [cost_zero, partGain_zero]
    constructor <;> norm_num
  · rw [cost_one, partGain_one]
    constructor <;> linarith
  · rw [cost_two, partGain_two]
    constructor <;> linarith

section Factors

variable {E : Finset (Finset V)} {δ : ℝ} {J : Finset V}

lemma expo_mono (hδ0 : 0 ≤ δ) {I I' : Finset V} (h : I ⊆ I') : expo E δ I ≤ expo E δ I' := by
  unfold expo
  have h2 : (#(shadow E 2 I) : ℝ) ≤ #(shadow E 2 I') := by
    exact_mod_cast Finset.card_le_card (shadow_mono 2 h)
  have h3 : (#(shadow E 3 I) : ℝ) ≤ #(shadow E 3 I') := by
    exact_mod_cast Finset.card_le_card (shadow_mono 3 h)
  have p2 := mul_le_mul_of_nonneg_left h2
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg δ))
  have p3 := mul_le_mul_of_nonneg_left h3 hδ0
  linarith

lemma partWeight_pos (S : Finset V) : 0 < partWeight E δ J S := Real.exp_pos _

lemma partWeight_le_one (hδ0 : 0 ≤ δ) (S : Finset V) : partWeight E δ J S ≤ 1 := by
  unfold partWeight
  have h := expo_mono (E := E) hδ0 (Finset.subset_union_left (s₁ := J) (s₂ := S))
  have h1 : Real.exp (-(expo E δ (J ∪ S) - expo E δ J)) ≤ Real.exp 0 :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_zero] at h1
  exact h1

lemma partWeight_empty : partWeight E δ J ∅ = 1 := by
  unfold partWeight
  rw [Finset.union_empty, sub_self, neg_zero, Real.exp_zero]

lemma partWeightWith_of_subset {R S : Finset V} (h : R ⊆ S) :
    partWeightWith E δ J R S = 0 := by
  simp only [partWeightWith, h, ↓reduceIte]

lemma partWeightWith_of_not_subset {R S : Finset V} (h : ¬ R ⊆ S) :
    partWeightWith E δ J R S = partWeight E δ J S * Real.exp (-cost δ #S) := by
  simp only [partWeightWith, h, ↓reduceIte]

lemma partWeightWith_nonneg (R S : Finset V) : 0 ≤ partWeightWith E δ J R S := by
  by_cases h : R ⊆ S
  · rw [partWeightWith_of_subset h]
  · rw [partWeightWith_of_not_subset h]
    exact mul_nonneg (partWeight_pos S).le (Real.exp_pos _).le

lemma partWeightWith_le (hδ0 : 0 ≤ δ) (R S : Finset V) :
    partWeightWith E δ J R S ≤ partWeight E δ J S := by
  by_cases h : R ⊆ S
  · rw [partWeightWith_of_subset h]
    exact (partWeight_pos S).le
  · rw [partWeightWith_of_not_subset h]
    have h1 : Real.exp (-cost δ #S) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (by linarith [cost_nonneg hδ0 #S])
    rw [Real.exp_zero] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (partWeight_pos (E := E) (δ := δ) (J := J) S).le
    rw [mul_one] at h2
    exact h2

variable {R ω : Finset V}

omit [DecidableEq V] in
/-- A part of the edge that does not contain all of it has at most 2 vertices. -/
private lemma card_le_two (hR : #R = 3) (hω : ω ⊆ R) {S : Finset V} (hS : S ⊆ ω)
    (hn : ¬ R ⊆ S) : #S ≤ 2 := by
  have hss : S ⊂ R := Finset.ssubset_def.mpr ⟨hS.trans hω, hn⟩
  have h := Finset.card_lt_card hss
  omega

/-- The parts that do not contain the whole edge: their factors add up to at least 1, the
factors of all parts to at most 1 more, and their factors with the vertex to at least
`exp (-1)` times as much. -/
private lemma sum_filter_bounds (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 3) (hR : #R = 3) (hω : ω ⊆ R) :
    ∃ N : ℝ, 1 ≤ N ∧ ∑ S ∈ ω.powerset, partWeight E δ J S ≤ 1 + N ∧
      Real.exp (-1) * N ≤ ∑ S ∈ ω.powerset, partWeightWith E δ J R S := by
  refine ⟨∑ S ∈ ω.powerset.filter (fun S => ¬ R ⊆ S), partWeight E δ J S, ?_, ?_, ?_⟩
  · have hmem : (∅ : Finset V) ∈ ω.powerset.filter (fun S => ¬ R ⊆ S) := by
      refine Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset ω, fun h => ?_⟩
      have h1 := Finset.card_le_card h
      rw [hR, Finset.card_empty] at h1
      omega
    have h := Finset.single_le_sum (f := partWeight E δ J)
      (fun S _ => (partWeight_pos S).le) hmem
    rw [partWeight_empty] at h
    exact h
  · have hsplit := Finset.sum_filter_add_sum_filter_not ω.powerset (fun S => R ⊆ S)
      (partWeight E δ J)
    have hfull : ∑ S ∈ ω.powerset.filter (fun S => R ⊆ S), partWeight E δ J S ≤ 1 := by
      have hsub : ω.powerset.filter (fun S => R ⊆ S) ⊆ {R} := by
        intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        exact Finset.mem_singleton.mpr (Finset.Subset.antisymm (hS.1.trans hω) hS.2)
      have h := Finset.sum_le_sum_of_subset_of_nonneg (f := partWeight E δ J) hsub
        (fun S _ _ => (partWeight_pos S).le)
      rw [Finset.sum_singleton] at h
      exact h.trans (partWeight_le_one hδ0 R)
    linarith
  · have hsplit := Finset.sum_filter_add_sum_filter_not ω.powerset (fun S => R ⊆ S)
      (partWeightWith E δ J R)
    have hfull : 0 ≤ ∑ S ∈ ω.powerset.filter (fun S => R ⊆ S), partWeightWith E δ J R S :=
      Finset.sum_nonneg fun S _ => partWeightWith_nonneg R S
    have hnf : Real.exp (-1) * ∑ S ∈ ω.powerset.filter (fun S => ¬ R ⊆ S), partWeight E δ J S ≤
        ∑ S ∈ ω.powerset.filter (fun S => ¬ R ⊆ S), partWeightWith E δ J R S := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS => ?_
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      rw [partWeightWith_of_not_subset hS.2, mul_comm (Real.exp (-1))]
      have hc := (cost_le hδ0 hδ (card_le_two hR hω hS.1 hS.2)).1
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (partWeight_pos S).le
    linarith

/-- `0 < W⁺`. -/
theorem sum_partWeightWith_pos (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 3) (hR : #R = 3) (hω : ω ⊆ R) :
    0 < ∑ S ∈ ω.powerset, partWeightWith E δ J R S := by
  obtain ⟨N, hN, -, h⟩ := sum_filter_bounds (E := E) (J := J) hδ0 hδ hR hω
  have h1 : 0 < Real.exp (-1) * N := mul_pos (Real.exp_pos _) (by linarith)
  linarith

/-- `W⁺ ≤ W`. -/
theorem sum_partWeightWith_le (hδ0 : 0 ≤ δ) (R ω : Finset V) :
    ∑ S ∈ ω.powerset, partWeightWith E δ J R S ≤ ∑ S ∈ ω.powerset, partWeight E δ J S :=
  Finset.sum_le_sum fun S _ => partWeightWith_le hδ0 R S

/-- `W ≤ 2 e W⁺`. -/
theorem sum_partWeight_le_mul (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 3) (hR : #R = 3) (hω : ω ⊆ R) :
    ∑ S ∈ ω.powerset, partWeight E δ J S ≤
      2 * Real.exp 1 * ∑ S ∈ ω.powerset, partWeightWith E δ J R S := by
  obtain ⟨N, hN, hW, h⟩ := sum_filter_bounds (E := E) (J := J) hδ0 hδ hR hω
  have h1 := mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le
  have h2 : Real.exp 1 * (Real.exp (-1) * N) = N := by
    rw [← mul_assoc, ← Real.exp_add]
    norm_num
  rw [h2] at h1
  linarith

/-- `W - W⁺ ≤ 3 G`. -/
theorem sum_partWeight_sub_le (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 3) (hR : #R = 3) (hω : ω ⊆ R) :
    ∑ S ∈ ω.powerset, partWeight E δ J S - ∑ S ∈ ω.powerset, partWeightWith E δ J R S ≤
      3 * ∑ S ∈ ω.powerset, partWeight E δ J S * partGain δ #S := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun S hS => ?_
  rw [Finset.mem_powerset] at hS
  have hp := partWeight_pos (E := E) (δ := δ) (J := J) S
  by_cases h : R ⊆ S
  · have hSR : S = R := Finset.Subset.antisymm (hS.trans hω) h
    rw [partWeightWith_of_subset h, hSR, hR, partGain_three]
    rw [hSR] at hp
    linarith
  · rw [partWeightWith_of_not_subset h]
    have hc := (cost_le hδ0 hδ (card_le_two hR hω hS h)).2
    have he : 1 - Real.exp (-cost δ #S) ≤ cost δ #S := by
      have := Real.add_one_le_exp (-cost δ #S)
      linarith
    have h1 := mul_le_mul_of_nonneg_left (he.trans hc) hp.le
    linarith

end Factors

namespace IsCycleFree

variable {E : Finset (Finset V)} {v : V} {J T : Finset V}

/-- Adding `v` to `J ∪ T` adds at most `∑ e, C(|T ∩ ω e|, k - 1)` sets of `k` vertices inside
an edge, the sum over the edges through `v`. -/
theorem card_shadow_insert_le_sum (hE : IsCycleFree E) (hJN : Disjoint J (nbhd E v))
    (ω : Finset V → Finset V) (hω : ∀ e ∈ edgesAt E v, ω e ⊆ e.erase v)
    (hT : T ⊆ (edgesAt E v).biUnion ω) (k : ℕ) :
    #(shadow E k (insert v (J ∪ T))) ≤
      #(shadow E k (J ∪ T)) + ∑ e ∈ edgesAt E v, (#(T ∩ ω e)).choose (k - 1) := by
  have hsub : shadow E k (insert v (J ∪ T)) ⊆ shadow E k (J ∪ T) ∪
      (edgesAt E v).biUnion fun e => ((T ∩ ω e).powersetCard (k - 1)).image (insert v) := by
    intro f hf
    unfold shadow at hf ⊢
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hf
    obtain ⟨⟨hfsub, hfk⟩, g, hg, hfg⟩ := hf
    by_cases hvf : v ∈ f
    · have hgD : g ∈ edgesAt E v := mem_edgesAt.mpr ⟨hg, hfg hvf⟩
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hgD,
        Finset.mem_image.mpr ⟨f.erase v, ?_, Finset.insert_erase hvf⟩⟩)
      refine Finset.mem_powersetCard.mpr ⟨fun y hy => ?_, ?_⟩
      · rw [Finset.mem_erase] at hy
        have hyg : y ∈ g.erase v := Finset.mem_erase.mpr ⟨hy.1, hfg hy.2⟩
        have hyN : y ∈ nbhd E v := mem_nbhd_of_mem hgD hyg
        have hyT : y ∈ T := by
          rcases Finset.mem_insert.mp (hfsub hy.2) with h | h
          · exact absurd h hy.1
          · rcases Finset.mem_union.mp h with h1 | h1
            · exact absurd hyN (Finset.disjoint_left.mp hJN h1)
            · exact h1
        obtain ⟨e', he', hye'⟩ := Finset.mem_biUnion.mp (hT hyT)
        have hee : e' = g := hE.eq_of_mem_erase he' hgD (hω e' he' hye') hyg
        rw [← hee]
        exact Finset.mem_inter.mpr ⟨hyT, hye'⟩
      · rw [Finset.card_erase_of_mem hvf, hfk]
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨fun y hy => ?_, hfk⟩, g, hg, hfg⟩)
      exact (Finset.mem_insert.mp (hfsub hy)).resolve_left fun h => hvf (h ▸ hy)
  have h3 : #((edgesAt E v).biUnion fun e =>
      ((T ∩ ω e).powersetCard (k - 1)).image (insert v)) ≤
      ∑ e ∈ edgesAt E v, (#(T ∩ ω e)).choose (k - 1) :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ => by
      have h := Finset.card_image_le (s := (T ∩ ω e).powersetCard (k - 1)) (f := insert v)
      rw [Finset.card_powersetCard] at h
      exact h)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left h3 _))

end IsCycleFree

namespace IsLocallySparse

variable {E : Finset (Finset V)} {v : V} {J T : Finset V}

/-- **The exponent of `J ∪ T`, edge by edge.** -/
theorem expo_union (hE : IsLocallySparse E) (ω : Finset V → Finset V)
    (hω : ∀ e ∈ edgesAt E v, ω e ⊆ e.erase v) (hT : T ⊆ (edgesAt E v).biUnion ω) (δ : ℝ) :
    expo E δ (J ∪ T) = expo E δ J +
      ∑ e ∈ edgesAt E v, (expo E δ (J ∪ (T ∩ ω e)) - expo E δ J) := by
  have h2 := hE.card_shadow_union (X := J) ω hω hT 2
  have h3 := hE.card_shadow_union (X := J) ω hω hT 3
  have hs : ∑ e ∈ edgesAt E v, (expo E δ (J ∪ (T ∩ ω e)) - expo E δ J) =
      2 * δ ^ 2 * ∑ e ∈ edgesAt E v,
        ((#(shadow E 2 (J ∪ (T ∩ ω e))) : ℝ) - #(shadow E 2 J)) +
      δ * ∑ e ∈ edgesAt E v, ((#(shadow E 3 (J ∪ (T ∩ ω e))) : ℝ) - #(shadow E 3 J)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold expo
    ring
  rw [hs]
  unfold expo
  rw [h2, h3]
  ring

/-- **The weight of `J ∪ T` is a product over the edges through `v`.** -/
theorem exp_neg_expo_union (hE : IsLocallySparse E) (ω : Finset V → Finset V)
    (hω : ∀ e ∈ edgesAt E v, ω e ⊆ e.erase v) (hT : T ⊆ (edgesAt E v).biUnion ω) (δ : ℝ) :
    Real.exp (-expo E δ (J ∪ T)) =
      Real.exp (-expo E δ J) * ∏ e ∈ edgesAt E v, partWeight E δ J (T ∩ ω e) := by
  have h : ∏ e ∈ edgesAt E v, partWeight E δ J (T ∩ ω e) =
      Real.exp (∑ e ∈ edgesAt E v, -(expo E δ (J ∪ (T ∩ ω e)) - expo E δ J)) := by
    rw [Real.exp_sum]
    rfl
  rw [h, ← Real.exp_add, hE.expo_union ω hω hT δ, Finset.sum_neg_distrib, neg_add]

/-- **Adding `v` raises the exponent by at most the costs of the parts.** -/
theorem expo_insert_le (hE : IsLocallySparse E) (hJN : Disjoint J (nbhd E v))
    (ω : Finset V → Finset V) (hω : ∀ e ∈ edgesAt E v, ω e ⊆ e.erase v)
    (hT : T ⊆ (edgesAt E v).biUnion ω) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    expo E δ (insert v (J ∪ T)) ≤
      expo E δ (J ∪ T) + ∑ e ∈ edgesAt E v, cost δ #(T ∩ ω e) := by
  have h2 := hE.card_shadow_insert_le_sum hJN ω hω hT 2
  have h3 := hE.card_shadow_insert_le_sum hJN ω hω hT 3
  simp only [show 2 - 1 = 1 from rfl, Nat.choose_one_right] at h2
  simp only [show 3 - 1 = 2 from rfl] at h3
  have r2 : (#(shadow E 2 (insert v (J ∪ T))) : ℝ) ≤
      #(shadow E 2 (J ∪ T)) + ∑ e ∈ edgesAt E v, (#(T ∩ ω e) : ℝ) := by
    exact_mod_cast h2
  have r3 : (#(shadow E 3 (insert v (J ∪ T))) : ℝ) ≤
      #(shadow E 3 (J ∪ T)) + ∑ e ∈ edgesAt E v, ((#(T ∩ ω e)).choose 2 : ℝ) := by
    exact_mod_cast h3
  have hs : ∑ e ∈ edgesAt E v, cost δ #(T ∩ ω e) =
      2 * δ ^ 2 * ∑ e ∈ edgesAt E v, (#(T ∩ ω e) : ℝ) +
        δ * ∑ e ∈ edgesAt E v, ((#(T ∩ ω e)).choose 2 : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rfl
  rw [hs]
  unfold expo
  have p2 := mul_le_mul_of_nonneg_left r2
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg δ))
  have p3 := mul_le_mul_of_nonneg_left r3 hδ0
  linarith

end IsLocallySparse

end SparseHypergraph
