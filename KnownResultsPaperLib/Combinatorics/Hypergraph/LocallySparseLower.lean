module

public import KnownResults.Combinatorics.Hypergraph.SparseIndepOdds
public import KnownResultsPaperLib.Combinatorics.Hypergraph.LocallySparseWeights

/-!
# Independent sets of sparse hypergraphs: the lower bound

Let `E` be a linear hypergraph with edges of 4 vertices and no 3-cycle
(`SparseHypergraph.IsLocallySparse`), with the weights `exp (-expo I)` on its independent sets
(`LocallySparseUpper.lean`). For every vertex `v` the weighted average of `gain v I` is at least
`log A / (48 e)` (`IsLocallySparse.mul_sum_le_sum_mul_gain`): the independent sets are sorted by
their part `J` away from `v` and its neighbours, and for each `J` the sum is a product over the
edges through `v` (`LocallySparseWeights.lean`), to which `Real.log_div_mul_le_of_prod` applies.

With the upper bound `sum_weight_mul_sum_gain_le` on the same average this gives an
independent set `I` with
`log A / (48 e) * |V| ≤ |I| * (A + 3 d δ² + (2 + log A) / δ)`
(`IsLocallySparse.exists_indepSets_mul_card_ge`), for degrees at most `d ≤ A³`, `A ≥ 16` and
`0 < δ ≤ 1/3`.

## Sources

* J. Verstraëte, C. Wilson, *Independent sets in hypergraphs*, arXiv:2409.19908: Theorem 1,
  p. 2, and its proof, sections 3.3 to 3.5, pp. 5–8.
* `notes/problems/green31-hypergraph-theorem.md`, points 6 to 12 (the proof followed here).
-/

@[expose] public section

open Finset

namespace SparseHypergraph

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Finset V)} {v : V}
  {J : Finset V}

namespace IsCycleFree

/-- The free parts of two different edges through `v` are disjoint. -/
lemma freePart_disjoint (hE : IsCycleFree E) (J : Finset V) :
    ∀ e ∈ edgesAt E v, ∀ e' ∈ edgesAt E v, e ≠ e' →
      Disjoint (freePart E J v e) (freePart E J v e') := fun e he e' he' hne =>
  Finset.disjoint_left.mpr fun _ hx hx' =>
    hne (hE.eq_of_mem_erase he he' (freePart_subset J e hx) (freePart_subset J e' hx'))

/-- **A sum over the independent sets with a given part away from `v`**, as a sum over the sets
`T` of free vertices: the sets `J ∪ T`, and the sets `J ∪ T ∪ {v}` for `T` containing no edge
through `v` minus `v`. -/
theorem sum_filter_sdiff_eq (hE : IsCycleFree E) (hJ : J ∈ indepSets E)
    (hJB : Disjoint J (insert v (nbhd E v))) (f : Finset V → ℝ) :
    ∑ I ∈ (indepSets E).filter (fun I => I \ insert v (nbhd E v) = J), f I =
      ∑ T ∈ (freeSet E J v).powerset, f (J ∪ T) +
        ∑ T ∈ (freeSet E J v).powerset.filter (fun T => ∀ e ∈ edgesAt E v, ¬ e.erase v ⊆ T),
          f (insert v (J ∪ T)) := by
  have hJN : Disjoint J (nbhd E v) :=
    Finset.disjoint_left.mpr fun x hx hxN =>
      Finset.disjoint_left.mp hJB hx (Finset.mem_insert_of_mem hxN)
  have hTN : ∀ T ∈ (freeSet E J v).powerset, T ⊆ nbhd E v := fun T hT =>
    (Finset.mem_powerset.mp hT).trans (freeSet_subset_nbhd J)
  have hrec0 : ∀ T : Finset V, T ⊆ nbhd E v → (J ∪ T) ∩ nbhd E v = T := by
    intro T hT
    ext x
    rw [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hN⟩
      · exact absurd hN (Finset.disjoint_left.mp hJN h)
      · exact h
    · intro h
      exact ⟨Or.inr h, hT h⟩
  have hrec1 : ∀ T : Finset V, T ⊆ nbhd E v → insert v (J ∪ T) ∩ nbhd E v = T := by
    intro T hT
    ext x
    rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨h | h | h, hN⟩
      · rw [h] at hN
        exact absurd hN notMem_nbhd
      · exact absurd hN (Finset.disjoint_left.mp hJN h)
      · exact h
    · intro h
      exact ⟨Or.inr (Or.inr h), hT h⟩
  have inj0 : Set.InjOn (fun T => J ∪ T) ((freeSet E J v).powerset : Set (Finset V)) := by
    intro T hT T' hT' h
    have h1 : T ∈ (freeSet E J v).powerset := hT
    have h2 : T' ∈ (freeSet E J v).powerset := hT'
    have h3 : J ∪ T = J ∪ T' := h
    calc T = (J ∪ T) ∩ nbhd E v := (hrec0 T (hTN T h1)).symm
      _ = (J ∪ T') ∩ nbhd E v := by rw [h3]
      _ = T' := hrec0 T' (hTN T' h2)
  have inj1 : Set.InjOn (fun T => insert v (J ∪ T))
      (((freeSet E J v).powerset.filter fun T => ∀ e ∈ edgesAt E v, ¬ e.erase v ⊆ T :
        Finset (Finset V)) : Set (Finset V)) := by
    intro T hT T' hT' h
    have h1 : T ∈ (freeSet E J v).powerset.filter fun T => ∀ e ∈ edgesAt E v, ¬ e.erase v ⊆ T :=
      hT
    have h2 : T' ∈ (freeSet E J v).powerset.filter fun T => ∀ e ∈ edgesAt E v, ¬ e.erase v ⊆ T :=
      hT'
    have h3 : insert v (J ∪ T) = insert v (J ∪ T') := h
    calc T = insert v (J ∪ T) ∩ nbhd E v := (hrec1 T (hTN T (Finset.mem_filter.mp h1).1)).symm
      _ = insert v (J ∪ T') ∩ nbhd E v := by rw [h3]
      _ = T' := hrec1 T' (hTN T' (Finset.mem_filter.mp h2).1)
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((indepSets E).filter fun I => I \ insert v (nbhd E v) = J) (fun I => v ∈ I) f
  rw [hE.filter_mem_eq_image hJ hJB, hE.filter_notMem_eq_image hJ hJB,
    Finset.sum_image inj1, Finset.sum_image inj0] at hsplit
  rw [← hsplit, add_comm]

end IsCycleFree

namespace IsLocallySparse

/-- The sets `J ∪ T`: their weights add up to a product over the edges through `v`. -/
theorem sum_exp_neg_expo_union (hE : IsLocallySparse E) (J : Finset V) (δ : ℝ) :
    ∑ T ∈ (freeSet E J v).powerset, Real.exp (-expo E δ (J ∪ T)) =
      Real.exp (-expo E δ J) * ∏ e ∈ edgesAt E v,
        ∑ S ∈ (freePart E J v e).powerset, partWeight E δ J S := by
  unfold freeSet
  rw [← Finset.sum_powerset_biUnion_prod (edgesAt E v) (freePart E J v)
    (hE.freePart_disjoint J) (fun _ S => partWeight E δ J S), Finset.mul_sum]
  exact Finset.sum_congr rfl fun T hT => hE.exp_neg_expo_union (freePart E J v)
    (fun e _ => freePart_subset J e) (Finset.mem_powerset.mp hT) δ

/-- The sets `J ∪ T ∪ {v}`: their weights add up to at least a product over the edges through
`v`. -/
theorem mul_prod_le_sum_exp_neg_expo_insert (hE : IsLocallySparse E)
    (hJN : Disjoint J (nbhd E v)) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    Real.exp (-expo E δ J) * ∏ e ∈ edgesAt E v,
        ∑ S ∈ (freePart E J v e).powerset, partWeightWith E δ J (e.erase v) S ≤
      ∑ T ∈ (freeSet E J v).powerset.filter (fun T => ∀ e ∈ edgesAt E v, ¬ e.erase v ⊆ T),
        Real.exp (-expo E δ (insert v (J ∪ T))) := by
  unfold freeSet
  have hω : ∀ e ∈ edgesAt E v, freePart E J v e ⊆ e.erase v := fun e _ => freePart_subset J e
  have hprod := Finset.sum_powerset_biUnion_prod (edgesAt E v) (freePart E J v)
    (hE.freePart_disjoint J) (fun e S => partWeightWith E δ J (e.erase v) S)
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((edgesAt E v).biUnion (freePart E J v)).powerset
    (fun T => ∀ e ∈ edgesAt E v, ¬ e.erase v ⊆ T)
    (fun T => ∏ e ∈ edgesAt E v, partWeightWith E δ J (e.erase v) (T ∩ freePart E J v e))
  have hzero : ∑ T ∈ ((edgesAt E v).biUnion (freePart E J v)).powerset.filter
      (fun T => ¬ ∀ e ∈ edgesAt E v, ¬ e.erase v ⊆ T),
      ∏ e ∈ edgesAt E v, partWeightWith E δ J (e.erase v) (T ∩ freePart E J v e) = 0 := by
    refine Finset.sum_eq_zero fun T hT => ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    obtain ⟨e, he, hsub⟩ : ∃ e ∈ edgesAt E v, e.erase v ⊆ T := by
      by_contra hcon
      exact hT.2 fun e he hsub => hcon ⟨e, he, hsub⟩
    refine Finset.prod_eq_zero he (partWeightWith_of_subset fun x hx =>
      Finset.mem_inter.mpr ⟨hsub hx, ?_⟩)
    obtain ⟨e', he', hxe'⟩ := Finset.mem_biUnion.mp (hT.1 (hsub hx))
    have hee : e' = e := hE.eq_of_mem_erase he' he (hω e' he' hxe') hx
    rw [← hee]
    exact hxe'
  rw [hzero, add_zero] at hsplit
  rw [← hprod, ← hsplit, Finset.mul_sum]
  refine Finset.sum_le_sum fun T hT => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  have hpe : ∏ e ∈ edgesAt E v, partWeightWith E δ J (e.erase v) (T ∩ freePart E J v e) =
      (∏ e ∈ edgesAt E v, partWeight E δ J (T ∩ freePart E J v e)) *
        Real.exp (-∑ e ∈ edgesAt E v, cost δ #(T ∩ freePart E J v e)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e he => partWeightWith_of_not_subset fun hsub =>
      hT.2 e he (hsub.trans Finset.inter_subset_left)
  rw [hpe, ← mul_assoc, ← hE.exp_neg_expo_union (freePart E J v) hω hT.1 δ, ← Real.exp_add]
  exact Real.exp_le_exp.mpr
    (by linarith [hE.expo_insert_le hJN (freePart E J v) hω hT.1 hδ0])

/-- The sets `J ∪ T`: their weights times what `v` counts for add up to at least the product
of the sums `W e` of the factors, times the sum over the edges of `G e / W e`. -/
theorem mul_prod_mul_sum_le_sum_mul_gain (hE : IsLocallySparse E) (hvJ : v ∉ J) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (A : ℝ) :
    Real.exp (-expo E δ J) *
        ((∏ e ∈ edgesAt E v, ∑ S ∈ (freePart E J v e).powerset, partWeight E δ J S) *
          ∑ e ∈ edgesAt E v,
            (∑ S ∈ (freePart E J v e).powerset, partWeight E δ J S * partGain δ #S) /
              ∑ S ∈ (freePart E J v e).powerset, partWeight E δ J S) ≤
      ∑ T ∈ (freeSet E J v).powerset,
        Real.exp (-expo E δ (J ∪ T)) * gain E δ A v (J ∪ T) := by
  have hω : ∀ e ∈ edgesAt E v, freePart E J v e ⊆ e.erase v := fun e _ => freePart_subset J e
  have hWpos : ∀ e : Finset V, 0 < ∑ S ∈ (freePart E J v e).powerset, partWeight E δ J S :=
    fun e => Finset.sum_pos (fun S _ => partWeight_pos S)
      ⟨∅, Finset.empty_mem_powerset _⟩
  have hmd : ∀ a b : ℝ, 0 < b → a = b * (a / b) := fun a b hb => by
    rw [div_eq_mul_inv, mul_comm a, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
  -- one edge `e` singled out: the product over the edges, with the gain of the part on `e`
  have hone : ∀ e ∈ edgesAt E v,
      ∑ T ∈ (freeSet E J v).powerset, (∏ e' ∈ edgesAt E v,
        partWeight E δ J (T ∩ freePart E J v e')) * partGain δ #(T ∩ freePart E J v e) =
      (∏ e' ∈ edgesAt E v, ∑ S ∈ (freePart E J v e').powerset, partWeight E δ J S) *
        ((∑ S ∈ (freePart E J v e).powerset, partWeight E δ J S * partGain δ #S) /
          ∑ S ∈ (freePart E J v e).powerset, partWeight E δ J S) := by
    intro e he
    have hprod := Finset.sum_powerset_biUnion_prod (edgesAt E v) (freePart E J v)
      (hE.freePart_disjoint J)
      (fun e' S => partWeight E δ J S * if e' = e then partGain δ #S else 1)
    have hl : ∀ T : Finset V, ∏ e' ∈ edgesAt E v, (partWeight E δ J (T ∩ freePart E J v e') *
        if e' = e then partGain δ #(T ∩ freePart E J v e') else 1) =
        (∏ e' ∈ edgesAt E v, partWeight E δ J (T ∩ freePart E J v e')) *
          partGain δ #(T ∩ freePart E J v e) := by
      intro T
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' (edgesAt E v) e
        (fun e' => partGain δ #(T ∩ freePart E J v e'))]
      simp only [he, ↓reduceIte]
    have hr : ∀ e' ∈ edgesAt E v, ∑ S ∈ (freePart E J v e').powerset,
        (partWeight E δ J S * if e' = e then partGain δ #S else 1) =
        (∑ S ∈ (freePart E J v e').powerset, partWeight E δ J S) *
          if e' = e then (∑ S ∈ (freePart E J v e').powerset,
            partWeight E δ J S * partGain δ #S) /
              ∑ S ∈ (freePart E J v e').powerset, partWeight E δ J S else 1 := by
      intro e' _
      by_cases h : e' = e
      · subst h
        simp only [↓reduceIte]
        exact hmd _ _ (hWpos e')
      · simp only [h, ↓reduceIte, mul_one]
    rw [Finset.sum_congr rfl fun T _ => hl T, Finset.prod_congr rfl hr,
      Finset.prod_mul_distrib, Finset.prod_ite_eq' (edgesAt E v) e
        (fun e' => (∑ S ∈ (freePart E J v e').powerset,
          partWeight E δ J S * partGain δ #S) /
            ∑ S ∈ (freePart E J v e').powerset, partWeight E δ J S)] at hprod
    simp only [he, ↓reduceIte] at hprod
    exact hprod
  rw [Finset.mul_sum, Finset.sum_congr rfl fun e he => (hone e he).symm, Finset.sum_comm,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun T hT => ?_
  rw [Finset.mem_powerset] at hT
  have hTN : T ⊆ nbhd E v := hT.trans (freeSet_subset_nbhd J)
  rw [← Finset.mul_sum, ← mul_assoc, ← hE.exp_neg_expo_union (freePart E J v) hω hT δ]
  exact mul_le_mul_of_nonneg_left
    (hE.sum_partGain_le_gain hvJ (freePart E J v) hω hTN hδ0 A) (Real.exp_pos _).le

/-- **The bound for one vertex and one part `J` away from it.** -/
theorem mul_sum_filter_le (hE : IsLocallySparse E) (hJ : J ∈ indepSets E)
    (hJB : Disjoint J (insert v (nbhd E v))) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 3) {A : ℝ}
    (hA : 16 ≤ A) :
    Real.log A / (8 * (2 * Real.exp 1 * 3)) *
        ∑ I ∈ (indepSets E).filter (fun I => I \ insert v (nbhd E v) = J),
          Real.exp (-expo E δ I) ≤
      ∑ I ∈ (indepSets E).filter (fun I => I \ insert v (nbhd E v) = J),
        Real.exp (-expo E δ I) * gain E δ A v I := by
  have hvJ : v ∉ J := fun h => Finset.disjoint_left.mp hJB h (Finset.mem_insert_self _ _)
  have hJN : Disjoint J (nbhd E v) :=
    Finset.disjoint_left.mpr fun x hx hxN =>
      Finset.disjoint_left.mp hJB hx (Finset.mem_insert_of_mem hxN)
  have hω : ∀ e ∈ edgesAt E v, freePart E J v e ⊆ e.erase v := fun e _ => freePart_subset J e
  have hR : ∀ e ∈ edgesAt E v, #(e.erase v) = 3 := fun e he => by
    rw [Finset.card_erase_of_mem (mem_edgesAt.mp he).2, hE.card_eq e (mem_edgesAt.mp he).1]
  have hρ : (1 : ℝ) ≤ 2 * Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hl := Real.log_div_mul_le_of_prod (edgesAt E v)
    (fun e => ∑ S ∈ (freePart E J v e).powerset, partWeight E δ J S)
    (fun e => ∑ S ∈ (freePart E J v e).powerset, partWeightWith E δ J (e.erase v) S)
    (fun e => ∑ S ∈ (freePart E J v e).powerset, partWeight E δ J S * partGain δ #S)
    hA hρ (by norm_num : (1 : ℝ) ≤ 3)
    (fun e he => sum_partWeightWith_pos hδ0 hδ (hR e he) (hω e he))
    (fun e _ => sum_partWeightWith_le hδ0 (e.erase v) (freePart E J v e))
    (fun e he => sum_partWeight_le_mul hδ0 hδ (hR e he) (hω e he))
    (fun e he => sum_partWeight_sub_le hδ0 hδ (hR e he) (hω e he))
  have a0 := hE.sum_exp_neg_expo_union (v := v) J δ
  have a1 := hE.mul_prod_le_sum_exp_neg_expo_insert hJN hδ0
  have ag := hE.mul_prod_mul_sum_le_sum_mul_gain hvJ hδ0 A
  have hs1 := hE.sum_filter_sdiff_eq hJ hJB (fun I => Real.exp (-expo E δ I))
  have hs2 := hE.sum_filter_sdiff_eq hJ hJB (fun I => Real.exp (-expo E δ I) * gain E δ A v I)
  have hg : ∑ T ∈ (freeSet E J v).powerset.filter
      (fun T => ∀ e ∈ edgesAt E v, ¬ e.erase v ⊆ T),
      Real.exp (-expo E δ (insert v (J ∪ T))) * gain E δ A v (insert v (J ∪ T)) =
      A * ∑ T ∈ (freeSet E J v).powerset.filter
        (fun T => ∀ e ∈ edgesAt E v, ¬ e.erase v ⊆ T),
        Real.exp (-expo E δ (insert v (J ∪ T))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hgA : gain E δ A v (insert v (J ∪ T)) = A := by
      simp only [gain, Finset.mem_insert_self, ↓reduceIte]
    rw [hgA, mul_comm]
  have hLA : Real.log A / (8 * (2 * Real.exp 1 * 3)) ≤ A := by
    have h1 : (1 : ℝ) ≤ 8 * (2 * Real.exp 1 * 3) := by linarith
    have h2 : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
    have h3 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < A)
    have h4 := div_le_self h2 h1
    linarith
  have key : ∀ c PW PWp Q S1 S0g L : ℝ, 0 ≤ c → L ≤ A →
      L * (PW + PWp) ≤ A * PWp + PW * Q → c * PWp ≤ S1 → c * (PW * Q) ≤ S0g →
      L * (c * PW + S1) ≤ S0g + A * S1 := by
    intro c PW PWp Q S1 S0g L hc hL h1 h2 h3
    have m1 := mul_le_mul_of_nonneg_left h1 hc
    have m2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hL)
    linarith
  rw [hs1, hs2, hg, a0]
  exact key _ _ _ _ _ _ _ (Real.exp_pos _).le hLA hl a1 ag

/-- **The bound for one vertex**: with the weights `exp (-expo I)` on the independent sets, the
average of `gain v I` is at least `log A / (48 e)`. -/
theorem mul_sum_le_sum_mul_gain (hE : IsLocallySparse E) (v : V) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 3) {A : ℝ} (hA : 16 ≤ A) :
    Real.log A / (8 * (2 * Real.exp 1 * 3)) * ∑ I ∈ indepSets E, Real.exp (-expo E δ I) ≤
      ∑ I ∈ indepSets E, Real.exp (-expo E δ I) * gain E δ A v I := by
  have hmaps : ∀ I ∈ indepSets E, I \ insert v (nbhd E v) ∈
      (indepSets E).image fun I => I \ insert v (nbhd E v) := fun I hI =>
    Finset.mem_image_of_mem _ hI
  have e1 := Finset.sum_fiberwise_of_maps_to hmaps (fun I => Real.exp (-expo E δ I))
  have e2 := Finset.sum_fiberwise_of_maps_to hmaps
    (fun I => Real.exp (-expo E δ I) * gain E δ A v I)
  rw [← e1, ← e2, Finset.mul_sum]
  refine Finset.sum_le_sum fun J hJ => ?_
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hJ
  exact hE.mul_sum_filter_le (indepSets_of_subset hI Finset.sdiff_subset)
    Finset.sdiff_disjoint hδ0 hδ hA

/-- **An independent set from the two bounds.** In a linear hypergraph with edges of 4 vertices,
no 3-cycle and degrees at most `d ≤ A³`, with `A ≥ 16` and `0 < δ ≤ 1/3`, some independent set
`I` has `log A / (48 e) * |V| ≤ |I| * (A + 3 d δ² + (2 + log A) / δ)`. -/
theorem exists_indepSets_mul_card_ge (hE : IsLocallySparse E) {d : ℝ} (hd : 0 ≤ d)
    (hdeg : ∀ v : V, (#(E.filter (v ∈ ·)) : ℝ) ≤ d) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 3)
    {A : ℝ} (hA : 16 ≤ A) (hdA : d ≤ A ^ 3) (hV : 0 < Fintype.card V) :
    ∃ I ∈ indepSets E, Real.log A / (8 * (2 * Real.exp 1 * 3)) * (Fintype.card V : ℝ) ≤
      #I * (A + 3 * d * δ ^ 2 + (2 + Real.log A) / δ) := by
  have hne : (indepSets E).Nonempty := ⟨∅, mem_indepSets.mpr fun e he hsub => by
    have h := Finset.card_le_card hsub
    rw [hE.card_eq e he, Finset.card_empty] at h
    omega⟩
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image (indepSets E) (fun I => #I) hne
  refine ⟨I, hI, ?_⟩
  have hup := sum_weight_mul_sum_gain_le hE.card_eq hE.inter_le hd hdeg hδ0
    (by linarith : (1 : ℝ) ≤ A) hdA hmax hV
  have hlow : ∑ _v : V, Real.log A / (8 * (2 * Real.exp 1 * 3)) *
      ∑ I ∈ indepSets E, Real.exp (-expo E δ I) ≤
      ∑ v : V, ∑ I ∈ indepSets E, Real.exp (-expo E δ I) * gain E δ A v I :=
    Finset.sum_le_sum fun v _ => hE.mul_sum_le_sum_mul_gain v hδ0.le hδ hA
  have hswap : ∑ v : V, ∑ I ∈ indepSets E, Real.exp (-expo E δ I) * gain E δ A v I =
      ∑ I ∈ indepSets E, Real.exp (-expo E δ I) * ∑ v : V, gain E δ A v I := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun I _ => by rw [Finset.mul_sum]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hswap] at hlow
  have hW : 0 < ∑ I ∈ indepSets E, Real.exp (-expo E δ I) :=
    Finset.sum_pos (fun I _ => Real.exp_pos _) hne
  have h := hlow.trans hup
  refine le_of_mul_le_mul_left ?_ hW
  calc (∑ I ∈ indepSets E, Real.exp (-expo E δ I)) *
        (Real.log A / (8 * (2 * Real.exp 1 * 3)) * (Fintype.card V : ℝ))
      = (Fintype.card V : ℝ) * (Real.log A / (8 * (2 * Real.exp 1 * 3)) *
          ∑ I ∈ indepSets E, Real.exp (-expo E δ I)) := by ring
    _ ≤ (∑ I ∈ indepSets E, Real.exp (-expo E δ I)) *
          (#I * (A + 3 * d * δ ^ 2) + #I * (2 + Real.log A) / δ) := h
    _ = (∑ I ∈ indepSets E, Real.exp (-expo E δ I)) *
          (#I * (A + 3 * d * δ ^ 2 + (2 + Real.log A) / δ)) := by ring

end IsLocallySparse

end SparseHypergraph
