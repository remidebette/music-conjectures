module

public import KnownResults.Combinatorics.Hypergraph.SparseIndepBounds
public import KnownResultsPaperLib.Combinatorics.Hypergraph.RandomSubset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Independent sets of sparse hypergraphs: the weights and the upper bound

A hypergraph is here a family `E` of *edges*, sets of 4 vertices of a finite type `V`; it is
*linear* when two edges have at most one common vertex. A set of vertices is *independent* when
it contains no edge. This file sets up the proof of Verstraëte and Wilson that a linear
hypergraph without 3-cycles and with degrees at most `d` has an independent set of about
`n (log d / d) ^ (1/3)` vertices, and proves its first half.

For a real `δ > 0`, an independent set `I` gets the exponent
`expo E δ I = 2 δ² |∂₂ I| + δ |∂₃ I|`, where `∂ₖ I = shadow E k I` is the set of `k`-subsets of
`I` inside an edge, and the weight `exp (-expo E δ I)`. Each vertex `v` gets
`gain E δ A v I`: `A` when `v ∈ I`, and otherwise `δ²` for each vertex of `I` in an edge with
`v`, `δ` for each pair of `I` in an edge with `v`, and `1` for each triple of `I` in an edge
with `v`.

* `SparseHypergraph.sum_gain_le`: for every set `I`,
  `∑ v, gain v I ≤ (A + 3 d δ²) |I| + (2 δ |∂₂ I| + |∂₃ I|)`.
* `SparseHypergraph.sum_weight_mul_expo_le`: the weighted average of the exponent is at most
  the logarithm of the number of independent sets.
* `SparseHypergraph.exists_indepSets_card_ge`: an independent set of at least `3 n / (4 A)`
  vertices, when `d ≤ A ^ 3`.
* `SparseHypergraph.sum_weight_mul_sum_gain_le`: the upper bound. If no independent set has
  more than `m` vertices, the weighted sum of `∑ v, gain v I` over the independent sets is at
  most the sum of the weights times `m (A + 3 d δ²) + m (2 + log A) / δ`.

## Sources

* J. Verstraëte, C. Wilson, *Independent sets in hypergraphs*, arXiv:2409.19908: section 3.1,
  p. 4 (the weights and the quantity `X_v`, here `gain`), Claims 1 and 2, pp. 4–5 (the upper
  bound, there with a tail estimate where this file uses the entropy bound).
* `notes/problems/green31-hypergraph-theorem.md`, points 1 to 5 (the proof followed here).
* The sampling step is `Finset.exists_subset_avoiding`, on PaperLib's weights of a random
  subset (`PaperLib/Combinatorics/Hypergraph/Uniform.lean`, AI-written and agent-reviewed).
-/

@[expose] public section

open Finset

namespace SparseHypergraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The independent sets of the hypergraph with edges `E`: the sets containing no edge. -/
def indepSets (E : Finset (Finset V)) : Finset (Finset V) :=
  univ.filter fun I => ∀ e ∈ E, ¬ e ⊆ I

/-- The `k`-subsets of `I` that lie inside an edge. -/
def shadow (E : Finset (Finset V)) (k : ℕ) (I : Finset V) : Finset (Finset V) :=
  (I.powersetCard k).filter fun f => ∃ e ∈ E, f ⊆ e

/-- The vertices of `I` that share an edge with `v`. -/
def nbrs (E : Finset (Finset V)) (v : V) (I : Finset V) : Finset V :=
  I.filter fun u => ∃ e ∈ E, v ∈ e ∧ u ∈ e

/-- The `k`-subsets of `I` that lie inside an edge through `v`. -/
def link (E : Finset (Finset V)) (v : V) (k : ℕ) (I : Finset V) : Finset (Finset V) :=
  (I.powersetCard k).filter fun f => ∃ e ∈ E, v ∈ e ∧ f ⊆ e

/-- The exponent of the weight of `I`: `2 δ²` for each pair and `δ` for each triple of `I` inside
an edge. -/
noncomputable def expo (E : Finset (Finset V)) (δ : ℝ) (I : Finset V) : ℝ :=
  2 * δ ^ 2 * #(shadow E 2 I) + δ * #(shadow E 3 I)

/-- What the vertex `v` counts for, given `I`: `A` if `v ∈ I`, and otherwise `δ²`, `δ`, `1` for
each vertex, pair, triple of `I` in an edge with `v`. -/
noncomputable def gain (E : Finset (Finset V)) (δ A : ℝ) (v : V) (I : Finset V) : ℝ :=
  if v ∈ I then A else δ ^ 2 * #(nbrs E v I) + δ * #(link E v 2 I) + #(link E v 3 I)

variable {E : Finset (Finset V)}

lemma mem_indepSets {I : Finset V} : I ∈ indepSets E ↔ ∀ e ∈ E, ¬ e ⊆ I := by
  simp only [indepSets, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The degrees add up to 4 times the number of edges. -/
lemma sum_card_filter_mem (h4 : ∀ e ∈ E, #e = 4) : ∑ v : V, #(E.filter (v ∈ ·)) = 4 * #E := by
  have h1 : ∑ v : V, #(E.filter (v ∈ ·)) = ∑ e ∈ E, #((univ : Finset V).filter (· ∈ e)) := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [h1, Finset.sum_const_nat (m := 4), mul_comm]
  intro e he
  have h2 : (univ : Finset V).filter (· ∈ e) = e := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h2]
  exact h4 e he

private lemma sum_card_nbrs_le (h4 : ∀ e ∈ E, #e = 4) (I : Finset V) :
    ∑ v ∈ Iᶜ, #(nbrs E v I) ≤ ∑ u ∈ I, 3 * #(E.filter (u ∈ ·)) := by
  have h1 : ∑ v ∈ Iᶜ, #(nbrs E v I) =
      ∑ u ∈ I, #(Iᶜ.filter fun v => ∃ e ∈ E, v ∈ e ∧ u ∈ e) := by
    simp only [nbrs, Finset.card_filter]
    exact Finset.sum_comm
  rw [h1]
  refine Finset.sum_le_sum fun u hu => ?_
  have hsub : (Iᶜ.filter fun v => ∃ e ∈ E, v ∈ e ∧ u ∈ e) ⊆
      (E.filter (u ∈ ·)).biUnion fun e => e.erase u := by
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨hvI, e, he, hve, hue⟩ := hv
    have hvu : v ≠ u := fun h => (Finset.mem_compl.mp hvI) (h ▸ hu)
    exact Finset.mem_biUnion.mpr
      ⟨e, Finset.mem_filter.mpr ⟨he, hue⟩, Finset.mem_erase.mpr ⟨hvu, hve⟩⟩
  have h3 : ∑ e ∈ E.filter (u ∈ ·), #(e.erase u) = ∑ _e ∈ E.filter (u ∈ ·), 3 :=
    Finset.sum_congr rfl fun e he => by
      rw [Finset.mem_filter] at he
      rw [Finset.card_erase_of_mem he.2, h4 e he.1]
  calc #(Iᶜ.filter fun v => ∃ e ∈ E, v ∈ e ∧ u ∈ e)
      ≤ #((E.filter (u ∈ ·)).biUnion fun e => e.erase u) := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ E.filter (u ∈ ·), #(e.erase u) := Finset.card_biUnion_le
    _ = ∑ _e ∈ E.filter (u ∈ ·), 3 := h3
    _ = 3 * #(E.filter (u ∈ ·)) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sum_card_link_le (h4 : ∀ e ∈ E, #e = 4)
    (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → #(e ∩ f) ≤ 1) (I : Finset V) {k : ℕ} (hk : 2 ≤ k) :
    ∑ v ∈ Iᶜ, #(link E v k I) ≤ (4 - k) * #(shadow E k I) := by
  have h1 : ∑ v ∈ Iᶜ, #(link E v k I) =
      ∑ f ∈ I.powersetCard k, #(Iᶜ.filter fun v => ∃ e ∈ E, v ∈ e ∧ f ⊆ e) := by
    simp only [link, Finset.card_filter]
    exact Finset.sum_comm
  have h2 : ∀ f ∈ I.powersetCard k, #(Iᶜ.filter fun v => ∃ e ∈ E, v ∈ e ∧ f ⊆ e) ≤
      if ∃ e ∈ E, f ⊆ e then 4 - k else 0 := by
    intro f hf
    rw [Finset.mem_powersetCard] at hf
    have hfI := hf.1
    have hfk := hf.2
    split_ifs with hex
    · obtain ⟨e0, he0, hfe0⟩ := hex
      have hsub : (Iᶜ.filter fun v => ∃ e ∈ E, v ∈ e ∧ f ⊆ e) ⊆ e0 \ f := by
        intro v hv
        rw [Finset.mem_filter] at hv
        obtain ⟨hvI, e, he, hve, hfe⟩ := hv
        have hee : e = e0 := by
          by_contra hne
          have h5 := hlin e he e0 he0 hne
          have h6 : #f ≤ #(e ∩ e0) := Finset.card_le_card (Finset.subset_inter hfe hfe0)
          omega
        refine Finset.mem_sdiff.mpr ⟨hee ▸ hve, fun hvf => ?_⟩
        exact (Finset.mem_compl.mp hvI) (hfI hvf)
      have h7 := Finset.card_sdiff_add_card_eq_card hfe0
      have h8 := Finset.card_le_card hsub
      have h9 := h4 e0 he0
      omega
    · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro v - ⟨e, he, -, hfe⟩
      exact hex ⟨e, he, hfe⟩
  rw [h1]
  refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
  unfold shadow
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **The pointwise bound.** In a linear hypergraph with edges of 4 vertices and degrees at
most `d`, for every set `I` of vertices,
`∑ v, gain v I ≤ (A + 3 d δ²) |I| + (2 δ |∂₂ I| + |∂₃ I|)`. -/
theorem sum_gain_le (h4 : ∀ e ∈ E, #e = 4)
    (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → #(e ∩ f) ≤ 1) {d : ℝ}
    (hdeg : ∀ v : V, (#(E.filter (v ∈ ·)) : ℝ) ≤ d) {δ : ℝ} (hδ : 0 ≤ δ) (A : ℝ)
    (I : Finset V) :
    ∑ v : V, gain E δ A v I ≤
      (A + 3 * d * δ ^ 2) * #I + (2 * δ * #(shadow E 2 I) + #(shadow E 3 I)) := by
  rw [← Finset.sum_add_sum_compl I]
  have hI : ∑ v ∈ I, gain E δ A v I = A * #I := by
    have h : ∑ v ∈ I, gain E δ A v I = ∑ _v ∈ I, A :=
      Finset.sum_congr rfl fun v hv => by simp only [gain, hv, ↓reduceIte]
    rw [h, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hc : ∑ v ∈ Iᶜ, gain E δ A v I = δ ^ 2 * (∑ v ∈ Iᶜ, (#(nbrs E v I) : ℝ)) +
      δ * (∑ v ∈ Iᶜ, (#(link E v 2 I) : ℝ)) + ∑ v ∈ Iᶜ, (#(link E v 3 I) : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [gain, Finset.mem_compl.mp hv, ↓reduceIte]
  have b1 : (∑ v ∈ Iᶜ, (#(nbrs E v I) : ℝ)) ≤ 3 * d * #I := by
    have h := sum_card_nbrs_le h4 I
    have c1 : (∑ v ∈ Iᶜ, (#(nbrs E v I) : ℝ)) ≤ ∑ u ∈ I, 3 * (#(E.filter (u ∈ ·)) : ℝ) := by
      exact_mod_cast h
    refine c1.trans ?_
    calc ∑ u ∈ I, 3 * (#(E.filter (u ∈ ·)) : ℝ) ≤ ∑ _u ∈ I, 3 * d :=
          Finset.sum_le_sum fun u _ => by linarith [hdeg u]
      _ = 3 * d * #I := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have b2 : (∑ v ∈ Iᶜ, (#(link E v 2 I) : ℝ)) ≤ 2 * #(shadow E 2 I) := by
    have h : ∑ v ∈ Iᶜ, #(link E v 2 I) ≤ 2 * #(shadow E 2 I) :=
      sum_card_link_le h4 hlin I (le_refl 2)
    exact_mod_cast h
  have b3 : (∑ v ∈ Iᶜ, (#(link E v 3 I) : ℝ)) ≤ #(shadow E 3 I) := by
    have h : ∑ v ∈ Iᶜ, #(link E v 3 I) ≤ 1 * #(shadow E 3 I) :=
      sum_card_link_le h4 hlin I (by norm_num)
    rw [one_mul] at h
    exact_mod_cast h
  have p1 := mul_le_mul_of_nonneg_left b1 (sq_nonneg δ)
  have p2 := mul_le_mul_of_nonneg_left b2 hδ
  rw [hI, hc]
  linarith

/-- The empty set is independent and has exponent 0. -/
private lemma empty_mem_indepSets (h4 : ∀ e ∈ E, #e = 4) : (∅ : Finset V) ∈ indepSets E := by
  rw [mem_indepSets]
  intro e he hsub
  have h := h4 e he
  rw [Finset.subset_empty.mp hsub, Finset.card_empty] at h
  omega

omit [Fintype V] in
private lemma expo_empty (δ : ℝ) : expo E δ (∅ : Finset V) = 0 := by
  have h : ∀ k : ℕ, 0 < k → #(shadow E k (∅ : Finset V)) = 0 := fun k hk => by
    have h1 : #(shadow E k (∅ : Finset V)) ≤ #((∅ : Finset V).powersetCard k) :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_powersetCard, Finset.card_empty, Nat.choose_eq_zero_of_lt hk] at h1
    omega
  unfold expo
  rw [h 2 (by norm_num), h 3 (by norm_num)]
  simp

omit [Fintype V] in
lemma expo_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (I : Finset V) : 0 ≤ expo E δ I :=
  add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg δ)) (Nat.cast_nonneg _))
    (mul_nonneg hδ (Nat.cast_nonneg _))

/-- **The average of the exponent.** With the weights `exp (-expo I)` on the independent sets,
`∑ exp (-expo I) * expo I ≤ (∑ exp (-expo I)) * log N`, `N` the number of independent sets. -/
theorem sum_weight_mul_expo_le (h4 : ∀ e ∈ E, #e = 4) (δ : ℝ) :
    ∑ I ∈ indepSets E, Real.exp (-expo E δ I) * expo E δ I ≤
      (∑ I ∈ indepSets E, Real.exp (-expo E δ I)) * Real.log #(indepSets E) := by
  have hne : (indepSets E).Nonempty := ⟨∅, empty_mem_indepSets h4⟩
  have h := Finset.sum_exp_neg_mul_le (indepSets E) hne (expo E δ)
  have hW1 : 1 ≤ ∑ I ∈ indepSets E, Real.exp (-expo E δ I) := by
    have h1 := Finset.single_le_sum (f := fun I => Real.exp (-expo E δ I))
      (fun I _ => (Real.exp_pos _).le) (empty_mem_indepSets h4)
    simp only [expo_empty, neg_zero, Real.exp_zero] at h1
    exact h1
  have hlog : 0 ≤ Real.log (∑ I ∈ indepSets E, Real.exp (-expo E δ I)) := Real.log_nonneg hW1
  have hW0 : 0 ≤ ∑ I ∈ indepSets E, Real.exp (-expo E δ I) := by linarith
  nlinarith [mul_nonneg hW0 hlog]

/-- **A first independent set.** In a hypergraph with edges of 4 vertices and degrees at most
`d ≤ A ^ 3`, `A ≥ 1`, there is an independent set of at least `3 n / (4 A)` vertices. -/
theorem exists_indepSets_card_ge (h4 : ∀ e ∈ E, #e = 4) {d : ℝ}
    (hdeg : ∀ v : V, (#(E.filter (v ∈ ·)) : ℝ) ≤ d) {A : ℝ} (hA : 1 ≤ A) (hdA : d ≤ A ^ 3) :
    ∃ I ∈ indepSets E, 3 / 4 * (Fintype.card V : ℝ) / A ≤ #I := by
  have hA0 : 0 < A := by linarith
  have hA0' : A ≠ 0 := hA0.ne'
  have hq0 : 0 ≤ 1 / A := (div_pos one_pos hA0).le
  have hq1 : 1 / A ≤ 1 := (div_le_one hA0).mpr hA
  obtain ⟨X, hX, hcard⟩ := Finset.exists_subset_avoiding E (∅ : Finset (Finset V))
    (fun e he => Finset.card_pos.mp (by rw [h4 e he]; norm_num)) hq0 hq1 (le_refl (0 : ℝ))
  refine ⟨X, mem_indepSets.mpr hX, ?_⟩
  rw [Finset.sum_empty, zero_mul, sub_zero, mul_zero, sub_zero] at hcard
  have hsum : ∑ e ∈ E, (1 / A) ^ #e = #E * (1 / A) ^ 4 := by
    have h : ∑ e ∈ E, (1 / A) ^ #e = ∑ _e ∈ E, (1 / A) ^ 4 :=
      Finset.sum_congr rfl fun e he => by rw [h4 e he]
    rw [h, Finset.sum_const, nsmul_eq_mul]
  rw [hsum] at hcard
  -- `4 |E| ≤ n d`
  have hE : 4 * (#E : ℝ) ≤ Fintype.card V * d := by
    have h1 : ((∑ v : V, #(E.filter (v ∈ ·)) : ℕ) : ℝ) = ((4 * #E : ℕ) : ℝ) := by
      rw [sum_card_filter_mem h4]
    push_cast at h1
    rw [← h1]
    calc ∑ v : V, (#(E.filter (v ∈ ·)) : ℝ) ≤ ∑ _v : V, d := Finset.sum_le_sum fun v _ => hdeg v
      _ = Fintype.card V * d := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hn0 : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hq4 : 0 ≤ (1 / A) ^ 4 := by positivity
  have h2 : (#E : ℝ) * (1 / A) ^ 4 ≤ Fintype.card V * A ^ 3 / 4 * (1 / A) ^ 4 :=
    mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hdA hn0]) hq4
  have h3 : (Fintype.card V : ℝ) * A ^ 3 / 4 * (1 / A) ^ 4 =
      1 / 4 * (Fintype.card V : ℝ) / A := by
    field_simp
  have h4' : 1 / A * (Fintype.card V : ℝ) = (Fintype.card V : ℝ) / A := by ring
  have h5 : 3 / 4 * (Fintype.card V : ℝ) / A =
      (Fintype.card V : ℝ) / A - 1 / 4 * (Fintype.card V : ℝ) / A := by ring
  linarith

/-- **The upper bound.** In a linear hypergraph with edges of 4 vertices and degrees at most
`d ≤ A ^ 3`, let `m ≥ 1` bound the size of every independent set. With the weights
`exp (-expo I)`, `δ > 0`, the sum of `∑ v, gain v I` over the independent sets is at most the
sum of the weights times `m (A + 3 d δ²) + m (2 + log A) / δ`. -/
theorem sum_weight_mul_sum_gain_le (h4 : ∀ e ∈ E, #e = 4)
    (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → #(e ∩ f) ≤ 1) {d : ℝ} (hd : 0 ≤ d)
    (hdeg : ∀ v : V, (#(E.filter (v ∈ ·)) : ℝ) ≤ d) {δ : ℝ} (hδ : 0 < δ) {A : ℝ} (hA : 1 ≤ A)
    (hdA : d ≤ A ^ 3) {m : ℕ} (hm : ∀ I ∈ indepSets E, #I ≤ m) (hV : 0 < Fintype.card V) :
    ∑ I ∈ indepSets E, Real.exp (-expo E δ I) * ∑ v : V, gain E δ A v I ≤
      (∑ I ∈ indepSets E, Real.exp (-expo E δ I)) *
        (m * (A + 3 * d * δ ^ 2) + m * (2 + Real.log A) / δ) := by
  have hA0 : 0 < A := by linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ∑ I ∈ indepSets E, Real.exp (-expo E δ I) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by
    rw [hW]
    exact Finset.sum_nonneg fun I _ => (Real.exp_pos _).le
  -- the size `m` is at least `3 n / (4 A)`, and at least 1
  obtain ⟨I₀, hI₀, hI₀card⟩ := exists_indepSets_card_ge h4 hdeg hA hdA
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hm_lower : 3 / 4 * (Fintype.card V : ℝ) / A ≤ m :=
    hI₀card.trans (by exact_mod_cast hm I₀ hI₀)
  have hm0 : (0 : ℝ) < m :=
    lt_of_lt_of_le (div_pos (mul_pos (by norm_num) hn0) hA0) hm_lower
  have hm0' : 0 < m := by exact_mod_cast hm0
  have hmn : m ≤ Fintype.card V ∨ Fintype.card V < m := le_or_gt _ _
  -- the number of independent sets
  have hlogN : Real.log #(indepSets E) ≤ m * (2 + Real.log A) := by
    obtain ⟨m', hm', hm'pos, hm'n, hm'm⟩ : ∃ m' : ℕ, (∀ I ∈ indepSets E, #I ≤ m') ∧ 0 < m' ∧
        m' ≤ Fintype.card V ∧ m' ≤ m ∧ 3 / 4 * (Fintype.card V : ℝ) / A ≤ m' := by
      rcases hmn with h | h
      · exact ⟨m, hm, hm0', h, le_refl m, hm_lower⟩
      · refine ⟨Fintype.card V, fun I _ => Finset.card_le_univ I, hV, le_refl _, h.le, ?_⟩
        rw [div_le_iff₀ hA0]
        nlinarith [mul_le_mul_of_nonneg_left hA hn0.le]
    obtain ⟨hm'm, hm'lower⟩ := hm'm
    have hm'0 : (0 : ℝ) < m' := by exact_mod_cast hm'pos
    have hN := Finset.card_le_exp_mul_div_pow (indepSets E) hm'pos hm'n hm'
    have hNpos : (0 : ℝ) < #(indepSets E) := by
      exact_mod_cast Finset.card_pos.mpr ⟨∅, empty_mem_indepSets h4⟩
    have hXpos : 0 < Real.exp 1 * Fintype.card V / m' :=
      div_pos (mul_pos (Real.exp_pos 1) hn0) hm'0
    have hYpos : 0 < Real.exp 1 * (4 / 3 * A) := mul_pos (Real.exp_pos 1) (by linarith)
    have h1 : Real.log #(indepSets E) ≤ m' * Real.log (Real.exp 1 * Fintype.card V / m') := by
      rw [← Real.log_pow]
      exact (Real.log_le_log_iff hNpos (pow_pos hXpos _)).mpr hN
    -- `n / m' ≤ 4 A / 3`
    have h2 : Real.exp 1 * Fintype.card V / m' ≤ Real.exp 1 * (4 / 3 * A) := by
      rw [div_le_iff₀ hm'0]
      have h3 : (Fintype.card V : ℝ) ≤ 4 / 3 * A * m' := by
        have h4'' : 3 / 4 * (Fintype.card V : ℝ) ≤ m' * A := (div_le_iff₀ hA0).mp hm'lower
        linarith
      nlinarith [mul_le_mul_of_nonneg_left h3 (Real.exp_pos 1).le]
    have h3 : Real.log (Real.exp 1 * Fintype.card V / m') ≤ 2 + Real.log A := by
      have h4'' : Real.log (Real.exp 1 * Fintype.card V / m') ≤
          Real.log (Real.exp 1 * (4 / 3 * A)) :=
        (Real.log_le_log_iff hXpos hYpos).mpr h2
      rw [Real.log_mul (Real.exp_pos 1).ne' (mul_pos (by norm_num) hA0).ne',
        Real.log_mul (by norm_num) hA0.ne', Real.log_exp] at h4''
      have h5 : Real.log (4 / 3 : ℝ) ≤ 4 / 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
    calc Real.log #(indepSets E) ≤ m' * Real.log (Real.exp 1 * Fintype.card V / m') := h1
      _ ≤ m' * (2 + Real.log A) := mul_le_mul_of_nonneg_left h3 hm'0.le
      _ ≤ m * (2 + Real.log A) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm'm) (by linarith)
  -- the pointwise bound, for an independent set
  have hc0 : 0 ≤ A + 3 * d * δ ^ 2 :=
    add_nonneg hA0.le (mul_nonneg (mul_nonneg (by norm_num) hd) (sq_nonneg δ))
  have hδ' : δ ≠ 0 := hδ.ne'
  have hpt : ∀ I ∈ indepSets E, Real.exp (-expo E δ I) * ∑ v : V, gain E δ A v I ≤
      Real.exp (-expo E δ I) * (m * (A + 3 * d * δ ^ 2)) +
        Real.exp (-expo E δ I) * expo E δ I / δ := by
    intro I hI
    have h1 := sum_gain_le h4 hlin hdeg hδ.le A I
    have h2 : (A + 3 * d * δ ^ 2) * #I ≤ (A + 3 * d * δ ^ 2) * m :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hm I hI) hc0
    have h3 : 2 * δ * (#(shadow E 2 I) : ℝ) + #(shadow E 3 I) = expo E δ I / δ := by
      unfold expo
      field_simp <;> ring
    have h5 : ∑ v : V, gain E δ A v I ≤ m * (A + 3 * d * δ ^ 2) + expo E δ I / δ := by
      linarith
    calc Real.exp (-expo E δ I) * ∑ v : V, gain E δ A v I
        ≤ Real.exp (-expo E δ I) * (m * (A + 3 * d * δ ^ 2) + expo E δ I / δ) :=
          mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
      _ = _ := by ring
  have hZ := sum_weight_mul_expo_le h4 δ (E := E)
  rw [← hW] at hZ ⊢
  calc ∑ I ∈ indepSets E, Real.exp (-expo E δ I) * ∑ v : V, gain E δ A v I
      ≤ ∑ I ∈ indepSets E, (Real.exp (-expo E δ I) * (m * (A + 3 * d * δ ^ 2)) +
          Real.exp (-expo E δ I) * expo E δ I / δ) := Finset.sum_le_sum hpt
    _ = W * (m * (A + 3 * d * δ ^ 2)) +
          (∑ I ∈ indepSets E, Real.exp (-expo E δ I) * expo E δ I) / δ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hW]
        congr 1
        simp only [div_eq_mul_inv]
        rw [Finset.sum_mul]
    _ ≤ W * (m * (A + 3 * d * δ ^ 2)) + W * (m * (2 + Real.log A)) / δ := by
        have h6 : (∑ I ∈ indepSets E, Real.exp (-expo E δ I) * expo E δ I) ≤
            W * (m * (2 + Real.log A)) :=
          hZ.trans (mul_le_mul_of_nonneg_left hlogN hW0)
        have h7 := div_le_div_of_nonneg_right h6 hδ.le
        linarith
    _ = W * (m * (A + 3 * d * δ ^ 2) + m * (2 + Real.log A) / δ) := by ring

end SparseHypergraph
