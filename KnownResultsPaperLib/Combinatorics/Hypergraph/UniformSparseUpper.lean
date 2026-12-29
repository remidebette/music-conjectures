module

public import KnownResultsPaperLib.Combinatorics.Hypergraph.LocallySparseUpper
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Independent sets of sparse hypergraphs, edges of any size: the weights and the upper bound

`LocallySparseUpper.lean` treats hypergraphs with edges of 4 vertices. Here the edges have `s`
vertices, `s ≥ 2`. A hypergraph is a family `E` of *edges*, sets of `s` vertices of a finite type
`V`; it is *linear* when two edges have at most one common vertex, and a set of vertices is
*independent* when it contains no edge (`SparseHypergraph.indepSets`).

For a real `δ > 0`, an independent set `I` gets the exponent
`expo E s δ I = ∑ k, (s - k) δ ^ (s - k) |∂ₖ I|`, the sum over `2 ≤ k < s`, where
`∂ₖ I = shadow E k I` is the set of `k`-subsets of `I` inside an edge, and the weight
`exp (-expo E s δ I)`. Each vertex `v` gets `gain E s δ A v I`: `A` when `v ∈ I`, and otherwise
`δ ^ (s - 1 - k)` for each `k`-subset of `I` in an edge with `v`, `1 ≤ k < s`.

* `UniformSparse.sum_gain_le`: for every set `I`,
  `∑ v, gain v I ≤ (A + (s - 1) d δ ^ (s - 2)) |I| + ∑ k, (s - k) δ ^ (s - 1 - k) |∂ₖ I|`.
* `UniformSparse.sum_weight_mul_expo_le`: the weighted average of the exponent is at most the
  logarithm of the number of independent sets.
* `UniformSparse.exists_indepSets_card_ge`: an independent set of at least `n / (2 A)` vertices,
  when `d ≤ A ^ (s - 1)`.
* `UniformSparse.sum_weight_mul_sum_gain_le`: the upper bound. If no independent set has more
  than `m` vertices, the weighted sum of `∑ v, gain v I` over the independent sets is at most
  the sum of the weights times `m (A + (s - 1) d δ ^ (s - 2)) + m (2 + log A) / δ`.

## Sources

* J. Verstraëte, C. Wilson, *Independent sets in hypergraphs*, arXiv:2409.19908: section 3.1,
  p. 4 (the weights and the quantity `X_v`, here `gain`), Claims 1 and 2, pp. 4–5 (the upper
  bound, there with a tail estimate where this file uses the entropy bound).
* The sampling step is `Finset.exists_subset_avoiding`, on PaperLib's weights of a random
  subset (`PaperLib/Combinatorics/Hypergraph/Uniform.lean`, AI-written and agent-reviewed).
-/

@[expose] public section

open Finset

open SparseHypergraph (indepSets shadow link mem_indepSets)

namespace UniformSparse

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The exponent of the weight of `I`, for edges of `s` vertices: `(s - k) δ ^ (s - k)` for each
`k`-subset of `I` inside an edge, `2 ≤ k < s`. -/
noncomputable def expo (E : Finset (Finset V)) (s : ℕ) (δ : ℝ) (I : Finset V) : ℝ :=
  ∑ k ∈ Finset.Ico 2 s, ((s - k : ℕ) : ℝ) * δ ^ (s - k) * (#(shadow E k I) : ℝ)

/-- What the vertex `v` counts for, given `I`: `A` if `v ∈ I`, and otherwise `δ ^ (s - 1 - k)`
for each `k`-subset of `I` in an edge with `v`, `1 ≤ k < s`. -/
noncomputable def gain (E : Finset (Finset V)) (s : ℕ) (δ A : ℝ) (v : V) (I : Finset V) : ℝ :=
  if v ∈ I then A else ∑ k ∈ Finset.Ico 1 s, δ ^ (s - 1 - k) * (#(link E v k I) : ℝ)

variable {E : Finset (Finset V)} {s : ℕ}

/-- The degrees add up to `s` times the number of edges. -/
lemma sum_card_filter_mem (hs : ∀ e ∈ E, #e = s) : ∑ v : V, #(E.filter (v ∈ ·)) = s * #E := by
  have h1 : ∑ v : V, #(E.filter (v ∈ ·)) = ∑ e ∈ E, #((univ : Finset V).filter (· ∈ e)) := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [h1, Finset.sum_const_nat (m := s), mul_comm]
  intro e he
  have h2 : (univ : Finset V).filter (· ∈ e) = e := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h2]
  exact hs e he

private lemma sum_card_link_one_le (hs : ∀ e ∈ E, #e = s) (I : Finset V) :
    ∑ v ∈ Iᶜ, #(link E v 1 I) ≤ ∑ u ∈ I, (s - 1) * #(E.filter (u ∈ ·)) := by
  have h1 : ∑ v ∈ Iᶜ, #(link E v 1 I) =
      ∑ f ∈ I.powersetCard 1, #(Iᶜ.filter fun v => ∃ e ∈ E, v ∈ e ∧ f ⊆ e) := by
    simp only [link, Finset.card_filter]
    exact Finset.sum_comm
  rw [h1, Finset.powersetCard_one, Finset.sum_map]
  refine Finset.sum_le_sum fun u hu => ?_
  have hsub : (Iᶜ.filter fun v => ∃ e ∈ E, v ∈ e ∧
      (⟨singleton, Finset.singleton_injective⟩ : V ↪ Finset V) u ⊆ e) ⊆
      (E.filter (u ∈ ·)).biUnion fun e => e.erase u := by
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨hvI, e, he, hve, hue⟩ := hv
    have hue' : u ∈ e := hue (by simp)
    have hvu : v ≠ u := fun h => (Finset.mem_compl.mp hvI) (h ▸ hu)
    exact Finset.mem_biUnion.mpr
      ⟨e, Finset.mem_filter.mpr ⟨he, hue'⟩, Finset.mem_erase.mpr ⟨hvu, hve⟩⟩
  have h3 : ∑ e ∈ E.filter (u ∈ ·), #(e.erase u) = ∑ _e ∈ E.filter (u ∈ ·), (s - 1) :=
    Finset.sum_congr rfl fun e he => by
      rw [Finset.mem_filter] at he
      rw [Finset.card_erase_of_mem he.2, hs e he.1]
  calc #(Iᶜ.filter fun v => ∃ e ∈ E, v ∈ e ∧
        (⟨singleton, Finset.singleton_injective⟩ : V ↪ Finset V) u ⊆ e)
      ≤ #((E.filter (u ∈ ·)).biUnion fun e => e.erase u) := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ E.filter (u ∈ ·), #(e.erase u) := Finset.card_biUnion_le
    _ = ∑ _e ∈ E.filter (u ∈ ·), (s - 1) := h3
    _ = (s - 1) * #(E.filter (u ∈ ·)) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sum_card_link_le (hs : ∀ e ∈ E, #e = s)
    (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → #(e ∩ f) ≤ 1) (I : Finset V) {k : ℕ} (hk : 2 ≤ k) :
    ∑ v ∈ Iᶜ, #(link E v k I) ≤ (s - k) * #(shadow E k I) := by
  have h1 : ∑ v ∈ Iᶜ, #(link E v k I) =
      ∑ f ∈ I.powersetCard k, #(Iᶜ.filter fun v => ∃ e ∈ E, v ∈ e ∧ f ⊆ e) := by
    simp only [link, Finset.card_filter]
    exact Finset.sum_comm
  have h2 : ∀ f ∈ I.powersetCard k, #(Iᶜ.filter fun v => ∃ e ∈ E, v ∈ e ∧ f ⊆ e) ≤
      if ∃ e ∈ E, f ⊆ e then s - k else 0 := by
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
      have h9 := hs e0 he0
      omega
    · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro v - ⟨e, he, -, hfe⟩
      exact hex ⟨e, he, hfe⟩
  rw [h1]
  refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
  unfold shadow
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **The pointwise bound.** In a linear hypergraph with edges of `s ≥ 2` vertices and degrees
at most `d`, for every set `I` of vertices,
`∑ v, gain v I ≤ (A + (s - 1) d δ ^ (s - 2)) |I| + ∑ k, (s - k) δ ^ (s - 1 - k) |∂ₖ I|`. -/
theorem sum_gain_le (hs2 : 2 ≤ s) (hs : ∀ e ∈ E, #e = s)
    (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → #(e ∩ f) ≤ 1) {d : ℝ}
    (hdeg : ∀ v : V, (#(E.filter (v ∈ ·)) : ℝ) ≤ d) {δ : ℝ} (hδ : 0 ≤ δ) (A : ℝ)
    (I : Finset V) :
    ∑ v : V, gain E s δ A v I ≤
      (A + ((s - 1 : ℕ) : ℝ) * d * δ ^ (s - 2)) * #I +
        ∑ k ∈ Finset.Ico 2 s, ((s - k : ℕ) : ℝ) * δ ^ (s - 1 - k) * (#(shadow E k I) : ℝ) := by
  rw [← Finset.sum_add_sum_compl I]
  have hI : ∑ v ∈ I, gain E s δ A v I = A * #I := by
    have h : ∑ v ∈ I, gain E s δ A v I = ∑ _v ∈ I, A :=
      Finset.sum_congr rfl fun v hv => by simp only [gain, hv, ↓reduceIte]
    rw [h, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hc : ∑ v ∈ Iᶜ, gain E s δ A v I =
      ∑ k ∈ Finset.Ico 1 s, δ ^ (s - 1 - k) * ∑ v ∈ Iᶜ, (#(link E v k I) : ℝ) := by
    have h : ∑ v ∈ Iᶜ, gain E s δ A v I =
        ∑ v ∈ Iᶜ, ∑ k ∈ Finset.Ico 1 s, δ ^ (s - 1 - k) * (#(link E v k I) : ℝ) :=
      Finset.sum_congr rfl fun v hv => by simp only [gain, Finset.mem_compl.mp hv, ↓reduceIte]
    rw [h, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  have hsplit : Finset.Ico 1 s = insert 1 (Finset.Ico 2 s) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have h1not : (1 : ℕ) ∉ Finset.Ico 2 s := by
    simp only [Finset.mem_Ico]
    omega
  have e2 : s - 1 - 1 = s - 2 := by omega
  rw [hI, hc, hsplit, Finset.sum_insert h1not, e2]
  have b1 : (∑ v ∈ Iᶜ, (#(link E v 1 I) : ℝ)) ≤ ((s - 1 : ℕ) : ℝ) * d * #I := by
    have h := sum_card_link_one_le hs I
    have c1 : (∑ v ∈ Iᶜ, (#(link E v 1 I) : ℝ)) ≤
        ∑ u ∈ I, ((s - 1 : ℕ) : ℝ) * (#(E.filter (u ∈ ·)) : ℝ) := by
      exact_mod_cast h
    refine c1.trans ?_
    calc ∑ u ∈ I, ((s - 1 : ℕ) : ℝ) * (#(E.filter (u ∈ ·)) : ℝ)
        ≤ ∑ _u ∈ I, ((s - 1 : ℕ) : ℝ) * d :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hdeg u) (Nat.cast_nonneg _)
      _ = ((s - 1 : ℕ) : ℝ) * d * #I := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have b2 : ∀ k ∈ Finset.Ico 2 s, δ ^ (s - 1 - k) * ∑ v ∈ Iᶜ, (#(link E v k I) : ℝ) ≤
      ((s - k : ℕ) : ℝ) * δ ^ (s - 1 - k) * (#(shadow E k I) : ℝ) := by
    intro k hk
    have h := sum_card_link_le hs hlin I (Finset.mem_Ico.mp hk).1
    have h' : (∑ v ∈ Iᶜ, (#(link E v k I) : ℝ)) ≤ ((s - k : ℕ) : ℝ) * (#(shadow E k I) : ℝ) := by
      exact_mod_cast h
    calc δ ^ (s - 1 - k) * ∑ v ∈ Iᶜ, (#(link E v k I) : ℝ)
        ≤ δ ^ (s - 1 - k) * (((s - k : ℕ) : ℝ) * (#(shadow E k I) : ℝ)) :=
          mul_le_mul_of_nonneg_left h' (pow_nonneg hδ _)
      _ = ((s - k : ℕ) : ℝ) * δ ^ (s - 1 - k) * (#(shadow E k I) : ℝ) := by ring
  have p1 := mul_le_mul_of_nonneg_left b1 (pow_nonneg hδ (s - 2))
  have p2 := Finset.sum_le_sum b2
  have e : δ ^ (s - 2) * (((s - 1 : ℕ) : ℝ) * d * #I) =
      ((s - 1 : ℕ) : ℝ) * d * δ ^ (s - 2) * #I := by ring
  rw [e] at p1
  linarith

/-- The empty set is independent. -/
private lemma empty_mem_indepSets (hs0 : 0 < s) (hs : ∀ e ∈ E, #e = s) :
    (∅ : Finset V) ∈ indepSets E := by
  rw [mem_indepSets]
  intro e he hsub
  have h := hs e he
  rw [Finset.subset_empty.mp hsub, Finset.card_empty] at h
  omega

omit [Fintype V] in
private lemma expo_empty (δ : ℝ) : expo E s δ (∅ : Finset V) = 0 := by
  have h : ∀ k : ℕ, 0 < k → #(shadow E k (∅ : Finset V)) = 0 := fun k hk => by
    have h1 : #(shadow E k (∅ : Finset V)) ≤ #((∅ : Finset V).powersetCard k) :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_powersetCard, Finset.card_empty, Nat.choose_eq_zero_of_lt hk] at h1
    omega
  unfold expo
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [h k (by have := (Finset.mem_Ico.mp hk).1; omega), Nat.cast_zero, mul_zero]

omit [Fintype V] in
lemma expo_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (I : Finset V) : 0 ≤ expo E s δ I :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hδ _)) (Nat.cast_nonneg _)

/-- **The average of the exponent.** With the weights `exp (-expo I)` on the independent sets,
`∑ exp (-expo I) * expo I ≤ (∑ exp (-expo I)) * log N`, `N` the number of independent sets. -/
theorem sum_weight_mul_expo_le (hs0 : 0 < s) (hs : ∀ e ∈ E, #e = s) (δ : ℝ) :
    ∑ I ∈ indepSets E, Real.exp (-expo E s δ I) * expo E s δ I ≤
      (∑ I ∈ indepSets E, Real.exp (-expo E s δ I)) * Real.log #(indepSets E) := by
  have hne : (indepSets E).Nonempty := ⟨∅, empty_mem_indepSets hs0 hs⟩
  have h := Finset.sum_exp_neg_mul_le (indepSets E) hne (expo E s δ)
  have hW1 : 1 ≤ ∑ I ∈ indepSets E, Real.exp (-expo E s δ I) := by
    have h1 := Finset.single_le_sum (f := fun I => Real.exp (-expo E s δ I))
      (fun I _ => (Real.exp_pos _).le) (empty_mem_indepSets hs0 hs)
    simp only [expo_empty, neg_zero, Real.exp_zero] at h1
    exact h1
  have hlog : 0 ≤ Real.log (∑ I ∈ indepSets E, Real.exp (-expo E s δ I)) := Real.log_nonneg hW1
  have hW0 : 0 ≤ ∑ I ∈ indepSets E, Real.exp (-expo E s δ I) := by linarith
  nlinarith [mul_nonneg hW0 hlog]

/-- **A first independent set.** In a hypergraph with edges of `s ≥ 2` vertices and degrees at
most `d ≤ A ^ (s - 1)`, `A ≥ 1`, there is an independent set of at least `n / (2 A)`
vertices. -/
theorem exists_indepSets_card_ge (hs2 : 2 ≤ s) (hs : ∀ e ∈ E, #e = s) {d : ℝ}
    (hdeg : ∀ v : V, (#(E.filter (v ∈ ·)) : ℝ) ≤ d) {A : ℝ} (hA : 1 ≤ A)
    (hdA : d ≤ A ^ (s - 1)) :
    ∃ I ∈ indepSets E, (Fintype.card V : ℝ) / (2 * A) ≤ #I := by
  have hA0 : 0 < A := by linarith
  have hq0 : 0 ≤ 1 / A := (div_pos one_pos hA0).le
  have hq1 : 1 / A ≤ 1 := (div_le_one hA0).mpr hA
  obtain ⟨X, hX, hcard⟩ := Finset.exists_subset_avoiding E (∅ : Finset (Finset V))
    (fun e he => Finset.card_pos.mp (by rw [hs e he]; omega)) hq0 hq1 (le_refl (0 : ℝ))
  refine ⟨X, mem_indepSets.mpr hX, ?_⟩
  rw [Finset.sum_empty, zero_mul, sub_zero, mul_zero, sub_zero] at hcard
  have hsum : ∑ e ∈ E, (1 / A) ^ #e = #E * (1 / A) ^ s := by
    have h : ∑ e ∈ E, (1 / A) ^ #e = ∑ _e ∈ E, (1 / A) ^ s :=
      Finset.sum_congr rfl fun e he => by rw [hs e he]
    rw [h, Finset.sum_const, nsmul_eq_mul]
  rw [hsum] at hcard
  -- `2 |E| ≤ s |E| ≤ n d`
  have hn0 : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hE : 2 * (#E : ℝ) ≤ Fintype.card V * A ^ (s - 1) := by
    have h1 : ((∑ v : V, #(E.filter (v ∈ ·)) : ℕ) : ℝ) = ((s * #E : ℕ) : ℝ) := by
      rw [sum_card_filter_mem hs]
    rw [Nat.cast_sum, Nat.cast_mul] at h1
    have h2 : ∑ v : V, (#(E.filter (v ∈ ·)) : ℝ) ≤ Fintype.card V * d := by
      calc ∑ v : V, (#(E.filter (v ∈ ·)) : ℝ) ≤ ∑ _v : V, d :=
            Finset.sum_le_sum fun v _ => hdeg v
        _ = Fintype.card V * d := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have h3 : (2 : ℝ) * #E ≤ (s : ℝ) * #E :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs2) (Nat.cast_nonneg _)
    have h4 : (Fintype.card V : ℝ) * d ≤ Fintype.card V * A ^ (s - 1) :=
      mul_le_mul_of_nonneg_left hdA hn0
    linarith
  -- `A ^ (s - 1) * (1 / A) ^ s = 1 / A`
  have hpow : A ^ (s - 1) * (1 / A) ^ s = 1 / A := by
    have hs' : s = (s - 1) + 1 := by omega
    have h1 : (1 / A) ^ s = (1 / A) ^ (s - 1) * (1 / A) := by
      conv_lhs => rw [hs']
      exact pow_succ _ _
    have h2 : A ^ (s - 1) * (1 / A) ^ (s - 1) = 1 := by
      rw [← mul_pow, mul_one_div, div_self hA0.ne', one_pow]
    rw [h1, ← mul_assoc, h2, one_mul]
  have hq : 0 ≤ (1 / A) ^ s := pow_nonneg hq0 s
  have h5 : 2 * ((#E : ℝ) * (1 / A) ^ s) ≤ Fintype.card V * (1 / A) := by
    have h6 := mul_le_mul_of_nonneg_right hE hq
    have h7 : (Fintype.card V : ℝ) * A ^ (s - 1) * (1 / A) ^ s = Fintype.card V * (1 / A) := by
      rw [mul_assoc, hpow]
    linarith
  have h8 : (Fintype.card V : ℝ) / (2 * A) = 1 / A * (Fintype.card V : ℝ) / 2 := by
    rw [one_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  rw [h8]
  linarith

/-- **The upper bound.** In a linear hypergraph with edges of `s ≥ 2` vertices and degrees at
most `d ≤ A ^ (s - 1)`, let `m ≥ 1` bound the size of every independent set. With the weights
`exp (-expo I)`, `δ > 0`, the sum of `∑ v, gain v I` over the independent sets is at most the
sum of the weights times `m (A + (s - 1) d δ ^ (s - 2)) + m (2 + log A) / δ`. -/
theorem sum_weight_mul_sum_gain_le (hs2 : 2 ≤ s) (hs : ∀ e ∈ E, #e = s)
    (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → #(e ∩ f) ≤ 1) {d : ℝ} (hd : 0 ≤ d)
    (hdeg : ∀ v : V, (#(E.filter (v ∈ ·)) : ℝ) ≤ d) {δ : ℝ} (hδ : 0 < δ) {A : ℝ} (hA : 1 ≤ A)
    (hdA : d ≤ A ^ (s - 1)) {m : ℕ} (hm : ∀ I ∈ indepSets E, #I ≤ m)
    (hV : 0 < Fintype.card V) :
    ∑ I ∈ indepSets E, Real.exp (-expo E s δ I) * ∑ v : V, gain E s δ A v I ≤
      (∑ I ∈ indepSets E, Real.exp (-expo E s δ I)) *
        (m * (A + ((s - 1 : ℕ) : ℝ) * d * δ ^ (s - 2)) + m * (2 + Real.log A) / δ) := by
  have hA0 : 0 < A := by linarith
  have hs0 : 0 < s := by omega
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ∑ I ∈ indepSets E, Real.exp (-expo E s δ I) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by
    rw [hW]
    exact Finset.sum_nonneg fun I _ => (Real.exp_pos _).le
  -- the size `m` is at least `n / (2 A)`, and at least 1
  obtain ⟨I₀, hI₀, hI₀card⟩ := exists_indepSets_card_ge hs2 hs hdeg hA hdA
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have h2A : (0 : ℝ) < 2 * A := by linarith
  have hm_lower : (Fintype.card V : ℝ) / (2 * A) ≤ m :=
    hI₀card.trans (by exact_mod_cast hm I₀ hI₀)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (div_pos hn0 h2A) hm_lower
  have hm0' : 0 < m := by exact_mod_cast hm0
  have hmn : m ≤ Fintype.card V ∨ Fintype.card V < m := le_or_gt _ _
  -- the number of independent sets
  have hlogN : Real.log #(indepSets E) ≤ m * (2 + Real.log A) := by
    obtain ⟨m', hm', hm'pos, hm'n, hm'm⟩ : ∃ m' : ℕ, (∀ I ∈ indepSets E, #I ≤ m') ∧ 0 < m' ∧
        m' ≤ Fintype.card V ∧ m' ≤ m ∧ (Fintype.card V : ℝ) / (2 * A) ≤ m' := by
      rcases hmn with h | h
      · exact ⟨m, hm, hm0', h, le_refl m, hm_lower⟩
      · refine ⟨Fintype.card V, fun I _ => Finset.card_le_univ I, hV, le_refl _, h.le, ?_⟩
        rw [div_le_iff₀ h2A]
        nlinarith [mul_le_mul_of_nonneg_left hA hn0.le]
    obtain ⟨hm'm, hm'lower⟩ := hm'm
    have hm'0 : (0 : ℝ) < m' := by exact_mod_cast hm'pos
    have hN := Finset.card_le_exp_mul_div_pow (indepSets E) hm'pos hm'n hm'
    have hNpos : (0 : ℝ) < #(indepSets E) := by
      exact_mod_cast Finset.card_pos.mpr ⟨∅, empty_mem_indepSets hs0 hs⟩
    have hXpos : 0 < Real.exp 1 * Fintype.card V / m' :=
      div_pos (mul_pos (Real.exp_pos 1) hn0) hm'0
    have hYpos : 0 < Real.exp 1 * (2 * A) := mul_pos (Real.exp_pos 1) h2A
    have h1 : Real.log #(indepSets E) ≤ m' * Real.log (Real.exp 1 * Fintype.card V / m') := by
      rw [← Real.log_pow]
      exact (Real.log_le_log_iff hNpos (pow_pos hXpos _)).mpr hN
    -- `n / m' ≤ 2 A`
    have h2 : Real.exp 1 * Fintype.card V / m' ≤ Real.exp 1 * (2 * A) := by
      rw [div_le_iff₀ hm'0]
      have h3 : (Fintype.card V : ℝ) ≤ 2 * A * m' := by
        have h4'' : (Fintype.card V : ℝ) ≤ m' * (2 * A) := (div_le_iff₀ h2A).mp hm'lower
        linarith
      nlinarith [mul_le_mul_of_nonneg_left h3 (Real.exp_pos 1).le]
    have h3 : Real.log (Real.exp 1 * Fintype.card V / m') ≤ 2 + Real.log A := by
      have h4'' : Real.log (Real.exp 1 * Fintype.card V / m') ≤
          Real.log (Real.exp 1 * (2 * A)) :=
        (Real.log_le_log_iff hXpos hYpos).mpr h2
      rw [Real.log_mul (Real.exp_pos 1).ne' h2A.ne',
        Real.log_mul (by norm_num) hA0.ne', Real.log_exp] at h4''
      have h5 : Real.log (2 : ℝ) ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
    calc Real.log #(indepSets E) ≤ m' * Real.log (Real.exp 1 * Fintype.card V / m') := h1
      _ ≤ m' * (2 + Real.log A) := mul_le_mul_of_nonneg_left h3 hm'0.le
      _ ≤ m * (2 + Real.log A) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm'm) (by linarith)
  -- the pointwise bound, for an independent set
  have hc0 : 0 ≤ A + ((s - 1 : ℕ) : ℝ) * d * δ ^ (s - 2) :=
    add_nonneg hA0.le (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hd) (pow_nonneg hδ.le _))
  have hδ' : δ ≠ 0 := hδ.ne'
  have hpt : ∀ I ∈ indepSets E, Real.exp (-expo E s δ I) * ∑ v : V, gain E s δ A v I ≤
      Real.exp (-expo E s δ I) * (m * (A + ((s - 1 : ℕ) : ℝ) * d * δ ^ (s - 2))) +
        Real.exp (-expo E s δ I) * expo E s δ I / δ := by
    intro I hI
    have h1 := sum_gain_le hs2 hs hlin hdeg hδ.le A I
    have h2 : (A + ((s - 1 : ℕ) : ℝ) * d * δ ^ (s - 2)) * #I ≤
        (A + ((s - 1 : ℕ) : ℝ) * d * δ ^ (s - 2)) * m :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hm I hI) hc0
    have h3 : ∑ k ∈ Finset.Ico 2 s, ((s - k : ℕ) : ℝ) * δ ^ (s - 1 - k) *
        (#(shadow E k I) : ℝ) = expo E s δ I / δ := by
      rw [eq_div_iff hδ', Finset.sum_mul]
      unfold expo
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := (Finset.mem_Ico.mp hk).2
      have he : s - k = (s - 1 - k) + 1 := by omega
      have hp : δ ^ (s - k) = δ ^ (s - 1 - k) * δ := by
        rw [he]
        exact pow_succ _ _
      rw [hp]
      ring
    have h5 : ∑ v : V, gain E s δ A v I ≤
        m * (A + ((s - 1 : ℕ) : ℝ) * d * δ ^ (s - 2)) + expo E s δ I / δ := by
      linarith
    calc Real.exp (-expo E s δ I) * ∑ v : V, gain E s δ A v I
        ≤ Real.exp (-expo E s δ I) *
            (m * (A + ((s - 1 : ℕ) : ℝ) * d * δ ^ (s - 2)) + expo E s δ I / δ) :=
          mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
      _ = _ := by ring
  have hZ := sum_weight_mul_expo_le hs0 hs δ (E := E)
  rw [← hW] at hZ ⊢
  calc ∑ I ∈ indepSets E, Real.exp (-expo E s δ I) * ∑ v : V, gain E s δ A v I
      ≤ ∑ I ∈ indepSets E,
          (Real.exp (-expo E s δ I) * (m * (A + ((s - 1 : ℕ) : ℝ) * d * δ ^ (s - 2))) +
            Real.exp (-expo E s δ I) * expo E s δ I / δ) := Finset.sum_le_sum hpt
    _ = W * (m * (A + ((s - 1 : ℕ) : ℝ) * d * δ ^ (s - 2))) +
          (∑ I ∈ indepSets E, Real.exp (-expo E s δ I) * expo E s δ I) / δ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hW]
        congr 1
        simp only [div_eq_mul_inv]
        rw [Finset.sum_mul]
    _ ≤ W * (m * (A + ((s - 1 : ℕ) : ℝ) * d * δ ^ (s - 2))) +
          W * (m * (2 + Real.log A)) / δ := by
        have h6 : (∑ I ∈ indepSets E, Real.exp (-expo E s δ I) * expo E s δ I) ≤
            W * (m * (2 + Real.log A)) :=
          hZ.trans (mul_le_mul_of_nonneg_left hlogN hW0)
        have h7 := div_le_div_of_nonneg_right h6 hδ.le
        linarith
    _ = W * (m * (A + ((s - 1 : ℕ) : ℝ) * d * δ ^ (s - 2)) + m * (2 + Real.log A) / δ) := by
        ring

end UniformSparse
