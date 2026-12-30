module

public import MusicConjectures.Paths.BundleMates

/-!
# Generalized spread matchings in two Hamilton cycles

Extends `LiftedTours.exists_spread` (`BundleMates.lean`) from `3 + 3` edges to arbitrary `(k₁, k₂)`
edges on `4 * k₁ + 2 * k₂ + 1` classes or more:

* **`LiftedTours.exists_spread_general`**: given two Hamilton cycles `f` and `g` on at least
  `4 * k₁ + 2 * k₂ + 1` classes, there exist `k₁` edges `E₁` of `f` and `k₂` edges `E₂` of `g`
  whose `2 * (k₁ + k₂)` ends are all distinct (`Spread f g E₁ E₂`).

The proof is completely elementary and reuses `Round.exists_mates` and `exists_edges` directly:
pick `k₁` edges from a matching of `f`, then delete from a matching of `g` every pair that meets
any of the `2 * k₁` ends of `E₁`. At most `4 * k₁` vertices are removed, leaving at least `2 * k₂`
vertices closed under `mate`.
-/

@[expose] public section

namespace LiftedTours

variable {Q : Type*} [DecidableEq Q] {f g : Equiv.Perm Q}

/-- For any `k₁, k₂ : ℕ` on `4 * k₁ + 2 * k₂ + 1` classes or more, two Hamilton cycles `f` and `g`
have `k₁` edges of `f` and `k₂` edges of `g` with all `2 * (k₁ + k₂)` ends different. -/
theorem exists_spread_general [Fintype Q] (hf : Round f) (hg : Round g) {k₁ k₂ : ℕ}
    (hcard : 4 * k₁ + 2 * k₂ + 1 ≤ Fintype.card Q) :
    ∃ E₁ E₂ : Finset Q, E₁.card = k₁ ∧ E₂.card = k₂ ∧ Spread f g E₁ E₂ := by
  have : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨w⟩ := ‹Nonempty Q›
  -- Step 1: pick k₁ disjoint edges from a matching A₁ of f
  obtain ⟨A₁, dis₁, hends₁⟩ := hf.exists_mates w
  have hc₁ : Fintype.card Q - 1 ≤ (ends f A₁).card := by
    have hsub : (Finset.univ.erase w : Finset Q) ⊆ ends f A₁ := fun q hq => by
      by_contra hnot
      exact (Finset.mem_erase.1 hq).1 ((hends₁ q).1 hnot).2
    calc Fintype.card Q - 1 = (Finset.univ.erase w : Finset Q).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
      _ ≤ (ends f A₁).card := Finset.card_le_card hsub
  have hcl₁ : ∀ q ∈ ends f A₁, mate f A₁ q ∈ ends f A₁ := fun q hq => by
    rcases mem_ends.1 hq with h | ⟨e, h, rfl⟩
    · rw [mate_of_mem h]; exact mem_ends.2 (Or.inr ⟨q, h, rfl⟩)
    · rw [mate_apply dis₁ h]; exact mem_ends.2 (Or.inl h)
  obtain ⟨E₁, hE₁_card, hE₁_dis, hE₁_sub⟩ := exists_edges dis₁ subset_rfl hcl₁ (by omega : 2 * k₁ ≤ (ends f A₁).card)
  set V₁ := ends f E₁ with hV₁
  have hV₁_card : V₁.card ≤ 2 * k₁ := by
    calc V₁.card ≤ E₁.card + (E₁.image f).card := Finset.card_union_le _ _
      _ ≤ E₁.card + E₁.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * k₁ := by omega
  -- Step 2: take a matching A₂ of g and remove all pairs touching V₁
  obtain ⟨A₂, dis₂, hends₂⟩ := hg.exists_mates w
  have hc₂ : Fintype.card Q - 1 ≤ (ends g A₂).card := by
    have hsub : (Finset.univ.erase w : Finset Q) ⊆ ends g A₂ := fun q hq => by
      by_contra hnot
      exact (Finset.mem_erase.1 hq).1 ((hends₂ q).1 hnot).2
    calc Fintype.card Q - 1 = (Finset.univ.erase w : Finset Q).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
      _ ≤ (ends g A₂).card := Finset.card_le_card hsub
  set R : Finset Q := (ends g A₂).filter fun q => q ∉ V₁ ∧ mate g A₂ q ∉ V₁ with hR
  have hR_sub : R ⊆ ends g A₂ := Finset.filter_subset _ _
  have hR_cl : ∀ q ∈ R, mate g A₂ q ∈ R := fun q hq => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hq
    refine Finset.mem_filter.2 ⟨?_, h3, by rwa [mate_mate dis₂ q]⟩
    rcases mem_ends.1 h1 with h | ⟨e, h, rfl⟩
    · rw [mate_of_mem h]; exact mem_ends.2 (Or.inr ⟨q, h, rfl⟩)
    · rw [mate_apply dis₂ h]; exact mem_ends.2 (Or.inl h)
  have hdiff_sub : ends g A₂ \ R ⊆ V₁ ∪ V₁.image (mate g A₂) := fun q hq => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hq
    rw [hR, Finset.mem_filter, not_and] at h2
    have hnot := h2 h1
    by_cases hq1 : q ∈ V₁
    · exact Finset.mem_union_left _ hq1
    · push Not at hnot
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨mate g A₂ q, hnot hq1, mate_mate dis₂ q⟩)
  have hR_card : 2 * k₂ ≤ R.card := by
    have h1 : (ends g A₂ \ R).card ≤ 4 * k₁ := by
      calc (ends g A₂ \ R).card ≤ (V₁ ∪ V₁.image (mate g A₂)).card := Finset.card_le_card hdiff_sub
        _ ≤ V₁.card + (V₁.image (mate g A₂)).card := Finset.card_union_le _ _
        _ ≤ V₁.card + V₁.card := Nat.add_le_add_left Finset.card_image_le _
        _ ≤ 4 * k₁ := by omega
    have h2 : (ends g A₂ \ R).card + R.card = (ends g A₂).card := by
      rw [Finset.card_sdiff_of_subset hR_sub]
      exact Nat.sub_add_cancel (Finset.card_le_card hR_sub)
    omega
  obtain ⟨E₂, hE₂_card, hE₂_dis, hE₂_sub⟩ := exists_edges dis₂ hR_sub hR_cl hR_card
  refine ⟨E₁, E₂, hE₁_card, hE₂_card, hE₁_dis, hE₂_dis, ?_⟩
  exact Finset.disjoint_left.2 fun q hq1 hq2 =>
    (Finset.mem_filter.1 (hE₂_sub hq2)).2.1 hq1

end LiftedTours
