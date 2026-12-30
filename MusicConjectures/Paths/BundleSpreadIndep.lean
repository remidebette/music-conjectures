module

public import MusicConjectures.Paths.BundleSpreadGeneral

/-!
# Spread matchings that are independent in a third cycle, with a free tail

Extends `LiftedTours.exists_spread_general` (`BundleSpreadGeneral.lean`) so that the chosen edges
`E₁` of `f` and `E₂` of `g` satisfy:

1. `Spread f g E₁ E₂` (all `2 * (k₁ + k₂)` ends are distinct).
2. `V := ends f E₁ ∪ ends g E₂` is an **independent set** in a third cycle `h`
   (`∀ q ∈ V, h q ∉ V`).
3. A contiguous arc `W` of `r` consecutive vertices in `h` is completely disjoint from `V`
   (giving `r` consecutive completely free columns along `h`).

The proof is completely elementary and constructive (no `decide`, no tables): fix matchings `A₁`
of `f` and `A₂` of `g` via `Round.exists_mates`, forbid the closed `h`-neighborhood of the tail
`W` (size at most `3 * r`), and pick the edges of `E₁` and `E₂` one by one, forbidding the closed
`h`-neighborhood of each newly chosen edge (at most `6` vertices, removing at most `12` vertices
from the remaining matching).
-/

@[expose] public section

namespace LiftedTours

variable {Q : Type*} [DecidableEq Q] {f g h : Equiv.Perm Q}

/-- Closed neighborhood of `S` in the cycle `h`. -/
def hNhd (h : Equiv.Perm Q) (S : Finset Q) : Finset Q :=
  S ∪ S.image h ∪ S.image h.symm

theorem subset_hNhd (h : Equiv.Perm Q) (S : Finset Q) : S ⊆ hNhd h S :=
  Finset.subset_union_left.trans Finset.subset_union_left

theorem mem_hNhd_iff {h : Equiv.Perm Q} {S : Finset Q} {q : Q} :
    q ∈ hNhd h S ↔ q ∈ S ∨ (∃ s ∈ S, h s = q) ∨ (∃ s ∈ S, h q = s) := by
  simp only [hNhd, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ((h1 | h1) | ⟨s, hs, rfl⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨s, hs, by simp⟩)
  · rintro (h1 | h1 | ⟨s, hs, hqs⟩)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr ⟨s, hs, by rw [← hqs]; simp⟩

theorem card_hNhd_le (h : Equiv.Perm Q) (S : Finset Q) : (hNhd h S).card ≤ 3 * S.card := by
  have h1 : (S.image h).card ≤ S.card := Finset.card_image_le
  have h2 : (S.image h.symm).card ≤ S.card := Finset.card_image_le
  calc (hNhd h S).card
      ≤ (S ∪ S.image h).card + (S.image h.symm).card := Finset.card_union_le _ _
    _ ≤ (S.card + (S.image h).card) + (S.image h.symm).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 3 * S.card := by omega

/-- Removing a forbidden set `F` from a matching `A` removes at most `2 * F.card` vertices. -/
private lemma card_filter_mate_ge {A : Finset Q} (dis : Disjoint A (A.image f))
    (F : Finset Q) :
    (ends f A).card ≤
      ((ends f A).filter fun q => q ∉ F ∧ mate f A q ∉ F).card + 2 * F.card := by
  set R := (ends f A).filter fun q => q ∉ F ∧ mate f A q ∉ F with hR
  have hsub : R ⊆ ends f A := Finset.filter_subset _ _
  have hdiff : ends f A \ R ⊆ F ∪ F.image (mate f A) := fun q hq => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hq
    rw [hR, Finset.mem_filter, not_and] at h2
    have hnot := h2 h1
    by_cases hqF : q ∈ F
    · exact Finset.mem_union_left _ hqF
    · push Not at hnot
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨mate f A q, hnot hqF, mate_mate dis q⟩)
  have h1 : (ends f A \ R).card ≤ 2 * F.card := by
    calc (ends f A \ R).card
        ≤ (F ∪ F.image (mate f A)).card := Finset.card_le_card hdiff
      _ ≤ F.card + (F.image (mate f A)).card := Finset.card_union_le _ _
      _ ≤ F.card + F.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * F.card := by omega
  have h2 : (ends f A \ R).card + R.card = (ends f A).card := by
    rw [Finset.card_sdiff_of_subset hsub]
    exact Nat.sub_add_cancel (Finset.card_le_card hsub)
  omega

/-- Pick `k` edges from a matching `A` of `f` avoiding a forbidden set `F` such that the chosen
ends form an independent set in `h` (no two are equal or `h`-adjacent). -/
private lemma exists_indep_edges {A : Finset Q} (dis : Disjoint A (A.image f))
    (hfix : ∀ q, h q ≠ q) (nf : NoCommon h f)
    (F : Finset Q) (k : ℕ) (hcard : 12 * k + 2 * F.card ≤ (ends f A).card + 10) :
    ∃ E : Finset Q, E.card = k ∧ Disjoint E (E.image f) ∧ E ⊆ A ∧
      Disjoint (ends f E) F ∧
      (∀ a ∈ ends f E, ∀ b ∈ ends f E, h a ≠ b) := by
  induction k generalizing F with
  | zero =>
    exact ⟨∅, rfl, by simp, Finset.empty_subset _, by simp [ends], by simp [ends]⟩
  | succ k ih =>
    set R := (ends f A).filter fun q => q ∉ F ∧ mate f A q ∉ F with hR
    have hR_card : 2 ≤ R.card := by
      have hge := card_filter_mate_ge dis F
      rw [← hR] at hge
      omega
    have hR_cl : ∀ q ∈ R, mate f A q ∈ R := fun q hq => by
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hq
      refine Finset.mem_filter.2 ⟨?_, h3, by rwa [mate_mate dis q]⟩
      rcases mem_ends.1 h1 with h | ⟨e, h, rfl⟩
      · rw [mate_of_mem h]; exact mem_ends.2 (Or.inr ⟨q, h, rfl⟩)
      · rw [mate_apply dis h]; exact mem_ends.2 (Or.inl h)
    have hne : R.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨q₀, hq₀⟩ := hne
    obtain ⟨e, heA, he_eq⟩ : ∃ e ∈ A, e ∈ R ∧ f e ∈ R := by
      have h1 := (Finset.mem_filter.1 hq₀).1
      rcases mem_ends.1 h1 with h | ⟨e, he, rfl⟩
      · exact ⟨q₀, h, hq₀, by simpa [mate_of_mem h] using hR_cl q₀ hq₀⟩
      · exact ⟨e, he, by simpa [mate_apply dis he] using hR_cl (f e) hq₀, hq₀⟩
    have heF : e ∉ F := (Finset.mem_filter.1 he_eq.1).2.1
    have hfeF : f e ∉ F := (Finset.mem_filter.1 he_eq.2).2.1
    set S : Finset Q := {e, f e} with hS
    set F' : Finset Q := F ∪ hNhd h S with hF'
    have hS_card : S.card ≤ 2 := Finset.card_le_two
    have hF'_card : F'.card ≤ F.card + 6 := by
      have h1 := card_hNhd_le h S
      calc F'.card ≤ F.card + (hNhd h S).card := Finset.card_union_le _ _
        _ ≤ F.card + 3 * S.card := Nat.add_le_add_left h1 _
        _ ≤ F.card + 6 := by omega
    obtain ⟨E', hE'_card, hE'_dis, hE'_sub, hE'_F', hE'_ind⟩ :=
      ih F' (by omega)
    have hne_e : e ∉ E' := fun heE' =>
      Finset.disjoint_left.1 hE'_F' (mem_ends.2 (Or.inl heE'))
        (Finset.mem_union_right _ (subset_hNhd h S (by simp [hS])))
    have hdis_ins : Disjoint (insert e E') ((insert e E').image f) := by
      refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
      rw [Finset.image_insert, Finset.mem_insert] at hx2
      rcases Finset.mem_insert.1 hx1 with rfl | hx1' <;> rcases hx2 with hx2' | hx2'
      · exact Finset.disjoint_left.1 dis heA (Finset.mem_image.2 ⟨x, heA, hx2'.symm⟩)
      · obtain ⟨e', he', hf'⟩ := Finset.mem_image.1 hx2'
        exact Finset.disjoint_left.1 hE'_F' (mem_ends.2 (Or.inr ⟨e', he', hf'⟩))
          (Finset.mem_union_right _ (subset_hNhd h S (by simp [hS])))
      · exact Finset.disjoint_left.1 hE'_F' (mem_ends.2 (Or.inl hx1'))
          (Finset.mem_union_right _ (subset_hNhd h S (by simp [hS, hx2'])))
      · exact Finset.disjoint_left.1 hE'_dis hx1' hx2'
    have hends_ins : ends f (insert e E') = S ∪ ends f E' := by
      ext x
      simp only [mem_ends, Finset.mem_union, Finset.mem_insert, hS, Finset.mem_singleton]
      constructor
      · rintro ((rfl | h1) | ⟨e', rfl | h1, rfl⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (Or.inr ⟨e', h1, rfl⟩)
      · rintro ((rfl | rfl) | (h1 | ⟨e', h1, rfl⟩))
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨e, Or.inl rfl, rfl⟩
        · exact Or.inl (Or.inr h1)
        · exact Or.inr ⟨e', Or.inr h1, rfl⟩
    refine ⟨insert e E', by rw [Finset.card_insert_of_notMem hne_e, hE'_card],
      hdis_ins, Finset.insert_subset heA hE'_sub, ?_, ?_⟩
    · rw [hends_ins]
      refine Finset.disjoint_union_left.2 ⟨?_, ?_⟩
      · refine Finset.disjoint_left.2 fun x hx hxF => ?_
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact heF hxF
        · exact hfeF (Finset.mem_singleton.1 hx' ▸ hxF)
      · exact hE'_F'.mono_right Finset.subset_union_left
    · intro a ha b hb hab
      rw [hends_ins, Finset.mem_union] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · simp only [hS, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with ha' | ha' <;> rcases hb with hb' | hb' <;> rw [ha', hb'] at hab
        · exact hfix e hab
        · exact (nf e).1 hab
        · exact (nf e).2 hab
        · exact hfix (f e) hab
      · exact Finset.disjoint_left.1 hE'_F' hb
          (Finset.mem_union_right _ (mem_hNhd_iff.2 (Or.inr (Or.inl ⟨a, ha, hab⟩))))
      · exact Finset.disjoint_left.1 hE'_F' ha
          (Finset.mem_union_right _ (mem_hNhd_iff.2 (Or.inr (Or.inr ⟨b, hb, hab⟩))))
      · exact hE'_ind a ha b hb hab

/-- Given three Hamilton cycles `f`, `g`, `h` on `Q` with `|Q| ≥ 12 * (k₁ + k₂) + 6 * r + 1`,
there exist `k₁` edges `E₁` of `f`, `k₂` edges `E₂` of `g`, and a contiguous arc
`W = {w, h w, ..., h^[r-1] w}` of `h` such that:
* `Spread f g E₁ E₂`,
* `V = ends f E₁ ∪ ends g E₂` is an independent set in `h`,
* `V` is disjoint from `hNhd h W` (so every edge `(h^[i] w, h^[i+1] w)` has both ends outside `V`). -/
theorem exists_spread_indep_tail [Fintype Q] (hf : Round f) (hg : Round g) (hh : Round h)
    (nf : NoCommon h f) (ng : NoCommon h g) {k₁ k₂ r : ℕ}
    (hcard : 12 * (k₁ + k₂) + 6 * r + 1 ≤ Fintype.card Q) :
    ∃ (E₁ E₂ : Finset Q) (w : Q),
      E₁.card = k₁ ∧ E₂.card = k₂ ∧ Spread f g E₁ E₂ ∧
      (∀ a ∈ ends f E₁ ∪ ends g E₂, ∀ b ∈ ends f E₁ ∪ ends g E₂, h a ≠ b) ∧
      (∀ i < r, h^[i] w ∉ ends f E₁ ∪ ends g E₂ ∧ h (h^[i] w) ∉ ends f E₁ ∪ ends g E₂) := by
  have : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨w⟩ := ‹Nonempty Q›
  by_cases hzero : k₁ = 0 ∧ k₂ = 0 ∧ r = 0
  · rcases hzero with ⟨rfl, rfl, rfl⟩
    exact ⟨∅, ∅, w, rfl, rfl, ⟨by simp, by simp, by simp [ends]⟩, by simp [ends], by simp⟩
  have hcard3 : 3 ≤ Fintype.card Q := by omega
  have hfix : ∀ q, h q ≠ q := fun q => (hh.simple hcard3 q).1
  set W : Finset Q := (Finset.range r).image (fun i => h^[i] w) with hW
  have hW_card : W.card ≤ r := (Finset.card_image_le).trans (by simp)
  set F₀ : Finset Q := hNhd h W with hF₀
  have hF₀_card : F₀.card ≤ 3 * r := (card_hNhd_le h W).trans (by omega)
  -- Step 1: pick E₁ avoiding F₀
  obtain ⟨A₁, dis₁, hends₁⟩ := hf.exists_mates w
  have hc₁ : Fintype.card Q - 1 ≤ (ends f A₁).card := by
    have hsub : (Finset.univ.erase w : Finset Q) ⊆ ends f A₁ := fun q hq => by
      by_contra hnot
      exact (Finset.mem_erase.1 hq).1 ((hends₁ q).1 hnot).2
    calc Fintype.card Q - 1 = (Finset.univ.erase w : Finset Q).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
      _ ≤ (ends f A₁).card := Finset.card_le_card hsub
  obtain ⟨E₁, hE₁_card, hE₁_dis, _, hE₁_F₀, hE₁_ind⟩ :=
    exists_indep_edges dis₁ hfix nf F₀ k₁ (by omega)
  have hV₁_card : (ends f E₁).card ≤ 2 * k₁ := by
    calc (ends f E₁).card ≤ E₁.card + (E₁.image f).card := Finset.card_union_le _ _
      _ ≤ E₁.card + E₁.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * k₁ := by omega
  -- Step 2: pick E₂ avoiding F₁ = F₀ ∪ hNhd h (ends f E₁)
  set F₁ : Finset Q := F₀ ∪ hNhd h (ends f E₁) with hF₁
  have hF₁_card : F₁.card ≤ 3 * r + 6 * k₁ := by
    calc F₁.card ≤ F₀.card + (hNhd h (ends f E₁)).card := Finset.card_union_le _ _
      _ ≤ F₀.card + 3 * (ends f E₁).card := Nat.add_le_add_left (card_hNhd_le h _) _
      _ ≤ 3 * r + 6 * k₁ := by omega
  obtain ⟨A₂, dis₂, hends₂⟩ := hg.exists_mates w
  have hc₂ : Fintype.card Q - 1 ≤ (ends g A₂).card := by
    have hsub : (Finset.univ.erase w : Finset Q) ⊆ ends g A₂ := fun q hq => by
      by_contra hnot
      exact (Finset.mem_erase.1 hq).1 ((hends₂ q).1 hnot).2
    calc Fintype.card Q - 1 = (Finset.univ.erase w : Finset Q).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
      _ ≤ (ends g A₂).card := Finset.card_le_card hsub
  obtain ⟨E₂, hE₂_card, hE₂_dis, _, hE₂_F₁, hE₂_ind⟩ :=
    exists_indep_edges dis₂ hfix ng F₁ k₂ (by omega)
  refine ⟨E₁, E₂, w, hE₁_card, hE₂_card, ?_, ?_, ?_⟩
  · refine ⟨hE₁_dis, hE₂_dis, Finset.disjoint_left.2 fun x hx1 hx2 => ?_⟩
    exact Finset.disjoint_left.1 hE₂_F₁ hx2
      (Finset.mem_union_right _ (subset_hNhd h (ends f E₁) hx1))
  · intro a ha b hb hab
    rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
    · exact hE₁_ind a ha b hb hab
    · exact Finset.disjoint_left.1 hE₂_F₁ hb
        (Finset.mem_union_right _ (mem_hNhd_iff.2 (Or.inr (Or.inl ⟨a, ha, hab⟩))))
    · exact Finset.disjoint_left.1 hE₂_F₁ ha
        (Finset.mem_union_right _ (mem_hNhd_iff.2 (Or.inr (Or.inr ⟨b, hb, hab⟩))))
    · exact hE₂_ind a ha b hb hab
  · intro i hi
    have hmemW : h^[i] w ∈ W := Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩
    have h1 : h^[i] w ∈ F₀ := subset_hNhd h W hmemW
    have h2 : h (h^[i] w) ∈ F₀ := mem_hNhd_iff.2 (Or.inr (Or.inl ⟨h^[i] w, hmemW, rfl⟩))
    constructor
    · rintro hV
      rcases Finset.mem_union.1 hV with hV | hV
      · exact Finset.disjoint_left.1 hE₁_F₀ hV h1
      · exact Finset.disjoint_left.1 hE₂_F₁ hV (Finset.mem_union_left _ h1)
    · rintro hV
      rcases Finset.mem_union.1 hV with hV | hV
      · exact Finset.disjoint_left.1 hE₁_F₀ hV h2
      · exact Finset.disjoint_left.1 hE₂_F₁ hV (Finset.mem_union_left _ h2)

end LiftedTours
