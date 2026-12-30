module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Packing disjoint `4 × 5` boards in `ℤ/p`

Finite counting lemma for the proof of `notes/problems/gillibert-fair-traversal.md` ("Many steps
in N: every p, with one class on the line"), complementing `BoardLoop.lean` and
`BoardSwitching.lean`:

Given `α, β : ZMod p`, a *`4 × 5` board* anchored at `b : ZMod p` is the image
`board α β b = {b + x * α + y * β : 0 ≤ x < 4, 0 ≤ y < 5}`.

* Any `bad : Finset (ZMod p)` meets at most `20 * bad.card` boards (`card_meeting_bad_le`).
* Any single board `board α β b₀` meets at most `7 * 9 = 63` boards (`card_overlapping_le`).
* Therefore, by greedy deletion, there is a collection `chosen : Finset (ZMod p)` of pairwise
  disjoint boards, all disjoint from `bad`, with
  `p - 20 * bad.card ≤ 63 * chosen.card` (`exists_disjoint_boards`).
* When `bad.card ≤ 3`, this gives `p - 60 ≤ 63 * chosen.card` (`exists_disjoint_boards_three`).

Ours (no source): the Lean formalization.
-/

@[expose] public section

namespace BoardPacking

open Finset

/-- The `4 × 5` board anchored at `b : ZMod p` with steps `α, β`. -/
def board {p : ℕ} (α β b : ZMod p) : Finset (ZMod p) :=
  (univ : Finset (Fin 4 × Fin 5)).image fun xy => b + (xy.1.val : ZMod p) * α + (xy.2.val : ZMod p) * β

/-- Every board has at most `20` elements. -/
lemma card_board_le {p : ℕ} (α β b : ZMod p) : (board α β b).card ≤ 20 := by
  calc (board α β b).card
      ≤ (univ : Finset (Fin 4 × Fin 5)).card := card_image_le
    _ = 20 := by decide

/-- The set of anchors whose board hits a fixed element `z : ZMod p`. -/
def hitBy {p : ℕ} (α β z : ZMod p) : Finset (ZMod p) :=
  (univ : Finset (Fin 4 × Fin 5)).image fun xy => z - (xy.1.val : ZMod p) * α - (xy.2.val : ZMod p) * β

lemma mem_hitBy_iff {p : ℕ} (α β z b : ZMod p) :
    b ∈ hitBy α β z ↔ z ∈ board α β b := by
  simp only [hitBy, board, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨xy, rfl⟩; exact ⟨xy, by ring⟩
  · rintro ⟨xy, rfl⟩; exact ⟨xy, by ring⟩

lemma card_hitBy_le {p : ℕ} (α β z : ZMod p) : (hitBy α β z).card ≤ 20 := by
  calc (hitBy α β z).card
      ≤ (univ : Finset (Fin 4 × Fin 5)).card := card_image_le
    _ = 20 := by decide

/-- The set of anchors whose board meets `bad` has cardinality at most `20 * bad.card`. -/
lemma card_meeting_bad_le {p : ℕ} [NeZero p] (α β : ZMod p) (bad : Finset (ZMod p)) :
    (univ.filter fun b : ZMod p => ¬ Disjoint (board α β b) bad).card ≤ 20 * bad.card := by
  have hsub : (univ.filter fun b : ZMod p => ¬ Disjoint (board α β b) bad) ⊆
      bad.biUnion fun z => hitBy α β z := by
    intro b hb
    simp only [mem_filter, mem_univ, true_and, Finset.not_disjoint_iff] at hb
    obtain ⟨z, hz1, hz2⟩ := hb
    exact mem_biUnion.2 ⟨z, hz2, (mem_hitBy_iff α β z b).2 hz1⟩
  calc (univ.filter fun b : ZMod p => ¬ Disjoint (board α β b) bad).card
      ≤ (bad.biUnion fun z => hitBy α β z).card := card_le_card hsub
    _ ≤ ∑ z ∈ bad, (hitBy α β z).card := card_biUnion_le
    _ ≤ ∑ _z ∈ bad, 20 := sum_le_sum fun z _ => card_hitBy_le α β z
    _ = 20 * bad.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- The difference set `{(-3..3) * α + (-4..4) * β}` (at most `7 * 9 = 63` elements). -/
def overlapSet {p : ℕ} (α β : ZMod p) : Finset (ZMod p) :=
  (univ : Finset (Fin 7 × Fin 9)).image fun uv =>
    ((uv.1.val : ℤ) - 3 : ZMod p) * α + ((uv.2.val : ℤ) - 4 : ZMod p) * β

lemma card_overlapSet_le {p : ℕ} (α β : ZMod p) : (overlapSet α β).card ≤ 63 := by
  calc (overlapSet α β).card
      ≤ (univ : Finset (Fin 7 × Fin 9)).card := card_image_le
    _ = 63 := by decide

/-- Two boards overlap only if their anchors differ by an element of `overlapSet α β`. -/
lemma card_overlapping_le {p : ℕ} [NeZero p] (α β b₀ : ZMod p) :
    (univ.filter fun b : ZMod p => ¬ Disjoint (board α β b) (board α β b₀)).card ≤ 63 := by
  have hsub : (univ.filter fun b : ZMod p => ¬ Disjoint (board α β b) (board α β b₀)) ⊆
      (overlapSet α β).image (fun d => b₀ + d) := by
    intro b hb
    simp only [mem_filter, mem_univ, true_and, Finset.not_disjoint_iff] at hb
    obtain ⟨z, hz1, hz2⟩ := hb
    simp only [board, mem_image, mem_univ, true_and] at hz1 hz2
    obtain ⟨⟨x₁, y₁⟩, h1⟩ := hz1
    obtain ⟨⟨x₂, y₂⟩, h2⟩ := hz2
    have hu : x₂.val + 3 - x₁.val < 7 := by omega
    have hv : y₂.val + 4 - y₁.val < 9 := by omega
    refine mem_image.2 ⟨(((x₂.val + 3 - x₁.val : ℕ) : ℤ) - 3 : ZMod p) * α +
      (((y₂.val + 4 - y₁.val : ℕ) : ℤ) - 4 : ZMod p) * β, ?_, ?_⟩
    · refine mem_image.2 ⟨(⟨x₂.val + 3 - x₁.val, hu⟩, ⟨y₂.val + 4 - y₁.val, hv⟩), mem_univ _, ?_⟩
      simp
    · have hxu : (((x₂.val + 3 - x₁.val : ℕ) : ℤ) - 3) = (x₂.val : ℤ) - (x₁.val : ℤ) := by omega
      have hyv : (((y₂.val + 4 - y₁.val : ℕ) : ℤ) - 4) = (y₂.val : ℤ) - (y₁.val : ℤ) := by omega
      have hxu' : ((((x₂.val + 3 - x₁.val : ℕ) : ℤ) - 3 : ℤ) : ZMod p) =
          (x₂.val : ZMod p) - (x₁.val : ZMod p) := by rw [hxu]; push_cast; rfl
      have hyv' : ((((y₂.val + 4 - y₁.val : ℕ) : ℤ) - 4 : ℤ) : ZMod p) =
          (y₂.val : ZMod p) - (y₁.val : ZMod p) := by rw [hyv]; push_cast; rfl
      push_cast at hxu' hyv' ⊢
      rw [hxu', hyv']
      simp only at h1 h2
      linear_combination h2 - h1
  calc (univ.filter fun b : ZMod p => ¬ Disjoint (board α β b) (board α β b₀)).card
      ≤ ((overlapSet α β).image (fun d => b₀ + d)).card := card_le_card hsub
    _ ≤ (overlapSet α β).card := card_image_le
    _ ≤ 63 := card_overlapSet_le α β

/-- Greedy packing of pairwise disjoint boards inside any set of allowed anchors `avail`. -/
lemma greedy_pack {p : ℕ} [NeZero p] (α β : ZMod p) :
    ∀ (n : ℕ) (avail : Finset (ZMod p)), avail.card ≤ n →
      ∃ chosen : Finset (ZMod p),
        chosen ⊆ avail ∧
        (∀ b₁ ∈ chosen, ∀ b₂ ∈ chosen, b₁ ≠ b₂ → Disjoint (board α β b₁) (board α β b₂)) ∧
        avail.card ≤ 63 * chosen.card
  | 0, avail, h => by
    have he : avail = ∅ := card_eq_zero.1 (by omega)
    subst he; exact ⟨∅, Subset.refl _, by simp, by simp⟩
  | n + 1, avail, h => by
    by_cases hem : avail = ∅
    · subst hem; exact ⟨∅, Subset.refl _, by simp, by simp⟩
    · obtain ⟨b₀, hb₀⟩ := ne_empty_iff_nonempty.1 hem
      let bad0 : Finset (ZMod p) := avail.filter fun b => ¬ Disjoint (board α β b) (board α β b₀)
      let rest : Finset (ZMod p) := avail.filter fun b => Disjoint (board α β b) (board α β b₀)
      have hb₀_in : b₀ ∈ bad0 := by
        simp only [bad0, mem_filter, hb₀, true_and, Finset.not_disjoint_iff]
        by_cases hne : (board α β b₀).Nonempty
        · obtain ⟨z, hz⟩ := hne; exact ⟨z, hz, hz⟩
        · have : b₀ ∈ board α β b₀ := by
            simp only [board, mem_image, mem_univ, true_and]
            exact ⟨(0, 0), by simp⟩
          exact (hne ⟨b₀, this⟩).elim
      have hbad0_pos : 1 ≤ bad0.card := card_pos.2 ⟨b₀, hb₀_in⟩
      have hbad0_le : bad0.card ≤ 63 := by
        refine (card_le_card (s := bad0)
          (t := univ.filter fun b : ZMod p => ¬ Disjoint (board α β b) (board α β b₀)) ?_).trans
          (card_overlapping_le α β b₀)
        intro b hb; simp only [bad0, mem_filter, mem_univ, true_and] at hb ⊢; exact hb.2
      have hsplit : avail.card = bad0.card + rest.card := by
        simpa [bad0, rest, not_not] using
          (Finset.card_filter_add_card_filter_not (s := avail)
            (p := fun b => ¬ Disjoint (board α β b) (board α β b₀))).symm
      have hrest_le : rest.card ≤ n := by omega
      obtain ⟨ch, hch_sub, hch_disj, hch_card⟩ := greedy_pack α β n rest hrest_le
      have hb₀_not : b₀ ∉ ch := fun hmem => by
        have := hch_sub hmem
        simp only [rest, mem_filter] at this
        have hdisj : Disjoint (board α β b₀) (board α β b₀) := this.2
        have hne : b₀ ∈ board α β b₀ := by
          simp only [board, mem_image, mem_univ, true_and]; exact ⟨(0, 0), by simp⟩
        exact Finset.disjoint_left.1 hdisj hne hne
      refine ⟨insert b₀ ch, ?_, ?_, ?_⟩
      · intro b hb
        rcases mem_insert.1 hb with rfl | hb'
        · exact hb₀
        · exact (mem_filter.1 (hch_sub hb')).1
      · intro b₁ hb₁ b₂ hb₂ hne
        rcases mem_insert.1 hb₁ with rfl | h1 <;> rcases mem_insert.1 hb₂ with rfl | h2
        · exact (hne rfl).elim
        · exact ((mem_filter.1 (hch_sub h2)).2).symm
        · exact (mem_filter.1 (hch_sub h1)).2
        · exact hch_disj b₁ h1 b₂ h2 hne
      · rw [card_insert_of_notMem hb₀_not]
        calc avail.card = bad0.card + rest.card := hsplit
          _ ≤ 63 + 63 * ch.card := by omega
          _ = 63 * (ch.card + 1) := by ring

/-- **Disjoint `4 × 5` board packing.** For any `α, β : ZMod p` and any forbidden set `bad`,
there exists a family `chosen` of pairwise disjoint boards, each disjoint from `bad`, with
`p - 20 * bad.card ≤ 63 * chosen.card`. -/
theorem exists_disjoint_boards {p : ℕ} [NeZero p] (α β : ZMod p) (bad : Finset (ZMod p)) :
    ∃ chosen : Finset (ZMod p),
      (∀ b ∈ chosen, Disjoint (board α β b) bad) ∧
      (∀ b₁ ∈ chosen, ∀ b₂ ∈ chosen, b₁ ≠ b₂ → Disjoint (board α β b₁) (board α β b₂)) ∧
      p ≤ 63 * chosen.card + 20 * bad.card := by
  let avail : Finset (ZMod p) := univ.filter fun b => Disjoint (board α β b) bad
  let forb : Finset (ZMod p) := univ.filter fun b => ¬ Disjoint (board α β b) bad
  have hsplit : (univ : Finset (ZMod p)).card = forb.card + avail.card := by
    simpa [forb, avail, not_not] using
      (Finset.card_filter_add_card_filter_not (s := (univ : Finset (ZMod p)))
        (p := fun b => ¬ Disjoint (board α β b) bad)).symm
  have hcard_u : (univ : Finset (ZMod p)).card = p := ZMod.card p
  have hforb : forb.card ≤ 20 * bad.card := card_meeting_bad_le α β bad
  obtain ⟨chosen, hsub, hdisj, hch⟩ := greedy_pack α β avail.card avail le_rfl
  refine ⟨chosen, fun b hb => (mem_filter.1 (hsub hb)).2, hdisj, by omega⟩

/-- **Three forbidden cosets give `(p - 60) / 63` disjoint `4 × 5` boards.** -/
theorem exists_disjoint_boards_three {p : ℕ} [NeZero p] (α β : ZMod p)
    {bad : Finset (ZMod p)} (hbad : bad.card ≤ 3) :
    ∃ chosen : Finset (ZMod p),
      (∀ b ∈ chosen, Disjoint (board α β b) bad) ∧
      (∀ b₁ ∈ chosen, ∀ b₂ ∈ chosen, b₁ ≠ b₂ → Disjoint (board α β b₁) (board α β b₂)) ∧
      p ≤ 63 * chosen.card + 60 := by
  obtain ⟨chosen, h1, h2, h3⟩ := exists_disjoint_boards α β bad
  exact ⟨chosen, h1, h2, by omega⟩

end BoardPacking
