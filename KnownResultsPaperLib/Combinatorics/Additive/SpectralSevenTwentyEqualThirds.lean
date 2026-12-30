module

public import Mathlib.Data.Fintype.Perm
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwenty
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralEqualThirds.Rules
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralEqualThirds.Pat33
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralEqualThirds.Pat35
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralEqualThirds.Pat37

/-!
# Fuglede's conjecture on 720 pulses

* `TilingCanons.equalThirds720`: the statement `EqualThirds720` that `SpectralSevenTwenty.lean` leaves.
* `TilingCanons.fugledeOnClock_sevenTwenty`: a nonempty rhythm on 720 pulses tiles if and only if it is spectral.

**The proof of the first.** Let `(A, B)` be a spectral pair of 60 onsets, `B` with 20 onsets in each class modulo `3`
and `A` not, that do not both tile. The 38 patterns of `SpectralSevenTwentyPatterns.lean` leave three
for `A`; each class of `A` modulo `3` is cut in three equal parts by the classes modulo `9`
(`EqualThirds.card_nine_eq`), so the parts have the sizes `4, 4, 12`, or `4, 8, 8`, or `5, 5, 10`. For each of the
three, a list of certificates on the numbers of pairs by class, and a case tree on the orders that occur, are a
contradiction (`SpectralEqualThirds/`).
-/

@[expose] public section

namespace TilingCanons

open ZMod ClassPairs

/-- The sizes of the parts, from the sum of their squares. -/
theorem exists_perm_sizes : ∀ v ∈ [(176, 4, 4, 12), (144, 4, 8, 8), (150, 5, 5, 10)], ∀ c₀ c₁ c₂ : Fin 21,
    c₀.val + c₁.val + c₂.val = 20 → c₀.val ^ 2 + c₁.val ^ 2 + c₂.val ^ 2 = v.1 →
      ∃ σ : Equiv.Perm (Fin 3), ∀ s : Fin 3, ![c₀.val, c₁.val, c₂.val] s = ![v.2.1, v.2.2.1, v.2.2.2] (σ s) := by
  decide +kernel

/-- The three patterns with `1200` pairs on one side. -/
theorem pairsDvd_three_of_equalThirds {A B : Finset (ZMod 720)} (h : EqualThirds A B) :
    pairsDvd A 3 = 1584 ∨ pairsDvd A 3 = 1296 ∨ pairsDvd A 3 = 1350 := by
  have key : ∀ p ∈ patterns720, p.1 ≠ 1200 ∧ (p.2.2.2.1 = 1200 → p.1 = 1584 ∨ p.1 = 1296 ∨ p.1 = 1350) := by
    decide +kernel
  have hp : ∃ p ∈ patterns720, InPattern p (pairsDvd A 3) (pairsDvd A 9) (pairsDvd B 3) (pairsDvd B 9) ∨
      InPattern p (pairsDvd B 3) (pairsDvd B 9) (pairsDvd A 3) (pairsDvd A 9) := by
    by_cases hT : ∃ C, IsTiling A C
    · obtain ⟨p, hp, h1⟩ := exists_inPattern_of_not_isTiling (A := B) (B := A) h.pair.symm h.card_right
        fun hT' => h.not_tile ⟨hT, hT'⟩
      exact ⟨p, hp, h1.symm⟩
    · exact exists_inPattern_of_not_isTiling (A := A) (B := B) h.pair h.card_left hT
  obtain ⟨p, hp, h1 | h1⟩ := hp
  · have h2 := (key p hp).2 (h1.2.1.symm.trans h.right)
    rwa [← h1.1.1] at h2
  · exact absurd (h1.1.1.symm.trans h.right) (key p hp).1

/-- **The step that `SpectralSevenTwenty.lean` leaves.** In a spectral pair of 60 onsets, one side with 20 onsets in each class
modulo `3` and the other not, both sides tile. -/
theorem equalThirds720 : EqualThirds720 := by
  intro A B hAB hA hB3 hA3
  by_contra hnt
  have h : EqualThirds A B := ⟨hAB, hA, hB3, hA3, hnt⟩
  have h0 := h.card_nine_eq 0 0
  have h1 := h.card_nine_eq 1 0
  have h2 := h.card_nine_eq 2 0
  have hs := sum_card_three hA
  have hq := pairsDvd_three A
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, add_zero] at h0 h1 h2
  generalize (A.filter fun a => a.val % 9 = 0).card = c₀ at h0
  generalize (A.filter fun a => a.val % 9 = 1).card = c₁ at h1
  generalize (A.filter fun a => a.val % 9 = 2).card = c₂ at h2
  rw [← h0, ← h1, ← h2] at hs hq
  have hsum : c₀ + c₁ + c₂ = 20 := by lia
  have hq' : pairsDvd A 3 = 9 * (c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2) := by rw [hq]; ring
  have hp := fun v hv => exists_perm_sizes v hv ⟨c₀, by lia⟩ ⟨c₁, by lia⟩ ⟨c₂, by lia⟩ hsum
  have hσ : ∀ {x y z : ℕ} {σ : Equiv.Perm (Fin 3)}, (∀ s, ![c₀, c₁, c₂] s = ![x, y, z] (σ s)) →
      ∀ s : Fin 3, (A.filter fun a => a.val % 3 = s.val).card = 3 * ![x, y, z] (σ s) := fun hσ s => by
    rw [← hσ s]
    fin_cases s
    exacts [h0.symm, h1.symm, h2.symm]
  rcases pairsDvd_three_of_equalThirds h with h3 | h3 | h3
  · obtain ⟨σ, h4⟩ := hp (176, 4, 4, 12) (by decide) (by dsimp only; lia)
    exact h.false_of_steps (hσ h4) Pat33.rows₁_ok Pat33.rows₂_ok Pat33.rows₂_ok Pat33.steps_ok Pat33.mask_last
  · obtain ⟨σ, h4⟩ := hp (144, 4, 8, 8) (by decide) (by dsimp only; lia)
    exact h.false_of_steps (hσ h4) Pat35.rows₁_ok Pat35.rows₂_ok Pat35.rows₂_ok Pat35.steps_ok Pat35.mask_last
  · obtain ⟨σ, h4⟩ := hp (150, 5, 5, 10) (by decide) (by dsimp only; lia)
    exact h.false_of_steps (hσ h4) Pat37.rows₁_ok Pat37.rows₂_ok Pat37.rows₃_ok Pat37.steps_ok Pat37.mask_last

/-- **Fuglede's conjecture on 720 pulses**: a nonempty rhythm tiles if and only if it is spectral. -/
theorem fugledeOnClock_sevenTwenty : FugledeOnClock 720 :=
  fugledeOnClock_sevenTwenty_of_equalThirds equalThirds720

end TilingCanons
