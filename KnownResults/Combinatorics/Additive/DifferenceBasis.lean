module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

/-!
# Difference bases: chords whose intervals reach every interval

A chord `B` on a note clock `ZMod n` (or in any additive group) is a **difference basis** when its
differences `B - B` reach every interval (`Finset.IsDifferenceBasis`). Counting off-diagonal pairs
`(a, b)` of `B` gives `|G| - 1 ≤ |B| (|B| - 1)` (`Finset.IsDifferenceBasis.card_mul_pred_ge`). On
12 notes this forces at least 4 notes, attained by the two all-interval tetrachords `{0, 1, 3, 7}`
and `{0, 1, 4, 6}` (Forte 4-Z29 and 4-Z15); on 24 notes it forces at least 6 notes, attained by
`{0, 1, 2, 3, 7, 15}`.

## Sources

* [MathOverflow 264072](https://mathoverflow.net/questions/264072) (question asked by T. Banakh)
  and Left to Solve [`mo-264072`](https://lefttosolve.com/p/mo-264072) (`@timlantin`,
  `lefttosolve2/open-math-agents` PR `#76408`, disproved at `p = 37`); notes in
  `notes/problems/mo-264072.md`. The lower bound is the counting step of that problem.
* A. Forte, *The Structure of Atonal Music* (Yale Univ. Press, 1973), p. 21 (4-Z15 and 4-Z29
  are the only all-interval tetrachords) and Appendix 1 p. 180 (4-Z15 = `[0,1,4,6]`,
  4-Z29 = `[0,1,3,7]`, interval vector 111111).

## Lean: what exists

* Mathlib has `Finset.offDiag_card` but no difference bases; Tau Ceti has none.
* PaperLib (v4.36.0, AI-written and agent-reviewed) has `Group.IsDifferenceBasis` for a set in a
  multiplicative group and the bound `Nat.card G ≤ |T|²` (`Group.IsDifferenceBasis.natCard_le_sq`,
  `PaperLib/GroupTheory/DifferenceBasis/Basic.lean`). That bound gives the 4 notes on 12 but only
  5 on 24 notes; the sharper `|G| - 1 ≤ |B| (|B| - 1)` here gives 6. So this file keeps its own
  additive definition on `Finset`, as chords are written.

Ours: the definition, the counting bound, and the corollaries on note clocks of 12 and 24 notes.
-/

@[expose] public section

namespace Finset

section DifferenceBasis

variable {G : Type*} [AddGroup G]

/-- A subset `B` of an additive group is a **difference basis** if every group element is a
difference `a - b` of elements of `B`. In music: a chord whose intervals reach every interval of
the note clock. -/
def IsDifferenceBasis (B : Finset G) : Prop :=
  ∀ x : G, ∃ a ∈ B, ∃ b ∈ B, a - b = x

omit [AddGroup G] in
private theorem offDiag_card_eq_mul_pred (B : Finset G) :
    B.offDiag.card = B.card * (B.card - 1) := by
  rw [offDiag_card]
  cases h : B.card with
  | zero => simp
  | succ k => simp [Nat.mul_succ]

/-- **Difference-basis lower bound.** If `B` is a difference basis in a finite additive group `G`,
then `|G| - 1 ≤ |B| (|B| - 1)`, since each nonzero element comes from at least one off-diagonal
pair `(a, b)` of `B`. -/
theorem IsDifferenceBasis.card_mul_pred_ge [Fintype G] [DecidableEq G] {B : Finset G}
    (hB : B.IsDifferenceBasis) :
    Fintype.card G - 1 ≤ B.card * (B.card - 1) := by
  have hsub : (univ : Finset G).erase 0 ⊆ B.offDiag.image fun p : G × G => p.1 - p.2 := by
    intro x hx
    rw [mem_erase] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hB x
    have hab : a ≠ b := fun h => hx.1 (sub_eq_zero.mpr h)
    exact mem_image.mpr ⟨(a, b), mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩
  calc
    Fintype.card G - 1 = ((univ : Finset G).erase 0).card := by
      rw [card_erase_of_mem (mem_univ 0), card_univ]
    _ ≤ (B.offDiag.image fun p : G × G => p.1 - p.2).card := card_le_card hsub
    _ ≤ B.offDiag.card := card_image_le
    _ = B.card * (B.card - 1) := offDiag_card_eq_mul_pred B

end DifferenceBasis

end Finset

namespace ZMod

/-- On 12 notes, any chord whose intervals reach every interval has at least 4 notes. -/
theorem card_ge_four_of_isDifferenceBasis_twelve {B : Finset (ZMod 12)}
    (hB : B.IsDifferenceBasis) : 4 ≤ B.card := by
  have h := hB.card_mul_pred_ge
  rw [ZMod.card] at h
  by_contra hk
  have hk3 : B.card ≤ 3 := by omega
  have : B.card * (B.card - 1) ≤ 6 := by interval_cases B.card <;> norm_num
  omega

/-- A chord whose differences, over all pairs, cover the whole note clock is a difference basis
(the form in which `decide` checks the examples below). -/
theorem isDifferenceBasis_of_image_eq_univ {n : ℕ} [NeZero n] {B : Finset (ZMod n)}
    (h : ((B ×ˢ B).image fun p => p.1 - p.2) = Finset.univ) : B.IsDifferenceBasis := by
  intro x
  have hx : x ∈ (B ×ˢ B).image fun p => p.1 - p.2 := h ▸ Finset.mem_univ x
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_product] at hab
  exact ⟨a, hab.1, b, hab.2, rfl⟩

/-- The first all-interval tetrachord `{0, 1, 3, 7}` (Forte 4-Z29) reaches every interval mod 12. -/
theorem isDifferenceBasis_allInterval1 :
    ({0, 1, 3, 7} : Finset (ZMod 12)).IsDifferenceBasis :=
  isDifferenceBasis_of_image_eq_univ (by decide)

/-- The second all-interval tetrachord `{0, 1, 4, 6}` (Forte 4-Z15) reaches every interval mod 12. -/
theorem isDifferenceBasis_allInterval2 :
    ({0, 1, 4, 6} : Finset (ZMod 12)).IsDifferenceBasis :=
  isDifferenceBasis_of_image_eq_univ (by decide)

/-- On 24 quarter-tone notes, any chord whose intervals reach every interval has at least 6 notes. -/
theorem card_ge_six_of_isDifferenceBasis_twentyFour {B : Finset (ZMod 24)}
    (hB : B.IsDifferenceBasis) : 6 ≤ B.card := by
  have h := hB.card_mul_pred_ge
  rw [ZMod.card] at h
  by_contra hk
  have hk5 : B.card ≤ 5 := by omega
  have : B.card * (B.card - 1) ≤ 20 := by interval_cases B.card <;> norm_num
  omega

/-- A 6-note difference basis on 24 notes (`{0, 1, 2, 3, 7, 15}`), matching the lower bound. -/
theorem isDifferenceBasis_twentyFour :
    ({0, 1, 2, 3, 7, 15} : Finset (ZMod 24)).IsDifferenceBasis :=
  isDifferenceBasis_of_image_eq_univ (by decide)

end ZMod
