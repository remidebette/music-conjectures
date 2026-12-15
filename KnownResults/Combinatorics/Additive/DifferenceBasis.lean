module

public import KnownResults.Combinatorics.Additive.HexachordTheorem
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum.Prime

/-!
# Difference bases and flat-interval chords (difference sets)

Two musical questions on a note clock `ZMod n` that came out of solved Left to Solve
problems:

1. **Difference bases** (`mo-264072`, asked by T. Banakh in 2017; disproved at `p = 37` on Left to Solve,
   PR #76408): a chord `B` whose differences `B - B` reach every interval of `ZMod n`
   (`Finset.IsDifferenceBasis`). Counting off-diagonal pairs `(a, b)` of `B` gives
   `|G| - 1 ≤ |B| (|B| - 1)` (`Finset.IsDifferenceBasis.card_mul_pred_ge`). On 12 notes this
   forces at least 4 notes, attained by the two all-interval tetrachords `{0, 1, 3, 7}` and
   `{0, 1, 4, 6}` (Forte 4-Z29 and 4-Z15); on 24 notes it forces at least 6 notes, attained by
   `{0, 1, 2, 3, 7, 15}`.

2. **Flat-interval chords / difference sets** (`mo-182266`; solved on Left to Solve, PR #132810):
   a chord `D` in which every nonzero interval occurs the same number `λ` of times
   (`Finset.IsAddDifferenceSet`). Summing nonzero interval multiplicities gives
   `|D| (|D| - 1) = λ (|G| - 1)` (`Finset.IsAddDifferenceSet.card_mul_pred_eq`), so when `|G| - 1`
   is prime only the trivial sizes `0`, `1`, `|G| - 1`, `|G|` can occur
   (`Finset.IsAddDifferenceSet.trivial_of_prime_pred`). In particular, neither the note clock
   of 12 notes (where `11` is prime) nor the note clock of 24 notes (where `23` is prime) has a
   nontrivial flat chord, whereas the 7-note diatonic note clock has `{0, 1, 3}` (`λ = 1`).

## Sources

* [MathOverflow 264072](https://mathoverflow.net/questions/264072) (question asked by T. Banakh, 2017) and
  Left to Solve [`mo-264072`](https://lefttosolve.com/p/mo-264072) (`@timlantin`,
  `lefttosolve2/open-math-agents` PR `#76408`, 2026-11-29); notes in `notes/problems/mo-264072.md`.
* [MathOverflow 182266](https://mathoverflow.net/questions/182266) (B. Xia, 2014; its definition) and Left to Solve
  [`mo-182266`](https://lefttosolve.com/p/mo-182266) (`lefttosolve2/open-math-agents`
  PR `#132810`); notes in `notes/problems/mo-182266.md`.
* T. Beth, D. Jungnickel, H. Lenz, *Design Theory*, 2nd ed., Cambridge Univ. Press (1999),
  Ch. VI, §1, Lemma 1.3 (`k(k - 1) = λ(v - 1)`).
* A. Forte, *The Structure of Atonal Music* (Yale Univ. Press, 1973), 4-Z15 and 4-Z29.

## Lean: what exists

* Mathlib provides `Finset.addConvolution` (`Mathlib/Combinatorics/Additive/Convolution.lean`),
  without difference bases or difference sets; Tau Ceti has neither.
* PaperLib (Google DeepMind's `formal-papers` v4.36.0, AI-written and agent-reviewed, not
  importable from `KnownResults`) defines `Finset.IsDifferenceSet` and proves
  `Finset.IsMulDifferenceSet.mul_sub_one_eq` in `PaperLib/Combinatorics/DifferenceSet/Defs.lean`
  (building on `PaperLib/Combinatorics/BlockDesign/DifferenceSet.lean`).

Ours: the standalone Mathlib-only statements and proofs in terms of `Finset.addConvolution`, with
corollaries on note clocks of 7, 12, and 24 notes.
-/

@[expose] public section

open scoped Pointwise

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

section DifferenceSet

variable {G : Type*} [AddGroup G] [DecidableEq G]

/-- A subset `D` of an additive group is a **difference set** with parameter `lam` if every
nonzero difference occurs `lam` times among ordered pairs of elements of `D`. In music: a chord
with a flat nonzero interval content. -/
def IsAddDifferenceSet (D : Finset G) (lam : ℕ) : Prop :=
  ∀ d : G, d ≠ 0 → D.addConvolution (-D) d = lam

private theorem card_filter_offDiag_sub_eq (D : Finset G) {d : G} (hd : d ≠ 0) :
    (D.offDiag.filter fun p : G × G => p.1 - p.2 = d).card = D.addConvolution (-D) d := by
  rw [addConvolution_neg_self_eq_card_filter]
  refine card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    rw [mem_filter, mem_offDiag] at hp
    refine mem_filter.mpr ⟨hp.1.2.1, ?_⟩
    rw [← hp.2, sub_add_cancel]
    exact hp.1.1
  · intro p hp q hq h2
    rw [mem_filter] at hp hq
    ext
    · have h1 : p.1 = d + p.2 := eq_add_of_sub_eq hp.2
      have h1' : q.1 = d + q.2 := eq_add_of_sub_eq hq.2
      rw [h1, h1', h2]
    · exact h2
  · intro b hb
    rw [mem_filter] at hb
    refine ⟨(d + b, b), mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb.2, hb.1, ?_⟩, ?_⟩, rfl⟩
    · intro h
      exact hd (add_eq_right.mp h)
    · rw [add_sub_cancel_right]

/-- **Difference-set parameter identity.** For a difference set `D` with parameter `lam` in a finite
group `G`, `|D| (|D| - 1) = lam (|G| - 1)`. -/
theorem IsAddDifferenceSet.card_mul_pred_eq [Fintype G] {D : Finset G} {lam : ℕ}
    (hD : D.IsAddDifferenceSet lam) :
    D.card * (D.card - 1) = lam * (Fintype.card G - 1) := by
  have hmaps : ∀ p ∈ D.offDiag, p.1 - p.2 ∈ (univ : Finset G).erase 0 := fun p hp =>
    mem_erase.mpr ⟨sub_ne_zero.mpr (mem_offDiag.mp hp).2.2, mem_univ _⟩
  have hfib := card_eq_sum_card_fiberwise (f := fun p : G × G => p.1 - p.2)
    (s := D.offDiag) (t := (univ : Finset G).erase 0) hmaps
  rw [offDiag_card_eq_mul_pred] at hfib
  rw [hfib]
  have hsum : ∑ d ∈ (univ : Finset G).erase 0,
      (D.offDiag.filter fun p : G × G => p.1 - p.2 = d).card =
      ∑ _d ∈ (univ : Finset G).erase 0, lam := by
    refine sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := (mem_erase.mp hd).1
    rw [card_filter_offDiag_sub_eq D hd0, hD d hd0]
  rw [hsum, sum_const, smul_eq_mul, card_erase_of_mem (mem_univ 0), card_univ, mul_comm]

/-- **No nontrivial flat-interval chord when `|G| - 1` is prime.** If `|G| - 1` is prime, every
difference set in `G` has cardinality `0`, `1`, `|G| - 1`, or `|G|`. -/
theorem IsAddDifferenceSet.trivial_of_prime_pred [Fintype G] {D : Finset G} {lam : ℕ}
    (hD : D.IsAddDifferenceSet lam) (hp : (Fintype.card G - 1).Prime) :
    D.card = 0 ∨ D.card = 1 ∨ D.card = Fintype.card G - 1 ∨ D.card = Fintype.card G := by
  set p := Fintype.card G - 1
  have hcard : D.card ≤ Fintype.card G := card_le_univ D
  have hp2 : 2 ≤ p := hp.two_le
  have hdvd : p ∣ D.card * (D.card - 1) := ⟨lam, by rw [hD.card_mul_pred_eq, mul_comm]⟩
  rcases hp.dvd_mul.mp hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq0 : q = 0 ∨ q = 1 := by
      have : p * q ≤ p + 1 := by omega
      have : q < 2 := by nlinarith
      omega
    rcases hq0 with rfl | rfl
    · left; omega
    · right; right; left; omega
  · rcases Nat.eq_zero_or_pos D.card with h0 | hpos
    · left; exact h0
    · have hq0 : q = 0 ∨ q = 1 := by
        have : p * q ≤ p := by omega
        have : q < 2 := by nlinarith
        omega
      rcases hq0 with rfl | rfl
      · right; left; omega
      · right; right; right; omega

end DifferenceSet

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

private theorem isDifferenceBasis_of_image_eq_univ {n : ℕ} [NeZero n] {B : Finset (ZMod n)}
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

/-- On the 7-step diatonic note clock, `{0, 1, 3}` is a planar difference set (`λ = 1`). -/
theorem isAddDifferenceSet_seven : ({0, 1, 3} : Finset (ZMod 7)).IsAddDifferenceSet 1 := by
  intro d hd
  rw [Finset.addConvolution_neg_self_eq_card_filter]
  fin_cases d <;> first | exact absurd rfl hd | decide

/-- On 12 notes (`11` is prime), there is no nontrivial flat-interval chord (difference set). -/
theorem no_nontrivial_addDifferenceSet_twelve {D : Finset (ZMod 12)} {lam : ℕ}
    (hD : D.IsAddDifferenceSet lam) :
    D.card = 0 ∨ D.card = 1 ∨ D.card = 11 ∨ D.card = 12 := by
  have h := hD.trivial_of_prime_pred (by rw [ZMod.card]; norm_num)
  rwa [ZMod.card] at h

/-- On 24 notes (`23` is prime), there is no nontrivial flat-interval chord (difference set). -/
theorem no_nontrivial_addDifferenceSet_twentyFour {D : Finset (ZMod 24)} {lam : ℕ}
    (hD : D.IsAddDifferenceSet lam) :
    D.card = 0 ∨ D.card = 1 ∨ D.card = 23 ∨ D.card = 24 := by
  have h := hD.trivial_of_prime_pred (by rw [ZMod.card]; norm_num)
  rwa [ZMod.card] at h

end ZMod
