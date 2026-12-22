module

public import MusicConjectures.Chords.BCITwoQP
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NormNum

/-!
# BCI for `2 m` notes: the multiplier that removes a twist

The draft `notes/problems/bci-2qp-draft.md` (section "The two-sided statement", item 1, case
(ii b)) reduces two-sided conjugacy on `2 m` notes, `m` odd, to removing a *twist*: the odd part of
a regular cyclic subgroup adds `1` on the even notes and `λ` on the odd ones. It removes the twist
with a symmetry of the web that multiplies the even notes by `λ` and fixes the odd notes. This file
proves that this map, with a suitable map on the blocks, keeps the web (`keepsWeb_twistMul`), from
the two facts the draft derives: `λ` is a multiplier of both halves of the chord, up to the
translations `α_ε`, and each block has a target block (`exists_target`, from `(λ - 1) z - α_δ`
lying in the sum of the period groups of the halves).

The notes and blocks are `ZMod 2 × D` (by the Chinese remainder theorem, `ZMod (2 m)` for `m`
odd, with `D = ZMod m`); the half `A_ε` of a chord `A` is `{x | (ε, x) ∈ A}`.
-/

@[expose] public section

namespace OrbitCover.TwoQP

variable {D : Type*} [AddCommGroup D]

/-- The notes map of the multiplier: multiply the even notes by `λ`, fix the odd notes. -/
def twistMul (l : D →+ D) (y : ZMod 2 × D) : ZMod 2 × D :=
  if y.1 = 0 then (0, l y.2) else y

/-- `p` is a **period** of the half `ε` of `A`. -/
def IsHalfPeriod (A : Set (ZMod 2 × D)) (ε : ZMod 2) (p : D) : Prop :=
  ∀ x, (ε, x) ∈ A ↔ (ε, x + p) ∈ A

/-- **The multiplier keeps the web.** Suppose `λ` maps each half `A_ε` onto `A_ε + α_ε`
(`hl`), and every block `(δ, z)` has a target `w` with `w - (λ z - α_δ)` a period of `A_δ` and
`w - z` a period of `A_(δ + 1)` (`hw`). Then multiplying the even notes by `λ`, fixing the odd
notes, and sending each block `(δ, z)` to `(δ, w)` keeps the web of `A`. -/
theorem keepsWeb_twistMul {A : Set (ZMod 2 × D)} {l : D →+ D} {α : ZMod 2 → D}
    (hl : ∀ ε x, (ε, x) ∈ A ↔ (ε, l x - α ε) ∈ A) {w : ZMod 2 → D → D}
    (hw : ∀ δ z, IsHalfPeriod A δ (w δ z - (l z - α δ)) ∧ IsHalfPeriod A (δ + 1) (w δ z - z)) :
    KeepsWeb A (twistMul l) (fun z => (z.1, w z.1 z.2)) := by
  rintro ⟨e, y⟩ ⟨δ, z⟩
  obtain ⟨h0, h1⟩ := hw δ z
  rcases (show ∀ e : ZMod 2, e = 0 ∨ e = 1 by decide) e with rfl | rfl
  · have e1 : (δ, z) - ((0 : ZMod 2), y) = (δ, z - y) := by ext <;> simp
    have e2 : (δ, w δ z) - twistMul l ((0 : ZMod 2), y) = (δ, w δ z - l y) := by
      ext <;> simp [twistMul]
    rw [e1, e2, hl δ (z - y), h0 (l (z - y) - α δ)]
    have : l (z - y) - α δ + (w δ z - (l z - α δ)) = w δ z - l y := by rw [map_sub]; abel
    rw [this]
  · have hδ : δ - 1 = δ + 1 := by
      rw [sub_eq_add_neg]; congr 1
    have e1 : (δ, z) - ((1 : ZMod 2), y) = (δ + 1, z - y) := by ext <;> simp [hδ]
    have e2 : (δ, w δ z) - twistMul l ((1 : ZMod 2), y) = (δ + 1, w δ z - y) := by
      ext <;> simp [twistMul, hδ]
    rw [e1, e2, h1 (z - y)]
    have : z - y + (w δ z - z) = w δ z - y := by abel
    rw [this]

/-- **Each block has a target** when `(λ - 1) z - α_δ` is a sum of a period of `A_δ` and a period
of `A_(δ + 1)`: take `w = z + q`, with `p + q` that sum. -/
theorem exists_target {A : Set (ZMod 2 × D)} {l : D →+ D} {α : ZMod 2 → D} {δ : ZMod 2} {z : D}
    {p q : D} (hp : IsHalfPeriod A δ p) (hq : IsHalfPeriod A (δ + 1) q)
    (hpq : l z - z - α δ = p + q) :
    ∃ w, IsHalfPeriod A δ (w - (l z - α δ)) ∧ IsHalfPeriod A (δ + 1) (w - z) := by
  refine ⟨z + q, ?_, by simpa using hq⟩
  have : z + q - (l z - α δ) = -p := by
    have := hpq; rw [← sub_eq_zero] at this ⊢; rw [← neg_eq_zero, ← this]; abel
  rw [this]
  intro x
  rw [hp (x + -p), neg_add_cancel_right]

/-- **The arithmetic of the multiplier step.** In `ZMod m`, if `r` is a unit (for instance
`r = ord λ`, which divides `φ m`, when `gcd(m, φ m) = 1`) and `r • α` lies in a subgroup `P`, so
does `α`. -/
theorem mem_of_nsmul_mem {m r : ℕ} [NeZero m] (hr : r.Coprime m) {P : AddSubgroup (ZMod m)}
    {α : ZMod m} (h : r • α ∈ P) : α ∈ P := by
  set u := ZMod.unitOfCoprime r hr
  have hu : (u : ZMod m) = r := ZMod.coe_unitOfCoprime r hr
  have : α = (u⁻¹ : (ZMod m)ˣ).val.val • (r • α) := by
    rw [nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val, ← mul_assoc, ← hu, Units.inv_mul,
      one_mul]
  rw [this]
  exact P.nsmul_mem h _

end OrbitCover.TwoQP
