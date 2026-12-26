module

public import MusicConjectures.Chords.BCITwoQP
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NormNum
public import PaperLib.GroupTheory.Finite.Hall.Solvable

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

It also proves the web part of the draft's Lemma 2 (the odd part decides): an element of order 2
swapping the two classes by `a` on the notes and `b` on the blocks gives the periods `b - a` of
`A_0` and `a + b` of `A_1` (`periods_of_keepsWeb_classSwap`); then the class shifts by `0`, `a`
on the notes and `β`, `β + b` on the blocks, `β` half of `a - b`, keep the web
(`keepsWeb_lemma2`) and conjugate adding `m` to that swap (`classShift_conj_add`). For Lemma 3 (the
Hall step) it proves the group step (`exists_conj_eq_of_coprime`): in a finite solvable group, two
subgroups of order `m` with `m` prime to their index are conjugate. This is P. Hall's conjugacy
theorem (Gorenstein, *Finite groups*, Theorem 6.1.4), taken from PaperLib
(`Subgroup.IsHallPiSubgroup.exists_conj_eq`, `PaperLib/GroupTheory/Finite/Hall/Solvable.lean`,
formal-papers commit `c7d2cca`), which is AI-written and agent-reviewed.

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

/-! ### Lemma 2: the odd part decides -/

/-- Adding `s ε` on the class `ε` (notes or blocks), keeping each class. -/
def classShift (s : ZMod 2 → D) (y : ZMod 2 × D) : ZMod 2 × D := (y.1, y.2 + s y.1)

/-- **Class shifts keep the web** when the shift between each note class `e` and block class `δ`,
`t δ - s e`, is a period of the half `A_(δ - e)` they meet in. -/
theorem keepsWeb_classShift {A : Set (ZMod 2 × D)} {s t : ZMod 2 → D}
    (h : ∀ e δ, IsHalfPeriod A (δ - e) (t δ - s e)) :
    KeepsWeb A (classShift s) (classShift t) := by
  rintro ⟨e, y⟩ ⟨δ, z⟩
  have e1 : classShift t (δ, z) - classShift s (e, y) = (δ - e, z - y + (t δ - s e)) := by
    ext
    · rfl
    · simp only [classShift, Prod.snd_sub]; abel
  rw [e1, Prod.mk_sub_mk, ← h e δ (z - y)]

/-- The swap of the two classes with shifts: `(0, y) ↦ (1, y + a)` and `(1, y) ↦ (0, y - a)`. This
is the form of the element of order 2 of a regular cyclic subgroup whose odd part is the adding
maps of odd order (draft, Lemma 2). -/
def classSwap (a : D) (y : ZMod 2 × D) : ZMod 2 × D :=
  if y.1 = 0 then (1, y.2 + a) else (0, y.2 - a)

private theorem zmod2_cases (e : ZMod 2) : e = 0 ∨ e = 1 := by
  rcases (show ∀ e : ZMod 2, e = 0 ∨ e = 1 by decide) e with h | h <;> simp [h]

/-- **The swap gives the periods**: if the swaps by `a` on the notes and `b` on the blocks keep
the web, then `b - a` is a period of `A_0` and `a + b` one of `A_1`. -/
theorem periods_of_keepsWeb_classSwap {A : Set (ZMod 2 × D)} {a b : D}
    (h : KeepsWeb A (classSwap a) (classSwap b)) :
    IsHalfPeriod A 0 (b - a) ∧ IsHalfPeriod A 1 (a + b) := by
  constructor
  · intro x
    have := h ((0 : ZMod 2), 0) ((0 : ZMod 2), x)
    have e1 : classSwap b ((0 : ZMod 2), x) - classSwap a ((0 : ZMod 2), 0) = (0, x + (b - a)) := by
      ext <;> simp [classSwap]; abel
    rw [e1] at this
    simpa using this
  · intro x
    have := h ((1 : ZMod 2), -x) ((0 : ZMod 2), 0)
    have e0 : ((0 : ZMod 2), (0 : D)) - ((1 : ZMod 2), -x) = (1, x) := by ext <;> simp
    have e1 : classSwap b ((0 : ZMod 2), 0) - classSwap a ((1 : ZMod 2), -x) = (1, x + (a + b)) := by
      ext <;> simp [classSwap]; abel
    rw [e0, e1] at this
    exact this

/-- Periods of a half are closed under multiples. -/
theorem IsHalfPeriod.nsmul {A : Set (ZMod 2 × D)} {ε : ZMod 2} {p : D}
    (hp : IsHalfPeriod A ε p) (k : ℕ) : IsHalfPeriod A ε (k • p) := by
  induction k with
  | zero => intro x; simp
  | succ k ih => intro x; rw [succ_nsmul, ← add_assoc, ih x, hp (x + k • p)]

/-- Periods of a half are closed under negation. -/
theorem IsHalfPeriod.neg {A : Set (ZMod 2 × D)} {ε : ZMod 2} {p : D}
    (hp : IsHalfPeriod A ε p) : IsHalfPeriod A ε (-p) := by
  intro x; rw [hp (x + -p), neg_add_cancel_right]

/-- **Lemma 2 (the odd part decides), the web part.** In a group where halving is possible
(`h2`, for instance `ZMod m` with `m` odd: `s = (m + 1) / 2`), if the swaps by `a` on the notes
and `b` on the blocks keep the web, then so do the class shifts `g`: `0` and `a` on the two note
classes, `β` and `β + b` on the two block classes, `β` the half of `a - b`. -/
theorem keepsWeb_lemma2 {A : Set (ZMod 2 × D)} {a b : D} {s : ℕ}
    (h2 : ∀ x : D, s • (x + x) = x) (h : KeepsWeb A (classSwap a) (classSwap b)) :
    KeepsWeb A (classShift fun e => if e = 0 then 0 else a)
      (classShift fun δ => if δ = 0 then s • (a - b) else s • (a - b) + b) := by
  obtain ⟨h0, h1⟩ := periods_of_keepsWeb_classSwap h
  set β := s • (a - b)
  have hβ : β + β = a - b := by
    simp only [β, ← nsmul_add]; exact h2 (a - b)
  -- `β` is a period of `A_0`, `β + b` one of `A_1`
  have p0 : IsHalfPeriod A 0 β := by
    have := (h0.neg).nsmul s; rwa [neg_sub] at this
  have p1 : IsHalfPeriod A 1 (β + b) := by
    have e : β + b = s • (a + b) := by
      rw [← h2 (β + b)]; congr 1; rw [show β + b + (β + b) = (β + β) + b + b by abel, hβ]; abel
    rw [e]; exact h1.nsmul s
  have ha : a = β + β + b := by rw [hβ]; abel
  apply keepsWeb_classShift
  intro e δ
  rcases zmod2_cases e with rfl | rfl <;> rcases zmod2_cases δ with rfl | rfl
  · simpa using p0
  · simpa using p1
  · convert p1.neg using 2
    · decide
    · simp only [ite_true, one_ne_zero, ite_false]; rw [ha]; abel
  · convert p0.neg using 2
    · decide
    · simp only [one_ne_zero, ite_false]; rw [ha]; abel

/-- **Lemma 2, the conjugation.** The class shifts of `keepsWeb_lemma2` conjugate adding `(1, 0)`
(adding `m`, on notes) to the swap by `a`. -/
theorem classShift_conj_add (a : D) (y : ZMod 2 × D) :
    classShift (fun e => if e = 0 then 0 else a) (y + (1, 0)) =
      classSwap a (classShift (fun e => if e = 0 then 0 else a) y) := by
  obtain ⟨e, y⟩ := y
  rcases zmod2_cases e with rfl | rfl
  · simp [classShift, classSwap]
  · have : (1 : ZMod 2) + 1 = 0 := by decide
    simp [classShift, classSwap, this]

/-! ### Lemma 3: the group step -/

open Pointwise in
/-- **Lemma 3, the group step** (P. Hall's conjugacy theorem, from PaperLib): in a finite solvable
group `X`, two subgroups of order `m`, with `m` prime to their index, are conjugate. In the draft,
`X = ⟨T, C'⟩` and the subgroups are the odd parts `T_m` and `C'^2`. -/
theorem exists_conj_eq_of_coprime {X : Type*} [Group X] [Finite X] [Group.IsSolvable X]
    {m : ℕ} {D₁ D₂ : Subgroup X} (h₁ : Nat.card D₁ = m) (h₂ : Nat.card D₂ = m)
    (hc₁ : m.Coprime D₁.index) (hc₂ : m.Coprime D₂.index) :
    ∃ g : X, MulAut.conj g • D₁ = D₂ := by
  have hall : ∀ D : Subgroup X, Nat.card D = m → m.Coprime D.index →
      D.IsHallPiSubgroup {p | p ∣ m} := by
    intro D hD hc
    refine ⟨isPiGroup_iff_prime_dvd_card.mpr fun p _ hp => hD ▸ hp,
      D.index_ne_zero_of_finite, fun p hp hpm hpi => ?_⟩
    exact hp.not_dvd_one (by rw [← hc.gcd_eq_one]; exact Nat.dvd_gcd hpm hpi)
  exact (hall D₁ h₁ hc₁).exists_conj_eq (hall D₂ h₂ hc₂)

end OrbitCover.TwoQP
