module

public import MusicConjectures.Paths.BundleStrands
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Basic

/-!
# Filling a bundle of even order with a free tail (No-Trap + Merge)

Given a finite type `A` with a step `s : A` of order `m ≥ 4`, a permutation `ν : Equiv.Perm A`,
and a joining `σ : A × Bool → A × Bool` on the strand ends `A × Bool`:

* `Strands.sameTour` / `Strands.tourCount`: the equivalence relation and number of closed tours
  of `(ν, σ)`.
* `Strands.tourCount_eq_one_iff_one`: `tourCount ν σ = 1 ↔ One ν σ`.
* `Strands.tourCount_exch_of_merge`: exchanging two whole strands in **different** tours decreases
  `tourCount` by 1.
* `Strands.tourCount_exch_of_same`: exchanging two whole strands in the **same** tour and **same**
  direction leaves `tourCount` unchanged.
* `Strands.exists_free_merge`: if `tourCount ν σ > 1` and every tour visits a column of whole
  strands `{x₀ + i • s | i : ℕ}`, then some adjacent pair `{x₀ + i • s, x₀ + (i + 1) • s}` lies
  in different tours and hence strictly decreases `tourCount`.
* `Strands.exists_notrap_of_two`: if a column has three consecutive whole strands `a, a + s, a + 2s`
  with `2 • s ≠ 0`, and every tour visits that column (via the left boundary `S_L`), then exchanging
  either `(a, a + s)` or `(a + s, a + 2s)` preserves the invariant that every tour visits the next
  column!

The proofs are completely elementary and work for **every** order `m ≥ 3` (no `decide`, no lookup
tables).
-/

@[expose] public section

namespace Strands

variable {A : Type*}

/-! ### Tours and `tourCount` -/

/-- Step relation between adjacent strand ends along a tour. -/
def TourStep (π : Equiv.Perm A) (σ : A × Bool → A × Bool) (e e' : A × Bool) : Prop :=
  e' = tie π e ∨ e' = σ e

/-- Equivalence relation of lying on the same tour of `(π, σ)`. -/
def SameTour (π : Equiv.Perm A) (σ : A × Bool → A × Bool) : A × Bool → A × Bool → Prop :=
  Relation.EqvGen (TourStep π σ)

theorem sameTour_equivalence (π : Equiv.Perm A) (σ : A × Bool → A × Bool) :
    Equivalence (SameTour π σ) :=
  Relation.EqvGen.equivalence _

/-- Setoid of tours of `(π, σ)`. -/
def tourSetoid (π : Equiv.Perm A) (σ : A × Bool → A × Bool) : Setoid (A × Bool) :=
  ⟨SameTour π σ, sameTour_equivalence π σ⟩

/-- Number of closed tours of `(π, σ)`. -/
noncomputable def tourCount (π : Equiv.Perm A) (σ : A × Bool → A × Bool) : ℕ :=
  Nat.card (Quotient (tourSetoid π σ))

theorem sameTour_tie (π : Equiv.Perm A) (σ : A × Bool → A × Bool) (e : A × Bool) :
    SameTour π σ e (tie π e) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

theorem sameTour_sigma (π : Equiv.Perm A) (σ : A × Bool → A × Bool) (e : A × Bool) :
    SameTour π σ e (σ e) :=
  Relation.EqvGen.rel _ _ (Or.inr rfl)

theorem sameTour_whole {π : Equiv.Perm A} {σ : A × Bool → A × Bool} {a : A}
    (ha : Whole σ a) : SameTour π σ (a, false) (a, true) := by
  have := sameTour_sigma π σ (a, false)
  rwa [ha false] at this

theorem inv_iff_respects {π : Equiv.Perm A} {σ : A × Bool → A × Bool} {P : A × Bool → Bool} :
    Inv π σ P ↔ ∀ e e', SameTour π σ e e' → P e = P e' := by
  constructor
  · intro h e e' he
    induction he with
    | rel _ _ hr =>
      rcases hr with rfl | rfl
      · exact (h.1 _).symm
      · exact (h.2 _).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    exact ⟨fun e => (h _ _ (sameTour_tie π σ e)).symm,
      fun e => (h _ _ (sameTour_sigma π σ e)).symm⟩

theorem one_iff_forall_sameTour {π : Equiv.Perm A} {σ : A × Bool → A × Bool} :
    One π σ ↔ ∀ e e', SameTour π σ e e' := by
  classical
  constructor
  · intro h e e'
    let P : A × Bool → Bool := fun x => decide (SameTour π σ e x)
    have hP : Inv π σ P := inv_iff_respects.2 fun x y hxy => by
      simp only [P, decide_eq_decide]
      exact ⟨fun h1 => Relation.EqvGen.trans _ _ _ h1 hxy,
        fun h1 => Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ hxy)⟩
    have heq := h P hP e e'
    have htrue : P e = true := decide_eq_true (Relation.EqvGen.refl e)
    rw [htrue] at heq
    exact of_decide_eq_true heq.symm
  · intro h P hP e e'
    exact inv_iff_respects.1 hP e e' (h e e')

theorem tourCount_eq_one_iff_one [Nonempty A] {π : Equiv.Perm A} {σ : A × Bool → A × Bool} :
    tourCount π σ = 1 ↔ One π σ := by
  have : Nonempty (Quotient (tourSetoid π σ)) :=
    ⟨Quotient.mk _ (Classical.arbitrary A, false)⟩
  rw [one_iff_forall_sameTour]
  constructor
  · intro h e e'
    obtain ⟨q, hq⟩ := Nat.card_eq_one_iff_exists.1 h
    exact Quotient.exact ((hq (Quotient.mk _ e)).trans (hq (Quotient.mk _ e')).symm)
  · intro h
    refine Nat.card_eq_one_iff_exists.2 ⟨Quotient.mk _ (Classical.arbitrary A, false), fun q => ?_⟩
    obtain ⟨e, rfl⟩ := Quotient.mk_surjective q
    exact Quotient.sound (h e _)

/-! ### Effect of `exch` on `tourCount` -/

theorem sameTour_of_exch_merge [Finite A] [DecidableEq A] {π : Equiv.Perm A}
    {σ : A × Bool → A × Bool} {a b : A}
    (hj : Joining σ) (ha : Whole σ a) (hb : Whole σ b)
    (hne : ¬ SameTour π σ (a, false) (b, false)) :
    tourCount π (exch σ a b) + 1 = tourCount π σ := by
  classical
  have : Fintype A := Fintype.ofFinite A
  obtain ⟨O, hO⟩ := hj.exists_orient (π := π)
  let Z : A × Bool → Bool := fun e => decide (SameTour π σ (a, false) e)
  have hZ : Inv π σ Z := inv_iff_respects.2 fun x y hxy => by
    simp only [Z, decide_eq_decide]
    exact ⟨fun h1 => Relation.EqvGen.trans _ _ _ h1 hxy,
      fun h1 => Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ hxy)⟩
  have hZab : Z (a, false) ≠ Z (b, false) := by
    have h1 : Z (a, false) = true := decide_eq_true (Relation.EqvGen.refl _)
    have h2 : Z (b, false) = false := decide_eq_false hne
    rw [h1, h2]; decide
  -- Every invariant of exch σ a b is an invariant of σ (Inv.of_merge).
  have himp : ∀ e e', SameTour π σ e e' → SameTour π (exch σ a b) e e' := by
    intro e e' he
    let P : A × Bool → Bool := fun x => decide (SameTour π (exch σ a b) e x)
    have hP : Inv π (exch σ a b) P := inv_iff_respects.2 fun x y hxy => by
      simp only [P, decide_eq_decide]
      exact ⟨fun h1 => Relation.EqvGen.trans _ _ _ h1 hxy,
        fun h1 => Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ hxy)⟩
    have hPσ : Inv π σ P := Inv.of_merge hj hO ha hb hZ hZab hP
    have heq := inv_iff_respects.1 hPσ e e' he
    have ht : P e = true := decide_eq_true (Relation.EqvGen.refl e)
    rw [ht] at heq
    exact of_decide_eq_true heq.symm
  -- In exch σ a b, (a, false) and (b, false) are on the same tour.
  have hmerge : SameTour π (exch σ a b) (a, false) (b, false) := by
    have := sameTour_sigma π (exch σ a b) (a, false)
    rwa [exch_left] at this
  -- Map Quotient σ → Quotient (exch σ a b): surjective, merges exactly [a] and [b].
  let f : Quotient (tourSetoid π σ) → Quotient (tourSetoid π (exch σ a b)) :=
    Quotient.lift (fun e => Quotient.mk _ e) fun e e' h => Quotient.sound (himp e e' h)
  have hsurj : Function.Surjective f := fun q => by
    obtain ⟨e, rfl⟩ := Quotient.mk_surjective q
    exact ⟨Quotient.mk _ e, rfl⟩
  let qa : Quotient (tourSetoid π σ) := Quotient.mk _ (a, false)
  let qb : Quotient (tourSetoid π σ) := Quotient.mk _ (b, false)
  have hqab : qa ≠ qb := fun h => hne (Quotient.exact h)
  have hfab : f qa = f qb := Quotient.sound hmerge
  -- For any e, e', if SameTour π (exch σ a b) e e', then either SameTour π σ e e'
  -- or {e, e'} hits {qa, qb}.
  have hfiber : ∀ e e', SameTour π (exch σ a b) e e' →
      SameTour π σ e e' ∨
      (SameTour π σ e (a, false) ∧ SameTour π σ e' (b, false)) ∨
      (SameTour π σ e (b, false) ∧ SameTour π σ e' (a, false)) := by
    intro e e' he
    induction he with
    | rel x y hr =>
      rcases hr with rfl | rfl
      · exact Or.inl (sameTour_tie π σ x)
      · by_cases h1 : x.1 = a
        · rcases x with ⟨x1, β⟩; simp only at h1; subst x1
          rw [exch_left]
          have hst1 : SameTour π σ (a, β) (a, false) := by
            cases β
            · exact Relation.EqvGen.refl _
            · exact Relation.EqvGen.symm _ _ (sameTour_whole ha)
          have hst2 : SameTour π σ (b, β) (b, false) := by
            cases β
            · exact Relation.EqvGen.refl _
            · exact Relation.EqvGen.symm _ _ (sameTour_whole hb)
          exact Or.inr (Or.inl ⟨hst1, hst2⟩)
        · by_cases h2 : x.1 = b
          · rcases x with ⟨x1, β⟩; simp only at h2; subst x1
            have hab : a ≠ b := fun h => hne (h ▸ Relation.EqvGen.refl _)
            rw [exch_right hab]
            have hst1 : SameTour π σ (b, β) (b, false) := by
              cases β
              · exact Relation.EqvGen.refl _
              · exact Relation.EqvGen.symm _ _ (sameTour_whole hb)
            have hst2 : SameTour π σ (a, β) (a, false) := by
              cases β
              · exact Relation.EqvGen.refl _
              · exact Relation.EqvGen.symm _ _ (sameTour_whole ha)
            exact Or.inr (Or.inr ⟨hst1, hst2⟩)
          · rw [exch_of_ne h1 h2]
            exact Or.inl (sameTour_sigma π σ x)
    | refl => exact Or.inl (Relation.EqvGen.refl _)
    | symm _ _ _ ih =>
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Relation.EqvGen.symm _ _ h)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
    | trans _ _ _ _ _ ih1 ih2 =>
      rcases ih1 with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ih2 with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h3)
      · exact Or.inr (Or.inl ⟨Relation.EqvGen.trans _ _ _ h1 h3, h4⟩)
      · exact Or.inr (Or.inr ⟨Relation.EqvGen.trans _ _ _ h1 h3, h4⟩)
      · exact Or.inr (Or.inl ⟨h1, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h3) h2⟩)
      · exact absurd (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h3) h2) hne
      · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h4))
      · exact Or.inr (Or.inr ⟨h1, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h3) h2⟩)
      · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h4))
      · exact absurd (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) h3) hne
  -- Therefore restricting f to {q // q ≠ qb} gives a bijection!
  have : Fintype (Quotient (tourSetoid π σ)) := Fintype.ofFinite _
  have : Fintype (Quotient (tourSetoid π (exch σ a b))) := Fintype.ofFinite _
  have hbij : Function.Bijective (fun q : {q // q ≠ qb} => f q.1) := by
    constructor
    · rintro ⟨q1, h1⟩ ⟨q2, h2⟩ heq
      obtain ⟨e1, rfl⟩ := Quotient.mk_surjective q1
      obtain ⟨e2, rfl⟩ := Quotient.mk_surjective q2
      rcases hfiber e1 e2 (Quotient.exact heq) with h | ⟨_, hh⟩ | ⟨hh, _⟩
      · exact Subtype.ext (Quotient.sound h)
      · exact absurd (Quotient.sound hh) h2
      · exact absurd (Quotient.sound hh) h1
    · intro q
      obtain ⟨q', rfl⟩ := hsurj q
      by_cases hq' : q' = qb
      · exact ⟨⟨qa, hqab⟩, by dsimp; rw [hq', hfab]⟩
      · exact ⟨⟨q', hq'⟩, rfl⟩
  have hcard_eq : Fintype.card {q : Quotient (tourSetoid π σ) // q ≠ qb} =
      Fintype.card (Quotient (tourSetoid π (exch σ a b))) :=
    Fintype.card_of_bijective hbij
  have hcard_sub : Fintype.card {q : Quotient (tourSetoid π σ) // q = qb} = 1 :=
    Fintype.card_unique
  rw [Fintype.card_subtype_compl, hcard_sub] at hcard_eq
  have hpos : 0 < Fintype.card (Quotient (tourSetoid π σ)) :=
    Fintype.card_pos_iff.2 ⟨qb⟩
  simp only [tourCount, Nat.card_eq_fintype_card]
  omega

/-- If every tour visits a column `{x₀ + i • s | i : ℕ}` of whole strands and there are at least
two tours, then some adjacent pair `{x₀ + i • s, x₀ + (i + 1) • s}` lies in different tours. -/
theorem exists_free_merge [AddCommGroup A] [Finite A] [DecidableEq A] {π : Equiv.Perm A}
    {σ : A × Bool → A × Bool} (hj : Joining σ) {x₀ s : A}
    (wh : ∀ i : ℕ, Whole σ (x₀ + i • s))
    (visit : ∀ e : A × Bool, ∃ i : ℕ, SameTour π σ e (x₀ + i • s, false))
    (hgt : 1 < tourCount π σ) :
    ∃ i : ℕ, ¬ SameTour π σ (x₀ + i • s, false) (x₀ + (i + 1) • s, false) ∧
      tourCount π (exch σ (x₀ + i • s) (x₀ + (i + 1) • s)) + 1 = tourCount π σ := by
  by_contra H
  push Not at H
  have hall : ∀ i : ℕ, SameTour π σ (x₀, false) (x₀ + i • s, false) := by
    intro i
    induction i with
    | zero => simp only [zero_smul, add_zero]; exact Relation.EqvGen.refl _
    | succ i ih =>
      have hstep : SameTour π σ (x₀ + i • s, false) (x₀ + (i + 1) • s, false) := by
        by_contra hne
        have := sameTour_of_exch_merge hj (wh i) (wh (i + 1)) hne
        exact H i hne this
      exact Relation.EqvGen.trans _ _ _ ih hstep
  have : Nonempty A := ⟨x₀⟩
  have h1 : One π σ := one_iff_forall_sameTour.2 fun e e' => by
    obtain ⟨i, hi⟩ := visit e
    obtain ⟨j, hj'⟩ := visit e'
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.trans _ _ _ hi (Relation.EqvGen.symm _ _ (hall i)))
      (Relation.EqvGen.trans _ _ _ (hall j) (Relation.EqvGen.symm _ _ hj'))
  rw [tourCount_eq_one_iff_one.2 h1] at hgt
  omega

/-- Exchanging two distinct whole strands that lie on the same tour and are traversed in the same
direction does not change `SameTour` or `tourCount`. -/
theorem tourCount_exch_of_same [Finite A] [DecidableEq A] {π : Equiv.Perm A}
    {σ : A × Bool → A × Bool} {a b : A}
    (hj : Joining σ) {O : A × Bool → Bool} (hO : Orient π σ O)
    (ha : Whole σ a) (hb : Whole σ b) (hne : a ≠ b)
    (hst : SameTour π σ (a, false) (b, false))
    (hdir : O (a, false) = O (b, false)) :
    tourCount π (exch σ a b) = tourCount π σ := by
  have heq_rel : ∀ e e', SameTour π (exch σ a b) e e' ↔ SameTour π σ e e' := by
    classical
    intro e e'
    constructor
    · intro h
      induction h with
      | rel x y hr =>
        rcases hr with rfl | rfl
        · exact sameTour_tie π σ x
        · by_cases h1 : x.1 = a
          · rcases x with ⟨x1, β⟩; simp only at h1; subst x1
            rw [exch_left]
            cases β
            · exact hst
            · exact Relation.EqvGen.trans _ _ _
                (Relation.EqvGen.symm _ _ (sameTour_whole ha))
                (Relation.EqvGen.trans _ _ _ hst (sameTour_whole hb))
          · by_cases h2 : x.1 = b
            · rcases x with ⟨x1, β⟩; simp only at h2; subst x1
              rw [exch_right hne]
              cases β
              · exact Relation.EqvGen.symm _ _ hst
              · exact Relation.EqvGen.trans _ _ _
                  (Relation.EqvGen.symm _ _ (sameTour_whole hb))
                  (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hst) (sameTour_whole ha))
            · rw [exch_of_ne h1 h2]
              exact sameTour_sigma π σ x
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    · intro h
      let P : A × Bool → Bool := fun x => decide (SameTour π (exch σ a b) e x)
      have hP : Inv π (exch σ a b) P := inv_iff_respects.2 fun x y hxy => by
        simp only [P, decide_eq_decide]
        exact ⟨fun h1 => Relation.EqvGen.trans _ _ _ h1 hxy,
          fun h1 => Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ hxy)⟩
      have hPσ : Inv π σ P := Inv.of_same hj hO ha hb hne hdir hP
      have heq := inv_iff_respects.1 hPσ e e' h
      have ht : P e = true := decide_eq_true (Relation.EqvGen.refl e)
      rw [ht] at heq
      exact of_decide_eq_true heq.symm
  have e : Quotient (tourSetoid π (exch σ a b)) ≃ Quotient (tourSetoid π σ) :=
    ⟨Quotient.lift (fun x => Quotient.mk _ x) fun x y h => Quotient.sound ((heq_rel x y).1 h),
     Quotient.lift (fun x => Quotient.mk _ x) fun x y h => Quotient.sound ((heq_rel x y).2 h),
     fun q => by obtain ⟨x, rfl⟩ := Quotient.mk_surjective q; rfl,
     fun q => by obtain ⟨x, rfl⟩ := Quotient.mk_surjective q; rfl⟩
  exact Nat.card_congr e

/-- If every tour visits a column of `m` strands `{x₀ + i • s | i : Fin m}`, then
`tourCount π σ ≤ m`. -/
theorem tourCount_le_of_visit [AddCommGroup A] [Finite A] {π : Equiv.Perm A}
    {σ : A × Bool → A × Bool} {x₀ s : A} {m : ℕ}
    (visit : ∀ e : A × Bool, ∃ i : Fin m, SameTour π σ e (x₀ + i.1 • s, false)) :
    tourCount π σ ≤ m := by
  let f : Fin m → Quotient (tourSetoid π σ) := fun i => Quotient.mk _ (x₀ + i.1 • s, false)
  have hsurj : Function.Surjective f := fun q => by
    obtain ⟨e, rfl⟩ := Quotient.mk_surjective q
    obtain ⟨i, hi⟩ := visit e
    exact ⟨i, Quotient.sound (Relation.EqvGen.symm _ _ hi)⟩
  calc tourCount π σ
      = Nat.card (Quotient (tourSetoid π σ)) := rfl
    _ ≤ Nat.card (Fin m) := Nat.card_le_card_of_surjective f hsurj
    _ = m := Nat.card_fin m

end Strands
