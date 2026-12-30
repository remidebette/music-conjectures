module

public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.List.FinRange
public import Mathlib.Tactic.FinCases

/-!
# Two good pairs among four numbers

In a finite cyclic group, a step is told by its number of tours, up to a unit. The number of classes
of the subgroup that two steps generate is the greatest common divisor of their numbers of tours,
and a step is in this subgroup when this divisor divides its number.

`f 0`, `f 1`, `f 2`, `f 3` are four numbers without a common divisor, and no two are coprime. Then
they make two pairs in one of two ways:

* `Crossed a b c d`: no step is in the subgroup of the other pair;
* `Inside a b c d`: neither `a` nor `b` is in the subgroup of `c` and `d`, whose number of classes
  is odd, and `d` has no common divisor with that of `a` and `b`.

**`exists_shape`**: one of the two holds, for some order of the four numbers.
-/

@[expose] public section

namespace HostLayers

/-- No step is in the subgroup of the other pair. -/
def Crossed (a b c d : ℕ) : Prop :=
  ¬ c.gcd d ∣ a ∧ ¬ c.gcd d ∣ b ∧ ¬ a.gcd b ∣ c ∧ ¬ a.gcd b ∣ d

/-- Neither `a` nor `b` is in the subgroup of `c` and `d`, which has an odd number of classes, and
`d` goes through the classes of the subgroup of `a` and `b`. -/
def Inside (a b c d : ℕ) : Prop :=
  ¬ c.gcd d ∣ a ∧ ¬ c.gcd d ∣ b ∧ Odd (c.gcd d) ∧ (a.gcd b).gcd d = 1

/-- The step `c` is in the subgroup of `a` and `b`. -/
private theorem shape_aux {a b c d : ℕ} (all : ∀ p, p ∣ a → p ∣ b → p ∣ c → p ∣ d → p = 1)
    (ab : a.gcd b ≠ 1) (ad : a.gcd d ≠ 1) (bd : b.gcd d ≠ 1) (hc : a.gcd b ∣ c) :
    Crossed a d b c ∨ Crossed b d a c ∨ Inside a b c d ∨ Inside a d c b ∨ Inside b d c a ∨
      Inside b c a d ∨ Inside a c b d := by
  have xa := Nat.gcd_dvd_left a b
  have xb := Nat.gcd_dvd_right a b
  have ya := Nat.gcd_dvd_left a d
  have yd := Nat.gcd_dvd_right a d
  have zb := Nat.gcd_dvd_left b d
  have zd := Nat.gcd_dvd_right b d
  have two : ¬ (2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c ∧ 2 ∣ d) := fun ⟨h1, h2, h3, h4⟩ =>
    absurd (all 2 h1 h2 h3 h4) (by decide)
  -- three numbers have no common divisor
  have abd : ∀ p, p ∣ a → p ∣ b → p ∣ d → p = 1 := fun p h1 h2 h3 =>
    all p h1 h2 ((Nat.dvd_gcd h1 h2).trans hc) h3
  have k1 : ¬ b.gcd c ∣ d := fun h => ab (abd _ xa xb ((Nat.dvd_gcd xb hc).trans h))
  have k2 : ¬ a.gcd c ∣ d := fun h => ab (abd _ xa xb ((Nat.dvd_gcd xa hc).trans h))
  have k3 : ¬ a.gcd d ∣ b := fun h => ad (abd _ ya h yd)
  have k4 : ¬ b.gcd d ∣ a := fun h => bd (abd _ h zb zd)
  by_cases h1 : Crossed a d b c
  · exact Or.inl h1
  by_cases h2 : Crossed b d a c
  · exact Or.inr (Or.inl h2)
  right; right
  have h1 : b.gcd c ∣ a ∨ a.gcd d ∣ c := by
    unfold Crossed at h1
    tauto
  have h2 : a.gcd c ∣ b ∨ b.gcd d ∣ c := by
    unfold Crossed at h2
    tauto
  by_cases yc : a.gcd d ∣ c
  · by_cases zc : b.gcd d ∣ c
    · -- `c` is in all three subgroups
      have od : Odd (c.gcd d) ∨ Odd (c.gcd b) ∨ Odd (c.gcd a) := by
        by_contra h
        simp only [not_or, Nat.not_odd_iff_even, even_iff_two_dvd] at h
        obtain ⟨u1, u2, u3⟩ := h
        exact two ⟨u3.trans (Nat.gcd_dvd_right _ _), u2.trans (Nat.gcd_dvd_right _ _),
          u1.trans (Nat.gcd_dvd_left _ _), u1.trans (Nat.gcd_dvd_right _ _)⟩
      rcases od with od | od | od
      · refine Or.inl ⟨fun h => k4 ((Nat.dvd_gcd zc zd).trans h),
          fun h => k3 ((Nat.dvd_gcd yc yd).trans h), od, ?_⟩
        exact abd _ ((Nat.gcd_dvd_left _ _).trans xa) ((Nat.gcd_dvd_left _ _).trans xb)
          (Nat.gcd_dvd_right _ _)
      · refine Or.inr (Or.inl ⟨fun h => k4 ((Nat.dvd_gcd zc zb).trans h),
          fun h => k1 (by rwa [Nat.gcd_comm]), od, ?_⟩)
        exact abd _ ((Nat.gcd_dvd_left _ _).trans ya) (Nat.gcd_dvd_right _ _)
          ((Nat.gcd_dvd_left _ _).trans yd)
      · refine Or.inr (Or.inr (Or.inl ⟨fun h => k3 ((Nat.dvd_gcd yc ya).trans h),
          fun h => k2 (by rwa [Nat.gcd_comm]), od, ?_⟩))
        exact abd _ (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans zb)
          ((Nat.gcd_dvd_left _ _).trans zd)
    · exact absurd ((Nat.dvd_gcd ya yc).trans (h2.resolve_right zc)) k3
  · have h1 := h1.resolve_right yc
    by_cases zc : b.gcd d ∣ c
    · exact absurd ((Nat.dvd_gcd zb zc).trans h1) k4
    · have h2 := h2.resolve_right zc
      have od : Odd (a.gcd d) ∨ Odd (b.gcd d) := by
        by_contra h
        simp only [not_or, Nat.not_odd_iff_even, even_iff_two_dvd] at h
        exact absurd (abd 2 (h.1.trans ya) (h.2.trans zb) (h.1.trans yd)) (by decide)
      rcases od with od | od
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨k3, yc, od, ?_⟩)))
        exact abd _ ((Nat.gcd_dvd_left _ _).trans h1)
          ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨k4, zc, od, ?_⟩)))
        exact abd _ ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
          ((Nat.gcd_dvd_left _ _).trans h2) (Nat.gcd_dvd_right _ _)

/-- An order of four numbers. -/
theorem exists_perm {P : ℕ → ℕ → ℕ → ℕ → Prop} (f : Fin 4 → ℕ) (i j k l : Fin 4)
    (h : [i, j, k, l].Nodup) (hP : P (f i) (f j) (f k) (f l)) :
    ∃ σ : Fin 4 → Fin 4, Function.Injective σ ∧ P (f (σ 0)) (f (σ 1)) (f (σ 2)) (f (σ 3)) :=
  ⟨![i, j, k, l], List.nodup_ofFn.1 (by simpa using h), hP⟩

/-- **Two good pairs.** -/
theorem exists_shape (f : Fin 4 → ℕ) (all : ∀ p, (∀ i, p ∣ f i) → p = 1)
    (two : ∀ i j, i ≠ j → (f i).gcd (f j) ≠ 1) :
    ∃ σ : Fin 4 → Fin 4, Function.Injective σ ∧
      (Crossed (f (σ 0)) (f (σ 1)) (f (σ 2)) (f (σ 3)) ∨
        Inside (f (σ 0)) (f (σ 1)) (f (σ 2)) (f (σ 3))) := by
  -- one step is in the subgroup of two others
  have key : ∀ i j k l : Fin 4, [i, j, k, l].Nodup → (f i).gcd (f j) ∣ f k →
      ∃ σ : Fin 4 → Fin 4, Function.Injective σ ∧
      (Crossed (f (σ 0)) (f (σ 1)) (f (σ 2)) (f (σ 3)) ∨
        Inside (f (σ 0)) (f (σ 1)) (f (σ 2)) (f (σ 3))) := by
    intro i j k l nd h
    have ne : i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ ∀ t, t = i ∨ t = j ∨ t = k ∨ t = l := by
      revert nd; clear h; revert i j k l; decide
    obtain ⟨n1, n2, n3, cov⟩ := ne
    have := shape_aux (d := f l) (fun p h1 h2 h3 h4 => all p fun t => by
      rcases cov t with rfl | rfl | rfl | rfl <;> assumption) (two _ _ n1) (two _ _ n2)
      (two _ _ n3) h
    have perm : [i, l, j, k].Nodup ∧ [j, l, i, k].Nodup ∧ [i, l, k, j].Nodup ∧
        [j, l, k, i].Nodup ∧ [j, k, i, l].Nodup ∧ [i, k, j, l].Nodup := by
      revert nd; clear * -; revert i j k l; decide
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := perm
    let P : ℕ → ℕ → ℕ → ℕ → Prop := fun a b c d => Crossed a b c d ∨ Inside a b c d
    rcases this with h | h | h | h | h | h | h
    exacts [exists_perm (P := P) f _ _ _ _ p1 (Or.inl h),
      exists_perm (P := P) f _ _ _ _ p2 (Or.inl h), exists_perm (P := P) f _ _ _ _ nd (Or.inr h),
      exists_perm (P := P) f _ _ _ _ p3 (Or.inr h), exists_perm (P := P) f _ _ _ _ p4 (Or.inr h),
      exists_perm (P := P) f _ _ _ _ p5 (Or.inr h), exists_perm (P := P) f _ _ _ _ p6 (Or.inr h)]
  by_cases h : Crossed (f 0) (f 1) (f 2) (f 3)
  · exact ⟨id, Function.injective_id, Or.inl h⟩
  simp only [Crossed, not_and_or, not_not] at h
  rcases h with h | h | h | h
  exacts [key 2 3 0 1 (by decide) h, key 2 3 1 0 (by decide) h, key 0 1 2 3 (by decide) h,
    key 0 1 3 2 (by decide) h]

end HostLayers
