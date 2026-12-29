module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import MusicConjectures.Paths.ManyTours

/-!
# One more exchange when there are several tours

`LayerStages.lean` makes the exchanges between layers one after the other. Here the steps up make
several tours at the start, one for each class of the multiples of `s`, and an exchange in any gap
is followed with the functions that do not change along the tours.

* `Strands.exists_orient`: the tours can always be given a direction.
* `State.merge_edge`: an exchange between two classes that no exchange has joined yet makes one
  tour of two.
* `State.inner_edge`: an exchange inside a class where nothing was exchanged leaves the tours as
  they are.
* `start_const`: before any exchange, a tour is a class.
-/

@[expose] public section

namespace Strands

/-- Two pairings of the same ends, neither of an end with itself: the closed ways that take them in
turn have a direction. -/
theorem exists_orient {E : Type*} {τ σ : E → E} (hτ : ∀ e, τ (τ e) = e) (hσ : ∀ e, σ (σ e) = e)
    (nτ : ∀ e, τ e ≠ e) (nσ : ∀ e, σ e ≠ e) :
    ∃ O : E → Bool, (∀ e, O (τ e) = !O e) ∧ ∀ e, O (σ e) = !O e := by
  classical
  let t : Equiv.Perm E := ⟨τ, τ, hτ, hτ⟩
  let u : Equiv.Perm E := ⟨σ, σ, hσ, hσ⟩
  have tt : t * t = 1 := Equiv.ext hτ
  have uu : u * u = 1 := Equiv.ext hσ
  have ti : t⁻¹ = t := inv_eq_of_mul_eq_one_left tt
  have ui : u⁻¹ = u := inv_eq_of_mul_eq_one_left uu
  let ρ := u * t
  have ct : SemiconjBy t ρ ρ⁻¹ := by
    change t * (u * t) = (u * t)⁻¹ * t
    rw [mul_inv_rev, ti, ui, mul_assoc]
  have cu : SemiconjBy u ρ ρ⁻¹ := by
    change u * (u * t) = (u * t)⁻¹ * u
    rw [mul_inv_rev, ti, ui, mul_assoc, uu, ← mul_assoc, uu, one_mul, mul_one]
  have pt : ∀ (n : ℤ) e, t ((ρ ^ n) e) = (ρ ^ (-n)) (t e) := fun n e => by
    have := congrArg (fun f : Equiv.Perm E => f e) (ct.zpow_right n).eq
    simpa [Equiv.Perm.mul_apply] using this
  have pu : ∀ (n : ℤ) e, u ((ρ ^ n) e) = (ρ ^ (-n)) (u e) := fun n e => by
    have := congrArg (fun f : Equiv.Perm E => f e) (cu.zpow_right n).eq
    simpa [Equiv.Perm.mul_apply] using this
  have ue : ∀ e, u e = ρ (t e) := fun e => by
    change σ e = σ (τ (τ e))
    rw [hτ]
  -- an end and its partner are on two different ways round
  have apart : ∀ e, ¬ ρ.SameCycle e (t e) := by
    rintro e ⟨n, hn⟩
    rcases Int.even_or_odd' n with ⟨j, rfl | rfl⟩
    · refine nτ ((ρ ^ j) e) ?_
      change t _ = _
      rw [pt, ← hn, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2
      ring
    · refine nσ ((ρ ^ (j + 1)) e) ?_
      change u _ = _
      rw [pu, ue, ← hn, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add_one, ← zpow_add]
      congr 2
      ring
  let Ω := Quotient (Equiv.Perm.SameCycle.setoid ρ)
  let _ : LinearOrder Ω := linearOrderOfSTO WellOrderingRel
  let c : E → Ω := fun e => Quotient.mk _ e
  have ne : ∀ e, c e ≠ c (t e) := fun e h => apart e (Quotient.exact h)
  have go : ∀ e, c (ρ e) = c e := fun e =>
    Quotient.sound (show ρ.SameCycle (ρ e) e from ⟨-1, by simp⟩)
  have flip : ∀ x y : Ω, x ≠ y → decide (y < x) = !decide (x < y) := fun x y h => by
    rcases lt_or_gt_of_ne h with k | k <;> simp [k, k.le]
  refine ⟨fun e => decide (c e < c (t e)), fun e => ?_, fun e => ?_⟩
  · change decide (c (t e) < c (t (t e))) = _
    rw [show t (t e) = e from hτ e, flip _ _ (ne e)]
  · change decide (c (u e) < c (t (u e))) = _
    have h1 : c (u e) = c (t e) := by rw [ue, go]
    have h2 : c (t (u e)) = c e := by
      rw [← go (t (u e))]
      congr 1
      change σ (τ (τ (σ e))) = e
      rw [hτ, hσ]
    rw [h1, h2, flip _ _ (ne e)]

variable {A : Type*} {π : Equiv.Perm A} {σ : A × Bool → A × Bool}

/-- The tours have a direction. -/
theorem Joining.exists_orient (h : Joining σ) : ∃ O, Orient π σ O :=
  Strands.exists_orient (tie_tie π) h.inv (fun e k => by
    have := congrArg Prod.snd k
    rcases e with ⟨a, _ | _⟩ <;> simp [tie] at this) h.ne

end Strands

namespace LayerStages

open SimpleGraph Strands Layers

universe u

variable {T : Type u} [AddCommGroup T] {m : ℕ} {s : T} {ι : Type*} {C : ι → SimpleGraph T}
  {B : Finset T} {e : ι → ℕ → Option (T × T)}
  {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool}

/-- What depends on the class only, and is the same at both ends of each edge exchanged, does not
change along the tours. -/
theorem State.inv_of (S : State C m B e σ) {f : T → Bool} (hf : ∀ t, f (t + s) = f t)
    (he : ∀ r g p q, e r g = some (p, q) → f p = f q) : Inv (up m s) σ fun a => f a.1.2 := by
  refine ⟨inv_of_up (P := fun a : (Fin (m + 1) × T) × Bool => f a.1.2) fun a => ?_,
    fun ⟨a, β⟩ => ?_⟩
  · obtain ⟨g, hg, t, rfl⟩ := exists_pt a
    rcases Nat.lt_or_ge g m with h | h
    · rw [up_pt h]; rfl
    · obtain rfl : g = m := by omega
      rw [up_last]; exact hf t
  · obtain ⟨g, hg, t, rfl⟩ := exists_pt a
    rcases S.or hg t with h | ⟨r, p, q, h, ⟨rfl, k⟩ | ⟨rfl, k⟩⟩
    · rw [h]
    · rw [k]; exact (he r g _ _ h).symm
    · rw [k]; exact he r g _ _ h

section edge

variable [Finite T] [DecidableEq T] (S : State C m B e σ) {r : ι} {g : ℕ} {p q : T}
  (h0 : e r g = none)
  (ha : ∀ r', r' ≠ r → ∀ p' q', e r' g = some (p', q') → p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q')
include S h0 ha

/-- **Two tours become one**: `f` tells the classes of `p` and `q` apart, and no edge exchanged so
far. -/
theorem State.merge_edge (hg : g ≤ m) {f : T → Bool} (hf : ∀ t, f (t + s) = f t)
    (he : ∀ r g p q, e r g = some (p, q) → f p = f q) (hpq : f p ≠ f q)
    {P : (Fin (m + 1) × T) × Bool → Bool}
    (hP : Inv (up m s) (exch σ (pt m g p) (pt m g q)) P) :
    Inv (up m s) σ P ∧ P (pt m g p, false) = P (pt m g q, false) := by
  obtain ⟨w1, w2⟩ := S.whole_pair_of h0 ha hg
  obtain ⟨O, hO⟩ := S.joining.exists_orient (π := up m s)
  exact ⟨Inv.of_merge S.joining hO w1 w2 (S.inv_of hf he) hpq hP,
    by rw [← hP.2 (pt m g p, false), exch_left]⟩

/-- **An exchange that changes nothing**: both ends are in a class where no edge has an end yet. -/
theorem State.inner_edge (hg : g ≤ m) (ne : p ≠ q) (cls : ∃ k : ℕ, q = p + k • s)
    (alone : ∀ r' g' p' q', e r' g' = some (p', q') → ∀ k : ℕ, p + k • s ≠ p' ∧ p + k • s ≠ q')
    {P : (Fin (m + 1) × T) × Bool → Bool}
    (hP : Inv (up m s) (exch σ (pt m g p) (pt m g q)) P) : Inv (up m s) σ P := by
  obtain ⟨w1, w2⟩ := S.whole_pair_of h0 ha hg
  obtain ⟨O, hO⟩ := S.joining.exists_orient (π := up m s)
  have rise : ∀ i ≤ m, ∀ k : ℕ, O (up m s (pt m i (p + k • s)), false) =
      O (pt m i (p + k • s), false) := fun i hi k => by
    have w := S.whole hi (t := p + k • s) (fun r' p' q' h => alone r' i p' q' h k)
    have h1 := hO.1 (pt m i (p + k • s), true)
    have h2 := hO.2 (pt m i (p + k • s), false)
    rw [w] at h2
    simp only [tie, reduceIte] at h1
    rw [h1]
    simpa using h2
  have level : ∀ i ≤ m, ∀ k : ℕ, O (pt m i (p + k • s), false) = O (pt m 0 (p + k • s), false) := by
    intro i
    induction i with
    | zero => exact fun _ _ => rfl
    | succ i ih => exact fun hi k => by rw [← ih (by omega), ← rise i (by omega), up_pt (by omega)]
  have round : ∀ k : ℕ, O (pt m 0 (p + k • s), false) = O (pt m 0 p, false) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih, ← level m le_rfl k, ← rise m le_rfl, up_last, succ_nsmul, add_assoc]
  obtain ⟨k, rfl⟩ := cls
  refine Inv.of_same S.joining hO w1 w2 (fun h => ne ((pt_inj hg hg).1 h).2) ?_ hP
  have := level g hg 0
  rw [zero_nsmul, add_zero] at this
  rw [this, level g hg k, round k]

end edge

/-- Before any exchange, a tour is a class. -/
theorem start_const {P : (Fin (m + 1) × T) × Bool → Bool}
    (hP : Inv (up m s) (fun a => (a.1, !a.2)) P) :
    (∀ g ≤ m, ∀ t β, P (pt m g t, β) = P (pt m 0 t, false)) ∧
      ∀ t, ∀ k : ℕ, P (pt m 0 (t + k • s), false) = P (pt m 0 t, false) := by
  have side : ∀ a β, P (a, β) = P (a, false) := fun a β => by
    cases β
    exacts [rfl, hP.2 (a, false)]
  have rise : ∀ a, P (up m s a, false) = P (a, false) := fun a => by
    rw [← side a true, ← hP.1 (a, true)]; rfl
  have level : ∀ g ≤ m, ∀ t, P (pt m g t, false) = P (pt m 0 t, false) := by
    intro g
    induction g with
    | zero => exact fun _ _ => rfl
    | succ g ih => exact fun hg t => by rw [← ih (by omega), ← rise (pt m g t), up_pt (by omega)]
  refine ⟨fun g hg t β => (side _ β).trans (level g hg t), fun t k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih, ← level m le_rfl (t + k • s), ← rise (pt m m _), up_last, succ_nsmul, add_assoc]

end LayerStages
