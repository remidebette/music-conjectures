module

public import Init

/-!
Two-axis path rigidity. Consecutive paths need not be realized by one tree.
For a fixed endpoint let cost i j count how many active horizontal digits
have been read, e.g. the loss of the horizontal prime valuation of the
prefix cardinality. A vertical stretch leaves that count unchanged.
-/

@[expose] public section

namespace A11.Envelope

/-- h 0 = 0, h (i+1) is the height at which digit i is queried for i < b,
and h (b+1) = a closes the last vertical stretch. -/
structure Path (b a : Nat) (cost mark : Nat → Nat → Nat) where
  h : Nat → Nat
  start : h 0 = 0
  finish : h (b+1) = a
  up : ∀ i, i ≤ b → h i ≤ h (i+1)
  vertical : ∀ i, i ≤ b → ∀ j, h i ≤ j → j ≤ h (i+1) → cost i j = cost i (h i)
  step : ∀ i, i < b →
    cost (i+1) (h (i+1)) = cost i (h i) + mark i (h (i+1))

variable {b a : Nat} {c f : Nat → Nat → Nat}
  (P Q : Path b a c f)

/-- Lower horizontal steps have weakly more possibilities. -/
def Decreasing (b a : Nat) (f : Nat → Nat → Nat) : Prop :=
  ∀ i, i < b → ∀ u v, u ≤ v → v ≤ a → f i v ≤ f i u

theorem height_le (i : Nat) (hi : i ≤ b+1) : P.h i ≤ a := by
  suffices ∀ k, i ≤ k → k ≤ b+1 → P.h i ≤ P.h k by
    exact Nat.le_trans (this (b+1) hi (Nat.le_refl _)) (Nat.le_of_eq P.finish)
  intro k hk h
  induction k with
  | zero => have : i = 0 := by omega
            subst i
            exact Nat.le_refl _
  | succ k ih =>
    by_cases e : i = k+1
    · rw [e]
      exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega) (by omega)) (P.up k (by omega))

/-- If P leads in the count, it must already be strictly below Q. A crossing
would equalize the counts, since both paths evaluate the same function. -/
theorem lead_below (anti : Decreasing b a f) (i : Nat) (hi : i ≤ b) :
    c i (Q.h i) < c i (P.h i) → P.h i < Q.h i := by
  induction i with
  | zero => rw [P.start, Q.start]; omega
  | succ i ih =>
    intro gap
    by_cases e : P.h (i+1) < Q.h (i+1)
    · exact e
    have hm := anti i hi _ _ (Nat.le_of_not_gt e) (height_le P _ (by omega))
    rw [P.step i hi, Q.step i hi] at gap
    have old : c i (Q.h i) < c i (P.h i) := by omega
    have lt := ih (by omega) old
    have eq := P.vertical i (by omega) (Q.h i) (by omega)
      (Nat.le_trans (Q.up i (by omega)) (by omega))
    omega

/-- A strict lead would persist to the common endpoint. -/
theorem no_lead (anti : Decreasing b a f) (i : Nat) (hi : i ≤ b) :
    c i (P.h i) ≤ c i (Q.h i) := by
  suffices ∀ k j, k + j = b → c j (P.h j) ≤ c j (Q.h j) by
    exact this (b-i) i (by omega)
  intro k
  induction k with
  | zero =>
    intro j hj
    have : j = b := by omega
    subst j
    have e (R : Path b a c f) := R.vertical b (by omega) a
      (height_le R b (by omega)) (Nat.le_of_eq R.finish.symm)
    rw [← e P, ← e Q]
    exact Nat.le_refl _
  | succ k ih =>
    intro j hj
    have h : j < b := by omega
    have next := ih (j+1) (by omega)
    rw [P.step j h, Q.step j h] at next
    by_cases e : c j (Q.h j) < c j (P.h j)
    · have lt := lead_below P Q anti j (by omega) e
      by_cases cross : Q.h j ≤ P.h (j+1)
      · have := P.vertical j (by omega) (Q.h j) (by omega) cross
        omega
      have hm := anti j h (P.h (j+1)) (Q.h (j+1))
        (Nat.le_trans (by omega) (Q.up j (by omega))) (height_le Q _ (by omega))
      omega
    · omega

/-- Comparing two paths requires no choice of an interpolating path. -/
theorem same_mark (anti : Decreasing b a f) (i : Nat) (hi : i < b) :
    f i (P.h (i+1)) = f i (Q.h (i+1)) := by
  have eq (j : Nat) (hj : j ≤ b) := Nat.le_antisymm
    (no_lead P Q anti j hj) (no_lead Q P anti j hj)
  have h := eq (i+1) hi
  rw [P.step i hi, Q.step i hi, eq i (by omega)] at h
  omega

end A11.Envelope
