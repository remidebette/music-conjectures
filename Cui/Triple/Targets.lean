module

public import Cui.Triple.Tiling
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Statements of the finite theorems proved in Triple.Theorem. -/

@[expose] public section

namespace TriplePriority

variable {N : ℕ} [NeZero N]

/-- The columns indexed by B on A are orthogonal. Their squared norms are |A|,
since stdAddChar sends j to exp(2π i j/N). Equal cardinalities are imposed here. -/
def SpectralPair (A B : Finset (ZMod N)) : Prop :=
  A.card = B.card ∧
    ∀ u ∈ B, ∀ v ∈ B, u ≠ v → (∑ x ∈ A, ZMod.stdAddChar (x * (u - v))) = (0 : ℂ)

/-- The witness may depend on B and N, but must work for all partners A. -/
def CommonAt (N : ℕ) [NeZero N] (m : ℕ) : Prop :=
  ∀ B : Finset (ZMod N), B.card = m →
    ∃ T : Set (ZMod N), ∀ A : Finset (ZMod N),
      A.card = m → SpectralPair A B → Tiles (A : Set (ZMod N)) T

/-- Finite cyclic common-complement theorem, proved by TriplePriority.triple.
No divisibility hypothesis m ∣ N is included. -/
def TripleGoal : Prop :=
  ∀ (p q r : ℕ), p.Prime → q.Prime → r.Prime → p < q → q < r →
    ∀ (N : ℕ) [NeZero N], CommonAt N (p * q * r)

/-- Restricted odd triple, with c allowed to be zero and a,b,n positive.
Proved by TriplePriority.odd_power. -/
def OddPowerGoal : Prop :=
  ∀ (p q r : ℕ), p.Prime → q.Prime → r.Prime → 2 < p → p < q → q < r →
    ∀ (c a b n : ℕ), 0 < a → 0 < b → 0 < n →
      ∀ (N : ℕ) [NeZero N], N = 2^c * p^a * q^b * r^n → CommonAt N (p * q * r)

/-- It suffices to find one projected complement per spectrum. Neither
the injectivity nor the projected tilings follow by definition. -/
theorem common_of_projected {H : Type*} [AddGroup H] (m : ℕ) (π : ZMod N →+ H)
    (hi : ∀ B : Finset (ZMod N), B.card = m → ∀ A : Finset (ZMod N),
      A.card = m → SpectralPair A B → Set.InjOn π (A : Set (ZMod N)))
    (ht : ∀ B : Finset (ZMod N), B.card = m →
      ∃ T : Set H, ∀ A : Finset (ZMod N),
        A.card = m → SpectralPair A B → Tiles (π '' (A : Set (ZMod N))) T) :
    CommonAt N m := by
  intro B hB
  obtain ⟨T, hT⟩ := ht B hB
  exact ⟨π ⁻¹' T, fun A hA hs ↦ lift_tiles π A T (hi B hB A hA hs) (hT A hA hs)⟩

end TriplePriority
