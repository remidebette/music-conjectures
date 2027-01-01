module

public import Cui.Triple.GeneralModulus
public import Cui.Triple.DyadicMiddle

/-! Main results. All assumptions on the ambient order are displayed.
In particular there is no cardinality divisibility or mask assumption. -/

@[expose] public section

namespace TriplePriority

/-- Common complements for every triple with even cardinality, every
odd modulus, and every modulus missing the square of the smallest prime. -/
theorem triple_common {N p q r : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (h : p = 2 ∨ Odd N ∨ ¬ p^2 ∣ N) : CommonAt N (p*q*r) := by
  rcases h with he | ho | hn
  · exact triple_even_size_or_odd_modulus hp hq hr hpq hqr (.inl he)
  · exact triple_odd_modulus hp hq hr hpq hqr ho
  · exact triple_of_smallest_square_free dyadic_middle hp hq hr hpq hqr hn

/-- Expanded quantifier audit of the common-complement statement. -/
theorem triple_common_explicit {N p q r : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (h : p = 2 ∨ Odd N ∨ ¬ p^2 ∣ N)
    (B : Finset (ZMod N)) (hB : B.card = p*q*r) :
    ∃ T : Set (ZMod N), ∀ A : Finset (ZMod N), A.card = p*q*r →
      (∀ u ∈ B, ∀ v ∈ B, u ≠ v →
        ∑ x ∈ A, ZMod.stdAddChar (x * (u-v)) = (0 : ℂ)) →
      ∀ z : ZMod N, ∃! atpair : ZMod N × ZMod N,
        atpair.1 ∈ A ∧ atpair.2 ∈ T ∧ atpair.1 + atpair.2 = z := by
  obtain ⟨T,hT⟩ := triple_common hp hq hr hpq hqr h B hB
  exact ⟨T,fun A hA hs ↦ hT A hA ⟨hA.trans hB.symm,hs⟩⟩

/-- Reduction to an intermediate family, used by Triple.Verified. -/
theorem triple_residual : TripleGoal ↔ SmallestRepeatGoal :=
  triple_iff_smallest_repeat dyadic_middle

/-- A non-square-free even order with unrestricted spectral partners.
Here 255 = 3*5*17 and 1632000 = 2^8*3*5^3*17. -/
theorem common_255 : CommonAt 1632000 255 :=
  triple_common (p:=3) (q:=5) (r:=17) (by decide) (by decide) (by decide)
    (by decide) (by decide) (.inr (.inr (by decide)))

end TriplePriority
