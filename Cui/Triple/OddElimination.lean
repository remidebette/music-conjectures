module

public import Cui.Triple.Inactive
public import Cui.Triple.ShiftTransfer
public import Cui.Triple.ProjectCommon
public import Cui.Triple.ReductionGoal

/-! Elimination of a coprime odd axis for a family with fixed spectrum.
The corresponding assertion for projecting away 2 is deliberately absent. -/

@[expose] public section

namespace TriplePriority
open Finset ZMod
variable {N M p d m : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem odd_quotient_zero (hp : p.Prime) (ho : 2 < p) (hN : N = p^d*M)
    (hM : ¬ p ∣ M) (hm : ¬ p ∣ A.card) (hs : SpectralPair A B)
    (u : ZMod N) (hu : u ∈ B) (v : ZMod N) (hv : v ∈ B) (hne : u ≠ v) :
    mask A ((↑(p^d) : ZMod N) * (u-v)) = 0 := by
  obtain ⟨t,ht,hd,hz⟩ := spectral_vanishing_partition hs hp ho hN hM hm hu hv hne
  exact quotient_mask_of_prefix hp hN hM A (u-v) t ht hd hz

/-- Projection is injective on both sides and preserves the complex pair. -/
theorem odd_projection [NeZero M] (hp : p.Prime) (ho : 2 < p) (hN : N = p^d*M)
    (hM : ¬ p ∣ M) (hm : ¬ p ∣ A.card) (hs : SpectralPair A B) :
    let π := ZMod.castHom (show M ∣ N by rw [hN]; exact dvd_mul_left _ _) (ZMod M)
    Set.InjOn π (A : Set (ZMod N)) ∧ Set.InjOn π (B : Set (ZMod N)) ∧
      SpectralPair (A.image π) (B.image π) :=
  ⟨spectral_inj hp hN hm hs, spectral_inj hp hN (by rwa [← hs.1]) hs.symm,
    spectralPair_of_quotient_mask hp hN hm hs (odd_quotient_zero hp ho hN hM hm hs)⟩

/-- The same lifted complement works simultaneously for every partner. -/
theorem common_remove_odd [NeZero M] (hp : p.Prime) (ho : 2 < p) (hN : N = p^d*M)
    (hM : ¬ p ∣ M) (hm : ¬ p ∣ m) (hc : CommonAt M m) : CommonAt N m := by
  apply common_of_quotient_mask hp hN hm _ hc
  intro A B hB hs
  exact odd_quotient_zero hp ho hN hM (by rwa [hs.1,hB]) hs

/-- Odd-axis removal, iteration and subgroup restriction give an exact
equivalence, including moduli missing one or more of the three primes. -/
theorem triple_iff_core : TripleGoal ↔ TripleCoreGoal := by
  constructor
  · intro h p q r hp hq hr hpq hqr c a b n _ _ _ _ N _ _
    exact h p q r hp hq hr hpq hqr N
  · apply triple_of_remove_and_core
    intro N M l d m _ _ hl ho he hM hm hc
    exact common_remove_odd hl ho he hM hm hc

theorem triple_iff_even_and_odd :
    TripleGoal ↔
      (∀ q r : ℕ, q.Prime → r.Prime → 2 < q → q < r →
        ∀ a b n : ℕ, 0 < a → 0 < b → 0 < n →
        ∀ (N : ℕ) [NeZero N], N = 2^a * q^b * r^n → CommonAt N (2*q*r)) ∧ OddPowerGoal := by
  constructor
  · intro h
    constructor
    · intro q r hq hr h2 hqr a b n _ _ _ N _ _
      exact h 2 q r Nat.prime_two hq hr h2 hqr N
    · intro p q r hp hq hr _ hpq hqr c a b n _ _ _ N _ _
      exact h p q r hp hq hr hpq hqr N
  · rintro ⟨heven,hodd⟩
    apply triple_iff_core.mpr
    intro p q r hp hq hr hpq hqr c a b n hc ha hb hn N inst hN
    rcases hp.eq_two_or_odd with h | h
    · subst p
      rw [hc rfl,pow_zero,one_mul] at hN
      exact heven q r hq hr hpq hqr a b n ha hb hn N hN
    · have h2 : 2 < p := by
        have := hp.two_le
        omega
      exact hodd p q r hp hq hr h2 hpq hqr c a b n ha hb hn N hN

end TriplePriority
