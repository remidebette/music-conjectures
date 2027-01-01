module

public import Cui.A11.Finite

/-!
# Independent row formulation

The statement below mentions no project predicate. The size condition
is tested by divisibility, orthogonality compares two different ROWS,
and tiling is unique representation for each group element.
-/

@[expose] public section

namespace A11.Check

theorem rows (N m : ℕ) (hN : 0 < N) (hm : 0 < m)
    (few : ∃ p q : ℕ, ∀ r : ℕ, r.Prime → r ∣ m → r = p ∨ r = q)
    (B : Finset (ZMod N)) (hB : B.card = m) :
    ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N), A.card = m →
      (∀ x ∈ A, ∀ z ∈ A, x ≠ z →
        (∑ y ∈ B, Complex.exp
          (2 * Real.pi * Complex.I * (y.val : ℂ) * ((x.val : ℂ) - (z.val : ℂ)) / (N : ℂ))) = 0) →
      m ∣ N ∧ ∀ g : ZMod N, ∃! w : ZMod N × ZMod N,
        w.1 ∈ A ∧ w.2 ∈ T ∧ w.1 + w.2 = g := by
  classical
  let _ : NeZero N := ⟨hN.ne'⟩
  obtain ⟨p,q,hpq⟩ := few
  have thin : m.primeFactors.card ≤ 2 := by
    have sub : m.primeFactors ⊆ ({p,q} : Finset ℕ) := by
      intro r hr
      obtain ⟨pr,dr,_⟩ := Nat.mem_primeFactors.mp hr
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hpq r pr dr
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  obtain ⟨S,hS⟩ := A11.common N m hm thin B hB
  refine ⟨S.toFinset,?_⟩
  intro A hA hr
  have rev : TriplePriority.SpectralPair B A := by
    refine ⟨hB.trans hA.symm,?_⟩
    intro x hx z hz ne
    simp_rw [IndependentCheck.character_of_lifts]
    exact hr x hx z hz ne
  refine ⟨hB ▸ A11.divides rev.symm (by omega) (by rwa [hB]),?_⟩
  simpa only [TriplePriority.Tiles,Set.mem_toFinset,Finset.mem_coe] using hS A hA rev.symm

/-- A regression test with a repeated prime and unrestricted N. -/
theorem twelve (N : ℕ) (hN : 0 < N) : Literal N 12 := by
  apply A11.finite N 12 hN (by decide)
  have e : 12 = 2^2 * 3^1 := rfl
  rw [e,Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_prime_pow (by decide) Nat.prime_two,
    Nat.primeFactors_prime_pow (by decide) Nat.prime_three,Finset.singleton_union]
  exact Finset.card_le_two

end A11.Check
