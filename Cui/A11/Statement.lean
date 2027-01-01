module

public import Cui.A11.Reduction
public import Cui.Triple.Exponential
public import Cui.Triple.TileZero

/-! Equivalence with the finite, literal complex-exponential statement. -/

@[expose] public section

namespace A11
open Finset TriplePriority

/-- One finite witness for all partners. Divisibility occurs only inside
the implication for genuine spectral pairs, including N = 1. -/
def Explicit (N m : ℕ) : Prop :=
  ∀ B : Finset (ZMod N), B.card = m →
    ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N), A.card = m →
      (∀ u ∈ B, ∀ v ∈ B, u ≠ v →
        ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) *
          ((u.val : ℂ) - (v.val : ℂ)) / (N : ℂ)) = 0) →
      Function.Bijective (fun z : A × T => z.1.val + z.2.val) ∧ m ∣ N

theorem common_iff_explicit {N m : ℕ} [NeZero N] : CommonAt N m ↔ Explicit N m := by
  classical
  constructor
  · intro hc B hB
    obtain ⟨S,hS⟩ := hc B hB
    refine ⟨S.toFinset,?_⟩
    intro A hA hz
    have hs : SpectralPair A B := by
      refine ⟨hA.trans hB.symm,?_⟩
      simp_rw [IndependentCheck.character_of_lifts]
      exact hz
    have ht : Tiles (A : Set (ZMod N)) (S.toFinset : Set (ZMod N)) := by
      rw [Set.coe_toFinset]
      exact hS A hA hs
    exact ⟨tiled_bijective ht, ⟨S.toFinset.card,by rw [← hA,tiled_card ht]⟩⟩
  intro he B hB
  obtain ⟨T,hT⟩ := he B hB
  refine ⟨(T : Set (ZMod N)),?_⟩
  intro A hA hs z
  have hz := hs.2
  simp_rw [IndependentCheck.character_of_lifts] at hz
  have hb := (hT A hA hz).1
  obtain ⟨⟨x,t⟩,eq⟩ := hb.2 z
  refine ⟨(x.val,t.val),⟨x.property,t.property,eq⟩,?_⟩
  rintro ⟨y,s⟩ ⟨hy,h',e⟩
  have h : ((⟨y,hy⟩ : A),(⟨s,h'⟩ : T)) = (x,t) := hb.1 (e.trans eq.symm)
  exact congrArg (fun w : A × T => (w.1.val,w.2.val)) h

theorem prime_power_explicit (N p k : ℕ) (hN : 0 < N) (hp : p.Prime) :
    Explicit N (p^k) := by
  let _ : NeZero N := ⟨hN.ne'⟩
  exact common_iff_explicit.mp (prime_power hp k)

theorem semiprime_explicit (N p q : ℕ) (hN : 0 < N) (hp : p.Prime)
    (hq : q.Prime) (lt : p < q) : Explicit N (p*q) := by
  let _ : NeZero N := ⟨hN.ne'⟩
  exact common_iff_explicit.mp (semiprime hp hq lt)

theorem even_large_explicit (N q k : ℕ) (hN : 0 < N) (hq : q.Prime)
    (h2q : 2 < q) (lt : 2^k < q) : Explicit N (2^k*q) := by
  let _ : NeZero N := ⟨hN.ne'⟩
  exact common_iff_explicit.mp (even_large_prime hq h2q lt)

/-- Equivalence of the full formulation and the reduced family. -/
theorem explicit_iff_core :
    (∀ N m : ℕ, 0 < N → 0 < m → m.primeFactors.card ≤ 2 → Explicit N m) ↔ Core := by
  rw [← goal_iff_core]
  constructor
  · intro h N inst m pos few
    exact common_iff_explicit.mpr (h N m (NeZero.pos N) pos few)
  intro g N m hN pos few
  let _ : NeZero N := ⟨hN.ne'⟩
  exact common_iff_explicit.mp (g N m pos few)

end A11
