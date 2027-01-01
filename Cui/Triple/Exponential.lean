module

public import Cui.Triple.Theorem

/-!
# Independent statement check

This statement uses ordinary complex exponentials of *integer lifts*
and a bijective addition map on finite sets. It assumes positivity of N
explicitly. The common complement is fixed before the spectral partner.
-/

@[expose] public section

namespace IndependentCheck
open Finset

theorem character_of_lifts {N : ℕ} [NeZero N] (x u v : ZMod N) :
    ZMod.stdAddChar (x*(u-v)) =
      Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) *
        ((u.val : ℂ) - (v.val : ℂ)) / (N : ℂ)) := by
  have h := ZMod.stdAddChar_coe (N := N) ((x.val : ℤ) * ((u.val : ℤ) - (v.val : ℤ)))
  simpa only [Int.cast_mul,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,mul_assoc] using h

theorem exponential_common (p q r N : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hN : 0 < N) (B : Finset (ZMod N)) (hB : B.card = p*q*r) :
    ∃ T : Finset (ZMod N), ∀ A : Finset (ZMod N), A.card = p*q*r →
      (∀ u ∈ B, ∀ v ∈ B, u ≠ v →
        ∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) *
          ((u.val : ℂ) - (v.val : ℂ)) / (N : ℂ)) = 0) →
      Function.Bijective (fun ab : A × T => ab.1.val + ab.2.val) := by
  classical
  let _ : NeZero N := ⟨hN.ne'⟩
  obtain ⟨S,hS⟩ := TriplePriority.triple p q r hp hq hr hpq hqr N B hB
  let T := S.toFinset
  have ht (t : ZMod N) : t ∈ T ↔ t ∈ S := Set.mem_toFinset
  refine ⟨T,?_⟩
  intro A hA hz
  have hs : TriplePriority.SpectralPair A B := by
    refine ⟨hA.trans hB.symm,?_⟩
    intro u hu v hv hne
    simp_rw [character_of_lifts]
    exact hz u hu v hv hne
  have htile := hS A hA hs
  constructor
  · rintro ⟨a,t⟩ ⟨b,s⟩ he
    change a.val+t.val=b.val+s.val at he
    obtain ⟨w,_,hw⟩ := htile (a.val+t.val)
    have h₁ : (a.val,t.val) = w := hw _ ⟨a.property,(ht _).mp t.property,rfl⟩
    have h₂ : (b.val,s.val) = w := hw _ ⟨b.property,(ht _).mp s.property,he.symm⟩
    have hpair := h₁.trans h₂.symm
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair))
      (Subtype.ext (congrArg Prod.snd hpair))
  · intro z
    obtain ⟨⟨a,t⟩,⟨ha,ht',hz'⟩,_⟩ := htile z
    exact ⟨(⟨a,ha⟩,⟨t,(ht _).mpr ht'⟩),hz'⟩

end IndependentCheck
