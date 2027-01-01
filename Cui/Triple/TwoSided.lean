module

public import Cui.Triple.Theorem

/-! Both masks satisfy T1 as a consequence of the common-complement
result at square-free cardinality. -/

@[expose] public section

namespace TriplePriority

/-- The two products range over all pure prime-power zeros. The only
hypotheses on the pair are its size and complex spectrality. -/
theorem triple_two_sided_T1 {N p q r : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    {A B : Finset (ZMod N)} (hs : SpectralPair A B) (hB : B.card = p*q*r) :
    pureProduct A = p*q*r ∧ pureProduct B = p*q*r := by
  have hpq' := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hpr' := (Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne
  have hqr' := (Nat.coprime_primes hq hr).mpr hqr.ne
  have hsq : Squarefree (p*q*r) :=
    (Nat.squarefree_mul (hpr'.mul_left hqr')).mpr
      ⟨(Nat.squarefree_mul hpq').mpr ⟨hp.prime.squarefree,hq.prime.squarefree⟩,
        hr.prime.squarefree⟩
  exact common_squarefree_T1 (triple p q r hp hq hr hpq hqr N) hsq hs hB

end TriplePriority

