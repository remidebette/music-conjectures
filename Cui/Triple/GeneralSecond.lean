module

public import Cui.Triple.OneAxis
public import Cui.Triple.AllPowers

/-!
# The middle prime does not repeat

The original modulus need not be divisible by the cardinality. After
removing unsupported odd primes, pad the middle prime only if it is
missing, and reduce the largest prime to exponent one.
-/

@[expose] public section

namespace TriplePriority

theorem triple_second {N p q r : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hle : ¬ q^2 ∣ N) :
    CommonAt N (p*q*r) := by
  by_cases h₂ : p = 2
  · exact triple_even_size_or_odd_modulus hp hq hr hpq hqr (.inl h₂)
  have h2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h₂)
  apply common_supported_divisors
  intro D inst hD hs
  obtain ⟨c,a,b,n,_,he⟩ := triple_core_factorization hp hq hr hpq hqr hs
  have hb : b ≤ 1 := by
    by_contra! hlarge
    have hd : q^b ∣ D := by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact hle ((Nat.pow_dvd_pow q hlarge).trans (hd.trans hD))
  let M := 2^c * p^a * q
  have hM : ¬ r ∣ M := by
    have hr2 := ((Nat.coprime_primes hr Nat.prime_two).mpr
      ((h2.trans hpq).trans hqr).ne').pow_right c
    have hrp := ((Nat.coprime_primes hr hp).mpr (hpq.trans hqr).ne').pow_right a
    have hrq := (Nat.coprime_primes hr hq).mpr hqr.ne'
    exact hr.coprime_iff_not_dvd.mp ((hr2.mul_right hrp).mul_right hrq)
  have hM0 : M ≠ 0 := fun h0 => hM (h0 ▸ dvd_zero r)
  let _ : NeZero (r*M) := ⟨Nat.mul_ne_zero hr.ne_zero hM0⟩
  let _ : NeZero (r^(n+1)*M) := ⟨Nat.mul_ne_zero (pow_pos hr.pos _).ne' hM0⟩
  have hpad : r^(n+1)*M = q^(1-b)*r*D := by
    calc
      _ = q^((1-b)+b)*r*(2^c*p^a*r^n) := by
        unfold M
        rw [Nat.sub_add_cancel hb, pow_one, pow_succ r]
        ac_rfl
      _ = _ := by rw [pow_add, he]; ac_rfl
  apply common_of_multiple hpad
  apply lower_largest hp hq hr hpq hqr rfl hM (Nat.succ_pos n)
  have hcop : ¬ p ∣ q*r := hp.coprime_iff_not_dvd.mp
    (((Nat.coprime_primes hp hq).mpr hpq.ne).mul_right
      ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne))
  have hodd : Odd (p^a*(q*r)) := (hp.odd_of_ne_two h₂).pow.mul
    ((hq.odd_of_ne_two (h2.trans hpq).ne').mul
      (hr.odd_of_ne_two ((h2.trans hpq).trans hqr).ne'))
  rw [mul_assoc p q r]
  exact common_one_odd_axis hp h2 (show r*M = 2^c*(p^a*(q*r)) by unfold M; ac_rfl) hcop hodd

end TriplePriority
