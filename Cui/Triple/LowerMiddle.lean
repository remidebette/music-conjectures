module

public import Cui.Triple.MiddleFamily
public import Cui.Triple.Saturated

/-!
# Removing all extra copies of the middle prime

The argument permits the smallest prime to be two and does not require
a positive exponent for that prime. At each step the direction of the
end transfer is uniform over all partners of the chosen spectrum.
-/

@[expose] public section

namespace TriplePriority

/-- Only the smallest prime can still have an arbitrary exponent in the
base modulus. Its complementary factor is exhausted by the cardinality. -/
theorem lower_middle {N p q r a b : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (ha : 0 < a) (hN : N = q^a*(p^b*r)) :
    CommonAt N (p*q*r) := by
  induction a generalizing N with
  | zero => exact (lt_irrefl 0 ha).elim
  | succ i ih =>
    by_cases hi : i = 0
    · have hbase : N = p^b*(q*r) := by rw [hN, hi, pow_one, mul_left_comm]
      have hcop : ¬ p ∣ q*r := hp.coprime_iff_not_dvd.mp
        (((Nat.coprime_primes hp hq).mpr hpq.ne).mul_right
          ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne))
      rw [mul_assoc p q r]
      exact common_saturated hp hbase hcop
    · let K := q^i * (p^b*r)
      let _ : NeZero K :=
        ⟨(Nat.mul_pos (pow_pos hq.pos i) (Nat.mul_pos (pow_pos hp.pos b) hr.pos)).ne'⟩
      have hc : CommonAt K (p*q*r) := ih (N := K) (Nat.pos_of_ne_zero hi) rfl
      have he : N = q*K := by rw [hN, pow_succ', mul_assoc]
      have hM : ¬ q ∣ p^b*r := hq.coprime_iff_not_dvd.mp
        ((((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right b).mul_right
          ((Nat.coprime_primes hq hr).mpr hqr.ne))
      let _ : NeZero (q^(i+1-1)*(p^b*r)) :=
        ⟨(Nat.mul_pos (pow_pos hq.pos _) (Nat.mul_pos (pow_pos hp.pos b) hr.pos)).ne'⟩
      intro B hB
      have hside := middle_family hp hq hr hpq hqr hB hN (by omega) hc
      exact common_end_transfer hq he hN hM hB hside hc

end TriplePriority
