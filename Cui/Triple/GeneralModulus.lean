module

public import Cui.Triple.AllPowers

/-!
# From one copy of the smallest prime to general moduli

The extra-binary input below is kept explicit. The reduction first removes
unused odd primes. The padding factor contains the smallest prime only if
that prime is absent, so the resulting modulus contains it just once.
-/

@[expose] public section

namespace TriplePriority

/-- Positive exponents on all named axes, a genuine extra binary factor,
and at least two copies of the smallest prime. -/
def SmallestRepeatGoal : Prop :=
  ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → 2 < p → p < q → q < r →
    ∀ c a b : ℕ, 0 < c → 2 ≤ a → 0 < b →
      ∀ (N : ℕ) [NeZero N], N = 2^c * p^a * q^b * r → CommonAt N (p*q*r)

variable (h : ∀ p q r c a : ℕ, p.Prime → q.Prime → r.Prime →
  2 < p → p < q → q < r → 0 < a →
  ∀ (N : ℕ) [NeZero N], N = 2^c * (q^a * (p*r)) → CommonAt N (p*q*r))

include h

private theorem supported_simple_smallest {N p q r c a b n : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (h2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (ha : a ≤ 1)
    (he : N = 2^c * p^a * q^b * r^n) : CommonAt N (p*q*r) := by
  let M := 2^c * p * q^(b+1)
  have hM : ¬ r ∣ M := by
    have hr2 := ((Nat.coprime_primes hr Nat.prime_two).mpr
      ((h2.trans hpq).trans hqr).ne').pow_right c
    have hrp := (Nat.coprime_primes hr hp).mpr (hpq.trans hqr).ne'
    have hrq := ((Nat.coprime_primes hr hq).mpr hqr.ne').pow_right (b+1)
    exact hr.coprime_iff_not_dvd.mp ((hr2.mul_right hrp).mul_right hrq)
  have hM0 : M ≠ 0 := fun h0 => hM (h0 ▸ dvd_zero r)
  let _ : NeZero (r*M) := ⟨Nat.mul_ne_zero hr.ne_zero hM0⟩
  let _ : NeZero (r^(n+1)*M) := ⟨Nat.mul_ne_zero (pow_pos hr.pos _).ne' hM0⟩
  have hpad : r^(n+1)*M = p^(1-a)*q*r*N := by
    calc
      _ = p^((1-a)+a)*q*r*(2^c*q^b*r^n) := by
        unfold M
        rw [Nat.sub_add_cancel ha, pow_one, pow_succ q, pow_succ r]
        ac_rfl
      _ = _ := by rw [pow_add, he]; ac_rfl
  apply common_of_multiple hpad
  apply lower_largest hp hq hr hpq hqr rfl hM (Nat.succ_pos n)
  exact h p q r c (b+1) hp hq hr h2 hpq hqr (Nat.succ_pos b) (r*M)
    (by unfold M; ac_rfl)

/-- The only restriction on the original modulus is the exclusion of p².
In particular p, q or r may be missing from N. -/
theorem triple_of_smallest_square_free {N p q r : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hle : ¬ p^2 ∣ N) :
    CommonAt N (p*q*r) := by
  by_cases h₂ : p = 2
  · exact triple_even_size_or_odd_modulus hp hq hr hpq hqr (.inl h₂)
  have h2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h₂)
  apply common_supported_divisors
  intro D inst hD hs
  obtain ⟨c,a,b,n,_,he⟩ := triple_core_factorization hp hq hr hpq hqr hs
  have ha : a ≤ 1 := by
    by_contra! hlarge
    have hd : p^a ∣ D := by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    exact hle ((Nat.pow_dvd_pow p hlarge).trans (hd.trans hD))
  exact supported_simple_smallest h hp hq hr h2 hpq hqr ha he

/-- After the one-copy case, the residual family is exactly equivalent to
the original quantifier over all cyclic moduli. -/
theorem triple_iff_smallest_repeat : TripleGoal ↔ SmallestRepeatGoal := by
  constructor
  · intro ht p q r hp hq hr _ hpq hqr c a b _ _ _ N inst _
    exact ht p q r hp hq hr hpq hqr N
  · intro hs
    apply triple_iff_binary_repeated.mpr
    intro p q r hp hq hr h2 hpq hqr c a b hc ha hb _ N inst he
    by_cases hrep : 2 ≤ a
    · exact hs p q r hp hq hr h2 hpq hqr c a b hc hrep hb N he
    have heq : a = 1 := by omega
    exact h p q r c b hp hq hr h2 hpq hqr hb N (by rw [he, heq, pow_one]; ac_rfl)

end TriplePriority
