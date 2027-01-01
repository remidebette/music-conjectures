module

public import Cui.Triple.LowerLargest
public import Cui.Triple.LowerMiddle

/-! Unconditional cases of the three-prime theorem, retaining its
fixed-spectrum quantifier and admitting missing factors. -/

@[expose] public section

namespace TriplePriority

variable {N p q r a b n : ℕ} [NeZero N]

theorem three_powers_positive (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hb : 0 < b) (hn : 0 < n)
    (he : N = p^a*q^b*r^n) : CommonAt N (p*q*r) := by
  have hM : ¬r ∣ p^a*q^b := hr.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hr hp).mpr (hpq.trans hqr).ne').pow_right a).mul_right
      (((Nat.coprime_primes hr hq).mpr hqr.ne').pow_right b))
  let _ : NeZero (r*(p^a*q^b)) := ⟨Nat.mul_ne_zero hr.ne_zero (Nat.mul_ne_zero
    (pow_pos hp.pos a).ne' (pow_pos hq.pos b).ne')⟩
  apply lower_largest hp hq hr hpq hqr (he.trans (Nat.mul_comm ..)) hM hn
  exact lower_middle hp hq hr hpq hqr hb (show r*(p^a*q^b) = q^b*(p^a*r) by ring)

/-- There is no positivity assumption on any of the three exponents. -/
theorem three_powers (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : N = p^a*q^b*r^n) : CommonAt N (p*q*r) := by
  let _ : NeZero (q*r*N) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero hq.ne_zero hr.ne_zero)
    (NeZero.ne N)⟩
  apply common_of_multiple (N:=q*r*N) (k:=q*r) rfl
  exact three_powers_positive hp hq hr hpq hqr (Nat.succ_pos b) (Nat.succ_pos n)
    (by rw [he, pow_succ, pow_succ]; ring : q*r*N = p^a*q^(b+1)*r^(n+1))

/-- An induction principle with control over the remaining moduli. -/
theorem common_supported_divisors {N m : ℕ} [hN : NeZero N]
    (hc : ∀ (D : ℕ) [NeZero D], D ∣ N →
      (∀ l : ℕ, l.Prime → 2 < l → l ∣ D → l ∣ m) → CommonAt D m) :
    CommonAt N m := by
  revert hc hN
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN hc
    by_cases hs : ∀ l : ℕ, l.Prime → 2 < l → l ∣ N → l ∣ m
    · exact hc N dvd_rfl hs
    push Not at hs
    obtain ⟨l,hl,hl2,hlN,hlm⟩ := hs
    obtain ⟨d,M,hM,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne N) l hl.ne_one
    have hd : d ≠ 0 := by
      intro hz
      rw [hz, pow_zero, one_mul] at he
      exact hM (he ▸ hlN)
    have hdiv := (dvd_mul_left M _).trans he.symm.dvd
    have hpos := Nat.pos_of_dvd_of_pos hdiv (NeZero.pos N)
    let _ : NeZero M := ⟨hpos.ne'⟩
    have hlt : M < N := by
      have hlt' := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow hd hl.one_lt) hpos
      rwa [one_mul, ← he] at hlt'
    apply common_remove_odd hl hl2 he hM hlm
    apply ih M hlt
    intro D inst hD
    exact hc D (hD.trans hdiv)

/-- The p = 2 case, for all positive N, and the odd modulus case,
for all distinct triples. Both start from the complex definition. -/
theorem triple_even_size_or_odd_modulus (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (h : p = 2 ∨ Odd N) : CommonAt N (p*q*r) := by
  apply common_supported_divisors
  intro D inst hD hs
  obtain ⟨c,a,b,n,hc,he⟩ := triple_core_factorization hp hq hr hpq hqr hs
  have hc0 : c = 0 := by
    rcases h with h | h
    · exact hc h
    by_contra hn
    have hd2 : 2 ∣ D := by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_pow_self _ hn) _) _) _
    exact Nat.not_even_iff_odd.mpr h (even_iff_two_dvd.mpr (hd2.trans hD))
  rw [hc0, pow_zero, one_mul] at he
  exact three_powers hp hq hr hpq hqr he

theorem triple_even_size (N q r : ℕ) [NeZero N] (hq : q.Prime) (hr : r.Prime)
    (h2q : 2 < q) (hqr : q < r) : CommonAt N (2*q*r) :=
  triple_even_size_or_odd_modulus Nat.prime_two hq hr h2q hqr (.inl rfl)

theorem triple_odd_modulus (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (h : Odd N) : CommonAt N (p*q*r) :=
  triple_even_size_or_odd_modulus hp hq hr hpq hqr (.inr h)

/-- Only repeated small or middle prime powers with a genuinely extra
binary component remain in this reduction. -/
def BinaryRepeatedGoal : Prop :=
  ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → 2 < p → p < q → q < r →
    ∀ c a b : ℕ, 0 < c → 0 < a → 0 < b → 2 ≤ a ∨ 2 ≤ b →
      ∀ (N : ℕ) [NeZero N], N = 2^c * p^a * q^b * r → CommonAt N (p*q*r)

theorem triple_iff_binary_repeated : TripleGoal ↔ BinaryRepeatedGoal := by
  constructor
  · intro h p q r hp hq hr _ hpq hqr c a b _ _ _ _ N inst _
    exact h p q r hp hq hr hpq hqr N
  · intro h
    apply triple_iff_middle.mpr
    intro p q r hp hq hr hpq hqr c a b hc ha hb N inst he
    by_cases h0 : c = 0
    · rw [h0, pow_zero, one_mul] at he
      exact three_powers_positive hp hq hr hpq hqr hb (Nat.succ_pos 0)
        (by simpa using he : N = p^a*q^b*r^1)
    have h2 : 2 < p := lt_of_le_of_ne hp.two_le (fun ht ↦ h0 (hc ht.symm))
    by_cases hrep : 2 ≤ a ∨ 2 ≤ b
    · exact h p q r hp hq hr h2 hpq hqr c a b (Nat.pos_of_ne_zero h0) ha hb hrep N he
    · have ha1 : a = 1 := by omega
      have hb1 : b = 1 := by omega
      rw [ha1,hb1,pow_one,pow_one] at he
      exact odd_triple_binary hp hq hr h2 hpq hqr (show N = 2^c*(p*q*r) by rw [he];ring)

end TriplePriority
