module

public import Cui.Triple.EndTransfer
public import Cui.Triple.Concentrated
public import Cui.Triple.Largest
public import Cui.Triple.OddElimination
public import Cui.Triple.Saturated

/-! Uniform descent of the largest prime, with every other factor
(including the binary part) retained. -/

@[expose] public section

namespace TriplePriority

variable {N p q r M d : ℕ} [NeZero N]

theorem lower_largest [NeZero (r*M)] (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hN : N = r^d*M) (hM : ¬r ∣ M)
    (hd : 0 < d) (hc : CommonAt (r*M) (p*q*r)) : CommonAt N (p*q*r) := by
  induction d generalizing N with
  | zero => exact (Nat.lt_irrefl _ hd).elim
  | succ d ih =>
    cases d with
    | zero =>
      rw [pow_one] at hN
      subst N
      exact hc
    | succ t =>
      let K := r^(t+1)*M
      have he : N = r*K := by unfold K; rw [hN,pow_succ' r (t+1),mul_assoc]
      let _ : NeZero K := ⟨fun h ↦ NeZero.ne N (by rw [he,h,mul_zero])⟩
      have hsmall : CommonAt K (p*q*r) := ih rfl (Nat.succ_pos t)
      intro B hB
      apply common_end_transfer hr he hN hM hB _ hsmall
      rcases spectral_largest_family hp hq hr hpq hqr hB hN hM (by omega) with
        hf | hg | ⟨A,hs,⟨z,hz⟩,ho⟩
      · exact .inl fun A hs ↦ endZero_of_sparse hs hr hN hM hd (hf A hs)
      · exact .inr fun A hs ↦ endZero_of_sparse hs.symm hr hN hM hd (hg A hs)
      · exact (concentrated_impossible hs hB hN hM hd hz ho hc).elim

/-- Removing unneeded odd primes, adjoining missing primes, and reducing
the largest exponent leaves only this family. -/
def MiddleGoal : Prop :=
  ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p < q → q < r →
    ∀ c a b : ℕ, (p = 2 → c = 0) → 0 < a → 0 < b →
      ∀ (N : ℕ) [NeZero N], N = 2^c * p^a * q^b * r → CommonAt N (p*q*r)

theorem triple_iff_middle : TripleGoal ↔ MiddleGoal := by
  constructor
  · intro ht p q r hp hq hr hpq hqr c a b _ _ _ N _ _
    exact ht p q r hp hq hr hpq hqr N
  · intro h
    apply triple_iff_core.mpr
    intro p q r hp hq hr hpq hqr c a b n hc ha hb hn N hN he
    let M := 2^c * p^a * q^b
    have hM : ¬r ∣ M := by
      have h2 := ((Nat.coprime_primes hr Nat.prime_two).mpr (hp.two_le.trans_lt
        (hpq.trans hqr)).ne').pow_right c
      have h3 := ((Nat.coprime_primes hr hp).mpr (hpq.trans hqr).ne').pow_right a
      have h4 := ((Nat.coprime_primes hr hq).mpr hqr.ne').pow_right b
      exact hr.coprime_iff_not_dvd.mp ((h2.mul_right h3).mul_right h4)
    have hpos : M ≠ 0 := fun h0 ↦ hM (h0 ▸ dvd_zero r)
    let _ : NeZero (r*M) := ⟨Nat.mul_ne_zero hr.ne_zero hpos⟩
    apply lower_largest hp hq hr hpq hqr (he.trans (Nat.mul_comm M (r^n))) hM hn
    exact h p q r hp hq hr hpq hqr c a b hc ha hb (r*M) (Nat.mul_comm r M)

/-- A complete, unconditional subfamily with unbounded first and
largest prime exponents and no extra prime factors. -/
theorem outer_powers (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) {a n : ℕ} (hn : 0 < n)
    (he : N = p^a*q*r^n) : CommonAt N (p*q*r) := by
  have hM : ¬r ∣ p^a*q := hr.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hr hp).mpr (hpq.trans hqr).ne').pow_right a).mul_right
      ((Nat.coprime_primes hr hq).mpr hqr.ne'))
  let _ : NeZero (r*(p^a*q)) := ⟨Nat.mul_ne_zero hr.ne_zero (Nat.mul_ne_zero
    (pow_pos hp.pos a).ne' hq.ne_zero)⟩
  apply lower_largest hp hq hr hpq hqr (he.trans (Nat.mul_comm ..)) hM hn
  rw [mul_assoc p q r]
  exact common_saturated hp (show r*(p^a*q)=p^a*(q*r) by ring)
    (hp.coprime_iff_not_dvd.mp (((Nat.coprime_primes hp hq).mpr hpq.ne).mul_right
      ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne)))

end TriplePriority
