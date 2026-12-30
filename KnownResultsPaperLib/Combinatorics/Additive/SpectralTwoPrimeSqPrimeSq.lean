module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralDigitTiling
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralOneDigit

/-!
# Fuglede's conjecture on `2 · p² · q²` pulses: 450, 882, …

For odd primes `p < q`, a nonempty rhythm of `2 · p² · q²` pulses tiles if and only if it is spectral
(`TilingCanons.fugledeOnClock_two_mul_prime_sq_mul_prime_sq`), and all the rhythms with one spectrum
have a tiling complement in common (`hasCommonComplements_two_mul_prime_sq_mul_prime_sq`).

**The proof**, by the number `k` of frequencies of a spectrum:

1. `p` or `q` does not divide `k`: that prime is removed, and two primes are left.
2. `k = p q`: all the digits but one are dropped in base `q`, then in base `p`
   (`SpectralOneDigit.lean`); on `2 p q` pulses the size is that of a cofactor.
3. `k = p q ^ w` with `w ≥ 2`: the digits in base `p` are erased, as `2 q² < p q ^ w`
   (`SpectralDigitTiling.lean`).
4. The other sizes: the digits in base `q` are erased, as `2 p² < q c` where `c ≥ 2 p` is the part of
   `k` prime to `q`.

**Sources.** The statement, for `p² q² r` pulses with any three primes: the Lean project
`kbtit25/fuglede-zp2q2r-lean`; nothing is taken from it. The steps are those of A. Uyar
(doi:10.5281/zenodo.25109611, preprint, Lemma 1 p. 4, §§3-4 pp. 5-8) and of the Lean project
`Er1c0v0/fuglede-cyclic-lean` for the size `p q`; see the files named above.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

/-- **`2 · p² · q²` pulses have common complements**, for odd primes `p < q`. -/
theorem hasCommonComplements_two_mul_prime_sq_mul_prime_sq {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q) : HasCommonComplements (2 * p ^ 2 * q ^ 2) := by
  intro _ Λ
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hp3 : 3 ≤ p := by have := hp.two_le; lia
  have hq2 : q ≠ 2 := by lia
  have c2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 hp2.symm
  have c2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 hq2.symm
  have cpq : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq.ne
  have cq : q.Coprime (2 * p ^ 2) := c2q.symm.mul_right (cpq.symm.pow_right 2)
  have cp : p.Coprime (2 * q ^ 2) := c2p.symm.mul_right (cpq.pow_right 2)
  have : NeZero (2 * p ^ 2) := ⟨by positivity⟩
  have : NeZero (2 * q ^ 2) := ⟨by positivity⟩
  have hFp : HasCommonComplements (2 * p ^ 2) := hasCommonComplements_of_card_primeFactors_le_two
    (by simpa using card_primeFactors_pow_mul_pow_le Nat.prime_two hp 1 2)
  have hFq : HasCommonComplements (2 * q ^ 2) := hasCommonComplements_of_card_primeFactors_le_two
    (by simpa using card_primeFactors_pow_mul_pow_le Nat.prime_two hq 1 2)
  by_cases hpd : p ∣ Λ.card
  swap
  · exact HasCommonComplements.hasCommonComplement_of_not_dvd_card hFq (p := p) (e := 2) (by ring)
      hp hp2 cp hpd
  by_cases hqd : q ∣ Λ.card
  swap
  · exact HasCommonComplements.hasCommonComplement_of_not_dvd_card hFp (p := q) (e := 2) (by ring)
      hq hq2 cq hqd
  by_cases hk0 : Λ.card = 0
  · exact hasCommonComplement_of_imp fun A hA h => absurd (h.card_eq.trans hk0) hA.card_ne_zero
  obtain ⟨w, c, hqc, hc⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0 q hq.ne_one
  obtain ⟨m, rfl⟩ : p ∣ c := (cpq.pow_right w).dvd_of_dvd_mul_left (hc ▸ hpd)
  have hw0 : w ≠ 0 := fun h0 => by
    rw [h0, pow_zero, one_mul] at hc
    exact hqc (hc ▸ hqd)
  have hm0 : m ≠ 0 := fun h0 => hqc (by simp [h0])
  by_cases hm1 : m = 1
  swap
  · refine hasCommonComplement_of_card_eq_pow_mul (p := q) (a := 2) (b := 2 * p ^ 2) (by ring) hq hq2
      cq hFp hc hqc ?_
    calc 2 * p ^ 2 = p * p * 2 := by ring
      _ < q * p * 2 := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hpq hp0) two_pos
      _ ≤ q * p * m := Nat.mul_le_mul_left _ (by lia)
      _ = q * (p * m) := by ring
  subst hm1
  rw [mul_one] at hc
  by_cases hw1 : w = 1
  swap
  · refine hasCommonComplement_of_card_eq_pow_mul (p := p) (a := 2) (v := 1) (b := 2 * q ^ 2)
      (c := q ^ w) (by ring) hp hp2 cp hFq (by rw [hc]; ring)
      (fun hd => (hp.coprime_iff_not_dvd).1 cpq (hp.dvd_of_dvd_pow hd)) ?_
    calc 2 * q ^ 2 < 3 * q ^ 2 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ ≤ p * q ^ w := Nat.mul_le_mul hp3 (Nat.pow_le_pow_right hq0 (by lia))
  subst hw1
  rw [pow_one] at hc
  refine hasCommonComplement_of_card_eq_mul_prime (p := q) (a := 2) (b := 2 * p ^ 2) (c := p)
    (by ring) hq hq2 two_ne_zero cq ((hq.coprime_iff_not_dvd).1 cpq.symm) (fun s hs hd => ?_)
    (fun Λ hΛ => ?_) (hc.trans (mul_comm _ _))
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hs hp).1 hd
    exact lt_mul_of_one_lt_left hp0 hq.one_lt
  refine hasCommonComplement_of_card_eq_mul_prime (p := p) (a := 2) (b := 2 * q) (c := q)
    (by ring) hp hp2 two_ne_zero (c2p.symm.mul_right cpq) ((hp.coprime_iff_not_dvd).1 cpq)
    (fun s hs hd => ?_) (fun Λ hΛ => ?_) (hΛ.trans (mul_comm _ _))
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hs hq).1 hd
    exact lt_mul_of_one_lt_left hq0 hp.one_lt
  · exact hasCommonComplement_of_dvd_card (p := 2) (a := 1) (r := p * q) (by ring) Nat.prime_two
      (c2p.mul_right c2q) (dvd_of_eq (by rw [hΛ, mul_comm]))

/-- **Fuglede's conjecture on `2 · p² · q²` pulses**, for odd primes `p < q`. -/
theorem fugledeOnClock_two_mul_prime_sq_mul_prime_sq {p q : ℕ} [NeZero (2 * p ^ 2 * q ^ 2)]
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q) :
    FugledeOnClock (2 * p ^ 2 * q ^ 2) :=
  HasCommonComplements.fugledeOnClock
    (hasCommonComplements_two_mul_prime_sq_mul_prime_sq hp hq hp2 hpq) (by
      have h1 := card_sq_primeFactors_mul_prime_le (m := p ^ 2 * q ^ 2) (q := 2)
        (NeZero.ne _ |> fun h => right_ne_zero_of_mul (a := 2) (by rwa [← mul_assoc]))
        Nat.prime_two (card_primeFactors_pow_mul_pow_le hp hq 2 2)
      rwa [show p ^ 2 * q ^ 2 * 2 = 2 * p ^ 2 * q ^ 2 by ring] at h1)

/-- **Fuglede's conjecture on 450 pulses.** -/
theorem fugledeOnClock_fourHundredFifty : FugledeOnClock 450 :=
  fugledeOnClock_two_mul_prime_sq_mul_prime_sq (p := 3) (q := 5) Nat.prime_three Nat.prime_five
    (by norm_num) (by norm_num)

end TilingCanons
