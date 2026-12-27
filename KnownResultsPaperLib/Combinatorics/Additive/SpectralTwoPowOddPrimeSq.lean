module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralNinety
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralOddSizePow
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralThreePrimes

/-!
# Fuglede's conjecture on `2^a · p · q²` pulses (`p < q` odd primes, `2^(a-1) < q`)

For odd primes `p < q` with `2 ^ (a - 1) < q`, Fuglede's conjecture holds on `2^a · p · q²` pulses
(`TilingCanons.fugledeOnClock_pow_two_mul_prime_mul_prime_sq`): so on all `2³ · p · q²`, on all
`2⁴ · p · q²` with `q ≥ 11`, and on 600 and 1176 pulses. There are no case trees and no Farkas
certificates. By the number `k` of onsets of a spectral rhythm:

- `k = p * q`: `exists_isTiling_of_card_eq_mul_prime_sq` (`SpectralOddSizePow.lean`).
- `k = p * q * 2^j` (`1 ≤ j < a`): one digit in base `q` is erased, and the common complement for
  the prime 2 completes what is left (`SpectralCommonComplement.lean`).
- `k = p * q * m` with `m ≥ 2` not a power of `2`: `card_dvd_of_twoDigits` rules it out, since
  `p * m ∤ 2^a * p` and `2^a * p < q * (p * m)` from `2^a < 2 * q`.
- The other sizes: `SpectralUnusedPrimePower.lean`, `SpectralCofactorClasses.lean` and
  `SpectralTwoPrimes.lean`.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

/-- **Fuglede's conjecture on `2^a · p · q²` pulses** for all `a : ℕ` and all odd primes
`p < q` with `2^a < 2 · q` (in particular, all `2³ · p · q²`, and all `2⁴ · p · q²` for `q ≥ 11`).
There is no case tree and no Farkas certificate. -/
theorem fugledeOnClock_pow_two_mul_prime_mul_prime_sq {a p q : ℕ}
    [NeZero (2 ^ a * p * q ^ 2)]
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q) (haq : 2 ^ a < 2 * q) :
    FugledeOnClock (2 ^ a * p * q ^ 2) := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hq2 : q ≠ 2 := by have := hp.two_le; lia
  have c2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 hp2.symm
  have c2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 hq2.symm
  have cpq : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq.ne
  have hq_ndp : ¬ q ∣ p := (hq.coprime_iff_not_dvd).1 cpq.symm
  have cq : q.Coprime (2 ^ a * p) := (c2q.symm.pow_right a).mul_right cpq.symm
  have cp : p.Coprime (2 ^ a * q ^ 2) := (c2p.symm.pow_right a).mul_right (cpq.pow_right 2)
  have hF : (2 ^ a * p).primeFactors.card ≤ 2 := by
    simpa using card_primeFactors_pow_mul_pow_le Nat.prime_two hp a 1
  have hF' := card_primeFactors_pow_mul_pow_le Nat.prime_two hq a 2
  have : NeZero (2 ^ a * p) := ⟨by positivity⟩
  have : NeZero (2 ^ a * q ^ 2) := ⟨by positivity⟩
  intro A hA
  constructor
  · rintro ⟨B, hB⟩
    refine (isSpectral_of_isTiling_of_card_sq_primeFactors_le_two ?_ hB).1
    rw [mul_right_comm]
    exact card_sq_primeFactors_mul_prime_le (by positivity) hp hF'
  · intro hs
    obtain ⟨B, h⟩ := ZMod.isSpectral_iff.1 ((isSpectral_iff_zmod_isSpectral A).1 hs)
    by_cases hpd : p ∣ A.card
    swap
    · exact exists_isTiling_of_not_dvd_card_pow (p := p) (e := 1) (b := 2 ^ a * q ^ 2)
        (by ring) hp hp2 cp (fugledeOnClock_of_card_primeFactors_le_two hF') hA h hpd
    by_cases hqd : q ∣ A.card
    swap
    · exact exists_isTiling_of_not_dvd_card_pow (p := q) (e := 2) (b := 2 ^ a * p)
        (by ring) hq hq2 cq (fugledeOnClock_of_card_primeFactors_le_two hF) hA h hqd
    by_cases h2ap : 2 ^ a * p ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := q) (k := 2) (r := 2 ^ a * p) (by ring)
        hq (by positivity) cq hA h h2ap
    by_cases hpq2 : p * q ^ 2 ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := 2) (k := a) (r := p * q ^ 2) (by ring)
        Nat.prime_two (by positivity) (c2p.mul_right (c2q.pow_right 2)) hA h hpq2
    obtain ⟨m, hm⟩ := cpq.mul_dvd_of_dvd_of_dvd hpd hqd
    have hq2A : ¬ q ^ 2 ∣ A.card := fun hd =>
      hpq2 ((cpq.pow_right 2).mul_dvd_of_dvd_of_dvd hpd hd)
    have h2am : ¬ 2 ^ a ∣ m := fun ⟨u, hu⟩ => h2ap ⟨q * u, by rw [hm, hu]; ring⟩
    have hqm : ¬ q ∣ m := fun ⟨u, hu⟩ => hq2A ⟨p * u, by rw [hm, hu]; ring⟩
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => hqm (h0 ▸ dvd_zero q)
    have hm_le : m ≤ 2 ^ a := by
      have h1 := card_le_of_not_pow_dvd (p := q) (k := 2) (r := 2 ^ a * p) (v := 1) (by ring) hq
        (by positivity) cq h hq2A
      rw [← h.card_eq, hm] at h1
      exact Nat.le_of_mul_le_mul_left (h1.trans_eq (by ring)) (Nat.mul_pos hp0 hq0)
    -- `m = 1`: `exists_isTiling_of_card_eq_mul_prime_sq`
    by_cases hm1 : m = 1
    · exact exists_isTiling_of_card_eq_mul_prime_sq (a := a) (r := p) (q := q) hq hq2
        ((Nat.prime_two.coprime_iff_not_dvd).1 c2p) hq_ndp hpq hp0 rfl h (by rw [hm, hm1, mul_one])
    -- `m ≥ 2`: `2 ^ a * p < q * (p * m)`, since `2 ^ a < 2 * q ≤ q * m`
    have hnd : ¬ q ∣ p * m := fun hd => (hq.dvd_mul.1 hd).elim hq_ndp hqm
    have hlt : 2 ^ a * p < q * (p * m) := calc
      2 ^ a * p < 2 * q * p := Nat.mul_lt_mul_of_pos_right haq hp0
      _ ≤ m * q * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_right q (by lia))
      _ = q * (p * m) := by ring
    have : Fact q.Prime := ⟨hq⟩
    -- `p * m` divides `2 ^ a * p`, so `m` is a power of 2
    have hdvd := card_dvd_of_twoDigits (p := q) (b := 2 ^ a * p) (c := p * m) (by ring) cq hq2 h
      (by rw [hm]; ring) hnd hlt (fugledeOnClock_of_card_primeFactors_le_two hF)
    rw [mul_comm (2 ^ a)] at hdvd
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.dvd_of_mul_dvd_mul_left hp0 hdvd)
    exact exists_isTiling_of_twoDigits_of_eq (p := q) (b := 2 ^ a * p) (c := p * 2 ^ j) (by ring)
      cq hq2 h (by rw [hm]; ring) hnd hlt
      (complement_pow_mul rfl Nat.prime_two ((Nat.prime_two.coprime_iff_not_dvd).1 c2p) hj)

/-- **Fuglede's conjecture on `2³ · 3 · q²` pulses**, for every prime `q ≥ 5`. -/
theorem fugledeOnClock_twentyFour_mul_prime_sq {q : ℕ} [NeZero (24 * q ^ 2)]
    (hq : q.Prime) (hq5 : 5 ≤ q) : FugledeOnClock (24 * q ^ 2) :=
  have : NeZero (2 ^ 3 * 3 * q ^ 2) := ‹NeZero (24 * q ^ 2)›
  fugledeOnClock_pow_two_mul_prime_mul_prime_sq (a := 3) (p := 3) Nat.prime_three hq (by decide)
    (by lia) (by lia)

/-- **Fuglede's conjecture on 600 pulses.** -/
theorem fugledeOnClock_sixHundred : FugledeOnClock 600 :=
  fugledeOnClock_pow_two_mul_prime_mul_prime_sq (a := 3) (p := 3) (q := 5)
    Nat.prime_three Nat.prime_five (by decide) (by norm_num) (by norm_num)

/-- **Fuglede's conjecture on 1176 pulses.** -/
theorem fugledeOnClock_elevenHundredSeventySix : FugledeOnClock 1176 :=
  fugledeOnClock_pow_two_mul_prime_mul_prime_sq (a := 3) (p := 3) (q := 7)
    Nat.prime_three (by decide : Nat.Prime 7) (by decide) (by norm_num) (by norm_num)

end TilingCanons
