module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralNinety
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralOddSizePow
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralThreePrimes

/-!
# Fuglede's conjecture on `2^a · p · q²` pulses (`p < q` odd primes, `2^(a-1) < q`)

For odd primes `p < q` with `2 ^ (a - 1) < q`, Fuglede's conjecture holds on `2^a · p · q²` pulses
(`TilingCanons.fugledeOnClock_pow_two_mul_prime_mul_prime_sq`): so on all `2³ · p · q²`, on all
`2⁴ · p · q²` with `q ≥ 11`, and on 600 and 1176 pulses. There are no case trees and no Farkas
certificates. More is proved: all the rhythms with one spectrum have a tiling complement in common
(`hasCommonComplements_pow_two_mul_prime_mul_prime_sq`, in the sense of
`SpectralSharedComplement.lean`). By the number `k` of frequencies of a spectrum:

- `p` or `q` does not divide `k`: that prime is removed, and two primes are left.
- `p * q ^ 2` divides `k`: the classes modulo that cofactor.
- `k = p * q`: the rhythms tile (`exists_isTiling_of_card_eq_mul_prime_sq`, `SpectralOddSizePow.lean`),
  and so do those of `p * q ^ 2` onsets on `q` times as many pulses; the two together give a common
  complement (`hasCommonComplement_of_isTiling`).
- `k = p * q * m` with `m ≥ 2` prime to `q`: one digit in base `q` is erased
  (`SpectralTwoDigitsTiling.lean`); `2^a * p < q * (p * m)` from `2^a < 2 * q`.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

/-- At most two primes are squared in `2^a · p · q²`. -/
theorem card_sq_primeFactors_pow_two_mul_prime_mul_prime_sq_le {a p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) :
    ((2 ^ a * p * q ^ 2).primeFactors.filter fun t => t ^ 2 ∣ 2 ^ a * p * q ^ 2).card ≤ 2 := by
  have hq0 := hq.pos
  rw [mul_right_comm]
  exact card_sq_primeFactors_mul_prime_le (by positivity) hp
    (card_primeFactors_pow_mul_pow_le Nat.prime_two hq a 2)

/-- **`2^a · p · q²` pulses have common complements**, for all `a : ℕ` and all odd primes `p < q`
with `2^a < 2 · q`. -/
theorem hasCommonComplements_pow_two_mul_prime_mul_prime_sq {a p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q) (haq : 2 ^ a < 2 * q) :
    HasCommonComplements (2 ^ a * p * q ^ 2) := by
  intro _ Λ
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hq2 : q ≠ 2 := by have := hp.two_le; lia
  have c2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 hp2.symm
  have c2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 hq2.symm
  have cpq : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq.ne
  have hq_ndp : ¬ q ∣ p := (hq.coprime_iff_not_dvd).1 cpq.symm
  have h2p : ¬ 2 ∣ p := (Nat.prime_two.coprime_iff_not_dvd).1 c2p
  have cq : q.Coprime (2 ^ a * p) := (c2q.symm.pow_right a).mul_right cpq.symm
  have cp : p.Coprime (2 ^ a * q ^ 2) := (c2p.symm.pow_right a).mul_right (cpq.pow_right 2)
  have : NeZero (2 ^ a * p) := ⟨by positivity⟩
  have : NeZero (2 ^ a * q ^ 2) := ⟨by positivity⟩
  have hF : HasCommonComplements (2 ^ a * p) := hasCommonComplements_of_card_primeFactors_le_two
    (by simpa using card_primeFactors_pow_mul_pow_le Nat.prime_two hp a 1)
  by_cases hpd : p ∣ Λ.card
  swap
  · exact HasCommonComplements.hasCommonComplement_of_not_dvd_card
      (hasCommonComplements_of_card_primeFactors_le_two
        (card_primeFactors_pow_mul_pow_le Nat.prime_two hq a 2)) (p := p) (e := 1)
      (b := 2 ^ a * q ^ 2) (by ring) hp hp2 cp hpd
  by_cases hqd : q ∣ Λ.card
  swap
  · exact HasCommonComplements.hasCommonComplement_of_not_dvd_card hF (p := q) (e := 2) (by ring)
      hq hq2 cq hqd
  by_cases hq2d : q ^ 2 ∣ Λ.card
  · exact hasCommonComplement_of_dvd_card (p := 2) (a := a) (r := p * q ^ 2) (by ring)
      Nat.prime_two (c2p.mul_right (c2q.pow_right 2))
      ((cpq.pow_right 2).mul_dvd_of_dvd_of_dvd hpd hq2d)
  -- the size is `p q m`, with `m` prime to `q`
  obtain ⟨m, hm⟩ := cpq.mul_dvd_of_dvd_of_dvd hpd hqd
  have hqm : ¬ q ∣ m := fun ⟨u, hu⟩ => hq2d ⟨p * u, by rw [hm, hu]; ring⟩
  have hm0 : m ≠ 0 := fun h0 => hqm (h0 ▸ dvd_zero q)
  by_cases hm1 : m = 1
  · -- `p q` onsets, and `p q²` onsets on `q` times as many pulses
    rw [hm1, mul_one] at hm
    refine hasCommonComplement_of_isTiling
      (card_sq_primeFactors_pow_two_mul_prime_mul_prime_sq_le hp hq) (fun A _ h =>
        exists_isTiling_of_card_eq_mul_prime_sq hq hq2 h2p hq_ndp hpq rfl h
          (h.card_eq.trans hm)) fun t ht ht2 htk _ L B _ hL h => ?_
    obtain rfl : t = q := by
      rw [hm] at htk
      rcases ht.dvd_mul.1 htk with h1 | h1
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq ht hp).1 h1
        refine absurd (Nat.dvd_of_mul_dvd_mul_left hp0 (?_ : t * t ∣ t * (2 ^ a * q ^ 2)))
          ((hp.coprime_iff_not_dvd).1 cp)
        rw [← sq, show t * (2 ^ a * q ^ 2) = 2 ^ a * t * q ^ 2 by ring]
        exact ht2
      · exact (Nat.prime_dvd_prime_iff_eq ht hq).1 h1
    exact exists_isTiling_of_card_eq_mul_prime_pow (s := 2) (a := a) (r := p) (b := 3)
      Nat.prime_two hq hq2.symm (by norm_num) h2p hq_ndp hpq (by ring) h (by rw [hL, hm]; ring)
  · refine hasCommonComplement_of_twoDigits (p := q) (b := 2 ^ a * p) (c := p * m) (by ring) hq hq2
      cq hF (by rw [hm]; ring) (fun hd => (hq.dvd_mul.1 hd).elim hq_ndp hqm) ?_
    calc 2 ^ a * p < 2 * q * p := Nat.mul_lt_mul_of_pos_right haq hp0
      _ ≤ m * q * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_right q (by lia))
      _ = q * (p * m) := by ring

/-- **Fuglede's conjecture on `2^a · p · q²` pulses** for all `a : ℕ` and all odd primes
`p < q` with `2^a < 2 · q` (in particular, all `2³ · p · q²`, and all `2⁴ · p · q²` for `q ≥ 11`).
There is no case tree and no Farkas certificate. -/
theorem fugledeOnClock_pow_two_mul_prime_mul_prime_sq {a p q : ℕ}
    [NeZero (2 ^ a * p * q ^ 2)]
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q) (haq : 2 ^ a < 2 * q) :
    FugledeOnClock (2 ^ a * p * q ^ 2) :=
  HasCommonComplements.fugledeOnClock
    (hasCommonComplements_pow_two_mul_prime_mul_prime_sq hp hq hp2 hpq haq)
    (card_sq_primeFactors_pow_two_mul_prime_mul_prime_sq_le hp hq)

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
