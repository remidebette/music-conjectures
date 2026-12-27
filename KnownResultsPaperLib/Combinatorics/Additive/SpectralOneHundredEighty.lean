module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralNinety
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralOddSize
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralThreePrimes

/-!
# Fuglede's conjecture on `36 q` pulses: 180, 252, 396, …

On a pulse cycle of `36 q = 2² · 3² · q` pulses, `q > 3` a prime, a nonempty rhythm tiles if and
only if it is spectral (`TilingCanons.fugledeOnClock_thirtySix_mul_prime`); so on 180 and 252
pulses (`TilingCanons.fugledeOnClock_oneHundredEighty`,
`TilingCanons.fugledeOnClock_twoHundredFiftyTwo`).

**The proof**, by the number `k` of onsets of a spectral rhythm:

1. 3 or `q` does not divide `k`: that prime is removed, and two primes are left
   (`SpectralUnusedPrimePower.lean`, `SpectralTwoPrimes.lean`).
2. `4 q` or `9 q` divides `k`: the classes modulo that cofactor give (T1) and (T2)
   (`SpectralCofactorClasses.lean`).
3. `k = 3 q`: the size is odd, and an order is missing among the differences
   (`SpectralOddSize.lean`).
4. `k = 6 q`: one base-3 digit is erased, and two points of `ℤ/4q` complete what is left
   (`SpectralTwoDigitsTiling.lean`, `SpectralCommonComplement.lean`).
5. No other size is left: when 9 does not divide `k`, a class modulo `4 q` holds at most 3 onsets
   (`card_le_of_not_pow_dvd`), so `k ≤ 12 q`.

**Sources.** Lean proofs for these orders exist elsewhere: `asim-v/fuglede-z180-formal` (180) and
`kbtit25/fuglede-zp2q2r-lean` (`p² q² r`); nothing is taken from them. The steps 1 and 4 follow
A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*, preprint (not
refereed), doi:10.5281/zenodo.25109611, Lemma 1 p. 4 and §§3-4 pp. 5-8; his theorems do not cover
180 and 252.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

/-- **`36 q` pulses**, for a prime `q > 3`. -/
theorem fugledeOnClock_thirtySix_mul_prime {N q : ℕ} [NeZero N] (hN : N = 36 * q) (hq : q.Prime)
    (hq3 : 3 < q) : FugledeOnClock N := by
  have : NeZero (2 ^ 2 * q) := ⟨mul_ne_zero (by norm_num) hq.ne_zero⟩
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 (by lia)
  have h3q : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).2 (by lia)
  refine fugledeOnClock_of_spectral_of_sq (hN ▸ card_sq_primeFactors_mul_prime_le (by norm_num) hq
    (card_primeFactors_pow_mul_pow_le Nat.prime_two Nat.prime_three 2 2)) fun A B hA h => ?_
  have hq0 := hq.pos
  by_cases h3k : 3 ∣ A.card
  swap
  · exact exists_isTiling_of_not_dvd_card_pow (p := 3) (e := 2) (b := 2 ^ 2 * q) (by lia)
      Nat.prime_three (by norm_num) (Nat.Coprime.mul_right (by norm_num) h3q)
      (fugledeOnClock_of_card_primeFactors_le_two (by
        simpa using card_primeFactors_pow_mul_pow_le Nat.prime_two hq 2 1)) hA h h3k
  by_cases hqk : q ∣ A.card
  swap
  · have : NeZero (2 ^ 2 * 3 ^ 2) := ⟨by norm_num⟩
    exact exists_isTiling_of_not_dvd_card_pow (p := q) (e := 1) (b := 2 ^ 2 * 3 ^ 2) (by lia)
      hq (by lia) (Nat.Coprime.mul_right (h2q.symm.pow_right 2) (h3q.symm.pow_right 2))
      (fugledeOnClock_of_card_primeFactors_le_two
        (card_primeFactors_pow_mul_pow_le Nat.prime_two Nat.prime_three 2 2)) hA h hqk
  obtain ⟨m, hm⟩ := h3q.mul_dvd_of_dvd_of_dvd h3k hqk
  by_cases h4 : 2 ^ 2 * q ∣ A.card
  · exact exists_isTiling_of_dvd_card_of_eq (p := 3) (k := 2) (r := 2 ^ 2 * q) (by lia)
      Nat.prime_three (by lia) (Nat.Coprime.mul_right (by norm_num) h3q) hA h h4
  by_cases h9 : 3 ^ 2 * q ∣ A.card
  · exact exists_isTiling_of_dvd_card_of_eq (p := 2) (k := 2) (r := 3 ^ 2 * q) (by lia)
      Nat.prime_two (by lia) (Nat.Coprime.mul_right (by norm_num) h2q) hA h h9
  have hm4 : ¬ 4 ∣ m := fun ⟨u, hu⟩ => h4 ⟨3 * u, by rw [hm, hu]; ring⟩
  have hm3 : ¬ 3 ∣ m := fun ⟨u, hu⟩ => h9 ⟨u, by rw [hm, hu]; ring⟩
  have hm0 : m ≠ 0 := fun h0 => hA.card_pos.ne' (by rw [hm, h0, mul_zero])
  -- a class modulo `4 q` holds at most 3 onsets
  have hle := card_le_of_not_pow_dvd (p := 3) (k := 2) (r := 2 ^ 2 * q) (v := 1) (by lia)
    Nat.prime_three (by positivity) (Nat.Coprime.mul_right (by norm_num) h3q) h
    fun hd => h9 ((h3q.pow_left 2).mul_dvd_of_dvd_of_dvd hd hqk)
  rw [← h.card_eq, hm, show 3 ^ 1 * (2 ^ 2 * q) = 3 * q * 4 by ring] at hle
  have hle := Nat.le_of_mul_le_mul_left hle (by positivity)
  obtain rfl | rfl : m = 1 ∨ m = 2 := by lia
  · have hN' : N = 2 ^ 2 * (3 ^ (1 + 1) * q) := by lia
    subst hN'
    exact exists_isTiling_of_card_eq_pow_mul (e := 2) (p := 3) (n := 1) Nat.prime_three hq
      (by norm_num) hq3 h (by rw [hm]; ring)
  · refine exists_isTiling_of_twoDigits_of_eq (p := 3) (b := 2 ^ 2 * q) (c := 2 * q) (by lia)
      (Nat.Coprime.mul_right (by norm_num) h3q) (by norm_num) h (by rw [hm]; ring) ?_ (by lia)
      (complement_pow_mul (p := 2) (a := 2) (r := q) (j := 1) rfl Nat.prime_two
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).1 h2q) (by norm_num) |> fun hD => by
          simpa [mul_comm] using hD)
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).1
      (Nat.Coprime.mul_right (by norm_num) h3q)

/-- **Fuglede's conjecture on 180 pulses.** -/
theorem fugledeOnClock_oneHundredEighty : FugledeOnClock 180 :=
  fugledeOnClock_thirtySix_mul_prime (q := 5) (by norm_num) Nat.prime_five (by norm_num)

/-- **Fuglede's conjecture on 252 pulses.** -/
theorem fugledeOnClock_twoHundredFiftyTwo : FugledeOnClock 252 :=
  fugledeOnClock_thirtySix_mul_prime (q := 7) (by norm_num) (by decide) (by norm_num)

end TilingCanons
