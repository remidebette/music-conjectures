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

More is proved: all the rhythms with one spectrum have a tiling complement in common
(`TilingCanons.hasCommonComplements_thirtySix_mul_prime`, in the sense of
`SpectralSharedComplement.lean`).

**The proof**, by the number `k` of frequencies of a spectrum:

1. 3 or `q` does not divide `k`: that prime is removed, and two primes are left.
2. `9 q` divides `k`: the classes modulo that cofactor.
3. `k = 3 q`: the size is odd, and an order is missing among the differences, so the rhythms tile
   (`SpectralOddSize.lean`). The same holds for `9 q` onsets on `108 q` pulses, and the two together
   give a common complement (`hasCommonComplement_of_isTiling`).
4. The other sizes are `3 c` with `c ≥ 2 q` prime to 3: one base-3 digit is erased
   (`SpectralTwoDigitsTiling.lean`).

**Sources.** Lean proofs for these orders exist elsewhere: `asim-v/fuglede-z180-formal` (180) and
`kbtit25/fuglede-zp2q2r-lean` (`p² q² r`); nothing is taken from them. Steps 1 and 4 follow
A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*, preprint (not
refereed), doi:10.5281/zenodo.25109611, Lemma 1 p. 4 and §§3-4 pp. 5-8; his theorems do not cover
180 and 252.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

/-- At most two primes are squared in `36 q`. -/
theorem card_sq_primeFactors_thirtySix_mul_prime_le {q : ℕ} (hq : q.Prime) :
    ((36 * q).primeFactors.filter fun t => t ^ 2 ∣ 36 * q).card ≤ 2 :=
  card_sq_primeFactors_mul_prime_le (by norm_num) hq
    (card_primeFactors_pow_mul_pow_le Nat.prime_two Nat.prime_three 2 2)

/-- **`36 q` pulses have common complements**, for a prime `q > 3`. -/
theorem hasCommonComplements_thirtySix_mul_prime {q : ℕ} (hq : q.Prime) (hq3 : 3 < q) :
    HasCommonComplements (36 * q) := by
  intro _ Λ
  have hq0 := hq.pos
  have : NeZero (2 ^ 2 * q) := ⟨by positivity⟩
  have : NeZero (2 ^ 2 * 3 ^ 2) := ⟨by norm_num⟩
  have h2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 (by lia)
  have h3q : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).2 (by lia)
  have h34 : Nat.Coprime 3 (2 ^ 2 * q) := Nat.Coprime.mul_right (by norm_num) h3q
  have hq36 : q.Coprime (2 ^ 2 * 3 ^ 2) := (h2q.symm.pow_right 2).mul_right (h3q.symm.pow_right 2)
  have hF : HasCommonComplements (2 ^ 2 * q) := hasCommonComplements_of_card_primeFactors_le_two
    (by simpa using card_primeFactors_pow_mul_pow_le Nat.prime_two hq 2 1)
  by_cases h3k : 3 ∣ Λ.card
  swap
  · exact HasCommonComplements.hasCommonComplement_of_not_dvd_card hF (p := 3) (e := 2) (by ring)
      Nat.prime_three (by norm_num) h34 h3k
  by_cases hqk : q ∣ Λ.card
  swap
  · exact HasCommonComplements.hasCommonComplement_of_not_dvd_card
      (hasCommonComplements_of_card_primeFactors_le_two
        (card_primeFactors_pow_mul_pow_le Nat.prime_two Nat.prime_three 2 2)) (p := q) (e := 1)
      (b := 2 ^ 2 * 3 ^ 2) (by ring) hq (by lia) hq36 hqk
  by_cases h9 : 3 ^ 2 ∣ Λ.card
  · exact hasCommonComplement_of_dvd_card (p := 2) (a := 2) (r := 3 ^ 2 * q) (by ring)
      Nat.prime_two (Nat.Coprime.mul_right (by norm_num) h2q)
      ((h3q.pow_left 2).mul_dvd_of_dvd_of_dvd h9 hqk)
  -- the size is `3 q m`, with `m` prime to 3
  obtain ⟨m, hm⟩ := h3q.mul_dvd_of_dvd_of_dvd h3k hqk
  have hm3 : ¬ 3 ∣ m := fun ⟨u, hu⟩ => h9 ⟨q * u, by rw [hm, hu]; ring⟩
  have hm0 : m ≠ 0 := fun h0 => hm3 (h0 ▸ dvd_zero 3)
  by_cases hm1 : m = 1
  · -- `3 q` onsets, and `9 q` onsets on `108 q` pulses
    rw [hm1, mul_one] at hm
    refine hasCommonComplement_of_isTiling (card_sq_primeFactors_thirtySix_mul_prime_le hq)
      (fun A _ h => ?_) fun p hp hp2 hpk _ L B _ hL h => ?_
    · have hN : 36 * q = 2 ^ 2 * (3 ^ (1 + 1) * q) := by ring
      generalize 36 * q = N at *
      subst hN
      exact exists_isTiling_of_card_eq_pow_mul Nat.prime_three hq (by norm_num) hq3 h
        (by rw [h.card_eq, hm]; ring)
    · obtain rfl : p = 3 := by
        rw [hm] at hpk
        rcases hp.dvd_mul.1 hpk with h1 | h1
        · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h1
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq).1 h1
          refine absurd ((Nat.dvd_of_mul_dvd_mul_right hq0 (sq p ▸ hp2)).trans
            (show 36 ∣ 2 ^ 2 * 3 ^ 2 by norm_num)) ((hq.coprime_iff_not_dvd).1 hq36)
      have hN : 3 * (36 * q) = 2 ^ 2 * (3 ^ (2 + 1) * q) := by ring
      generalize 3 * (36 * q) = N at *
      subst hN
      exact exists_isTiling_of_card_eq_pow_mul Nat.prime_three hq (by norm_num) hq3 h
        (by rw [hL, hm]; ring)
  · refine hasCommonComplement_of_twoDigits (p := 3) (b := 2 ^ 2 * q) (c := q * m) (by ring)
      Nat.prime_three (by norm_num) h34 hF (by rw [hm]; ring)
      (fun hd => (Nat.prime_three.dvd_mul.1 hd).elim
        ((Nat.prime_three.coprime_iff_not_dvd).1 h3q) hm3) ?_
    calc 2 ^ 2 * q < 6 * q := Nat.mul_lt_mul_of_pos_right (by norm_num) hq0
      _ ≤ 3 * m * q := Nat.mul_le_mul_right q (by lia)
      _ = 3 * (q * m) := by ring

/-- **Fuglede's conjecture on `36 q` pulses**, for a prime `q > 3`. -/
theorem fugledeOnClock_thirtySix_mul_prime {q : ℕ} [NeZero (36 * q)] (hq : q.Prime)
    (hq3 : 3 < q) : FugledeOnClock (36 * q) :=
  HasCommonComplements.fugledeOnClock (hasCommonComplements_thirtySix_mul_prime hq hq3)
    (card_sq_primeFactors_thirtySix_mul_prime_le hq)

/-- **Fuglede's conjecture on 180 pulses.** -/
theorem fugledeOnClock_oneHundredEighty : FugledeOnClock 180 :=
  fugledeOnClock_thirtySix_mul_prime (q := 5) Nat.prime_five (by norm_num)

/-- **Fuglede's conjecture on 252 pulses.** -/
theorem fugledeOnClock_twoHundredFiftyTwo : FugledeOnClock 252 :=
  fugledeOnClock_thirtySix_mul_prime (q := 7) (by decide) (by norm_num)

end TilingCanons
