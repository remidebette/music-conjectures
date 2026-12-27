module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralOneHundredEighty
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralTwoHundredSeventyTree

/-!
# Fuglede's conjecture on 270 pulses

A nonempty rhythm of the cycle of `270 = 2 · 3³ · 5` pulses tiles it if and only if it is spectral
(`TilingCanons.fugledeOnClock_twoHundredSeventy`).

**Sources.** 270 has the form `p ^ n q r`: T. Zhang, *A group ring approach to Fuglede's conjecture
in cyclic groups*, Combinatorica 44 (2024) 393-416, Theorem 1.2, p. 2 of arXiv:2210.15174v2; also
A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*, preprint,
doi:10.5281/zenodo.25109611, Theorem A p. 1. The proof here is another one.

**The proof.** On `54 q` pulses, for a prime `q > 3`, the general steps of the files
`Spectral*.lean` settle every size but `3 q` (`fugledeOnClock_fiftyFour_mul_prime`). The 15 onsets
on 270 pulses are settled by the numbers of pairs of each order, in 158 cases
(`SpectralPairTree.lean`, with the tree of `SpectralTwoHundredSeventyTree.lean`).
-/

@[expose] public section

namespace TilingCanons

open ZMod

/-- **Fuglede's conjecture on `54 q` pulses**, `q > 3` a prime, given the size `3 q`. -/
theorem fugledeOnClock_fiftyFour_mul_prime {N q : ℕ} [NeZero N] (hN : N = 54 * q) (hq : q.Prime)
    (hq3 : 3 < q) (h3q : ∀ {A B : Finset (ZMod N)}, ZMod.IsSpectralPair A B → A.card = 3 * q →
      ∃ C, IsTiling A C) : FugledeOnClock N := by
  have hq0 := hq.pos
  have c2 : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 (by lia)
  have c3 : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).2 (by lia)
  intro A hA
  constructor
  · rintro ⟨B, hB⟩
    refine (isSpectral_of_isTiling_of_card_sq_primeFactors_le_two ?_ hB).1
    rw [hN]
    exact card_sq_primeFactors_mul_prime_le (by norm_num) hq
      (card_primeFactors_pow_mul_pow_le Nat.prime_two Nat.prime_three 1 3)
  · intro hs
    obtain ⟨B, h⟩ := ZMod.isSpectral_iff.1 ((isSpectral_iff_zmod_isSpectral A).1 hs)
    by_cases h3 : 3 ∣ A.card
    swap
    · have : NeZero (2 * q) := ⟨by positivity⟩
      exact exists_isTiling_of_not_dvd_card_pow (p := 3) (e := 3) (b := 2 * q) (by lia)
        Nat.prime_three (by norm_num) (Nat.Coprime.mul_right (by norm_num) c3)
        (fugledeOnClock_of_card_primeFactors_le_two (by
          simpa using card_primeFactors_pow_mul_pow_le Nat.prime_two hq 1 1)) hA h h3
    by_cases hqA : q ∣ A.card
    swap
    · have : NeZero (2 * 3 ^ 3) := ⟨by norm_num⟩
      exact exists_isTiling_of_not_dvd_card_pow (p := q) (e := 1) (b := 2 * 3 ^ 3) (by lia)
        hq (by lia) (Nat.Coprime.mul_right c2.symm (c3.symm.pow_right 3))
        (fugledeOnClock_of_card_primeFactors_le_two (by decide +kernel)) hA h hqA
    by_cases h2 : 2 ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := 3) (k := 3) (r := 2 * q) (by lia)
        Nat.prime_three (by positivity) (Nat.Coprime.mul_right (by norm_num) c3) hA h
        (c2.mul_dvd_of_dvd_of_dvd h2 hqA)
    obtain ⟨m, hm⟩ := c3.mul_dvd_of_dvd_of_dvd h3 hqA
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => hA.card_pos.ne' (by rw [hm, h0, mul_zero])
    have hm2 : ¬ 2 ∣ m := fun h => h2 (hm ▸ h.mul_left _)
    have hle := card_le_of_not_dvd (p := 2) (k := 1) (r := 3 ^ 3 * q) (by lia) Nat.prime_two
      (by positivity) (Nat.Coprime.mul_right (by norm_num) c2) h h2
    rw [← h.card_eq, hm, show 3 ^ 3 * q = 3 * q * 9 by ring] at hle
    have hm9 := Nat.le_of_mul_le_mul_left hle (by positivity)
    by_cases h9 : 9 ∣ A.card
    · by_cases h27 : 27 ∣ A.card
      · exact exists_isTiling_of_dvd_card_of_eq (p := 2) (k := 1) (r := 3 ^ 3 * q) (by lia)
          Nat.prime_two (by positivity) (Nat.Coprime.mul_right (by norm_num) c2) hA h
          ((c3.pow_left 3).mul_dvd_of_dvd_of_dvd h27 hqA)
      · have hm3 : 3 ∣ m := by
          rw [hm, show 9 = 3 * 3 from rfl, mul_assoc] at h9
          exact c3.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (by norm_num) h9)
        have hm9' : m ≠ 9 := fun h0 => h27 ⟨q, by rw [hm, h0]; ring⟩
        obtain rfl : m = 3 := by lia
        have hN' : N = 2 ^ 1 * (3 ^ (2 + 1) * q) := by lia
        subst hN'
        exact exists_isTiling_of_card_eq_pow_mul (e := 1) (p := 3) (n := 2) (q := q)
          Nat.prime_three hq (by norm_num) hq3 h (by rw [hm]; ring)
    · -- a class modulo `2 q` holds at most 3 onsets
      have h6 := card_le_of_not_pow_dvd (p := 3) (k := 3) (r := 2 * q) (v := 1) (by lia)
        Nat.prime_three (by positivity) (Nat.Coprime.mul_right (by norm_num) c3) h h9
      rw [← h.card_eq, hm, show 3 ^ 1 * (2 * q) = 3 * q * 2 by ring] at h6
      have h6 := Nat.le_of_mul_le_mul_left h6 (by positivity)
      obtain rfl : m = 1 := by lia
      exact h3q h (by rw [hm, mul_one])

/-- **15 onsets on 270 pulses.** A spectral rhythm of 15 onsets on 270 pulses tiles. -/
theorem exists_isTiling_of_card_eq_fifteen {A B : Finset (ZMod 270)} (h : ZMod.IsSpectralPair A B)
    (hA : A.card = 15) : ∃ C, IsTiling A C :=
  have : NeZero TwoHundredSeventy.cycle.n := ⟨by decide⟩
  TwoHundredSeventy.cycle.exists_isTiling_of_check TwoHundredSeventy.cycle_valid TwoHundredSeventy.data_compiled
    TwoHundredSeventy.tree_check h hA

/-- **Fuglede's conjecture on 270 pulses.** -/
theorem fugledeOnClock_twoHundredSeventy : FugledeOnClock 270 :=
  fugledeOnClock_fiftyFour_mul_prime (q := 5) (by norm_num) (by decide) (by norm_num) exists_isTiling_of_card_eq_fifteen

end TilingCanons
