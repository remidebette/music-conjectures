module

public import KnownResultsPaperLib.Combinatorics.Additive.CovenMeyerowitzConjecture
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSaturatedPower
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralTwoPowOddPrimeSq

/-!
# Spectral sets on `4 · q² · r²` pulses tile: 900, 1764, …

For odd primes `q < r`, all the nonempty rhythms of `4 · q² · r²` pulses with one spectrum have a tiling
complement in common (`TilingCanons.hasCommonComplements_four_mul_prime_sq_mul_prime_sq`). So a
spectral rhythm of 900 pulses tiles.

**The proof**, by the number `k` of frequencies of the spectrum:

1. `q` or `r` does not divide `k`: that prime is removed, and two primes are left.
2. `k = r ^ w · q m` with `4 q < r m`: the digits in base `r` are erased (`SpectralDigitTiling.lean`).
   So let `r m ≤ 4 q`; then `m ≤ 3`, and `q` does not divide `m`.
3. `w = 1`. One digit is kept in base `r` (`SpectralOneDigit.lean`), which leaves `4 q² r` pulses: for
   `m = 1` they are done in `SpectralTwoPowOddPrimeSq.lean`, and for `m = 3` the digits in base `q` are
   erased. For `m = 2` the size is `2 q r` (`SpectralThreePrimeSize.lean`).
4. `w ≥ 2`. The digits in base `q` are erased, as `4 r² < q · r ^ w m`, but for `q = 3`, `k = 3 r²`: that
   size is in `SpectralSaturatedPower.lean`.

**The other direction**, tile ⇒ spectral, holds for every length (`CovenMeyerowitzConjecture.lean`). So Fuglede's
conjecture holds on these lengths (`fugledeOnClock_four_mul_prime_sq_mul_prime_sq`, `fugledeOnClock_nineHundred`).

**Sources.** The common complements for `(p q r)²` pulses, for any three primes: the Lean project
`Er1c0v0/fuglede-cyclic-lean` (`Fuglede.common_unitary`), whose division into sizes for `p = 2` is
followed for `m = 3` and for `3 r²`. The steps are those of the files named above.
-/

@[expose] public section

namespace TilingCanons

open ZMod

/-- **`4 · q² · r²` pulses have common complements**, for odd primes `q < r`. -/
theorem hasCommonComplements_four_mul_prime_sq_mul_prime_sq {q r : ℕ} (hq : q.Prime)
    (hr : r.Prime) (hq2 : q ≠ 2) (hqr : q < r) : HasCommonComplements (2 ^ 2 * (q ^ 2 * r ^ 2)) := by
  intro _ Λ
  have hq0 := hq.pos
  have hr0 := hr.pos
  have hq3 : 3 ≤ q := by have := hq.two_le; lia
  have hr2 : r ≠ 2 := by lia
  have hr5 : 5 ≤ r := by
    by_contra! h
    obtain rfl : r = 4 := by lia
    exact absurd hr (by decide)
  have c2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 hq2.symm
  have c2r : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).2 hr2.symm
  have cqr : q.Coprime r := (Nat.coprime_primes hq hr).2 hqr.ne
  have cr : r.Coprime (2 ^ 2 * q ^ 2) := (c2r.symm.pow_right 2).mul_right (cqr.symm.pow_right 2)
  have cq : q.Coprime (2 ^ 2 * r ^ 2) := (c2q.symm.pow_right 2).mul_right (cqr.pow_right 2)
  have : NeZero (2 ^ 2 * q ^ 2) := ⟨by positivity⟩
  have : NeZero (2 ^ 2 * r ^ 2) := ⟨by positivity⟩
  have hFq : HasCommonComplements (2 ^ 2 * q ^ 2) := hasCommonComplements_of_card_primeFactors_le_two
    (card_primeFactors_pow_mul_pow_le Nat.prime_two hq 2 2)
  have hFr : HasCommonComplements (2 ^ 2 * r ^ 2) := hasCommonComplements_of_card_primeFactors_le_two
    (card_primeFactors_pow_mul_pow_le Nat.prime_two hr 2 2)
  by_cases hqd : q ∣ Λ.card
  swap
  · exact HasCommonComplements.hasCommonComplement_of_not_dvd_card hFr (p := q) (e := 2) (by ring)
      hq hq2 cq hqd
  by_cases hrd : r ∣ Λ.card
  swap
  · exact HasCommonComplements.hasCommonComplement_of_not_dvd_card hFq (p := r) (e := 2) (by ring)
      hr hr2 cr hrd
  by_cases hk0 : Λ.card = 0
  · exact hasCommonComplement_of_imp fun A hA h => absurd (h.card_eq.trans hk0) hA.card_ne_zero
  obtain ⟨w, c, hrc, hc⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0 r hr.ne_one
  obtain ⟨m, rfl⟩ : q ∣ c := (cqr.pow_right w).dvd_of_dvd_mul_left (hc ▸ hqd)
  have hw0 : w ≠ 0 := fun h0 => by
    rw [h0, pow_zero, one_mul] at hc
    exact hrc (hc ▸ hrd)
  have hm0 : m ≠ 0 := fun h0 => hrc (by simp [h0])
  by_cases hbig : 4 * q < r * m
  · refine hasCommonComplement_of_card_eq_pow_mul (p := r) (a := 2) (b := 2 ^ 2 * q ^ 2) (by ring) hr
      hr2 cr hFq hc hrc ?_
    calc 2 ^ 2 * q ^ 2 = 4 * q * q := by ring
      _ < r * m * q := Nat.mul_lt_mul_of_pos_right hbig hq0
      _ = r * (q * m) := by ring
  have hm4 : m < 4 := Nat.lt_of_mul_lt_mul_left (a := r) (by lia)
  have hqm : ¬ q ∣ m := fun hd => by
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd
    obtain rfl : m = 3 := by lia
    lia
  by_cases hw1 : w = 1
  · subst hw1
    rw [pow_one] at hc
    obtain rfl | rfl | rfl : m = 1 ∨ m = 2 ∨ m = 3 := by lia
    · refine hasCommonComplement_of_card_eq_mul_prime (p := r) (a := 2) (b := 2 ^ 2 * q ^ 2) (c := q)
        (by ring) hr hr2 two_ne_zero cr ((hr.coprime_iff_not_dvd).1 cqr.symm) (fun s hs hd => ?_)
        (fun Λ _ => ?_) (hc.trans (by ring))
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hs hq).1 hd
        exact lt_mul_of_one_lt_left hq0 hr.one_lt
      · exact HasCommonComplements.of_eq (hasCommonComplements_pow_two_mul_prime_mul_prime_sq (a := 2)
          hr hq hr2 hq2 hqr.ne' (by lia)) (by ring) Λ
    · exact hasCommonComplement_of_card_eq_mul_mul (p := 2) (q := q) (r := r) (a := 2) (b := 2)
        (c := 2) (by ring) Nat.prime_two hq hr (by lia) hqr two_ne_zero two_ne_zero
        (hc.trans (by ring))
    · refine hasCommonComplement_of_card_eq_mul_prime (p := r) (a := 2) (b := 2 ^ 2 * q ^ 2)
        (c := q * 3) (by ring) hr hr2 two_ne_zero cr hrc (fun s hs hd => ?_)
        (fun Λ hΛ => ?_) (hc.trans (by ring))
      · rcases hs.dvd_mul.1 hd with h | h
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq hs hq).1 h
          rw [mul_comm]
          exact Nat.mul_lt_mul_of_pos_right (by lia) hq0
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).1 h
          exact Nat.mul_lt_mul_of_pos_right hqr (by norm_num)
      · have : NeZero (2 ^ 2 * r) := ⟨by positivity⟩
        refine hasCommonComplement_of_card_eq_pow_mul (p := q) (a := 2) (v := 1) (b := 2 ^ 2 * r)
          (c := r * 3) (by ring) hq hq2 ((c2q.symm.pow_right 2).mul_right cqr)
          (hasCommonComplements_of_card_primeFactors_le_two
            (by simpa using card_primeFactors_pow_mul_pow_le Nat.prime_two hr 2 1))
          (hΛ.trans (by ring)) (fun hd => (hq.dvd_mul.1 hd).elim
            ((hq.coprime_iff_not_dvd).1 cqr) hqm) ?_
        calc 2 ^ 2 * r < 9 * r := Nat.mul_lt_mul_of_pos_right (by norm_num) hr0
          _ = 3 * (r * 3) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hq3
  by_cases hlast : w = 2 ∧ q = 3 ∧ m = 1
  · obtain ⟨rfl, rfl, rfl⟩ := hlast
    exact hasCommonComplement_of_card_eq_prime_mul_pow (n := 2) rfl Nat.prime_two hq hr (by lia)
      (by lia) hqr (hc.trans (by ring))
  refine hasCommonComplement_of_card_eq_pow_mul (p := q) (a := 2) (v := 1) (b := 2 ^ 2 * r ^ 2)
    (c := r ^ w * m) (by ring) hq hq2 cq hFr (hc.trans (by ring)) (fun hd => (hq.dvd_mul.1 hd).elim
      (fun h => (hq.coprime_iff_not_dvd).1 cqr (hq.dvd_of_dvd_pow h)) hqm) ?_
  obtain ⟨t, rfl⟩ : ∃ t, w = t + 2 := ⟨w - 2, by lia⟩
  have h4 : 4 < q * (r ^ t * m) := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [pow_zero, one_mul]
      by_cases hm1 : m = 1
      · subst hm1
        have : q ≠ 4 := fun h => absurd (h ▸ hq) (by decide)
        lia
      · calc 4 < 3 * 2 := by norm_num
          _ ≤ _ := Nat.mul_le_mul hq3 (by lia)
    · calc 4 < 3 * (5 * 1) := by norm_num
        _ ≤ _ := Nat.mul_le_mul hq3 (Nat.mul_le_mul
          (hr5.trans (Nat.le_self_pow ht.ne' r)) (Nat.pos_of_ne_zero hm0))
  calc 2 ^ 2 * r ^ 2 = 4 * r ^ 2 := by ring
    _ < q * (r ^ t * m) * r ^ 2 := Nat.mul_lt_mul_of_pos_right h4 (by positivity)
    _ = _ := by ring

/-- **Fuglede's conjecture on `4 · q² · r²` pulses**, for odd primes `q < r`: a nonempty rhythm tiles exactly
when it is spectral. -/
theorem fugledeOnClock_four_mul_prime_sq_mul_prime_sq {q r : ℕ}
    [NeZero (2 ^ 2 * (q ^ 2 * r ^ 2))] (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hqr : q < r) :
    FugledeOnClock (2 ^ 2 * (q ^ 2 * r ^ 2)) := by
  refine fun A hA => ⟨fun ⟨_, h⟩ => (isSpectral_of_isTiling h).1, fun h => ?_⟩
  obtain ⟨B, hB⟩ := ZMod.isSpectral_iff.1 ((isSpectral_iff_zmod_isSpectral A).1 h)
  exact (hasCommonComplements_four_mul_prime_sq_mul_prime_sq hq hr hq2 hqr B).exists_isTiling hA hB

/-- **900 pulses have common complements**: in particular a spectral rhythm of 900 pulses tiles. -/
theorem hasCommonComplements_nineHundred : HasCommonComplements 900 :=
  HasCommonComplements.of_eq (hasCommonComplements_four_mul_prime_sq_mul_prime_sq Nat.prime_three
    Nat.prime_five (by norm_num) (by norm_num)) (by norm_num)

/-- **Fuglede's conjecture on 900 pulses**: a nonempty rhythm tiles exactly when it is spectral. -/
theorem fugledeOnClock_nineHundred : FugledeOnClock 900 :=
  fugledeOnClock_four_mul_prime_sq_mul_prime_sq (q := 3) (r := 5) Nat.prime_three Nat.prime_five
    (by norm_num) (by norm_num)

end TilingCanons
