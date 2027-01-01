module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPrimePowMulSquarefree
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralTwoPowOddPrimeSq
public import MusicConjectures.Metre.PairSteps.TenEighty
public import MusicConjectures.Metre.PairSteps.TenHundredEight
public import MusicConjectures.Metre.PairSteps.TwelveSixty
import Mathlib.Tactic.NormNum.Prime

/-!
# Fuglede's conjecture on 1008, 1080 and 1260 pulses

A nonempty rhythm on 1008, 1080 or 1260 pulses tiles if and only if it is spectral
(`TilingCanons.fugledeOnClock_tenHundredEight`, `fugledeOnClock_tenHundredEighty`,
`fugledeOnClock_twelveHundredSixty`).

**The proof.** The general steps of the known results settle all the sizes of a spectral rhythm but one:

* 84 onsets on `1008 = 2⁴ · 7 · 3²` pulses. The same steps leave `12 p` onsets on `2⁴ · p · 3²` pulses for each prime
  `p ≥ 5` (`TilingCanons.exists_isTiling_of_card_ne_twelve_mul`); for `p = 5` those are the 60 onsets on 720 pulses of
  `SevenTwenty/`;
* 90 onsets on `1080 = 2³ · 5 · 3³` pulses;
* 105 onsets on `1260 = 2² · 3² · 5 · 7` pulses.

For that size, inequalities between the numbers of differences of each order leave no choice of the orders that occur.
The proof is a list of contradictions that use the ones before (`SpectralPairSteps.lean`); the lists are in `PairSteps/`
and the kernel checks them.

**Sources.** The general steps are those of the files imported, which credit A. Uyar (doi:10.5281/zenodo.25109611,
preprint, Lemma 1 p. 4, §§3-4 pp. 5-8) and the Lean project `Er1c0v0/fuglede-cyclic-lean`. These three lengths were not
found in the sources we checked (`notes/problems/fuglede-literature.md`).
-/

@[expose] public section

namespace TilingCanons

open ZMod

/-! ### The size that is left -/

/-- 84 onsets on 1008 pulses. -/
theorem exists_isTiling_of_card_eq_eightyFour {A B : Finset (ZMod 1008)} (h : ZMod.IsSpectralPair A B)
    (hA : A.card = 84) : ∃ C, IsTiling A C :=
  have : NeZero PairSteps.TenHundredEight.cycle.n := ⟨by decide⟩
  PairSteps.exists_isTiling_of_check PairSteps.TenHundredEight.cycle_valid
    PairSteps.TenHundredEight.data_compiled PairSteps.TenHundredEight.steps_check
    PairSteps.TenHundredEight.mask_last h hA

/-- 90 onsets on 1080 pulses. -/
theorem exists_isTiling_of_card_eq_ninety {A B : Finset (ZMod 1080)} (h : ZMod.IsSpectralPair A B)
    (hA : A.card = 90) : ∃ C, IsTiling A C :=
  have : NeZero PairSteps.TenEighty.cycle.n := ⟨by decide⟩
  PairSteps.exists_isTiling_of_check PairSteps.TenEighty.cycle_valid PairSteps.TenEighty.data_compiled
    PairSteps.TenEighty.steps_check PairSteps.TenEighty.mask_last h hA

/-- 105 onsets on 1260 pulses. -/
theorem exists_isTiling_of_card_eq_oneHundredFive {A B : Finset (ZMod 1260)} (h : ZMod.IsSpectralPair A B)
    (hA : A.card = 105) : ∃ C, IsTiling A C :=
  have : NeZero PairSteps.TwelveSixty.cycle.n := ⟨by decide⟩
  PairSteps.exists_isTiling_of_check PairSteps.TwelveSixty.cycle_valid PairSteps.TwelveSixty.data_compiled
    PairSteps.TwelveSixty.steps_check PairSteps.TwelveSixty.mask_last h hA

/-! ### The other sizes -/

/-- On `2⁴ · p · 3²` pulses, `p ≥ 5` prime, the spectral rhythms of a size other than `12 p` tile. -/
theorem exists_isTiling_of_card_ne_twelve_mul {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) [NeZero (2 ^ 4 * p * 3 ^ 2)]
    {A B : Finset (ZMod (2 ^ 4 * p * 3 ^ 2))} (hA0 : A.Nonempty) (h : ZMod.IsSpectralPair A B)
    (hA : A.card ≠ 12 * p) : ∃ C, IsTiling A C := by
  have c2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (by lia)
  refine HasCommonComplement.exists_isTiling (hasCommonComplement_of_forall_size hp
    Nat.prime_three (by lia) (by norm_num) (by lia) fun v m hv0 hv hm0 hm hc => ?_) hA0 h
  obtain rfl : v = 1 := by lia
  have hm5 : m ≤ 5 := by lia
  have hB : B.card = A.card := h.card_eq.symm
  interval_cases m
  · exact absurd rfl hm0
  · exact hasCommonComplement_of_card_eq_prime_mul_prime hp Nat.prime_three
      (by lia) (by norm_num) (by lia) (by norm_num) (by rw [hc]; ring)
  · exact hasCommonComplement_of_card_eq_mul_mul (p := 2) (q := 3) (r := p) (a := 4) (b := 2)
      (c := 1) (by ring) Nat.prime_two Nat.prime_three hp (by norm_num) (by lia)
      (by norm_num) (by norm_num) (by rw [hc]; ring)
  · exact hasCommonComplement_of_dvd_card (p := 2) (a := 4) (r := p * 9) (by ring) Nat.prime_two
      (c2p.mul_right (by norm_num)) (dvd_of_eq (by rw [hc]; ring))
  · exact absurd (hB.symm.trans (hc.trans (by ring))) hA
  · -- `15 p` onsets are more than the classes modulo `9 p`
    exfalso
    have hle := card_le_of_not_pow_dvd (p := 2) (k := 4) (r := p * 9) (v := 0) (by ring) Nat.prime_two
      (by lia) (c2p.mul_right (by norm_num)) h (by
        rw [← hB, hc, zero_add, pow_one]
        exact fun hd => by
          have := (Nat.Coprime.dvd_mul_left (c2p.mul_right (by norm_num : Nat.Coprime 2 (3 ^ 1)))).1 hd
          lia)
    lia

/-- On `2³ · 5 · 3³` pulses, the spectral rhythms of a size other than 90 tile. -/
theorem exists_isTiling_of_card_ne_ninety {A B : Finset (ZMod (2 ^ 3 * 5 * 3 ^ 3))} (hA0 : A.Nonempty)
    (h : ZMod.IsSpectralPair A B) (hA : A.card ≠ 90) : ∃ C, IsTiling A C := by
  refine HasCommonComplement.exists_isTiling (hasCommonComplement_of_forall_size Nat.prime_five
    Nat.prime_three (by norm_num) (by norm_num) (by norm_num) fun v m hv0 hv hm0 hm hc => ?_) hA0 h
  have hB : B.card = A.card := h.card_eq.symm
  have hv2 : v = 1 ∨ v = 2 := by lia
  have hm2 : m = 1 ∨ m = 2 := by lia
  obtain rfl | rfl := hv2 <;> obtain rfl | rfl := hm2
  · exact hasCommonComplement_of_card_eq_prime_mul_prime Nat.prime_five Nat.prime_three
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · exact hasCommonComplement_of_card_eq_mul_mul (p := 2) (q := 3) (r := 5) (a := 3) (b := 3)
      (c := 1) (by norm_num) Nat.prime_two Nat.prime_three Nat.prime_five (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [hc]; norm_num)
  · exact hasCommonComplement_of_card_eq_prime_mul_prime_pow (n := 2) Nat.prime_five Nat.prime_three
      (by norm_num) (by norm_num) (by norm_num) hc
  · exact absurd (hB.symm.trans hc) hA

/-- On 1260 pulses, the spectral rhythms of a size other than 105 tile. -/
theorem exists_isTiling_of_card_ne_oneHundredFive {A B : Finset (ZMod 1260)} (hA0 : A.Nonempty)
    (h : ZMod.IsSpectralPair A B) (hA : A.card ≠ 105) : ∃ C, IsTiling A C := by
  have hB : B.card = A.card := h.card_eq.symm
  have hB0 : 0 < B.card := hB ▸ hA0.card_pos
  refine HasCommonComplement.exists_isTiling (Λ := B) ?_ hA0 h
  have : NeZero (2 ^ 2 * 5 * 3 ^ 2) := ⟨by norm_num⟩
  have : NeZero (2 ^ 2 * 7 * 3 ^ 2) := ⟨by norm_num⟩
  have : NeZero (2 ^ 2 * 35) := ⟨by norm_num⟩
  have h252 : HasCommonComplements (2 ^ 2 * 7 * 3 ^ 2) :=
    hasCommonComplements_pow_two_mul_prime_mul_prime_sq (by norm_num) Nat.prime_three (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h180 : HasCommonComplements (2 ^ 2 * 5 * 3 ^ 2) :=
    hasCommonComplements_pow_two_mul_prime_mul_prime_sq Nat.prime_five Nat.prime_three (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h140 : HasCommonComplements (2 ^ 2 * 35) :=
    hasCommonComplements_prime_pow_mul_of_squarefree Nat.prime_two 2 (by decide +kernel) (by norm_num)
  by_cases h5 : 5 ∣ B.card
  swap
  · exact h252.hasCommonComplement_of_not_dvd_card (p := 5) (e := 1) (by norm_num) Nat.prime_five
      (by norm_num) (by norm_num) h5
  by_cases h7 : 7 ∣ B.card
  swap
  · exact h180.hasCommonComplement_of_not_dvd_card (p := 7) (e := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h7
  by_cases h3 : 3 ∣ B.card
  swap
  · exact h140.hasCommonComplement_of_not_dvd_card (p := 3) (e := 2) (by norm_num) Nat.prime_three
      (by norm_num) (by norm_num) h3
  by_cases h9 : 9 ∣ B.card
  · exact hasCommonComplement_of_dvd_card (p := 2) (a := 2) (r := 315) (by norm_num) Nat.prime_two
      (by norm_num) (by lia)
  by_cases h4 : 4 ∣ B.card
  · exact hasCommonComplement_of_dvd_card (p := 3) (a := 2) (r := 140) (by norm_num) Nat.prime_three
      (by norm_num) (by lia)
  -- 105 and 210 onsets are left
  have h1 := card_le_of_not_pow_dvd (p := 3) (k := 2) (r := 140) (v := 1) (by norm_num) Nat.prime_three
    (by norm_num) (by norm_num) h (by rw [← hB]; exact h9)
  have h210 : B.card = 210 := by
    by_cases h2 : 2 ∣ B.card
    · lia
    · have h1 := card_le_of_not_pow_dvd (p := 2) (k := 2) (r := 315) (v := 0) (by norm_num) Nat.prime_two
        (by norm_num) (by norm_num) h (by rw [← hB]; exact h2)
      lia
  exact hasCommonComplement_of_card_eq_pow_mul (p := 3) (a := 2) (b := 2 ^ 2 * 35) (v := 1) (c := 70)
    (by norm_num) Nat.prime_three (by norm_num) (by norm_num) h140 (by rw [h210]; norm_num) (by norm_num)
    (by norm_num)

/-! ### The three lengths -/

/-- **Fuglede's conjecture on 1008 pulses.** -/
theorem fugledeOnClock_tenHundredEight : FugledeOnClock 1008 := by
  refine fugledeOnClock_of_spectral_of_sq ?_ fun A B hA0 h => ?_
  · exact card_sq_primeFactors_pow_two_mul_prime_mul_prime_pow_le (a := 4) (p := 7) (q := 3) (b := 2)
      (by norm_num) Nat.prime_three
  · by_cases hA : A.card = 84
    · exact exists_isTiling_of_card_eq_eightyFour h hA
    · exact exists_isTiling_of_card_ne_twelve_mul (p := 7) (A := A) (B := B) (by norm_num) (by norm_num) hA0 h hA

/-- **Fuglede's conjecture on 1080 pulses.** -/
theorem fugledeOnClock_tenHundredEighty : FugledeOnClock 1080 := by
  refine fugledeOnClock_of_spectral_of_sq ?_ fun A B hA0 h => ?_
  · exact card_sq_primeFactors_pow_two_mul_prime_mul_prime_pow_le (a := 3) (p := 5) (q := 3) (b := 3)
      Nat.prime_five Nat.prime_three
  · by_cases hA : A.card = 90
    · exact exists_isTiling_of_card_eq_ninety h hA
    · exact exists_isTiling_of_card_ne_ninety (A := A) (B := B) hA0 h hA

/-- **Fuglede's conjecture on 1260 pulses.** -/
theorem fugledeOnClock_twelveHundredSixty : FugledeOnClock 1260 := by
  refine fugledeOnClock_of_spectral_of_sq ?_ fun A B hA0 h => ?_
  · exact card_sq_primeFactors_pow_mul_pow_mul_le (p := 3) (q := 2) (m := 35) Nat.prime_three Nat.prime_two 2 2
      (by decide +kernel)
  · by_cases hA : A.card = 105
    · exact exists_isTiling_of_card_eq_oneHundredFive h hA
    · exact exists_isTiling_of_card_ne_oneHundredFive hA0 h hA

end TilingCanons
