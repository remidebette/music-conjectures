module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralTwoDigitsTiling

/-!
# Common complements on `p² q s` pulses, and Fuglede's conjecture on 90 pulses

* `TilingCanons.hasCommonComplements_prime_sq_mul_prime_mul_prime`: on `p² q s` pulses, for primes
  `s < p` and an odd prime `q` other than these, all the sets with one spectrum have a tiling
  complement in common.
* `TilingCanons.fugledeOnClock_ninety`: so on a pulse cycle of `90 = 2·3²·5` pulses, a nonempty
  rhythm tiles if and only if it is spectral.

**Sources.** `p^n q r`: T. Zhang, *A group ring approach to Fuglede's conjecture
in cyclic groups*, Combinatorica 44 (2024) 393-416, Theorem 1.2, p. 2 of arXiv:2210.15174v2. The
proof here follows instead A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n
q^a m*, preprint (not refereed), doi:10.5281/zenodo.25109611, §§3-4 pp. 5-8 (Proposition 7 pp.
7-8), for the sizes `p c` with `p ∤ c` and `b < p c` (`SpectralTwoDigitsTiling.lean`): on 90 pulses,
15 onsets (`p = 3`, `b = 10`). The other sizes follow from the removal of an odd prime and from the
classes modulo a cofactor (`SpectralSharedComplement.lean`).
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

/-- If `p ^ (v + 1)` does not divide the size of a spectral set, it has at most `p ^ v` elements for
each class modulo the cofactor of `p`. -/
theorem card_le_of_not_pow_dvd {N p k r v : ℕ} [NeZero N] (hN : N = p ^ k * r) (hp : p.Prime)
    (hr : 0 < r) (hpr : p.Coprime r) {A B : Finset (ZMod N)} (h : ZMod.IsSpectralPair A B)
    (hk : ¬ p ^ (v + 1) ∣ A.card) : B.card ≤ p ^ v * r := by
  subst hN
  have h0 : (levels p k A).card ≤ v := by
    by_contra h0
    exact hk ((pow_dvd_pow p (by lia)).trans (pow_card_levels_dvd hp (dvd_mul_right _ _) A))
  rw [card_eq_sum_class (dvd_mul_left _ _) B]
  refine (Finset.sum_le_sum fun y _ => (card_class_le hp hr hpr h y).trans
    (Nat.pow_le_pow_right hp.pos h0)).trans ?_
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

/-- A spectral set whose size is prime to `p` has at most as many elements as the cofactor. -/
theorem card_le_of_not_dvd {N p k r : ℕ} [NeZero N] (hN : N = p ^ k * r) (hp : p.Prime)
    (hr : 0 < r) (hpr : p.Coprime r) {A B : Finset (ZMod N)} (h : ZMod.IsSpectralPair A B)
    (hk : ¬ p ∣ A.card) : B.card ≤ r := by
  simpa using card_le_of_not_pow_dvd (v := 0) hN hp hr hpr h (by simpa using hk)

/-- **`p² q s` pulses have common complements**, for primes `s < p` and an odd prime `q` other than
`p` and `s`. -/
theorem hasCommonComplements_prime_sq_mul_prime_mul_prime {p q s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hs : s.Prime) (hsp : s < p) (hq2 : q ≠ 2) (hqp : q ≠ p) (hqs : q ≠ s) :
    HasCommonComplements (p ^ 2 * q * s) := by
  intro _ Λ
  have hp2 : p ≠ 2 := by have := hs.two_le; lia
  have cpq : p.Coprime q := (Nat.coprime_primes hp hq).2 hqp.symm
  have cps : p.Coprime s := (Nat.coprime_primes hp hs).2 hsp.ne'
  have cqs : q.Coprime s := (Nat.coprime_primes hq hs).2 hqs
  have : NeZero (q * s) := ⟨mul_ne_zero hq.ne_zero hs.ne_zero⟩
  have : NeZero (p ^ 2 * s) := ⟨mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hs.ne_zero⟩
  have hF : HasCommonComplements (q * s) := hasCommonComplements_of_card_primeFactors_le_two
    (by simpa using card_primeFactors_pow_mul_pow_le hq hs 1 1)
  by_cases hpk : p ∣ Λ.card
  swap
  · exact HasCommonComplements.hasCommonComplement_of_not_dvd_card hF (p := p) (e := 2) (by ring)
      hp hp2 (cpq.mul_right cps) hpk
  by_cases hqk : q ∣ Λ.card
  swap
  · exact HasCommonComplements.hasCommonComplement_of_not_dvd_card
      (hasCommonComplements_of_card_primeFactors_le_two
        (by simpa using card_primeFactors_pow_mul_pow_le hp hs 2 1)) (p := q) (e := 1)
      (b := p ^ 2 * s) (by ring) hq hq2 ((cpq.symm.pow_right 2).mul_right cqs) hqk
  by_cases hp2k : p ^ 2 ∣ Λ.card
  · exact hasCommonComplement_of_dvd_card (p := s) (a := 1) (r := p ^ 2 * q) (by ring) hs
      ((cps.symm.pow_right 2).mul_right cqs.symm) ((cpq.pow_left 2).mul_dvd_of_dvd_of_dvd hp2k hqk)
  -- the size is `p c`, with `c` a multiple of `q` prime to `p`
  obtain ⟨c, hc⟩ := hpk
  have hpc : ¬ p ∣ c := fun ⟨u, hu⟩ => hp2k ⟨u, by rw [hc, hu]; ring⟩
  have hqc : q ∣ c := cpq.symm.dvd_of_dvd_mul_left (hc ▸ hqk)
  have hc0 : c ≠ 0 := fun h0 => hpc (h0 ▸ dvd_zero p)
  have hqc' := Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hqc
  exact hasCommonComplement_of_twoDigits (b := q * s) (by ring) hp hp2 (cpq.mul_right cps) hF hc
    hpc (calc
      q * s < q * p := Nat.mul_lt_mul_of_pos_left hsp hq.pos
      _ ≤ p * c := by rw [mul_comm]; exact Nat.mul_le_mul_left p hqc')

/-- 90 pulses have common complements. -/
theorem hasCommonComplements_ninety : HasCommonComplements 90 :=
  hasCommonComplements_prime_sq_mul_prime_mul_prime (p := 3) (q := 5) (s := 2) Nat.prime_three
    Nat.prime_five Nat.prime_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Fuglede's conjecture on 90 pulses.** -/
theorem fugledeOnClock_ninety : FugledeOnClock 90 :=
  HasCommonComplements.fugledeOnClock hasCommonComplements_ninety (by decide +kernel)

end TilingCanons
