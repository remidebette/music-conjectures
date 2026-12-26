module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralNinety
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralOddSizePow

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
`p < q` with `2^a < 2 · q` (in particular, all `2³ · p · q²` for odd primes `p < q`, all
`2⁴ · p · q²` for `q ≥ 11`, etc.). Zero case trees, zero Farkas certificates. -/
theorem fugledeOnClock_pow_two_mul_prime_mul_prime_sq {a p q : ℕ}
    [NeZero (2 ^ a * p * q ^ 2)]
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q) (haq : 2 ^ a < 2 * q) :
    FugledeOnClock (2 ^ a * p * q ^ 2) := by
  have hq2 : q ≠ 2 := by have := hp.two_le; omega
  have hp_ne_q : p ≠ q := by omega
  have hp_odd : ¬ 2 ∣ p := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd).symm
  have hq_odd : ¬ 2 ∣ q := fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 hd).symm
  have hq_ndp : ¬ q ∣ p := fun hd => hp_ne_q ((Nat.prime_dvd_prime_iff_eq hq hp).1 hd).symm
  have hp_ndq : ¬ p ∣ q := fun hd => hp_ne_q ((Nat.prime_dvd_prime_iff_eq hp hq).1 hd)
  have hcop_2a_p : Nat.Coprime (2 ^ a) p := (Nat.prime_two.coprime_iff_not_dvd.2 hp_odd).pow_left a
  have hcop_2a_q2 : Nat.Coprime (2 ^ a) (q ^ 2) :=
    ((Nat.prime_two.coprime_iff_not_dvd.2 hq_odd).pow_left a).pow_right 2
  have hcop_p_q2 : Nat.Coprime p (q ^ 2) := (hp.coprime_iff_not_dvd.2 hp_ndq).pow_right 2
  have hcop_q_2ap : q.Coprime (2 ^ a * p) :=
    Nat.Coprime.mul_right
      ((hq.coprime_iff_not_dvd.2 (by intro hd; exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 hd))).pow_right a)
      (hq.coprime_iff_not_dvd.2 hq_ndp)
  have hcop_2a_pq2 : (2 ^ a).Coprime (p * q ^ 2) := Nat.Coprime.mul_right hcop_2a_p hcop_2a_q2
  have hcop_2_pq2 : Nat.Coprime 2 (p * q ^ 2) :=
    Nat.Coprime.mul_right (Nat.prime_two.coprime_iff_not_dvd.2 hp_odd)
      ((Nat.prime_two.coprime_iff_not_dvd.2 hq_odd).pow_right 2)
  have hcop_p_2aq2 : p.Coprime (2 ^ a * q ^ 2) :=
    Nat.Coprime.mul_right hcop_2a_p.symm hcop_p_q2
  have hpf_2ap : Nat.primeFactors (2 ^ a * p) ⊆ {2, p} := by
    intro r hr
    obtain ⟨hr', hrd, _⟩ := Nat.mem_primeFactors.1 hr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hr'.dvd_mul.1 hrd with h1 | h2
    · left; exact (Nat.prime_dvd_prime_iff_eq hr' Nat.prime_two).1 (hr'.dvd_of_dvd_pow h1)
    · right; exact (Nat.prime_dvd_prime_iff_eq hr' hp).1 h2
  have hpf_2aq2 : Nat.primeFactors (2 ^ a * q ^ 2) ⊆ {2, q} := by
    intro r hr
    obtain ⟨hr', hrd, _⟩ := Nat.mem_primeFactors.1 hr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hr'.dvd_mul.1 hrd with h1 | h2
    · left; exact (Nat.prime_dvd_prime_iff_eq hr' Nat.prime_two).1 (hr'.dvd_of_dvd_pow h1)
    · right; exact (Nat.prime_dvd_prime_iff_eq hr' hq).1 (hr'.dvd_of_dvd_pow h2)
  have hpf_n : Nat.primeFactors (2 ^ a * p * q ^ 2) ⊆ {2, p, q} := by
    intro r hr
    obtain ⟨hr', hrd, _⟩ := Nat.mem_primeFactors.1 hr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hr'.dvd_mul.1 hrd with h1 | h2
    · rcases hr'.dvd_mul.1 h1 with h11 | h12
      · left; exact (Nat.prime_dvd_prime_iff_eq hr' Nat.prime_two).1 (hr'.dvd_of_dvd_pow h11)
      · right; left; exact (Nat.prime_dvd_prime_iff_eq hr' hp).1 h12
    · right; right; exact (Nat.prime_dvd_prime_iff_eq hr' hq).1 (hr'.dvd_of_dvd_pow h2)
  have hp_pos : 0 < p := hp.pos
  have hq_pos : 0 < q := hq.pos
  intro A hA
  constructor
  · rintro ⟨B, hB⟩
    exact (isSpectral_of_isTiling_of_card_sq_primeFactors_le_two (by
      have hsub : (Nat.primeFactors (2 ^ a * p * q ^ 2)).filter (fun r => r ^ 2 ∣ 2 ^ a * p * q ^ 2) ⊆ {2, q} := by
        intro r hr
        obtain ⟨hrm, hrd⟩ := Finset.mem_filter.1 hr
        have hrm' := hpf_n hrm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hrm' ⊢
        rcases hrm' with rfl | rfl | rfl
        · left; rfl
        · exfalso
          have hpsq : r ^ 2 ∣ r * (2 ^ a * q ^ 2) := by convert hrd using 1; ring
          have hp_2aq2 : r ∣ 2 ^ a * q ^ 2 := by
            obtain ⟨u, hu⟩ := hpsq
            exact ⟨u, by have := hp_pos; nlinarith⟩
          have hd1 : r ∣ Nat.gcd r (2 ^ a * q ^ 2) := Nat.dvd_gcd (dvd_refl r) hp_2aq2
          rw [hcop_p_2aq2] at hd1
          exact hp.not_dvd_one hd1
        · right; rfl
      exact (Finset.card_le_card hsub).trans Finset.card_le_two) hB).1
  · intro hs
    obtain ⟨B, h⟩ := ZMod.isSpectral_iff.1 ((isSpectral_iff_zmod_isSpectral A).1 hs)
    by_cases hpd : p ∣ A.card
    swap
    · have : NeZero (2 ^ a * q ^ 2) := ⟨by positivity⟩
      exact exists_isTiling_of_not_dvd_card_pow (p := p) (e := 1) (b := 2 ^ a * q ^ 2)
        (by ring) hp hp2 hcop_p_2aq2
        (fugledeOnClock_of_card_primeFactors_le_two ((Finset.card_le_card hpf_2aq2).trans Finset.card_le_two))
        hA h hpd
    by_cases hqd : q ∣ A.card
    swap
    · have : NeZero (2 ^ a * p) := ⟨by positivity⟩
      exact exists_isTiling_of_not_dvd_card_pow (p := q) (e := 2) (b := 2 ^ a * p)
        (by ring) hq hq2 hcop_q_2ap
        (fugledeOnClock_of_card_primeFactors_le_two ((Finset.card_le_card hpf_2ap).trans Finset.card_le_two))
        hA h hqd
    by_cases h2ap : 2 ^ a * p ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := q) (k := 2) (r := 2 ^ a * p) (by ring)
        hq (by positivity) hcop_q_2ap hA h h2ap
    by_cases hpq2 : p * q ^ 2 ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := 2) (k := a) (r := p * q ^ 2) (by ring)
        Nat.prime_two (by positivity) hcop_2_pq2 hA h hpq2
    by_cases h2aq2 : 2 ^ a * q ^ 2 ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := p) (k := 1) (r := 2 ^ a * q ^ 2) (by ring)
        hp (by positivity) hcop_p_2aq2 hA h h2aq2
    have hpos := hA.card_pos
    have hpq_dvd : p * q ∣ A.card := (hp.coprime_iff_not_dvd.2 hp_ndq).mul_dvd_of_dvd_of_dvd hpd hqd
    obtain ⟨m, hm⟩ := hpq_dvd
    have hq2A : ¬ q ^ 2 ∣ A.card := fun hq2d => hpq2 (hcop_p_q2.mul_dvd_of_dvd_of_dvd hpd hq2d)
    have h2am : ¬ 2 ^ a ∣ m := fun ⟨u, hu⟩ => h2ap ⟨q * u, by rw [hm, hu]; ring⟩
    have hqm : ¬ q ∣ m := fun ⟨u, hu⟩ => hq2A ⟨p * u, by rw [hm, hu]; ring⟩
    have hle_2apq : A.card ≤ (2 ^ a * p) * q := by
      have heq_n : 2 ^ a * p * q ^ 2 = q ^ 2 * (2 ^ a * p) := by ring
      have : NeZero (q ^ 2 * (2 ^ a * p)) := ⟨by positivity⟩
      have hcard_le_q : ∀ y ∈ Finset.range (2 ^ a * p), (B.filter fun b => b.val % (2 ^ a * p) = y).card ≤ q := by
        intro y _
        have hcle : ∀ {M : ℕ} [NeZero M] (hM : M = q ^ 2 * (2 ^ a * p)) {X Y : Finset (ZMod M)},
            ZMod.IsSpectralPair X Y → (¬ q ^ 2 ∣ X.card) →
            (Y.filter fun b => b.val % (2 ^ a * p) = y).card ≤ q := by
          intro M _ hM X Y hXY hnd
          subst hM
          refine (card_class_le (p := q) (k := 2) (r := 2 ^ a * p) hq (by positivity) hcop_q_2ap hXY y).trans ?_
          have hqp := pow_card_levels_dvd (n := q ^ 2 * (2 ^ a * p)) (k := 2) hq ⟨2 ^ a * p, by ring⟩ X
          by_contra h8
          have h10 : 2 ≤ (levels q 2 X).card := by
            by_contra h11
            exact h8 ((Nat.pow_le_pow_right hq.pos (by lia : _ ≤ 1)).trans (by norm_num))
          exact hnd ((pow_dvd_pow q h10).trans hqp)
        exact hcle heq_n h hq2A
      have h4 := card_eq_sum_class_of_dvd (⟨q ^ 2, by ring⟩ : 2 ^ a * p ∣ 2 ^ a * p * q ^ 2) B
      rw [h.card_eq, h4]
      exact (Finset.sum_le_sum hcard_le_q).trans (by simp)
    have hm_le : m ≤ 2 ^ a := by nlinarith [hp_pos, hq_pos]
    have hm_pos : 0 < m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this, mul_zero] at hm
      exact hpos.ne' hm
    have hm_lt : m < 2 ^ a := lt_of_le_of_ne hm_le (fun he => h2am ⟨1, by rw [he, mul_one]⟩)
    -- Case `m = 1`: `exists_isTiling_of_card_eq_mul_prime_sq`.
    by_cases hm1 : m = 1
    · exact exists_isTiling_of_card_eq_mul_prime_sq (n := 2 ^ a * p * q ^ 2) (a := a) (r := p) (q := q)
        hq hq2 hp_odd hq_ndp hpq hp.pos rfl h (by rw [hm, hm1, mul_one])
    -- Case `m ≥ 2`: `2^a * p < q * (p * m)` since `2^a < 2 * q ≤ q * m`.
    have hm_ge2 : 2 ≤ m := by omega
    have hnd_pm : ¬ q ∣ p * m := fun hd => (hq.dvd_mul.1 hd).elim hq_ndp hqm
    have hlt_b : 2 ^ a * p < q * (p * m) := by nlinarith [hp.pos, hq.pos]
    have : Fact q.Prime := ⟨hq⟩
    have : NeZero (2 ^ a * p) := ⟨by positivity⟩
    by_cases hpow2 : ∃ j, m = 2 ^ j
    · obtain ⟨j, rfl⟩ := hpow2
      have hj_le : j ≤ a := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hm_le
      exact exists_isTiling_of_twoDigits_of_eq (p := q) (b := 2 ^ a * p) (c := p * 2 ^ j) (by ring)
        hcop_q_2ap hq2 h (by rw [hm]; ring) hnd_pm hlt_b
        (complement_pow_mul rfl Nat.prime_two hp_odd hj_le)
    · -- `m` is not a power of 2, so `p * m ∤ 2^a * p`, contradicting `card_dvd_of_twoDigits`.
      exfalso
      have hdvd := card_dvd_of_twoDigits (N := 2 ^ a * p * q ^ 2) (p := q) (b := 2 ^ a * p) (c := p * m)
        (by ring) hcop_q_2ap hq2 h (by rw [hm]; ring) hnd_pm hlt_b
        (fugledeOnClock_of_card_primeFactors_le_two ((Finset.card_le_card hpf_2ap).trans Finset.card_le_two))
      have hm_dvd_2a : m ∣ 2 ^ a := by
        obtain ⟨u, hu⟩ := hdvd
        exact ⟨u, by have := hp.pos; nlinarith⟩
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hm_dvd_2a
      exact hpow2 ⟨j, hj⟩

/-- **Fuglede's conjecture on `2³ · 3 · q²` pulses**, for every prime `q ≥ 5`. -/
theorem fugledeOnClock_twentyFour_mul_prime_sq {q : ℕ} [NeZero (24 * q ^ 2)]
    (hq : q.Prime) (hq5 : 5 ≤ q) : FugledeOnClock (24 * q ^ 2) :=
  have : NeZero (2 ^ 3 * 3 * q ^ 2) := ‹NeZero (24 * q ^ 2)›
  fugledeOnClock_pow_two_mul_prime_mul_prime_sq (a := 3) (p := 3) Nat.prime_three hq (by decide)
    (by lia) (by lia)

/-- **Fuglede's conjecture on 600 pulses**, as a corollary of `fugledeOnClock_pow_two_mul_prime_mul_prime_sq`. -/
theorem fugledeOnClock_sixHundred : FugledeOnClock 600 :=
  fugledeOnClock_pow_two_mul_prime_mul_prime_sq (a := 3) (p := 3) (q := 5)
    Nat.prime_three Nat.prime_five (by decide) (by norm_num) (by norm_num)

/-- **Fuglede's conjecture on 1176 pulses**, as a corollary of `fugledeOnClock_pow_two_mul_prime_mul_prime_sq`. -/
theorem fugledeOnClock_elevenHundredSeventySix : FugledeOnClock 1176 :=
  fugledeOnClock_pow_two_mul_prime_mul_prime_sq (a := 3) (p := 3) (q := 7)
    Nat.prime_three (by decide : Nat.Prime 7) (by decide) (by norm_num) (by norm_num)

end TilingCanons
