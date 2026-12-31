module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPrimePowMulSquarefree
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralTwoPowOddPrimeSq

/-!
# Fuglede's conjecture on 1200 and 1350 pulses, and their two families

For odd primes `p < q`, a nonempty rhythm tiles if and only if it is spectral, on cycles of

* `2^a · p · q²` pulses when `2^a < 4 q` (`TilingCanons.fugledeOnClock_pow_two_mul_prime_mul_prime_sq_of_lt`):
  1200 = 2⁴ · 3 · 5²;
* `2 · p³ · q²` pulses (`TilingCanons.fugledeOnClock_two_mul_prime_pow_three_mul_prime_sq`):
  1350 = 2 · 3³ · 5².

All the rhythms with one spectrum have a tiling complement in common.

**The proof**, by the number `k` of frequencies of a spectrum. The steps of the known results settle all the sizes:

* on `2^a · p · q²` pulses, `SpectralTwoPowOddPrimeSq.lean` leaves `k = p q m` with `q m ≤ 2^a`, and settles `m = 1`
  and `m = 2`. Here `m < 4`, and for `m = 3` all the digits in base `q` but one are dropped (`SpectralOneDigit.lean`),
  as `3 p < 3 q` and `3 p < p q`; `2^a · p · q` pulses are left, with one squared prime at most.
* on `2 · p³ · q²` pulses, one of the two odd primes is removed when it does not divide `k`, and the digits in base `p` or
  in base `q` are erased when that is possible (`SpectralDigitTiling.lean`). What is left is `k = p q m` with `p m < 2 q`, and
  `k = p² q`. Again all the digits in base `q` but one are dropped, and `2 · p³ · q` pulses are left.

**Sources.** The steps are those of the files named above, which credit A. Uyar (doi:10.5281/zenodo.25109611, preprint,
Lemma 1 p. 4, §§3-4 pp. 5-8) and the Lean project `Er1c0v0/fuglede-cyclic-lean`. The statements for these two families were
not found in the sources we checked (`notes/problems/fuglede-literature.md`).
-/

@[expose] public section

namespace TilingCanons

open ZMod

/-- **`2^a · p · q²` pulses have common complements**, for odd primes `p < q` with `2^a < 4 q`. -/
theorem hasCommonComplements_pow_two_mul_prime_mul_prime_sq_of_lt {a p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q) (haq : 2 ^ a < 4 * q) :
    HasCommonComplements (2 ^ a * p * q ^ 2) := by
  intro _ Λ
  have h2p := hp.two_le
  have hq2 : q ≠ 2 := by lia
  have c2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 hp2.symm
  have c2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 hq2.symm
  have cpq : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq.ne
  refine hasCommonComplement_of_forall_size hp hq hp2 hq2 hpq.ne fun v m hv hv2 hm hqm hΛ => ?_
  obtain rfl : v = 1 := by lia
  rw [pow_one] at hΛ
  have hm4 : m < 4 := Nat.lt_of_mul_lt_mul_left (a := q) (by lia)
  obtain rfl | rfl | rfl : m = 1 ∨ m = 2 ∨ m = 3 := by lia
  · exact hasCommonComplement_of_card_eq_prime_mul_prime hp hq hp2 hq2 hpq.ne two_ne_zero
      (by rw [hΛ, mul_one])
  · exact hasCommonComplement_of_card_eq_mul_mul (p := 2) (q := p) (r := q) (a := a) (b := 1)
      (c := 2) (by ring) Nat.prime_two hp hq (by lia) hpq one_ne_zero two_ne_zero
      (by rw [hΛ]; ring)
  · have hq3 : ¬ q ∣ 3 := fun hd => by have := Nat.le_of_dvd (by norm_num) hd; lia
    refine hasCommonComplement_of_card_eq_mul_prime (p := q) (a := 2) (b := 2 ^ a * p) (c := p * 3)
      (by ring) hq hq2 two_ne_zero ((c2q.symm.pow_right a).mul_right cpq.symm)
      (fun hd => (hq.dvd_mul.1 hd).elim ((hq.coprime_iff_not_dvd).1 cpq.symm) hq3)
      (fun s hs hd => ?_) (fun Λ _ => ?_) (hΛ.trans (by ring))
    · rcases hs.dvd_mul.1 hd with h | h
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hs hp).1 h
        rw [mul_comm]
        exact Nat.mul_lt_mul_of_pos_right (by lia) hp.pos
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).1 h
        exact Nat.mul_lt_mul_of_pos_right hpq (by norm_num)
    · exact HasCommonComplements.of_eq (hasCommonComplements_prime_pow_mul_of_squarefree
        Nat.prime_two a ((Nat.squarefree_mul cpq).2 ⟨hp.squarefree, hq.squarefree⟩)
        (c2p.mul_right c2q)) (by ring) Λ

/-- **`2 · p³ · q²` pulses have common complements**, for odd primes `p < q`. -/
theorem hasCommonComplements_two_mul_prime_pow_three_mul_prime_sq {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q) : HasCommonComplements (2 * p ^ 3 * q ^ 2) := by
  intro _ Λ
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hp3 : 3 ≤ p := by have := hp.two_le; lia
  have hq2 : q ≠ 2 := by lia
  have c2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 hp2.symm
  have c2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 hq2.symm
  have cpq : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq.ne
  have cq : q.Coprime (2 * p ^ 3) := c2q.symm.mul_right (cpq.symm.pow_right 3)
  have cp : p.Coprime (2 * q ^ 2) := c2p.symm.mul_right (cpq.pow_right 2)
  have : NeZero (2 * p ^ 3) := ⟨by positivity⟩
  have : NeZero (2 * q ^ 2) := ⟨by positivity⟩
  have hFp : HasCommonComplements (2 * p ^ 3) := hasCommonComplements_of_card_primeFactors_le_two
    (by simpa using card_primeFactors_pow_mul_pow_le Nat.prime_two hp 1 3)
  have hFq : HasCommonComplements (2 * q ^ 2) := hasCommonComplements_of_card_primeFactors_le_two
    (by simpa using card_primeFactors_pow_mul_pow_le Nat.prime_two hq 1 2)
  by_cases hpd : p ∣ Λ.card
  swap
  · exact HasCommonComplements.hasCommonComplement_of_not_dvd_card hFq (p := p) (e := 3) (by ring)
      hp hp2 cp hpd
  by_cases hqd : q ∣ Λ.card
  swap
  · exact HasCommonComplements.hasCommonComplement_of_not_dvd_card hFp (p := q) (e := 2) (by ring)
      hq hq2 cq hqd
  by_cases hk0 : Λ.card = 0
  · exact hasCommonComplement_of_imp fun A hA h => absurd (h.card_eq.trans hk0) hA.card_ne_zero
  -- the digits in base `q`, then those in base `p`
  obtain ⟨w, c, hqc, hc⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0 q hq.ne_one
  have hc0 : c ≠ 0 := fun h0 => hqc (h0 ▸ dvd_zero q)
  by_cases hbq : 2 * p ^ 3 < q * c
  · exact hasCommonComplement_of_card_eq_pow_mul (p := q) (a := 2) (b := 2 * p ^ 3) (by ring) hq hq2
      cq hFp hc hqc hbq
  obtain ⟨v, m, hpm, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hc0 p hp.ne_one
  subst hm
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => hpm (h0 ▸ dvd_zero p)
  have hw0 : w ≠ 0 := fun h0 => by
    rw [h0, pow_zero, one_mul] at hc
    exact hqc (hc ▸ hqd)
  have hv0 : v ≠ 0 := fun h0 => by
    rw [h0, pow_zero, one_mul] at hc
    exact (hp.dvd_mul.1 (hc ▸ hpd)).elim
      (fun h => (hp.coprime_iff_not_dvd).1 cpq (hp.dvd_of_dvd_pow h)) hpm
  by_cases hbp : 2 * q ^ 2 < p * (q ^ w * m)
  · exact hasCommonComplement_of_card_eq_pow_mul (p := p) (a := 3) (v := v) (b := 2 * q ^ 2)
      (c := q ^ w * m) (by ring) hp hp2 cp hFq (by rw [hc]; ring)
      (fun hd => (hp.dvd_mul.1 hd).elim
        (fun h => (hp.coprime_iff_not_dvd).1 cpq (hp.dvd_of_dvd_pow h)) hpm) hbp
  -- one factor `q`, and `p m < 2 q`
  obtain rfl : w = 1 := by
    by_contra hw1
    refine hbp ?_
    calc 2 * q ^ 2 < 3 * q ^ 2 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ ≤ p * (q ^ w * m) := Nat.mul_le_mul hp3
        ((Nat.pow_le_pow_right hq0 (by lia)).trans (Nat.le_mul_of_pos_right _ hm0))
  have hpm2 : p * m < 2 * q := by
    have h0 : q * (p * m) ≤ q * (2 * q) := by
      calc q * (p * m) = p * (q ^ 1 * m) := by ring
        _ ≤ 2 * q ^ 2 := not_lt.1 hbp
        _ = q * (2 * q) := by ring
    refine lt_of_le_of_ne (le_of_mul_le_mul_left h0 hq0) fun h => ?_
    exact (hp.dvd_mul.1 (h ▸ dvd_mul_right p m : p ∣ 2 * q)).elim
      ((hp.coprime_iff_not_dvd).1 c2p.symm) ((hp.coprime_iff_not_dvd).1 cpq)
  -- `v = 1`, or `v = 2` and `m = 1`
  have hvm : v = 1 ∨ v = 2 ∧ m = 1 := by
    have h1 : p * (p ^ v * m) < 2 * p ^ 3 :=
      (Nat.mul_lt_mul_of_pos_right hpq (by positivity)).trans_le (not_lt.1 hbq)
    have h2 : p ^ v < 2 * p ^ 2 := by
      refine Nat.lt_of_mul_lt_mul_left (a := p) (lt_of_le_of_lt ?_ (h1.trans_eq (by ring)))
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hm0)
    have hv3 : v < 3 := by
      by_contra! hv
      have h4 : p ^ 3 ≤ p ^ v := Nat.pow_le_pow_right hp0 hv
      have h5 : 3 * p ^ 2 ≤ p ^ 3 := by rw [pow_succ' p 2]; exact Nat.mul_le_mul_right _ hp3
      lia
    obtain rfl | rfl : v = 1 ∨ v = 2 := by lia
    · exact Or.inl rfl
    · have h3 : m < 2 := by
        refine Nat.lt_of_mul_lt_mul_left (a := p ^ 3) ?_
        calc p ^ 3 * m = p * (p ^ 2 * m) := by ring
          _ < 2 * p ^ 3 := h1
          _ = p ^ 3 * 2 := by ring
      exact Or.inr ⟨rfl, by lia⟩
  refine hasCommonComplement_of_card_eq_mul_prime (p := q) (a := 2) (b := 2 * p ^ 3)
    (c := p ^ v * m) (by ring) hq hq2 two_ne_zero cq hqc (fun s hs hd => ?_)
    (fun Λ _ => ?_) (by rw [hc]; ring)
  · rcases hvm with rfl | ⟨rfl, rfl⟩
    · rw [pow_one] at hd ⊢
      rcases hs.dvd_mul.1 hd with h | h
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hs hp).1 h
        have h6 : s * m < s * q := Nat.mul_lt_mul_of_pos_left (by
          refine Nat.lt_of_mul_lt_mul_left (a := s) (hpm2.trans_le ?_)
          exact Nat.mul_le_mul_right _ (by lia)) hp0
        exact h6.trans_eq (mul_comm _ _)
      · exact hpm2.trans_le ((Nat.mul_le_mul_right q hs.two_le).trans_eq (mul_comm _ _))
    · rw [mul_one] at hd ⊢
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hs hp).1 (hs.dvd_of_dvd_pow hd)
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_right hpq hp0
  · exact HasCommonComplements.of_eq (hasCommonComplements_prime_pow_mul_of_squarefree hp 3
      ((Nat.squarefree_mul c2q).2 ⟨Nat.prime_two.squarefree, hq.squarefree⟩)
      (c2p.symm.mul_right cpq)) (by ring) Λ

/-- **Fuglede's conjecture on `2^a · p · q²` pulses**, for odd primes `p < q` with `2^a < 4 q`. -/
theorem fugledeOnClock_pow_two_mul_prime_mul_prime_sq_of_lt {a p q : ℕ}
    [NeZero (2 ^ a * p * q ^ 2)] (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q)
    (haq : 2 ^ a < 4 * q) : FugledeOnClock (2 ^ a * p * q ^ 2) :=
  HasCommonComplements.fugledeOnClock
    (hasCommonComplements_pow_two_mul_prime_mul_prime_sq_of_lt hp hq hp2 hpq haq)
    (card_sq_primeFactors_pow_two_mul_prime_mul_prime_pow_le hp hq)

/-- **Fuglede's conjecture on `2 · p³ · q²` pulses**, for odd primes `p < q`. -/
theorem fugledeOnClock_two_mul_prime_pow_three_mul_prime_sq {p q : ℕ}
    [NeZero (2 * p ^ 3 * q ^ 2)] (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q) :
    FugledeOnClock (2 * p ^ 3 * q ^ 2) :=
  HasCommonComplements.fugledeOnClock
    (hasCommonComplements_two_mul_prime_pow_three_mul_prime_sq hp hq hp2 hpq) (by
      have hp0 := hp.pos
      have hq0 := hq.pos
      have h1 := card_sq_primeFactors_mul_prime_le (m := p ^ 3 * q ^ 2) (q := 2) (by positivity)
        Nat.prime_two (card_primeFactors_pow_mul_pow_le hp hq 3 2)
      rwa [show p ^ 3 * q ^ 2 * 2 = 2 * p ^ 3 * q ^ 2 by ring] at h1)

/-- **Fuglede's conjecture on 1200 pulses.** -/
theorem fugledeOnClock_twelveHundred : FugledeOnClock 1200 :=
  fugledeOnClock_pow_two_mul_prime_mul_prime_sq_of_lt (a := 4) (p := 3) (q := 5) Nat.prime_three
    Nat.prime_five (by norm_num) (by norm_num) (by norm_num)

/-- **Fuglede's conjecture on 1350 pulses.** -/
theorem fugledeOnClock_thirteenHundredFifty : FugledeOnClock 1350 :=
  fugledeOnClock_two_mul_prime_pow_three_mul_prime_sq (p := 3) (q := 5) Nat.prime_three
    Nat.prime_five (by norm_num) (by norm_num)

end TilingCanons
