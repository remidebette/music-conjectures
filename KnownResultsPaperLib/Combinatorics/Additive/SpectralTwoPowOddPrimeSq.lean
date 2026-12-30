module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralDigitTiling
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralOddSizePow
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralThreePrimeSize

/-!
# Fuglede's conjecture on `2^a · p · q²` and `2^a · p · q³` pulses

Let `p ≠ q` be odd primes. A nonempty rhythm tiles if and only if it is spectral

- on `2^a · p · q²` pulses, when `2^a < 3 q`
  (`TilingCanons.fugledeOnClock_pow_two_mul_prime_mul_prime_sq`): so on `36 p` and `72 p` pulses for
  every prime `p > 3` (180, 252, 360, 504, 792, 936), and on 600 and 1176;
- on `2^a · p · q³` pulses, when `2^a < 2 q`
  (`TilingCanons.fugledeOnClock_pow_two_mul_prime_mul_prime_pow_three`): so on `108 p` pulses for every
  prime `p > 3` (540, 756).

More is proved: all the rhythms with one spectrum have a tiling complement in common
(`hasCommonComplements_pow_two_mul_prime_mul_prime_sq`,
`hasCommonComplements_pow_two_mul_prime_mul_prime_pow_three`, in the sense of
`SpectralSharedComplement.lean`).

**The proof**, by the number `k` of frequencies of a spectrum, on `2^a · p · q^b` pulses:

1. `p` or `q` does not divide `k`: that prime is removed, and two primes are left.
2. `p * q ^ b` divides `k`: the classes modulo that cofactor.
3. `k = p * q ^ v * m` with `v < b`, `q` not dividing `m` and `2^a < q m`: the digits in base `q` are erased
   (`SpectralDigitTiling.lean`).
4. `k = p * q`: all the digits in base `q` but one are dropped (`SpectralOneDigit.lean`).
5. `k = 2 * p * q`: the theorem on three primes (`SpectralThreePrimeSize.lean`).
6. `k = p * q ^ (b - 1)`: the size is odd and the rhythms tile (`SpectralOddSize.lean`,
   `SpectralOddSizePow.lean`), as do those of `p * q ^ b` onsets on `q` times as many pulses; the two
   together give a common complement (`hasCommonComplement_of_isTiling`).

For `b = 2` and `2^a < 3 q` the sizes that 1, 2 and 3 leave are those of 4 and 5; for `b = 3` and
`2^a < 2 q`, those of 4 and 6.

**Sources.** Steps 1 and 3 follow A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and
p^n q^a m*, preprint (not refereed), doi:10.5281/zenodo.25109611, Lemma 1 p. 4 and §§3-4 pp. 5-8.
Steps 4 and 5 follow the Lean project `Er1c0v0/fuglede-cyclic-lean`; see the two files. Lean proofs
exist elsewhere for 180 (`asim-v/fuglede-z180-formal`) and for `p² q² r` pulses
(`kbtit25/fuglede-zp2q2r-lean`); nothing is taken from them.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

/-- At most two primes are squared in `2^a · p · q^b`. -/
theorem card_sq_primeFactors_pow_two_mul_prime_mul_prime_pow_le {a p q b : ℕ} (hp : p.Prime)
    (hq : q.Prime) :
    ((2 ^ a * p * q ^ b).primeFactors.filter fun t => t ^ 2 ∣ 2 ^ a * p * q ^ b).card ≤ 2 := by
  have hq0 := hq.pos
  rw [mul_right_comm]
  exact card_sq_primeFactors_mul_prime_le (by positivity) hp
    (card_primeFactors_pow_mul_pow_le Nat.prime_two hq a b)

section Sizes

variable {a p q b : ℕ} [NeZero (2 ^ a * p * q ^ b)]

/-- **The sizes that are left**, on `2^a · p · q^b` pulses: `p * q ^ v * m` with `1 ≤ v < b`, `m` prime
to `q` and `q m ≤ 2^a`. -/
theorem hasCommonComplement_of_forall_size (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) {Λ : Finset (ZMod (2 ^ a * p * q ^ b))}
    (h : ∀ v m, v ≠ 0 → v < b → m ≠ 0 → q * m ≤ 2 ^ a → Λ.card = p * q ^ v * m →
      HasCommonComplement Λ) : HasCommonComplement Λ := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  have c2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 hp2.symm
  have c2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 hq2.symm
  have cpq : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  have cq : q.Coprime (2 ^ a * p) := (c2q.symm.pow_right a).mul_right cpq.symm
  have : NeZero (2 ^ a * p) := ⟨by positivity⟩
  have : NeZero (2 ^ a * q ^ b) := ⟨by positivity⟩
  have hF : HasCommonComplements (2 ^ a * p) := hasCommonComplements_of_card_primeFactors_le_two
    (by simpa using card_primeFactors_pow_mul_pow_le Nat.prime_two hp a 1)
  by_cases hpd : p ∣ Λ.card
  swap
  · exact HasCommonComplements.hasCommonComplement_of_not_dvd_card
      (hasCommonComplements_of_card_primeFactors_le_two
        (card_primeFactors_pow_mul_pow_le Nat.prime_two hq a b)) (p := p) (e := 1)
      (b := 2 ^ a * q ^ b) (by ring) hp hp2
      ((c2p.symm.pow_right a).mul_right (cpq.pow_right b)) hpd
  by_cases hqd : q ∣ Λ.card
  swap
  · exact HasCommonComplements.hasCommonComplement_of_not_dvd_card hF (p := q) (e := b) (by ring)
      hq hq2 cq hqd
  by_cases hqb : q ^ b ∣ Λ.card
  · exact hasCommonComplement_of_dvd_card (p := 2) (a := a) (r := p * q ^ b) (by ring)
      Nat.prime_two (c2p.mul_right (c2q.pow_right b))
      ((cpq.pow_right b).mul_dvd_of_dvd_of_dvd hpd hqb)
  have hk0 : Λ.card ≠ 0 := fun h0 => hqb (h0 ▸ dvd_zero _)
  obtain ⟨v, c, hqc, hc⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0 q hq.ne_one
  obtain ⟨m, rfl⟩ : p ∣ c := (cpq.pow_right v).dvd_of_dvd_mul_left (hc ▸ hpd)
  have hm0 : m ≠ 0 := fun h0 => hqc (by simp [h0])
  by_cases hlt : 2 ^ a < q * m
  · refine hasCommonComplement_of_card_eq_pow_mul (p := q) (a := b) (b := 2 ^ a * p) (by ring) hq hq2 cq
      hF hc hqc ?_
    calc 2 ^ a * p < q * m * p := Nat.mul_lt_mul_of_pos_right hlt hp0
      _ = q * (p * m) := by ring
  · refine h v m (fun h0 => ?_) ?_ hm0 (not_lt.1 hlt) (by rw [hc]; ring)
    · rw [h0, pow_zero, one_mul] at hc
      exact hqc (hc ▸ hqd)
    · by_contra! hbv
      exact hqb (hc ▸ (pow_dvd_pow q hbv).mul_right _)

/-- **`p q` frequencies on `2^a · p · q^b` pulses.** -/
theorem hasCommonComplement_of_card_eq_prime_mul_prime (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) (hb : b ≠ 0)
    {Λ : Finset (ZMod (2 ^ a * p * q ^ b))} (hΛ : Λ.card = p * q) : HasCommonComplement Λ := by
  have c2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 hp2.symm
  have c2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 hq2.symm
  have cqp : q.Coprime p := (Nat.coprime_primes hq hp).2 hpq.symm
  refine hasCommonComplement_of_card_eq_mul_prime (p := q) (b := 2 ^ a * p) (by ring) hq hq2 hb
    ((c2q.symm.pow_right a).mul_right cqp) ((hq.coprime_iff_not_dvd).1 cqp) (fun s hs hd => ?_)
    (fun Λ hΛ => ?_) hΛ
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hs hp).1 hd
    exact lt_mul_of_one_lt_left hs.pos hq.one_lt
  · exact hasCommonComplement_of_dvd_card (p := 2) (a := a) (r := p * q) (by ring) Nat.prime_two
      (c2p.mul_right c2q) (dvd_of_eq hΛ.symm)

/-- **`p q ^ n` frequencies on `2^a · p · q^(n + 1)` pulses.** -/
theorem hasCommonComplement_of_card_eq_prime_mul_prime_pow {n : ℕ}
    [NeZero (2 ^ a * p * q ^ (n + 1))] (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) {Λ : Finset (ZMod (2 ^ a * p * q ^ (n + 1)))} (hΛ : Λ.card = p * q ^ n) :
    HasCommonComplement Λ := by
  have c2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 hp2.symm
  have cpq : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  -- the rhythms of that size tile, for every exponent
  have key : ∀ m N : ℕ, N = 2 ^ a * p * q ^ (m + 1) → ∀ [NeZero N] (A B : Finset (ZMod N)),
      ZMod.IsSpectralPair A B → A.card = p * q ^ m → ∃ C, IsTiling A C := by
    intro m N hN _ A B h hA
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · exact exists_isTiling_of_card_eq_mul_prime_pow (s := 2) (a := a) (r := p) (b := m + 1)
        Nat.prime_two hq hq2.symm (by lia) ((Nat.prime_two.coprime_iff_not_dvd).1 c2p)
        ((hq.coprime_iff_not_dvd).1 cpq.symm) hlt hN h hA
    · obtain rfl : N = 2 ^ a * (q ^ (m + 1) * p) := by rw [hN]; ring
      exact exists_isTiling_of_card_eq_pow_mul hq hp hq2 hlt h (by rw [hA, mul_comm])
  refine hasCommonComplement_of_isTiling
    (card_sq_primeFactors_pow_two_mul_prime_mul_prime_pow_le hp hq)
    (fun A _ h => key n _ rfl A Λ h (h.card_eq.trans hΛ)) fun t ht ht2 htk _ L B _ hL h => ?_
  obtain rfl : t = q := by
    rw [hΛ] at htk
    rcases ht.dvd_mul.1 htk with h1 | h1
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq ht hp).1 h1
      refine absurd (Nat.dvd_of_mul_dvd_mul_left hp.pos
        (?_ : t * t ∣ t * (2 ^ a * q ^ (n + 1)))) ((hp.coprime_iff_not_dvd).1
          ((c2p.symm.pow_right a).mul_right (cpq.pow_right _)))
      rw [← sq, show t * (2 ^ a * q ^ (n + 1)) = 2 ^ a * t * q ^ (n + 1) by ring]
      exact ht2
    · exact (Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow h1)
  exact key (n + 1) _ (by ring) L B h (by rw [hL, hΛ]; ring)

end Sizes

/-- **`2^a · p · q²` pulses have common complements**, for odd primes `p ≠ q` with `2^a < 3 q`. -/
theorem hasCommonComplements_pow_two_mul_prime_mul_prime_sq {a p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) (haq : 2 ^ a < 3 * q) :
    HasCommonComplements (2 ^ a * p * q ^ 2) := by
  intro _ Λ
  refine hasCommonComplement_of_forall_size hp hq hp2 hq2 hpq fun v m hv hv2 hm hqm hΛ => ?_
  obtain rfl : v = 1 := by lia
  rw [pow_one] at hΛ
  have hm3 : m < 3 := Nat.lt_of_mul_lt_mul_left (a := q) (by lia)
  obtain rfl | rfl : m = 1 ∨ m = 2 := by lia
  · exact hasCommonComplement_of_card_eq_prime_mul_prime hp hq hp2 hq2 hpq two_ne_zero
      (by rw [hΛ, mul_one])
  have h2p := hp.two_le
  have h2q := hq.two_le
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · exact hasCommonComplement_of_card_eq_mul_mul (p := 2) (q := p) (r := q) (a := a) (b := 1)
      (c := 2) (by ring) Nat.prime_two hp hq (by lia) hlt one_ne_zero two_ne_zero
      (by rw [hΛ]; ring)
  · exact hasCommonComplement_of_card_eq_mul_mul (p := 2) (q := q) (r := p) (a := a) (b := 2)
      (c := 1) (by ring) Nat.prime_two hq hp (by lia) hlt two_ne_zero one_ne_zero
      (by rw [hΛ]; ring)

/-- **`2^a · p · q³` pulses have common complements**, for odd primes `p ≠ q` with `2^a < 2 q`. -/
theorem hasCommonComplements_pow_two_mul_prime_mul_prime_pow_three {a p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) (haq : 2 ^ a < 2 * q) :
    HasCommonComplements (2 ^ a * p * q ^ 3) := by
  intro _ Λ
  refine hasCommonComplement_of_forall_size hp hq hp2 hq2 hpq fun v m hv hv3 hm hqm hΛ => ?_
  have hm2 : m < 2 := Nat.lt_of_mul_lt_mul_left (a := q) (by lia)
  obtain rfl : m = 1 := by lia
  rw [mul_one] at hΛ
  obtain rfl | rfl : v = 1 ∨ v = 2 := by lia
  · exact hasCommonComplement_of_card_eq_prime_mul_prime hp hq hp2 hq2 hpq three_ne_zero
      (by rw [hΛ, pow_one])
  · exact hasCommonComplement_of_card_eq_prime_mul_prime_pow (n := 2) hp hq hp2 hq2 hpq hΛ

/-- **Fuglede's conjecture on `2^a · p · q²` pulses**, for odd primes `p ≠ q` with `2^a < 3 q`: in
particular on all `2³ · p · q²`. -/
theorem fugledeOnClock_pow_two_mul_prime_mul_prime_sq {a p q : ℕ} [NeZero (2 ^ a * p * q ^ 2)]
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (haq : 2 ^ a < 3 * q) : FugledeOnClock (2 ^ a * p * q ^ 2) :=
  HasCommonComplements.fugledeOnClock
    (hasCommonComplements_pow_two_mul_prime_mul_prime_sq hp hq hp2 hq2 hpq haq)
    (card_sq_primeFactors_pow_two_mul_prime_mul_prime_pow_le hp hq)

/-- **Fuglede's conjecture on `2^a · p · q³` pulses**, for odd primes `p ≠ q` with `2^a < 2 q`: in
particular on all `2² · p · q³`. -/
theorem fugledeOnClock_pow_two_mul_prime_mul_prime_pow_three {a p q : ℕ}
    [NeZero (2 ^ a * p * q ^ 3)] (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (haq : 2 ^ a < 2 * q) : FugledeOnClock (2 ^ a * p * q ^ 3) :=
  HasCommonComplements.fugledeOnClock
    (hasCommonComplements_pow_two_mul_prime_mul_prime_pow_three hp hq hp2 hq2 hpq haq)
    (card_sq_primeFactors_pow_two_mul_prime_mul_prime_pow_le hp hq)

/-- **Fuglede's conjecture on `36 p` pulses**, for a prime `p > 3`. -/
theorem fugledeOnClock_thirtySix_mul_prime {p : ℕ} [NeZero (36 * p)] (hp : p.Prime)
    (hp3 : 3 < p) : FugledeOnClock (36 * p) := by
  have h : 36 * p = 2 ^ 2 * p * 3 ^ 2 := by ring
  generalize 36 * p = N at *
  subst h
  exact fugledeOnClock_pow_two_mul_prime_mul_prime_sq hp Nat.prime_three (by lia) (by lia) (by lia)
    (by norm_num)

/-- **Fuglede's conjecture on `72 p` pulses**, for a prime `p > 3`. -/
theorem fugledeOnClock_seventyTwo_mul_prime {p : ℕ} [NeZero (72 * p)] (hp : p.Prime)
    (hp3 : 3 < p) : FugledeOnClock (72 * p) := by
  have h : 72 * p = 2 ^ 3 * p * 3 ^ 2 := by ring
  generalize 72 * p = N at *
  subst h
  exact fugledeOnClock_pow_two_mul_prime_mul_prime_sq hp Nat.prime_three (by lia) (by lia) (by lia)
    (by norm_num)

/-- **Fuglede's conjecture on `108 p` pulses**, for a prime `p > 3`: 540, 756, … -/
theorem fugledeOnClock_oneHundredEight_mul_prime {p : ℕ} [NeZero (108 * p)] (hp : p.Prime)
    (hp3 : 3 < p) : FugledeOnClock (108 * p) := by
  have h : 108 * p = 2 ^ 2 * p * 3 ^ 3 := by ring
  generalize 108 * p = N at *
  subst h
  exact fugledeOnClock_pow_two_mul_prime_mul_prime_pow_three hp Nat.prime_three (by lia) (by lia)
    (by lia) (by norm_num)

/-- **Fuglede's conjecture on 180 pulses.** -/
theorem fugledeOnClock_oneHundredEighty : FugledeOnClock 180 :=
  fugledeOnClock_thirtySix_mul_prime (p := 5) Nat.prime_five (by norm_num)

/-- **Fuglede's conjecture on 252 pulses.** -/
theorem fugledeOnClock_twoHundredFiftyTwo : FugledeOnClock 252 :=
  fugledeOnClock_thirtySix_mul_prime (p := 7) (by decide) (by norm_num)

/-- **Fuglede's conjecture on 360 pulses.** -/
theorem fugledeOnClock_threeHundredSixty : FugledeOnClock 360 :=
  fugledeOnClock_seventyTwo_mul_prime (p := 5) Nat.prime_five (by norm_num)

/-- **Fuglede's conjecture on 504 pulses.** -/
theorem fugledeOnClock_fiveHundredFour : FugledeOnClock 504 :=
  fugledeOnClock_seventyTwo_mul_prime (p := 7) (by decide) (by norm_num)

/-- **Fuglede's conjecture on 540 pulses.** -/
theorem fugledeOnClock_fiveHundredForty : FugledeOnClock 540 :=
  fugledeOnClock_oneHundredEight_mul_prime (p := 5) Nat.prime_five (by norm_num)

/-- **Fuglede's conjecture on `2³ · 3 · q²` pulses**, for every prime `q ≥ 5`. -/
theorem fugledeOnClock_twentyFour_mul_prime_sq {q : ℕ} [NeZero (24 * q ^ 2)]
    (hq : q.Prime) (hq5 : 5 ≤ q) : FugledeOnClock (24 * q ^ 2) :=
  have : NeZero (2 ^ 3 * 3 * q ^ 2) := ‹NeZero (24 * q ^ 2)›
  fugledeOnClock_pow_two_mul_prime_mul_prime_sq (a := 3) (p := 3) Nat.prime_three hq (by decide)
    (by lia) (by lia) (by lia)

/-- **Fuglede's conjecture on 600 pulses.** -/
theorem fugledeOnClock_sixHundred : FugledeOnClock 600 :=
  fugledeOnClock_twentyFour_mul_prime_sq (q := 5) Nat.prime_five le_rfl

/-- **Fuglede's conjecture on 1176 pulses.** -/
theorem fugledeOnClock_elevenHundredSeventySix : FugledeOnClock 1176 :=
  fugledeOnClock_twentyFour_mul_prime_sq (q := 7) (by decide) (by norm_num)

end TilingCanons
