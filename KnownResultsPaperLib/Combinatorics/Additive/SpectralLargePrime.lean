module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPrimePowMulSquarefree
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralTwoPowOddPrimeSq

/-!
# Fuglede's conjecture on `M m` pulses, `m` square-free with primes above a bound

Write `oddRad M` for the product of the odd primes of `M`. Let `M` have at most two prime factors,
and `m` be square-free, prime to `M`, each prime `r` of `m` being odd with `M < r * oddRad M`. On
`M m` pulses a nonempty rhythm tiles if and only if it is spectral
(`TilingCanons.fugledeOnClock_mul_of_squarefree`). So on `72 m` when the primes of `m` are above 24.

More generally `M` may have three prime factors, when it has common complements in the sense of
`SpectralSharedComplement.lean` and at most two squared primes
(`HasCommonComplements.fugledeOnClock_mul_of_squarefree`): `2 ^ a p t² m`, so
`36 p m` and `180 m` with primes above 12, `72 p m` and `360 m` with primes above 24, `600 m` with primes
above 40.

**The proof.** Common complements pass from `b` to `r b`, for an odd prime `r` that does not divide
`b`, when `b < r * oddRad b` (`HasCommonComplements.prime_pow_mul_of_lt`). For `b = M s`, `s` odd and
square-free, `oddRad b = oddRad M * s`: the factor `s` cancels, and the condition is the one on `M`.
So the primes of `m` can be added in any order, and none has to be large compared with the others
(`HasCommonComplements.mul_of_squarefree`).

**Sources.** The step from `b` to `r b`: A. Uyar, *Fuglede's conjecture on cyclic groups of orders
p^n m and p^n q^a m*, preprint (not refereed), doi:10.5281/zenodo.25109611, Proposition 7
pp. 7-8. Adding large primes to a length whose spectral sets have common complements: G. Somlai,
*Fuglede's conjecture on cyclic groups of square-free order: the case of rapidly growing prime
factors*, arXiv:2607.26534v1, Proposition 3.2 p. 8 and the remark p. 10, there for a prime larger
than the length before it; Theorems 1.1 and 1.2 p. 3 are the case of square-free lengths. That
the bound does not grow with the primes added is also in the Lean project `Er1c0v0/fuglede-cyclic-lean`
(`Cofactor.Shared.ReductionBound.squarefree_tail`), there used from lengths `(p q r)²`. The argument
is written out in `notes/problems/fuglede-large-prime.md`.
-/

@[expose] public section

namespace TilingCanons

/-- **From `M` to `q M`, for a prime `q > M`**: common complements pass from `ℤ/M` to `ℤ/qM`. -/
theorem HasCommonComplements.prime_mul_of_lt {q M : ℕ} (hq : q.Prime) (hMq : M < q)
    (hM : HasCommonComplements M) : HasCommonComplements (q * M) := by
  intro hqM0 Λ
  have : NeZero M := ⟨right_ne_zero_of_mul hqM0.out⟩
  have hM0 := NeZero.pos M
  have hqM : q.Coprime M := hq.coprime_iff_not_dvd.2 fun hd =>
    absurd (Nat.le_of_dvd hM0 hd) (by lia)
  by_cases hq2 : q = 2
  · refine hasCommonComplements_of_card_primeFactors_le_two ?_ Λ
    rw [show M = 1 by lia, mul_one, hq.primeFactors]
    simp
  by_cases hΛ0 : Λ.card = 0
  · exact hasCommonComplement_of_dvd_card (a := 1) (by rw [pow_one]) hq hqM (hΛ0 ▸ dvd_zero M)
  obtain ⟨v, c, hc, hΛ⟩ := Nat.exists_eq_pow_mul_and_not_dvd hΛ0 q hq.ne_one
  exact hasCommonComplement_of_card_eq_pow_mul (a := 1) (by rw [pow_one]) hq hq2 hqM hM hΛ hc
    (hMq.trans_le (Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero fun h => hc (h ▸ dvd_zero q))))

/-- **From `M` to `M m`**, for a square-free `m` prime to `M`, each prime `r` of which is odd with
`M < r * oddRad M`; `M` and its factors prime to their cofactor have common complements. -/
theorem HasCommonComplements.mul_of_squarefree {m : ℕ} (hm : Squarefree m) : ∀ {M : ℕ}, M ≠ 0 →
    (∀ d t, M = d * t → d.Coprime t → HasCommonComplements d) → M.Coprime m →
      (∀ r, r.Prime → r ∣ m → r ≠ 2 ∧ M < r * oddRad M) → HasCommonComplements (M * m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro M hM0 hM hMm hlt
  obtain rfl | hm1 := eq_or_ne m 1
  · exact hM _ 1 (by rw [mul_one, mul_one]) (Nat.coprime_one_right _)
  obtain ⟨r, hr, s, rfl⟩ := Nat.exists_prime_and_dvd hm1
  obtain ⟨hrs, -, hs⟩ := Nat.squarefree_mul_iff.1 hm
  have hs0 := hs.ne_zero
  have hMs : M.Coprime s := hMm.coprime_dvd_right (dvd_mul_left s r)
  have hsr : s < r * s := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hs0) hr.one_lt
  obtain ⟨hr2, hMr⟩ := hlt r hr (dvd_mul_right r s)
  have hs2 : ¬ 2 ∣ s := fun h => (hlt 2 Nat.prime_two (h.mul_left r)).1 rfl
  have hF : ∀ d t, M * s = d * t → d.Coprime t → HasCommonComplements d := fun d t hd hdt => by
    -- a factor of `M s` prime to its cofactor is one of `M` times a divisor of `s`
    have hdM : d.gcd M * t.gcd M = M := by
      rw [Nat.gcd_comm d, Nat.gcd_comm t, ← hdt.gcd_mul, ← hd]
      exact Nat.gcd_eq_left (dvd_mul_right M s)
    have hd' : d.gcd M * d.gcd s = d := by
      rw [← hMs.gcd_mul, hd]
      exact Nat.gcd_eq_left (dvd_mul_right d t)
    have hcop : (d.gcd M).Coprime (t.gcd M) :=
      (hdt.coprime_dvd_left (Nat.gcd_dvd_left d M)).coprime_dvd_right (Nat.gcd_dvd_left t M)
    have hsd := Nat.gcd_dvd_right d s
    have hd0 : d.gcd M ≠ 0 := fun h => hM0 (by rw [← hdM, h, zero_mul])
    have ht0 : t.gcd M ≠ 0 := fun h => hM0 (by rw [← hdM, h, mul_zero])
    have hsub : ∀ d₁ t₁, d.gcd M = d₁ * t₁ → d₁.Coprime t₁ → HasCommonComplements d₁ :=
      fun d₁ t₁ h1 h2 => hM d₁ (t₁ * t.gcd M) (by rw [← mul_assoc, ← h1, hdM])
        (h2.mul_right (hcop.coprime_dvd_left (h1 ▸ dvd_mul_right d₁ t₁)))
    have hlt' : ∀ q, q.Prime → q ∣ d.gcd s → q ≠ 2 ∧ d.gcd M < q * oddRad (d.gcd M) := by
      intro q hq hqs
      obtain ⟨hq2, hMq⟩ := hlt q hq ((hqs.trans hsd).mul_left r)
      refine ⟨hq2, ?_⟩
      rw [← hdM, oddRad_mul hcop, ← mul_assoc] at hMq
      exact Nat.lt_of_mul_lt_mul_right (hMq.trans_le (Nat.mul_le_mul_left _ (oddRad_le ht0)))
    have key : HasCommonComplements (d.gcd M * d.gcd s) := ih _
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) hsd).trans_lt hsr)
      (hs.squarefree_of_dvd hsd) hd0 hsub
      ((hMs.coprime_dvd_left (Nat.gcd_dvd_right d M)).coprime_dvd_right hsd) hlt'
    rwa [hd'] at key
  have hb : M * s < r * oddRad (M * s) := by
    have h1 := hs.le_gcd_two_mul_oddRad
    rw [(Nat.prime_two.coprime_iff_not_dvd).2 hs2, one_mul] at h1
    rw [oddRad_mul hMs, ← mul_assoc]
    exact (Nat.mul_le_mul_left M h1).trans_lt (Nat.mul_lt_mul_of_pos_right hMr (oddRad_pos s))
  have key : HasCommonComplements (r ^ 1 * (M * s)) :=
    HasCommonComplements.prime_pow_mul_of_lt hr hr2 1
    (mul_ne_zero hM0 hs0) (((hMm.coprime_dvd_right (dvd_mul_right r s)).symm).mul_right hrs) hF hb
  rwa [show r ^ 1 * (M * s) = M * (r * s) by ring] at key

/-- **Fuglede's conjecture on `M m` pulses**: `M` has at most three prime factors, at most two of them
squared, and common complements; `m` is square-free and prime to `M`, and each of its primes `r` is
odd with `M < r * oddRad M`. -/
theorem HasCommonComplements.fugledeOnClock_mul_of_squarefree {M m : ℕ} [NeZero (M * m)]
    (hM : HasCommonComplements M) (hM3 : M.primeFactors.card ≤ 3)
    (hM2 : (M.primeFactors.filter fun t => t ^ 2 ∣ M).card ≤ 2) (hm : Squarefree m)
    (hMm : M.Coprime m) (hlt : ∀ r, r.Prime → r ∣ m → r ≠ 2 ∧ M < r * oddRad M) :
    FugledeOnClock (M * m) := by
  have hM0 : M ≠ 0 := left_ne_zero_of_mul (NeZero.ne (M * m))
  refine HasCommonComplements.fugledeOnClock (HasCommonComplements.mul_of_squarefree hm hM0
    (fun d t hd hdt => ?_) hMm hlt) ((Finset.card_le_card fun t ht => ?_).trans hM2)
  · -- a factor of `M` prime to its cofactor is `M` or has at most two prime factors
    obtain rfl | ht1 := eq_or_ne t 1
    · exact HasCommonComplements.of_eq hM (by rw [hd, mul_one])
    refine hasCommonComplements_of_card_primeFactors_le_two ?_
    have h1 : 0 < t.primeFactors.card := Finset.card_pos.2 (Nat.nonempty_primeFactors.2 (by
      have : t ≠ 0 := fun h => hM0 (by rw [hd, h, mul_zero])
      lia))
    rw [hd, hdt.primeFactors_mul, Finset.card_union_of_disjoint hdt.disjoint_primeFactors] at hM3
    lia
  · obtain ⟨ht, htt⟩ := Finset.mem_filter.1 ht
    have htp := Nat.prime_of_mem_primeFactors ht
    have htM : t ^ 2 ∣ M := by
      by_cases h : t ∣ m
      · have h1 : t.Coprime M := (hMm.coprime_dvd_right h).symm
        exact absurd (hm t (sq t ▸ (h1.pow_left 2).dvd_of_dvd_mul_left htt)) htp.not_isUnit
      · exact ((htp.coprime_iff_not_dvd.2 h).pow_left 2).dvd_of_dvd_mul_right htt
    exact Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2
      ⟨htp, (dvd_pow_self t two_ne_zero).trans htM, hM0⟩, htM⟩

/-- The same for `M` with at most two prime factors. -/
theorem fugledeOnClock_mul_of_squarefree {M m : ℕ} [NeZero (M * m)] (hM : M.primeFactors.card ≤ 2)
    (hm : Squarefree m) (hMm : M.Coprime m)
    (hlt : ∀ r, r.Prime → r ∣ m → r ≠ 2 ∧ M < r * oddRad M) : FugledeOnClock (M * m) :=
  HasCommonComplements.fugledeOnClock_mul_of_squarefree
    (hasCommonComplements_of_card_primeFactors_le_two hM) (hM.trans (by norm_num))
    ((Finset.card_filter_le _ _).trans hM) hm hMm hlt

/-- For primes `r > B`, when `M ≤ B * oddRad M`. -/
theorem lt_mul_oddRad_of_forall_lt {M m B : ℕ} (hB : 2 ≤ B) (hMB : M ≤ B * oddRad M)
    (h : ∀ r, r.Prime → r ∣ m → B < r) : ∀ r, r.Prime → r ∣ m → r ≠ 2 ∧ M < r * oddRad M :=
  fun r hr hrm => ⟨by have := h r hr hrm; lia,
    hMB.trans_lt (Nat.mul_lt_mul_of_pos_right (h r hr hrm) (oddRad_pos M))⟩

/-- A prime that is at most `B` does not divide `m`, when the primes of `m` are above `B`. -/
theorem coprime_of_forall_lt {q m B : ℕ} (hq : q.Prime) (hqB : q ≤ B)
    (h : ∀ r, r.Prime → r ∣ m → B < r) : q.Coprime m :=
  hq.coprime_iff_not_dvd.2 fun hd => absurd (h q hq hd) (by lia)

/-- **`72 m` pulses**, `m` square-free with all its primes above 24. -/
theorem fugledeOnClock_seventyTwo_mul_of_squarefree {m : ℕ} [NeZero (72 * m)] (hm : Squarefree m)
    (h : ∀ r, r.Prime → r ∣ m → 24 < r) : FugledeOnClock (72 * m) :=
  fugledeOnClock_mul_of_squarefree (by decide +kernel) hm
    (((coprime_of_forall_lt Nat.prime_two (by norm_num) h).pow_left 3).mul_left
      ((coprime_of_forall_lt Nat.prime_three (by norm_num) h).pow_left 2))
    (lt_mul_oddRad_of_forall_lt (by norm_num) (by decide +kernel) h)

/-- **`2^a · p · t² · m` pulses**, for odd primes `p ≠ t` with `2^a < 3 t`, and `m` square-free, prime
to `p`, with all its primes above `2^a · t`. -/
theorem fugledeOnClock_pow_two_mul_prime_mul_prime_sq_mul_of_squarefree {a p t m : ℕ}
    [NeZero (2 ^ a * p * t ^ 2 * m)] (hp : p.Prime) (ht : t.Prime) (hp2 : p ≠ 2) (ht2 : t ≠ 2)
    (hpt : p ≠ t) (hat : 2 ^ a < 3 * t) (hm : Squarefree m) (hpm : p.Coprime m)
    (h : ∀ r, r.Prime → r ∣ m → 2 ^ a * t < r) : FugledeOnClock (2 ^ a * p * t ^ 2 * m) := by
  have hle : t ≤ 2 ^ a * t := Nat.le_mul_of_pos_left t (by positivity)
  have hcpt : p.Coprime t := (Nat.coprime_primes hp ht).2 hpt
  have hcpa : (2 ^ a).Coprime (p * t ^ 2) := (((Nat.coprime_primes Nat.prime_two hp).2
    hp2.symm).mul_right (((Nat.coprime_primes Nat.prime_two ht).2 ht2.symm).pow_right 2)).pow_left a
  have hrad : p * t ≤ oddRad (2 ^ a * p * t ^ 2) := by
    have h1 := oddRad_prime_pow hp hp2 one_ne_zero
    rw [pow_one] at h1
    rw [mul_assoc, oddRad_mul hcpa, oddRad_mul (hcpt.pow_right 2), h1,
      oddRad_prime_pow ht ht2 two_ne_zero]
    exact Nat.le_mul_of_pos_left _ (oddRad_pos _)
  refine HasCommonComplements.fugledeOnClock_mul_of_squarefree
    (hasCommonComplements_pow_two_mul_prime_mul_prime_sq hp ht hp2 ht2 hpt hat) ?_
    (card_sq_primeFactors_pow_two_mul_prime_mul_prime_pow_le hp ht) hm
    ((((coprime_of_forall_lt Nat.prime_two (by have := ht.two_le; lia) h).pow_left a).mul_left
      hpm).mul_left ((coprime_of_forall_lt ht hle h).pow_left 2))
    (lt_mul_oddRad_of_forall_lt (by have := ht.two_le; lia) ?_ h)
  · rw [mul_right_comm, Nat.primeFactors_mul (mul_ne_zero (by positivity)
      (pow_ne_zero 2 ht.ne_zero)) hp.ne_zero, hp.primeFactors]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      (card_primeFactors_pow_mul_pow_le Nat.prime_two ht a 2) (Finset.card_singleton p).le)
  · calc 2 ^ a * p * t ^ 2 = 2 ^ a * t * (p * t) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hrad

/-- **`36 p m` pulses**, `p > 3` a prime, `m` square-free, prime to `p`, with all its primes above
12. -/
theorem fugledeOnClock_thirtySix_mul_prime_mul_of_squarefree {p m : ℕ} [NeZero (36 * p * m)]
    (hp : p.Prime) (hp3 : 3 < p) (hm : Squarefree m) (hpm : p.Coprime m)
    (h : ∀ r, r.Prime → r ∣ m → 12 < r) : FugledeOnClock (36 * p * m) := by
  have hN : 36 * p * m = 2 ^ 2 * p * 3 ^ 2 * m := by ring
  generalize 36 * p * m = N at *
  subst hN
  exact fugledeOnClock_pow_two_mul_prime_mul_prime_sq_mul_of_squarefree hp Nat.prime_three (by lia)
    (by lia) (by lia) (by norm_num) hm hpm h

/-- **`72 p m` pulses**, `p > 3` a prime, `m` square-free, prime to `p`, with all its primes above
24. -/
theorem fugledeOnClock_seventyTwo_mul_prime_mul_of_squarefree {p m : ℕ} [NeZero (72 * p * m)]
    (hp : p.Prime) (hp3 : 3 < p) (hm : Squarefree m) (hpm : p.Coprime m)
    (h : ∀ r, r.Prime → r ∣ m → 24 < r) : FugledeOnClock (72 * p * m) := by
  have hN : 72 * p * m = 2 ^ 3 * p * 3 ^ 2 * m := by ring
  generalize 72 * p * m = N at *
  subst hN
  exact fugledeOnClock_pow_two_mul_prime_mul_prime_sq_mul_of_squarefree hp Nat.prime_three (by lia)
    (by lia) (by lia) (by norm_num) hm hpm h

/-- **`180 m` pulses**, `m` square-free with all its primes above 12. -/
theorem fugledeOnClock_oneHundredEighty_mul_of_squarefree {m : ℕ} [NeZero (180 * m)]
    (hm : Squarefree m) (h : ∀ r, r.Prime → r ∣ m → 12 < r) : FugledeOnClock (180 * m) :=
  have : NeZero (36 * 5 * m) := ‹NeZero (180 * m)›
  fugledeOnClock_thirtySix_mul_prime_mul_of_squarefree (p := 5) Nat.prime_five (by norm_num) hm
    (coprime_of_forall_lt Nat.prime_five (by norm_num) h) h

/-- **`360 m` pulses**, `m` square-free with all its primes above 24. -/
theorem fugledeOnClock_threeHundredSixty_mul_of_squarefree {m : ℕ} [NeZero (360 * m)]
    (hm : Squarefree m) (h : ∀ r, r.Prime → r ∣ m → 24 < r) : FugledeOnClock (360 * m) :=
  have : NeZero (72 * 5 * m) := ‹NeZero (360 * m)›
  fugledeOnClock_seventyTwo_mul_prime_mul_of_squarefree (p := 5) Nat.prime_five (by norm_num) hm
    (coprime_of_forall_lt Nat.prime_five (by norm_num) h) h

/-- **`600 m` pulses**, `m` square-free with all its primes above 40. -/
theorem fugledeOnClock_sixHundred_mul_of_squarefree {m : ℕ} [NeZero (600 * m)]
    (hm : Squarefree m) (h : ∀ r, r.Prime → r ∣ m → 40 < r) : FugledeOnClock (600 * m) :=
  have : NeZero (2 ^ 3 * 3 * 5 ^ 2 * m) := ‹NeZero (600 * m)›
  fugledeOnClock_pow_two_mul_prime_mul_prime_sq_mul_of_squarefree (a := 3) (p := 3) (t := 5)
    Nat.prime_three Nat.prime_five (by decide) (by decide) (by decide) (by norm_num) hm
    (coprime_of_forall_lt Nat.prime_three (by norm_num) h) h

end TilingCanons
