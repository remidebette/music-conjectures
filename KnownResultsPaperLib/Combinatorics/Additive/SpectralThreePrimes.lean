module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralUnusedPrimePower

/-!
# Fuglede's conjecture on pulse cycles of `p ^ a * q * r` pulses

For three different primes `p`, `q`, `r` with `q` and `r` odd, a nonempty rhythm of a cycle of
`p ^ a * q * r` pulses tiles it if and only if it is spectral
(`TilingCanons.fugledeOnClock_prime_pow_mul_prime_mul_prime`): so on 30 and 60 pulses
(`fugledeOnClock_thirty`, `fugledeOnClock_sixty`), and on 42, 66, 70, 84, 105, 120, …

**Sources.** T. Zhang, *A group ring approach to Fuglede's conjecture in cyclic groups*,
Combinatorica 44 (2024) 393-416, Theorem 1.2, p. 2 of arXiv:2210.15174v2 (both directions on
`ℤ/p^n q r`, any three different primes). It is also a case of
A. Uyar, *Fuglede's conjecture on cyclic groups of orders
p^n m and p^n q^a m*, preprint, doi:10.5281/zenodo.25109611, Theorem A p. 1 (`p ^ n * m` with `m`
square-free), with a Lean proof of its own; for `a ≤ 1` the order is square-free, the case of
H. Tan, Y. Zhang, preprint, arXiv:2610.02218v1, Thm 1.1 p. 3. The proof here is shorter, with
the steps proved in the files it imports:

1. Tile ⇒ spectral: at most one prime is squared in the order (`SpectralCanons.lean`).
2. If `q` does not divide the size, `q` can be removed (`exists_isTiling_of_not_dvd_card`, Uyar,
   Lemma 1 p. 4), leaving `p ^ a * r` pulses, two primes (`SpectralTwoPrimes.lean`). The same
   for `r`.
3. Otherwise `q r` divides the size, the cofactor of `p ^ a`, and the rhythm tiles
   (`exists_isTiling_of_dvd_card_of_eq`, after G. Kiss, R. D. Malikiosis, G. Somlai, M. Vizer,
   Analysis & PDE 13 (2020), Lemma 6.1 pp. 17-18 of arXiv:1807.02844v3).

`scripts/fuglede_three_primes.py` lists, for orders with three primes, the sizes that these steps
leave: none for `p ^ a * q * r`; 15 on 90 pulses, 15 and 30 on 180.
-/

@[expose] public section

namespace TilingCanons

/-- `p ^ a * s ^ b` has at most two prime factors. -/
theorem card_primeFactors_pow_mul_pow_le {p s : ℕ} (hp : p.Prime) (hs : s.Prime) (a b : ℕ) :
    (p ^ a * s ^ b).primeFactors.card ≤ 2 := by
  refine (Finset.card_le_card fun t ht => ?_).trans (Finset.card_le_two (a := p) (b := s))
  rw [Finset.mem_insert, Finset.mem_singleton]
  have htp := Nat.prime_of_mem_primeFactors ht
  rcases htp.dvd_mul.1 (Nat.dvd_of_mem_primeFactors ht) with h1 | h1
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq htp hp).1 (htp.dvd_of_dvd_pow h1))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq htp hs).1 (htp.dvd_of_dvd_pow h1))

/-- At most two primes are repeated in `m * q` if `m` has at most two prime factors. -/
theorem card_sq_primeFactors_mul_prime_le {m q : ℕ} (hm0 : m ≠ 0) (hq : q.Prime)
    (hm : m.primeFactors.card ≤ 2) :
    ((m * q).primeFactors.filter fun t => t ^ 2 ∣ m * q).card ≤ 2 := by
  refine (Finset.card_le_card fun t ht => ?_).trans hm
  obtain ⟨ht, htt⟩ := Finset.mem_filter.1 ht
  have htp := Nat.prime_of_mem_primeFactors ht
  refine Nat.mem_primeFactors.2 ⟨htp, ?_, hm0⟩
  rcases htp.dvd_mul.1 (Nat.dvd_of_mem_primeFactors ht) with h1 | h1
  · exact h1
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq htp hq).1 h1
    exact Nat.dvd_of_mul_dvd_mul_right htp.pos (sq t ▸ htt)

/-- **Fuglede's conjecture on a pulse cycle of `p ^ a * q * r` pulses**, for three different
primes with `q` and `r` odd. -/
theorem fugledeOnClock_prime_pow_mul_prime_mul_prime {p q r a : ℕ} [NeZero (p ^ a * q * r)]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) : FugledeOnClock (p ^ a * q * r) := by
  have hpa : p ^ a ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hcpq : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  have hcpr : p.Coprime r := (Nat.coprime_primes hp hr).2 hpr
  have hcqr : q.Coprime r := (Nat.coprime_primes hq hr).2 hqr
  intro A hA
  constructor
  · -- tile ⇒ spectral: at most two primes are squared in the order
    rintro ⟨B, hB⟩
    exact (isSpectral_of_isTiling_of_card_sq_primeFactors_le_two
      (card_sq_primeFactors_mul_prime_le (mul_ne_zero hpa hq.ne_zero) hr
        (by simpa using card_primeFactors_pow_mul_pow_le hp hq a 1)) hB).1
  · -- spectral ⇒ tile
    intro hs
    obtain ⟨B, h⟩ := ZMod.isSpectral_iff.1 ((isSpectral_iff_zmod_isSpectral A).1 hs)
    by_cases hqk : q ∣ A.card
    · by_cases hrk : r ∣ A.card
      · exact exists_isTiling_of_dvd_card_of_eq (k := a) (r := q * r) (by ring) hp
          (Nat.mul_pos hq.pos hr.pos) (Nat.Coprime.mul_right hcpq hcpr) hA h
          (hcqr.mul_dvd_of_dvd_of_dvd hqk hrk)
      · have : NeZero (p ^ a * q) := ⟨mul_ne_zero hpa hq.ne_zero⟩
        exact exists_isTiling_of_not_dvd_card (p := r) (b := p ^ a * q) (by ring) hr hr2
          (Nat.Coprime.mul_right (hcpr.symm.pow_right a) hcqr.symm)
          (fugledeOnClock_prime_pow_mul_prime hp hq hpq) hA h hrk
    · have : NeZero (p ^ a * r) := ⟨mul_ne_zero hpa hr.ne_zero⟩
      exact exists_isTiling_of_not_dvd_card (p := q) (b := p ^ a * r) (by ring) hq hq2
        (Nat.Coprime.mul_right (hcpq.symm.pow_right a) hcqr)
        (fugledeOnClock_prime_pow_mul_prime hp hr hpr) hA h hqk

/-- The 30-pulse cycle. -/
theorem fugledeOnClock_thirty : FugledeOnClock 30 := by
  have : NeZero (2 ^ 1 * 3 * 5) := ⟨by norm_num⟩
  exact (fugledeOnClock_prime_pow_mul_prime_mul_prime (p := 2) (q := 3) (r := 5) (a := 1)
    Nat.prime_two Nat.prime_three Nat.prime_five (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).of_eq (by norm_num)

/-- The 60-pulse cycle. -/
theorem fugledeOnClock_sixty : FugledeOnClock 60 := by
  have : NeZero (2 ^ 2 * 3 * 5) := ⟨by norm_num⟩
  exact (fugledeOnClock_prime_pow_mul_prime_mul_prime (p := 2) (q := 3) (r := 5) (a := 2)
    Nat.prime_two Nat.prime_three Nat.prime_five (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).of_eq (by norm_num)

end TilingCanons
