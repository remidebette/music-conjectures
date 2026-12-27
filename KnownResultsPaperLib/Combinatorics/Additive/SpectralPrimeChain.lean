module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralLargePrime

/-!
# Fuglede's conjecture with several large primes

Let `M` have at most two prime factors, and let `q_0, …, q_(k-1)` be primes, each larger than the
length before it: `q_i > M q_0 ⋯ q_(i-1)`. On `M q_0 ⋯ q_(k-1)` pulses a nonempty rhythm tiles if
and only if it is spectral (`TilingCanons.fugledeOnClock_mul_prod_of_growth`). So it is on `72 q r`
pulses for primes `q > 72` and `r > 72 q`.

**Source.** For square-free lengths: G. Somlai, *Fuglede's conjecture on cyclic groups of
square-free order: the case of rapidly growing prime factors*, arXiv:2607.26534v1, Theorem 1.1 p. 3
and Theorem 1.2. The step repeated here is his Proposition 3.2 p. 8 with the common complement that
his remark p. 10 asks for (`SpectralLargePrime.lean`). For tilings: I. Łaba, I. Londner, *Splitting
for integer tilings*, arXiv:2407.11374v1, Corollary 1.4 p. 3 (not used here). The argument in full
is in `notes/problems/fuglede-large-prime.md`, "Several large primes".

**The proof** repeats `HasCommonComplements.prime_mul_of_lt`, whose conclusion is its hypothesis for
the next prime.
-/

@[expose] public section

namespace TilingCanons

open Finset

/-- A prime whose square divides `N q`, for a prime `q > N`, has its square in `N`. -/
theorem sq_dvd_of_sq_dvd_mul_prime {p q N : ℕ} (hN : 0 < N) (hp : p.Prime) (hq : q.Prime)
    (hNq : N < q) (h : p ^ 2 ∣ N * q) : p ^ 2 ∣ N := by
  rcases eq_or_ne p q with rfl | hpq
  · exact absurd (Nat.le_of_dvd hN (Nat.dvd_of_mul_dvd_mul_right hp.pos (sq p ▸ h))) (by lia)
  · exact (Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hq).2 hpq)).dvd_of_dvd_mul_right h

variable {M : ℕ} {q : ℕ → ℕ}

/-- **Common complements with several large primes**; the primes squared in the length are those of
`M`. -/
theorem HasCommonComplements.mul_prod_of_growth (hM0 : 0 < M) (hM : HasCommonComplements M)
    (k : ℕ) (hq : ∀ i < k, (q i).Prime) (hgrow : ∀ i < k, M * ∏ j ∈ range i, q j < q i) :
    HasCommonComplements (M * ∏ j ∈ range k, q j) ∧
      ∀ p, p.Prime → p ^ 2 ∣ M * ∏ j ∈ range k, q j → p ^ 2 ∣ M := by
  induction k with
  | zero =>
    rw [range_zero, prod_empty, mul_one]
    exact ⟨hM, fun _ _ h => h⟩
  | succ k ih =>
    obtain ⟨hN, hsq⟩ := ih (fun i hi => hq i (by lia)) fun i hi => hgrow i (by lia)
    have hqk := hq k (by lia)
    have hlt := hgrow k (by lia)
    have hpos : 0 < M * ∏ j ∈ range k, q j :=
      Nat.mul_pos hM0 (prod_pos fun i hi => (hq i (by have := mem_range.1 hi; lia)).pos)
    rw [prod_range_succ, ← mul_assoc]
    refine ⟨?_, fun p hp h => hsq p hp (sq_dvd_of_sq_dvd_mul_prime hpos hp hqk hlt h)⟩
    rw [mul_comm _ (q k)]
    exact HasCommonComplements.prime_mul_of_lt hqk hlt hN

/-- **Fuglede's conjecture with several large primes.** Let `M` have at most two prime factors. The
conjecture holds on `M q_0 ⋯ q_(k-1)` pulses for primes `q_i > M q_0 ⋯ q_(i-1)`. -/
theorem fugledeOnClock_mul_prod_of_growth {k : ℕ} [NeZero (M * ∏ j ∈ range k, q j)]
    (hM : M.primeFactors.card ≤ 2) (hq : ∀ i < k, (q i).Prime)
    (hgrow : ∀ i < k, M * ∏ j ∈ range i, q j < q i) :
    FugledeOnClock (M * ∏ j ∈ range k, q j) := by
  have hM0 : M ≠ 0 := left_ne_zero_of_mul (NeZero.ne (M * ∏ j ∈ range k, q j))
  obtain ⟨h1, h2⟩ := HasCommonComplements.mul_prod_of_growth (Nat.pos_of_ne_zero hM0)
    (hasCommonComplements_of_card_primeFactors_le_two hM) k hq hgrow
  refine h1.fugledeOnClock ((card_le_card fun p hp => ?_).trans hM)
  obtain ⟨hpf, hp2⟩ := mem_filter.1 hp
  have hpp := Nat.prime_of_mem_primeFactors hpf
  exact Nat.mem_primeFactors.2 ⟨hpp, (dvd_pow_self p two_ne_zero).trans (h2 p hpp hp2), hM0⟩

/-- The square-free case: a product of rapidly growing primes. -/
theorem fugledeOnClock_prod_of_growth {k : ℕ} [NeZero (∏ j ∈ range k, q j)]
    (hq : ∀ i < k, (q i).Prime) (hgrow : ∀ i < k, ∏ j ∈ range i, q j < q i) :
    FugledeOnClock (∏ j ∈ range k, q j) := by
  have : NeZero (1 * ∏ j ∈ range k, q j) := ⟨by rw [one_mul]; exact NeZero.ne _⟩
  exact (fugledeOnClock_mul_prod_of_growth (M := 1) (by simp) hq (by simpa using hgrow)).of_eq
    (one_mul _)

/-- **Fuglede's conjecture on `72 q r` pulses**, for primes `q > 72` and `r > 72 q`. -/
theorem fugledeOnClock_seventyTwo_mul_prime_mul_prime {q r : ℕ} [NeZero (72 * q * r)]
    (hq : q.Prime) (hr : r.Prime) (hq1 : 72 < q) (hr1 : 72 * q < r) :
    FugledeOnClock (72 * q * r) := by
  set s : ℕ → ℕ := fun i => if i = 0 then q else r with hs
  have hprod : 72 * ∏ j ∈ range 2, s j = 72 * q * r := by simp [hs, prod_range_succ, mul_assoc]
  have : NeZero (72 * ∏ j ∈ range 2, s j) := ⟨hprod ▸ NeZero.ne _⟩
  refine (fugledeOnClock_mul_prod_of_growth (M := 72) (k := 2) (q := s)
    (card_primeFactors_pow_mul_pow_le Nat.prime_two Nat.prime_three 3 2) ?_ ?_).of_eq hprod
  · intro i hi
    by_cases h0 : i = 0 <;> simp [hs, h0, hq, hr]
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by lia
    · simpa [hs] using hq1
    · simpa [hs] using hr1

end TilingCanons
