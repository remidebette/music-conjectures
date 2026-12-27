module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralLargePrime
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralOneHundredEighty
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralTwoPowOddPrimeSq

/-!
# Fuglede's conjecture with several large primes

Let `ℤ/M` have common complements (`SpectralSharedComplement.lean`), with at most two primes squared
in `M`, and let `q_0, …, q_(k-1)` be primes, each larger than the length before it:
`q_i > M q_0 ⋯ q_(i-1)`. On `M q_0 ⋯ q_(k-1)` pulses a nonempty rhythm tiles if and only if it is
spectral (`TilingCanons.HasCommonComplements.fugledeOnClock_mul_prod_of_growth`). The starting length
`M` can be:

* any length with at most two prime factors (`fugledeOnClock_mul_prod_of_growth`): so `72 q r` pulses
  for primes `q > 72` and `r > 72 q`;
* `p^a q r` with `q`, `r` odd (`SpectralThreePrimes.lean`), and `p² q s` with `s < p` and `q` odd
  (`SpectralNinety.lean`);
* `36 p` with `p > 3` (`SpectralOneHundredEighty.lean`): so `180 r` pulses for every prime `r > 180`;
* `2^a p t²` with `p < t` odd and `2^a < 2 t` (`SpectralTwoPowOddPrimeSq.lean`): so `600 r` pulses for
  every prime `r > 600`.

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

/-- **Fuglede's conjecture with several large primes.** Let `M` have common complements and at most two
squared primes. The conjecture holds on `M q_0 ⋯ q_(k-1)` pulses for primes
`q_i > M q_0 ⋯ q_(i-1)`. -/
theorem HasCommonComplements.fugledeOnClock_mul_prod_of_growth {k : ℕ}
    [NeZero (M * ∏ j ∈ range k, q j)] (hM : HasCommonComplements M)
    (hM2 : (M.primeFactors.filter fun t => t ^ 2 ∣ M).card ≤ 2) (hq : ∀ i < k, (q i).Prime)
    (hgrow : ∀ i < k, M * ∏ j ∈ range i, q j < q i) :
    FugledeOnClock (M * ∏ j ∈ range k, q j) := by
  have hM0 : M ≠ 0 := left_ne_zero_of_mul (NeZero.ne (M * ∏ j ∈ range k, q j))
  obtain ⟨h1, h2⟩ := HasCommonComplements.mul_prod_of_growth (Nat.pos_of_ne_zero hM0) hM k hq hgrow
  refine h1.fugledeOnClock ((card_le_card fun p hp => ?_).trans hM2)
  obtain ⟨hpf, hp2⟩ := mem_filter.1 hp
  have hpp := Nat.prime_of_mem_primeFactors hpf
  have hpM := h2 p hpp hp2
  exact mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hpp, (dvd_pow_self p two_ne_zero).trans hpM, hM0⟩, hpM⟩

/-- The case of one large prime. -/
theorem HasCommonComplements.fugledeOnClock_mul_prime_of_lt {r : ℕ} [NeZero (M * r)]
    (hM : HasCommonComplements M) (hM2 : (M.primeFactors.filter fun t => t ^ 2 ∣ M).card ≤ 2)
    (hr : r.Prime) (hMr : M < r) : FugledeOnClock (M * r) := by
  have : NeZero (M * ∏ _j ∈ range 1, r) := ⟨by simpa using NeZero.ne (M * r)⟩
  exact (HasCommonComplements.fugledeOnClock_mul_prod_of_growth (q := fun _ => r) (k := 1) hM hM2
    (fun _ _ => hr) (fun i hi => by obtain rfl : i = 0 := by lia
                                    simpa using hMr)).of_eq (by simp)

/-- **Two prime factors in the starting length.** -/
theorem fugledeOnClock_mul_prod_of_growth {k : ℕ} [NeZero (M * ∏ j ∈ range k, q j)]
    (hM : M.primeFactors.card ≤ 2) (hq : ∀ i < k, (q i).Prime)
    (hgrow : ∀ i < k, M * ∏ j ∈ range i, q j < q i) :
    FugledeOnClock (M * ∏ j ∈ range k, q j) :=
  HasCommonComplements.fugledeOnClock_mul_prod_of_growth
    (hasCommonComplements_of_card_primeFactors_le_two hM) ((card_filter_le _ _).trans hM) hq hgrow

/-- **`36 p r` pulses**, for primes `p > 3` and `r > 36 p`. -/
theorem fugledeOnClock_thirtySix_mul_prime_mul_prime {p r : ℕ} [NeZero (36 * p * r)] (hp : p.Prime)
    (hr : r.Prime) (hp3 : 3 < p) (hpr : 36 * p < r) : FugledeOnClock (36 * p * r) :=
  HasCommonComplements.fugledeOnClock_mul_prime_of_lt
    (hasCommonComplements_thirtySix_mul_prime hp hp3)
    (card_sq_primeFactors_thirtySix_mul_prime_le hp) hr hpr

/-- **`180 r` pulses**, for every prime `r > 180`. -/
theorem fugledeOnClock_oneHundredEighty_mul_prime {r : ℕ} [NeZero (180 * r)] (hr : r.Prime)
    (h : 180 < r) : FugledeOnClock (180 * r) :=
  have : NeZero (36 * 5 * r) := ‹NeZero (180 * r)›
  fugledeOnClock_thirtySix_mul_prime_mul_prime (p := 5) Nat.prime_five hr (by norm_num) h

/-- **`2^a · p · t² · r` pulses**, for odd primes `p < t` with `2^a < 2 t` and a prime `r` larger than
`2^a · p · t²`. -/
theorem fugledeOnClock_pow_two_mul_prime_mul_prime_sq_mul_prime {a p t r : ℕ}
    [NeZero (2 ^ a * p * t ^ 2 * r)] (hp : p.Prime) (ht : t.Prime) (hr : r.Prime) (hp2 : p ≠ 2)
    (hpt : p < t) (hat : 2 ^ a < 2 * t) (h : 2 ^ a * p * t ^ 2 < r) :
    FugledeOnClock (2 ^ a * p * t ^ 2 * r) :=
  HasCommonComplements.fugledeOnClock_mul_prime_of_lt
    (hasCommonComplements_pow_two_mul_prime_mul_prime_sq hp ht hp2 hpt hat)
    (card_sq_primeFactors_pow_two_mul_prime_mul_prime_sq_le hp ht) hr h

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
