module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralLargePrime

/-!
# Fuglede's conjecture with several large primes

Let `M` have at most two prime factors, let `B ≥ 1` be at least every prime whose square divides
`M`, and let `q_0, …, q_(k-1)` be primes with `q_i > B^(k-1-i) M q_0 ⋯ q_(i-1)`. On
`M q_0 ⋯ q_(k-1)` pulses a nonempty rhythm tiles if and only if it is spectral
(`TilingCanons.fugledeOnClock_mul_prod_of_growth`). For `M` square-free, `B = 1`.

**Source.** For square-free lengths: G. Somlai, *Fuglede's conjecture on cyclic groups of
square-free order: the case of rapidly growing prime factors*, arXiv:2607.26534v1, Theorem 1.1 p. 3
and Theorem 1.2. The step repeated here is his Proposition 3.2 p. 8, with what `M` with repeated
primes needs added (`SpectralLargePrime.lean`). For tilings: I. Łaba, I. Londner, *Splitting for integer
tilings*, arXiv:2407.11374v1, Corollary 1.4 p. 3 (not used here). The argument in full is in
`notes/problems/fuglede-large-prime.md`, "Several large primes".

**The proof** repeats `SpectralSatisfyT1T2.prime_mul_of_lt`. That step from `N` to `q N` asks for
(T1) on `p N` for the primes `p` with `p² ∣ N`. Such a `p` has `p² ∣ M`, so the statement is proved
for all the lengths `c M q_0 ⋯ q_(k-1)` at once, `c` made of these primes; this costs the powers of
`B`.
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

variable {M B : ℕ} {q : ℕ → ℕ}

/-- **(T1) and (T2) with several large primes**, for all the multiples `c M`, `c` a product of
primes whose square divides `M`. -/
theorem spectralSatisfyT1T2_mul_prod_of_growth (hM0 : 0 < M) (hB : 0 < B)
    (hMB : ∀ p, p.Prime → p ^ 2 ∣ M → p ≤ B)
    (hbase : ∀ c, 0 < c → (∀ p, p.Prime → p ∣ c → p ^ 2 ∣ M) → SpectralSatisfyT1T2 (c * M))
    (k : ℕ) : ∀ c, 0 < c → (∀ p, p.Prime → p ∣ c → p ^ 2 ∣ M) → (∀ i < k, (q i).Prime) →
      (∀ i < k, c * B ^ (k - 1 - i) * (M * ∏ j ∈ range i, q j) < q i) →
      SpectralSatisfyT1T2 (c * (M * ∏ j ∈ range k, q j)) ∧
        ∀ p, p.Prime → p ^ 2 ∣ c * (M * ∏ j ∈ range k, q j) → p ^ 2 ∣ M := by
  induction k with
  | zero =>
    intro c hc hcM _ _
    simp only [range_zero, prod_empty, mul_one]
    refine ⟨hbase c hc hcM, fun p hp h => ?_⟩
    by_cases hpc : p ∣ c
    · exact hcM p hp hpc
    · exact (Nat.Coprime.pow_left 2 ((hp.coprime_iff_not_dvd).2 hpc)).dvd_of_dvd_mul_left h
  | succ k ih =>
    intro c hc hcM hq hgrow
    have hq' : ∀ i < k, (q i).Prime := fun i hi => hq i (by lia)
    -- one power of `B` pays for a factor `p ≤ B`
    have hpay : ∀ c', c' ≤ c * B → ∀ i < k,
        c' * B ^ (k - 1 - i) * (M * ∏ j ∈ range i, q j) < q i := fun c' hc' i hi => by
      refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) (hgrow i (by lia))
      rw [show k + 1 - 1 - i = k - 1 - i + 1 by lia, pow_succ', ← mul_assoc]
      exact Nat.mul_le_mul_right _ hc'
    obtain ⟨hN, hsq⟩ := ih c hc hcM hq' (hpay c (Nat.le_mul_of_pos_right c hB))
    have hqk := hq k (by lia)
    have hlt : c * (M * ∏ j ∈ range k, q j) < q k := by simpa using hgrow k (by lia)
    have hpos : 0 < c * (M * ∏ j ∈ range k, q j) :=
      Nat.mul_pos hc (Nat.mul_pos hM0 (prod_pos fun i hi => (hq' i (mem_range.1 hi)).pos))
    have hsucc : c * (M * ∏ j ∈ range (k + 1), q j) = c * (M * ∏ j ∈ range k, q j) * q k := by
      rw [prod_range_succ]; ring
    rw [hsucc]
    refine ⟨?_, fun p hp h => hsq p hp (sq_dvd_of_sq_dvd_mul_prime hpos hp hqk hlt h)⟩
    rw [mul_comm _ (q k)]
    refine SpectralSatisfyT1T2.prime_mul_of_lt hqk hlt hN fun p _ hp hpN L Λ hL hLΛ => ?_
    have hpM := hsq p hp hpN
    obtain ⟨h1, -⟩ := ih (p * c) (Nat.mul_pos hp.pos hc) (fun r hr hrc => by
      rcases (hr.dvd_mul).1 hrc with h0 | h0
      · rwa [(Nat.prime_dvd_prime_iff_eq hr hp).1 h0]
      · exact hcM r hr h0) hq' (hpay _ (by
        rw [mul_comm p]; exact Nat.mul_le_mul_left c (hMB p hp hpM)))
    rw [mul_assoc] at h1
    exact (h1 L Λ hL hLΛ).1

/-- **Fuglede's conjecture with several large primes.** Let `M` have at most two prime factors, and
let `B ≥ 1` be at least every prime whose square divides `M`. The conjecture holds on
`M q_0 ⋯ q_(k-1)` pulses for primes `q_i > B^(k-1-i) M q_0 ⋯ q_(i-1)`. -/
theorem fugledeOnClock_mul_prod_of_growth {k : ℕ} [NeZero (M * ∏ j ∈ range k, q j)]
    (hM : M.primeFactors.card ≤ 2) (hB : 0 < B) (hMB : ∀ p, p.Prime → p ^ 2 ∣ M → p ≤ B)
    (hq : ∀ i < k, (q i).Prime)
    (hgrow : ∀ i < k, B ^ (k - 1 - i) * (M * ∏ j ∈ range i, q j) < q i) :
    FugledeOnClock (M * ∏ j ∈ range k, q j) := by
  have hM0 : M ≠ 0 := left_ne_zero_of_mul (NeZero.ne (M * ∏ j ∈ range k, q j))
  obtain ⟨h1, h2⟩ := spectralSatisfyT1T2_mul_prod_of_growth (Nat.pos_of_ne_zero hM0) hB hMB
    (fun c hc hcM => spectralSatisfyT1T2_of_card_primeFactors_le_two ((card_le_card fun p hp => by
      obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.1 hp
      refine Nat.mem_primeFactors.2 ⟨hpp, ?_, hM0⟩
      rcases (hpp.dvd_mul).1 hpd with h0 | h0
      · exact (dvd_pow_self p two_ne_zero).trans (hcM p hpp h0)
      · exact h0).trans hM)) k 1 one_pos
    (fun p hp h => absurd (Nat.dvd_one.1 h) hp.ne_one) hq (by simpa using hgrow)
  rw [one_mul] at h1 h2
  refine h1.fugledeOnClock ((card_le_card fun p hp => ?_).trans hM)
  obtain ⟨hpf, hp2⟩ := mem_filter.1 hp
  have hpp := Nat.prime_of_mem_primeFactors hpf
  exact Nat.mem_primeFactors.2 ⟨hpp, (dvd_pow_self p two_ne_zero).trans (h2 p hpp hp2), hM0⟩

/-- The square-free case: a product of rapidly growing primes. -/
theorem fugledeOnClock_prod_of_growth {k : ℕ} [NeZero (∏ j ∈ range k, q j)]
    (hq : ∀ i < k, (q i).Prime) (hgrow : ∀ i < k, ∏ j ∈ range i, q j < q i) :
    FugledeOnClock (∏ j ∈ range k, q j) := by
  have : NeZero (1 * ∏ j ∈ range k, q j) := ⟨by rw [one_mul]; exact NeZero.ne _⟩
  exact (fugledeOnClock_mul_prod_of_growth (M := 1) (B := 1) (by simp) one_pos
    (fun p hp h => absurd (Nat.dvd_one.1 ((dvd_pow_self p two_ne_zero).trans h)) hp.ne_one) hq
    (by simpa using hgrow)).of_eq (one_mul _)

/-- **Fuglede's conjecture on `72 q r` pulses**, for primes `q > 216` and `r > 72 q`. -/
theorem fugledeOnClock_seventyTwo_mul_prime_mul_prime {q r : ℕ} [NeZero (72 * q * r)]
    (hq : q.Prime) (hr : r.Prime) (hq1 : 216 < q) (hr1 : 72 * q < r) :
    FugledeOnClock (72 * q * r) := by
  set s : ℕ → ℕ := fun i => if i = 0 then q else r with hs
  have hprod : 72 * ∏ j ∈ range 2, s j = 72 * q * r := by simp [hs, prod_range_succ, mul_assoc]
  have : NeZero (72 * ∏ j ∈ range 2, s j) := ⟨hprod ▸ NeZero.ne _⟩
  refine (fugledeOnClock_mul_prod_of_growth (M := 72) (B := 3) (k := 2) (q := s)
    (card_primeFactors_pow_mul_pow_le Nat.prime_two Nat.prime_three 3 2) (by norm_num) ?_ ?_
    ?_).of_eq hprod
  · intro p hp h
    have : p ∣ 2 ^ 3 * 3 ^ 2 := (dvd_pow_self p two_ne_zero).trans h
    rcases (hp.dvd_mul).1 this with h0 | h0
    · exact (Nat.le_of_dvd two_pos (hp.dvd_of_dvd_pow h0)).trans (by norm_num)
    · exact Nat.le_of_dvd three_pos (hp.dvd_of_dvd_pow h0)
  · intro i hi
    by_cases h0 : i = 0 <;> simp [hs, h0, hq, hr]
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by lia
    · simpa [hs] using hq1
    · simpa [hs] using hr1

end TilingCanons
