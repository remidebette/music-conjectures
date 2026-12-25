module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralNinety
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralOddSize

/-!
# Fuglede's conjecture on 180 and 252 pulses

On a pulse cycle of `180 = 2² · 3² · 5` or `252 = 2² · 3² · 7` pulses, a nonempty rhythm tiles if
and only if it is spectral (`TilingCanons.fugledeOnClock_oneHundredEighty`,
`TilingCanons.fugledeOnClock_twoHundredFiftyTwo`).

**The proof**, for `36 q` pulses, `q` being 5 or 7, by the number `k` of onsets of a spectral
rhythm:

1. 3 or `q` does not divide `k`: that prime is removed, and two primes are left
   (`SpectralUnusedPrimePower.lean`, `SpectralTwoPrimes.lean`).
2. `4 q` or `9 q` divides `k`: the classes modulo that cofactor give (T1) and (T2)
   (`SpectralCofactorClasses.lean`).
3. `k = 3 q`: the size is odd, and an order is missing among the differences
   (`SpectralOddSize.lean`).
4. `k = 6 q`: one base-3 digit is erased, and two points of `ℤ/4q` complete what is left
   (`SpectralTwoDigitsTiling.lean`, `SpectralNinety.lean`).
5. `k = 15 q`, `21 q`, `33 q` are odd and more than `9 q`, and `k = 30 q` is more than half of the
   pulses: no spectral rhythm has these sizes (`exists_isTiling_of_lt_two_mul_card` for the last).

**Sources.** Lean proofs for these orders exist elsewhere: `asim-v/fuglede-z180-formal` (180) and
`kbtit25/fuglede-zp2q2r-lean` (`p² q² r`); nothing is taken from them. The steps 1 and 4 follow
A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*, preprint (not
refereed), doi:10.5281/zenodo.25109611, Lemma 1 p. 4 and §§3-4 pp. 5-8; his theorems do not cover
180 and 252.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

/-- **More than half.** A spectral set with more than `n / 2` points is the whole cycle. -/
theorem eq_univ_of_lt_two_mul_card {n : ℕ} [NeZero n] {A B : Finset (ZMod n)}
    (h : ZMod.IsSpectralPair A B) (hn : n < 2 * A.card) : A = Finset.univ := by
  classical
  have hz : ∀ x : ZMod n, x ≠ 0 → ∑ a ∈ A, stdAddChar (a * x) = (0 : ℂ) := by
    intro x hx
    have hnd : ¬ Disjoint B (B.image (· + x)) := by
      intro hd
      have h1 := Finset.card_le_univ (B ∪ B.image (· + x))
      rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (add_left_injective x),
        ← h.card_eq, ZMod.card] at h1
      lia
    obtain ⟨b, hb, hb'⟩ := Finset.not_disjoint_iff.1 hnd
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb'
    have := h.sum_stdAddChar_sub_eq_zero hb hc (by simpa using hx)
    simpa using this
  have hA0 : A.card ≠ 0 := by lia
  have key : ((A.card : ℕ) : ℂ) = ∑ a ∈ A, if a = 0 then (n : ℂ) else 0 := by
    have h1 : ∑ x : ZMod n, ∑ a ∈ A, stdAddChar (a * x) = ((A.card : ℕ) : ℂ) := by
      rw [Finset.sum_eq_single 0 (fun x _ hx => hz x hx) (by simp)]
      simp
    rw [← h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar n)
    simp_rw [mul_comm _ a] at this
    rw [this, ZMod.card]
    split_ifs <;> simp
  rw [Finset.sum_ite_eq'] at key
  refine Finset.eq_univ_of_card A ?_
  rw [ZMod.card]
  split_ifs at key with h0
  · exact_mod_cast key
  · exact absurd (by exact_mod_cast key) hA0

/-- A spectral rhythm with more than half of the pulses has them all, so it
tiles with one voice. -/
theorem exists_isTiling_of_lt_two_mul_card {n : ℕ} [NeZero n] {A B : Finset (ZMod n)}
    (h : ZMod.IsSpectralPair A B) (hn : n < 2 * A.card) : ∃ C, IsTiling A C := by
  rw [eq_univ_of_lt_two_mul_card h hn]
  refine ⟨{0}, isTiling_iff_card_mul_and_divSet_inter.2 ⟨by simp, ?_⟩⟩
  ext d
  simp only [Finset.mem_inter, mem_divSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨-, a, rfl, a', rfl, rfl⟩
    simp
  · rintro rfl
    exact ⟨⟨0, Finset.mem_univ _, 0, Finset.mem_univ _, by simp⟩, 0, rfl, 0, rfl, by simp⟩

/-- **The common complement in `ℤ/28`**, of the sets of size 14 with a given spectrum: `{0, 7}` or
`{0, 14}`. -/
theorem complement_twentyEight (Y₀ : Finset (ZMod 28)) :
    ∃ D : Finset (ZMod 28), D.card * 14 = 28 ∧
      ∀ X : Finset (ZMod 28), ZMod.IsSpectralPair X Y₀ → X.card = 14 →
        ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ d₁ ∈ D, ∀ d₂ ∈ D, x₁ - x₂ = d₁ - d₂ → x₁ = x₂ :=
  complement_of_order_four (u := 7) (v := 14) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) Y₀

/-- `p ^ a * s ^ b` has at most two prime factors. -/
theorem card_primeFactors_pow_mul_pow_le {p s : ℕ} (hp : p.Prime) (hs : s.Prime) (a b : ℕ) :
    (p ^ a * s ^ b).primeFactors.card ≤ 2 := by
  refine (Finset.card_le_card fun t ht => ?_).trans (Finset.card_le_two (a := p) (b := s))
  rw [Finset.mem_insert, Finset.mem_singleton]
  have htp := Nat.prime_of_mem_primeFactors ht
  rcases htp.dvd_mul.1 (Nat.dvd_of_mem_primeFactors ht) with h1 | h1
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq htp hp).1 (htp.dvd_of_dvd_pow h1))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq htp hs).1 (htp.dvd_of_dvd_pow h1))

/-- **`36 q` pulses**, for a prime `q > 3`: Fuglede's conjecture holds if the sets of size `2 q` of
`ℤ/4q` with a given spectrum have a common complement. -/
theorem fugledeOnClock_of_complement {N q : ℕ} [NeZero N] [NeZero (2 ^ 2 * q)] (hN : N = 36 * q)
    (hq : q.Prime) (hq3 : 3 < q)
    (hD : ∀ Y₀ : Finset (ZMod (2 ^ 2 * q)), ∃ D : Finset (ZMod (2 ^ 2 * q)),
      D.card * (2 * q) = 2 ^ 2 * q ∧ ∀ X : Finset (ZMod (2 ^ 2 * q)), ZMod.IsSpectralPair X Y₀ →
        X.card = 2 * q → ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ d₁ ∈ D, ∀ d₂ ∈ D, x₁ - x₂ = d₁ - d₂ → x₁ = x₂) :
    FugledeOnClock N := by
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 (by lia)
  have h3q : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).2 (by lia)
  intro A hA
  constructor
  · rintro ⟨B, hB⟩
    refine (isSpectral_of_isTiling_of_card_sq_primeFactors_le_two ?_ hB).1
    refine (Finset.card_le_card (t := {2, 3}) fun t ht => ?_).trans Finset.card_le_two
    obtain ⟨ht, htt⟩ := Finset.mem_filter.1 ht
    have htp := Nat.prime_of_mem_primeFactors ht
    have key : t ∣ 36 := by
      rcases htp.dvd_mul.1 (hN ▸ Nat.dvd_of_mem_primeFactors ht) with h1 | h1
      · exact h1
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq htp hq).1 h1
        refine Nat.dvd_of_mul_dvd_mul_left htp.pos (?_ : t * t ∣ t * 36)
        rw [← sq, mul_comm t 36, ← hN]
        exact htt
    rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num] at key
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases htp.dvd_mul.1 key with h1 | h1
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq htp Nat.prime_two).1 (htp.dvd_of_dvd_pow h1))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq htp Nat.prime_three).1 (htp.dvd_of_dvd_pow h1))
  · intro hs
    obtain ⟨B, h⟩ := ZMod.isSpectral_iff.1 ((isSpectral_iff_zmod_isSpectral A).1 hs)
    have hk : A.card ≤ 36 * q := by
      calc A.card ≤ (Finset.univ : Finset (ZMod N)).card := Finset.card_le_univ _
        _ = 36 * q := by rw [Finset.card_univ, ZMod.card, hN]
    have hq0 := hq.pos
    by_cases h3k : 3 ∣ A.card
    swap
    · exact exists_isTiling_of_not_dvd_card_pow (p := 3) (e := 2) (b := 2 ^ 2 * q) (by lia)
        Nat.prime_three (by norm_num) (Nat.Coprime.mul_right (by norm_num) h3q)
        (fugledeOnClock_of_card_primeFactors_le_two (by
          simpa using card_primeFactors_pow_mul_pow_le Nat.prime_two hq 2 1)) hA h h3k
    by_cases hqk : q ∣ A.card
    swap
    · have : NeZero (2 ^ 2 * 3 ^ 2) := ⟨by norm_num⟩
      exact exists_isTiling_of_not_dvd_card_pow (p := q) (e := 1) (b := 2 ^ 2 * 3 ^ 2) (by lia)
        hq (by lia) (Nat.Coprime.mul_right (h2q.symm.pow_right 2) (h3q.symm.pow_right 2))
        (fugledeOnClock_of_card_primeFactors_le_two
          (card_primeFactors_pow_mul_pow_le Nat.prime_two Nat.prime_three 2 2)) hA h hqk
    obtain ⟨m, hm⟩ := h3q.mul_dvd_of_dvd_of_dvd h3k hqk
    by_cases h4 : 2 ^ 2 * q ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := 3) (k := 2) (r := 2 ^ 2 * q) (by lia)
        Nat.prime_three (by lia) (Nat.Coprime.mul_right (by norm_num) h3q) hA h h4
    by_cases h9 : 3 ^ 2 * q ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := 2) (k := 2) (r := 3 ^ 2 * q) (by lia)
        Nat.prime_two (by lia) (Nat.Coprime.mul_right (by norm_num) h2q) hA h h9
    have hm12 : m ≤ 12 := by
      refine Nat.le_of_mul_le_mul_left (?_ : 3 * q * m ≤ 3 * q * 12) (by lia)
      lia
    have hm4 : ¬ 4 ∣ m := fun ⟨u, hu⟩ => h4 ⟨3 * u, by rw [hm, hu]; ring⟩
    have hm3 : ¬ 3 ∣ m := fun ⟨u, hu⟩ => h9 ⟨u, by rw [hm, hu]; ring⟩
    -- an odd size is at most the odd part of the length
    have hodd : ¬ 2 ∣ m → 3 * q * m ≤ 9 * q := by
      intro h2
      have h5 : ¬ 2 ∣ A.card := by
        rw [hm]
        intro h6
        rcases Nat.prime_two.dvd_mul.1 h6 with h7 | h7
        · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).1
            (Nat.Coprime.mul_right (by norm_num) h2q) h7
        · exact h2 h7
      have := card_le_of_not_dvd (p := 2) (k := 2) (r := 3 ^ 2 * q) (by lia) Nat.prime_two (by lia)
        (Nat.Coprime.mul_right (by norm_num) h2q) h h5
      rw [← h.card_eq, hm] at this
      lia
    have hcases : m = 1 ∨ m = 2 ∨ m = 10 := by
      by_cases h2 : 2 ∣ m
      · lia
      · have := Nat.le_of_mul_le_mul_left (by linarith [hodd h2] : 3 * q * m ≤ 3 * q * 3) (by lia)
        lia
    rcases hcases with rfl | rfl | rfl
    · have hN' : N = 2 ^ 2 * (3 ^ (1 + 1) * q) := by lia
      subst hN'
      exact exists_isTiling_of_card_eq_pow_mul (e := 2) (p := 3) (n := 1) Nat.prime_three hq
        (by norm_num) hq3 h (by rw [hm]; ring)
    · refine exists_isTiling_of_twoDigits_of_eq (p := 3) (b := 2 ^ 2 * q) (c := 2 * q) (by lia)
        (Nat.Coprime.mul_right (by norm_num) h3q) (by norm_num) h (by rw [hm]; ring) ?_ (by lia) hD
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).1
        (Nat.Coprime.mul_right (by norm_num) h3q)
    · exact exists_isTiling_of_lt_two_mul_card h (by lia)

/-- **Fuglede's conjecture on 180 pulses.** -/
theorem fugledeOnClock_oneHundredEighty : FugledeOnClock 180 := by
  have : NeZero (2 ^ 2 * 5) := ⟨by norm_num⟩
  exact fugledeOnClock_of_complement (q := 5) (by norm_num) Nat.prime_five (by norm_num)
    complement_twenty

/-- **Fuglede's conjecture on 252 pulses.** -/
theorem fugledeOnClock_twoHundredFiftyTwo : FugledeOnClock 252 := by
  have : NeZero (2 ^ 2 * 7) := ⟨by norm_num⟩
  exact fugledeOnClock_of_complement (q := 7) (by norm_num) (by decide) (by norm_num)
    complement_twentyEight

end TilingCanons
