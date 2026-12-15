module

public import KnownResultsPaperLib.Combinatorics.Additive.SandsTwoPrimes
public import PaperLib.Combinatorics.IntegerTiling.TwoPrimeCyclotomic

/-!
# Pulse cycles of `p² q²` pulses are good: no Vuza canon on 36, 100, 225 pulses

A. D. Sands, *On the factorisation of finite abelian groups*, Acta Math. Acad. Sci. Hungar. 8
(1957) 65–86, doi:10.1007/BF02025232, Thm 3 p. 74: the cyclic group of order `p² q²` (`p ≠ q`
primes) is good. It is the third case of the classification of the good cyclic groups (E. Amiot,
*Music Through Fourier Space*, Springer 2016, Thm 3.30 p. 69), after `isGoodClock_prime_pow` and
`isGoodClock_prime_pow_mul_prime`.

In music: on a pulse cycle of 36 (`2² 3²`), 100 (`2² 5²`) or 225 (`3² 5²`) pulses, every rhythmic
tiling canon repeats, in its rhythm or in its pattern of entries, after fewer pulses than the
cycle. Below 72 pulses, 36 is the only length of this form.

## The proof (Sands', p. 74)

Let `A ⊕ B = ℤ/p² q²`. If one voice has a prime-power number of onsets, Sands' Thm 2 applies
(`isPeriodic_or_of_card_dvd_prime_pow`, proved in `SandsTwoPrimes.lean` for two primes). Otherwise
both voices have `p q` onsets, and `Φ_N` divides the mask polynomial of one of them, say `A`
(PaperLib's `ZMod.IsTiling.cyclotomic_dvd_or`). By de Bruijn's theorem on vanishing sums of roots of
unity of order `p^a q^b` (N. G. de Bruijn, *On the factorization of cyclic groups*, Indag. Math.
15 (1953) 370–377, Thm 2 p. 374, which Sands cites; in PaperLib as
`ZMod.cyclotomic_dvd_maskPoly_iff_nonneg_fiber_decomp`, `TwoPrimeCyclotomic.lean`, credited to
de Bruijn and Lam–Leung; AI-written, agent-reviewed only), the indicator of `A` is a sum, with
nonnegative integer coefficients, of `P` cosets of the subgroup of order `p` and `Q` cosets of the
subgroup of order `q`. Counting onsets, `p q = p P + q Q`, so `P = 0` or `Q = 0`: `A` is a union of
cosets of one of the two subgroups, so it repeats after `N/p` or `N/q` pulses
(`vadd_eq_self_of_eq_sum_stdFiber`).

Ours: the Lean. The proof is Sands'.
-/

@[expose] public section

open scoped Pointwise
open Polynomial

namespace TilingCanons

open ZMod

variable {M p q : ℕ}

/-- A set whose indicator is a nonnegative combination of cosets of the subgroup of order `r`
repeats after `M / r` pulses. -/
theorem vadd_eq_self_of_eq_sum_stdFiber [NeZero M] {r : ℕ} (hr : r.Prime) (hrM : r ∣ M)
    {A : Finset (ZMod M)} (c : ZMod M → ℕ)
    (hw : setWeight A = ∑ a : ZMod M, (c a : ℤ) • setWeight (a +ᵥ stdFiber (M := M) r)) :
    ((M / r : ℕ) : ZMod M) +ᵥ A = A := by
  set t : ZMod M := ((M / r : ℕ) : ZMod M)
  have hgrid : ∀ (a x : ZMod M), x + t ∈ a +ᵥ stdFiber (M := M) r ↔
      x ∈ a +ᵥ stdFiber (M := M) r := by
    intro a x
    rw [vadd_stdFiber_eq_grid hr hrM, mem_grid_iff, mem_grid_iff]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z - 1, by rw [mul_sub, mul_one, ← add_sub_assoc, ← hz, add_sub_cancel_right]⟩
    · rintro ⟨z, hz⟩
      exact ⟨z + 1, by rw [hz, mul_add, mul_one, add_assoc]⟩
  have hA : ∀ x, setWeight A (x + t) = setWeight A x := by
    intro x
    rw [hw]
    simp only [Finset.sum_apply, Pi.smul_apply, setWeight_apply, hgrid]
  refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [Finset.card_vadd_finset])
  obtain ⟨x, hx, rfl⟩ := Finset.mem_vadd_finset.mp hy
  rw [vadd_eq_add, add_comm]
  by_contra hn
  have h1 := hA x
  simp [setWeight_apply, hx, hn] at h1

/-- The number of onsets, read on the indicator. -/
theorem sum_setWeight [NeZero M] (S : Finset (ZMod M)) : ∑ x, setWeight S x = (S.card : ℤ) := by
  simp [setWeight_apply]

/-- On `M` pulses with prime factors `p` and `q`, a voice of `p q` onsets whose mask is divisible
by `Φ_M` repeats after `M/p` or `M/q` pulses (Sands 1957, p. 74, through de Bruijn's Thm 2). -/
theorem isPeriodic_of_cyclotomic_dvd_of_card_eq_mul [NeZero M] (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpf : M.primeFactors = {p, q}) (hM1 : 1 < M) {A : Finset (ZMod M)}
    (hA : A.card = p * q) (hΦ : cyclotomic M ℤ ∣ setMaskPoly A) : IsPeriodic A := by
  have hpM : p ∣ M := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
  have hqM : q ∣ M := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
  rw [setMaskPoly_eq_maskPoly] at hΦ
  obtain ⟨cp, cq, hw⟩ := (cyclotomic_dvd_maskPoly_iff_nonneg_fiber_decomp hpq hpf (setWeight A)
    fun x => by rw [setWeight_apply]; split_ifs <;> norm_num).mp hΦ
  -- count the onsets
  have hcount : ((p * q : ℕ) : ℤ) =
      ((∑ a, cp a : ℕ) : ℤ) * p + ((∑ b, cq b : ℕ) : ℤ) * q := by
    have hpart : ∀ (r : ℕ) (c : ZMod M → ℕ), r.Prime → r ∣ M →
        ∑ x, ∑ a, (c a : ℤ) * setWeight (a +ᵥ stdFiber (M := M) r) x =
          ((∑ a, c a : ℕ) : ℤ) * r := by
      intro r c hr hrM
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, sum_setWeight, Finset.card_vadd_finset, card_stdFiber hr hrM]
      push_cast
      rw [Finset.sum_mul]
    have h := congrArg (fun w : ZMod M → ℤ => ∑ x, w x) hw
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [Finset.sum_add_distrib, hpart p cp hp hpM, hpart q cq hq hqM, sum_setWeight, hA] at h
    exact h
  have hnat : p * q = (∑ a, cp a) * p + (∑ b, cq b) * q := by exact_mod_cast hcount
  set P := ∑ a, cp a
  set Q := ∑ b, cq b
  have hPQ : Q = 0 ∨ P = 0 := by
    rcases Nat.eq_zero_or_pos Q with hQ | hQ
    · exact Or.inl hQ
    · right
      have hdvd : p ∣ Q * q := (Nat.dvd_add_right (dvd_mul_left p P)).mp
        (by rw [← hnat]; exact dvd_mul_right p q)
      have hpQ : p ∣ Q := ((Nat.Prime.coprime_iff_not_dvd hp).mpr
        fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)).dvd_of_dvd_mul_right hdvd
      have := Nat.le_of_dvd hQ hpQ
      nlinarith [hp.pos, hq.pos]
  have hne : ∀ {r : ℕ}, r.Prime → r ∣ M → ((M / r : ℕ) : ZMod M) ≠ 0 := fun hr hrM =>
    natCast_ne_zero_of_lt (Nat.div_pos (Nat.le_of_dvd (by omega) hrM) hr.pos)
      (Nat.div_lt_self (by omega) hr.one_lt)
  rcases hPQ with hQ | hP
  · have hc : ∀ b, cq b = 0 := fun b =>
      (Finset.sum_eq_zero_iff.mp hQ) b (Finset.mem_univ b)
    refine ⟨_, hne hp hpM, vadd_eq_self_of_eq_sum_stdFiber hp hpM cp ?_⟩
    rw [hw]
    simp [hc]
  · have hc : ∀ a, cp a = 0 := fun a =>
      (Finset.sum_eq_zero_iff.mp hP) a (Finset.mem_univ a)
    refine ⟨_, hne hq hqM, vadd_eq_self_of_eq_sum_stdFiber hq hqM cq ?_⟩
    rw [hw]
    simp [hc]

/-- The exponent of `p` in `p^i q^j`. -/
theorem factorization_pow_mul_pow_left (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (i j : ℕ) :
    (p ^ i * q ^ j).factorization p = i := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow, Finsupp.single_eq_same]
  simp [Ne.symm hpq]

/-- **Pulse cycles of `p² q²` pulses are good** (`p ≠ q` primes): every rhythmic tiling canon on
them repeats, in its rhythm or in its entries, so none is a Vuza canon. Sands 1957, Thm 3 p. 74;
Amiot 2016, Thm 3.30 p. 69. -/
theorem isGoodClock_prime_sq_mul_prime_sq (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    IsGoodClock (p ^ 2 * q ^ 2) := by
  intro A B h
  have : NeZero (p ^ 2 * q ^ 2) :=
    ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
  have hM1 : 1 < p ^ 2 * q ^ 2 :=
    lt_of_lt_of_le (lt_of_lt_of_le one_lt_two (hp.two_le.trans (Nat.le_self_pow two_ne_zero p)))
      (Nat.le_mul_of_pos_right _ (pow_pos hq.pos 2))
  have hN := h.card_mul_card
  by_cases hA1 : A.card ∣ p ^ 2
  · exact isPeriodic_or_of_card_dvd_prime_pow hp hq hpq rfl hM1 h hA1
  by_cases hB1 : B.card ∣ p ^ 2
  · exact (isPeriodic_or_of_card_dvd_prime_pow hp hq hpq rfl hM1 h.symm hB1).symm
  by_cases hA2 : A.card ∣ q ^ 2
  · exact isPeriodic_or_of_card_dvd_prime_pow hq hp (Ne.symm hpq) (mul_comm _ _) hM1 h hA2
  by_cases hB2 : B.card ∣ q ^ 2
  · exact (isPeriodic_or_of_card_dvd_prime_pow hq hp (Ne.symm hpq) (mul_comm _ _) hM1 h.symm
      hB2).symm
  -- both voices have `p q` onsets
  obtain ⟨i, hi, j, hj, hAc⟩ := exists_eq_pow_mul_pow_of_dvd hp hq hpq (Dvd.intro _ hN)
  obtain ⟨i', hi', j', hj', hBc⟩ :=
    exists_eq_pow_mul_pow_of_dvd hp hq hpq (Dvd.intro_left _ hN)
  have he : p ^ (i + i') * q ^ (j + j') = p ^ 2 * q ^ 2 := by
    rw [← hN, hAc, hBc]
    ring
  have hii : i + i' = 2 := by
    have := congrArg (fun n => n.factorization p) he
    simpa only [factorization_pow_mul_pow_left hp hq hpq] using this
  have hjj : j + j' = 2 := by
    have := congrArg (fun n => n.factorization q) he
    rw [mul_comm (p ^ (i + i')), mul_comm (p ^ 2)] at this
    simpa only [factorization_pow_mul_pow_left hq hp (Ne.symm hpq)] using this
  have hpow : ∀ {k l : ℕ} {c : ℕ}, c = p ^ k * q ^ l → l = 0 → k ≤ 2 → c ∣ p ^ 2 :=
    fun hc hl hk => by rw [hc, hl, pow_zero, mul_one]; exact pow_dvd_pow p hk
  have hpow' : ∀ {k l : ℕ} {c : ℕ}, c = p ^ k * q ^ l → k = 0 → l ≤ 2 → c ∣ q ^ 2 :=
    fun hc hk hl => by rw [hc, hk, pow_zero, one_mul]; exact pow_dvd_pow q hl
  have hj0 : j ≠ 0 := fun h0 => hA1 (hpow hAc h0 hi)
  have hi0 : i ≠ 0 := fun h0 => hA2 (hpow' hAc h0 hj)
  have hj0' : j' ≠ 0 := fun h0 => hB1 (hpow hBc h0 hi')
  have hi0' : i' ≠ 0 := fun h0 => hB2 (hpow' hBc h0 hj')
  have hA : A.card = p * q := by
    rw [hAc, show i = 1 by omega, show j = 1 by omega, pow_one, pow_one]
  have hB : B.card = p * q := by
    rw [hBc, show i' = 1 by omega, show j' = 1 by omega, pow_one, pow_one]
  have hpf : (p ^ 2 * q ^ 2).primeFactors = {p, q} := by
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      Nat.primeFactors_pow _ two_ne_zero, Nat.primeFactors_pow _ two_ne_zero,
      hp.primeFactors, hq.primeFactors]
    rfl
  rcases h.cyclotomic_dvd_or (dvd_refl _) hM1.ne' with hΦ | hΦ
  · exact Or.inl (isPeriodic_of_cyclotomic_dvd_of_card_eq_mul hp hq hpq hpf hM1 hA hΦ)
  · exact Or.inr (isPeriodic_of_cyclotomic_dvd_of_card_eq_mul hp hq hpq hpf hM1 hB hΦ)

/-- No Vuza canon on 36 pulses (`2² 3²`). -/
theorem isGoodClock_thirtySix : IsGoodClock 36 := by
  have h := isGoodClock_prime_sq_mul_prime_sq Nat.prime_two Nat.prime_three (by decide)
  norm_num at h
  exact h

/-- No Vuza canon on 100 pulses (`2² 5²`). -/
theorem isGoodClock_hundred : IsGoodClock 100 := by
  have h := isGoodClock_prime_sq_mul_prime_sq Nat.prime_two Nat.prime_five (by decide)
  norm_num at h
  exact h

end TilingCanons
