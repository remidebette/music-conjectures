module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralCoprimeFactor
public import PaperLib.Combinatorics.IntegerTiling.StandardSet
public import PaperLib.Combinatorics.IntegerTiling.SubgroupReduction
public import PaperLib.Combinatorics.IntegerTiling.Tijdeman
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Mixed cyclotomic divisors of a tile, for two primes

Let `A` tile `ℤ/M`, where `M` has at most two prime factors, and let `s` and `t` be coprime prime
powers with `s t ∣ M`. If `Φ_{s t}` divides the mask of `A`, then so does `Φ_s` or `Φ_t`
(`TilingCanons.cyclotomic_dvd_or_dvd_of_isTiling`).

**Source of the statement.** G. Kiss, I. Łaba, C. Marshall, G. Somlai, *Lower bounds for mask
polynomials with many cyclotomic divisors*, Advances in Mathematics 494 (2026), 110932,
Theorem 1.12 p. 5 of arXiv:2507.11672v2, for a set with (T1) and (T2). It follows there from a lower
bound for multisets, Theorem 9.4 p. 34, which is not proved here.

**The proof** is another one, for tiles only, by induction on `M`. Suppose that neither `Φ_s` nor
`Φ_t` divides the mask of `A`, and let `p` and `q` be the primes of `s` and `t`.

1. If `Φ_p` divides the mask of `A`, the partner of `A` can be taken among the multiples of `p`, by
   Coven and Meyerowitz's (T2). The slices of `A` modulo `p` then tile `ℤ/(M/p)` with one common
   partner, so they have the same prime-power divisors, and the claim for one slice gives it for
   `A`. The same holds for `q`.
2. Otherwise `Φ_p` and `Φ_q` divide the mask of the partner. By a theorem of Sands, one of the two
   sets lies in one class modulo `p` or `q`; it is `A`, which is then a tile of a shorter cycle.

Sands's theorem, (T2) for two primes and the slices come from PaperLib (AI-written,
agent-reviewed).
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial
open scoped Pointwise

/-- A cyclotomic divisor is a zero at one primitive root. -/
theorem cyclotomic_dvd_iff_aeval {n : ℕ} (hn : 0 < n) {μ : ℂ} (hμ : IsPrimitiveRoot μ n)
    (F : ℤ[X]) : cyclotomic n ℤ ∣ F ↔ aeval μ F = 0 := by
  rw [cyclotomic_eq_minpoly hμ hn]
  exact (minpoly.isIntegrallyClosed_dvd_iff (hμ.isIntegral hn) F).symm

/-- If `r ∣ m`, then `Φ_{r m}` in the mask of `A` gives `Φ_m` in every slice of `A` modulo `r`. -/
theorem cyclotomic_dvd_cosetSlice {M r m ν : ℕ} [NeZero M] (hr : r.Prime) (hrM : r ∣ M)
    (hm : 0 < m) (hrm : r ∣ m) (hν : ν < r) {A : Finset (ZMod M)}
    (h : cyclotomic (r * m) ℤ ∣ setMaskPoly A) :
    cyclotomic m ℤ ∣ setMaskPoly (cosetSlice r ν A) := by
  have hrm0 : r * m ≠ 0 := (Nat.mul_pos hr.pos hm).ne'
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (r * m) := ⟨_, Complex.isPrimitiveRoot_exp _ hrm0⟩
  have hζr : IsPrimitiveRoot (ζ ^ r) m := hζ.pow (Nat.pos_of_ne_zero hrm0) rfl
  let z : Fin r → ℂ := fun k => ζ ^ (1 + m * k)
  have hz : ∀ k, IsPrimitiveRoot (z k) (r * m) := fun k => by
    refine hζ.pow_of_coprime _ ?_
    have h1 : (1 + m * (k : ℕ)).Coprime m := by simp
    exact (h1.coprime_dvd_right hrm).mul_right h1
  have hzr : ∀ k, z k ^ r = ζ ^ r := fun k => by
    change (ζ ^ (1 + m * (k : ℕ))) ^ r = _
    rw [← pow_mul, show (1 + m * (k : ℕ)) * r = r + r * m * k by ring, pow_add, pow_mul ζ (r * m),
      hζ.pow_eq_one, one_pow, mul_one]
  have hinj : Function.Injective z := fun k k' hk => by
    have hlt : ∀ k : Fin r, 1 + m * (k : ℕ) < r * m := fun k => by
      have h1 : m * (k : ℕ) + m ≤ r * m := by
        rw [← Nat.mul_succ, mul_comm r]
        exact Nat.mul_le_mul_left _ k.2
      have : 2 ≤ m := hr.two_le.trans (Nat.le_of_dvd hm hrm)
      lia
    have h1 := hζ.pow_inj (hlt k) (hlt k') hk
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm (by lia))
  have key := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hinj
    (v := fun ν : Fin r => aeval (ζ ^ r) (setMaskPoly (cosetSlice r ν A))) (fun k => by
      have h1 := (cyclotomic_dvd_iff_aeval (Nat.pos_of_ne_zero hrm0) (hz k) _).1 h
      rw [setMaskPoly_eq_sum_cosetSlice hr hrM, map_sum, Finset.sum_range] at h1
      simpa [aeval_comp, hzr] using h1)
  exact (cyclotomic_dvd_iff_aeval hm hζr _).2 (congrFun key ⟨ν, hν⟩)

/-- If `Φ_m` divides every slice of `A` modulo `r`, then `Φ_m` with `m` scaled divides `A`. -/
theorem cyclotomic_dvd_of_cosetSlice {M r m : ℕ} [NeZero M] (hr : r.Prime) (hrM : r ∣ M)
    (hm : 1 ≤ m) {A : Finset (ZMod M)}
    (h : ∀ ν < r, cyclotomic m ℤ ∣ setMaskPoly (cosetSlice r ν A)) :
    cyclotomic (Nat.cyclotomicScale r m) ℤ ∣ setMaskPoly A := by
  rw [setMaskPoly_eq_sum_cosetSlice hr hrM]
  exact Finset.dvd_sum fun ν hν => ((cyclotomic_cyclotomicScale_dvd_comp_X_pow_iff hr hm _).2
    (h ν (Finset.mem_range.1 hν))).mul_left _

/-- The standard set of `B` lies in the multiples of `r` when `Φ_r` does not divide `B`. -/
theorem standardSet_subset_grid {M r : ℕ} [NeZero M] (hr : r.Prime) (hrM : r ∣ M)
    {B : Finset (ZMod M)} (h : ¬ cyclotomic r ℤ ∣ setMaskPoly B) : standardSet B ⊆ grid 0 r := by
  intro x hx
  rw [mem_grid_iff_mod_eq hrM, val_zero, Nat.zero_mod]
  by_contra hcon
  have hrx : ¬ r ∣ Nat.gcd (x - 0).val M := fun h1 =>
    hcon (Nat.mod_eq_zero_of_dvd (by simpa using h1.trans (Nat.gcd_dvd_left _ _)))
  have h1 := (mem_divSet_standardSet_iff.1
    (mem_divSet_iff.2 ⟨x, hx, 0, zero_mem_standardSet B, rfl⟩)).2 r
      (Nat.mem_primeFactors.2 ⟨hr, hrM, NeZero.ne M⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd hrx] at h1
  rcases h1 with h1 | h1
  · exact (hr.factorization_pos_of_dvd (NeZero.ne M) hrM).ne h1
  · rw [zero_add, mem_primeExponents_iff_mem_primePowCyclotomicDivisors,
      mem_primePowCyclotomicDivisors_iff] at h1
    simp only [pow_one] at h1
    exact h (by tauto)

/-- The claim of `cyclotomic_dvd_or_dvd_of_isTiling` for the sets of `ℤ/M`. -/
def MixedDivisors (M : ℕ) : Prop :=
  ∀ A B : Finset (ZMod M), IsTiling A B → ∀ s t : ℕ, IsPrimePow s → IsPrimePow t → s.Coprime t →
    s * t ∣ M → cyclotomic (s * t) ℤ ∣ setMaskPoly A →
      cyclotomic s ℤ ∣ setMaskPoly A ∨ cyclotomic t ℤ ∣ setMaskPoly A

/-- A power of `r` other than `r` is `r` times a power of `r`. -/
theorem exists_eq_mul_of_isPrimePow {r s : ℕ} (hr : r.Prime) (hs : IsPrimePow s) (hrs : r ∣ s)
    (hne : s ≠ r) : ∃ s', s = r * s' ∧ IsPrimePow s' ∧ r ∣ s' := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff s).1 hs
  obtain rfl : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow hrs)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hne (pow_one r)
  exact ⟨r ^ k, pow_succ' r k, hr.isPrimePow.pow hk0, dvd_pow_self r hk0⟩

section Step

variable {M r s t : ℕ} [NeZero M] {A B : Finset (ZMod M)}

/-- First case: `Φ_r` divides the mask of `A`, for the prime `r` of `s`. -/
theorem cyclotomic_dvd_or_dvd_of_prime_dvd (hr : r.Prime) (hrM : r ∣ M)
    (hM : M.primeFactors.card ≤ 2) (IH : MixedDivisors (M / r)) (h : IsTiling A B)
    (hs : IsPrimePow s) (ht : IsPrimePow t) (hst : s.Coprime t) (hrs : r ∣ s) (hstM : s * t ∣ M)
    (hA : cyclotomic (s * t) ℤ ∣ setMaskPoly A) (hrA : cyclotomic r ℤ ∣ setMaskPoly A) :
    cyclotomic s ℤ ∣ setMaskPoly A ∨ cyclotomic t ℤ ∣ setMaskPoly A := by
  by_cases hsr : s = r
  · exact Or.inl (hsr ▸ hrA)
  obtain ⟨s', rfl, hs', hrs'⟩ := exists_eq_mul_of_isPrimePow hr hs hrs hsr
  have : NeZero (M / r) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hrM) hr.pos).ne'⟩
  have hrt : ¬ r ∣ t := fun h1 => hr.one_lt.ne' (Nat.dvd_one.1 (hst ▸ Nat.dvd_gcd hrs h1))
  have hB : ¬ cyclotomic r ℤ ∣ setMaskPoly B := fun h1 =>
    Finset.disjoint_left.1 h.disjoint_primePowCyclotomicDivisors
      (mem_primePowCyclotomicDivisors_iff.2 ⟨hrM, hr.isPrimePow, hrA⟩)
      (mem_primePowCyclotomicDivisors_iff.2 ⟨hrM, hr.isPrimePow, h1⟩)
  have h' : IsTiling (standardSet B) A := (h.isTiling_standardSet_right_iff_satisfiesT2_left.2
    (h.satisfiesT2_of_card_primeFactors_period_le_two hM).1).symm
  have hsl : ∀ ν < r, IsTiling (cosetSlice r ν A) (subgroupContract r (standardSet B)) :=
    fun ν hν => (h'.cosetSlice_of_subset_grid hr hrM (standardSet_subset_grid hr hrM hB) hν).symm
  have hdiv : s' * t ∣ M / r := by
    rw [Nat.dvd_div_iff_mul_dvd hrM, ← mul_assoc]
    exact hstM
  have hmix := cyclotomic_dvd_cosetSlice hr hrM (Nat.mul_pos hs'.pos ht.pos)
    (hrs'.mul_right t) hr.pos (by rwa [← mul_assoc])
  -- a prime power that divides one slice divides all of them
  have hall : ∀ e, IsPrimePow e → e ∣ M / r → cyclotomic e ℤ ∣ setMaskPoly (cosetSlice r 0 A) →
      ∀ ν < r, cyclotomic e ℤ ∣ setMaskPoly (cosetSlice r ν A) := fun e he heM h0 ν hν =>
    ((hsl ν hν).cyclotomic_dvd_or heM he.ne_one).resolve_right fun h1 =>
      Finset.disjoint_left.1 (hsl 0 hr.pos).disjoint_primePowCyclotomicDivisors
        (mem_primePowCyclotomicDivisors_iff.2 ⟨heM, he, h0⟩)
        (mem_primePowCyclotomicDivisors_iff.2 ⟨heM, he, h1⟩)
  rcases IH _ _ (hsl 0 hr.pos) s' t hs' ht (hst.coprime_dvd_left (dvd_mul_left _ _)) hdiv hmix
    with h0 | h0
  · left
    have := cyclotomic_dvd_of_cosetSlice hr hrM hs'.pos
      (hall s' hs' ((dvd_mul_right _ _).trans hdiv) h0)
    rwa [Nat.cyclotomicScale_of_dvd hrs'] at this
  · right
    have := cyclotomic_dvd_of_cosetSlice hr hrM ht.pos
      (hall t ht ((dvd_mul_left _ _).trans hdiv) h0)
    rwa [Nat.cyclotomicScale_of_not_dvd hrt] at this

/-- Second case: `A` lies in the multiples of the prime `r` of `s`. -/
theorem cyclotomic_dvd_or_dvd_of_subset_grid (hr : r.Prime) (hrM : r ∣ M)
    (IH : MixedDivisors (M / r)) (h : IsTiling A B)
    (hs : IsPrimePow s) (ht : IsPrimePow t) (hst : s.Coprime t) (hrs : r ∣ s) (hstM : s * t ∣ M)
    (hA : cyclotomic (s * t) ℤ ∣ setMaskPoly A) (hrA : A ⊆ grid 0 r) :
    cyclotomic s ℤ ∣ setMaskPoly A ∨ cyclotomic t ℤ ∣ setMaskPoly A := by
  have hrt : ¬ r ∣ t := fun h1 => hr.one_lt.ne' (Nat.dvd_one.1 (hst ▸ Nat.dvd_gcd hrs h1))
  have hup : ∀ e, 1 ≤ e → cyclotomic e ℤ ∣ setMaskPoly (subgroupContract r A) →
      cyclotomic (Nat.cyclotomicScale r e) ℤ ∣ setMaskPoly A := fun e he h1 => by
    rw [setMaskPoly_eq_comp_X_pow_subgroupContract hr hrM hrA]
    exact (cyclotomic_cyclotomicScale_dvd_comp_X_pow_iff hr he _).2 h1
  have hdown : ∀ e, 1 ≤ e → cyclotomic (r * e) ℤ ∣ setMaskPoly A →
      cyclotomic e ℤ ∣ setMaskPoly (subgroupContract r A) := fun e he h1 => by
    rw [setMaskPoly_eq_comp_X_pow_subgroupContract hr hrM hrA] at h1
    exact (cyclotomic_mul_dvd_comp_X_pow_iff hr he _).1 h1
  by_cases hsr : s = r
  · subst hsr
    right
    simpa [Nat.cyclotomicScale_of_not_dvd hrt] using hup t ht.pos (hdown t ht.pos hA)
  obtain ⟨s', rfl, hs', hrs'⟩ := exists_eq_mul_of_isPrimePow hr hs hrs hsr
  have hdiv : s' * t ∣ M / r := by
    rw [Nat.dvd_div_iff_mul_dvd hrM, ← mul_assoc]
    exact hstM
  rcases IH _ _ (h.cosetSlice_of_subset_grid hr hrM hrA hr.pos) s' t hs' ht
    (hst.coprime_dvd_left (dvd_mul_left _ _)) hdiv
    (hdown _ (Nat.mul_pos hs'.pos ht.pos) (by rwa [← mul_assoc])) with h0 | h0
  · left
    simpa [Nat.cyclotomicScale_of_dvd hrs'] using hup s' hs'.pos h0
  · right
    simpa [Nat.cyclotomicScale_of_not_dvd hrt] using hup t ht.pos h0

/-- Sands: up to a translation, one of two partners lies in the multiples of a prime factor. -/
theorem exists_vadd_subset_grid (hM : M.primeFactors.card ≤ 2) (hr : r.Prime) (hrM : r ∣ M)
    (h : IsTiling A B) : ∃ u ∈ M.primeFactors, ∃ c : ZMod M,
      (c +ᵥ A) ⊆ grid 0 u ∨ (c +ᵥ B) ⊆ grid 0 u := by
  have hrM' : r ∈ M.primeFactors := Nat.mem_primeFactors.2 ⟨hr, hrM, NeZero.ne M⟩
  have hsmall : ∀ C : Finset (ZMod M), ∀ c ∈ C, C.card ≤ 1 → (-c +ᵥ C) ⊆ grid 0 r := by
    intro C c hc hC x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.1 hx
    obtain rfl := Finset.card_le_one.1 hC y hy c hc
    rw [vadd_eq_add, neg_add_cancel]
    exact self_mem_grid 0 r
  obtain ⟨a, ha⟩ := h.nonempty_left
  obtain ⟨b, hb⟩ := h.nonempty_right
  by_cases hA : A.card ≤ 1
  · exact ⟨r, hrM', -a, Or.inl (hsmall A a ha hA)⟩
  by_cases hB : B.card ≤ 1
  · exact ⟨r, hrM', -b, Or.inr (hsmall B b hb hB)⟩
  obtain ⟨u, hu, h1⟩ := ((h.vadd_left (-a)).vadd_right (-b)
    ).exists_prime_subset_grid_of_card_primeFactors_le_two hM
    (by rw [Finset.card_vadd_finset]; lia) (by rw [Finset.card_vadd_finset]; lia)
    (Finset.mem_vadd_finset.2 ⟨a, ha, by simp⟩) (Finset.mem_vadd_finset.2 ⟨b, hb, by simp⟩)
  exact ⟨u, hu, h1.elim (fun h2 => ⟨-a, Or.inl h2⟩) fun h2 => ⟨-b, Or.inr h2⟩⟩

end Step

/-- `MixedDivisors M` for every `M` with at most two prime factors. -/
theorem mixedDivisors (M : ℕ) (hM0 : NeZero M) (hM : M.primeFactors.card ≤ 2) :
    MixedDivisors M := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro A B h s t hs ht hst hstM hA
  have IH : ∀ r, r.Prime → r ∣ M → MixedDivisors (M / r) := fun r hr hrM => by
    have : NeZero (M / r) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hrM) hr.pos).ne'⟩
    exact ih _ (Nat.div_lt_self (NeZero.pos M) hr.one_lt) this ((Finset.card_le_card
      (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hrM) (NeZero.ne M))).trans hM)
  have hA' : cyclotomic (t * s) ℤ ∣ setMaskPoly A := by rwa [mul_comm]
  have htM : t * s ∣ M := by rwa [mul_comm]
  -- each prime factor of `M` divides `s` or `t`
  have hcover : ∀ u ∈ M.primeFactors, u ∣ s ∨ u ∣ t := by
    intro u hu
    by_contra hcon
    rw [not_or] at hcon
    have h1 := Nat.minFac_prime hs.ne_one
    have h2 := Nat.minFac_prime ht.ne_one
    have h12 : s.minFac ≠ t.minFac := fun he => h1.one_lt.ne' (Nat.dvd_one.1
      (hst ▸ Nat.dvd_gcd (Nat.minFac_dvd s) (he ▸ Nat.minFac_dvd t)))
    have h1u : s.minFac ≠ u := fun he => hcon.1 (he ▸ Nat.minFac_dvd s)
    have h2u : t.minFac ≠ u := fun he => hcon.2 (he ▸ Nat.minFac_dvd t)
    have hsub : ({s.minFac, t.minFac, u} : Finset ℕ) ⊆ M.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Nat.mem_primeFactors.2
          ⟨h1, (Nat.minFac_dvd s).trans ((dvd_mul_right _ _).trans hstM), NeZero.ne M⟩
      · exact Nat.mem_primeFactors.2
          ⟨h2, (Nat.minFac_dvd t).trans ((dvd_mul_left _ _).trans hstM), NeZero.ne M⟩
      · exact hu
    have := Finset.card_le_card hsub
    rw [Finset.card_eq_three.2 ⟨_, _, _, h12, h1u, h2u, rfl⟩] at this
    lia
  by_cases hdvd : ∃ u ∈ M.primeFactors, cyclotomic u ℤ ∣ setMaskPoly A
  · obtain ⟨u, hu, huA⟩ := hdvd
    obtain ⟨hup, huM, -⟩ := Nat.mem_primeFactors.1 hu
    rcases hcover u hu with hus | hut
    · exact cyclotomic_dvd_or_dvd_of_prime_dvd hup huM hM (IH u hup huM) h hs ht hst hus hstM hA huA
    · exact (cyclotomic_dvd_or_dvd_of_prime_dvd hup huM hM (IH u hup huM) h ht hs hst.symm hut
        htM hA' huA).symm
  · obtain ⟨u, hu, c, hc⟩ := exists_vadd_subset_grid hM (Nat.minFac_prime hs.ne_one)
      ((Nat.minFac_dvd s).trans ((dvd_mul_right _ _).trans hstM)) h
    obtain ⟨hup, huM, -⟩ := Nat.mem_primeFactors.1 hu
    rcases hc with hc | hc
    · have hsM : s ∣ M := (dvd_mul_right _ _).trans hstM
      have htM' : t ∣ M := (dvd_mul_left _ _).trans hstM
      have h1 : 1 < s * t := Nat.one_lt_mul_iff.2 ⟨hs.pos, ht.pos, Or.inl hs.one_lt⟩
      have hcA := (cyclotomic_dvd_setMaskPoly_vadd_iff c A hstM h1).2 hA
      rw [← cyclotomic_dvd_setMaskPoly_vadd_iff c A hsM hs.one_lt,
        ← cyclotomic_dvd_setMaskPoly_vadd_iff c A htM' ht.one_lt]
      rcases hcover u hu with hus | hut
      · exact cyclotomic_dvd_or_dvd_of_subset_grid hup huM (IH u hup huM) (h.vadd_left c) hs ht hst
          hus hstM hcA hc
      · exact (cyclotomic_dvd_or_dvd_of_subset_grid hup huM (IH u hup huM) (h.vadd_left c) ht hs
          hst.symm hut htM (by rwa [mul_comm]) hc).symm
    · -- the partner cannot lie in one class modulo `u`: then `Φ_u` would divide `A`
      exact absurd ⟨u, hu, (h.vadd_right c).symm.cyclotomic_prime_dvd_right_of_subset_grid hup huM
        hc⟩ hdvd

/-- **A mixed cyclotomic divisor of a tile comes from a prime power**, for a number of pulses `M`
with at most two prime factors: if `Φ_{s t}` divides the mask of a tile, for coprime prime powers
`s` and `t`, then `Φ_s` or `Φ_t` does (Kiss, Łaba, Marshall, Somlai, Theorem 1.12). -/
theorem cyclotomic_dvd_or_dvd_of_isTiling {M s t : ℕ} [NeZero M] (hM : M.primeFactors.card ≤ 2)
    {A B : Finset (ZMod M)} (h : IsTiling A B) (hs : IsPrimePow s) (ht : IsPrimePow t)
    (hst : s.Coprime t) (hstM : s * t ∣ M) (hA : cyclotomic (s * t) ℤ ∣ setMaskPoly A) :
    cyclotomic s ℤ ∣ setMaskPoly A ∨ cyclotomic t ℤ ∣ setMaskPoly A :=
  mixedDivisors M ‹_› hM A B h s t hs ht hst hstM hA

end TilingCanons
