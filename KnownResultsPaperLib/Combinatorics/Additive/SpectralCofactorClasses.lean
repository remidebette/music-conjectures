module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralCoprimeFactor
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# A spectral set whose size is a multiple of the cofactor tiles

Let `p` be a prime and `r` a number prime to `p`. A nonempty spectral set of `ℤ/p^k r` whose size
is a multiple of `r` satisfies the conditions (T1) and (T2) of Coven and Meyerowitz, so it tiles
(`TilingCanons.exists_isTiling_of_dvd_card`). Here `r` can have any number of prime factors: on
30 pulses, for example, a spectral rhythm of 15 onsets tiles (`p = 2`, `r = 15`).

**Source.** G. Kiss, R. D. Malikiosis, G. Somlai, M. Vizer, *On the discrete Fuglede and Pompeiu
problems*, Analysis & PDE 13 (2020), arXiv:1807.02844v3, Lemma 6.1 pp. 17-18, there for
`p ^ n * q ^ 2`. Its first steps, for any `r` prime to `p`, are in `SpectralCoprimeFactor.lean`;
this file adds the last one for any `r`.

**The proof.** Each class of `A` modulo `r` has `p ^ m` elements, `m` the number of levels of `A`
(`cyclotomic_dvd_class`).

1. Then the mask of `A` is `p ^ m (1 + X + ⋯ + X^(r-1))` modulo `X ^ r - 1`, and `Φ_d` divides it
   for every `d ∣ r` other than 1 (`cyclotomic_dvd_of_card_filter_eq`).
2. The prime powers `s` with `Φ_s` dividing the mask are the `p ^ i`, `i` a level, and all the
   prime powers that divide `r`. Their least prime factors multiply to `p ^ m r`, the size of `A`
   (`prod_minFac_divisors_filter_isPrimePow`): this is (T1).
3. A product of coprime ones is `p ^ i d` or `d`, with `d ∣ r`; `Φ_{p^i d}` divides the mask by
   `cyclotomic_mul_dvd_of_class`, and `Φ_d` by step 1: this is (T2).

From (T1) and (T2) to a tiling: E. M. Coven, A. Meyerowitz, *Tiling the integers with translates
of one finite set*, J. Algebra 212 (1999), Thm A p. 2 of arXiv:math/9802122, through PaperLib
(AI-written, agent-reviewed).
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

/-- The least prime factors of the prime powers that divide `r` multiply to `r`. -/
theorem prod_minFac_divisors_filter_isPrimePow {r : ℕ} (hr : r ≠ 0) :
    ∏ s ∈ r.divisors.filter IsPrimePow, s.minFac = r := by
  have hpos : ∀ s ∈ r.divisors.filter IsPrimePow, (0 : ℝ) < s.minFac := fun s _ => by
    exact_mod_cast Nat.minFac_pos s
  have hlog : Real.log (∏ s ∈ r.divisors.filter IsPrimePow, (s.minFac : ℝ)) = Real.log r := by
    rw [Real.log_prod fun s hs => (hpos s hs).ne', ← ArithmeticFunction.vonMangoldt_sum,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ => ArithmeticFunction.vonMangoldt_apply.symm
  have h1 := Real.log_injOn_pos (Set.mem_Ioi.2 (Finset.prod_pos hpos))
    (Set.mem_Ioi.2 (by exact_mod_cast Nat.pos_of_ne_zero hr)) hlog
  exact_mod_cast h1

/-- If the classes of `A` modulo `r` all have the same size, `Φ_d` divides the mask of `A` for
every `d ∣ r` other than 1. -/
theorem cyclotomic_dvd_of_card_filter_eq {n r c d : ℕ} (hr : 0 < r) {A : Finset (ZMod n)}
    (h : ∀ y < r, (A.filter fun a => a.val % r = y).card = c) (hd : d ∣ r) (hd1 : d ≠ 1) :
    cyclotomic d ℤ ∣ setMaskPoly A := by
  classical
  have hsplit : setMaskPoly A = ∑ y ∈ Finset.range r,
      ∑ a ∈ A.filter (fun a => a.val % r = y), (X ^ a.val - X ^ y) +
        ∑ y ∈ Finset.range r, (c : ℤ[X]) * X ^ y := by
    rw [setMaskPoly_def, ← Finset.sum_add_distrib,
      ← Finset.sum_fiberwise_of_maps_to (s := A) (t := Finset.range r) (g := fun a => a.val % r)
        (fun a _ => Finset.mem_range.2 (Nat.mod_lt _ hr))]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, h y (Finset.mem_range.1 hy), nsmul_eq_mul]
    ring
  rw [hsplit]
  refine dvd_add (Finset.dvd_sum fun y _ => Finset.dvd_sum fun a ha => ?_) ?_
  · have hy := (Finset.mem_filter.1 ha).2
    obtain ⟨m, hm⟩ : d ∣ a.val - y := hd.trans (hy ▸ Nat.dvd_sub_mod a.val)
    have ha' : a.val = y + d * m := by
      have := hy ▸ Nat.mod_le a.val r
      lia
    rw [ha', pow_add, ← mul_sub_one, pow_mul]
    refine dvd_mul_of_dvd_right ((cyclotomic.dvd_X_pow_sub_one d ℤ).trans ?_) _
    simpa using sub_dvd_pow_sub_pow (X ^ d : ℤ[X]) 1 m
  · rw [← Finset.mul_sum]
    exact dvd_mul_of_dvd_right (cyclotomic_dvd_geom_sum_of_dvd ℤ hd hd1) _

variable {p k r : ℕ} [NeZero (p ^ k * r)]

/-- **A spectral set whose size is a multiple of the cofactor** satisfies (T1) and (T2), on
`ℤ/p^k r` with `r` prime to `p`. -/
theorem satisfiesT1_and_satisfiesT2_of_dvd_card (hp : p.Prime) (hr : 0 < r) (hpr : p.Coprime r)
    {A B : Finset (ZMod (p ^ k * r))} (hA : A.Nonempty) (h : ZMod.IsSpectralPair A B)
    (hrA : r ∣ A.card) : SatisfiesT1 A ∧ SatisfiesT2 A := by
  classical
  have hcard := card_eq_of_dvd_card hp hr hpr hA h hrA
  have hclass := fun y (hy : y < r) => cyclotomic_dvd_class hp hr hpr hA h hrA hy
  have hrd : ∀ d, d ∣ r → d ≠ 1 → cyclotomic d ℤ ∣ setMaskPoly A := fun d hd hd1 =>
    cyclotomic_dvd_of_card_filter_eq hr (fun y hy => (hclass y hy).1) hd hd1
  have hpr' : ¬ p ∣ r := fun hd => hp.one_lt.ne' (Nat.dvd_one.1 (hpr ▸ Nat.dvd_gcd dvd_rfl hd))
  set P := (levels p k A).image (p ^ ·)
  set Q := r.divisors.filter IsPrimePow
  have hQ : Q ⊆ primePowCyclotomicDivisors A := by
    intro s hs
    obtain ⟨hsr, hspp⟩ := Finset.mem_filter.1 hs
    have hsr' := Nat.dvd_of_mem_divisors hsr
    exact mem_primePowCyclotomicDivisors_iff.2 ⟨hsr'.trans (dvd_mul_left _ _), hspp,
      hrd s hsr' hspp.ne_one⟩
  have hpow_not : ∀ i, 1 ≤ i → ¬ p ^ i ∣ r := fun i hi hd =>
    hpr' ((dvd_pow_self p (by lia)).trans hd)
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro s hs hs'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
    exact hpow_not i (mem_levels.1 hi).1.1 (Nat.dvd_of_mem_divisors (Finset.mem_filter.1 hs').1)
  -- every prime power with `Φ_s` dividing the mask is a level of `p` or divides `r`
  have hsplit : ∀ s ∈ primePowCyclotomicDivisors A, (∃ i ∈ levels p k A, s = p ^ i) ∨ s ∣ r := by
    intro s hs
    obtain ⟨hsn, hspp, hdvd⟩ := mem_primePowCyclotomicDivisors_iff.1 hs
    rcases (((hpr.pow_left k)).isPrimePow_dvd_mul hspp).1 hsn with hs | hs
    · obtain ⟨i, hik, rfl⟩ := (Nat.dvd_prime_pow hp).1 hs
      refine Or.inl ⟨i, mem_levels.2 ⟨⟨Nat.pos_of_ne_zero fun h0 => ?_, hik⟩, hdvd⟩, rfl⟩
      exact not_isPrimePow_one (by simpa [h0] using hspp)
    · exact Or.inr hs
  refine ⟨satisfiesT1_iff_nat.2 (Nat.dvd_antisymm ?_ (prod_minFac_dvd_card A)),
    satisfiesT2_iff.2 ?_⟩
  · have he : A.card = ∏ s ∈ P ∪ Q, s.minFac := by
      rw [Finset.prod_union hdisj, prod_minFac_image_levels hp,
        prod_minFac_divisors_filter_isPrimePow hr.ne', hcard, mul_comm]
    rw [he]
    exact Finset.prod_dvd_prod_of_subset _ _ _
      (Finset.union_subset (image_levels_subset hp (dvd_mul_right _ _) A) hQ)
  · intro S hS hScop hne
    have huniq : ∀ {c s t : ℕ}, 1 < c → s ∈ S → t ∈ S → c ∣ s → c ∣ t → s = t := by
      intro c s t hc hs ht hcs hct
      by_contra hst
      exact hc.ne' (Nat.dvd_one.1 (hScop hs ht hst ▸ Nat.dvd_gcd hcs hct))
    have hprod_dvd : ∀ T ⊆ S, (∀ s ∈ T, s ∣ r) → ∏ s ∈ T, s ∣ r := fun T hT hTr =>
      Finset.prod_dvd_of_isRelPrime (fun s hs t ht hst => Nat.coprime_iff_isRelPrime.1 <|
        hScop (hT hs) (hT ht) hst) hTr
    by_cases hP : ∃ i ∈ levels p k A, p ^ i ∈ S
    · obtain ⟨i, hi, hiS⟩ := hP
      obtain ⟨⟨h1, h2⟩, -⟩ := mem_levels.1 hi
      have hd : ∏ s ∈ S.erase (p ^ i), s ∣ r := by
        refine hprod_dvd _ (Finset.erase_subset _ _) fun s hs => ?_
        obtain ⟨hsne, hsS⟩ := Finset.mem_erase.1 hs
        rcases hsplit s (hS hsS) with ⟨i', hi', rfl⟩ | hsr
        · exact absurd (huniq hp.one_lt hsS hiS
            (dvd_pow_self p (by have := (mem_levels.1 hi').1.1; lia))
            (dvd_pow_self p (by lia))) hsne
        · exact hsr
      rw [← Finset.mul_prod_erase S _ hiS]
      exact cyclotomic_mul_dvd_of_class hp hr hpr h2 hd fun y hy => (hclass y hy).2 i hi
    · have hSr : ∀ s ∈ S, s ∣ r := fun s hs =>
        (hsplit s (hS hs)).resolve_left fun ⟨i, hi, hsi⟩ => hP ⟨i, hi, hsi ▸ hs⟩
      obtain ⟨s, hs⟩ := hne
      refine hrd _ (hprod_dvd S subset_rfl hSr) fun h1 => ?_
      have := (Finset.dvd_prod_of_mem _ hs).trans h1.dvd
      exact (mem_primePowCyclotomicDivisors_iff.1 (hS hs)).2.1.ne_one (Nat.dvd_one.1 this)

/-- **A spectral set whose size is a multiple of the cofactor tiles**, on `ℤ/p^k r` with `r` prime
to `p`. -/
theorem exists_isTiling_of_dvd_card (hp : p.Prime) (hr : 0 < r) (hpr : p.Coprime r)
    {A B : Finset (ZMod (p ^ k * r))} (hA : A.Nonempty) (h : ZMod.IsSpectralPair A B)
    (hrA : r ∣ A.card) : ∃ C, IsTiling A C := by
  obtain ⟨h1, h2⟩ := satisfiesT1_and_satisfiesT2_of_dvd_card hp hr hpr hA h hrA
  exact ⟨_, isTiling_complementStandardSet_of_satisfiesT1_of_satisfiesT2 h1 h2⟩

omit [NeZero (p ^ k * r)] in
/-- The same on a pulse cycle of `N = p ^ k * r` pulses, `N` written in any form. -/
theorem exists_isTiling_of_dvd_card_of_eq {N : ℕ} [NeZero N] (hN : N = p ^ k * r) (hp : p.Prime)
    (hr : 0 < r) (hpr : p.Coprime r) {A B : Finset (ZMod N)} (hA : A.Nonempty)
    (h : ZMod.IsSpectralPair A B) (hrA : r ∣ A.card) : ∃ C, IsTiling A C := by
  subst hN
  exact exists_isTiling_of_dvd_card hp hr hpr hA h hrA

/-- **A large spectral set tiles.** On `ℤ/p^k q^e`, a nonempty spectral set whose size is a
multiple of `q ^ e` tiles. -/
theorem exists_isTiling_of_pow_dvd_card {q e : ℕ} [NeZero (p ^ k * q ^ e)] (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) {A B : Finset (ZMod (p ^ k * q ^ e))} (hA : A.Nonempty)
    (h : ZMod.IsSpectralPair A B) (hqA : q ^ e ∣ A.card) : ∃ C, IsTiling A C :=
  exists_isTiling_of_dvd_card hp (pow_pos hq.pos e)
    (((Nat.coprime_primes hp hq).2 hpq).pow_right e) hA h hqA

end TilingCanons
