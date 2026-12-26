module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPairCounts
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSixHundred

/-!
# Fuglede's conjecture on `2³ · 3 · q²` pulses (every prime `q ≥ 5`)

This file proves two general results with **no case trees and no Farkas certificates**:

1. `TilingCanons.exists_isTiling_of_card_eq_mul_prime_sq`: on `n = 2^a · r · q²` pulses (`r` odd,
   `q` an odd prime with `r < q` and `q ∤ r`), every nonempty spectral set of size `r · q` tiles.
   - Because `2 ∤ r · q`, no `Φ_{2^i}` (`1 ≤ i ≤ a`) divides the mask of the spectrum `B`, so
     `pairsGcd A (n / 2^i) = 0`.
   - If `A` does not tile, applying `exists_isTiling_of_pairsGcd_eq_zero` to the two standard sets
     `S_t = {q^{3-t}, 2, 4, …, 2^a}` (`t = 1, 2`) forces `A` to have a difference of order
     `2^i · q` and a difference of order `2^j · q²`, hence `∃ i, Φ_{2^i · q} ∣ B` and
     `∃ j, Φ_{2^j · q²} ∣ B`.
   - By `card_class_modEq` with `p = 2, s = q²`, all `q²` classes of `B` modulo `q²` have the same
     parity. Since `|B| = r · q` and `q²` are both odd, every class is odd and hence nonempty,
     giving `q² ≤ r · q`, contradicting `r < q`.

2. `TilingCanons.fugledeOnClock_twentyFour_mul_prime_sq`: for every prime `q ≥ 5`, Fuglede's
   conjecture holds on `24 · q² = 2³ · 3 · q²` pulses (covering `600`, `1176`, `2904`, `4056`, …
   uniformly in one theorem). The reduction reuses `complement_twentyFour_six`,
   `complement_twentyFour_twelve`, and `card_dvd_of_twoDigits` from `SpectralSixHundred.lean`.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

/-- **Odd size `r · q` on `2^a · r · q²` pulses.** If `r` is odd, `q` is an odd prime with
`r < q` and `q ∤ r`, then every spectral set of size `r · q` in `ℤ/(2^a · r · q²)` tiles. -/
theorem exists_isTiling_of_card_eq_mul_prime_sq {n a r q : ℕ} [NeZero n]
    (hq : q.Prime) (hq2 : q ≠ 2) (hr_odd : ¬ 2 ∣ r) (hqr : ¬ q ∣ r) (hrq : r < q)
    (hr_pos : 0 < r) (hn : n = 2 ^ a * r * q ^ 2)
    {A B : Finset (ZMod n)} (h : ZMod.IsSpectralPair A B) (hA : A.card = r * q) :
    ∃ C, IsTiling A C := by
  classical
  have hB : B.card = r * q := h.card_eq.symm.trans hA
  have hne : A.Nonempty := Finset.card_pos.1 (by rw [hA]; exact Nat.mul_pos hr_pos hq.pos)
  have hq_odd : ¬ 2 ∣ q := fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 hd).symm
  have h2rq : ¬ 2 ∣ r * q := fun hd => (Nat.prime_two.dvd_mul.1 hd).elim hr_odd hq_odd
  by_contra hno
  -- Step 1: no `Φ_{2^i}` (`1 ≤ i ≤ a`) divides `setMaskPoly B`, since `2 ∤ B.card`.
  have hno2pow : ∀ i, 1 ≤ i → i ≤ a → ¬ cyclotomic (2 ^ i) ℤ ∣ setMaskPoly B := by
    intro i hi1 hia hd
    have hpk : 2 ^ a ∣ n := ⟨r * q ^ 2, by rw [hn]; ring⟩
    have hcard := pow_card_levels_dvd (n := n) Nat.prime_two hpk B
    have hc1 : 1 ≤ (levels 2 a B).card :=
      Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hi1, hia⟩, hd⟩⟩
    have h2B : 2 ∣ B.card := by
      simpa using (pow_dvd_pow 2 hc1).trans hcard
    rw [hB] at h2B
    exact h2rq h2B
  -- Step 2: for `t ∈ {1, 2}`, the standard set `{q^(3-t)} ∪ {2^1, ..., 2^a}` forces some
  -- `Φ_{2^i * q^t} ∣ setMaskPoly B`.
  have hget : ∀ t : ℕ, t = 1 ∨ t = 2 → ∃ i, cyclotomic (2 ^ i * q ^ t) ℤ ∣ setMaskPoly B := by
    intro t ht
    set S : Finset ℕ := insert (q ^ (3 - t)) ((Finset.Icc 1 a).image (fun i => 2 ^ i))
    have h2mem : ∀ i, 1 ≤ i → i ≤ a → 2 ^ i ∈ S := fun i h1 ha =>
      Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_Icc.2 ⟨h1, ha⟩, rfl⟩)
    have hS_sub : ∀ s ∈ S, s ∈ (Nat.divisors n).filter IsPrimePow := by
      intro s hs
      rcases Finset.mem_insert.1 hs with rfl | hmem
      · refine Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨?_, NeZero.ne n⟩, ?_⟩
        · have : 3 - t ≤ 2 := by rcases ht with rfl | rfl <;> norm_num
          exact (pow_dvd_pow q this).trans ⟨2 ^ a * r, by rw [hn]; ring⟩
        · exact hq.isPrimePow.pow (by rcases ht with rfl | rfl <;> norm_num)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hmem
        have hi' := Finset.mem_Icc.1 hi
        refine Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨?_, NeZero.ne n⟩, ?_⟩
        · exact (pow_dvd_pow 2 hi'.2).trans ⟨r * q ^ 2, by rw [hn]; ring⟩
        · exact Nat.prime_two.isPrimePow.pow (by omega)
    have hS_prod : A.card * ∏ s ∈ S, s.minFac = n := by
      have hnotmem : q ^ (3 - t) ∉ (Finset.Icc 1 a).image (fun i => 2 ^ i) := by
        intro hm
        obtain ⟨i, hi, heq⟩ := Finset.mem_image.1 hm
        have hi' := Finset.mem_Icc.1 hi
        have h2d : 2 ∣ q ^ (3 - t) := by rw [← heq]; exact dvd_pow_self 2 (by omega)
        exact hq_odd (Nat.prime_two.dvd_of_dvd_pow h2d)
      have hinj : Set.InjOn (fun i => 2 ^ i) (Finset.Icc 1 a : Set ℕ) :=
        fun i _ j _ hij => Nat.pow_right_injective (by norm_num : 2 ≤ 2) hij
      rw [hA, Finset.prod_insert hnotmem, Finset.prod_image hinj]
      have hmf_q : (q ^ (3 - t)).minFac = q :=
        hq.pow_minFac (by rcases ht with rfl | rfl <;> norm_num)
      have hmf_2 : ∏ i ∈ Finset.Icc 1 a, (2 ^ i).minFac = 2 ^ a := by
        have hterm : ∀ i ∈ Finset.Icc 1 a, (2 ^ i).minFac = 2 := fun i hi =>
          Nat.prime_two.pow_minFac (by have := (Finset.mem_Icc.1 hi).1; omega)
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, Nat.card_Icc]
        simp
      rw [hmf_q, hmf_2, hn]; ring
    by_contra hnone
    push Not at hnone
    refine hno (exists_isTiling_of_pairsGcd_eq_zero hne hS_sub hS_prod ?_)
    intro g hg hall
    have hgdvd : g ∣ n := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hg)
    have hgne : g ≠ n := (Finset.mem_erase.1 hg).1
    refine pairsGcd_eq_zero h.symm hgne ?_
    set d := n / g
    -- Factor out the 2-part and q-part of `d`; every prime `p ∉ {2, q}` satisfies `v_p(g) = v_p(n)`.
    have hq_exp : ∀ v : ℕ, q ^ v ∣ g → ¬ q ^ (v + 1) ∣ g → q ^ (v + 1) ∣ n → v + 1 = 3 - t := by
      intro v h1 h2 h3
      have hmemS := hall q (Nat.mem_primeFactors.2 ⟨hq, ⟨2 ^ a * r * q, by rw [hn]; ring⟩, NeZero.ne n⟩) v h1 h2 h3
      rcases Finset.mem_insert.1 hmemS with heq | hmem2
      · exact Nat.pow_right_injective hq.two_le heq
      · exfalso
        obtain ⟨i, hi, heq⟩ := Finset.mem_image.1 hmem2
        have h2d : 2 ∣ q ^ (v + 1) := by rw [← heq]; exact dvd_pow_self 2 (by have := (Finset.mem_Icc.1 hi).1; omega)
        exact hq_odd (Nat.prime_two.dvd_of_dvd_pow h2d)
    -- Show `d = 2^i * q^m` where `m ∈ {0, t}` and `i ≤ a`.
    have hd_dvd : d ∣ n := Nat.div_dvd_of_dvd hgdvd
    have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hgdvd) (Nat.pos_of_dvd_of_pos hgdvd (NeZero.pos n))
    have hgn : g * d = n := Nat.mul_div_cancel' hgdvd
    -- For every prime `p ∉ {2, q}`, `p ∤ d`.
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgdvd (NeZero.pos n)
    have hnot_other : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ q → ¬ p ∣ d := by
      intro p hp hp2 hpq hpd
      have hpn : p ∣ n := hpd.trans hd_dvd
      set vp := g.factorization p
      have h1 : p ^ vp ∣ g := Nat.ordProj_dvd g p
      have h2 : ¬ p ^ (vp + 1) ∣ g := by
        intro hd'
        have hle := (hp.pow_dvd_iff_le_factorization hg_pos.ne').1 hd'
        omega
      have hv_lt : vp < n.factorization p := by
        have hval := congrArg (fun f : ℕ →₀ ℕ => f p) (Nat.factorization_mul hg_pos.ne' hd_pos.ne')
        simp only [FunLike.coe_add, Pi.add_apply, hgn] at hval
        have hd_vp : 1 ≤ d.factorization p := hp.factorization_pos_of_dvd hd_pos.ne' hpd
        omega
      have h3 : p ^ (vp + 1) ∣ n := (hp.pow_dvd_iff_le_factorization (NeZero.ne n)).2 hv_lt
      have hmemS := hall p (Nat.mem_primeFactors.2 ⟨hp, hpn, NeZero.ne n⟩) vp h1 h2 h3
      rcases Finset.mem_insert.1 hmemS with heq | hmem2
      · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow (heq ▸ dvd_pow_self p (by omega))))
      · obtain ⟨i, _, heq⟩ := Finset.mem_image.1 hmem2
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow (heq ▸ dvd_pow_self p (by omega))))
    set i := d.factorization 2
    set m := d.factorization q
    have hd_eq : d = 2 ^ i * q ^ m := by
      apply Nat.eq_of_factorization_eq hd_pos.ne' (Nat.mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hq.ne_zero))
      intro p
      by_cases hp : p.Prime
      · rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hq.ne_zero),
          Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow hq]
        by_cases hp2 : p = 2
        · subst hp2; simp [i, hq2.symm]
        · by_cases hpq : p = q
          · subst hpq; simp [m, hq2]
          · simp [hp2, hpq, Nat.factorization_eq_zero_of_not_dvd (hnot_other p hp hp2 hpq)]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    have hi_le : i ≤ a := by
      have hvn : n.factorization 2 = a := by
        rw [hn, Nat.factorization_mul (Nat.mul_ne_zero (pow_ne_zero _ (by norm_num)) hr_pos.ne') (pow_ne_zero _ hq.ne_zero),
          Nat.factorization_mul (pow_ne_zero _ (by norm_num)) hr_pos.ne',
          Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow hq]
        simp [hq2.symm, Nat.factorization_eq_zero_of_not_dvd hr_odd]
      have hval := congrArg (fun f : ℕ →₀ ℕ => f 2) (Nat.factorization_mul hg_pos.ne' hd_pos.ne')
      simp only [FunLike.coe_add, Pi.add_apply, hgn, hvn] at hval
      omega
    have hm_cases : m = 0 ∨ m = t := by
      have hvn : n.factorization q = 2 := by
        rw [hn, Nat.factorization_mul (Nat.mul_ne_zero (pow_ne_zero _ (by norm_num)) hr_pos.ne') (pow_ne_zero _ hq.ne_zero),
          Nat.factorization_mul (pow_ne_zero _ (by norm_num)) hr_pos.ne',
          Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow hq]
        simp [hq2, Nat.factorization_eq_zero_of_not_dvd hqr]
      have hval := congrArg (fun f : ℕ →₀ ℕ => f q) (Nat.factorization_mul hg_pos.ne' hd_pos.ne')
      simp only [FunLike.coe_add, Pi.add_apply, hgn, hvn] at hval
      by_cases hm0 : m = 0
      · exact Or.inl hm0
      · right
        have hvg_lt : g.factorization q < 2 := by omega
        have h1 : q ^ g.factorization q ∣ g := Nat.ordProj_dvd g q
        have h2 : ¬ q ^ (g.factorization q + 1) ∣ g := by
          intro hd'
          have hle := (hq.pow_dvd_iff_le_factorization hg_pos.ne').1 hd'
          omega
        have h3 : q ^ (g.factorization q + 1) ∣ n :=
          (pow_dvd_pow q (by omega : g.factorization q + 1 ≤ 2)).trans ⟨2 ^ a * r, by rw [hn]; ring⟩
        have hv1 := hq_exp (g.factorization q) h1 h2 h3
        rcases ht with rfl | rfl <;> omega
    rcases hm_cases with hm0 | hmt
    · rw [hm0, pow_zero, mul_one] at hd_eq
      have hd1 : d ≠ 1 := by
        intro h1; rw [h1] at hgn; simp at hgn; exact hgne hgn
      have hi1 : 1 ≤ i := by
        by_contra h0; push Not at h0
        have : i = 0 := by omega
        rw [this, pow_zero] at hd_eq; exact hd1 hd_eq
      rw [hd_eq]
      exact hno2pow i hi1 hi_le
    · rw [hmt] at hd_eq
      rw [hd_eq]
      exact hnone i
  -- Step 3: `card_class_modEq` with `p = 2, s = q^2` gives `q^2 ≤ r * q`, contradicting `r < q`.
  obtain ⟨i₁, hi₁⟩ := hget 1 (Or.inl rfl)
  obtain ⟨i₂, hi₂⟩ := hget 2 (Or.inr rfl)
  have hq2_odd : ¬ 2 ∣ q ^ 2 := fun hd => hq_odd (Nat.prime_two.dvd_of_dvd_pow hd)
  have hq2_dvd : q ^ 2 ∣ n := ⟨2 ^ a * r, by rw [hn]; ring⟩
  have hdiv_all : ∀ d ∈ (q ^ 2).divisors.erase 1, ∃ i, cyclotomic (2 ^ i * d) ℤ ∣ setMaskPoly B := by
    intro d hd
    have h1 : d ≠ 1 := (Finset.mem_erase.1 hd).1
    have hdq : d ∣ q ^ 2 := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)
    have hd_cases : d = q ∨ d = q ^ 2 := by
      have hdiv_eq : (q ^ 2).divisors = (Finset.range 3).map ⟨(q ^ ·), Nat.pow_right_injective hq.two_le⟩ :=
        Nat.divisors_prime_pow hq 2
      rw [hdiv_eq] at hd
      simp only [Finset.mem_erase, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk] at hd
      obtain ⟨h1', k, hk, rfl⟩ := hd
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact absurd rfl h1'
      · left; simp
      · right; rfl
    rcases hd_cases with rfl | rfl
    · exact ⟨i₁, by simpa using hi₁⟩
    · exact ⟨i₂, hi₂⟩
  obtain ⟨c, hc⟩ := card_class_modEq Nat.prime_two hq2_odd hq2_dvd hdiv_all
  have hsum : ∑ y ∈ Finset.range (q ^ 2), (B.filter fun b => b.val % q ^ 2 = y).card = r * q := by
    rw [← card_eq_sum_class_of_dvd hq2_dvd B, hB]
  have hsc : ((q ^ 2 : ℕ) : ZMod 2) * c = ((r * q : ℕ) : ZMod 2) := by
    have h1 := congrArg (Nat.cast (R := ZMod 2)) hsum
    rw [Nat.cast_sum, Finset.sum_congr rfl fun y hy => hc y (Finset.mem_range.1 hy),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    simpa using h1
  have hc_one : c.val = 1 := by
    have hq2_z : ((q ^ 2 : ℕ) : ZMod 2) = 1 := by
      have hne : ((q ^ 2 : ℕ) : ZMod 2) ≠ 0 := by
        intro h0; exact hq2_odd ((ZMod.natCast_eq_zero_iff (q ^ 2) 2).1 h0)
      have hv := ZMod.val_lt ((q ^ 2 : ℕ) : ZMod 2)
      have hv0 : ((q ^ 2 : ℕ) : ZMod 2).val ≠ 0 := fun h0 => hne ((ZMod.val_eq_zero _).1 h0)
      have : ((q ^ 2 : ℕ) : ZMod 2).val = 1 := by omega
      exact (ZMod.val_eq_one (by decide : 1 < 2) ((q ^ 2 : ℕ) : ZMod 2)).1 this
    have hrq_z : ((r * q : ℕ) : ZMod 2) = 1 := by
      have hne : ((r * q : ℕ) : ZMod 2) ≠ 0 := by
        intro h0; exact h2rq ((ZMod.natCast_eq_zero_iff (r * q) 2).1 h0)
      have hv := ZMod.val_lt ((r * q : ℕ) : ZMod 2)
      have hv0 : ((r * q : ℕ) : ZMod 2).val ≠ 0 := fun h0 => hne ((ZMod.val_eq_zero _).1 h0)
      have : ((r * q : ℕ) : ZMod 2).val = 1 := by omega
      exact (ZMod.val_eq_one (by decide : 1 < 2) ((r * q : ℕ) : ZMod 2)).1 this
    rw [hq2_z, one_mul, hrq_z] at hsc
    rw [hsc]; decide
  have hge : ∀ y ∈ Finset.range (q ^ 2), 1 ≤ (B.filter fun b => b.val % q ^ 2 = y).card := fun y hy => by
    have h1 := congrArg ZMod.val (hc y (Finset.mem_range.1 hy))
    rw [ZMod.val_natCast, hc_one] at h1
    have := Nat.mod_le (B.filter fun b => b.val % q ^ 2 = y).card 2
    omega
  have htot := Finset.sum_le_sum hge
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, hsum] at htot
  nlinarith

/-- **Fuglede's conjecture on `24 · q² = 2³ · 3 · q²` pulses** for every prime `q ≥ 5`.
This covers `600`, `1176`, `2904`, `4056`, `6936`, … uniformly with no case trees. -/
theorem fugledeOnClock_twentyFour_mul_prime_sq {q : ℕ} [NeZero (24 * q ^ 2)]
    (hq : q.Prime) (hq5 : 5 ≤ q) :
    FugledeOnClock (24 * q ^ 2) := by
  have hq2 : q ≠ 2 := by omega
  have hq3 : q ≠ 3 := by omega
  have hq_odd : ¬ 2 ∣ q := fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 hd).symm
  have hq_nd3 : ¬ q ∣ 3 := fun hd => hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 hd)
  have h3_ndq : ¬ 3 ∣ q := fun hd => hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 hd).symm
  have hcop_q_24 : q.Coprime 24 := by
    change q.Coprime (2 ^ 3 * 3)
    refine Nat.Coprime.mul_right ?_ ?_
    · exact (hq.coprime_iff_not_dvd.2 (by intro hd; exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 hd))).pow_right 3
    · exact hq.coprime_iff_not_dvd.2 hq_nd3
  have hcop_3_q2 : Nat.Coprime 3 (q ^ 2) := (Nat.prime_three.coprime_iff_not_dvd.2 h3_ndq).pow_right 2
  have hpf : Nat.primeFactors (24 * q ^ 2) = {2, 3, q} := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hpd, _⟩
      rcases hp.dvd_mul.1 hpd with h24 | hq2d
      · have hp24 : p ∈ Nat.primeFactors 24 := Nat.mem_primeFactors.2 ⟨hp, h24, by norm_num⟩
        have : Nat.primeFactors 24 = {2, 3} := by decide +kernel
        rw [this] at hp24
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp24
        rcases hp24 with rfl | rfl <;> simp
      · right; right; exact (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow hq2d)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Nat.prime_two, ⟨12 * q ^ 2, by ring⟩, by positivity⟩
      · exact ⟨Nat.prime_three, ⟨8 * q ^ 2, by ring⟩, by positivity⟩
      · exact ⟨hq, ⟨24 * p, by ring⟩, by positivity⟩
  intro A hA
  constructor
  · rintro ⟨B, hB⟩
    exact (isSpectral_of_isTiling_of_card_sq_primeFactors_le_two (by
      have hcard : (({2, 3, q} : Finset ℕ).filter fun p => p ^ 2 ∣ 24 * q ^ 2).card ≤ 2 := by
        have hsub : (({2, 3, q} : Finset ℕ).filter fun p => p ^ 2 ∣ 24 * q ^ 2) ⊆ {2, q} := by
          intro p hp
          obtain ⟨hpm, hpd⟩ := Finset.mem_filter.1 hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpm ⊢
          rcases hpm with rfl | rfl | rfl
          · left; rfl
          · exfalso
            have h9 : (3 : ℕ) ^ 2 ∣ 8 * 3 * q ^ 2 := by convert hpd using 1
            have h3 : 3 ∣ 8 * q ^ 2 := by
              obtain ⟨u, hu⟩ := h9
              exact ⟨u, by linarith⟩
            have h3q2 : 3 ∣ q ^ 2 := (show Nat.Coprime 3 8 by norm_num).dvd_of_dvd_mul_left h3
            exact h3_ndq (Nat.prime_three.dvd_of_dvd_pow h3q2)
          · right; rfl
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [hpf]; exact hcard) hB).1
  · intro hs
    obtain ⟨B, h⟩ := ZMod.isSpectral_iff.1 ((isSpectral_iff_zmod_isSpectral A).1 hs)
    by_cases h3 : 3 ∣ A.card
    swap
    · have : NeZero (2 ^ 3 * q ^ 2) := ⟨by positivity⟩
      have h2p : FugledeOnClock (2 ^ 3 * q ^ 2) := fugledeOnClock_of_card_primeFactors_le_two (by
        have hsub : Nat.primeFactors (2 ^ 3 * q ^ 2) ⊆ {2, q} := by
          intro p hp
          obtain ⟨hp', hpd, _⟩ := Nat.mem_primeFactors.1 hp
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hp'.dvd_mul.1 hpd with h1 | h2
          · left; exact (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).1 (hp'.dvd_of_dvd_pow h1)
          · right; exact (Nat.prime_dvd_prime_iff_eq hp' hq).1 (hp'.dvd_of_dvd_pow h2)
        exact (Finset.card_le_card hsub).trans Finset.card_le_two)
      exact exists_isTiling_of_not_dvd_card_pow (p := 3) (e := 1) (b := 2 ^ 3 * q ^ 2)
        (by ring) Nat.prime_three (by decide)
        (Nat.Coprime.mul_right (by norm_num) ((Nat.prime_three.coprime_iff_not_dvd.2 h3_ndq).pow_right 2))
        h2p hA h h3
    by_cases hqd : q ∣ A.card
    swap
    · have : NeZero (2 ^ 3 * 3) := ⟨by norm_num⟩
      exact exists_isTiling_of_not_dvd_card_pow (p := q) (e := 2) (b := 2 ^ 3 * 3)
        (by ring) hq hq2 hcop_q_24
        (fugledeOnClock_of_card_primeFactors_le_two (by decide +kernel)) hA h hqd
    by_cases h24 : 24 ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := q) (k := 2) (r := 24) (by ring)
        hq (by norm_num) hcop_q_24 hA h h24
    by_cases h3q2 : 3 * q ^ 2 ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := 2) (k := 3) (r := 3 * q ^ 2) (by ring)
        Nat.prime_two (by positivity)
        (Nat.Coprime.mul_right (by norm_num) ((Nat.prime_two.coprime_iff_not_dvd.2 hq_odd).pow_right 2))
        hA h h3q2
    by_cases h8q2 : 8 * q ^ 2 ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := 3) (k := 1) (r := 8 * q ^ 2) (by ring)
        Nat.prime_three (by positivity)
        (Nat.Coprime.mul_right (by norm_num) hcop_3_q2)
        hA h h8q2
    have hpos := hA.card_pos
    have h3q : 3 * q ∣ A.card := (Nat.prime_three.coprime_iff_not_dvd.2 h3_ndq).mul_dvd_of_dvd_of_dvd h3 hqd
    obtain ⟨m, hm⟩ := h3q
    have hq2A : ¬ q ^ 2 ∣ A.card := fun hq2d =>
      h3q2 (hcop_3_q2.mul_dvd_of_dvd_of_dvd h3 hq2d)
    have h8m : ¬ 8 ∣ m := fun ⟨u, hu⟩ => h24 ⟨q * u, by rw [hm, hu]; ring⟩
    have h24q : A.card ≤ 24 * q := by
      have heq_n : 24 * q ^ 2 = q ^ 2 * 24 := by ring
      have : NeZero (q ^ 2 * 24) := ⟨by positivity⟩
      have hcard_le_q : ∀ y ∈ Finset.range 24, (B.filter fun b => b.val % 24 = y).card ≤ q := by
        intro y _
        have hcle : ∀ {M : ℕ} [NeZero M] (hM : M = q ^ 2 * 24) {X Y : Finset (ZMod M)},
            ZMod.IsSpectralPair X Y → (¬ q ^ 2 ∣ X.card) →
            (Y.filter fun b => b.val % 24 = y).card ≤ q := by
          intro M _ hM X Y hXY hnd
          subst hM
          refine (card_class_le (p := q) (k := 2) (r := 24) hq (by norm_num) hcop_q_24 hXY y).trans ?_
          have hqp := pow_card_levels_dvd (n := q ^ 2 * 24) (k := 2) hq ⟨24, by ring⟩ X
          by_contra h8
          have h10 : 2 ≤ (levels q 2 X).card := by
            by_contra h11
            exact h8 ((Nat.pow_le_pow_right hq.pos (by lia : _ ≤ 1)).trans (by norm_num))
          exact hnd ((pow_dvd_pow q h10).trans hqp)
        exact hcle heq_n h hq2A
      have h4 := card_eq_sum_class_of_dvd (⟨q ^ 2, by ring⟩ : 24 ∣ 24 * q ^ 2) B
      rw [h.card_eq, h4]
      exact (Finset.sum_le_sum hcard_le_q).trans (by simp)
    have hm_le : m ≤ 8 := by nlinarith [hq.pos]
    have hm_pos : 0 < m := by nlinarith [hq.pos]
    have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    have hqm : ¬ q ∣ m := fun ⟨u, hu⟩ => hq2A ⟨3 * u, by rw [hm, hu]; ring⟩
    have hnd_3m : ¬ q ∣ 3 * m := fun hd => (hq.dvd_mul.1 hd).elim hq_nd3 hqm
    have : Fact q.Prime := ⟨hq⟩
    have : NeZero (2 ^ 3 * 3) := ⟨by norm_num⟩
    have hno_c : ∀ c, A.card = q * c → ¬ q ∣ c → 24 < q * c → ¬ c ∣ 24 → False := by
      intro c hc hnc hlt hnd
      have hd := card_dvd_of_twoDigits (N := 24 * q ^ 2) (p := q) (b := 2 ^ 3 * 3) (c := c)
        (by ring) hcop_q_24 hq2 h hc hnc (by norm_num; exact hlt)
        (fugledeOnClock_of_card_primeFactors_le_two (by decide +kernel))
      exact hnd hd
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exists_isTiling_of_card_eq_mul_prime_sq (n := 24 * q ^ 2) (a := 3) (r := 3) (q := q)
        hq hq2 (by decide) hq_nd3 (by omega) (by norm_num) (by ring) h (by rw [hm]; ring)
    · exact exists_isTiling_of_twoDigits_of_eq (p := q) (b := 2 ^ 3 * 3) (c := 6) (by ring)
        hcop_q_24 hq2 h (by rw [hm]; ring) hnd_3m (by norm_num; nlinarith) complement_twentyFour_six
    · exact (hno_c 9 (by rw [hm]; ring) hnd_3m (by nlinarith) (by norm_num)).elim
    · exact exists_isTiling_of_twoDigits_of_eq (p := q) (b := 2 ^ 3 * 3) (c := 12) (by ring)
        hcop_q_24 hq2 h (by rw [hm]; ring) hnd_3m (by norm_num; nlinarith) complement_twentyFour_twelve
    · exact (hno_c 15 (by rw [hm]; ring) hnd_3m (by nlinarith) (by norm_num)).elim
    · exact (hno_c 18 (by rw [hm]; ring) hnd_3m (by nlinarith) (by norm_num)).elim
    · exact (hno_c 21 (by rw [hm]; ring) hnd_3m (by nlinarith) (by norm_num)).elim

end TilingCanons
