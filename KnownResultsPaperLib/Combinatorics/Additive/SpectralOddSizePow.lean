module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPairCounts

/-!
# Spectral sets of size `r · q^(b-1)` on `s^a · r · q^b` pulses

Let `s ≠ q` be distinct primes, `a : ℕ`, `b ≥ 1`, and `r > 0` with `s ∤ r`, `q ∤ r`, and `r < q`.
On `n = s^a · r · q^b` pulses, every spectral set `A` of size `r · q^(b-1)` tiles
(`TilingCanons.exists_isTiling_of_card_eq_mul_prime_pow`). The case `s = 2`, `b = 2` is
`TilingCanons.exists_isTiling_of_card_eq_mul_prime_sq`.

**Proof** (no case trees, no Farkas certificates):
1. Since `s ∤ r · q^(b-1) = |B|`, no `Φ_{s^i}` (`1 ≤ i ≤ a`) divides `setMaskPoly B`.
2. If `A` does not tile, for each `t ∈ {1, …, b}`, applying `exists_isTiling_of_pairsGcd_eq_zero`
   to the standard set `S_t = {q^(b+1-t), s, s², …, s^a}` forces some `Φ_{s^i · q^t} ∣ setMaskPoly B`.
3. By `card_class_modEq` with prime `s` and modulus `q^b`, all `q^b` classes of `B` modulo `q^b`
   have the same count `c : ZMod s`. Summing gives `q^b · c = r · q^(b-1)` in `ZMod s`.
   Since `s ∤ r · q^(b-1)`, `c ≠ 0`, so every class has at least `1` element.
4. Hence `q^b ≤ |B| = r · q^(b-1)`, so `q ≤ r`, contradicting `r < q`.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

/-- **Five-parameter obstruction on `s^a · r · q^b` pulses.** If `s ≠ q` are primes, `b ≥ 1`,
`r > 0`, `s ∤ r`, `q ∤ r`, and `r < q`, then every spectral set of size `r · q^(b-1)` in
`ℤ/(s^a · r · q^b)` tiles. -/
theorem exists_isTiling_of_card_eq_mul_prime_pow {n s a r q b : ℕ} [NeZero n]
    (hs : s.Prime) (hq : q.Prime) (hsq : s ≠ q) (hb : 1 ≤ b)
    (hsr : ¬ s ∣ r) (hqr : ¬ q ∣ r) (hrq : r < q) (hr_pos : 0 < r)
    (hn : n = s ^ a * r * q ^ b)
    {A B : Finset (ZMod n)} (h : ZMod.IsSpectralPair A B) (hA : A.card = r * q ^ (b - 1)) :
    ∃ C, IsTiling A C := by
  classical
  have hB : B.card = r * q ^ (b - 1) := h.card_eq.symm.trans hA
  have hne : A.Nonempty := Finset.card_pos.1 (by rw [hA]; exact Nat.mul_pos hr_pos (pow_pos hq.pos _))
  have hsq_nd : ¬ s ∣ q := fun hd => hsq ((Nat.prime_dvd_prime_iff_eq hs hq).1 hd)
  have hqs_nd : ¬ q ∣ s := fun hd => hsq ((Nat.prime_dvd_prime_iff_eq hq hs).1 hd).symm
  have hsrq : ¬ s ∣ r * q ^ (b - 1) := fun hd =>
    (hs.dvd_mul.1 hd).elim hsr (fun hpow => hsq_nd (hs.dvd_of_dvd_pow hpow))
  by_contra hno
  -- Step 1: no `Φ_{s^i}` (`1 ≤ i ≤ a`) divides `setMaskPoly B`, since `s ∤ B.card`.
  have hnospow : ∀ i, 1 ≤ i → i ≤ a → ¬ cyclotomic (s ^ i) ℤ ∣ setMaskPoly B := by
    intro i hi1 hia hd
    have hpk : s ^ a ∣ n := ⟨r * q ^ b, by rw [hn]; ring⟩
    have hcard := pow_card_levels_dvd (n := n) hs hpk B
    have hc1 : 1 ≤ (levels s a B).card :=
      Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hi1, hia⟩, hd⟩⟩
    have hsB : s ∣ B.card := by
      simpa using (pow_dvd_pow s hc1).trans hcard
    rw [hB] at hsB
    exact hsrq hsB
  -- Step 2: for each `t ∈ {1, ..., b}`, the standard set `{q^(b+1-t)} ∪ {s^1, ..., s^a}` forces
  -- some `Φ_{s^i * q^t} ∣ setMaskPoly B`.
  have hget : ∀ t : ℕ, 1 ≤ t → t ≤ b → ∃ i, cyclotomic (s ^ i * q ^ t) ℤ ∣ setMaskPoly B := by
    intro t ht1 htb
    set S : Finset ℕ := insert (q ^ (b + 1 - t)) ((Finset.Icc 1 a).image (fun i => s ^ i))
    have hS_sub : ∀ x ∈ S, x ∈ (Nat.divisors n).filter IsPrimePow := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hmem
      · refine Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨?_, NeZero.ne n⟩, ?_⟩
        · exact (pow_dvd_pow q (by omega : b + 1 - t ≤ b)).trans ⟨s ^ a * r, by rw [hn]; ring⟩
        · exact hq.isPrimePow.pow (by omega)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hmem
        have hi' := Finset.mem_Icc.1 hi
        refine Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨?_, NeZero.ne n⟩, ?_⟩
        · exact (pow_dvd_pow s hi'.2).trans ⟨r * q ^ b, by rw [hn]; ring⟩
        · exact hs.isPrimePow.pow (by omega)
    have hS_prod : A.card * ∏ x ∈ S, x.minFac = n := by
      have hnotmem : q ^ (b + 1 - t) ∉ (Finset.Icc 1 a).image (fun i => s ^ i) := by
        intro hm
        obtain ⟨i, hi, heq⟩ := Finset.mem_image.1 hm
        have hi' := Finset.mem_Icc.1 hi
        have hsd : s ∣ q ^ (b + 1 - t) := by rw [← heq]; exact dvd_pow_self s (by omega)
        exact hsq_nd (hs.dvd_of_dvd_pow hsd)
      have hinj : Set.InjOn (fun i => s ^ i) (Finset.Icc 1 a : Set ℕ) :=
        fun i _ j _ hij => Nat.pow_right_injective hs.two_le hij
      rw [hA, Finset.prod_insert hnotmem, Finset.prod_image hinj]
      have hmf_q : (q ^ (b + 1 - t)).minFac = q := hq.pow_minFac (by omega)
      have hmf_s : ∏ i ∈ Finset.Icc 1 a, (s ^ i).minFac = s ^ a := by
        have hterm : ∀ i ∈ Finset.Icc 1 a, (s ^ i).minFac = s := fun i hi =>
          hs.pow_minFac (by have := (Finset.mem_Icc.1 hi).1; omega)
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, Nat.card_Icc]
        simp
      rw [hmf_q, hmf_s, hn]
      have hqpow : q ^ (b - 1) * q = q ^ b := by
        rw [← pow_succ, Nat.sub_add_cancel hb]
      calc r * q ^ (b - 1) * (q * s ^ a) = s ^ a * r * (q ^ (b - 1) * q) := by ring
        _ = s ^ a * r * q ^ b := by rw [hqpow]
    by_contra hnone
    push Not at hnone
    refine hno (exists_isTiling_of_pairsGcd_eq_zero hne hS_sub hS_prod ?_)
    intro g hg hall
    have hgdvd : g ∣ n := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hg)
    have hgne : g ≠ n := (Finset.mem_erase.1 hg).1
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgdvd (NeZero.pos n)
    refine pairsGcd_eq_zero h.symm hgne ?_
    set d := n / g
    have hd_dvd : d ∣ n := Nat.div_dvd_of_dvd hgdvd
    have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hgdvd) hg_pos
    have hgn : g * d = n := Nat.mul_div_cancel' hgdvd
    have hq_exp : ∀ v : ℕ, q ^ v ∣ g → ¬ q ^ (v + 1) ∣ g → q ^ (v + 1) ∣ n → v + 1 = b + 1 - t := by
      intro v h1 h2 h3
      have hmemS := hall q (Nat.mem_primeFactors.2 ⟨hq, ⟨s ^ a * r * q ^ (b - 1), by
        have hqp : q ^ b = q * q ^ (b - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ']
        rw [hn, hqp]; ring⟩, NeZero.ne n⟩) v h1 h2 h3
      rcases Finset.mem_insert.1 hmemS with heq | hmems
      · exact Nat.pow_right_injective hq.two_le heq
      · exfalso
        obtain ⟨i, hi, heq⟩ := Finset.mem_image.1 hmems
        have hsd : s ∣ q ^ (v + 1) := by rw [← heq]; exact dvd_pow_self s (by have := (Finset.mem_Icc.1 hi).1; omega)
        exact hsq_nd (hs.dvd_of_dvd_pow hsd)
    have hnot_other : ∀ p : ℕ, p.Prime → p ≠ s → p ≠ q → ¬ p ∣ d := by
      intro p hp hps hpq hpd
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
      rcases Finset.mem_insert.1 hmemS with heq | hmems
      · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow (heq ▸ dvd_pow_self p (by omega))))
      · obtain ⟨i, _, heq⟩ := Finset.mem_image.1 hmems
        exact hps ((Nat.prime_dvd_prime_iff_eq hp hs).1 (hp.dvd_of_dvd_pow (heq ▸ dvd_pow_self p (by omega))))
    set i := d.factorization s
    set m := d.factorization q
    have hd_eq : d = s ^ i * q ^ m := by
      apply Nat.eq_of_factorization_eq hd_pos.ne' (Nat.mul_ne_zero (pow_ne_zero _ hs.ne_zero) (pow_ne_zero _ hq.ne_zero))
      intro p
      by_cases hp : p.Prime
      · rw [Nat.factorization_mul (pow_ne_zero _ hs.ne_zero) (pow_ne_zero _ hq.ne_zero),
          Nat.Prime.factorization_pow hs, Nat.Prime.factorization_pow hq]
        by_cases hps : p = s
        · subst hps; simp [i, hsq]
        · by_cases hpq : p = q
          · subst hpq; simp [m, hsq.symm]
          · simp [hps, hpq, Nat.factorization_eq_zero_of_not_dvd (hnot_other p hp hps hpq)]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    have hi_le : i ≤ a := by
      have hvn : n.factorization s = a := by
        rw [hn, Nat.factorization_mul (Nat.mul_ne_zero (pow_ne_zero _ hs.ne_zero) hr_pos.ne') (pow_ne_zero _ hq.ne_zero),
          Nat.factorization_mul (pow_ne_zero _ hs.ne_zero) hr_pos.ne',
          Nat.Prime.factorization_pow hs, Nat.Prime.factorization_pow hq]
        simp [hsq, Nat.factorization_eq_zero_of_not_dvd hsr]
      have hval := congrArg (fun f : ℕ →₀ ℕ => f s) (Nat.factorization_mul hg_pos.ne' hd_pos.ne')
      simp only [FunLike.coe_add, Pi.add_apply, hgn, hvn] at hval
      omega
    have hm_cases : m = 0 ∨ m = t := by
      have hvn : n.factorization q = b := by
        rw [hn, Nat.factorization_mul (Nat.mul_ne_zero (pow_ne_zero _ hs.ne_zero) hr_pos.ne') (pow_ne_zero _ hq.ne_zero),
          Nat.factorization_mul (pow_ne_zero _ hs.ne_zero) hr_pos.ne',
          Nat.Prime.factorization_pow hs, Nat.Prime.factorization_pow hq]
        simp [hsq.symm, Nat.factorization_eq_zero_of_not_dvd hqr]
      have hval := congrArg (fun f : ℕ →₀ ℕ => f q) (Nat.factorization_mul hg_pos.ne' hd_pos.ne')
      simp only [FunLike.coe_add, Pi.add_apply, hgn, hvn] at hval
      by_cases hm0 : m = 0
      · exact Or.inl hm0
      · right
        have hvg_lt : g.factorization q < b := by omega
        have h1 : q ^ g.factorization q ∣ g := Nat.ordProj_dvd g q
        have h2 : ¬ q ^ (g.factorization q + 1) ∣ g := by
          intro hd'
          have hle := (hq.pow_dvd_iff_le_factorization hg_pos.ne').1 hd'
          omega
        have h3 : q ^ (g.factorization q + 1) ∣ n :=
          (pow_dvd_pow q (by omega : g.factorization q + 1 ≤ b)).trans ⟨s ^ a * r, by rw [hn]; ring⟩
        have hv1 := hq_exp (g.factorization q) h1 h2 h3
        omega
    rcases hm_cases with hm0 | hmt
    · rw [hm0, pow_zero, mul_one] at hd_eq
      have hd1 : d ≠ 1 := fun h1 => by rw [h1] at hgn; simp at hgn; exact hgne hgn
      have hi1 : 1 ≤ i := by
        by_contra h0; push Not at h0
        have : i = 0 := by omega
        rw [this, pow_zero] at hd_eq; exact hd1 hd_eq
      rw [hd_eq]
      exact hnospow i hi1 hi_le
    · rw [hmt] at hd_eq
      rw [hd_eq]
      exact hnone i
  -- Step 3: `card_class_modEq` with prime `s` and modulus `q^b` gives `q^b ≤ r * q^(b-1)`.
  have hqb_nd_s : ¬ s ∣ q ^ b := fun hd => hsq_nd (hs.dvd_of_dvd_pow hd)
  have hqb_dvd : q ^ b ∣ n := ⟨s ^ a * r, by rw [hn]; ring⟩
  have hdiv_all : ∀ d ∈ (q ^ b).divisors.erase 1, ∃ i, cyclotomic (s ^ i * d) ℤ ∣ setMaskPoly B := by
    intro d hd
    have h1 : d ≠ 1 := (Finset.mem_erase.1 hd).1
    have hd_mem := Finset.mem_of_mem_erase hd
    rw [Nat.divisors_prime_pow hq b] at hd_mem
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hd_mem
    simp only [Function.Embedding.coeFn_mk] at h1 ⊢
    have htb : t ≤ b := by have := Finset.mem_range.1 ht; omega
    have ht1 : 1 ≤ t := by
      by_contra h0; push Not at h0
      have : t = 0 := by omega
      subst this; simp at h1
    exact hget t ht1 htb
  obtain ⟨c, hc⟩ := card_class_modEq hs hqb_nd_s hqb_dvd hdiv_all
  have hsum : ∑ y ∈ Finset.range (q ^ b), (B.filter fun x => x.val % q ^ b = y).card = r * q ^ (b - 1) := by
    rw [← card_eq_sum_class_of_dvd hqb_dvd B, hB]
  have hsc : ((q ^ b : ℕ) : ZMod s) * c = ((r * q ^ (b - 1) : ℕ) : ZMod s) := by
    have h1 := congrArg (Nat.cast (R := ZMod s)) hsum
    rw [Nat.cast_sum, Finset.sum_congr rfl fun y hy => hc y (Finset.mem_range.1 hy),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    simpa using h1
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, mul_zero] at hsc
    exact hsrq ((ZMod.natCast_eq_zero_iff (r * q ^ (b - 1)) s).1 hsc.symm)
  have hc_pos : 1 ≤ c.val := by
    have : c.val ≠ 0 := fun h0 => hc_ne ((ZMod.val_eq_zero c).1 h0)
    omega
  have hge : ∀ y ∈ Finset.range (q ^ b), 1 ≤ (B.filter fun x => x.val % q ^ b = y).card := fun y hy => by
    have h1 := congrArg ZMod.val (hc y (Finset.mem_range.1 hy))
    rw [ZMod.val_natCast] at h1
    have := Nat.mod_le (B.filter fun x => x.val % q ^ b = y).card s
    omega
  have htot := Finset.sum_le_sum hge
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, hsum] at htot
  have hqpow : q ^ b = q ^ (b - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hb]
  rw [hqpow] at htot
  have := Nat.le_of_mul_le_mul_right (by linarith : q * q ^ (b - 1) ≤ r * q ^ (b - 1)) (pow_pos hq.pos (b - 1))
  omega

/-- **Odd sizes on `2^a · r · q²` pulses.** For `r` odd and an odd prime `q > r`, every spectral set
of size `r · q` tiles. -/
theorem exists_isTiling_of_card_eq_mul_prime_sq {n a r q : ℕ} [NeZero n]
    (hq : q.Prime) (hq2 : q ≠ 2) (hr_odd : ¬ 2 ∣ r) (hqr : ¬ q ∣ r) (hrq : r < q)
    (hr_pos : 0 < r) (hn : n = 2 ^ a * r * q ^ 2)
    {A B : Finset (ZMod n)} (h : ZMod.IsSpectralPair A B) (hA : A.card = r * q) :
    ∃ C, IsTiling A C :=
  exists_isTiling_of_card_eq_mul_prime_pow (b := 2) Nat.prime_two hq hq2.symm (by norm_num)
    hr_odd hqr hrq hr_pos hn h (by simpa using hA)

end TilingCanons
