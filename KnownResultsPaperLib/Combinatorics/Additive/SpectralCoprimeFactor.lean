module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPrimePower

/-!
# Large spectral sets of `ℤ/p^k q^e` tile

For two different primes `p` and `q`, a nonempty spectral set of `ℤ/p^k q^e` whose size is a
multiple of `q ^ e` satisfies the conditions (T1) and (T2) of Coven and Meyerowitz, so it tiles
(`TilingCanons.exists_isTiling_of_pow_dvd_card`).

**Source.** G. Kiss, R. D. Malikiosis, G. Somlai, M. Vizer, *On the discrete Fuglede and Pompeiu
problems*, Analysis & PDE 13 (2020), arXiv:1807.02844v3,
Lemma 6.1 pp. 17-18, there for `p ^ n * q ^ 2`. The argument is theirs; it is written here for any
exponent of `q`, and up to the last step for `p ^ k * r` with `r` prime to `p`.

**The proof.** Let `B` be a spectrum of `A` in `ℤ/p^k r`. A *level* of `A` is an `i` with
`1 ≤ i ≤ k` such that `Φ_{p^i}` divides the mask polynomial of `A`; `m` is the number of levels.

1. Two frequencies of `B` that agree modulo `r` and in the base-`p` digits of index `k - i`, for
   `i` a level, are equal: each class of `B` modulo `r` has at most `p ^ m` elements
   (`card_class_le`), and `|A| ≤ r p^m`. As `p ^ m` divides `|A|`, so does `r p^m` when `r` does,
   and the two are equal (`card_eq_of_dvd_card`).
2. Then `B` has as many levels as `A`, and each class of `A` modulo `r` has `p ^ m` elements. The
   digits at the levels of `B` give such a class a spectrum of its own, and through it `Φ` at the
   *reflected* level `k + 1 - i` divides the mask of the class, for each level `i` of `B`. These are
   all the levels of `A` (`cyclotomic_dvd_class`).
3. So `Φ_{p^i d}` divides the mask of `A` for every level `i` and every `d ∣ r`
   (`cyclotomic_mul_dvd_of_class`), which is (T2); the sizes of the classes give (T1).

From (T1) and (T2) to a tiling: E. M. Coven, A. Meyerowitz, *Tiling the integers with translates
of one finite set*, J. Algebra 212 (1999), Thm A p. 2 of arXiv:math/9802122, through PaperLib
(AI-written, agent-reviewed).-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

section General

variable {n : ℕ} [NeZero n]

/-- The sum of a set `A` at the frequency `-ξ` vanishes exactly when `Φ_m` divides the mask of `A`,
for `m` the order `n / gcd(ξ, n)` of `ξ`. -/
theorem sum_stdAddChar_neg_eq_zero_iff (A : Finset (ZMod n)) (ξ : ZMod n) :
    ∑ a ∈ A, stdAddChar (-(a * ξ)) = 0 ↔ cyclotomic (n / Nat.gcd ξ.val n) ℤ ∣ setMaskPoly A := by
  have hg : Nat.gcd ξ.val n ∣ n := Nat.gcd_dvd_right _ _
  have hm0 : n / Nat.gcd ξ.val n ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hg) (Nat.pos_of_dvd_of_pos hg (NeZero.pos n))).ne'
  rw [← dft_setRealWeight_eq_zero_iff_cyclotomic_dvd (Nat.div_dvd_of_dvd hg) hm0 A
    (ξ := ξ) (by rw [mem_gcdStratum_iff, Nat.div_div_self hg (NeZero.ne n)]), dft_apply]
  simp [setRealWeight_apply, apply_ite Complex.ofReal]

/-- Two frequencies with the same base-`p` digit of index `v` that agree modulo `p ^ v` agree
modulo `p ^ (v + 1)`. -/
theorem pow_succ_dvd_val_sub_of_digit_eq {p v : ℕ} (hv : p ^ (v + 1) ∣ n) {l l' : ZMod n}
    (h : p ^ v ∣ (l - l').val) (hd : l.val / p ^ v % p = l'.val / p ^ v % p) :
    p ^ (v + 1) ∣ (l - l').val := by
  set ξ := l - l' with hξ
  have hmod : ∀ d, d ∣ n → l.val ≡ ξ.val + l'.val [MOD d] := by
    intro d hdn
    have : l.val = (ξ.val + l'.val) % n := by rw [← ZMod.val_add, hξ, sub_add_cancel]
    rw [this]
    exact (Nat.mod_modEq _ _).of_dvd hdn
  have hlow : l.val % p ^ v = l'.val % p ^ v := by
    have h1 := hmod _ ((pow_dvd_pow p (Nat.le_succ v)).trans hv)
    have h3 := h1.trans (Nat.ModEq.add_right l'.val ((Nat.modEq_zero_iff_dvd).2 h))
    rwa [zero_add] at h3
  have hnext : l.val ≡ l'.val [MOD p ^ (v + 1)] := by
    rw [Nat.ModEq, Nat.mod_pow_succ, Nat.mod_pow_succ, hlow, hd]
  refine (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_right_cancel' l'.val ?_)
  rw [zero_add]
  exact (hmod _ hv).symm.trans hnext

/-- Two frequencies of a spectrum: `Φ` at the order of their difference divides the mask. -/
theorem cyclotomic_dvd_of_isSpectralPair {A B : Finset (ZMod n)}
    (h : ZMod.IsSpectralPair A B) {l l' : ZMod n} (hl : l ∈ B) (hl' : l' ∈ B) (hne : l ≠ l') :
    cyclotomic (n / Nat.gcd (l - l').val n) ℤ ∣ setMaskPoly A := by
  rw [← sum_stdAddChar_neg_eq_zero_iff]
  simpa only [← mul_neg, neg_sub] using (isSpectralPair_iff.1 h).2 l' hl' l hl hne.symm

/-- `d` divides `(a - b).val` when `a` and `b` leave the same remainder by `d`, for `d ∣ n`. -/
theorem dvd_val_sub_iff {d : ℕ} (hd : d ∣ n) (a b : ZMod n) :
    d ∣ (a - b).val ↔ a.val % d = b.val % d :=
  (mem_grid_iff_dvd_val_sub hd).symm.trans ((mem_grid_iff_mod_eq hd).trans eq_comm)

end General

section Levels

variable {n p : ℕ}

/-- The indices `i` with `1 ≤ i ≤ k` such that `Φ_{p^i}` divides the mask of `A`. -/
noncomputable def levels (p k : ℕ) (A : Finset (ZMod n)) : Finset ℕ :=
  open Classical in (Finset.Icc 1 k).filter fun i => cyclotomic (p ^ i) ℤ ∣ setMaskPoly A

theorem mem_levels {k i : ℕ} {A : Finset (ZMod n)} :
    i ∈ levels p k A ↔ (1 ≤ i ∧ i ≤ k) ∧ cyclotomic (p ^ i) ℤ ∣ setMaskPoly A := by
  simp [levels]

/-- The prime powers `p ^ i`, for `i` a level: their least prime factors multiply to `p ^ m`. -/
theorem prod_minFac_image_levels (hp : p.Prime) (k : ℕ) (A : Finset (ZMod n)) :
    ∏ s ∈ (levels p k A).image (p ^ ·), s.minFac = p ^ (levels p k A).card := by
  rw [Finset.prod_image (Nat.pow_right_injective hp.two_le).injOn, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun i hi => hp.pow_minFac ?_
  have := (mem_levels.1 hi).1.1
  lia

theorem image_levels_subset [NeZero n] (hp : p.Prime) {k : ℕ} (hk : p ^ k ∣ n)
    (A : Finset (ZMod n)) :
    (levels p k A).image (p ^ ·) ⊆ primePowCyclotomicDivisors A := by
  intro s hs
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_levels.1 hi
  exact mem_primePowCyclotomicDivisors_iff.2
    ⟨(pow_dvd_pow p h2).trans hk, hp.isPrimePow.pow (by lia), h3⟩

/-- `p ^ m` divides `|A|`, for `m` the number of levels of `A`. -/
theorem pow_card_levels_dvd [NeZero n] (hp : p.Prime) {k : ℕ} (hk : p ^ k ∣ n)
    (A : Finset (ZMod n)) : p ^ (levels p k A).card ∣ A.card := by
  rw [← prod_minFac_image_levels hp]
  exact (Finset.prod_dvd_prod_of_subset _ _ _ (image_levels_subset hp hk A)).trans
    (prod_minFac_dvd_card A)

end Levels

section Coprime

variable {p k r : ℕ} [NeZero (p ^ k * r)]

omit [NeZero (p ^ k * r)] in
theorem card_eq_sum_class (hr : 0 < r) (B : Finset (ZMod (p ^ k * r))) :
    B.card = ∑ y ∈ Finset.range r, (B.filter fun b => b.val % r = y).card :=
  Finset.card_eq_sum_card_fiberwise fun _ _ =>
    Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hr))

/-- A nonzero difference divisible by `r` has order `p ^ i` for some `i` from `1` to `k`. -/
theorem exists_gcd_eq_of_dvd (hp : p.Prime) (hr : 0 < r) {x : ZMod (p ^ k * r)} (hx : x ≠ 0)
    (h : r ∣ x.val) : ∃ v < k, Nat.gcd x.val (p ^ k * r) = p ^ v * r ∧
      p ^ k * r / Nat.gcd x.val (p ^ k * r) = p ^ (k - v) := by
  obtain ⟨c, hc⟩ : r ∣ Nat.gcd x.val (p ^ k * r) := Nat.dvd_gcd h (dvd_mul_left _ _)
  have hck : c ∣ p ^ k := by
    have := Nat.gcd_dvd_right x.val (p ^ k * r)
    rw [hc, mul_comm] at this
    exact Nat.dvd_of_mul_dvd_mul_right hr this
  obtain ⟨v, hvk, rfl⟩ := (Nat.dvd_prime_pow hp).1 hck
  replace hc := hc.trans (mul_comm _ _)
  refine ⟨v, lt_of_le_of_ne hvk ?_, hc, ?_⟩
  · rintro rfl
    exact hx ((ZMod.val_eq_zero _).1
      (Nat.eq_zero_of_dvd_of_lt (hc.symm.dvd.trans (Nat.gcd_dvd_left _ _)) x.val_lt))
  · rw [hc, Nat.mul_div_mul_right _ _ hr, Nat.pow_div hvk hp.pos]

/-- Frequencies of a spectrum of `A` that agree modulo `r` are at most `p ^ m`: they are told apart
by their base-`p` digits at the levels of `A`. -/
theorem card_class_le (hp : p.Prime) (hr : 0 < r) (hpr : p.Coprime r)
    {A B : Finset (ZMod (p ^ k * r))} (h : ZMod.IsSpectralPair A B) (y : ℕ) :
    (B.filter fun b => b.val % r = y).card ≤ p ^ (levels p k A).card := by
  classical
  have hcard := Finset.card_le_card_of_injOn (s := B.filter fun b => b.val % r = y)
    (t := Finset.univ)
    (fun l (i : levels p k A) => (⟨l.val / p ^ (k - i) % p, Nat.mod_lt _ hp.pos⟩ : Fin p))
    (by simp) ?_
  · simpa using hcard
  intro l hl l' hl' hf
  by_contra hne
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hl hl'
  obtain ⟨v, hvk, hg, hquot⟩ := exists_gcd_eq_of_dvd hp hr (sub_ne_zero.2 hne)
    ((dvd_val_sub_iff (dvd_mul_left r (p ^ k)) l l').2 (hl.2.trans hl'.2.symm))
  have hmem : k - v ∈ levels p k A := mem_levels.2 ⟨⟨by lia, Nat.sub_le _ _⟩,
    hquot ▸ cyclotomic_dvd_of_isSpectralPair h hl.1 hl'.1 hne⟩
  have hN : p ^ (v + 1) ∣ p ^ k * r := (pow_dvd_pow p hvk).trans (dvd_mul_right _ _)
  have hdig := congrArg Fin.val (congrFun hf ⟨k - v, hmem⟩)
  simp only [Nat.sub_sub_self hvk.le] at hdig
  have h1 : p ^ (v + 1) ∣ p ^ v * r := hg ▸ Nat.dvd_gcd (pow_succ_dvd_val_sub_of_digit_eq hN
    ((dvd_mul_right _ r).trans (hg.symm.dvd.trans (Nat.gcd_dvd_left _ _))) hdig) hN
  rw [pow_succ] at h1
  have h2 : p ∣ r := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos v) h1
  exact hp.one_lt.ne' (Nat.dvd_one.1 (hpr ▸ Nat.dvd_gcd dvd_rfl h2))

theorem card_eq_of_dvd_card (hp : p.Prime) (hr : 0 < r) (hpr : p.Coprime r)
    {A B : Finset (ZMod (p ^ k * r))} (hA : A.Nonempty) (h : ZMod.IsSpectralPair A B)
    (hrA : r ∣ A.card) : A.card = r * p ^ (levels p k A).card := by
  refine le_antisymm ?_ (Nat.le_of_dvd hA.card_pos
    ((hpr.symm.pow_right _).mul_dvd_of_dvd_of_dvd hrA
      (pow_card_levels_dvd hp (dvd_mul_right _ _) A)))
  rw [h.card_eq, card_eq_sum_class hr B]
  refine (Finset.sum_le_card_nsmul _ _ _ fun y _ => card_class_le hp hr hpr h y).trans ?_
  simp

/-- **Reflection of the levels.** When `r` divides the size of a spectral set `A` of `ℤ/p^k r`,
each class of `A` modulo `r` has `p ^ m` elements, and `Φ_{p^i}` divides the mask of each class for
every level `i` of `A`. -/
theorem cyclotomic_dvd_class (hp : p.Prime) (hr : 0 < r) (hpr : p.Coprime r)
    {A B : Finset (ZMod (p ^ k * r))} (hA : A.Nonempty) (h : ZMod.IsSpectralPair A B)
    (hrA : r ∣ A.card) {y : ℕ} (hy : y < r) :
    (A.filter fun a => a.val % r = y).card = p ^ (levels p k A).card ∧
      ∀ i ∈ levels p k A,
        cyclotomic (p ^ i) ℤ ∣ setMaskPoly (A.filter fun a => a.val % r = y) := by
  classical
  have hB : B.Nonempty := Finset.card_pos.1 (h.card_eq ▸ hA.card_pos)
  have hcard := card_eq_of_dvd_card hp hr hpr hA h hrA
  have hpr' : ¬ p ∣ r := fun hd => hp.one_lt.ne' (Nat.dvd_one.1 (hpr ▸ Nat.dvd_gcd dvd_rfl hd))
  -- `A` and `B` have the same number of levels
  have hm : (levels p k B).card = (levels p k A).card := by
    have h1 := card_eq_of_dvd_card hp hr hpr hB h.symm (h.card_eq ▸ hrA)
    rw [← h.card_eq, hcard] at h1
    exact (Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_left hr h1)).symm
  have hle : ∀ y ∈ Finset.range r, (A.filter fun a => a.val % r = y).card ≤
      p ^ (levels p k A).card := fun y _ => hm ▸ card_class_le hp hr hpr h.symm y
  have hclass : ∀ y ∈ Finset.range r, (A.filter fun a => a.val % r = y).card =
      p ^ (levels p k A).card := by
    refine (Finset.sum_eq_sum_iff_of_le hle).1 ?_
    rw [← card_eq_sum_class hr A, hcard]
    simp
  -- each class pairs with the standard set of the levels of `B`
  set S := (levels p k B).image (p ^ ·) with hS
  have hSsub : S ⊆ (p ^ k * r).divisors.filter IsPrimePow := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨⟨h1, h2⟩, -⟩ := mem_levels.1 hi
    exact Finset.mem_filter.2 ⟨Nat.mem_divisors.2
      ⟨(pow_dvd_pow p h2).trans (dvd_mul_right _ _), NeZero.ne _⟩, hp.isPrimePow.pow (by lia)⟩
  have hE : (spectrumStandardSet (p ^ k * r) S).card = p ^ (levels p k A).card := by
    rw [card_spectrumStandardSet hSsub, hS, prod_minFac_image_levels hp, hm]
  have hpair : ∀ y < r, ZMod.IsSpectralPair (A.filter fun a => a.val % r = y)
      (spectrumStandardSet (p ^ k * r) S) := by
    intro y hy
    refine ZMod.IsSpectralPair.symm (isSpectralPair_iff.2
      ⟨by rw [hE, hclass y (Finset.mem_range.2 hy)], fun a ha a' ha' hne => ?_⟩)
    rw [Finset.mem_filter] at ha ha'
    have key : cyclotomic (p ^ k * r / Nat.gcd (a' - a).val (p ^ k * r)) ℤ ∣
        setMaskPoly (spectrumStandardSet (p ^ k * r) S) := by
      have hdvd := cyclotomic_dvd_of_isSpectralPair h.symm ha'.1 ha.1 hne.symm
      obtain ⟨v, hvk, -, hquot⟩ := exists_gcd_eq_of_dvd hp hr (sub_ne_zero.2 hne.symm)
        ((dvd_val_sub_iff (dvd_mul_left r (p ^ k)) a' a).2 (ha'.2.trans ha.2.symm))
      rw [hquot] at hdvd ⊢
      have hmem : k - v ∈ levels p k B := mem_levels.2 ⟨⟨by lia, Nat.sub_le _ _⟩, hdvd⟩
      refine (cyclotomic_dvd_setMaskPoly_spectrumStandardSet_iff S
        ((pow_dvd_pow p (Nat.sub_le _ _)).trans (dvd_mul_right _ _))
        (Nat.one_lt_pow (by lia) hp.one_lt)).2 ⟨p, ?_, ?_⟩
      · rw [Nat.primeFactors_prime_pow (by lia) hp]; simp
      · rw [hp.factorization_pow, Finsupp.single_eq_same]
        exact Finset.mem_image_of_mem _ hmem
    rw [← sum_stdAddChar_neg_eq_zero_iff] at key
    simpa only [← mul_neg, neg_sub] using key
  -- the reflected levels
  have hrefl : ∀ y < r, ∀ i ∈ levels p k B,
      cyclotomic (p ^ (k + 1 - i)) ℤ ∣ setMaskPoly (A.filter fun a => a.val % r = y) := by
    intro y hy i hi
    obtain ⟨⟨h1, h2⟩, -⟩ := mem_levels.1 hi
    have hmem : p ^ (i - 1) * r ∈ divSet (spectrumStandardSet (p ^ k * r) S) := by
      refine mem_divSet_spectrumStandardSet_iff.2
        ⟨Nat.mul_dvd_mul_right (pow_dvd_pow p (by lia)) r, fun s hs => ?_⟩
      have hsp := Nat.prime_of_mem_primeFactors hs
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hr.ne',
        Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hr.ne', add_apply, add_apply,
        hp.factorization_pow, hp.factorization_pow]
      by_cases hsq : s = p
      · subst hsq
        right
        rw [Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpr', add_zero,
          Nat.sub_add_cancel h1]
        exact Finset.mem_image_of_mem _ hi
      · left
        rw [Finsupp.single_eq_of_ne hsq, Finsupp.single_eq_of_ne hsq]
    obtain ⟨e, he, e', he', hee⟩ := mem_divSet_iff.1 hmem
    have hne : e ≠ e' := by
      rintro rfl
      rw [sub_self, ZMod.val_zero, Nat.gcd_zero_left] at hee
      have := Nat.eq_of_mul_eq_mul_right hr hee
      have := Nat.pow_right_injective hp.two_le this
      lia
    have := cyclotomic_dvd_of_isSpectralPair (hpair y hy) he he' hne
    rwa [hee, Nat.mul_div_mul_right _ _ hr, Nat.pow_div (by lia) hp.pos,
      show k - (i - 1) = k + 1 - i by lia] at this
  refine ⟨hclass y (Finset.mem_range.2 hy), fun i hi => ?_⟩
  -- the reflection sends the levels of `B` onto those of `A`
  have hmaps : ∀ i ∈ levels p k B, k + 1 - i ∈ levels p k A := by
    intro i hi
    obtain ⟨⟨h1, h2⟩, -⟩ := mem_levels.1 hi
    refine mem_levels.2 ⟨⟨by lia, by lia⟩, ?_⟩
    have hsum : setMaskPoly A =
        ∑ y ∈ Finset.range r, setMaskPoly (A.filter fun a => a.val % r = y) := by
      simp only [setMaskPoly_def]
      exact (Finset.sum_fiberwise_of_maps_to
        (fun a _ => Finset.mem_range.2 (Nat.mod_lt _ hr)) _).symm
    rw [hsum]
    exact Finset.dvd_sum fun y hy => hrefl y (Finset.mem_range.1 hy) i hi
  obtain ⟨i', hi', rfl⟩ := Finset.surj_on_of_inj_on_of_card_le (fun i _ => k + 1 - i) hmaps
    (fun a b ha hb hab => by
      have := (mem_levels.1 ha).1
      have := (mem_levels.1 hb).1
      lia) hm.ge i hi
  exact hrefl y hy i' hi'

/-- The character of a frequency `p ^ k * t` depends on `a` only modulo `r`. -/
theorem mul_pow_mul_eq {a : ZMod (p ^ k * r)} {y t : ℕ} (ha : a.val % r = y) (d : ℕ)
    (htd : t * d = r) : a * ((p ^ k * t : ℕ) : ZMod (p ^ k * r)) =
      ((y * (p ^ k * t) : ℕ) : ZMod (p ^ k * r)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul]
  rw [ZMod.natCast_eq_natCast_iff]
  have h1 : a.val ≡ y [MOD d] :=
    ((Nat.modEq_iff_dvd' (ha ▸ Nat.mod_le _ _)).2 ((Dvd.intro_left t htd).trans
      (ha ▸ Nat.dvd_sub_mod _))).symm
  have := (h1.mul_left' (p ^ k * t))
  rw [mul_comm (p ^ k * t) a.val, mul_comm (p ^ k * t) y, mul_assoc (p ^ k), htd] at this
  exact this

/-- When every class of `A` modulo `r` has `Φ_{p^i}` in its mask, `Φ_{p^i d}` divides the mask
of `A` for every `d ∣ r`. -/
theorem cyclotomic_mul_dvd_of_class (hp : p.Prime) (hr : 0 < r) (hpr : p.Coprime r)
    {A : Finset (ZMod (p ^ k * r))} {i d : ℕ} (hik : i ≤ k) (hd : d ∣ r)
    (h : ∀ y < r, cyclotomic (p ^ i) ℤ ∣ setMaskPoly (A.filter fun a => a.val % r = y)) :
    cyclotomic (p ^ i * d) ℤ ∣ setMaskPoly A := by
  classical
  obtain ⟨t, htd⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 => hr.ne' (by rw [htd, h0, zero_mul])
  have ht0 : 0 < t := Nat.pos_of_ne_zero fun h0 => hr.ne' (by rw [htd, h0, mul_zero])
  have hpd : p.Coprime d := hpr.coprime_dvd_right ⟨t, htd⟩
  have hpk : p ^ k = p ^ i * p ^ (k - i) := by rw [← pow_add, Nat.add_sub_cancel' hik]
  have hgcd : ∀ m : ℕ, Nat.gcd ((m : ZMod (p ^ k * r))).val (p ^ k * r) =
      Nat.gcd m (p ^ k * r) := fun m => by
    rw [ZMod.val_natCast, Nat.gcd_comm m, Nat.gcd_rec (p ^ k * r) m]
  -- `ξ₁` has order `p ^ i`, and `ξ = ξ₁ + p ^ k * t` has order `p ^ i * d`
  have h1 : p ^ k * r / Nat.gcd (((p ^ (k - i) * r : ℕ) : ZMod (p ^ k * r))).val (p ^ k * r) =
      p ^ i := by
    rw [hgcd, hpk, mul_assoc, Nat.gcd_mul_left_right,
      Nat.mul_div_cancel _ (mul_pos (pow_pos hp.pos _) hr)]
  have hcop : Nat.gcd (d + p ^ i) (p ^ i * d) = 1 := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.coprime_add_self_left]
      exact hpd.symm.pow_right i
    · rw [Nat.coprime_self_add_left]
      exact hpd.pow_left i
  have h2 : p ^ k * r / Nat.gcd (((p ^ (k - i) * r + p ^ k * t : ℕ) : ZMod (p ^ k * r))).val
      (p ^ k * r) = p ^ i * d := by
    have e1 : p ^ (k - i) * r + p ^ k * t = p ^ (k - i) * t * (d + p ^ i) := by
      rw [hpk, htd]; ring
    have e2 : p ^ k * r = p ^ (k - i) * t * (p ^ i * d) := by rw [hpk, htd]; ring
    rw [hgcd, e1, e2, Nat.gcd_mul_left, hcop, mul_one,
      Nat.mul_div_cancel_left _ (mul_pos (pow_pos hp.pos _) ht0)]
  rw [← h2, ← sum_stdAddChar_neg_eq_zero_iff,
    ← Finset.sum_fiberwise_of_maps_to (s := A) (t := Finset.range r) (g := fun a => a.val % r)
      (fun a _ => Finset.mem_range.2 (Nat.mod_lt _ hr))]
  refine Finset.sum_eq_zero fun y hy => ?_
  have hy0 := (sum_stdAddChar_neg_eq_zero_iff _ ((p ^ (k - i) * r : ℕ) : ZMod (p ^ k * r))).2
    (h1.symm ▸ h y (Finset.mem_range.1 hy))
  rw [← mul_zero (stdAddChar (-((y * (p ^ k * t) : ℕ) : ZMod (p ^ k * r)))), ← hy0,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  rw [Nat.cast_add, mul_add, mul_pow_mul_eq (Finset.mem_filter.1 ha).2 d
    (by rw [htd, mul_comm])]
  ring

end Coprime

section CoprimePrimePow

variable {p q k e : ℕ} [NeZero (p ^ k * q ^ e)]

/-- **A large spectral set tiles.** On `ℤ/p^k q^e`, a nonempty spectral set whose size is a
multiple of `q ^ e` satisfies (T1) and (T2). -/
theorem satisfiesT1_and_satisfiesT2_of_pow_dvd_card (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {A B : Finset (ZMod (p ^ k * q ^ e))} (hA : A.Nonempty) (h : ZMod.IsSpectralPair A B)
    (hqA : q ^ e ∣ A.card) : SatisfiesT1 A ∧ SatisfiesT2 A := by
  classical
  have hr : 0 < q ^ e := pow_pos hq.pos e
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  have hpr : p.Coprime (q ^ e) := hcop.pow_right e
  have hcard := card_eq_of_dvd_card hp hr hpr hA h hqA
  have hclass := fun y (hy : y < q ^ e) => cyclotomic_dvd_class hp hr hpr hA h hqA hy
  -- `Φ_{q^j}` divides the mask: the classes modulo `q ^ e` have the same size
  have hqj : ∀ j ∈ Finset.Icc 1 e, cyclotomic (q ^ j) ℤ ∣ setMaskPoly A := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hcount : ∀ i ≤ e, ∀ x : ZMod (p ^ k * q ^ e),
        (A ∩ plane q i x).card = q ^ (e - i) * p ^ (levels p k A).card := by
      intro i hi x
      have hdi : q ^ i ∣ p ^ k * q ^ e := (pow_dvd_pow q hi).trans (dvd_mul_left _ _)
      rw [Finset.card_eq_sum_card_fiberwise (f := fun a : ZMod (p ^ k * q ^ e) => a.val % q ^ e)
        (t := (Finset.range (q ^ e)).filter fun y => y % q ^ i = x.val % q ^ i)]
      · rw [Finset.sum_congr rfl (g := fun _ => p ^ (levels p k A).card), Finset.sum_const,
          smul_eq_mul]
        · congr 1
          have hqe : q ^ e = q ^ i * q ^ (e - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
          have hc := Nat.mod_lt x.val (pow_pos hq.pos i)
          have himg : (Finset.range (q ^ e)).filter (fun y => y % q ^ i = x.val % q ^ i) =
              (Finset.range (q ^ (e - i))).image fun t => q ^ i * t + x.val % q ^ i := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
            refine ⟨fun hy => ⟨y / q ^ i, ?_, by rw [← hy.2, Nat.div_add_mod]⟩, ?_⟩
            · exact Nat.div_lt_of_lt_mul (hqe ▸ hy.1)
            · rintro ⟨t, ht, rfl⟩
              refine ⟨?_, by rw [Nat.mul_add_mod, Nat.mod_mod]⟩
              calc q ^ i * t + x.val % q ^ i < q ^ i * (t + 1) := by rw [mul_add, mul_one]; lia
                _ ≤ q ^ e := by rw [hqe]; exact Nat.mul_le_mul_left _ ht
          rw [himg, Finset.card_image_of_injective _ fun t t' ht =>
            Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos i) (Nat.add_right_cancel ht),
            Finset.card_range]
        · intro y hy
          rw [Finset.mem_filter, Finset.mem_range] at hy
          rw [← (hclass y hy.1).1]
          congr 1
          ext a
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_inter, plane_def,
            mem_grid_iff_mod_eq hdi]
          refine ⟨fun ha => ⟨ha.1.1, ha.2⟩, fun ha => ⟨⟨ha.1, ?_⟩, ha.2⟩⟩
          rw [← hy.2, ← ha.2, Nat.mod_mod_of_dvd _ (pow_dvd_pow q hi)]
      · intro a ha
        rw [Finset.mem_coe, Finset.mem_inter, plane_def, mem_grid_iff_mod_eq hdi] at ha
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.mod_lt _ hr, by rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow q hi), ha.2]⟩
    refine (cyclotomic_prime_pow_dvd_setMaskPoly_iff hq hj.1
      ((pow_dvd_pow q hj.2).trans (dvd_mul_left _ _)) A).2 fun x => ?_
    rw [hcount j hj.2, hcount (j - 1) (by lia), ← mul_assoc, ← pow_succ',
      show e - j + 1 = e - (j - 1) by lia]
  have hqmem : (Finset.Icc 1 e).image (q ^ ·) ⊆ primePowCyclotomicDivisors A := by
    intro s hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hs
    have hj' := Finset.mem_Icc.1 hj
    exact mem_primePowCyclotomicDivisors_iff.2 ⟨(pow_dvd_pow q hj'.2).trans (dvd_mul_left _ _),
      hq.isPrimePow.pow (by lia), hqj j hj⟩
  have hpq_pow : ∀ i j, 1 ≤ i → p ^ i ≠ q ^ j := by
    intro i j hi he
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1
      (hp.dvd_of_dvd_pow (he ▸ dvd_pow_self p (by lia))))
  have hdisj : Disjoint ((levels p k A).image (p ^ ·)) ((Finset.Icc 1 e).image (q ^ ·)) := by
    rw [Finset.disjoint_left]
    intro s hs hs'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hs'
    exact hpq_pow i j (mem_levels.1 hi).1.1 hj.symm
  -- every prime power dividing the order is a power of `p` or of `q`
  have hsplit : ∀ s ∈ primePowCyclotomicDivisors A,
      (∃ i ∈ levels p k A, s = p ^ i) ∨ ∃ j ∈ Finset.Icc 1 e, s = q ^ j := by
    intro s hs
    obtain ⟨hsn, hspp, hdvd⟩ := mem_primePowCyclotomicDivisors_iff.1 hs
    have h1 : ∀ {t : ℕ}, t = 0 → ∀ c : ℕ, s ≠ c ^ t := by
      rintro t rfl c rfl
      exact not_isPrimePow_one (by simpa using hspp)
    rcases ((hcop.pow k e).isPrimePow_dvd_mul hspp).1 hsn with hs | hs
    · obtain ⟨i, hik, rfl⟩ := (Nat.dvd_prime_pow hp).1 hs
      exact Or.inl ⟨i, mem_levels.2 ⟨⟨Nat.pos_of_ne_zero fun h0 => h1 h0 p rfl, hik⟩, hdvd⟩, rfl⟩
    · obtain ⟨j, hje, rfl⟩ := (Nat.dvd_prime_pow hq).1 hs
      exact Or.inr ⟨j, Finset.mem_Icc.2 ⟨Nat.pos_of_ne_zero fun h0 => h1 h0 q rfl, hje⟩, rfl⟩
  refine ⟨satisfiesT1_iff_nat.2 (Nat.dvd_antisymm ?_ (prod_minFac_dvd_card A)),
    satisfiesT2_iff.2 ?_⟩
  · have hq' : ∏ s ∈ (Finset.Icc 1 e).image (q ^ ·), s.minFac = q ^ e := by
      rw [Finset.prod_image (Nat.pow_right_injective hq.two_le).injOn,
        Finset.prod_congr rfl (g := fun _ => q) fun j hj => hq.pow_minFac
          (by have := (Finset.mem_Icc.1 hj).1; lia), Finset.prod_const]
      simp
    have he : A.card = ∏ s ∈ (levels p k A).image (p ^ ·) ∪ (Finset.Icc 1 e).image (q ^ ·),
        s.minFac := by
      rw [Finset.prod_union hdisj, hq', prod_minFac_image_levels hp, hcard, mul_comm]
    rw [he]
    exact Finset.prod_dvd_prod_of_subset _ _ _
      (Finset.union_subset (image_levels_subset hp (dvd_mul_right _ _) A) hqmem)
  · intro S hS hScop hne
    -- two members of `S` divisible by the same prime are equal
    have huniq : ∀ {c s t : ℕ}, 1 < c → s ∈ S → t ∈ S → c ∣ s → c ∣ t → s = t := by
      intro c s t hc hs ht hcs hct
      by_contra hst
      exact hc.ne' (Nat.dvd_one.1 (hScop hs ht hst ▸ Nat.dvd_gcd hcs hct))
    -- the part of `S` made of powers of `q` multiplies to a divisor of `q ^ e`
    by_cases hP : ∃ i ∈ levels p k A, p ^ i ∈ S
    · obtain ⟨i, hi, hiS⟩ := hP
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_levels.1 hi
      have hd : ∏ s ∈ S.erase (p ^ i), s ∣ q ^ e := by
        refine Finset.prod_dvd_of_isRelPrime (fun s hs t ht hst =>
          Nat.coprime_iff_isRelPrime.1 <|
            hScop (Finset.mem_of_mem_erase hs) (Finset.mem_of_mem_erase ht) hst) fun s hs => ?_
        obtain ⟨hsne, hsS⟩ := Finset.mem_erase.1 hs
        rcases hsplit s (hS hsS) with ⟨i', hi', rfl⟩ | ⟨j, hj, rfl⟩
        · exact absurd (huniq hp.one_lt hsS hiS
            (dvd_pow_self p (by have := (mem_levels.1 hi').1.1; lia))
            (dvd_pow_self p (by lia))) hsne
        · exact pow_dvd_pow q (Finset.mem_Icc.1 hj).2
      rw [← Finset.mul_prod_erase S _ hiS]
      exact cyclotomic_mul_dvd_of_class hp hr hpr h2 hd fun y hy => (hclass y hy).2 i hi
    · obtain ⟨s, hs⟩ := hne
      have hS' : ∀ t ∈ S, ∃ j ∈ Finset.Icc 1 e, t = q ^ j := fun t ht =>
        (hsplit t (hS ht)).resolve_left fun ⟨i, hi, hti⟩ => hP ⟨i, hi, hti ▸ ht⟩
      have hqdvd : ∀ t ∈ S, q ∣ t := by
        intro t ht
        obtain ⟨j, hj, rfl⟩ := hS' t ht
        exact dvd_pow_self q (by have := (Finset.mem_Icc.1 hj).1; lia)
      have hS1 : S = {s} := Finset.eq_singleton_iff_unique_mem.2
        ⟨hs, fun t ht => huniq hq.one_lt ht hs (hqdvd t ht) (hqdvd s hs)⟩
      rw [hS1, Finset.prod_singleton]
      exact (mem_primePowCyclotomicDivisors_iff.1 (hS hs)).2.2

theorem exists_isTiling_of_pow_dvd_card (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {A B : Finset (ZMod (p ^ k * q ^ e))} (hA : A.Nonempty) (h : ZMod.IsSpectralPair A B)
    (hqA : q ^ e ∣ A.card) : ∃ C, IsTiling A C := by
  obtain ⟨h1, h2⟩ := satisfiesT1_and_satisfiesT2_of_pow_dvd_card hp hq hpq hA h hqA
  exact ⟨_, isTiling_complementStandardSet_of_satisfiesT1_of_satisfiesT2 h1 h2⟩

end CoprimePrimePow

end TilingCanons
