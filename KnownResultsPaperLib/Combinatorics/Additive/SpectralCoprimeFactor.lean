module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPrimePower

/-!
# The classes of a spectral set modulo the cofactor of a prime power

Let `p` be a prime and `r` a number prime to `p`. When `r` divides the size of a nonempty spectral
set `A` of `ℤ/p^k r`, the classes of `A` modulo `r` have the same size, a power of `p`, and the
same divisors `Φ_{p^i}` in their masks (`TilingCanons.cyclotomic_dvd_class`).
`SpectralCofactorClasses.lean` deduces that `A` tiles.

**Source.** G. Kiss, R. D. Malikiosis, G. Somlai, M. Vizer, *On the discrete Fuglede and Pompeiu
problems*, Analysis & PDE 13 (2020), arXiv:1807.02844v3,
Lemma 6.1 pp. 17-18, there for `p ^ n * q ^ 2`. The argument is theirs; it is written here for
`p ^ k * r` with `r` prime to `p`.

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
   (`cyclotomic_mul_dvd_of_class`).
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

/-- `X ^ s = 1` reduces the exponents modulo `s`. -/
theorem X_pow_sub_one_dvd_X_pow_sub_X_pow_mod {R : Type*} [CommRing R] (s m : ℕ) :
    (X : R[X]) ^ s - 1 ∣ X ^ m - X ^ (m % s) := by
  have h : (X : R[X]) ^ m - X ^ (m % s) = X ^ (m % s) * ((X ^ s) ^ (m / s) - 1 ^ (m / s)) := by
    rw [one_pow, mul_sub_one, ← pow_mul, ← pow_add, Nat.mod_add_div]
  exact h ▸ (sub_dvd_pow_sub_pow _ _ _).mul_left _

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

/-- The sum of `|A(ξ)|²` over a set of frequencies, by the pairs of `A`. -/
theorem sum_normSq_eq (A s : Finset (ZMod n)) :
    ((∑ ξ ∈ s, Complex.normSq (∑ a ∈ A, stdAddChar (-(a * ξ))) : ℝ) : ℂ) =
      ∑ x ∈ A ×ˢ A, ∑ ξ ∈ s, stdAddChar (ξ * (x.1 - x.2)) := by
  rw [Finset.sum_comm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [← Complex.mul_conj, map_sum, mul_comm, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← AddChar.map_neg_eq_conj, neg_neg, ← AddChar.map_add_eq_mul]
  ring_nf

/-- The points of `A`, by their classes modulo a divisor of `n`. -/
theorem card_eq_sum_class {s : ℕ} (hs : s ∣ n) (A : Finset (ZMod n)) :
    A.card = ∑ y ∈ Finset.range s, (A.filter fun a => a.val % s = y).card :=
  Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_coe.2 (Finset.mem_range.2
    (Nat.mod_lt _ (Nat.pos_of_dvd_of_pos hs (NeZero.pos n))))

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

/-- The greatest common divisor `g` of a difference of the standard set of `S`: at each prime, `g` has
its full exponent in `n`, or the next power is in `S`. -/
theorem mem_of_mem_divSet_standard {S : Finset ℕ} {g : ℕ}
    (hg : g ∈ divSet (spectrumStandardSet n S)) : g ∣ n ∧ ∀ p ∈ n.primeFactors, ∀ v, p ^ v ∣ g →
      ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ n → p ^ (v + 1) ∈ S := by
  obtain ⟨hgn, hall⟩ := mem_divSet_spectrumStandardSet_iff.1 hg
  refine ⟨hgn, fun p hp v h1 h2 h3 => ?_⟩
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [hpp.pow_dvd_iff_le_factorization (ne_zero_of_dvd_ne_zero (NeZero.ne n) hgn)] at h1 h2
  rw [hpp.pow_dvd_iff_le_factorization (NeZero.ne n)] at h3
  obtain rfl : v = g.factorization p := by lia
  exact (hall p hp).resolve_left (by lia)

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

/-- (T1), from enough prime powers `s` with `Φ_s` in the mask. -/
theorem satisfiesT1_of_card_dvd [NeZero n] {A : Finset (ZMod n)} {T : Finset ℕ}
    (hT : T ⊆ primePowCyclotomicDivisors A) (h : A.card ∣ ∏ s ∈ T, s.minFac) : SatisfiesT1 A :=
  satisfiesT1_iff_nat.2 (Nat.dvd_antisymm
    (h.trans (Finset.prod_dvd_prod_of_subset _ _ _ hT)) (prod_minFac_dvd_card A))

/-- (T2) on `ℤ/p^k r`, `r` prime to `p`: a product of coprime prime powers has at most one factor
that is a power of `p`, and the others divide `r`. -/
theorem satisfiesT2_of_levels {k r : ℕ} [NeZero (p ^ k * r)] (hp : p.Prime) (hpr : p.Coprime r)
    {A : Finset (ZMod (p ^ k * r))}
    (h : ∀ S ⊆ primePowCyclotomicDivisors A, (S : Set ℕ).Pairwise Nat.Coprime →
      (∀ s ∈ S, s ∣ r) → (S.Nonempty → cyclotomic (∏ s ∈ S, s) ℤ ∣ setMaskPoly A) ∧
        ∀ i ∈ levels p k A, cyclotomic (p ^ i * ∏ s ∈ S, s) ℤ ∣ setMaskPoly A) :
    SatisfiesT2 A := by
  classical
  refine satisfiesT2_iff.2 fun S hS hScop hne => ?_
  have hsplit : ∀ s ∈ S, (∃ i ∈ levels p k A, s = p ^ i) ∨ s ∣ r := fun s hs => by
    obtain ⟨hsn, hspp, hdvd⟩ := mem_primePowCyclotomicDivisors_iff.1 (hS hs)
    refine ((hpr.pow_left k).isPrimePow_dvd_mul hspp).1 hsn |>.imp_left fun hs => ?_
    obtain ⟨i, hik, rfl⟩ := (Nat.dvd_prime_pow hp).1 hs
    exact ⟨i, mem_levels.2 ⟨⟨Nat.pos_of_ne_zero fun h0 => hspp.ne_one (by simp [h0]), hik⟩, hdvd⟩,
      rfl⟩
  by_cases hP : ∃ i ∈ levels p k A, p ^ i ∈ S
  · obtain ⟨i, hi, hiS⟩ := hP
    rw [← Finset.mul_prod_erase S _ hiS]
    refine (h _ ((Finset.erase_subset _ _).trans hS)
      (hScop.mono (Finset.coe_subset.2 (Finset.erase_subset _ _))) fun s hs => ?_).2 i hi
    obtain ⟨hsne, hsS⟩ := Finset.mem_erase.1 hs
    refine (hsplit s hsS).resolve_left ?_
    rintro ⟨j, hj, rfl⟩
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt
      (dvd_pow_self p (Nat.one_le_iff_ne_zero.1 (mem_levels.1 hj).1.1))
      (dvd_pow_self p (Nat.one_le_iff_ne_zero.1 (mem_levels.1 hi).1.1)) (hScop hsS hiS hsne)
  · exact (h S hS hScop fun s hs => (hsplit s hs).resolve_left fun ⟨i, hi, hsi⟩ =>
      hP ⟨i, hi, hsi ▸ hs⟩).1 hne

end Levels

section Coprime

variable {p k r : ℕ} [NeZero (p ^ k * r)]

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
  rw [h.card_eq, card_eq_sum_class (dvd_mul_left r (p ^ k)) B]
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
    rw [← card_eq_sum_class (dvd_mul_left r (p ^ k)) A, hcard]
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

/-- If `p ^ (v + 1)` does not divide the size of a spectral set, it has at most `p ^ v` elements for
each class modulo the cofactor of `p`. -/
theorem card_le_of_not_pow_dvd {N p k r v : ℕ} [NeZero N] (hN : N = p ^ k * r) (hp : p.Prime)
    (hr : 0 < r) (hpr : p.Coprime r) {A B : Finset (ZMod N)} (h : ZMod.IsSpectralPair A B)
    (hk : ¬ p ^ (v + 1) ∣ A.card) : B.card ≤ p ^ v * r := by
  subst hN
  have h0 : (levels p k A).card ≤ v := by
    by_contra h0
    exact hk ((pow_dvd_pow p (by lia)).trans (pow_card_levels_dvd hp (dvd_mul_right _ _) A))
  rw [card_eq_sum_class (dvd_mul_left _ _) B]
  refine (Finset.sum_le_sum fun y _ => (card_class_le hp hr hpr h y).trans
    (Nat.pow_le_pow_right hp.pos h0)).trans ?_
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

/-- A spectral set whose size is prime to `p` has at most as many elements as the cofactor. -/
theorem card_le_of_not_dvd {N p k r : ℕ} [NeZero N] (hN : N = p ^ k * r) (hp : p.Prime)
    (hr : 0 < r) (hpr : p.Coprime r) {A B : Finset (ZMod N)} (h : ZMod.IsSpectralPair A B)
    (hk : ¬ p ∣ A.card) : B.card ≤ r := by
  simpa using card_le_of_not_pow_dvd (v := 0) hN hp hr hpr h (by simpa using hk)

end TilingCanons
