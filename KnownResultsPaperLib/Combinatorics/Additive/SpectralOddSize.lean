module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralReduction
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.FieldTheory.Separable

/-!
# Spectral rhythms of `p ^ n * q` onsets on `2 ^ e * p ^ (n + 1) * q` pulses tile

Let `p < q` be odd primes. On a pulse cycle of `2 ^ e * (p ^ (n + 1) * q)` pulses, a spectral rhythm
of `p ^ n * q` onsets tiles (`TilingCanons.exists_isTiling_of_card_eq_pow_mul`): so 15 onsets on 90
and 180 pulses, 21 on 126 and 252, 45 on 270 and 540.

**The proof.** Let `m` be the odd part of the length, `A` the rhythm and `B` a spectrum. The size is
odd, so the points of `A`, and those of `B`, are different modulo `m`
(`eq_of_mod_eq_of_not_dvd_card`).

1. *One order is missing* (`exists_order_not_mem_of_odd`). Suppose that for every `d > 1` dividing
   `m` some difference of `A` has order `d` in `ℤ/m`. Then some `Φ_{2^i d}` divides the mask of
   `B`. Modulo 2 it is a power of `Φ_d`, and `X ^ m - 1` is square-free modulo 2, so
   `1 + X + ⋯ + X ^ (m - 1)` divides the mask of `B` modulo 2 and `X ^ m - 1`: `B` meets every class
   modulo `m`, and has `m` points.
2. *If an order `p ^ i` with `i ≥ 1` is missing*, the `p` multiples of `m / p ^ i` complete `A` in
   `ℤ/m`.
3. *Otherwise the missing order is a multiple of `q`*, say `p ^ (n + 1 - i) q`: two points of `A`
   in one class modulo `p ^ i` and in two classes modulo `p ^ (i + 1)` agree modulo `q`. A class
   modulo `p ^ i` that meets two classes modulo `p ^ (i + 1)` then holds at most `p ^ (n + 1 - i)`
   points, and the other ones at most `p ^ (n - i) q`, which is more. The size `p ^ n q` leaves
   only the second kind, and the order `p ^ (n + 1 - i)` is missing.

**Sources.** For `e = 1` the length is `p ^ (n + 1) q r` with `r = 2`, a case of T. Zhang, *A group
ring approach to Fuglede's conjecture in cyclic groups*, Combinatorica 44 (2024) 393-416,
Theorem 1.2, p. 2 of arXiv:2210.15174v2. The reduction of masks modulo 2 is also used by A. Uyar,
*Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*, preprint,
doi:10.5281/zenodo.25109611, §5.2 p. 9. No source is known to us for this argument.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

section Residues

variable {p k r : ℕ} [NeZero (p ^ k * r)]

/-- If `p` does not divide the size of a spectral set of `ℤ/p^k r`, its points are different modulo
`r`. -/
theorem eq_of_mod_eq_of_not_dvd_card (hp : p.Prime) (hr : 0 < r) {A B : Finset (ZMod (p ^ k * r))}
    (h : ZMod.IsSpectralPair A B) (hpA : ¬ p ∣ A.card) {a a' : ZMod (p ^ k * r)} (ha : a ∈ A)
    (ha' : a' ∈ A) (haa : a.val % r = a'.val % r) : a = a' := by
  by_contra hne
  obtain ⟨v, hvk, -, hquot⟩ := exists_gcd_eq_of_dvd hp hr (sub_ne_zero.2 hne)
    ((dvd_val_sub_iff (dvd_mul_left r (p ^ k)) a a').2 haa)
  have hlev : k - v ∈ levels p k B := mem_levels.2 ⟨⟨by lia, Nat.sub_le _ _⟩, hquot ▸
      cyclotomic_dvd_of_isSpectralPair h.symm ha ha' hne⟩
  refine hpA (h.card_eq ▸ Dvd.dvd.trans ?_ (pow_card_levels_dvd hp (dvd_mul_right _ r) B))
  exact dvd_pow_self p (Finset.card_ne_zero_of_mem hlev)

end Residues

section Odd

variable {e m : ℕ} [NeZero (2 ^ e * m)]

/-- **Odd sizes.** On `ℤ/2^e m`, with `m` odd, let a spectral set have an odd number of points,
other than `m`. Then some order `m / g > 1` is not the order in `ℤ/m` of a difference of the set. -/
theorem exists_order_not_mem_of_odd (hm : Odd m) {A B : Finset (ZMod (2 ^ e * m))}
    (h : ZMod.IsSpectralPair A B) (hodd : Odd A.card) (hne : A.card ≠ m) :
    ∃ g, g ∣ m ∧ g ≠ m ∧ ∀ a ∈ A, ∀ a' ∈ A, Nat.gcd (a - a').val m ≠ g := by
  classical
  by_contra hcon
  push Not at hcon
  have hm0 : 0 < m := hm.pos
  have h2m : Nat.Coprime 2 m := Nat.coprime_two_left.2 hm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- every `Φ_d`, `d ∣ m`, `d > 1`, divides the mask of `B` modulo 2
  have hdvd : ∀ d ∈ m.divisors.erase 1,
      cyclotomic d (ZMod 2) ∣ (setMaskPoly B).map (Int.castRingHom (ZMod 2)) := by
    intro d hd
    obtain ⟨hd1, hdm⟩ := Finset.mem_erase.1 hd
    replace hdm := Nat.dvd_of_mem_divisors hdm
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm hm0
    obtain ⟨a, ha, a', ha', hg⟩ := hcon (m / d) (Nat.div_dvd_of_dvd hdm) (fun e1 => hd1 (by
      have := Nat.div_mul_cancel hdm
      rw [e1] at this
      exact Nat.eq_of_mul_eq_mul_left hm0 (this.trans (mul_one m).symm)))
    have hgN : Nat.gcd (a - a').val (2 ^ e * m) = Nat.gcd (a - a').val (2 ^ e) * (m / d) := by
      rw [(h2m.pow_left e).gcd_mul, hg]
    obtain ⟨i, hi, hi'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_right (a - a').val (2 ^
        e))
    have hq : 2 ^ e * m / Nat.gcd (a - a').val (2 ^ e * m) = 2 ^ (e - i) * d := by
      rw [hgN, hi']
      refine Nat.div_eq_of_eq_mul_left (Nat.mul_pos (by positivity) (Nat.div_pos
        (Nat.le_of_dvd hm0 hdm) hd0)) ?_
      calc 2 ^ e * m = 2 ^ (e - i + i) * (d * (m / d)) := by
            rw [Nat.sub_add_cancel hi, Nat.mul_div_cancel' hdm]
        _ = _ := by rw [pow_add]; ring
    have haa : a ≠ a' := by
      rintro rfl
      rw [sub_self, ZMod.val_zero, Nat.gcd_zero_left] at hg
      have := Nat.div_mul_cancel hdm
      rw [← hg] at this
      exact hd1 (Nat.eq_of_mul_eq_mul_left hm0 (this.trans (mul_one m).symm))
    have h1 := cyclotomic_dvd_of_isSpectralPair h.symm ha ha' haa
    rw [hq] at h1
    have h2 := Polynomial.map_dvd (Int.castRingHom (ZMod 2)) h1
    rw [map_cyclotomic] at h2
    refine Dvd.dvd.trans ?_ h2
    have h2d : ¬ 2 ∣ d := fun h3 => by
      have := hm.not_two_dvd_nat
      exact this (h3.trans hdm)
    rcases Nat.eq_zero_or_pos (e - i) with h0 | h0
    · rw [h0, pow_zero, one_mul]
    · rw [cyclotomic_mul_prime_pow_eq (ZMod 2) h2d h0]
      refine dvd_pow_self _ (Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_right (by norm_num) (by lia)))
  -- hence `1 + X + ⋯ + X ^ (m - 1)` divides it
  have hsq : Squarefree (X ^ m - 1 : (ZMod 2)[X]) := by
    refine (X_pow_sub_one_separable_iff.2 ?_).squarefree
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hm.not_two_dvd_nat
  have hgeom : (∑ i ∈ Finset.range m, X ^ i : (ZMod 2)[X]) ∣
      (setMaskPoly B).map (Int.castRingHom (ZMod 2)) := by
    rw [← prod_cyclotomic_eq_geom_sum hm0]
    refine Finset.prod_dvd_of_isRelPrime ?_ hdvd
    intro d hd d' hd' hdd
    rw [← prod_cyclotomic_eq_X_pow_sub_one hm0] at hsq
    have hdm := Finset.mem_of_mem_erase hd
    have hdm' := Finset.mem_erase.2 ⟨hdd.symm, Finset.mem_of_mem_erase hd'⟩
    rw [← Finset.mul_prod_erase _ _ hdm, ← Finset.mul_prod_erase _ _ hdm', ← mul_assoc] at hsq
    exact (squarefree_mul_iff.1 (hsq.squarefree_of_dvd (dvd_mul_right _ _))).1
  -- the points of `B` are different modulo `m`
  have hinj : Set.InjOn (fun b : ZMod (2 ^ e * m) => b.val % m) B := fun b hb b' hb' hbb =>
    eq_of_mod_eq_of_not_dvd_card Nat.prime_two hm0 h.symm
      (fun h2 => by rw [← h.card_eq] at h2; exact hodd.not_two_dvd_nat h2) hb hb' hbb
  set P : (ZMod 2)[X] := ∑ b ∈ B, X ^ (b.val % m) with hP
  have hPd : (∑ i ∈ Finset.range m, X ^ i : (ZMod 2)[X]) ∣ P := by
    have h1 : (∑ i ∈ Finset.range m, X ^ i : (ZMod 2)[X]) ∣
        (setMaskPoly B).map (Int.castRingHom (ZMod 2)) - P := by
      rw [setMaskPoly_def, Polynomial.map_sum, hP, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun b _ => ?_
      rw [Polynomial.map_pow, map_X]
      have h2 : (X : (ZMod 2)[X]) ^ m - 1 ∣ X ^ b.val - X ^ (b.val % m) := by
        conv_rhs => rw [← Nat.mod_add_div b.val m, Nat.add_mul_mod_self_left, Nat.mod_mod, pow_add,
          pow_mul]
        have h3 : (X : (ZMod 2)[X]) ^ m - 1 ∣ (X ^ m) ^ (b.val / m) - 1 := by
          simpa using sub_dvd_pow_sub_pow (X ^ m : (ZMod 2)[X]) 1 (b.val / m)
        rw [show (X : (ZMod 2)[X]) ^ (b.val % m) * (X ^ m) ^ (b.val / m) - X ^ (b.val % m) =
          X ^ (b.val % m) * ((X ^ m) ^ (b.val / m) - 1) by ring]
        exact h3.mul_left _
      refine Dvd.dvd.trans ⟨X - 1, ?_⟩ h2
      rw [geom_sum_mul]
    exact (dvd_sub_right hgeom).1 h1
  have hcoeff : ∀ i, P.coeff i = if i ∈ B.image (fun b => b.val % m) then 1 else 0 := by
    intro i
    rw [hP, ← Finset.sum_image (f := fun i => (X : (ZMod 2)[X]) ^ i) hinj, finsetSum_coeff]
    simp only [coeff_X_pow]
    rw [Finset.sum_ite_eq]
  -- so all the remainders modulo `m` occur
  obtain ⟨c, hc⟩ := hPd
  have hmon : (∑ i ∈ Finset.range m, X ^ i : (ZMod 2)[X]).Monic := monic_geom_sum_X hm0.ne'
  have hgc : ∀ i < m, (∑ i ∈ Finset.range m, X ^ i : (ZMod 2)[X]).coeff i = 1 := by
    intro i hi
    rw [finsetSum_coeff]
    simp only [coeff_X_pow]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hi)]
  have hB0 : B.Nonempty := Finset.card_pos.1 (h.card_eq ▸ hodd.pos)
  obtain ⟨b₀, hb₀⟩ := hB0
  have hP0 : P.coeff (b₀.val % m) = 1 := by
    rw [hcoeff, ite_eq_left (Finset.mem_image_of_mem _ hb₀)]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [hc, mul_zero, coeff_zero] at hP0
    exact zero_ne_one hP0
  have hdegP : P.natDegree ≤ m - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
    rw [hcoeff, ite_eq_right]
    intro hmem
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hmem
    have := Nat.mod_lt b.val hm0
    lia
  have hdegG : m - 1 ≤ (∑ i ∈ Finset.range m, X ^ i : (ZMod 2)[X]).natDegree :=
    le_natDegree_of_ne_zero (by rw [hgc _ (by lia)]; exact one_ne_zero)
  have hcdeg : c.natDegree = 0 := by
    have := hmon.natDegree_mul' hc0
    rw [← hc] at this
    lia
  have hall : Finset.range m ⊆ B.image (fun b => b.val % m) := by
    intro i hi
    by_contra hmem
    have h1 := hcoeff i
    rw [ite_eq_right hmem, hc, eq_C_of_natDegree_eq_zero hcdeg, coeff_mul_C,
      hgc i (Finset.mem_range.1 hi), one_mul] at h1
    exact hc0 (by rw [eq_C_of_natDegree_eq_zero hcdeg, h1, C_0])
  have hle := Finset.card_le_card hall
  rw [Finset.card_range, Finset.card_image_of_injOn hinj] at hle
  have hge : B.card ≤ m := by
    rw [← Finset.card_image_of_injOn hinj]
    refine (Finset.card_le_card (t := Finset.range m) fun i hi => ?_).trans (Finset.card_range m).le
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 (Nat.mod_lt _ hm0)
  exact hne (h.card_eq.trans (le_antisymm hge hle))

end Odd

section PowMul

variable {e p n q : ℕ} [NeZero (2 ^ e * (p ^ (n + 1) * q))]

/-- **A missing order.** On `2 ^ e * (p ^ (n + 1) * q)` pulses, let `A` have `p ^ n * q` points, all
different modulo the odd part, and no two of them with greatest common divisor `p ^ j * q`, for one
`j ≤ n`. Then `A` tiles. -/
theorem exists_isTiling_of_gcd_ne (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {A : Finset (ZMod (2 ^ e * (p ^ (n + 1) * q)))} (hA : A.Nonempty)
    (hcard : A.card = p ^ n * q)
    (hinj : ∀ a ∈ A, ∀ a' ∈ A, a.val % (p ^ (n + 1) * q) = a'.val % (p ^ (n + 1) * q) → a = a')
    {j : ℕ} (hj : j ≤ n)
    (hno : ∀ a ∈ A, ∀ a' ∈ A, Nat.gcd (a - a').val (p ^ (n + 1) * q) ≠ p ^ j * q) :
    ∃ C, IsTiling A C := by
  classical
  have hm0 : 0 < p ^ (n + 1) * q := Nat.mul_pos (pow_pos hp.pos _) hq.pos
  have : NeZero (p ^ (n + 1) * q) := ⟨hm0.ne'⟩
  have hNm : p ^ (n + 1) * q ∣ 2 ^ e * (p ^ (n + 1) * q) := dvd_mul_left _ _
  have hj2 : j + 1 ≤ n + 1 := by lia
  have hqp : ¬ p ∣ q := fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 hd)
  have hSsub : ({p ^ (j + 1)} : Finset ℕ) ⊆ (p ^ (n + 1) * q).divisors.filter IsPrimePow := by
    rw [Finset.singleton_subset_iff]
    exact Finset.mem_filter.2 ⟨Nat.mem_divisors.2
      ⟨(pow_dvd_pow p hj2).trans (dvd_mul_right _ _), hm0.ne'⟩, hp.isPrimePow.pow (by lia)⟩
  set C := spectrumStandardSet (p ^ (n + 1) * q) {p ^ (j + 1)} with hC
  have hCc : C.card = p := by
    rw [hC, card_spectrumStandardSet hSsub, Finset.prod_singleton, hp.pow_minFac (by lia)]
  set π := ZMod.castHom hNm (ZMod (p ^ (n + 1) * q)) with hπ
  have hπval : ∀ x : ZMod (2 ^ e * (p ^ (n + 1) * q)), (π x).val = x.val % (p ^ (n + 1) * q) :=
    fun x => by rw [hπ, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  have hπinj : Set.InjOn π A := fun a ha a' ha' haa => hinj a ha a' ha' (by
    rw [← hπval, ← hπval, haa])
  refine ⟨_, isTiling_of_image_castHom hNm hπinj (T := C)
    (isTiling_iff_card_mul_and_divSet_inter.2 ⟨?_, ?_⟩)⟩
  · rw [Finset.card_image_of_injOn hπinj, hcard, hCc]; ring
  have hself : ∀ X : Finset (ZMod (p ^ (n + 1) * q)), X.Nonempty →
      p ^ (n + 1) * q ∈ divSet X := by
    rintro X ⟨x, hx⟩
    exact mem_divSet_iff.2 ⟨x, hx, x, hx, by rw [sub_self, ZMod.val_zero, Nat.gcd_zero_left]⟩
  refine Finset.Subset.antisymm (fun d hd => ?_) (Finset.singleton_subset_iff.2
    (Finset.mem_inter.2 ⟨hself _ (hA.image _),
      hself _ (Finset.card_pos.1 (by rw [hCc]; exact hp.pos))⟩))
  rw [Finset.mem_singleton]
  obtain ⟨hdA, hdC⟩ := Finset.mem_inter.1 hd
  obtain ⟨hdm, hall⟩ := mem_divSet_spectrumStandardSet_iff.1 hdC
  have hfac : ∀ i, (p ^ i * q).factorization p = i ∧ (p ^ i * q).factorization q = 1 := by
    intro i
    have hpq' : ¬ q ∣ p := fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 hd).symm
    refine ⟨?_, ?_⟩
    · rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero, add_apply,
        hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hqp,
        add_zero]
    · rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero, add_apply,
        hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd
          (fun hd => hpq' (hq.dvd_of_dvd_pow hd))]
  have hqd : q ∣ d := by
    have hqm : q ∈ (p ^ (n + 1) * q).primeFactors :=
      Nat.mem_primeFactors.2 ⟨hq, dvd_mul_left _ _, hm0.ne'⟩
    rcases hall q hqm with h1 | h1
    · rw [(hfac (n + 1)).2] at h1
      exact Nat.dvd_of_factorization_pos (by rw [h1]; exact one_ne_zero)
    · rw [Finset.mem_singleton] at h1
      exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).1
        (hq.dvd_of_dvd_pow (h1 ▸ dvd_pow_self q (Nat.succ_ne_zero _)))) hpq.symm
  obtain ⟨c, rfl⟩ := hqd
  rw [mul_comm q c] at hdm hall hdA ⊢
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).1 (Nat.dvd_of_mul_dvd_mul_right hq.pos hdm)
  have hpm : p ∈ (p ^ (n + 1) * q).primeFactors := Nat.mem_primeFactors.2
    ⟨hp, (dvd_pow_self p n.succ_ne_zero).trans (dvd_mul_right _ _), hm0.ne'⟩
  have h1 := hall p hpm
  rw [(hfac i).1, (hfac (n + 1)).1, Finset.mem_singleton] at h1
  rcases h1 with h1 | h1
  · rw [h1]
  · have hij : i = j := by have := Nat.pow_right_injective hp.two_le h1; lia
    subst hij
    exfalso
    obtain ⟨x, hx, x', hx', hxx⟩ := mem_divSet_iff.1 hdA
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hx'
    refine hno a ha a' ha' ?_
    rw [← hxx, ← map_sub, hπval, Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]

/-- **The size `p ^ n * q`.** On `2 ^ e * (p ^ (n + 1) * q)` pulses, with `p < q` odd primes, a
spectral rhythm of `p ^ n * q` onsets tiles. -/
theorem exists_isTiling_of_card_eq_pow_mul (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hpq : p < q) {A B : Finset (ZMod (2 ^ e * (p ^ (n + 1) * q)))} (h : ZMod.IsSpectralPair A B)
    (hcard : A.card = p ^ n * q) : ∃ C, IsTiling A C := by
  classical
  have hm0 : 0 < p ^ (n + 1) * q := Nat.mul_pos (pow_pos hp.pos _) hq.pos
  have hpodd := hp.odd_of_ne_two hp2
  have hqodd := hq.odd_of_ne_two (by have := hp.two_le; lia)
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq.ne
  have hodd : Odd A.card := hcard ▸ hpodd.pow.mul hqodd
  have hA : A.Nonempty := Finset.card_pos.1 hodd.pos
  have hinj : ∀ a ∈ A, ∀ a' ∈ A, a.val % (p ^ (n + 1) * q) = a'.val % (p ^ (n + 1) * q) → a = a' :=
    fun a ha a' ha' haa => eq_of_mod_eq_of_not_dvd_card Nat.prime_two hm0 h
      hodd.not_two_dvd_nat ha ha' haa
  have hpn : 0 < p ^ n := pow_pos hp.pos n
  obtain ⟨g, hgm, hgne, hg⟩ := exists_order_not_mem_of_odd (hpodd.pow.mul hqodd) h hodd (by
    rw [hcard]
    intro h1
    have h2 := Nat.eq_of_mul_eq_mul_right hq.pos h1
    have := hp.two_le
    rw [pow_succ] at h2
    nlinarith)
  have hNm : p ^ (n + 1) * q ∣ 2 ^ e * (p ^ (n + 1) * q) := dvd_mul_left _ _
  have hmod : ∀ d, d ∣ p ^ (n + 1) * q → ∀ a a' : ZMod (2 ^ e * (p ^ (n + 1) * q)),
      d ∣ (a - a').val ↔ a.val % d = a'.val % d :=
    fun d hd a a' => dvd_val_sub_iff (hd.trans hNm) a a'
  have hpm : ∀ i ≤ n + 1, p ^ i ∣ p ^ (n + 1) * q := fun i hi =>
    (pow_dvd_pow p hi).trans (dvd_mul_right _ _)
  have hcopn : Nat.Coprime (p ^ (n + 1)) q := hcop.pow_left _
  have heq : ∀ a ∈ A, ∀ a' ∈ A, a.val % p ^ (n + 1) = a'.val % p ^ (n + 1) →
      a.val % q = a'.val % q → a = a' := fun a ha a' ha' h1 h2 =>
    hinj a ha a' ha' ((Nat.modEq_and_modEq_iff_modEq_mul hcopn).1 ⟨h1, h2⟩)
  have hgcdq : ∀ x, ¬ q ∣ x →
      Nat.gcd x (p ^ (n + 1) * q) = Nat.gcd x (p ^ (n + 1)) := fun x hx => by
    rw [hcopn.gcd_mul, ((Nat.Prime.coprime_iff_not_dvd hq).2 hx).symm.gcd_eq_one, mul_one]
  -- the points of a class modulo `p ^ i` are told apart by the higher digits and by `q`
  have hdig : ∀ i ≤ n + 1, ∀ a ∈ A, ∀ a' ∈ A, a.val % p ^ i = a'.val % p ^ i →
      a.val % p ^ (n + 1) / p ^ i = a'.val % p ^ (n + 1) / p ^ i → a.val % q = a'.val % q →
      a = a' := by
    intro i hi a ha a' ha' h1 h2 h3
    refine heq a ha a' ha' ?_ h3
    rw [← Nat.div_add_mod (a.val % p ^ (n + 1)) (p ^ i),
      ← Nat.div_add_mod (a'.val % p ^ (n + 1)) (p ^ i), h2,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow p hi), Nat.mod_mod_of_dvd _ (pow_dvd_pow p hi), h1]
  have hdlt : ∀ i ≤ n + 1, ∀ x : ℕ, x % p ^ (n + 1) / p ^ i < p ^ (n + 1 - i) := by
    intro i hi x
    refine Nat.div_lt_of_lt_mul ?_
    rw [← pow_add, Nat.add_sub_cancel' hi]
    exact Nat.mod_lt _ (pow_pos hp.pos _)
  obtain ⟨x, y, hx, hy, rfl⟩ := (Nat.dvd_mul).1 hgm
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).1 hx
  rcases (Nat.dvd_prime hq).1 hy with rfl | rfl
  swap
  · have hin : i ≠ n + 1 := fun h1 => hgne (by rw [h1])
    exact exists_isTiling_of_gcd_ne hp hq hpq.ne hA hcard hinj (by lia : i ≤ n) hg
  rw [mul_one] at hg
  -- points in one class modulo `p ^ i` and not modulo `p ^ (i + 1)` agree modulo `q`
  have hstep : ∀ c ∈ A, ∀ d ∈ A, c.val % p ^ i = d.val % p ^ i →
      (i = n + 1 ∨ c.val % p ^ (i + 1) ≠ d.val % p ^ (i + 1)) → c.val % q = d.val % q := by
    intro c hc d hd h1 h2
    by_contra h3
    refine hg c hc d hd ?_
    rw [hgcdq _ (fun h4 => h3 ((hmod q (dvd_mul_left _ _) c d).1 h4))]
    obtain ⟨u, hu, hu'⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right (c - d).val (p ^ (n + 1)))
    have h4 : p ^ i ∣ p ^ u := hu' ▸ Nat.dvd_gcd ((hmod _ (hpm i hi) c d).2 h1) (pow_dvd_pow p hi)
    have h5 : i ≤ u := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h4
    rw [hu']
    rcases h2 with h2 | h2
    · rw [show u = i by lia]
    · by_contra h6
      have h7 : i + 1 ≤ u := by
        rcases h5.lt_or_eq with h8 | h8
        · exact h8
        · exact absurd (by rw [h8]) h6
      exact h2 ((hmod _ (hpm _ (h7.trans hu)) c d).1
        ((pow_dvd_pow p h7).trans (hu' ▸ Nat.gcd_dvd_left _ _)))
  rcases hi.eq_or_lt with rfl | hin
  · -- the order `q` is missing: too few points
    exfalso
    have h1 := Finset.card_le_card_of_injOn (s := A) (t := Finset.range (p ^ (n + 1)))
      (fun a => a.val % p ^ (n + 1)) (fun a _ => Finset.mem_coe.2 (Finset.mem_range.2
        (Nat.mod_lt _ (pow_pos hp.pos _))))
      (fun a ha a' ha' haa => heq a ha a' ha' haa (hstep a ha a' ha' haa (Or.inl rfl)))
    rw [Finset.card_range, hcard, pow_succ] at h1
    exact absurd (Nat.le_of_mul_le_mul_left h1 hpn) (not_le.2 hpq)
  replace hin : i ≤ n := by lia
  refine exists_isTiling_of_gcd_ne hp hq hpq.ne hA hcard hinj hin fun a ha a' ha' haa => ?_
  have hpow : p ^ (n + 1 - i) < p ^ (n - i) * q := by
    rw [show n + 1 - i = n - i + 1 by lia, pow_succ]
    exact Nat.mul_lt_mul_of_pos_left hpq (pow_pos hp.pos _)
  -- a class that meets two classes modulo `p ^ (i + 1)` is small
  have hsmall : ∀ r, ∀ c ∈ A, ∀ d ∈ A, c.val % p ^ i = r → d.val % p ^ i = r →
      c.val % p ^ (i + 1) ≠ d.val % p ^ (i + 1) →
      (A.filter fun x => x.val % p ^ i = r).card ≤ p ^ (n + 1 - i) := by
    intro r c hc d hd hcr hdr hcd
    have hsame : ∀ x ∈ A, x.val % p ^ i = r → x.val % q = c.val % q := by
      intro x hx hxr
      by_cases h1 : x.val % p ^ (i + 1) = c.val % p ^ (i + 1)
      · rw [hstep x hx d hd (hxr.trans hdr.symm) (Or.inr (h1 ▸ hcd)),
          hstep c hc d hd (hcr.trans hdr.symm) (Or.inr hcd)]
      · exact hstep x hx c hc (hxr.trans hcr.symm) (Or.inr h1)
    have h1 := Finset.card_le_card_of_injOn (s := A.filter fun x => x.val % p ^ i = r)
      (t := Finset.range (p ^ (n + 1 - i))) (fun x => x.val % p ^ (n + 1) / p ^ i)
      (fun x _ => Finset.mem_coe.2 (Finset.mem_range.2 (hdlt i hi _))) ?_
    · rwa [Finset.card_range] at h1
    intro x hx x' hx' hxx
    obtain ⟨hx, hxr⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    obtain ⟨hx', hxr'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx')
    exact hdig i hi x hx x' hx' (hxr.trans hxr'.symm) hxx
      ((hsame x hx hxr).trans (hsame x' hx' hxr').symm)
  have hle : ∀ r, (A.filter fun x => x.val % p ^ i = r).card ≤ p ^ (n - i) * q := by
    intro r
    by_cases h1 : ∃ c ∈ A, ∃ d ∈ A, c.val % p ^ i = r ∧ d.val % p ^ i = r ∧
        c.val % p ^ (i + 1) ≠ d.val % p ^ (i + 1)
    · obtain ⟨c, hc, d, hd, hcr, hdr, hcd⟩ := h1
      exact (hsmall r c hc d hd hcr hdr hcd).trans hpow.le
    · push Not at h1
      have h2 := Finset.card_le_card_of_injOn (s := A.filter fun x => x.val % p ^ i = r)
        (t := Finset.range (p ^ (n - i)) ×ˢ Finset.range q)
        (fun x => (x.val % p ^ (n + 1) / p ^ (i + 1), x.val % q))
        (fun x _ => Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_range.2 (by
          have := hdlt (i + 1) (by lia) x.val
          rwa [show n + 1 - (i + 1) = n - i by lia] at this),
          Finset.mem_range.2 (Nat.mod_lt _ hq.pos)⟩)) ?_
      · rwa [Finset.card_product, Finset.card_range, Finset.card_range] at h2
      intro x hx x' hx' hxx
      obtain ⟨hx, hxr⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      obtain ⟨hx', hxr'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx')
      obtain ⟨h3, h4⟩ := Prod.mk.inj hxx
      exact hdig (i + 1) (by lia) x hx x' hx' (h1 x hx x' hx' hxr hxr') h3 h4
  -- `a` and `a'` are in one class modulo `p ^ i` and in two modulo `p ^ (i + 1)`
  have hpa : a.val % p ^ i = a'.val % p ^ i := (hmod _ (hpm i hi) a a').1
    ((Dvd.intro _ rfl).trans (haa ▸ Nat.gcd_dvd_left _ _))
  have hpa2 : a.val % p ^ (i + 1) ≠ a'.val % p ^ (i + 1) := by
    intro h1
    have h2 : p ^ (i + 1) ∣ p ^ i * q := haa ▸ Nat.dvd_gcd
      ((hmod _ (hpm _ (by lia)) a a').2 h1) (hpm _ (by lia))
    rw [pow_succ] at h2
    exact hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).1
      (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos i) h2))
  have hsum : A.card = ∑ r ∈ Finset.range (p ^ i), (A.filter fun x => x.val % p ^ i = r).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ =>
      Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ (pow_pos hp.pos _)))
  have hlt : A.card < ∑ r ∈ Finset.range (p ^ i), p ^ (n - i) * q := by
    rw [hsum]
    exact Finset.sum_lt_sum (fun r _ => hle r) ⟨a.val % p ^ i, Finset.mem_range.2
      (Nat.mod_lt _ (pow_pos hp.pos _)), (hsmall _ a ha a' ha' rfl hpa.symm hpa2).trans_lt hpow⟩
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, hcard, ← mul_assoc, ← pow_add,
    Nat.add_sub_cancel' hin] at hlt
  exact lt_irrefl _ hlt

/-- **45 onsets on 270 pulses.** A spectral rhythm of 45 onsets on `270 = 2 · 3³ · 5` pulses
tiles. -/
theorem exists_isTiling_of_card_eq_fortyFive {A B : Finset (ZMod 270)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 45) : ∃ C, IsTiling A C := by
  have : NeZero (2 ^ 1 * (3 ^ (2 + 1) * 5)) := ⟨by norm_num⟩
  exact exists_isTiling_of_card_eq_pow_mul (e := 1) (p := 3) (n := 2) (q := 5) Nat.prime_three
    Nat.prime_five (by norm_num) (by norm_num) h (by rw [hA]; norm_num)

end PowMul

end TilingCanons
