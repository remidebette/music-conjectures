module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPairCounts

/-!
# Spectral rhythms of `p ^ n * q` onsets on `2 ^ e * p ^ (n + 1) * q` pulses tile

Let `p < q` be odd primes. On a pulse cycle of `2 ^ e * (p ^ (n + 1) * q)` pulses, a spectral rhythm
of `p ^ n * q` onsets tiles (`TilingCanons.exists_isTiling_of_card_eq_pow_mul`): so 15 onsets on 90
and 180 pulses, 21 on 126 and 252, 45 on 270 and 540.

**The proof.** Let `m` be the odd part of the length, `A` the rhythm and `B` a spectrum. The size is
odd, so the points of `A`, and those of `B`, are different modulo `m`
(`eq_of_mod_eq_of_not_dvd_card`).

1. *One order is missing* (`exists_order_not_mem`, for any prime in place of 2). Suppose that for
   every `d > 1` dividing `m` some difference of `A` has order `d` in `ℤ/m`. Then some `Φ_{2^i d}`
   divides the mask of `B`, so `B` meets every class modulo `m` (`le_card_of_cyclotomic_dvd`,
   `SpectralPairCounts.lean`), and has `m` points.
2. *If an order `p ^ i` with `i ≥ 1` is missing*, the `p` multiples of `m / p ^ i` complete `A` in
   `ℤ/m` (`exists_isTiling_of_gcd_ne`, for any factor in place of `2 ^ e` and any cofactor of `p` in
   place of `q`).
3. *Otherwise the missing order is a multiple of `q`*, say `p ^ (n + 1 - i) q`: two points of `A`
   in one class modulo `p ^ i` and in two classes modulo `p ^ (i + 1)` agree modulo `q`. A class
   modulo `p ^ i` that meets two classes modulo `p ^ (i + 1)` then holds at most `p ^ (n + 1 - i)`
   points, and the other ones at most `p ^ (n - i) q`, which is more. The size `p ^ n q` leaves
   only the second kind, and the order `p ^ (n + 1 - i)` is missing.

**Sources.** For `e = 1` the length is `p ^ (n + 1) q r` with `r = 2`, a case of T. Zhang, *A group
ring approach to Fuglede's conjecture in cyclic groups*, Combinatorica 44 (2024) 393-416,
Theorem 1.2, p. 2 of arXiv:2210.15174v2. The reduction of masks modulo 2 is also used by A. Uyar,
*Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*, preprint,
doi:10.5281/zenodo.25109611, §5.2 p. 9; his Theorem B p. 1 has the result when `2 ^ e < p`. Steps 1
and 2 are also Lemmas 4.2 and 4.1 of S. Gengorō, *Fuglede's conjecture on cyclic groups of order
p²q²r²*, preprint (not refereed), v3, doi:10.5281/zenodo.25019332, whose Theorem 4.3 (odd sizes of at
least `m` over the least prime factor of `m`) contains the result. The Lean project
`Er1c0v0/fuglede-cyclic-lean` has the size `p q` on `2 ^ e * p ^ 2 * q`, with a common complement
(`Cofactor.Cubic.OddPower.odd_saturated`), by a count close to step 3.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

section Residues

variable {p k m : ℕ} [NeZero (p ^ k * m)] {A B : Finset (ZMod (p ^ k * m))}

/-- If `p` does not divide the size of a spectral set of `ℤ/p^k m`, its points are different modulo
`m`. -/
theorem eq_of_mod_eq_of_not_dvd_card (hp : p.Prime) (hr : 0 < m)
    (h : ZMod.IsSpectralPair A B) (hpA : ¬ p ∣ A.card) {a a' : ZMod (p ^ k * m)} (ha : a ∈ A)
    (ha' : a' ∈ A) (haa : a.val % m = a'.val % m) : a = a' := by
  by_contra hne
  obtain ⟨v, hvk, -, hquot⟩ := exists_gcd_eq_of_dvd hp hr (sub_ne_zero.2 hne)
    ((dvd_val_sub_iff (dvd_mul_left m (p ^ k)) a a').2 haa)
  have hlev : k - v ∈ levels p k B := mem_levels.2 ⟨⟨by lia, Nat.sub_le _ _⟩, hquot ▸
      cyclotomic_dvd_of_isSpectralPair h.symm ha ha' hne⟩
  refine hpA (h.card_eq ▸ Dvd.dvd.trans ?_ (pow_card_levels_dvd hp (dvd_mul_right _ m) B))
  exact dvd_pow_self p (Finset.card_ne_zero_of_mem hlev)

/-- A difference of order `d > 1` in `ℤ/m` has order `p ^ i d` in `ℤ/p^k m`, for some `i`. -/
theorem exists_cyclotomic_dvd_of_gcd_eq (hp : p.Prime) (hpm : ¬ p ∣ m)
    (h : ZMod.IsSpectralPair A B) {a a' : ZMod (p ^ k * m)} (ha : a ∈ A) (ha' : a' ∈ A) {g d : ℕ}
    (hgd : g * d = m) (hd : d ≠ 1) (hg : Nat.gcd (a - a').val m = g) :
    ∃ i, cyclotomic (p ^ i * d) ℤ ∣ setMaskPoly B := by
  have hm0 : m ≠ 0 := right_ne_zero_of_mul (NeZero.ne (p ^ k * m))
  obtain ⟨i, hi, hi'⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right (a - a').val (p ^ k))
  have haa : a ≠ a' := by
    rintro rfl
    rw [sub_self, ZMod.val_zero, Nat.gcd_zero_left] at hg
    exact hd (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm0) (by rw [mul_one]; nth_rw 1 [hg]; exact hgd))
  refine ⟨k - i, ?_⟩
  convert cyclotomic_dvd_of_isSpectralPair h.symm ha ha' haa
  rw [(((Nat.Prime.coprime_iff_not_dvd hp).2 hpm).pow_left k).gcd_mul, hg, hi',
    ← Nat.pow_div hi hp.pos, ← Nat.div_mul_div_comm (pow_dvd_pow p hi) ⟨d, hgd.symm⟩, ← hgd,
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (left_ne_zero_of_mul (hgd.trans_ne hm0)))]

/-- **A missing order.** On `ℤ/p^k m`, with `p` a prime that does not divide `m`, let a spectral set
have a number of points prime to `p` and other than `m`. Then some order `m / g > 1` is not the
order in `ℤ/m` of a difference of the set. -/
theorem exists_order_not_mem (hp : p.Prime) (hpm : ¬ p ∣ m) (h : ZMod.IsSpectralPair A B)
    (hpA : ¬ p ∣ A.card) (hne : A.card ≠ m) :
    ∃ g, g ∣ m ∧ g ≠ m ∧ ∀ a ∈ A, ∀ a' ∈ A, Nat.gcd (a - a').val m ≠ g := by
  by_contra! hcon
  have hm0 : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (p ^ k * m)))
  have hpB : ¬ p ∣ B.card := h.card_eq ▸ hpA
  refine hne (h.card_eq.trans (le_antisymm ?_
    (le_card_of_cyclotomic_dvd hp hpm (dvd_mul_left _ _) hpB fun d hd => ?_)))
  · simpa using Finset.card_le_card_of_injOn (t := Finset.range m) (fun b => b.val % m)
      (fun b _ => by simpa using Nat.mod_lt _ hm0)
      fun b hb b' hb' => eq_of_mod_eq_of_not_dvd_card hp hm0 h.symm hpB hb hb'
  · obtain ⟨hd1, hdm⟩ := Finset.mem_erase.1 hd
    have hgd := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hdm)
    obtain ⟨a, ha, a', ha', hg⟩ := hcon (m / d) ⟨d, hgd.symm⟩ fun e1 =>
      hd1 (Nat.eq_of_mul_eq_mul_left hm0 (by rw [mul_one]; nth_rw 1 [← e1]; exact hgd))
    exact exists_cyclotomic_dvd_of_gcd_eq hp hpm h ha ha' hgd hd1 hg

end Residues

section Injective

variable {L m : ℕ} [NeZero (L * m)] {A : Finset (ZMod (L * m))}

/-- Points that are different modulo `m`: at most `m / d` of them are in one class modulo `d`. -/
theorem card_class_le_of_injOn (hinj : ∀ a ∈ A, ∀ a' ∈ A, a.val % m = a'.val % m → a = a')
    {d c : ℕ} (hd : d * c = m) (s : ℕ) : (A.filter fun x => x.val % d = s).card ≤ c := by
  subst hd
  have h0 : 0 < d * c := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (L * (d * c))))
  simpa using Finset.card_le_card_of_injOn (t := Finset.range c) (fun x => x.val % (d * c) / d)
    (fun x _ => by simpa using Nat.div_lt_of_lt_mul (Nat.mod_lt _ h0)) fun x hx y hy hxy => by
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      refine hinj x hx.1 y hy.1 ?_
      dsimp only at hxy
      rw [← Nat.div_add_mod (x.val % (d * c)) d, ← Nat.div_add_mod (y.val % (d * c)) d, hxy,
        Nat.mod_mul_right_mod, Nat.mod_mul_right_mod, hx.2, hy.2]

end Injective

section PowMul

/-- **A missing order `p ^ (n + 1 - j)`.** On `L * (p ^ (n + 1) * r)` pulses, with `p` a prime that
does not divide `r`, let `A` have `p ^ n * r` points, all different modulo `p ^ (n + 1) * r`, and no
two of them with greatest common divisor `p ^ j * r`, for one `j ≤ n`. Then `A` tiles. -/
theorem exists_isTiling_of_gcd_ne {L p n r : ℕ} [NeZero (L * (p ^ (n + 1) * r))] (hp : p.Prime)
    (hpr : ¬ p ∣ r) {A : Finset (ZMod (L * (p ^ (n + 1) * r)))} (hcard : A.card = p ^ n * r)
    (hinj : ∀ a ∈ A, ∀ a' ∈ A, a.val % (p ^ (n + 1) * r) = a'.val % (p ^ (n + 1) * r) → a = a')
    {j : ℕ} (hj : j ≤ n)
    (hno : ∀ a ∈ A, ∀ a' ∈ A, Nat.gcd (a - a').val (p ^ (n + 1) * r) ≠ p ^ j * r) :
    ∃ C, IsTiling A C := by
  classical
  have : NeZero (p ^ (n + 1) * r) := ⟨right_ne_zero_of_mul (NeZero.ne (L * (p ^ (n + 1) * r)))⟩
  have hr : r ≠ 0 := right_ne_zero_of_mul (NeZero.ne (p ^ (n + 1) * r))
  have hNm : p ^ (n + 1) * r ∣ L * (p ^ (n + 1) * r) := dvd_mul_left _ _
  have hSsub : ({p ^ (j + 1)} : Finset ℕ) ⊆ (p ^ (n + 1) * r).divisors.filter IsPrimePow := by
    rw [Finset.singleton_subset_iff]
    exact Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨(pow_dvd_pow p (by lia)).trans
      (dvd_mul_right _ _), NeZero.ne _⟩, hp.isPrimePow.pow (by lia)⟩
  have hπ : ∀ x : ZMod (L * (p ^ (n + 1) * r)),
      (ZMod.castHom hNm (ZMod (p ^ (n + 1) * r)) x).val = x.val % (p ^ (n + 1) * r) :=
    fun x => by rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  have hπinj : Set.InjOn (ZMod.castHom hNm (ZMod (p ^ (n + 1) * r))) A :=
    fun a ha a' ha' haa => hinj a ha a' ha' (by rw [← hπ, ← hπ, haa])
  have hfac : ∀ i, (p ^ i * r).factorization p = i := fun i => by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hr]
    simp [hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hpr]
  have hA : A.Nonempty := Finset.card_pos.1 (hcard ▸ Nat.mul_pos (pow_pos hp.pos _)
    (Nat.pos_of_ne_zero hr))
  obtain ⟨T, hT⟩ := exists_isTiling_of_pairsGcd_eq_zero (hA.image _) hSsub (by
    rw [Finset.card_image_of_injOn hπinj, hcard, Finset.prod_singleton, hp.pow_minFac (by lia)]
    ring) fun d hd hall => by
      obtain ⟨hdne, hdm⟩ := Finset.mem_erase.1 hd
      have hdm := Nat.dvd_of_mem_divisors hdm
      have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne _) hdm
      -- only the exponent of `p` in `d` is not full, and it is `j`
      have key : ∀ s, s.Prime → d.factorization s < (p ^ (n + 1) * r).factorization s →
          s ^ (d.factorization s + 1) = p ^ (j + 1) := fun s hs hlt =>
        Finset.mem_singleton.1 (hall s (Nat.support_factorization _ ▸
          Finsupp.mem_support_iff.2 (by lia)) _ (Nat.ordProj_dvd d s)
          (Nat.pow_succ_factorization_not_dvd hd0 hs)
          ((hs.pow_dvd_iff_le_factorization (NeZero.ne _)).2 hlt))
      obtain ⟨x, rfl⟩ : r ∣ d := (Nat.factorization_prime_le_iff_dvd hr hd0).1 fun s hs => by
        by_contra! hlt
        have h1 := key s hs (hlt.trans_le
          ((Nat.factorization_le_iff_dvd hr (NeZero.ne _)).2 (dvd_mul_left r _) s))
        obtain rfl := (Nat.prime_dvd_prime_iff_eq hs hp).1
          (hs.dvd_of_dvd_pow (h1 ▸ dvd_pow_self s (Nat.succ_ne_zero _)))
        rw [Nat.factorization_eq_zero_of_not_dvd hpr] at hlt
        exact Nat.not_lt_zero _ hlt
      rw [mul_comm r x] at *
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).1
        (Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero hr) hdm)
      have hin : i ≠ n + 1 := fun h1 => hdne (by rw [h1])
      have hij := Nat.pow_right_injective hp.two_le (key p hp (by rw [hfac, hfac]; lia))
      obtain rfl : i = j := by rw [hfac] at hij; lia
      rw [pairsGcd, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨x, x'⟩ hx hxx
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 h2
      refine hno a ha a' ha' ?_
      rw [← hxx, ← map_sub, hπ, Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
  exact ⟨_, isTiling_of_image_castHom hNm hπinj hT⟩

variable {e p n q : ℕ} [NeZero (2 ^ e * (p ^ (n + 1) * q))]

/-- **The size `p ^ n * q`.** On `2 ^ e * (p ^ (n + 1) * q)` pulses, with `p < q` odd primes, a
spectral rhythm of `p ^ n * q` onsets tiles. -/
theorem exists_isTiling_of_card_eq_pow_mul (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hpq : p < q) {A B : Finset (ZMod (2 ^ e * (p ^ (n + 1) * q)))} (h : ZMod.IsSpectralPair A B)
    (hcard : A.card = p ^ n * q) : ∃ C, IsTiling A C := by
  have hm0 : 0 < p ^ (n + 1) * q := Nat.mul_pos (pow_pos hp.pos _) hq.pos
  have hpn (i : ℕ) : 0 < p ^ i := pow_pos hp.pos i
  have hodd (i : ℕ) : ¬ 2 ∣ p ^ i * q := ((hp.odd_of_ne_two hp2).pow.mul
    (hq.odd_of_ne_two (by have := hp.two_le; lia))).not_two_dvd_nat
  have hpq' : ¬ p ∣ q := fun hd => hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).1 hd)
  have hinj : ∀ a ∈ A, ∀ a' ∈ A, a.val % (p ^ (n + 1) * q) = a'.val % (p ^ (n + 1) * q) → a = a' :=
    fun a ha a' ha' => eq_of_mod_eq_of_not_dvd_card Nat.prime_two hm0 h (hcard ▸ hodd n) ha ha'
  have hmod {d : ℕ} (hd : d ∣ p ^ (n + 1) * q) (a a' : ZMod (2 ^ e * (p ^ (n + 1) * q))) :
      d ∣ (a - a').val ↔ a.val % d = a'.val % d :=
    dvd_val_sub_iff (hd.trans (dvd_mul_left _ _)) a a'
  have hpm {i : ℕ} (hi : i ≤ n + 1) : p ^ i ∣ p ^ (n + 1) * q :=
    (pow_dvd_pow p hi).trans (dvd_mul_right _ _)
  obtain ⟨g, hgm, hgne, hg⟩ := exists_order_not_mem Nat.prime_two (hodd _) h (hcard ▸ hodd n)
    fun h1 => (Nat.pow_lt_pow_right hp.one_lt n.lt_succ_self).ne
      (Nat.eq_of_mul_eq_mul_right hq.pos (hcard.symm.trans h1))
  obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.1 hgm
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).1 hx
  rcases (Nat.dvd_prime hq).1 hy with rfl | rfl
  swap
  · have hin : i ≠ n + 1 := fun h1 => hgne (by rw [h1])
    exact exists_isTiling_of_gcd_ne hp hpq' hcard hinj (by lia : i ≤ n) hg
  rw [mul_one] at hg
  -- points in one class modulo `p ^ i` and not modulo `p ^ (i + 1)` agree modulo `q`
  have hstep : ∀ c ∈ A, ∀ d ∈ A, c.val % p ^ i = d.val % p ^ i →
      (i = n + 1 ∨ c.val % p ^ (i + 1) ≠ d.val % p ^ (i + 1)) → c.val % q = d.val % q := by
    intro c hc d hd h1 h2
    by_contra h3
    refine hg c hc d hd ?_
    rw [← hmod (dvd_mul_left _ _), ← hq.coprime_iff_not_dvd] at h3
    rw [h3.gcd_mul_right_cancel_right]
    obtain ⟨u, hu, hu'⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right (c - d).val (p ^ (n + 1)))
    have h5 : i ≤ u := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1
      (hu' ▸ Nat.dvd_gcd ((hmod (hpm hi) c d).2 h1) (pow_dvd_pow p hi))
    rw [hu', h5.antisymm (not_lt.1 fun h7 => ?_)]
    exact h2.elim (by lia) fun h2 => h2 ((hmod (hpm (h7.trans_le hu)) c d).1
      ((pow_dvd_pow p h7).trans (hu' ▸ Nat.gcd_dvd_left _ _)))
  have hcop (i : ℕ) : Nat.Coprime (p ^ i) q := (hp.coprime_iff_not_dvd.2 hpq').pow_left i
  rcases hi.eq_or_lt with rfl | hin
  · -- the order `q` is missing: too few points
    have h1 := Finset.card_le_card_of_injOn (s := A) (t := Finset.range (p ^ (n + 1)))
      (fun a => a.val % p ^ (n + 1)) (fun a _ => by simpa using Nat.mod_lt _ (hpn _))
      fun a ha a' ha' haa => hinj a ha a' ha' ((Nat.modEq_and_modEq_iff_modEq_mul (hcop _)).1
        ⟨haa, hstep a ha a' ha' haa (Or.inl rfl)⟩)
    rw [Finset.card_range, hcard, pow_succ] at h1
    exact absurd (Nat.le_of_mul_le_mul_left h1 (hpn n)) (not_le.2 hpq)
  replace hin : i ≤ n := by lia
  refine exists_isTiling_of_gcd_ne hp hpq' hcard hinj hin fun a ha a' ha' haa => ?_
  -- the points of a class that meets two classes modulo `p ^ (i + 1)` agree modulo `q`: few points
  have hsmall : ∀ c ∈ A, ∀ d ∈ A, c.val % p ^ i = d.val % p ^ i →
      c.val % p ^ (i + 1) ≠ d.val % p ^ (i + 1) →
      (A.filter fun x => x.val % p ^ i = c.val % p ^ i).card < p ^ (n - i) * q := by
    intro c hc d hd h1 h2
    refine (Finset.card_le_card fun x hx => ?_).trans_lt
      ((card_class_le_of_injOn hinj (d := p ^ i * q) (c := p ^ (n - i) * p) (by
        rw [mul_mul_mul_comm, ← pow_add, mul_comm q, ← mul_assoc, ← pow_succ,
          Nat.add_sub_cancel' hin]) (c.val % (p ^ i * q))).trans_lt
        (Nat.mul_lt_mul_of_pos_left hpq (hpn _)))
    obtain ⟨hx, hxc⟩ := Finset.mem_filter.1 hx
    refine Finset.mem_filter.2 ⟨hx, (Nat.modEq_and_modEq_iff_modEq_mul (hcop i)).1 ⟨hxc, ?_⟩⟩
    by_cases h3 : x.val % p ^ (i + 1) = c.val % p ^ (i + 1)
    · exact (hstep x hx d hd (hxc.trans h1) (Or.inr (h3 ▸ h2))).trans
        (hstep c hc d hd h1 (Or.inr h2)).symm
    · exact hstep x hx c hc hxc (Or.inr h3)
  have hle (r : ℕ) : (A.filter fun x => x.val % p ^ i = r).card ≤ p ^ (n - i) * q := by
    by_contra! h1
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt h1)
    obtain ⟨hcA, rfl⟩ := Finset.mem_filter.1 hc
    refine h1.not_ge ((Finset.card_le_card fun x hx => ?_).trans (card_class_le_of_injOn hinj
      (d := p ^ (i + 1)) (c := p ^ (n - i) * q) (by
        rw [← mul_assoc, ← pow_add, show i + 1 + (n - i) = n + 1 by lia]) (c.val % p ^ (i + 1))))
    obtain ⟨hx, hxc⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hx, by_contra fun h2 =>
      h1.not_gt (hsmall c hcA x hx hxc.symm (Ne.symm h2))⟩
  -- `a` and `a'` are in one class modulo `p ^ i` and in two modulo `p ^ (i + 1)`
  have hpa : a.val % p ^ i = a'.val % p ^ i :=
    (hmod (hpm hi) a a').1 ((Dvd.intro _ rfl).trans (haa ▸ Nat.gcd_dvd_left _ _))
  have hpa2 : a.val % p ^ (i + 1) ≠ a'.val % p ^ (i + 1) := fun h1 => hpq' <| by
    have h2 := haa ▸ Nat.dvd_gcd ((hmod (hpm (by lia)) a a').2 h1) (hpm (by lia))
    exact Nat.dvd_of_mul_dvd_mul_left (hpn i) (pow_succ p i ▸ h2)
  have hlt := Finset.sum_lt_sum (s := Finset.range (p ^ i)) (fun r _ => hle r)
    ⟨a.val % p ^ i, by simpa using Nat.mod_lt _ (hpn i), hsmall a ha a' ha' hpa hpa2⟩
  rw [← card_eq_sum_class ((hpm hi).trans (dvd_mul_left _ _)) A, Finset.sum_const,
    Finset.card_range, smul_eq_mul, hcard, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hin] at hlt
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
