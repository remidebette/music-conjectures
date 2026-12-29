module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralDigitTiling

/-!
# Fuglede's conjecture on `p^a m` and `p^e q^a m` pulses, `m` square-free

* On `p ^ a * m` pulses, `p` a prime and `m` a square-free number prime to `p`, a nonempty rhythm
  tiles if and only if it is spectral
  (`TilingCanons.fugledeOnClock_prime_pow_mul_of_squarefree`): so on every length with at most one
  repeated prime, such as 30, 60, 90, 270 and 378.
* The same on `p ^ e * q ^ a * m` pulses, `p` odd, when `2 ^ a < p` (for `q = 2`) or
  `gcd(2, m) q ^ (a - 1) < p` (for `q` odd)
  (`TilingCanons.fugledeOnClock_prime_pow_mul_prime_pow_mul`): so on `700 = 5² · 2² · 7`.

In both cases all the rhythms with one spectrum have a tiling complement in common, in the sense of
`SpectralSharedComplement.lean`.

**The proof.** From `b` to `p ^ e * b`, `p` odd (`HasCommonComplements.prime_pow_mul_of_lt`), when `b`
is less than `p` times the product of its odd primes (`oddRad`). An odd prime of `b` that does not
divide the size is removed. Otherwise the odd primes of `b` all divide the size `p ^ v * c`, so
their product divides `c`; then `b < p c`, and `SpectralDigitTiling.lean` applies. A square-free `b`
is at most twice the product of its odd primes. For `p = 2`, either `m` divides the size
(`hasCommonComplement_of_dvd_card`) or one of its primes is removed.

**Sources.** A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*,
preprint (not refereed), doi:10.5281/zenodo.25109611, Theorem A p. 1 and Theorem C
p. 2, which has the same inequality; he has a Lean proof of his own, from which nothing is taken.
For `p^n q r`: T. Zhang, *A group ring approach to Fuglede's conjecture in cyclic groups*,
Combinatorica 44 (2024) 393-416, Theorem 1.2, p. 2 of arXiv:2210.15174v2. For square-free lengths:
H. Tan, Y. Zhang, preprint, arXiv:2610.02218v1, Theorem 1.1 p. 3.
-/

@[expose] public section

namespace TilingCanons

/-! ### The product of the odd primes -/

/-- The product of the odd primes of `b`. -/
def oddRad (b : ℕ) : ℕ := ∏ r ∈ b.primeFactors.erase 2, r

theorem oddRad_dvd {b k : ℕ} (h : ∀ r, r.Prime → r ≠ 2 → r ∣ b → r ∣ k) : oddRad b ∣ k :=
  Finset.prod_primes_dvd _ (fun _ hr => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).prime)
    fun r hr => h r (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr))
      (Finset.ne_of_mem_erase hr) (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hr))

theorem dvd_oddRad {b r : ℕ} (hb : b ≠ 0) (hr : r.Prime) (hr2 : r ≠ 2) (hrb : r ∣ b) : r ∣ oddRad b :=
  Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hr2, Nat.mem_primeFactors.2 ⟨hr, hrb, hb⟩⟩)

theorem oddRad_pos (b : ℕ) : 0 < oddRad b :=
  Finset.prod_pos fun _ hr => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).pos

theorem oddRad_mul {d e : ℕ} (h : d.Coprime e) : oddRad (d * e) = oddRad d * oddRad e := by
  rw [oddRad, h.primeFactors_mul, Finset.erase_union_distrib, Finset.prod_union
    (h.disjoint_primeFactors.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))]
  rfl

theorem oddRad_prime_pow {r e : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (he : e ≠ 0) :
    oddRad (r ^ e) = r := by
  rw [oddRad, Nat.primeFactors_prime_pow he hr, Finset.erase_eq_of_notMem (by simpa using hr2.symm),
    Finset.prod_singleton]

theorem oddRad_le {b : ℕ} (hb : b ≠ 0) : oddRad b ≤ b :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hb) (oddRad_dvd fun _ _ _ h => h)

/-- A square-free number is the product of its odd primes, up to a factor 2. -/
theorem _root_.Squarefree.le_gcd_two_mul_oddRad {m : ℕ} (hm : Squarefree m) :
    m ≤ Nat.gcd 2 m * oddRad m := by
  refine Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left m two_pos) (oddRad_pos m)) ?_
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hm]
  refine Finset.prod_primes_dvd _ (fun r hr => (Nat.prime_of_mem_primeFactors hr).prime)
    fun r hr => ?_
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrm := Nat.dvd_of_mem_primeFactors hr
  obtain rfl | hr2 := eq_or_ne r 2
  · exact (Nat.dvd_gcd dvd_rfl hrm).mul_right _
  · exact (dvd_oddRad hm.ne_zero hrp hr2 hrm).mul_left _

/-! ### One more prime -/

/-- **From `b` to `p ^ e * b`**, for an odd prime `p` that does not divide `b`: when `b` and its
factors prime to their cofactor have common complements, and `b` is less than `p` times the product
of its odd primes. -/
theorem HasCommonComplements.prime_pow_mul_of_lt {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (e : ℕ)
    {b : ℕ} : b ≠ 0 → p.Coprime b → (∀ d t, b = d * t → d.Coprime t → HasCommonComplements d) →
      b < p * oddRad b → HasCommonComplements (p ^ e * b) := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro hb0 hpb hF hlt _ Λ
  have : NeZero b := ⟨hb0⟩
  by_cases hall : ∀ r, r.Prime → r ≠ 2 → r ∣ b → r ∣ Λ.card
  · -- the size is `p ^ v * c`, and the odd primes of `b` divide `c`
    by_cases hΛ0 : Λ.card = 0
    · exact hasCommonComplement_of_dvd_card rfl hp hpb (hΛ0 ▸ dvd_zero b)
    obtain ⟨v, c, hc, hΛ⟩ := Nat.exists_eq_pow_mul_and_not_dvd hΛ0 p hp.ne_one
    refine hasCommonComplement_of_card_eq_pow_mul rfl hp hp2 hpb
      (hF b 1 (mul_one b).symm (Nat.coprime_one_right b)) hΛ hc (hlt.trans_le
        (Nat.mul_le_mul_left p (Nat.le_of_dvd (Nat.pos_of_ne_zero fun h => hc (h ▸ dvd_zero p))
          (oddRad_dvd fun r hr hr2 hrb => ?_))))
    exact (((Nat.coprime_primes hr hp).2 fun h => hp.coprime_iff_not_dvd.1 hpb (h ▸ hrb)).pow_right
      v).dvd_of_dvd_mul_left (hΛ ▸ hall r hr hr2 hrb)
  · -- an odd prime `r` that does not divide the size is removed
    push Not at hall
    obtain ⟨r, hr, hr2, hrb, hrΛ⟩ := hall
    obtain ⟨f, s, hrs, hs⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb0 r hr.ne_one
    have hs0 : s ≠ 0 := fun h => hrs (h ▸ dvd_zero r)
    have hf0 : f ≠ 0 := fun h => hrs (by rwa [hs, h, pow_zero, one_mul] at hrb)
    have hsb : s ∣ b := hs ▸ dvd_mul_left s _
    have hrs' : (r ^ f).Coprime s := (hr.coprime_iff_not_dvd.2 hrs).pow_left f
    have : NeZero (p ^ e * s) := ⟨mul_ne_zero (pow_ne_zero e hp.ne_zero) hs0⟩
    have hrp : r.Coprime p := (Nat.Coprime.coprime_dvd_right hrb hpb).symm
    refine HasCommonComplements.hasCommonComplement_of_not_dvd_card (e := f) (b := p ^ e * s)
      (ih s ?_ hs0 (hpb.coprime_dvd_right hsb) (fun d t hdt hc => ?_) ?_)
      (by rw [hs]; ring) hr hr2 ((hrp.pow_right e).mul_right (hr.coprime_iff_not_dvd.2 hrs)) hrΛ
    · rw [hs]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hs0) (Nat.one_lt_pow hf0 hr.one_lt)
    · exact hF d (t * r ^ f) (by rw [hs, hdt]; ring)
        (hc.mul_right (hrs'.symm.coprime_dvd_left (hdt ▸ dvd_mul_right d t)))
    · rw [hs, oddRad_mul hrs', oddRad_prime_pow hr hr2 hf0] at hlt
      refine Nat.lt_of_mul_lt_mul_left (a := r) (lt_of_le_of_lt ?_ (hlt.trans_eq (by ring)))
      exact Nat.mul_le_mul_right s (Nat.le_self_pow hf0 r)

/-- For a square-free `m`, the bound holds for every odd `p`. -/
theorem _root_.Squarefree.lt_mul_oddRad {m p : ℕ} (hm : Squarefree m) (hp : 2 < p) :
    m < p * oddRad m :=
  hm.le_gcd_two_mul_oddRad.trans_lt (Nat.mul_lt_mul_of_pos_right
    ((Nat.gcd_le_left m two_pos).trans_lt hp) (oddRad_pos m))

/-- A square-free length has common complements. -/
theorem hasCommonComplements_of_squarefree {m : ℕ} (hm : Squarefree m) :
    HasCommonComplements m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  by_cases h : ∃ r, r.Prime ∧ r ≠ 2 ∧ r ∣ m
  · obtain ⟨r, hr, hr2, s, rfl⟩ := h
    obtain ⟨hrs, -, hs⟩ := Nat.squarefree_mul_iff.1 hm
    have hs0 := hs.ne_zero
    refine HasCommonComplements.of_eq (HasCommonComplements.prime_pow_mul_of_lt hr hr2 1 hs0 hrs
      (fun d t hd _ => ih d ?_ (hs.squarefree_of_dvd (hd ▸ dvd_mul_right d t)))
      (hs.lt_mul_oddRad (by have := hr.two_le; lia))) (by rw [pow_one])
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) (hd ▸ dvd_mul_right d t)).trans_lt
      (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hs0) hr.one_lt)
  · push Not at h
    refine hasCommonComplements_of_card_primeFactors_le_two ((Finset.card_le_card
      (t := {2}) fun r hr => ?_).trans (by simp))
    by_contra hr2
    exact h r (Nat.prime_of_mem_primeFactors hr) (by simpa using hr2) (Nat.dvd_of_mem_primeFactors hr)

/-- **A prime power times a square-free number has common complements.** -/
theorem hasCommonComplements_prime_pow_mul_of_squarefree {p m : ℕ} (hp : p.Prime) (a : ℕ)
    (hm : Squarefree m) (hpm : p.Coprime m) : HasCommonComplements (p ^ a * m) := by
  obtain rfl | hp2 := eq_or_ne p 2
  swap
  · exact HasCommonComplements.prime_pow_mul_of_lt hp hp2 a hm.ne_zero hpm (fun d t hd _ =>
      hasCommonComplements_of_squarefree (hm.squarefree_of_dvd (hd ▸ dvd_mul_right d t)))
      (hm.lt_mul_oddRad (by have := hp.two_le; lia))
  -- `p = 2`: a prime of `m` that does not divide the size is removed, or `m` divides the size
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro _ Λ
  by_cases hall : ∀ r, r.Prime → r ∣ m → r ∣ Λ.card
  · refine hasCommonComplement_of_dvd_card rfl hp hpm
      ((Nat.prod_primeFactors_of_squarefree hm).symm.dvd.trans ?_)
    exact Finset.prod_primes_dvd _ (fun r hr => (Nat.prime_of_mem_primeFactors hr).prime)
      fun r hr => hall r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
  · push Not at hall
    obtain ⟨r, hr, ⟨s, rfl⟩, hrΛ⟩ := hall
    obtain ⟨hrs, -, hs⟩ := Nat.squarefree_mul_iff.1 hm
    have h2r : Nat.Coprime 2 r := hpm.coprime_dvd_right (dvd_mul_right r s)
    have : NeZero (2 ^ a * s) := ⟨mul_ne_zero (by positivity) hs.ne_zero⟩
    exact HasCommonComplements.hasCommonComplement_of_not_dvd_card (e := 1) (b := 2 ^ a * s)
      (ih s (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hs.ne_zero) hr.one_lt) hs
        (hpm.coprime_dvd_right (dvd_mul_left s r))) (by ring) hr
      (by rintro rfl; simp at h2r) ((h2r.symm.pow_right a).mul_right hrs) hrΛ

/-- **Two prime powers times a square-free number**, under Uyar's inequality. -/
theorem hasCommonComplements_prime_pow_mul_prime_pow_mul {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (e a : ℕ) (hm : Squarefree m) (hpq : p ≠ q) (hpm : p.Coprime m)
    (hqm : q.Coprime m) (h : if q = 2 then 2 ^ a < p else Nat.gcd 2 m * q ^ (a - 1) < p) :
    HasCommonComplements (p ^ e * (q ^ a * m)) := by
  have hm0 := oddRad_pos m
  have hle := hm.le_gcd_two_mul_oddRad
  have hlt : q ^ a * m < p * oddRad (q ^ a * m) := by
    rw [oddRad_mul (hqm.pow_left a)]
    split_ifs at h with hq2
    · subst hq2
      rw [hqm, one_mul] at hle
      calc 2 ^ a * m ≤ 2 ^ a * oddRad m := Nat.mul_le_mul_left _ hle
        _ < p * oddRad m := Nat.mul_lt_mul_of_pos_right h hm0
        _ ≤ p * (oddRad (2 ^ a) * oddRad m) :=
          Nat.mul_le_mul_left p (Nat.le_mul_of_pos_left _ (oddRad_pos _))
    · obtain _ | a := a
      · simpa [oddRad] using hle.trans_lt (Nat.mul_lt_mul_of_pos_right (by simpa using h) hm0)
      · rw [oddRad_prime_pow hq hq2 a.succ_ne_zero]
        calc q ^ (a + 1) * m ≤ q ^ (a + 1) * (Nat.gcd 2 m * oddRad m) := Nat.mul_le_mul_left _ hle
          _ = Nat.gcd 2 m * q ^ (a + 1 - 1) * (q * oddRad m) := by rw [Nat.add_sub_cancel]; ring
          _ < p * (q * oddRad m) := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hq.pos hm0)
  have hF : ∀ d t, q ^ a * m = d * t → d.Coprime t → HasCommonComplements d := fun d t hd _ => by
    obtain ⟨d₁, d₂, h1, h2, rfl⟩ := (Nat.dvd_mul).1 (hd ▸ dvd_mul_right d t : d ∣ q ^ a * m)
    obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hq).1 h1
    exact hasCommonComplements_prime_pow_mul_of_squarefree hq i (hm.squarefree_of_dvd h2)
      (hqm.coprime_dvd_right h2)
  intro _
  exact HasCommonComplements.prime_pow_mul_of_lt hp hp2 e
    (mul_ne_zero (pow_ne_zero a hq.ne_zero) hm.ne_zero)
    ((((Nat.coprime_primes hp hq).2 hpq).pow_right a).mul_right hpm) hF hlt

/-- At most two primes are squared in `p ^ e * (q ^ a * m)`, `m` square-free. -/
theorem card_sq_primeFactors_pow_mul_pow_mul_le {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (e a : ℕ)
    (hm : Squarefree m) : ((p ^ e * (q ^ a * m)).primeFactors.filter
      fun t => t ^ 2 ∣ p ^ e * (q ^ a * m)).card ≤ 2 := by
  refine (Finset.card_le_card (t := {p, q}) fun t ht => ?_).trans Finset.card_le_two
  obtain ⟨ht, htt⟩ := Finset.mem_filter.1 ht
  have htp := Nat.prime_of_mem_primeFactors ht
  by_contra h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  have h1 := (Nat.Coprime.pow 2 e ((Nat.coprime_primes htp hp).2 h.1)).dvd_of_dvd_mul_left htt
  have h2 := (Nat.Coprime.pow 2 a ((Nat.coprime_primes htp hq).2 h.2)).dvd_of_dvd_mul_left h1
  exact htp.not_isUnit (hm t (sq t ▸ h2))

/-- **Fuglede's conjecture on `p ^ a * m` pulses**, `p` a prime and `m` a square-free number prime to
`p`. -/
theorem fugledeOnClock_prime_pow_mul_of_squarefree {p m : ℕ} (hp : p.Prime) (a : ℕ)
    [NeZero (p ^ a * m)] (hm : Squarefree m) (hpm : p.Coprime m) : FugledeOnClock (p ^ a * m) :=
  HasCommonComplements.fugledeOnClock (hasCommonComplements_prime_pow_mul_of_squarefree hp a hm hpm)
    (by simpa using card_sq_primeFactors_pow_mul_pow_mul_le hp hp a 0 hm)

/-- **Fuglede's conjecture on `p ^ e * q ^ a * m` pulses**, under Uyar's inequality. -/
theorem fugledeOnClock_prime_pow_mul_prime_pow_mul {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (e a : ℕ) [NeZero (p ^ e * (q ^ a * m))] (hm : Squarefree m) (hpq : p ≠ q)
    (hpm : p.Coprime m) (hqm : q.Coprime m)
    (h : if q = 2 then 2 ^ a < p else Nat.gcd 2 m * q ^ (a - 1) < p) :
    FugledeOnClock (p ^ e * (q ^ a * m)) :=
  HasCommonComplements.fugledeOnClock
    (hasCommonComplements_prime_pow_mul_prime_pow_mul hp hq hp2 e a hm hpq hpm hqm h)
    (card_sq_primeFactors_pow_mul_pow_mul_le hp hq e a hm)

/-- The 30-pulse cycle. -/
theorem fugledeOnClock_thirty : FugledeOnClock 30 :=
  have : NeZero (2 ^ 1 * 15) := ⟨by norm_num⟩
  (fugledeOnClock_prime_pow_mul_of_squarefree Nat.prime_two 1 (m := 15) (by decide +kernel)
    (by norm_num)).of_eq (by norm_num)

/-- The 60-pulse cycle. -/
theorem fugledeOnClock_sixty : FugledeOnClock 60 :=
  have : NeZero (2 ^ 2 * 15) := ⟨by norm_num⟩
  (fugledeOnClock_prime_pow_mul_of_squarefree Nat.prime_two 2 (m := 15) (by decide +kernel)
    (by norm_num)).of_eq (by norm_num)

/-- The 90-pulse cycle. -/
theorem fugledeOnClock_ninety : FugledeOnClock 90 :=
  have : NeZero (3 ^ 2 * 10) := ⟨by norm_num⟩
  (fugledeOnClock_prime_pow_mul_of_squarefree Nat.prime_three 2 (m := 10) (by decide +kernel)
    (by norm_num)).of_eq (by norm_num)

/-- The 270-pulse cycle. -/
theorem fugledeOnClock_twoHundredSeventy : FugledeOnClock 270 :=
  have : NeZero (3 ^ 3 * 10) := ⟨by norm_num⟩
  (fugledeOnClock_prime_pow_mul_of_squarefree Nat.prime_three 3 (m := 10) (by decide +kernel)
    (by norm_num)).of_eq (by norm_num)

/-- The 378-pulse cycle. -/
theorem fugledeOnClock_threeHundredSeventyEight : FugledeOnClock 378 :=
  have : NeZero (3 ^ 3 * 14) := ⟨by norm_num⟩
  (fugledeOnClock_prime_pow_mul_of_squarefree Nat.prime_three 3 (m := 14) (by decide +kernel)
    (by norm_num)).of_eq (by norm_num)

/-- The 700-pulse cycle, `5² · 2² · 7`. -/
theorem fugledeOnClock_sevenHundred : FugledeOnClock 700 :=
  have : NeZero (5 ^ 2 * (2 ^ 2 * 7)) := ⟨by norm_num⟩
  (fugledeOnClock_prime_pow_mul_prime_pow_mul Nat.prime_five Nat.prime_two (by norm_num) 2 2
    (m := 7) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).of_eq
      (by norm_num)

end TilingCanons
