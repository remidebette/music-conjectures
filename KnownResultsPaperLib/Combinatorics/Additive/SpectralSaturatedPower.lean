module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralOddSize
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSharedComplement

/-!
# Spectral sets of size `q · r ^ n` on `u ^ k · q² · r ^ n` pulses

Let `u`, `q < r` be different primes. On `u ^ k · (q² · r ^ n)` pulses, all the nonempty sets that have
one spectrum of size `q · r ^ n` have a tiling complement in common
(`TilingCanons.hasCommonComplement_of_card_eq_prime_mul_pow`). The first case is 75 onsets on
`900 = 2² · 3² · 5²` pulses.

**The proof.** Write `s = r ^ n` and `m = q² s`, let `Λ` be the spectrum and `A` a set. As `u` does not
divide the size, the points of `A`, and those of `Λ`, are different modulo `m`.

1. *Shifts* (`card_class_shift_modEq`). If for each `d` that divides `m` and not `m'` some `Φ_{u^i d}`
   divides the mask of a set, two classes modulo `m` that differ by `m'` have the same number of points
   modulo `u`. So here `Λ` modulo `m` is a union of classes modulo `q s`, if every order `q² t`,
   `t ∣ s`, is the order in `ℤ/m` of a difference of `A`.
2. *`Λ` modulo `m` is a union of classes modulo `q s`.* Every order `d > 1` that divides `q s` is then
   the order of a difference of `Λ`: for the part of `d` in `r`, otherwise `Λ` would have at most
   `q² r ^ (n - 1)` points. So `A` has a point in each class modulo `q s`, so exactly one, and the
   multiples of `q s` are a complement.
3. *Otherwise* two points of `A` that agree modulo `s` agree modulo `q`. If not, the order `q²` occurs,
   and by 1 some order `q² r ^ (n - j)`, `j < n`, does not: two points of one class modulo `r ^ j`
   agree modulo `q` or modulo `r ^ (j + 1)`. Such a class has at most `q r ^ (n - j)` points, and
   fewer when it meets two classes modulo `q`, which one does: `A` has fewer than `q r ^ n` points. So
   the multiples `(i q² + j) s` of `s`, with `j < q`, are a complement.

The two cases are told apart by `Λ` alone.

**Sources.** The statement for `u = 2` and its proof are those of the Lean project
`Er1c0v0/fuglede-cyclic-lean` (`Cofactor.Cubic.OddPower.odd_saturated`, files `OddPowerOrders.lean` and
`OddPowerCommon.lean`), rewritten here on our lemmas, for any prime `u`; no code is taken from it. The
reduction modulo 2 is also used by S. Gengorō, *Fuglede's conjecture on cyclic groups of order p²q²r²*,
preprint (not refereed), v3, doi:10.5281/zenodo.25019332, Lemma 4.2, and by A. Uyar, *Fuglede's
conjecture on cyclic groups of orders p^n m and p^n q^a m*, preprint (not refereed),
doi:10.5281/zenodo.25109611, §5.2 p. 9.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

section Shift

variable {N : ℕ} [NeZero N]

/-- **Shifts, modulo a prime.** Let `m' ∣ m ∣ N` and let `u` be a prime that does not divide `m`. If for
each `d` that divides `m` and not `m'` some `Φ_{u^i d}` divides the mask of `A`, then two classes of `A`
modulo `m` that differ by `m'` have the same number of points modulo `u`. -/
theorem card_class_shift_modEq {u m m' : ℕ} (hu : u.Prime) (hum : ¬ u ∣ m) (hm : m ∣ N)
    (hm' : m' ∣ m) {A : Finset (ZMod N)}
    (h : ∀ d ∈ m.divisors, ¬ d ∣ m' → ∃ i, cyclotomic (u ^ i * d) ℤ ∣ setMaskPoly A)
    (y : ℕ) :
    (((A.filter fun a => (a.val + m') % m = y).card : ℕ) : ZMod u) =
      ((A.filter fun a => a.val % m = y).card : ℕ) := by
  classical
  have : Fact u.Prime := ⟨hu⟩
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (NeZero.pos N)
  have hm0' : 0 < m' := Nat.pos_of_dvd_of_pos hm' hm0
  set M := (setMaskPoly A).map (Int.castRingHom (ZMod u)) with hM
  have hdvd : ∀ d ∈ m.divisors, cyclotomic d (ZMod u) ∣ M * (X ^ m' - 1) := by
    intro d hd
    by_cases hdm : d ∣ m'
    · rw [← prod_cyclotomic_eq_X_pow_sub_one hm0' (ZMod u)]
      exact (Finset.dvd_prod_of_mem _ (Nat.mem_divisors.2 ⟨hdm, hm0'.ne'⟩)).mul_left _
    obtain ⟨i, hi⟩ := h d hd hdm
    have h2 := Polynomial.map_dvd (Int.castRingHom (ZMod u)) hi
    rw [map_cyclotomic] at h2
    refine (Dvd.dvd.trans ?_ h2).mul_right _
    have hpd : ¬ u ∣ d := fun h3 => hum (h3.trans (Nat.dvd_of_mem_divisors hd))
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [pow_zero, one_mul]
    · rw [cyclotomic_mul_prime_pow_eq (ZMod u) hpd h0]
      exact dvd_pow_self _ (Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_right hu.one_lt (by lia)))
  have hsq : Squarefree (X ^ m - 1 : (ZMod u)[X]) := by
    refine (X_pow_sub_one_separable_iff.2 ?_).squarefree
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hall : (X ^ m - 1 : (ZMod u)[X]) ∣ M * (X ^ m' - 1) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hm0] at hsq ⊢
    refine Finset.prod_dvd_of_isRelPrime ?_ hdvd
    intro d hd d' hd' hdd
    rw [← Finset.mul_prod_erase _ _ hd, ← Finset.mul_prod_erase _ _
      (Finset.mem_erase.2 ⟨hdd.symm, hd'⟩), ← mul_assoc] at hsq
    exact (squarefree_mul_iff.1 (hsq.squarefree_of_dvd (dvd_mul_right _ _))).1
  -- the two reduced masks
  set P : (ZMod u)[X] := ∑ a ∈ A, X ^ (a.val % m) with hP
  set Q : (ZMod u)[X] := ∑ a ∈ A, X ^ ((a.val + m') % m) with hQ
  have hred : (X ^ m - 1 : (ZMod u)[X]) ∣ Q - P := by
    have h1 : M * (X ^ m' - 1) - (Q - P) = ∑ a ∈ A,
        ((X ^ (a.val + m') - X ^ ((a.val + m') % m)) - (X ^ a.val - X ^ (a.val % m))) := by
      rw [hM, setMaskPoly_def, Polynomial.map_sum, hP, hQ, Finset.sum_mul]
      simp only [← Finset.sum_sub_distrib, Polynomial.map_pow, map_X, pow_add]
      exact Finset.sum_congr rfl fun a _ => by ring
    refine (dvd_sub_right hall).1 (h1 ▸ Finset.dvd_sum fun a _ => dvd_sub ?_ ?_)
    · exact X_pow_sub_one_dvd_X_pow_sub_X_pow_mod m _
    · exact X_pow_sub_one_dvd_X_pow_sub_X_pow_mod m _
  have hdeg : ∀ f : ZMod N → ℕ, (∑ a ∈ A, X ^ (f a % m) : (ZMod u)[X]).degree < m := fun f =>
    (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).2 fun a _ => by
      rw [degree_X_pow]; exact Nat.cast_lt.2 (Nat.mod_lt _ hm0))
  have hQP : Q = P := by
    refine sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt hred ?_)
    rw [← C_1, degree_X_pow_sub_C hm0]
    exact (degree_sub_le _ _).trans_lt (max_lt (hdeg fun a => a.val + m') (hdeg fun a => a.val))
  have hcoeff : ∀ f : ZMod N → ℕ, (∑ a ∈ A, X ^ f a : (ZMod u)[X]).coeff y =
      ((A.filter fun a => f a = y).card : ZMod u) := by
    intro f
    rw [finsetSum_coeff]
    simp only [coeff_X_pow, eq_comm (a := y)]
    rw [Finset.sum_boole]
  rw [← hcoeff, ← hcoeff]
  exact congrArg (fun R : (ZMod u)[X] => R.coeff y) hQP

end Shift

section Saturated

/-- The part of a prime `p` in a greatest common divisor. -/
private theorem gcd_prime_pow {p D n j s : ℕ} (hp : p.Prime) (hs : s = p ^ n) (hj : j ≤ n) (h1 : p ^ j ∣ D)
    (h2 : j = n ∨ ¬ p ^ (j + 1) ∣ D) : Nat.gcd D s = p ^ j := by
  subst hs
  obtain ⟨i, hi, hi'⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right D (p ^ n))
  have h3 : j ≤ i := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1
    (hi' ▸ Nat.dvd_gcd h1 (pow_dvd_pow p hj))
  rw [hi', h3.antisymm (not_lt.1 fun h4 => ?_)]
  exact h2.elim (by lia) fun h2 => h2 ((pow_dvd_pow p h4).trans (hi' ▸ Nat.gcd_dvd_left _ _))

/-- Multiples of `s` as a set of pulses. -/
private theorem card_image_mul {N K s : ℕ} [NeZero N] (hN : N = K * s) {V : Finset ℕ}
    (hV : ∀ v ∈ V, v < K) : (V.image fun v => ((v * s : ℕ) : ZMod N)).card = V.card := by
  have hs : 0 < s := Nat.pos_of_ne_zero fun h => NeZero.ne N (by rw [hN, h, mul_zero])
  refine Finset.card_image_of_injOn fun v hv w hw h => Nat.eq_of_mul_eq_mul_right hs ?_
  exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).1 h)
    (hN ▸ Nat.mul_lt_mul_of_pos_right (hV v hv) hs) (hN ▸ Nat.mul_lt_mul_of_pos_right (hV w hw) hs)

variable {u k q r n s : ℕ} [NeZero (u ^ k * (q ^ 2 * s))] {A : Finset (ZMod (u ^ k * (q ^ 2 * s)))}

/-- Two points of one class modulo `r ^ n` and of two classes modulo `q`: then such pairs, with
greatest common divisor `r ^ j`, exist for each `j ≤ n`. -/
private theorem exists_outer (hq : q.Prime) (hr : r.Prime) (hqr : q < r)
    (hs : s = r ^ n) (hcard : A.card = q * s)
    (hinj : ∀ a ∈ A, ∀ a' ∈ A, a.val % (q ^ 2 * s) = a'.val % (q ^ 2 * s) → a = a')
    {x y : ZMod (u ^ k * (q ^ 2 * s))} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : x.val % s = y.val % s) (hxq : x.val % q ≠ y.val % q) {j : ℕ} (hj : j < n) :
    ∃ a ∈ A, ∃ a' ∈ A, a.val % r ^ j = a'.val % r ^ j ∧
      a.val % r ^ (j + 1) ≠ a'.val % r ^ (j + 1) ∧ a.val % q ≠ a'.val % q := by
  subst hs
  by_contra! hno
  have hcop : Nat.Coprime (r ^ j) q := ((Nat.coprime_primes hr hq).2 hqr.ne').pow_left j
  have hrp (i : ℕ) : 0 < r ^ i := pow_pos hr.pos i
  have e1 : r ^ n = r ^ (j + 1) * r ^ (n - j - 1) := by rw [← pow_add]; congr 1; lia
  have hlt : q ^ 2 * r ^ (n - j - 1) < q * r ^ (n - j) := by
    rw [show n - j = n - j - 1 + 1 by lia, pow_succ, Nat.add_sub_cancel]
    calc q ^ 2 * r ^ (n - j - 1) = q * r ^ (n - j - 1) * q := by ring
      _ < q * r ^ (n - j - 1) * r := Nat.mul_lt_mul_of_pos_left hqr (Nat.mul_pos hq.pos (hrp _))
      _ = _ := by ring
  have hsmall : ∀ c ∈ A, ∀ d ∈ A, c.val % r ^ j = d.val % r ^ j → c.val % q ≠ d.val % q →
      (A.filter fun z => z.val % r ^ j = c.val % r ^ j).card < q * r ^ (n - j) := by
    intro c hc d hd h1 h2
    refine ((Finset.card_le_card fun z hz => ?_).trans (card_class_le_of_injOn hinj
      (d := r ^ (j + 1)) (c := q ^ 2 * r ^ (n - j - 1)) (by rw [e1]; ring)
      (c.val % r ^ (j + 1)))).trans_lt hlt
    obtain ⟨hz, hzc⟩ := Finset.mem_filter.1 hz
    refine Finset.mem_filter.2 ⟨hz, by_contra fun h3 => ?_⟩
    have h4 : c.val % r ^ (j + 1) = d.val % r ^ (j + 1) := by_contra fun h => h2 (hno c hc d hd h1 h)
    exact h2 ((hno z hz c hc hzc h3).symm.trans (hno z hz d hd (hzc.trans h1) (h4 ▸ h3)))
  have hle (t : ℕ) : (A.filter fun z => z.val % r ^ j = t).card ≤ q * r ^ (n - j) := by
    by_contra! h1
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt h1)
    obtain ⟨hcA, rfl⟩ := Finset.mem_filter.1 hc
    refine h1.not_ge ((Finset.card_le_card fun z hz => ?_).trans (card_class_le_of_injOn hinj
      (d := r ^ j * q) (c := q * r ^ (n - j)) (by
        rw [show r ^ n = r ^ j * r ^ (n - j) by rw [← pow_add]; congr 1; lia]; ring)
      (c.val % (r ^ j * q))))
    obtain ⟨hz, hzc⟩ := Finset.mem_filter.1 hz
    exact Finset.mem_filter.2 ⟨hz, (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨hzc,
      by_contra fun h2 => h1.not_gt (hsmall c hcA z hz hzc.symm (Ne.symm h2))⟩⟩
  have hdj : r ^ j ∣ r ^ n := pow_dvd_pow r hj.le
  have h1 := Finset.sum_lt_sum (s := Finset.range (r ^ j)) (fun t _ => hle t)
    ⟨x.val % r ^ j, by simpa using Nat.mod_lt _ (hrp j),
      hsmall x hx y hy (Nat.ModEq.of_dvd hdj hxy) hxq⟩
  rw [← card_eq_sum_class ((hdj.trans (dvd_mul_left _ _)).trans (dvd_mul_left _ _)) A,
    Finset.sum_const, Finset.card_range, smul_eq_mul, hcard, mul_left_comm, ← pow_add,
    Nat.add_sub_cancel' hj.le] at h1
  exact lt_irrefl _ h1

/-- Two points of one class modulo `q * r ^ j` and of two classes modulo `r ^ (j + 1)`, for each
`j < n`. -/
private theorem exists_inner (hq : q.Prime) (hr : r.Prime) (hqr : q < r)
    (hs : s = r ^ n) (hcard : A.card = q * s)
    (hinj : ∀ a ∈ A, ∀ a' ∈ A, a.val % (q ^ 2 * s) = a'.val % (q ^ 2 * s) → a = a')
    {j : ℕ} (hj : j < n) :
    ∃ a ∈ A, ∃ a' ∈ A, a.val % q = a'.val % q ∧ a.val % r ^ j = a'.val % r ^ j ∧
      a.val % r ^ (j + 1) ≠ a'.val % r ^ (j + 1) := by
  subst hs
  by_contra! hno
  have hcop (i : ℕ) : Nat.Coprime q (r ^ i) := ((Nat.coprime_primes hq hr).2 hqr.ne).pow_right i
  have hrp (i : ℕ) : 0 < r ^ i := pow_pos hr.pos i
  have e1 : r ^ n = r ^ (j + 1) * r ^ (n - j - 1) := by rw [← pow_add]; congr 1; lia
  have hle (t : ℕ) : (A.filter fun z => z.val % (q * r ^ j) = t).card ≤ q * r ^ (n - j - 1) := by
    obtain h0 | ⟨c, hc⟩ := (A.filter fun z => z.val % (q * r ^ j) = t).eq_empty_or_nonempty
    · rw [h0]; exact Nat.zero_le _
    obtain ⟨hcA, rfl⟩ := Finset.mem_filter.1 hc
    refine (Finset.card_le_card fun z hz => ?_).trans (card_class_le_of_injOn hinj
      (d := q * r ^ (j + 1)) (c := q * r ^ (n - j - 1)) (by rw [e1]; ring)
      (c.val % (q * r ^ (j + 1))))
    obtain ⟨hz, hzc⟩ := Finset.mem_filter.1 hz
    obtain ⟨h1, h2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul (hcop j)).2 hzc
    exact Finset.mem_filter.2 ⟨hz, (Nat.modEq_and_modEq_iff_modEq_mul (hcop _)).1
      ⟨h1, hno z hz c hcA h1 h2⟩⟩
  have h1 := Finset.sum_le_sum (s := Finset.range (q * r ^ j)) fun t _ => hle t
  rw [← card_eq_sum_class ((mul_dvd_mul (dvd_pow_self q two_ne_zero)
      (pow_dvd_pow r hj.le)).trans (dvd_mul_left _ _)) A,
    Finset.sum_const, Finset.card_range, smul_eq_mul, hcard, e1] at h1
  refine hqr.not_ge (le_of_mul_le_mul_left (a := q * r ^ j * r ^ (n - j - 1)) ?_
    (Nat.mul_pos (Nat.mul_pos hq.pos (hrp _)) (hrp _)))
  calc _ = q * (r ^ (j + 1) * r ^ (n - j - 1)) := by ring
    _ ≤ _ := h1
    _ = _ := by ring

/-- **The size `q · r ^ n` on `u ^ k · (q² · r ^ n)` pulses**, for different primes `u` and `q < r`: all
the nonempty sets with one spectrum of this size have a tiling complement in common. -/
theorem hasCommonComplement_of_card_eq_prime_mul_pow (hs : s = r ^ n) (hu : u.Prime) (hq : q.Prime) (hr : r.Prime)
    (huq : u ≠ q) (hur : u ≠ r) (hqr : q < r) {Λ : Finset (ZMod (u ^ k * (q ^ 2 * s)))}
    (hΛ : Λ.card = q * s) : HasCommonComplement Λ := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hs0 : 0 < s := hs ▸ pow_pos hr.pos n
  have hm0 : 0 < q ^ 2 * s := Nat.mul_pos (pow_pos hq.pos 2) hs0
  have huq' : ¬ u ∣ q := fun h => huq ((Nat.prime_dvd_prime_iff_eq hu hq).1 h)
  have hus : ¬ u ∣ s := fun h => hur ((Nat.prime_dvd_prime_iff_eq hu hr).1 (hu.dvd_of_dvd_pow (hs ▸ h)))
  have hum : ¬ u ∣ q ^ 2 * s := fun h =>
    (hu.dvd_mul.1 h).elim (fun h => huq' (hu.dvd_of_dvd_pow h)) hus
  have huc : ¬ u ∣ q * s := fun h => (hu.dvd_mul.1 h).elim huq' hus
  have hqs : Nat.Coprime q s := hs ▸ ((Nat.coprime_primes hq hr).2 hqr.ne).pow_right n
  have hq2s : Nat.Coprime (q ^ 2) s := hqs.pow_left 2
  have hsm : s ∣ q ^ 2 * s := dvd_mul_left _ _
  have hqm : q ∣ q ^ 2 * s := (dvd_pow_self q two_ne_zero).trans (dvd_mul_right _ _)
  have hcm : q * s ∣ q ^ 2 * s := mul_dvd_mul_right (dvd_pow_self q two_ne_zero) _
  have hmN : q ^ 2 * s ∣ u ^ k * (q ^ 2 * s) := dvd_mul_left _ _
  have hrs {i : ℕ} (hi : i ≤ n) : r ^ i ∣ s := hs ▸ pow_dvd_pow r hi
  have hrm {i : ℕ} (hi : i ≤ n) : r ^ i ∣ q ^ 2 * s := (hrs hi).trans hsm
  have hmod {d : ℕ} (hd : d ∣ q ^ 2 * s) (a a' : ZMod (u ^ k * (q ^ 2 * s))) :
      d ∣ ZMod.val (a - a') ↔ a.val % d = a'.val % d := dvd_val_sub_iff (hd.trans hmN) a a'
  -- the greatest common divisor, prime by prime
  have hgcd (a a' : ZMod (u ^ k * (q ^ 2 * s))) {e j : ℕ} (he : e ≤ 2) (hj : j ≤ n)
      (h1 : a.val % q ^ e = a'.val % q ^ e)
      (h2 : e = 2 ∨ a.val % q ^ (e + 1) ≠ a'.val % q ^ (e + 1))
      (h3 : a.val % r ^ j = a'.val % r ^ j)
      (h4 : j = n ∨ a.val % r ^ (j + 1) ≠ a'.val % r ^ (j + 1)) :
      Nat.gcd (ZMod.val (a - a')) (q ^ 2 * s) = q ^ e * r ^ j := by
    have hqe {i : ℕ} (hi : i ≤ 2) : q ^ i ∣ q ^ 2 * s := (pow_dvd_pow q hi).trans (dvd_mul_right _ _)
    rw [hq2s.gcd_mul, gcd_prime_pow hq rfl he ((hmod (hqe he) a a').2 h1),
      gcd_prime_pow hr hs hj ((hmod (hrm hj) a a').2 h3)]
    · refine or_iff_not_imp_left.2 fun h => ?_
      rw [hmod (hrm (by lia)) a a']
      exact h4.resolve_left h
    · refine or_iff_not_imp_left.2 fun h => ?_
      rw [hmod (hqe (by lia)) a a']
      exact h2.resolve_left h
  have hinj {X Y : Finset (ZMod (u ^ k * (q ^ 2 * s)))} (h : ZMod.IsSpectralPair X Y)
      (hX : X.card = q * s) : ∀ a ∈ X, ∀ a' ∈ X,
        a.val % (q ^ 2 * s) = a'.val % (q ^ 2 * s) → a = a' := fun a ha a' ha' =>
    eq_of_mod_eq_of_not_dvd_card hu hm0 h (hX ▸ huc) ha ha'
  -- equal sums, read modulo `d`
  have hsum (a a' : ZMod (u ^ k * (q ^ 2 * s))) {v v' : ℕ}
      (h : a + ((v * s : ℕ) : ZMod (u ^ k * (q ^ 2 * s))) = a' + ((v' * s : ℕ) : ZMod _)) :
      a.val + v * s ≡ a'.val + v' * s [MOD q ^ 2 * s] := by
    refine Nat.ModEq.of_dvd hmN ((ZMod.natCast_eq_natCast_iff _ _ _).1 ?_)
    rwa [Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hN : u ^ k * (q ^ 2 * s) = u ^ k * q ^ 2 * s := (mul_assoc _ _ _).symm
  by_cases hW : ∀ b ∈ Λ, ∃ b' ∈ Λ, b'.val % (q ^ 2 * s) = (b.val + q * s) % (q ^ 2 * s)
  · -- `Λ` modulo `m` is a union of classes modulo `q s`
    have hV : ∀ v ∈ (Finset.range (u ^ k * q)).image (· * q), v < u ^ k * q ^ 2 := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      rw [pow_two, ← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (Finset.mem_range.1 hi) hq.pos
    refine ⟨((Finset.range (u ^ k * q)).image (· * q)).image fun v => ((v * s : ℕ) : ZMod _),
      fun A hA h => isTiling_of_card_of_inj ?_ ?_⟩
    · rw [card_image_mul hN hV, Finset.card_image_of_injective _
        (fun _ _ h => Nat.eq_of_mul_eq_mul_right hq.pos h), Finset.card_range, h.card_eq, hΛ]
      ring
    have hAc := h.card_eq.trans hΛ
    have hshift : ∀ b ∈ Λ, ∀ t : ℕ, ∃ b' ∈ Λ,
        b'.val ≡ b.val + t * (q * s) [MOD q ^ 2 * s] := by
      intro b hb t
      induction t with
      | zero => exact ⟨b, hb, by rw [zero_mul, add_zero]⟩
      | succ t ih =>
        obtain ⟨b₁, hb₁, h1⟩ := ih
        obtain ⟨b₂, hb₂, h2⟩ := hW b₁ hb₁
        refine ⟨b₂, hb₂, Nat.ModEq.trans h2 ?_⟩
        rw [add_one_mul, ← add_assoc]
        exact h1.add_right _
    -- a frequency with a given residue modulo `q²`
    have hlift : ∀ b ∈ Λ, ∀ y : ℕ, b.val ≡ y [MOD q] → ∃ b' ∈ Λ, b'.val ≡ y [MOD q ^ 2] ∧
        b'.val ≡ b.val [MOD s] := by
      intro b hb y hy
      obtain ⟨z, hz⟩ := (Nat.modEq_iff_dvd).1 hy
      obtain ⟨b', hb', h1⟩ := hshift b hb ((z : ZMod q) * (s : ZMod q)⁻¹).val
      refine ⟨b', hb', (h1.of_dvd (dvd_mul_right _ _)).trans (Nat.modEq_iff_dvd.2 ?_),
        (h1.of_dvd hsm).trans ?_⟩
      · have hs' : (s : ZMod q) ≠ 0 := fun h0 =>
          (hq.coprime_iff_not_dvd.1 hqs) ((ZMod.natCast_eq_zero_iff _ _).1 h0)
        have h2 : (q : ℤ) ∣ z - ((z : ZMod q) * (s : ZMod q)⁻¹).val * s := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hs', sub_self]
        obtain ⟨w, hw⟩ := h2
        refine ⟨w, ?_⟩
        push_cast
        linear_combination hz + (q : ℤ) * hw
      · simp [Nat.ModEq, Nat.add_mod, Nat.mul_mod]
    have hcyc : ∀ d ∈ (q * s).divisors.erase 1,
        ∃ i, cyclotomic (u ^ i * d) ℤ ∣ setMaskPoly A := by
      intro d hd
      obtain ⟨hd1, hd⟩ := Finset.mem_erase.1 hd
      obtain ⟨d1, d2, hd1', hd2, rfl⟩ := Nat.dvd_mul.1 (Nat.dvd_of_mem_divisors hd)
      obtain ⟨f, hf, rfl⟩ := (Nat.dvd_prime_pow hq).1 (hd1'.trans (pow_one q).symm.dvd)
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hr).1 (hs ▸ hd2)
      -- two frequencies that agree modulo `q`
      obtain ⟨b, hb, b', hb', h1, h2, h3⟩ : ∃ b ∈ Λ, ∃ b' ∈ Λ, b.val % q = b'.val % q ∧
          b.val % r ^ (n - i) = b'.val % r ^ (n - i) ∧
          (n - i = n ∨ b.val % r ^ (n - i + 1) ≠ b'.val % r ^ (n - i + 1)) := by
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · obtain ⟨b, hb⟩ := Finset.card_pos.1 (hΛ ▸ Nat.mul_pos hq.pos hs0)
          exact ⟨b, hb, b, hb, rfl, rfl, Or.inl rfl⟩
        · obtain ⟨b, hb, b', hb', h⟩ := exists_inner hq hr hqr hs hΛ (hinj h.symm hΛ)
            (j := n - i) (by lia)
          exact ⟨b, hb, b', hb', h.1, h.2.1, Or.inr h.2.2⟩
      have hr1 {c : ZMod (u ^ k * (q ^ 2 * s))} (hc : c.val ≡ b.val [MOD s]) {l : ℕ} (hl : l ≤ n) :
          c.val % r ^ l = b.val % r ^ l := hc.of_dvd (hrs hl)
      obtain rfl | rfl : f = 0 ∨ f = 1 := by lia
      · obtain ⟨c, hc, hc1, hc2⟩ := hlift b hb b'.val h1
        have hi0 : i ≠ 0 := fun h0 => hd1 (by rw [h0, pow_zero, pow_zero, one_mul])
        refine exists_cyclotomic_dvd_of_gcd_eq hu hum h.symm hc hb' (g := q ^ 2 * r ^ (n - i)) ?_ hd1
          (hgcd _ _ le_rfl (Nat.sub_le _ _) hc1 (Or.inl rfl) ((hr1 hc2 (Nat.sub_le _ _)).trans h2)
            (Or.inr ?_))
        · rw [pow_zero, one_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel hi, ← hs]
        · rw [hr1 hc2 (by lia)]
          exact h3.resolve_left (by lia)
      · obtain ⟨c, hc, hc1, hc2⟩ := hlift b hb (b'.val + q)
          (Nat.ModEq.trans h1 (by simp [Nat.ModEq]))
        refine exists_cyclotomic_dvd_of_gcd_eq hu hum h.symm hc hb' (g := q ^ 1 * r ^ (n - i)) ?_ hd1
          (hgcd _ _ one_le_two (Nat.sub_le _ _) ?_ (Or.inr fun h4 => ?_)
            ((hr1 hc2 (Nat.sub_le _ _)).trans h2) ?_)
        · rw [mul_mul_mul_comm, ← pow_add, ← pow_add, Nat.sub_add_cancel hi, ← hs]
        · rw [pow_one]
          exact (hc1.of_dvd (dvd_pow_self q two_ne_zero)).trans (by simp [Nat.ModEq])
        · have h5 : q ≡ 0 [MOD q ^ 2] :=
            Nat.ModEq.add_left_cancel' b'.val (hc1.symm.trans h4)
          exact (Nat.not_dvd_of_pos_of_lt hq.pos (by
            simpa using Nat.pow_lt_pow_right hq.one_lt one_lt_two)) (Nat.modEq_zero_iff_dvd.1 h5)
        · rcases Nat.eq_zero_or_pos i with h0 | h0
          · exact Or.inl (by lia)
          · rw [hr1 hc2 (by lia)]
            exact h3
    obtain ⟨c, hc⟩ := card_class_modEq hu huc (hcm.trans hmN) hcyc
    have hsurj : Set.SurjOn (fun a : ZMod (u ^ k * (q ^ 2 * s)) => a.val % (q * s)) A
        (Finset.range (q * s)) := by
      intro y hy
      have hy : y < q * s := by simpa using hy
      by_contra h0
      have hy0 : (A.filter fun a => a.val % (q * s) = y).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun a ha h1 => h0 ⟨a, ha, h1⟩
      refine huc (hAc ▸ ?_)
      rw [card_eq_sum_class (hcm.trans hmN) A]
      refine Finset.dvd_sum fun z hz => (ZMod.natCast_eq_zero_iff _ _).1 ?_
      rw [hc z (Finset.mem_range.1 hz), ← hc y hy, hy0, Nat.cast_zero]
    have hAi := Finset.injOn_of_surjOn_of_card_le _ (fun a _ => by
      simpa using Nat.mod_lt _ (Nat.mul_pos hq.pos hs0)) hsurj (by rw [hAc, Finset.card_range])
    intro a ha a' ha' t ht t' ht' he
    obtain ⟨_, hv, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨_, hv', rfl⟩ := Finset.mem_image.1 ht'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hv'
    refine hAi ha ha' ?_
    simpa [Nat.ModEq, mul_assoc] using (hsum _ _ he).of_dvd hcm
  · -- points that agree modulo `s` agree modulo `q`
    set V := (Finset.range (u ^ k) ×ˢ Finset.range q).image fun x : ℕ × ℕ => x.1 * q ^ 2 + x.2
    have hqq : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
    have hV : ∀ v ∈ V, v < u ^ k * q ^ 2 := by
      intro v hv
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨hi, hj⟩ := Finset.mem_product.1 hij
      have hi := Finset.mem_range.1 hi
      have hj := Finset.mem_range.1 hj
      calc i * q ^ 2 + j < i * q ^ 2 + q ^ 2 := by dsimp only at hj; lia
        _ = (i + 1) * q ^ 2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hi
    refine ⟨V.image fun v => ((v * s : ℕ) : ZMod _), fun A hA h => ?_⟩
    have hAc := h.card_eq.trans hΛ
    have hcol : ∀ a ∈ A, ∀ a' ∈ A, a.val % s = a'.val % s → a.val % q = a'.val % q := by
      intro x hx y hy hxy
      by_contra hxq
      refine hW fun b hb => ?_
      have hcyc : ∀ d ∈ (q ^ 2 * s).divisors, ¬ d ∣ q * s →
          ∃ i, cyclotomic (u ^ i * d) ℤ ∣ setMaskPoly Λ := by
        intro d hd hdq
        obtain ⟨d1, d2, hd1, hd2, rfl⟩ := Nat.dvd_mul.1 (Nat.dvd_of_mem_divisors hd)
        obtain ⟨f, hf, rfl⟩ := (Nat.dvd_prime_pow hq).1 hd1
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hr).1 (hs ▸ hd2)
        obtain rfl : f = 2 := by
          by_contra hf2
          exact hdq (mul_dvd_mul ((pow_dvd_pow q (by lia : f ≤ 1)).trans (by rw [pow_one])) hd2)
        obtain ⟨a, ha, a', ha', h1, h2, h3⟩ : ∃ a ∈ A, ∃ a' ∈ A,
            a.val % r ^ (n - i) = a'.val % r ^ (n - i) ∧
            (n - i = n ∨ a.val % r ^ (n - i + 1) ≠ a'.val % r ^ (n - i + 1)) ∧
            a.val % q ≠ a'.val % q := by
          rcases Nat.eq_zero_or_pos i with rfl | hi0
          · exact ⟨x, hx, y, hy, by rwa [Nat.sub_zero, ← hs], Or.inl rfl, hxq⟩
          · obtain ⟨a, ha, a', ha', h1, h2, h3⟩ := exists_outer hq hr hqr hs hAc (hinj h hAc) hx hy
              hxy hxq (j := n - i) (by lia)
            exact ⟨a, ha, a', ha', h1, Or.inr h2, h3⟩
        refine exists_cyclotomic_dvd_of_gcd_eq hu hum h ha ha' (g := q ^ 0 * r ^ (n - i)) ?_
          (fun h0 => hq.one_lt.ne' (Nat.dvd_one.1 (h0 ▸ (dvd_pow_self q two_ne_zero).trans
            (dvd_mul_right _ _)))) (hgcd _ _ (Nat.zero_le _) (Nat.sub_le _ _) (by simp [Nat.mod_one])
              (Or.inr (by simpa using h3)) h1 h2)
        rw [pow_zero, one_mul, mul_left_comm, ← pow_add, Nat.sub_add_cancel hi, ← hs]
      have h1 := card_class_shift_modEq hu hum hmN hcm hcyc
        ((b.val + q * s) % (q ^ 2 * s))
      have h2 : (Λ.filter fun a => (a.val + q * s) % (q ^ 2 * s) =
          (b.val + q * s) % (q ^ 2 * s)) = {b} := by
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨hb, rfl⟩, fun a ha => ?_⟩
        obtain ⟨ha, h3⟩ := Finset.mem_filter.1 ha
        exact hinj h.symm hΛ a ha b hb (Nat.ModEq.add_right_cancel' _ h3)
      rw [h2, Finset.card_singleton] at h1
      by_contra! h3
      rw [Finset.filter_eq_empty_iff.2 fun a ha => h3 a ha] at h1
      have : Fact u.Prime := ⟨hu⟩
      simp at h1
    refine isTiling_of_card_of_inj ?_ ?_
    · rw [card_image_mul hN hV, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range,
        Finset.card_range, hAc]
      · ring
      rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' he
      have hj : j < q ^ 2 := (Finset.mem_range.1 (Finset.mem_product.1 hij).2).trans_le hqq
      have hj' : j' < q ^ 2 := (Finset.mem_range.1 (Finset.mem_product.1 hij').2).trans_le hqq
      dsimp only at he
      have h1 : j = j' := by
        have := congrArg (· % q ^ 2) he
        simpa [Nat.add_mod, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] using this
      subst h1
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hq.pos 2) (Nat.add_right_cancel he)) rfl
    · intro a ha a' ha' t ht t' ht' he
      obtain ⟨_, hv, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨_, hv', rfl⟩ := Finset.mem_image.1 ht'
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨⟨i', j'⟩, hij', rfl⟩ := Finset.mem_image.1 hv'
      have hj : j < q := Finset.mem_range.1 (Finset.mem_product.1 hij).2
      have hj' : j' < q := Finset.mem_range.1 (Finset.mem_product.1 hij').2
      have h0 := hsum _ _ he
      dsimp only at h0
      have h1 : a.val ≡ a'.val [MOD s] := by simpa [Nat.ModEq] using h0.of_dvd hsm
      have h2 : a.val ≡ a'.val [MOD q] := hcol a ha a' ha' h1
      have h3 : i * q ^ 2 + j ≡ i' * q ^ 2 + j' [MOD q] :=
        Nat.ModEq.cancel_right_of_coprime hqs (h2.add_left_cancel (h0.of_dvd hqm))
      have h4 : j = j' := by
        refine Nat.ModEq.eq_of_lt_of_lt ?_ hj hj'
        simpa [Nat.ModEq, Nat.add_mod, pow_two, ← mul_assoc] using h3
      subst h4
      have h5 : a.val ≡ a'.val [MOD q ^ 2] := by
        refine Nat.ModEq.add_right_cancel ?_ (h0.of_dvd (dvd_mul_right _ _))
        refine Nat.ModEq.mul_right _ (Nat.ModEq.add_right _ ?_)
        simp [Nat.ModEq]
      exact hinj h hAc a ha a' ha' ((Nat.modEq_and_modEq_iff_modEq_mul hq2s).1 ⟨h5, h1⟩)

end Saturated

end TilingCanons
