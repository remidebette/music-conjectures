module

public import KnownResultsPaperLib.Algebra.SchurRing.CyclicCharacter
public import PaperLib.Algebra.SchurRing.Traditional

/-!
# Dense Schur rings over a cyclic group: wedge products

Let a Schur ring over a finite cyclic group have every subgroup as a union of basic sets. **If the
basic set of a generator is a union of cosets of a subgroup of prime order, the ring is a wedge
product** (`Algebra.SchurRing.isWedgeProduct_of_not_isFreeAt`). For the largest prime `p` with this
property, every basic set outside the subgroup of index `p` is a union of cosets of the subgroup of
order `p`.

The step from a generator to the other elements multiplies two basic sets whose products all have an
order `t` prime to `n / t`, where `n` is the order of the group
(`Algebra.SchurRing.not_dvd_div_orderOf_mul`), and takes character sums.

**Source.** K. H. Leung and S. H. Man, "On Schur rings over cyclic groups, II", J. Algebra 183
(1996) 273–285, Lemma 3.3 and Theorem 3.4, pp. 281–282. The Lean rests on PaperLib's Schur rings
(`PaperLib/Algebra/SchurRing/`, release v4.36.0; PaperLib is AI-written and agent-reviewed).
-/

@[expose] public section

open Finset

namespace Algebra.SchurRing

variable {F G : Type*} [Field F] [CommGroup G]

section Orders

/-- Let the orders of `a` and `b` divide `m`. If for every prime `q` whose square divides `m`, the
prime `q` divides exactly one of `m / orderOf a` and `m / orderOf b`, or neither of the two orders,
then the order of `a * b` and its quotient in `m` have no common prime factor. -/
theorem not_dvd_div_orderOf_mul {m : ℕ} {a b : G} (ha : orderOf a ∣ m)
    (hb : orderOf b ∣ m)
    (h : ∀ q : ℕ, q.Prime → q * q ∣ m →
      (q ∣ m / orderOf a ∧ ¬ q ∣ m / orderOf b) ∨ (¬ q ∣ m / orderOf a ∧ q ∣ m / orderOf b) ∨
        (¬ q ∣ orderOf a ∧ ¬ q ∣ orderOf b)) {q : ℕ} (hq : q.Prime) (hqo : q ∣ orderOf (a * b)) :
    ¬ q ∣ m / orderOf (a * b) := by
  intro hqm
  have hab : orderOf (a * b) ∣ m := (Commute.all a b).orderOf_mul_dvd_lcm.trans (Nat.lcm_dvd ha hb)
  have hq2 : q * q ∣ m := by
    rw [← Nat.div_mul_cancel hab]
    exact mul_dvd_mul hqm hqo
  have hqm' : q ∣ m := (dvd_mul_right q q).trans hq2
  -- `q` divides `m / orderOf g` exactly when the `m / q`-th power of `g` is `1`
  have key : ∀ g : G, orderOf g ∣ m → (q ∣ m / orderOf g ↔ g ^ (m / q) = 1) := by
    intro g hg
    rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_div_iff_mul_dvd hg, Nat.dvd_div_iff_mul_dvd hqm',
      mul_comm]
  have h1 := (key _ hab).mp hqm
  rw [mul_pow] at h1
  rcases h q hq hq2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [(key a ha).mp h2, one_mul] at h1
    exact h3 ((key b hb).mpr h1)
  · rw [(key b hb).mp h3, mul_one] at h1
    exact h2 ((key a ha).mpr h1)
  · rcases (hq.dvd_mul.mp (hqo.trans ((Commute.all a b).orderOf_mul_dvd_mul_orderOf))) with h4 | h4
    · exact h2 h4
    · exact h3 h4

variable [Finite G] [IsCyclic G]

omit [Finite G] in
/-- The automorphisms of a cyclic group commute. -/
theorem mulAut_comm_apply (σ τ : MulAut G) (x : G) : σ (τ x) = τ (σ x) := by
  obtain ⟨m, hm⟩ := MonoidHom.map_cyclic (σ : G →* G)
  replace hm : ∀ w, σ w = w ^ m := hm
  rw [hm, hm, map_zpow]

omit [IsCyclic G] in
/-- There is an element of each order dividing that of `x`. -/
theorem exists_orderOf_eq {x : G} {d : ℕ} (hd : d ∣ orderOf x) : ∃ y : G, orderOf y = d := by
  have h0 : orderOf x / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (orderOf_pos x) hd)
    (Nat.pos_of_dvd_of_pos hd (orderOf_pos x))).ne'
  exact ⟨x ^ (orderOf x / d), by
    rw [orderOf_pow_of_dvd h0 (Nat.div_dvd_of_dvd hd), Nat.div_div_self hd (orderOf_pos x).ne']⟩

/-- An element whose order has no common prime factor with its quotient in the order of `x` is a
factor of an image of `x`, with a cofactor of coprime order. -/
theorem exists_mul_eq_mulAut {x g : G} (hg : orderOf g ∣ orderOf x)
    (h : ∀ q : ℕ, q.Prime → q ∣ orderOf g → ¬ q ∣ orderOf x / orderOf g) :
    ∃ (k : G) (τ : MulAut G), (orderOf g).Coprime (orderOf k) ∧ g * k = τ x := by
  obtain ⟨k, hk⟩ := exists_orderOf_eq (Nat.div_dvd_of_dvd hg)
  have hcop : (orderOf g).Coprime (orderOf k) := by
    rw [hk]
    exact Nat.Coprime.symm (Nat.coprime_of_dvd fun q hq h1 h2 => h q hq h2 h1)
  have ho : orderOf (g * k) = orderOf x := by
    rw [(Commute.all g k).orderOf_mul_eq_mul_orderOf_of_coprime hcop, hk, Nat.mul_div_cancel' hg]
  obtain ⟨τ, hτ⟩ := IsCyclic.exists_mulAut_apply_eq ho.symm
  exact ⟨k, τ, hcop, hτ.symm⟩

end Orders

variable [CharZero F] [Finite G] [IsCyclic G]

/-- Being periodic at `q` depends only on the order of the element. -/
theorem IsPeriodicAt.congr {A : SchurRing F G} {q : ℕ} {x y : G} (hper : A.IsPeriodicAt q x)
    (h : orderOf x = orderOf y) : A.IsPeriodicAt q y := by
  obtain ⟨τ, rfl⟩ := IsCyclic.exists_mulAut_apply_eq h
  intro z hz
  have h1 := (A.mulAut_mem_basicSet_iff τ).mpr (hper (τ⁻¹ z) (by rw [← map_pow, hz, map_one]))
  rwa [map_mul, MulAut.apply_inv_self] at h1

/-- Being free depends only on the order of the element. -/
theorem IsFreeAt.congr {A : SchurRing F G} {x y : G} (hfree : A.IsFreeAt x)
    (h : orderOf x = orderOf y) : A.IsFreeAt y :=
  fun q hq hqy hper => hfree q hq (h ▸ hqy) (hper.congr h.symm)

/-- If the basic set of `x` is free, so is that of `x ^ d`, when `d` is odd and all its prime
factors divide `orderOf x / d`. -/
theorem IsFreeAt.pow_of_dvd {A : SchurRing F G} (hA : A.IsDense) {x : G} (hfree : A.IsFreeAt x) :
    ∀ d : ℕ, d ∣ orderOf x → (∀ q : ℕ, q.Prime → q ∣ d → q ≠ 2 ∧ q ∣ orderOf x / d) →
      A.IsFreeAt (x ^ d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd hdq
    rcases eq_or_ne d 1 with rfl | hd1
    · rwa [pow_one]
    obtain ⟨q, hq, e, rfl⟩ := Nat.exists_prime_and_dvd hd1
    have ho := (orderOf_pos x).ne'
    have he0 : e ≠ 0 := by
      rintro rfl
      rw [mul_zero, zero_dvd_iff] at hd
      exact ho hd
    have he : e ∣ orderOf x := (dvd_mul_left e q).trans hd
    have h1 : orderOf x / e = q * (orderOf x / (q * e)) := by
      obtain ⟨c, hc⟩ := hd
      rw [hc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (mul_ne_zero hq.ne_zero he0)),
        mul_right_comm, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero he0)]
    have h2 := ih e (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero he0) hq.one_lt) he fun r hr hre =>
      ⟨(hdq r hr (hre.mul_left q)).1, h1 ▸ (hdq r hr (hre.mul_left q)).2.mul_left q⟩
    rw [mul_comm, pow_mul]
    refine h2.pow_prime hA hq ?_ fun h => absurd h (hdq q hq (dvd_mul_right q e)).1
    rw [orderOf_pow_of_dvd he0 he, h1]
    exact Nat.mul_dvd_mul_left q (hdq q hq (dvd_mul_right q e)).2

/-- The product of the primes of a set, each of them dividing `k` with its square. -/
theorem prod_primes_mul_self_dvd {s : Finset ℕ} {k : ℕ} (hs : ∀ q ∈ s, q.Prime ∧ q * q ∣ k) :
    (∏ q ∈ s, q) * ∏ q ∈ s, q ∣ k := by
  rw [← prod_mul_distrib]
  refine Finset.prod_dvd_of_isRelPrime (fun a ha b hb hab => ?_) fun q hq => (hs q hq).2
  have h := (Nat.coprime_primes (hs a ha).1 (hs b hb).1).mpr hab
  exact ((h.mul_right h).mul_left (h.mul_right h)) |> Nat.coprime_iff_isRelPrime.mp

theorem prime_dvd_prod_primes {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) {r : ℕ} (hr : r.Prime) :
    r ∣ ∏ q ∈ s, q ↔ r ∈ s := by
  rw [hr.prime.dvd_finsetProd_iff]
  exact ⟨fun ⟨q, hq, h⟩ => (Nat.prime_dvd_prime_iff_eq hr (hs q hq)).mp h ▸ hq,
    fun h => ⟨r, h, dvd_rfl⟩⟩

/-- **From the basic set of `u * v` to that of a power**, when all the primes of the order of
`u * v` still divide the order of this power. -/
theorem IsPeriodicAt.pow_of_support {A : SchurRing F G} (hA : A.IsDense) {p r : ℕ} (hp : p.Prime)
    {u v : G} (hv : orderOf v = p ^ r) (hr : r ≠ 0) (hu : A.IsFreeAt u)
    (hlt : ∀ q : ℕ, q.Prime → q ∣ orderOf u → p < q) (hper : A.IsPeriodicAt p (u * v)) {d : ℕ}
    (hd : d ∣ orderOf u) (hsupp : ∀ q : ℕ, q.Prime → q ∣ orderOf u → q ∣ orderOf u / d) :
    A.IsPeriodicAt p ((u * v) ^ d) := by
  classical
  obtain ⟨χ, hχ⟩ := IsCyclic.exists_injective_complex G
  have hpu : ¬ p ∣ orderOf u := fun h => (hlt p hp h).false
  have hcop : (orderOf u).Coprime (orderOf v) := by
    rw [hv]
    exact ((hp.coprime_iff_not_dvd.mpr hpu).pow_left r).symm
  have hk0 := (orderOf_pos u).ne'
  have ho : orderOf (u * v) = orderOf u * p ^ r := by
    rw [(Commute.all u v).orderOf_mul_eq_mul_orderOf_of_coprime hcop, hv]
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hk0 (zero_dvd_iff.mp hd)
  have hdm : d ∣ orderOf (u * v) := ho ▸ hd.mul_right _
  have hpd : ¬ p ∣ d := fun h => hpu (h.trans hd)
  have hppos : 0 < p ^ r := pow_pos hp.pos r
  -- the primes that the order of the power keeps in full
  let s : Finset ℕ := {q ∈ (orderOf u).primeFactors | q * q ∣ orderOf u ∧ ¬ q ∣ d}
  let e := ∏ q ∈ s, q
  have hs : ∀ q ∈ s, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
  have hee : e * e ∣ orderOf u :=
    prod_primes_mul_self_dvd fun q hq => ⟨hs q hq, (mem_filter.mp hq).2.1⟩
  have he : e ∣ orderOf u := (dvd_mul_right e e).trans hee
  have he0 : e ≠ 0 := prod_ne_zero_iff.mpr fun q hq => (hs q hq).ne_zero
  have hz : A.IsFreeAt (u ^ e) := hu.pow_of_dvd hA e he fun q hq hqe =>
    ⟨((hp.two_le.trans_lt (hlt q hq (hqe.trans he))).ne'), hqe.trans (Nat.dvd_div_of_mul_dvd hee)⟩
  have hoz : orderOf (u * v) / orderOf (u ^ e) = e * p ^ r := by
    rw [orderOf_pow_of_dvd he0 he, ho]
    obtain ⟨c, hc⟩ := he
    have hc0 : 0 < c := Nat.pos_of_ne_zero fun h => hk0 (by rw [hc, h, mul_zero])
    rw [hc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero he0), mul_right_comm,
      Nat.mul_div_cancel _ hc0]
  have hoy : orderOf (u * v) / orderOf ((u * v) ^ d) = d := by
    rw [orderOf_pow_of_dvd hd0 hdm, Nat.div_div_self hdm (orderOf_pos _).ne']
  have hzm : orderOf (u ^ e) ∣ orderOf (u * v) := (orderOf_pow_dvd e).trans (ho ▸ dvd_mul_right _ _)
  -- each product of elements of the two basic sets has a periodic basic set
  have hzero : A.charSum χ (u ^ e) * A.charSum χ ((u * v) ^ d) = 0 := by
    refine A.charSum_mul_eq_zero fun a ha b hb => ?_
    have hoa := A.orderOf_eq_of_mem_basicSet hA ha
    have hob := A.orderOf_eq_of_mem_basicSet hA hb
    have hgood : ∀ q : ℕ, q.Prime → q ∣ orderOf (a * b) →
        ¬ q ∣ orderOf (u * v) / orderOf (a * b) := by
      intro q hq hqo
      refine not_dvd_div_orderOf_mul (hoa ▸ hzm) (hob ▸ orderOf_pow_dvd d)
        (fun q hq hq2 => ?_) hq hqo
      rw [hoa, hob, hoz, hoy]
      by_cases hqp : q = p
      · exact Or.inl ⟨hqp ▸ (dvd_pow_self p hr).mul_left e, hqp ▸ hpd⟩
      have hqp' : q.Coprime (p ^ r) := ((Nat.coprime_primes hq hp).mpr hqp).pow_right r
      by_cases hqd : q ∣ d
      · refine Or.inr (Or.inl ⟨fun h => ?_, hqd⟩)
        have h1 := (prime_dvd_prod_primes hs hq).mp (hqp'.dvd_of_dvd_mul_right h)
        exact (mem_filter.mp h1).2.2 hqd
      · refine Or.inl ⟨((prime_dvd_prod_primes hs hq).mpr ?_).mul_right _, hqd⟩
        have h2 : q * q ∣ orderOf u :=
          (hqp'.mul_left hqp').dvd_of_dvd_mul_right (ho ▸ hq2)
        exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
          ⟨hq, (dvd_mul_right q q).trans h2, hk0⟩, h2, hqd⟩
    have hab : orderOf (a * b) ∣ orderOf (u * v) := (Commute.all a b).orderOf_mul_dvd_lcm.trans
      (Nat.lcm_dvd (hoa ▸ hzm) (hob ▸ orderOf_pow_dvd d))
    obtain ⟨k, τ, hk, hτ⟩ := exists_mul_eq_mulAut hab hgood
    have hpab : p ∣ orderOf (a * b) := by
      -- `b` has order divisible by `p ^ r`, and `a` has order prime to `p`
      have h1 : p ∣ orderOf b := by
        rw [hob, orderOf_pow_of_dvd hd0 hdm, ho, Nat.mul_div_right_comm hd]
        exact (dvd_pow_self p hr).mul_left _
      have h2 : orderOf b ∣ orderOf (a * b) * orderOf a := by
        have h3 := (Commute.all (a * b) a⁻¹).orderOf_mul_dvd_mul_orderOf
        rwa [mul_inv_cancel_comm, orderOf_inv] at h3
      exact (hp.dvd_mul.mp (h1.trans h2)).resolve_right fun h =>
        hpu ((hoa ▸ h).trans (orderOf_pow_dvd e))
    exact (IsPeriodicAt.of_mul_coprime hA hk hpab
      (hτ ▸ hper.congr (MulEquiv.orderOf_eq τ _).symm)).charSum_eq_zero hA hχ hp hpab
  have hy0 := (mul_eq_zero.mp hzero).resolve_left (hz.charSum_ne_zero hA hχ)
  have hnot : ¬ A.IsFreeAt ((u * v) ^ d) := fun h => h.charSum_ne_zero hA hχ hy0
  simp only [IsFreeAt, not_forall, not_not] at hnot
  obtain ⟨q, hq, hqo, hqper⟩ := hnot
  by_cases hqp : q = p
  · exact hqp ▸ hqper
  -- another prime would make the basic set of `u ^ d` periodic
  exfalso
  have hfree : A.IsFreeAt (u ^ d) := hu.pow_of_dvd hA d hd fun q hq hqd =>
    ⟨(hp.two_le.trans_lt (hlt q hq (hqd.trans hd))).ne', hsupp q hq (hqd.trans hd)⟩
  have hcop' : (orderOf (u ^ d)).Coprime (orderOf (v ^ d)) :=
    Nat.Coprime.of_dvd (orderOf_pow_dvd d) (orderOf_pow_dvd d) hcop
  rw [mul_pow] at hqo hqper
  have hqu : q ∣ orderOf (u ^ d) := by
    rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime hcop'] at hqo
    refine (hq.dvd_mul.mp hqo).resolve_right fun h => hqp ?_
    have h1 := h.trans (orderOf_pow_dvd d)
    rw [hv] at h1
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h1)
  exact hfree q hq hqu (hqper.of_mul_coprime hA hcop' hqu)

/-- **From the basic set of `u * v` to those of the elements whose order has the same power of
`p`**. Here the order of `v` is a power of the prime `p`, that of `u` has only larger prime factors,
and the basic set of `u` is free. -/
theorem IsPeriodicAt.of_not_dvd_div {A : SchurRing F G} (hA : A.IsDense) {p r : ℕ} (hp : p.Prime)
    {u v : G} (hv : orderOf v = p ^ r) (hr : r ≠ 0) (hu : A.IsFreeAt u)
    (hlt : ∀ q : ℕ, q.Prime → q ∣ orderOf u → p < q) (hper : A.IsPeriodicAt p (u * v)) {y : G}
    (hy : orderOf y ∣ orderOf (u * v)) (hpy : ¬ p ∣ orderOf (u * v) / orderOf y) :
    A.IsPeriodicAt p y := by
  classical
  have hpu : ¬ p ∣ orderOf u := fun h => (hlt p hp h).false
  have hcop : (orderOf u).Coprime (orderOf v) := by
    rw [hv]
    exact ((hp.coprime_iff_not_dvd.mpr hpu).pow_left r).symm
  have ho : orderOf (u * v) = orderOf u * p ^ r := by
    rw [(Commute.all u v).orderOf_mul_eq_mul_orderOf_of_coprime hcop, hv]
  have hpuv : p ∣ orderOf (u * v) := ho ▸ (dvd_pow_self p hr).mul_left _
  have hpoy : p ∣ orderOf y := by
    have h := hpuv
    rw [← Nat.div_mul_cancel hy] at h
    exact (hp.dvd_mul.mp h).resolve_left hpy
  -- multiply `y` by an element whose order is the product of the missing primes
  let s : Finset ℕ := {q ∈ (orderOf u).primeFactors | ¬ q ∣ orderOf y}
  have hs : ∀ q ∈ s, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
  have hc : ∏ q ∈ s, q ∣ orderOf u :=
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)
  obtain ⟨w, hw⟩ := exists_orderOf_eq hc
  have hcop' : (orderOf y).Coprime (orderOf w) := by
    rw [hw]
    exact Nat.Coprime.prod_right fun q hq =>
      ((hs q hq).coprime_iff_not_dvd.mpr (mem_filter.mp hq).2).symm
  have hyw : orderOf (y * w) = orderOf y * ∏ q ∈ s, q := by
    rw [(Commute.all y w).orderOf_mul_eq_mul_orderOf_of_coprime hcop', hw]
  have hywd : orderOf (y * w) ∣ orderOf (u * v) := by
    rw [hyw, ← hw]
    exact hcop'.mul_dvd_of_dvd_of_dvd hy (hw ▸ hc.trans (ho ▸ dvd_mul_right _ _))
  refine IsPeriodicAt.of_mul_coprime hA hcop' hpoy (x := y) (y := w) ?_
  -- the product has the order of a power of `u * v`
  obtain ⟨d, hd⟩ := hywd
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact (orderOf_pos (u * v)).ne' (by rw [hd, mul_zero])
  have hdm : d ∣ orderOf (u * v) := hd ▸ dvd_mul_left _ _
  have hpd : ¬ p ∣ d := by
    intro h
    refine hpy (h.trans ?_)
    rw [hd, hyw, mul_assoc, Nat.mul_div_cancel_left _ (orderOf_pos y)]
    exact dvd_mul_left _ _
  have hdu : d ∣ orderOf u :=
    (((hp.coprime_iff_not_dvd.mpr hpd).symm).pow_right r).dvd_of_dvd_mul_right (ho ▸ hdm)
  have hod : orderOf ((u * v) ^ d) = orderOf (y * w) := by
    rw [orderOf_pow_of_dvd hd0 hdm]
    exact Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hd0) hd
  refine (IsPeriodicAt.pow_of_support hA hp hv hr hu hlt hper hdu fun q hq hqu => ?_).congr hod
  have h1 : q ∣ orderOf (y * w) := by
    rw [hyw]
    by_cases h : q ∣ orderOf y
    · exact h.mul_right _
    · exact ((prime_dvd_prod_primes hs hq).mpr (mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hq, hqu, (orderOf_pos u).ne'⟩, h⟩)).mul_left _
  rw [← hod, orderOf_pow_of_dvd hd0 hdm, ho, Nat.mul_div_right_comm hdu] at h1
  refine (hq.dvd_mul.mp h1).resolve_right fun h => ?_
  exact (hlt q hq hqu).ne' ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/-- An element is a product of elements of coprime orders, for a factorisation of its order. -/
theorem exists_mul_of_orderOf_eq_mul {x : G} {a b : ℕ} (h : orderOf x = a * b)
    (hab : a.Coprime b) : ∃ y z : G, orderOf y = a ∧ orderOf z = b ∧ y * z = x := by
  obtain ⟨y, hy⟩ := exists_orderOf_eq (h ▸ dvd_mul_right a b : a ∣ orderOf x)
  obtain ⟨z, hz⟩ := exists_orderOf_eq (h ▸ dvd_mul_left b a : b ∣ orderOf x)
  have ho : orderOf (y * z) = orderOf x := by
    rw [(Commute.all y z).orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [hy, hz]), hy, hz, h]
  obtain ⟨τ, hτ⟩ := IsCyclic.exists_mulAut_apply_eq ho
  exact ⟨τ y, τ z, by rw [MulEquiv.orderOf_eq, hy], by rw [MulEquiv.orderOf_eq, hz],
    by rw [← map_mul, hτ]⟩

/-- Every number is a product of a number with only prime factors larger than `p`, a power of `p`
and a number with only smaller prime factors. -/
theorem exists_split_at_prime (p : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ∃ m r l : ℕ, n = m * p ^ r * l ∧ (∀ q : ℕ, q.Prime → q ∣ m → p < q) ∧
      ∀ q : ℕ, q.Prime → q ∣ l → q < p := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => exact ⟨1, 0, 1, by simp, fun q hq h => absurd (Nat.dvd_one.mp h) hq.ne_one,
      fun q hq h => absurd (Nat.dvd_one.mp h) hq.ne_one⟩
  | prime q hq =>
    have key : ∀ s : ℕ, s.Prime → s ∣ 1 → False := fun s hs h => hs.ne_one (Nat.dvd_one.mp h)
    rcases lt_trichotomy q p with h | h | h
    · exact ⟨1, 0, q, by simp, fun s hs h' => (key s hs h').elim, fun s hs h' =>
        (Nat.prime_dvd_prime_iff_eq hs hq).mp h' ▸ h⟩
    · exact ⟨1, 1, 1, by simp [h], fun s hs h' => (key s hs h').elim,
        fun s hs h' => (key s hs h').elim⟩
    · exact ⟨q, 0, 1, by simp, fun s hs h' => (Nat.prime_dvd_prime_iff_eq hs hq).mp h' ▸ h,
        fun s hs h' => (key s hs h').elim⟩
  | mul a b iha ihb =>
    obtain ⟨m, r, l, ha, h1, h2⟩ := iha (left_ne_zero_of_mul hn)
    obtain ⟨m', r', l', hb, h3, h4⟩ := ihb (right_ne_zero_of_mul hn)
    refine ⟨m * m', r + r', l * l', by rw [ha, hb, pow_add]; ring, fun q hq h => ?_,
      fun q hq h => ?_⟩
    · exact (hq.dvd_mul.mp h).elim (h1 q hq) (h3 q hq)
    · exact (hq.dvd_mul.mp h).elim (h2 q hq) (h4 q hq)

/-- **If the basic set of `x` is not free, let `p` be the largest prime at which it is periodic.**
Then the basic set of every element whose order divides that of `x`, with the same power of `p`, is
periodic at `p`. -/
theorem IsPeriodicAt.of_max {A : SchurRing F G} (hA : A.IsDense) {p : ℕ} (hp : p.Prime) {x : G}
    (hpx : p ∣ orderOf x) (hper : A.IsPeriodicAt p x)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ orderOf x → A.IsPeriodicAt q x → q ≤ p) {y : G}
    (hy : orderOf y ∣ orderOf x) (hpy : ¬ p ∣ orderOf x / orderOf y) : A.IsPeriodicAt p y := by
  obtain ⟨m, r, l, ho, hm, hl⟩ := exists_split_at_prime p (orderOf_pos x).ne'
  have hn := (orderOf_pos x).ne'
  have hl0 : l ≠ 0 := fun h => hn (by rw [ho, h, mul_zero])
  have hpm : ¬ p ∣ m := fun h => (hm p hp h).false
  have hpl : ¬ p ∣ l := fun h => (hl p hp h).false
  have hmp : m.Coprime (p ^ r) := ((hp.coprime_iff_not_dvd.mpr hpm).pow_left r).symm
  have hmpl : (m * p ^ r).Coprime l := by
    refine Nat.coprime_of_dvd fun q hq h1 h2 => ?_
    rcases hq.dvd_mul.mp h1 with h | h
    · exact ((hm q hq h).trans (hl q hq h2)).false
    · exact hpl ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h) ▸ h2)
  have hp2 := hper.sq_dvd hA hp hn hpx
  have hp2r : p * p ∣ p ^ r := by
    have h1 : (p * p).Coprime l :=
      (hp.coprime_iff_not_dvd.mpr hpl).mul_left (hp.coprime_iff_not_dvd.mpr hpl)
    have h2 : (p * p).Coprime m :=
      (hp.coprime_iff_not_dvd.mpr hpm).mul_left (hp.coprime_iff_not_dvd.mpr hpm)
    exact h2.dvd_of_dvd_mul_left (h1.dvd_of_dvd_mul_right (ho ▸ hp2))
  have hr : r ≠ 0 := by
    rintro rfl
    exact hp.one_lt.ne' (Nat.eq_one_of_mul_eq_one_left (Nat.dvd_one.mp hp2r))
  obtain ⟨x₁, x₂, hx₁, hx₂, hx⟩ := exists_mul_of_orderOf_eq_mul ho hmpl
  obtain ⟨u, v, hu, hv, huv⟩ := exists_mul_of_orderOf_eq_mul hx₁ hmp
  -- the factor of `x` of order `m` has a free basic set
  have hufree : A.IsFreeAt u := by
    intro q hq hqu hqper
    have hqm : q ∣ m := hu ▸ hqu
    have hq2 := hqper.sq_dvd hA hq (orderOf_pos u).ne' hqu
    obtain ⟨w, hw⟩ := exists_orderOf_eq (x := x) (d := p ^ r * l)
      ⟨m, by rw [ho]; ring⟩
    have hcop : (orderOf u).Coprime (orderOf w) := by
      rw [hu, hw]
      exact hmp.mul_right (hmpl.coprime_dvd_left (dvd_mul_right _ _))
    have h1 := hqper.mul_coprime hA hq hcop hq2 (by
      rw [hw]
      refine ZMod.coprime_totient_of_lt hq (mul_ne_zero (pow_ne_zero r hp.ne_zero) hl0)
        fun s hs h => ?_
      rcases hs.dvd_mul.mp h with h | h
      · exact (Nat.prime_dvd_prime_iff_eq hs hp).mp (hs.dvd_of_dvd_pow h) ▸ hm q hq hqm
      · exact (hl s hs h).trans (hm q hq hqm))
    have h2 : orderOf (u * w) = orderOf x := by
      rw [(Commute.all u w).orderOf_mul_eq_mul_orderOf_of_coprime hcop, hu, hw, ho, mul_assoc]
    exact absurd (hmax q hq (ho ▸ (hqm.mul_right _).mul_right _) (h1.congr h2))
      (not_le.mpr (hm q hq hqm))
  have hpx₁ : A.IsPeriodicAt p (u * v) := by
    rw [huv]
    refine IsPeriodicAt.of_mul_coprime hA (by rw [hx₁, hx₂]; exact hmpl)
      (hx₁ ▸ (dvd_pow_self p hr).mul_left m) (y := x₂) (hx ▸ hper)
  -- split `y` in the same way
  have hyo : orderOf y = (orderOf y).gcd (m * p ^ r) * (orderOf y).gcd l := by
    rw [← hmpl.gcd_mul, Nat.gcd_eq_left (ho ▸ hy)]
  have hcop : ((orderOf y).gcd (m * p ^ r)).Coprime ((orderOf y).gcd l) :=
    (hmpl.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
  have ha := Nat.gcd_dvd_right (orderOf y) (m * p ^ r)
  have hb := Nat.gcd_dvd_right (orderOf y) l
  have ha0 : 0 < (orderOf y).gcd (m * p ^ r) := Nat.gcd_pos_of_pos_left _ (orderOf_pos y)
  have hb0 : 0 < (orderOf y).gcd l := Nat.gcd_pos_of_pos_left _ (orderOf_pos y)
  have hpa : ¬ p ∣ m * p ^ r / (orderOf y).gcd (m * p ^ r) := by
    intro h
    refine hpy (h.trans ⟨l / (orderOf y).gcd l, ?_⟩)
    rw [ho, ← Nat.mul_div_mul_comm ha hb, ← hyo]
  obtain ⟨y₁, y₂, hy₁, hy₂, hy₁₂⟩ := exists_mul_of_orderOf_eq_mul hyo hcop
  have huvo : orderOf (u * v) = m * p ^ r := by rw [huv, hx₁]
  have h1 : A.IsPeriodicAt p y₁ := by
    refine IsPeriodicAt.of_not_dvd_div hA hp hv hr hufree (fun q hq h => hm q hq (hu ▸ h)) hpx₁
      ?_ ?_
    · rw [hy₁, huvo]
      exact ha
    · rw [hy₁, huvo]
      exact hpa
  have hp2a : p * p ∣ orderOf y₁ := by
    have h2 : (p * p).Coprime (m * p ^ r / (orderOf y).gcd (m * p ^ r)) :=
      (hp.coprime_iff_not_dvd.mpr hpa).mul_left (hp.coprime_iff_not_dvd.mpr hpa)
    refine h2.dvd_of_dvd_mul_left ?_
    rw [hy₁, Nat.div_mul_cancel ha]
    exact hp2r.mul_left m
  rw [← hy₁₂]
  refine h1.mul_coprime hA hp (by rwa [hy₁, hy₂]) hp2a ?_
  rw [hy₂]
  exact ZMod.coprime_totient_of_lt hp hb0.ne' fun q hq h => hl q hq (h.trans hb)

/-- **A dense Schur ring over a finite cyclic group is a wedge product if the basic set of a
generator is not free.** -/
theorem isWedgeProduct_of_not_isFreeAt {A : SchurRing F G} (hA : A.IsDense) {x : G}
    (hx : ∀ y : G, y ∈ Subgroup.zpowers x) (hfree : ¬ A.IsFreeAt x) : A.IsWedgeProduct := by
  classical
  have hn := (orderOf_pos x).ne'
  let s : Finset ℕ := {q ∈ (orderOf x).primeFactors | A.IsPeriodicAt q x}
  have hs : s.Nonempty := by
    simp only [IsFreeAt, not_forall, not_not] at hfree
    obtain ⟨q, hq, hqx, hper⟩ := hfree
    exact ⟨q, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqx, hn⟩, hper⟩⟩
  obtain ⟨p, hps, hmax⟩ := s.exists_max_image (fun q => q) hs
  obtain ⟨hpx, hper⟩ := mem_filter.mp hps
  have hp := Nat.prime_of_mem_primeFactors hpx
  replace hpx := Nat.dvd_of_mem_primeFactors hpx
  have hp2 := hper.sq_dvd hA hp hn hpx
  have hord : ∀ y : G, orderOf y ∣ orderOf x := fun y => orderOf_dvd_of_mem_zpowers (hx y)
  obtain ⟨z, hz⟩ := exists_orderOf_eq hpx
  refine ⟨(powMonoidHom p).ker, (powMonoidHom (orderOf x / p)).ker, ?_, ?_, ?_, inferInstance,
    hA _, hA _, ?_⟩
  · intro h
    have h1 : z ∈ (powMonoidHom p : G →* G).ker := by
      rw [MonoidHom.mem_ker, powMonoidHom_apply, ← hz, pow_orderOf_eq_one]
    rw [h, Subgroup.mem_bot] at h1
    rw [h1, orderOf_one] at hz
    exact hp.one_lt.ne hz
  · intro w hw
    rw [MonoidHom.mem_ker, powMonoidHom_apply] at hw ⊢
    obtain ⟨c, hc⟩ := Nat.dvd_div_of_mul_dvd hp2
    rw [hc, pow_mul, hw, one_pow]
  · intro h
    have h1 : x ∈ (powMonoidHom (orderOf x / p) : G →* G).ker := h ▸ Subgroup.mem_top x
    rw [MonoidHom.mem_ker, powMonoidHom_apply, ← orderOf_dvd_iff_pow_eq_one] at h1
    have h2 := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (orderOf_pos x) hpx) hp.pos) h1
    exact absurd (Nat.div_lt_self (orderOf_pos x) hp.one_lt) (not_lt.mpr h2)
  · intro y hy w hw
    rw [MonoidHom.mem_ker, powMonoidHom_apply] at hy hw
    rw [mul_comm]
    refine hper.of_max hA hp hpx (fun q hq hqx hq' => hmax q (mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hq, hqx, hn⟩, hq'⟩)) (hord y) (fun h => hy ?_) w hw
    rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_div_iff_mul_dvd hpx, mul_comm,
      ← Nat.dvd_div_iff_mul_dvd (hord y)]
    exact h

end Algebra.SchurRing
