module

public import KnownResultsPaperLib.Algebra.SchurRing.CyclicCoprime
public import KnownResultsPaperLib.Algebra.SchurRing.PrimePowerMap

/-!
# Dense Schur rings over a cyclic group: free basic sets

A basic set is *free* when it is not a union of cosets of a subgroup of prime order
(`Algebra.SchurRing.IsFreeAt`). **In a dense Schur ring over a finite cyclic group, if the basic set
of `x` is free and `p ^ 2` divides the order of `x`, the basic set of `x ^ p` is free**, except
perhaps for `p = 2` when the order of `x` is 8 times an odd number
(`Algebra.SchurRing.IsFreeAt.pow_prime`).

**Source.** K. H. Leung and S. H. Man, "On Schur rings over cyclic groups, II", J. Algebra 183
(1996) 273–285, Propositions 1.4 and 2.5, pp. 274–276, and Lemma 3.2, p. 281. The Lean rests on
PaperLib's Schur rings (`PaperLib/Algebra/SchurRing/`, release v4.36.0; PaperLib is AI-written and
agent-reviewed).
-/

@[expose] public section

open Finset

namespace Algebra.SchurRing

variable {F G : Type*} [Field F] [CommGroup G]

/-- An automorphism that multiplies `x` by `w` and fixes `w` acts on `x` by powers of `w`. -/
theorem mulAut_pow_apply {σ : MulAut G} {x w : G} (hx : σ x = w * x) (hw : σ w = w) (n : ℕ) :
    (σ ^ n) x = w ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, hw, hx, pow_succ, mul_assoc]

/-- An automorphism that multiplies `x` by `w` fixes `w` if `w ^ m = 1` and `m ^ 2` divides the
order of `x`. -/
theorem mulAut_fixed [Finite G] [IsCyclic G] {σ : MulAut G} {x w : G} (hx : σ x = w * x) {m : ℕ}
    (hw : w ^ m = 1) (hm : m * m ∣ orderOf x) : σ w = w := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (orderOf_pos x).ne' (by simpa using hm)
  have h2 : w ∈ Subgroup.zpowers (x ^ m) := by
    rw [IsCyclic.mem_zpowers_iff_orderOf_dvd, orderOf_pow_of_dvd hm0 ((dvd_mul_right m m).trans hm)]
    exact (orderOf_dvd_of_pow_eq_one hw).trans (Nat.dvd_div_of_mul_dvd hm)
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp h2
  rw [map_zpow, map_pow, hx, mul_pow, hw, one_mul]

theorem mulAut_pow_mem_basicSet (A : SchurRing F G) {x : G} {σ : MulAut G}
    (hσ : ∀ y, σ y ∈ A.basicSet x ↔ y ∈ A.basicSet x) (n : ℕ) : (σ ^ n) x ∈ A.basicSet x := by
  induction n with
  | zero => exact A.mem_basicSet_self x
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply]
    exact (hσ _).mpr ih

variable [CharZero F] [Finite G] [IsCyclic G]

/-- Multiplying `x` by `w` keeps its order if `w ^ m = 1` and `m ^ 2` divides this order. -/
theorem orderOf_mul_eq_of_pow_eq_one {x w : G} {m : ℕ} (hw : w ^ m = 1)
    (hm : m * m ∣ orderOf x) : orderOf (w * x) = orderOf x := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (orderOf_pos x).ne' (by simpa using hm)
  have h1 : w ∈ Subgroup.zpowers (x ^ m) := by
    rw [IsCyclic.mem_zpowers_iff_orderOf_dvd, orderOf_pow_of_dvd hm0 ((dvd_mul_right m m).trans hm)]
    exact (orderOf_dvd_of_pow_eq_one hw).trans (Nat.dvd_div_of_mul_dvd hm)
  have h2 : w ∈ Subgroup.zpowers (w * x) := by
    refine Subgroup.zpowers_le.mpr ?_ h1
    have h3 := Subgroup.pow_mem _ (Subgroup.mem_zpowers (w * x)) m
    rwa [mul_pow, hw, one_mul] at h3
  refine Nat.dvd_antisymm ?_ ?_ <;> rw [← IsCyclic.mem_zpowers_iff_orderOf_dvd]
  · exact Subgroup.mul_mem _ (Subgroup.zpowers_le.mpr
      (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) m) h1) (Subgroup.mem_zpowers x)
  · exact (Subgroup.mul_mem_cancel_left _ h2).mp (Subgroup.mem_zpowers _)

/-- One element `z ≠ 1` with `z ^ q = 1` and `z * x` in the basic set of `x` is enough for this
basic set to be periodic at `q`. -/
theorem isPeriodicAt_of_mem {A : SchurRing F G} {q : ℕ} (hq : q.Prime) {x z : G}
    (hq2 : q * q ∣ orderOf x) (hz : z ^ q = 1) (hz1 : z ≠ 1) (hmem : z * x ∈ A.basicSet x) :
    A.IsPeriodicAt q x := by
  intro y hy
  obtain ⟨σ, hσx, hσ⟩ := A.exists_mulAut_of_mem_basicSet hmem
    (orderOf_mul_eq_of_pow_eq_one hz hq2).symm
  have hyz : y ∈ Subgroup.zpowers z := by
    rw [IsCyclic.mem_zpowers_iff_orderOf_dvd, orderOf_eq_prime hz hz1 (hp := ⟨hq⟩)]
    exact orderOf_dvd_of_pow_eq_one hy
  obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp (mem_powers_iff_mem_zpowers.mpr hyz)
  have h1 := A.mulAut_pow_mem_basicSet hσ n
  rwa [mulAut_pow_apply hσx (mulAut_fixed hσx hz hq2)] at h1

omit [CharZero F] [Finite G] [IsCyclic G] in
/-- If the basic set of `x` is periodic at a prime `q` that divides the order of `x`, so does its
square. -/
theorem IsPeriodicAt.sq_dvd {A : SchurRing F G} (hA : A.IsDense) {q : ℕ} (hq : q.Prime) {x : G}
    (h0 : orderOf x ≠ 0) (hqx : q ∣ orderOf x) (hper : A.IsPeriodicAt q x) : q * q ∣ orderOf x := by
  obtain ⟨m, hm⟩ := hqx
  by_contra hne
  have hqm : ¬ q ∣ m := fun h => hne (hm ▸ Nat.mul_dvd_mul_left q h)
  obtain ⟨j, -, hj⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((hq.coprime_iff_not_dvd.mpr hqm).symm) hq.one_lt
  have hj' : (q : ℤ) ∣ 1 - m * j := by
    have h1 : m * j ≡ 1 [MOD q] := by rw [Nat.ModEq, hj, Nat.mod_eq_of_lt hq.one_lt]
    exact_mod_cast (Nat.modEq_iff_dvd.mp h1)
  have hone : ∀ i : ℤ, (q : ℤ) ∣ i → x ^ ((m : ℤ) * i) = 1 := by
    rintro _ ⟨i, rfl⟩
    rw [← mul_assoc, zpow_mul, show (m : ℤ) * q = (orderOf x : ℕ) by rw [hm]; push_cast; ring,
      zpow_natCast, pow_orderOf_eq_one, one_zpow]
  have h1 : (x ^ (-(m * j : ℤ))) ^ q = 1 := by
    rw [← zpow_natCast, ← zpow_mul, show -(m * j : ℤ) * q = m * (-j * q) by ring]
    exact hone _ (dvd_mul_left _ _)
  have h2 := A.orderOf_eq_of_mem_basicSet hA (hper _ h1)
  have h3 : (x ^ (-(m * j : ℤ)) * x) ^ m = 1 := by
    rw [← zpow_add_one, ← zpow_natCast, ← zpow_mul, show (-(m * j : ℤ) + 1) * m = m * (1 - m * j)
      by ring]
    exact hone _ hj'
  have h4 := orderOf_dvd_of_pow_eq_one h3
  rw [h2, hm] at h4
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => h0 (by rw [hm, h, mul_zero])
  have h5 := Nat.le_of_dvd hm0 h4
  nlinarith [hq.two_le]

/-- The basic set of `x` is free: not a union of cosets of a subgroup of prime order. -/
def IsFreeAt (A : SchurRing F G) (x : G) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ orderOf x → ¬ A.IsPeriodicAt q x

/-- If the basic set of `x` is not periodic at a prime `p` with `p ^ 2` dividing the order of `x`,
the basic set of `x ^ p` holds only `p`-th powers of elements of that of `x`. -/
theorem exists_pow_eq_of_mem_basicSet_pow {A : SchurRing F G} {p : ℕ}
    (hp : p.Prime) {x : G} (hp2 : p * p ∣ orderOf x) (hper : ¬ A.IsPeriodicAt p x) {w : G}
    (hw : w ∈ A.basicSet (x ^ p)) : ∃ y ∈ A.basicSet x, y ^ p = w := by
  classical
  have hset := A.isASet_card_pow_ne_zero hp (A.isASet_basicSet x)
  have hx : x ^ p ∈ {g | ¬ p ∣ #{y ∈ A.basicSet x | y ^ p = g}} := by
    have h1 : ({y ∈ A.basicSet x | y ^ p = x ^ p} : Finset G) = {x} := by
      refine eq_singleton_iff_unique_mem.mpr
        ⟨mem_filter.mpr ⟨A.mem_basicSet_self x, rfl⟩, fun y hy => ?_⟩
      obtain ⟨hy, hyp⟩ := mem_filter.mp hy
      by_contra hne
      refine hper (isPeriodicAt_of_mem hp hp2 (z := y * x⁻¹) ?_ ?_ ?_)
      · rw [mul_pow, inv_pow, hyp, mul_inv_cancel]
      · exact fun h => hne (mul_inv_eq_one.mp h)
      · rwa [inv_mul_cancel_right]
    simp only [Set.mem_ofPred_eq, h1, card_singleton, Nat.dvd_one]
    exact hp.ne_one
  have h2 := hset _ hx hw
  simp only [Set.mem_ofPred_eq] at h2
  obtain ⟨y, hy⟩ := card_ne_zero.mp fun h => h2 (h ▸ dvd_zero p)
  exact ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩

omit [CharZero F] in
/-- Let an automorphism `σ` keep the basic set of `x` and multiply `x` by `v`, with `z = v ^ q` and
`z ^ q = 1`. If `q ^ 3` divides the order of `x` (16 for `q = 2`), then `z * x` is in this basic
set. -/
theorem mul_mem_basicSet_of_pow_eq (A : SchurRing F G) {q : ℕ} (hq : q.Prime) {x v z : G}
    {σ : MulAut G} (hσ : ∀ y, σ y ∈ A.basicSet x ↔ y ∈ A.basicSet x) (hv : σ x = v * x)
    (hvz : v ^ q = z) (hzq : z ^ q = 1) (h3 : q * (q * q) ∣ orderOf x)
    (hexc : q = 2 → 16 ∣ orderOf x) : z * x ∈ A.basicSet x := by
  have hmem := A.mulAut_pow_mem_basicSet hσ q
  obtain ⟨c, hc⟩ : ∃ c : ℕ, v = x ^ (q * c) ∧ (q = 2 → 2 ∣ c) := by
    have hvo : v ^ (q * q) = 1 := by rw [pow_mul, hvz, hzq]
    obtain ⟨d, hd, hd2⟩ : ∃ d : ℕ, (q * d) * (q * q) ∣ orderOf x ∧ (q = 2 → 2 ∣ d) := by
      by_cases h2 : q = 2
      · subst h2
        exact ⟨2, hexc rfl, fun _ => dvd_rfl⟩
      · exact ⟨1, by rwa [mul_one], fun h => absurd h h2⟩
    have hd0 : q * d ≠ 0 := by
      intro h
      rw [h, zero_mul] at hd
      exact (orderOf_pos x).ne' (Nat.eq_zero_of_zero_dvd hd)
    have h4 : v ∈ Subgroup.zpowers (x ^ (q * d)) := by
      rw [IsCyclic.mem_zpowers_iff_orderOf_dvd, orderOf_pow_of_dvd hd0
        ((dvd_mul_right _ _).trans hd)]
      exact (orderOf_dvd_of_pow_eq_one hvo).trans (Nat.dvd_div_of_mul_dvd hd)
    obtain ⟨i, hi⟩ := Submonoid.mem_powers_iff _ _ |>.mp (mem_powers_iff_mem_zpowers.mpr h4)
    exact ⟨d * i, by rw [← hi, ← pow_mul, mul_assoc], fun h => (hd2 h).mul_right i⟩
  obtain ⟨hc, hc2⟩ := hc
  have hσv : σ v = z ^ c * v := by
    conv_lhs => rw [hc, map_pow, hv, mul_pow, ← hc, pow_mul, hvz]
  have hσz : σ z = z := by
    rw [← hvz, map_pow, hσv, mul_pow, ← pow_mul, mul_comm c q, pow_mul, hzq, one_pow, one_mul]
  have hn : ∀ n : ℕ, (σ ^ n) x = z ^ (c * ∑ i ∈ range n, i) * v ^ n * x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_mul, map_pow, map_pow, hσz, hσv, hv,
        sum_range_succ, mul_add, pow_add, mul_pow, ← pow_mul, pow_succ]
      simp only [mul_assoc]
  rw [hn, hvz] at hmem
  have h5 : q ∣ c * ∑ i ∈ range q, i := by
    rcases hq.eq_two_or_odd' with h2 | hodd
    · exact (h2 ▸ hc2 h2 : q ∣ c).mul_right _
    · refine Dvd.dvd.mul_left ?_ c
      have h6 : q ∣ (∑ i ∈ range q, i) * 2 := by
        rw [sum_range_id_mul_two]
        exact dvd_mul_right _ _
      exact (Nat.Coprime.dvd_of_dvd_mul_right (Nat.coprime_two_right.mpr hodd) h6)
  obtain ⟨e, he⟩ := h5
  rwa [he, pow_mul, hzq, one_pow, one_mul] at hmem

/-- If the basic set of `u` has an element `y` with `y ^ p = z * u ^ p`, where `z ^ p = 1` and
`z ≠ 1`, and `p ^ 3` divides the order of `u` (16 for `p = 2`), this basic set is periodic at `p`. -/
theorem isPeriodicAt_of_pow_eq {A : SchurRing F G} {p : ℕ} (hp : p.Prime) {u y z : G}
    (hy : y ∈ A.basicSet u) (hyz : y ^ p = z * u ^ p) (hz : z ^ p = 1) (hz1 : z ≠ 1)
    (h3 : p * (p * p) ∣ orderOf u) (h16 : p = 2 → 16 ∣ orderOf u) : A.IsPeriodicAt p u := by
  have hyu : (y * u⁻¹) ^ p = z := by rw [mul_pow, inv_pow, hyz, mul_inv_cancel_right]
  have hzo : orderOf z = p := orderOf_eq_prime hz hz1 (hp := ⟨hp⟩)
  have hoy : orderOf u = orderOf y := by
    have hv : y * u⁻¹ ∈ Subgroup.zpowers (u ^ p) := by
      rw [IsCyclic.mem_zpowers_iff_orderOf_dvd,
        orderOf_pow_of_dvd hp.ne_zero ((dvd_mul_right _ _).trans h3)]
      exact (orderOf_dvd_of_pow_eq_one (by rw [pow_mul, hyu, hz])).trans
        (Nat.dvd_div_of_mul_dvd h3)
    have hzy : z ∈ Subgroup.zpowers y := by
      have h5 : z ∈ Subgroup.zpowers (u ^ (p * p)) := by
        rw [IsCyclic.mem_zpowers_iff_orderOf_dvd, hzo, orderOf_pow_of_dvd
          (mul_ne_zero hp.ne_zero hp.ne_zero) ((dvd_mul_left _ _).trans h3)]
        exact Nat.dvd_div_of_mul_dvd (by rwa [mul_comm])
      have h6 : u ^ (p * p) = y ^ (p * p) := by
        rw [pow_mul, pow_mul, hyz, mul_pow, hz, one_mul]
      rw [h6] at h5
      exact Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers y) _) h5
    have hupy : u ^ p ∈ Subgroup.zpowers y := by
      have h5 := Subgroup.pow_mem _ (Subgroup.mem_zpowers y) p
      rw [hyz] at h5
      exact (Subgroup.mul_mem_cancel_left _ hzy).mp h5
    refine Nat.dvd_antisymm ?_ ?_ <;> rw [← IsCyclic.mem_zpowers_iff_orderOf_dvd]
    · have h5 := Subgroup.zpowers_le.mpr hupy hv
      rw [← Subgroup.inv_mem_iff]
      exact (Subgroup.mul_mem_cancel_left _ (Subgroup.mem_zpowers y)).mp h5
    · have h5 := Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers u) p) hv
      exact (Subgroup.mul_mem_cancel_right _
        (Subgroup.inv_mem _ (Subgroup.mem_zpowers u))).mp h5
  obtain ⟨σ, hσu, hσ⟩ := A.exists_mulAut_of_mem_basicSet hy hoy
  have h5 := A.mul_mem_basicSet_of_pow_eq hp hσ (v := y * u⁻¹)
    (by rw [hσu, inv_mul_cancel_right]) hyu hz h3 h16
  exact isPeriodicAt_of_mem hp ((dvd_mul_left _ _).trans h3) hz hz1 h5

/-- If the basic set of `x` is free and `p ^ 2` divides the order of `x`, that of `x ^ p` is not
periodic at the prime `q`, unless `q = p = 2` and the order of `x` is 8 times an odd number. -/
theorem IsFreeAt.not_isPeriodicAt_pow {A : SchurRing F G} (hA : A.IsDense) {p : ℕ} (hp : p.Prime)
    {x : G} (hp2 : p * p ∣ orderOf x) (hfree : A.IsFreeAt x) {q : ℕ} (hq : q.Prime)
    (hqo : q ∣ orderOf (x ^ p)) (hexc : q = p → p = 2 → 8 ∣ orderOf x → 16 ∣ orderOf x) :
    ¬ A.IsPeriodicAt q (x ^ p) := by
  intro hper
  have hpx : p ∣ orderOf x := (dvd_mul_right p p).trans hp2
  have ho : orderOf (x ^ p) = orderOf x / p := orderOf_pow_of_dvd hp.ne_zero hpx
  have hqq := hper.sq_dvd hA hq (orderOf_pos _).ne' hqo
  have hqx : q ∣ orderOf x := hqo.trans (ho ▸ Nat.div_dvd_of_dvd hpx)
  -- an element `z` of order `q`, and an automorphism `σ` with `(σ x) ^ p = z * x ^ p`
  obtain ⟨z, hz⟩ : ∃ z : G, orderOf z = q :=
    ⟨x ^ (orderOf x / q), by
      rw [orderOf_pow_of_dvd (Nat.div_pos (Nat.le_of_dvd (orderOf_pos x) hqx) hq.pos).ne'
        (Nat.div_dvd_of_dvd hqx), Nat.div_div_self hqx (orderOf_pos x).ne']⟩
  have hzq : z ^ q = 1 := hz ▸ pow_orderOf_eq_one z
  have hz1 : z ≠ 1 := fun h => hq.one_lt.ne' (by rw [← hz, h, orderOf_one])
  obtain ⟨y, hy, hyz⟩ := exists_pow_eq_of_mem_basicSet_pow hp hp2 (hfree p hp hpx) (hper z hzq)
  obtain ⟨σ, rfl, hσ⟩ := A.exists_mulAut_of_mem_basicSet hy
    (A.orderOf_eq_of_mem_basicSet hA hy).symm
  obtain ⟨v, hv⟩ : ∃ v, σ x = v * x := ⟨σ x * x⁻¹, by rw [inv_mul_cancel_right]⟩
  have hvz : v ^ p = z := by
    rw [hv, mul_pow] at hyz
    exact mul_right_cancel hyz
  have hmul : p * orderOf (x ^ p) = orderOf x := by rw [ho, Nat.mul_div_cancel' hpx]
  have hqq' : q * q ∣ orderOf x := hqq.trans (hmul ▸ dvd_mul_left _ _)
  refine hfree q hq hqx (isPeriodicAt_of_mem hq hqq' hzq hz1 ?_)
  have hmem := A.mulAut_pow_mem_basicSet hσ p
  rcases eq_or_ne q p with rfl | hqp
  · exact A.mul_mem_basicSet_of_pow_eq hq hσ hv hvz hzq (hmul ▸ Nat.mul_dvd_mul_left q hqq)
      fun h2 => hexc rfl h2 (by subst h2; exact hmul ▸ Nat.mul_dvd_mul_left 2 hqq)
  · -- `v ^ (p * q) = 1`, and the square of `p * q` divides the order of `x`
    have h3 : v ^ (p * q) = 1 := by rw [pow_mul, hvz, hzq]
    have h4 : (p * q) * (p * q) ∣ orderOf x := by
      rw [mul_mul_mul_comm]
      have h5 : p.Coprime q := (Nat.coprime_primes hp hq).mpr hqp.symm
      exact ((h5.mul_right h5).mul_left (h5.mul_right h5)).mul_dvd_of_dvd_of_dvd hp2 hqq'
    rwa [mulAut_pow_apply hv (mulAut_fixed hv h3 h4), hvz] at hmem

/-- **If the basic set of `x` is free and `p ^ 2` divides the order of `x`, that of `x ^ p` is
free**, unless `p = 2` and the order of `x` is 8 times an odd number. -/
theorem IsFreeAt.pow_prime {A : SchurRing F G} (hA : A.IsDense) {p : ℕ} (hp : p.Prime) {x : G}
    (hp2 : p * p ∣ orderOf x) (hfree : A.IsFreeAt x)
    (hexc : p = 2 → 8 ∣ orderOf x → 16 ∣ orderOf x) : A.IsFreeAt (x ^ p) :=
  fun _ hq hqo => hfree.not_isPeriodicAt_pow hA hp hp2 hq hqo fun _ => hexc

end Algebra.SchurRing
