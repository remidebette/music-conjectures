module

public import KnownResultsPaperLib.Algebra.SchurRing.CyclicDense
public import Mathlib.FieldTheory.Finite.Basic
public import PaperLib.Algebra.SchurRing.BasicExt

/-!
# Dense Schur rings over a cyclic group: elements of coprime orders

Let `x` and `y` be elements of coprime orders of a finite commutative group with a Schur ring for
which every subgroup is a union of basic sets. An element `x' * y'` of the basic set of `x * y`, with
`x'` in the subgroup of `x` and `y'` in that of `y`, has `x'` in the basic set of `x`
(`Algebra.SchurRing.mem_basicSet_of_mul_mem_of_coprime`). So an automorphism that keeps the basic set
of `x * y` keeps that of `x`.

A basic set is *periodic* for a prime `q` when it is a union of cosets of the group of the elements
of order dividing `q` (`Algebra.SchurRing.IsPeriodicAt`). When `q` divides the order of `x`, the
basic set of `x` is periodic if that of `x * y` is (`IsPeriodicAt.of_mul_coprime`). The converse holds
over a cyclic group when `q ^ 2` divides the order of `x` and `q` is prime to the number of units
modulo the order of `y` (`IsPeriodicAt.mul_coprime`).

**Source.** K. H. Leung and S. H. Man, "On Schur rings over cyclic groups, II", J. Algebra 183
(1996) 273–285, Proposition 3.1, pp. 280–281. The Lean rests on PaperLib's Schur rings
(`PaperLib/Algebra/SchurRing/`, release v4.36.0; PaperLib is AI-written and agent-reviewed).
-/

@[expose] public section

open scoped Pointwise

/-- In a finite cyclic group, the subgroup of `x` holds the elements whose order divides that of
`x`. -/
theorem IsCyclic.mem_zpowers_iff_orderOf_dvd {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]
    {x y : G} : y ∈ Subgroup.zpowers x ↔ orderOf y ∣ orderOf x := by
  rw [← Subgroup.zpowers_le, IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers, Nat.card_zpowers]

/-- An automorphism of a finite cyclic group sends an element to one of its powers. -/
theorem IsCyclic.mulAut_mem_zpowers {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]
    (σ : MulAut G) (x : G) : σ x ∈ Subgroup.zpowers x := by
  rw [IsCyclic.mem_zpowers_iff_orderOf_dvd, MulEquiv.orderOf_eq]

namespace Algebra.SchurRing

variable {F G : Type*} [Field F] [CharZero F] [CommGroup G]

/-- The subgroups of two elements of coprime orders meet in `1`. -/
theorem eq_one_of_mem_zpowers_of_coprime {x y z : G} (h : (orderOf x).Coprime (orderOf y))
    (hx : z ∈ Subgroup.zpowers x) (hy : z ∈ Subgroup.zpowers y) : z = 1 := by
  have h1 := Nat.dvd_gcd (orderOf_dvd_of_mem_zpowers hx) (orderOf_dvd_of_mem_zpowers hy)
  rw [h.gcd_eq_one, Nat.dvd_one] at h1
  exact orderOf_eq_one_iff.mp h1

/-- **The part in the subgroup of `x` of an element of the basic set of `x * y`** is in the basic set
of `x`, for `x` and `y` of coprime orders. -/
theorem mem_basicSet_of_mul_mem_of_coprime (A : SchurRing F G) (hA : A.IsDense) {x y x' y' : G}
    (h : (orderOf x).Coprime (orderOf y)) (hx' : x' ∈ Subgroup.zpowers x)
    (hy' : y' ∈ Subgroup.zpowers y) (hmem : x' * y' ∈ A.basicSet (x * y)) :
    x' ∈ A.basicSet x := by
  have h1 : A.IsASet ((A.basicSet x : Set G) * (Subgroup.zpowers y : Set G)) :=
    A.isASet_mul_set (A.isASet_basicSet x) (hA (Subgroup.zpowers y))
  obtain ⟨a, ha, c, hc, hac⟩ := h1 (x * y)
    (Set.mul_mem_mul (A.mem_basicSet_self x) (Subgroup.mem_zpowers y)) hmem
  have hax : a ∈ Subgroup.zpowers x := hA (Subgroup.zpowers x) x (Subgroup.mem_zpowers x) ha
  have h2 : x' * a⁻¹ = 1 := by
    refine eq_one_of_mem_zpowers_of_coprime h (Subgroup.mul_mem _ hx' (Subgroup.inv_mem _ hax)) ?_
    have h3 : x' * a⁻¹ = c * y'⁻¹ := by
      rw [mul_inv_eq_iff_eq_mul, mul_right_comm, eq_mul_inv_iff_mul_eq, ← hac]
      exact mul_comm a c
    rw [h3]
    exact Subgroup.mul_mem _ hc (Subgroup.inv_mem _ hy')
  rw [mul_inv_eq_one.mp h2]
  exact ha

variable [Finite G]

/-- An automorphism that keeps the basic set of `x * y` keeps that of `x`, for `x` and `y` of coprime
orders. -/
theorem mulAut_mem_basicSet_of_coprime [IsCyclic G] (A : SchurRing F G) (hA : A.IsDense) {x y : G}
    (h : (orderOf x).Coprime (orderOf y)) {σ : MulAut G} (hσ : σ (x * y) ∈ A.basicSet (x * y)) :
    σ x ∈ A.basicSet x := by
  refine A.mem_basicSet_of_mul_mem_of_coprime hA h (IsCyclic.mulAut_mem_zpowers σ x)
    (IsCyclic.mulAut_mem_zpowers σ y) ?_
  rwa [← map_mul]

/-- The basic set of `x` is a union of cosets of the group of the elements of order dividing `q`. -/
def IsPeriodicAt (A : SchurRing F G) (q : ℕ) (x : G) : Prop :=
  ∀ z : G, z ^ q = 1 → z * x ∈ A.basicSet x

/-- If the basic set of `x * y` is periodic for `q`, so is that of `x`, when `q` divides the order of
`x` and is prime to that of `y`. -/
theorem IsPeriodicAt.of_mul_coprime [IsCyclic G] {A : SchurRing F G} (hA : A.IsDense) {q : ℕ}
    {x y : G} (h : (orderOf x).Coprime (orderOf y)) (hq : q ∣ orderOf x)
    (hper : A.IsPeriodicAt q (x * y)) : A.IsPeriodicAt q x := by
  intro z hz
  have hzx : z ∈ Subgroup.zpowers x := by
    rw [IsCyclic.mem_zpowers_iff_orderOf_dvd]
    exact (orderOf_dvd_of_pow_eq_one hz).trans hq
  refine A.mem_basicSet_of_mul_mem_of_coprime hA h
    (Subgroup.mul_mem _ hzx (Subgroup.mem_zpowers x)) (Subgroup.mem_zpowers y) ?_
  rw [mul_assoc]
  exact hper z hz

omit [Finite G] in
/-- A product over two coprime orders determines its factors. -/
theorem eq_of_mul_eq_mul_of_coprime {x y a a' c c' : G} (h : (orderOf x).Coprime (orderOf y))
    (ha : a ∈ Subgroup.zpowers x) (ha' : a' ∈ Subgroup.zpowers x) (hc : c ∈ Subgroup.zpowers y)
    (hc' : c' ∈ Subgroup.zpowers y) (e : a * c = a' * c') : a = a' := by
  have h1 : a * a'⁻¹ = c' * c⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul, mul_right_comm, eq_mul_inv_iff_mul_eq, e, mul_comm]
  exact mul_inv_eq_one.mp (eq_one_of_mem_zpowers_of_coprime h
    (Subgroup.mul_mem _ ha (Subgroup.inv_mem _ ha'))
    (h1 ▸ Subgroup.mul_mem _ hc' (Subgroup.inv_mem _ hc)))

/-- If the basic set of `x` is periodic for a prime `q`, so is that of `x * y`, when `q ^ 2` divides
the order of `x`, the orders are coprime and `q` is prime to the number of units modulo the order of
`y`. -/
theorem IsPeriodicAt.mul_coprime [IsCyclic G] {A : SchurRing F G} (hA : A.IsDense) {q : ℕ}
    (hq : q.Prime) {x y : G} (h : (orderOf x).Coprime (orderOf y)) (hq2 : q * q ∣ orderOf x)
    (hqy : q.Coprime (orderOf y).totient) (hper : A.IsPeriodicAt q x) :
    A.IsPeriodicAt q (x * y) := by
  intro z hz
  set k := (orderOf y).totient
  -- `z` is the `k`-th power of an element `w` whose `q`-th power is `1`
  obtain ⟨w, hw, rfl⟩ : ∃ w : G, w ^ q = 1 ∧ w ^ k = z := by
    obtain ⟨i, -, hi⟩ := Nat.exists_mul_mod_eq_one_of_coprime hqy.symm hq.one_lt
    refine ⟨z ^ i, by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow], ?_⟩
    have h1 : i * k ≡ 1 [MOD q] := by rw [mul_comm, Nat.ModEq, hi, Nat.mod_eq_of_lt hq.one_lt]
    rw [← pow_mul, pow_eq_pow_of_modEq h1 hz, pow_one]
  -- an automorphism that keeps the basic set of `x * y` and sends `x` to `w * x`
  have hwx : w ∈ Subgroup.zpowers x := by
    rw [IsCyclic.mem_zpowers_iff_orderOf_dvd]
    exact (orderOf_dvd_of_pow_eq_one hw).trans ((dvd_mul_right q q).trans hq2)
  have h1 : A.IsASet ((A.basicSet (x * y) : Set G) * (Subgroup.zpowers y : Set G)) :=
    A.isASet_mul_set (A.isASet_basicSet _) (hA (Subgroup.zpowers y))
  obtain ⟨a, ha, c, hc, hac⟩ := h1 x ⟨x * y, A.mem_basicSet_self _, y⁻¹,
    Subgroup.inv_mem _ (Subgroup.mem_zpowers y), mul_inv_cancel_right x y⟩ (hper w hw)
  obtain ⟨σ, rfl, hσ⟩ := A.exists_mulAut_of_mem_basicSet ha
    (A.orderOf_eq_of_mem_basicSet hA ha).symm
  have hσx : σ x = w * x := by
    refine eq_of_mul_eq_mul_of_coprime (c := σ y) (c' := c⁻¹) h (IsCyclic.mulAut_mem_zpowers σ x)
      (Subgroup.mul_mem _ hwx (Subgroup.mem_zpowers x)) (IsCyclic.mulAut_mem_zpowers σ y)
      (Subgroup.inv_mem _ hc) ?_
    rw [← map_mul, eq_mul_inv_iff_mul_eq]
    exact hac
  have hσw : σ w = w := by
    have h2 : w ∈ Subgroup.zpowers (x ^ q) := by
      rw [IsCyclic.mem_zpowers_iff_orderOf_dvd, orderOf_pow_of_dvd hq.ne_zero
        ((dvd_mul_right q q).trans hq2)]
      exact (orderOf_dvd_of_pow_eq_one hw).trans (Nat.dvd_div_of_mul_dvd hq2)
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp h2
    rw [map_zpow, map_pow, hσx, mul_pow, hw, one_mul]
  have hpow : ∀ n : ℕ, (σ ^ n) x = w ^ n * x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, hσw, hσx, pow_succ,
        mul_assoc]
  have hy : (σ ^ k) y = y := by
    obtain ⟨j, hj⟩ := Submonoid.mem_powers_iff _ _ |>.mp
      (mem_powers_iff_mem_zpowers.mpr (IsCyclic.mulAut_mem_zpowers σ y))
    have hcop : j.Coprime (orderOf y) := by
      have h2 := MulEquiv.orderOf_eq σ y
      rw [← hj, (isOfFinOrder_of_finite y).orderOf_pow] at h2
      rcases Nat.div_eq_self.mp h2 with h2 | h2
      · exact absurd h2 (orderOf_pos y).ne'
      · exact (Nat.coprime_comm.mp h2)
    have h3 : ∀ n : ℕ, (σ ^ n) y = y ^ j ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', MulAut.mul_apply, ih, map_pow, ← hj, ← pow_mul, pow_succ']
    rw [h3, pow_eq_pow_of_modEq (Nat.ModEq.pow_totient hcop) (pow_orderOf_eq_one y), pow_one]
  have h4 : ∀ n : ℕ, (σ ^ n) (x * y) ∈ A.basicSet (x * y) := by
    intro n
    induction n with
    | zero => exact A.mem_basicSet_self _
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply]
      exact (hσ _).mpr ih
  have h5 := h4 k
  rwa [map_mul, hpow, hy, mul_assoc] at h5

end Algebra.SchurRing
