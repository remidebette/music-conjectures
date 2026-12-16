module

public import KnownResults.NumberTheory.OrbitSum
public import KnownResultsPaperLib.Algebra.SchurRing.CyclicFree
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Dense Schur rings over a cyclic group: character sums of the basic sets

Let `χ` be an injective homomorphism from a finite cyclic group to the complex numbers. The
*character sum* of `x` is the sum of `χ` over the basic set of `x`
(`Algebra.SchurRing.charSum`). In a dense Schur ring:

* if the basic set of `x` is free, its character sum is not zero
  (`Algebra.SchurRing.IsFreeAt.charSum_ne_zero`), and an automorphism that keeps this sum keeps the
  basic set (`Algebra.SchurRing.IsFreeAt.mem_of_charSum_eq`);
* if the basic set is periodic at a prime that divides the order of `x`, its character sum is zero
  (`Algebra.SchurRing.IsPeriodicAt.charSum_eq_zero`).

A product of two character sums is a combination of those of the products of elements
(`Algebra.SchurRing.charSum_mul_eq_zero`, `Algebra.SchurRing.charSum_mul_eq`).

**Source.** K. H. Leung and S. H. Man, "On Schur rings over cyclic groups, II", J. Algebra 183
(1996) 273–285, Proposition 2.10, pp. 278–279, and its use in the proofs of Lemmas 3.3 and 3.5,
pp. 281–283. The Lean rests on PaperLib's Schur rings (`PaperLib/Algebra/SchurRing/`, release
v4.36.0; PaperLib is AI-written and agent-reviewed).
-/

@[expose] public section

open Finset

/-- A finite cyclic group has an injective homomorphism to the complex numbers. -/
theorem IsCyclic.exists_injective_complex (G : Type*) [CommGroup G] [Finite G] [IsCyclic G] :
    ∃ χ : G →* ℂ, Function.Injective χ := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hn : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hζ := Complex.isPrimitiveRoot_exp (Nat.card G) hn
  have ho : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨u, hu⟩ := hζ.isUnit hn
  have huo : orderOf u = Nat.card G := by rw [← orderOf_units, hu, ← hζ.eq_orderOf]
  let φ : G →* ℂˣ := monoidHomOfForallMemZpowers hg (g' := u) (by rw [huo, ho])
  have hφ : φ g = u := monoidHomOfForallMemZpowers_apply_gen hg _
  refine ⟨(Units.coeHom ℂ).comp φ, Units.val_injective.comp ?_⟩
  refine (injective_iff_map_eq_one φ).mpr fun x hx => ?_
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  rw [map_zpow, hφ, ← orderOf_dvd_iff_zpow_eq_one, huo, ← ho] at hx
  exact orderOf_dvd_iff_zpow_eq_one.mp hx

namespace Algebra.SchurRing

variable {F G : Type*} [Field F] [CommGroup G]

/-- The sum of a homomorphism to the complex numbers over the basic set of `x`. -/
noncomputable def charSum (A : SchurRing F G) (χ : G →* ℂ) (x : G) : ℂ := ∑ y ∈ A.basicSet x, χ y

/-- A sum of `χ` with coefficients constant on the basic sets is a combination of character sums. -/
theorem sum_mul_eq_sum_charSum [Fintype G] (A : SchurRing F G) (χ : G →* ℂ) {f : G → ℂ}
    (hf : ∀ g, ∀ h ∈ A.basicSet g, f h = f g) :
    ∑ g, f g * χ g = ∑ g, f g * (#(A.basicSet g) : ℂ)⁻¹ * A.charSum χ g := by
  classical
  have hcard : ∀ g, (#(A.basicSet g) : ℂ) ≠ 0 := fun g =>
    Nat.cast_ne_zero.mpr (card_pos.mpr ⟨g, A.mem_basicSet_self g⟩).ne'
  have h1 : ∀ g, f g * (#(A.basicSet g) : ℂ)⁻¹ * A.charSum χ g =
      ∑ h, if h ∈ A.basicSet g then f h * (#(A.basicSet h) : ℂ)⁻¹ * χ h else 0 := by
    intro g
    rw [charSum, mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun h hh => ?_
    rw [hf g h hh, A.basicSet_eq_of_mem (A.basicSet_mem g) hh]
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  simp_rw [A.mem_basicSet_comm (g := h)]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  field_simp [hcard h]

/-- A product of two character sums, as a combination of character sums. -/
theorem charSum_mul [CharZero F] [Fintype G] [DecidableEq G] (A : SchurRing F G) (χ : G →* ℂ)
    (x y : G) : A.charSum χ x * A.charSum χ y =
      ∑ g, (#{q ∈ A.basicSet x ×ˢ A.basicSet y | q.1 * q.2 = g} : ℂ) *
        (#(A.basicSet g) : ℂ)⁻¹ * A.charSum χ g := by
  have hconst : ∀ g, ∀ h ∈ A.basicSet g,
      (#{q ∈ A.basicSet x ×ˢ A.basicSet y | q.1 * q.2 = h} : ℂ) =
        (#{q ∈ A.basicSet x ×ˢ A.basicSet y | q.1 * q.2 = g} : ℂ) := by
    intro g h hh
    have hmem : simpleQuantity F (A.basicSet x) * simpleQuantity F (A.basicSet y) ∈ A :=
      A.mul_mem ((A.isASet_finset_iff_simpleQuantity_mem _).mp (A.isASet_basicSet x))
        ((A.isASet_finset_iff_simpleQuantity_mem _).mp (A.isASet_basicSet y))
    have h1 := A.mem_iff_coeff_eq_basicSet.mp hmem g h hh
    rw [simpleQuantity_mul_coeff, simpleQuantity_mul_coeff] at h1
    exact_mod_cast h1
  rw [← A.sum_mul_eq_sum_charSum χ hconst, charSum, charSum, sum_mul_sum, ← sum_product',
    ← sum_fiberwise (A.basicSet x ×ˢ A.basicSet y) (fun q => q.1 * q.2)]
  refine sum_congr rfl fun g _ => ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun q hq => ?_
  rw [← map_mul, (mem_filter.mp hq).2]

/-- If the character sums of two homomorphisms agree on the products of elements of two basic sets,
so do the products of the two character sums. -/
theorem charSum_mul_eq [CharZero F] [Finite G] (A : SchurRing F G) {χ ψ : G →* ℂ} {x y : G}
    (h : ∀ a ∈ A.basicSet x, ∀ b ∈ A.basicSet y, A.charSum χ (a * b) = A.charSum ψ (a * b)) :
    A.charSum χ x * A.charSum χ y = A.charSum ψ x * A.charSum ψ y := by
  classical
  have := Fintype.ofFinite G
  rw [charSum_mul, charSum_mul]
  refine sum_congr rfl fun g _ => ?_
  rcases eq_empty_or_nonempty {q ∈ A.basicSet x ×ˢ A.basicSet y | q.1 * q.2 = g} with h0 | ⟨q, hq⟩
  · rw [h0, card_empty, Nat.cast_zero, zero_mul, zero_mul, zero_mul]
  · obtain ⟨hq', rfl⟩ := mem_filter.mp hq
    rw [h _ (mem_product.mp hq').1 _ (mem_product.mp hq').2]

/-- If the character sums of the products of elements of two basic sets are zero, so is the product
of the two character sums. -/
theorem charSum_mul_eq_zero [CharZero F] [Finite G] (A : SchurRing F G) {χ : G →* ℂ} {x y : G}
    (h : ∀ a ∈ A.basicSet x, ∀ b ∈ A.basicSet y, A.charSum χ (a * b) = 0) :
    A.charSum χ x * A.charSum χ y = 0 := by
  classical
  have := Fintype.ofFinite G
  rw [charSum_mul]
  refine sum_eq_zero fun g _ => ?_
  rcases eq_empty_or_nonempty {q ∈ A.basicSet x ×ˢ A.basicSet y | q.1 * q.2 = g} with h0 | ⟨q, hq⟩
  · rw [h0, card_empty, Nat.cast_zero, zero_mul, zero_mul]
  · obtain ⟨hq', rfl⟩ := mem_filter.mp hq
    rw [h _ (mem_product.mp hq').1 _ (mem_product.mp hq').2, mul_zero]

/-- The character sum of `σ x`, for an automorphism `σ`. -/
theorem charSum_mulAut [CharZero F] [Finite G] [IsCyclic G] (A : SchurRing F G) (χ : G →* ℂ)
    (σ : MulAut G) (x : G) :
    A.charSum χ (σ x) = A.charSum (χ.comp (σ : G →* G)) x := by
  classical
  have h : A.basicSet (σ x) = (A.basicSet x).image σ := by
    ext y
    rw [mem_image]
    constructor
    · intro hy
      refine ⟨σ⁻¹ y, ?_, MulAut.apply_inv_self _ σ y⟩
      rw [← A.mulAut_mem_basicSet_iff σ, MulAut.apply_inv_self]
      exact hy
    · rintro ⟨y, hy, rfl⟩
      exact (A.mulAut_mem_basicSet_iff σ).mpr hy
  rw [charSum, h, sum_image fun _ _ _ _ h => σ.injective h]
  rfl

section Free

variable [CharZero F] [Finite G] [IsCyclic G]

/-- A basic set periodic at `q` is kept by the multiplications by the elements of order dividing
`q`. -/
theorem IsPeriodicAt.mul_mem {A : SchurRing F G} (hA : A.IsDense) {q : ℕ} {x y z : G}
    (hper : A.IsPeriodicAt q x) (hy : y ∈ A.basicSet x) (hz : z ^ q = 1) :
    z * y ∈ A.basicSet x := by
  obtain ⟨σ, rfl, hσ⟩ := A.exists_mulAut_of_mem_basicSet hy
    (A.orderOf_eq_of_mem_basicSet hA hy).symm
  have h := (hσ _).mpr (hper (σ⁻¹ z) (by rw [← map_pow, hz, map_one]))
  rwa [map_mul, MulAut.apply_inv_self] at h

/-- The character sum of a basic set periodic at a prime that divides the order of `x` is zero. -/
theorem IsPeriodicAt.charSum_eq_zero {A : SchurRing F G} (hA : A.IsDense) {χ : G →* ℂ}
    (hχ : Function.Injective χ) {q : ℕ} (hq : q.Prime) {x : G} (hqx : q ∣ orderOf x)
    (hper : A.IsPeriodicAt q x) : A.charSum χ x = 0 := by
  classical
  obtain ⟨z, hz⟩ : ∃ z : G, orderOf z = q :=
    ⟨x ^ (orderOf x / q), by
      rw [orderOf_pow_of_dvd (Nat.div_pos (Nat.le_of_dvd (orderOf_pos x) hqx) hq.pos).ne'
        (Nat.div_dvd_of_dvd hqx), Nat.div_div_self hqx (orderOf_pos x).ne']⟩
  have hzq : z ^ q = 1 := hz ▸ pow_orderOf_eq_one z
  have hz1 : χ z ≠ 1 := fun h => hq.one_lt.ne' (by
    rw [← hz, hχ (h.trans (map_one χ).symm), orderOf_one])
  have h1 : (A.basicSet x).image (fun y => z * y) = A.basicSet x := by
    refine eq_of_subset_of_card_le (fun w hw => ?_)
      (card_image_of_injective _ (mul_right_injective z)).ge
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
    exact hper.mul_mem hA hy hzq
  have h2 : A.charSum χ x = χ z * A.charSum χ x := by
    conv_lhs => rw [charSum, ← h1, sum_image fun _ _ _ _ h => mul_right_injective z h]
    rw [charSum, mul_sum]
    exact sum_congr rfl fun y _ => map_mul χ z y
  have h3 : (χ z - 1) * A.charSum χ x = 0 := by rw [sub_mul, ← h2, one_mul, sub_self]
  exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hz1)

omit [Finite G] [IsCyclic G] in
theorem pow_val_mul (x : G) (u v : (ZMod (orderOf x))ˣ) :
    x ^ ((u * v : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val =
      (x ^ (u : ZMod (orderOf x)).val) ^ (v : ZMod (orderOf x)).val := by
  rw [Units.val_mul, ZMod.val_mul, pow_mod_orderOf, pow_mul]

omit [Finite G] [IsCyclic G] in
theorem pow_val_one (x : G) :
    x ^ ((1 : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val = x := by
  rw [Units.val_one, ← pow_mod_orderOf, ZMod.val_one_eq_one_mod, Nat.mod_mod, pow_mod_orderOf,
    pow_one]

/-- A unit modulo the order of `x` acts on `x` as an automorphism. -/
theorem exists_mulAut_apply_eq_pow (x : G) (u : (ZMod (orderOf x))ˣ) :
    ∃ σ : MulAut G, σ x = x ^ (u : ZMod (orderOf x)).val := by
  refine IsCyclic.exists_mulAut_apply_eq ?_
  rw [(isOfFinOrder_of_finite x).orderOf_pow, (ZMod.val_coe_unit_coprime u).symm.gcd_eq_one,
    Nat.div_one]

/-- An element of the same order as `x` is a power of `x` by a unit. -/
theorem exists_unit_of_orderOf_eq {x y : G} (h : orderOf y = orderOf x) :
    ∃ u : (ZMod (orderOf x))ˣ, y = x ^ (u : ZMod (orderOf x)).val := by
  have hy : y ∈ Subgroup.zpowers x := IsCyclic.mem_zpowers_iff_orderOf_dvd.mpr h.dvd
  obtain ⟨j, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp (mem_powers_iff_mem_zpowers.mpr hy)
  have hcop : j.Coprime (orderOf x) := by
    rw [(isOfFinOrder_of_finite x).orderOf_pow] at h
    rcases Nat.div_eq_self.mp h with h | h
    · exact absurd h (orderOf_pos x).ne'
    · exact Nat.coprime_comm.mp h
  refine ⟨ZMod.unitOfCoprime j hcop, ?_⟩
  rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, pow_mod_orderOf]

/-- The units `u` modulo the order of `x` such that `x ^ u` is in the basic set of `x`. -/
def unitStabilizer (A : SchurRing F G) (x : G) : Subgroup (ZMod (orderOf x))ˣ where
  carrier := {u | x ^ (u : ZMod (orderOf x)).val ∈ A.basicSet x}
  one_mem' := by
    rw [Set.mem_ofPred_eq, pow_val_one]
    exact A.mem_basicSet_self x
  mul_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq] at hu hv ⊢
    obtain ⟨σ, hσ⟩ := exists_mulAut_apply_eq_pow x u
    have e : A.basicSet (σ x) = A.basicSet x :=
      A.basicSet_eq_of_mem (A.basicSet_mem x) (hσ ▸ hu)
    rw [pow_val_mul, ← hσ, ← map_pow, ← e]
    exact (A.mulAut_mem_basicSet_iff σ).mpr hv
  inv_mem' {u} hu := by
    rw [Set.mem_ofPred_eq] at hu ⊢
    obtain ⟨σ, hσ⟩ := exists_mulAut_apply_eq_pow x u
    have e : A.basicSet (σ x) = A.basicSet x :=
      A.basicSet_eq_of_mem (A.basicSet_mem x) (hσ ▸ hu)
    rw [← A.mulAut_mem_basicSet_iff σ, e, map_pow, hσ, ← pow_val_mul, mul_inv_cancel, pow_val_one]
    exact A.mem_basicSet_self x

theorem mem_unitStabilizer {A : SchurRing F G} {x : G} {u : (ZMod (orderOf x))ˣ} :
    u ∈ A.unitStabilizer x ↔ x ^ (u : ZMod (orderOf x)).val ∈ A.basicSet x := Iff.rfl

/-- The units that keep a free basic set form a free group. -/
theorem IsFreeAt.unitStabilizer {A : SchurRing F G} (hA : A.IsDense) {x : G}
    (hfree : A.IsFreeAt x) : ZMod.IsFreeOrbit (A.unitStabilizer x) := by
  intro q d hd hq hqd hn u hu hu1
  have : NeZero (orderOf x) := ⟨(orderOf_pos x).ne'⟩
  have hqx : q * q ∣ orderOf x := by
    obtain ⟨e, rfl⟩ := hqd
    exact ⟨e, by rw [hn, mul_assoc]⟩
  by_contra hne
  refine hfree q hq ((dvd_mul_right q q).trans hqx) (isPeriodicAt_of_mem hA hq hqx
    (z := x ^ (u : ZMod (orderOf x)).val * x⁻¹) ?_ ?_ ?_)
  · have h1 : (u : ZMod (orderOf x)).val ≡ 1 [MOD d] := by
      have h2 := congrArg Units.val hu1
      rw [ZMod.unitsMap_val, Units.val_one, ← ZMod.natCast_val, ← Nat.cast_one,
        ZMod.natCast_eq_natCast_iff] at h2
      exact h2
    have h3 : (u : ZMod (orderOf x)).val * q ≡ 1 * q [MOD orderOf x] := by
      have h4 := h1.mul_right' q
      rwa [mul_comm d q, ← hn] at h4
    rw [mul_pow, ← pow_mul, pow_eq_pow_of_modEq h3 (pow_orderOf_eq_one x), one_mul, inv_pow,
      mul_inv_cancel]
  · intro h
    have h1 : x ^ (u : ZMod (orderOf x)).val =
        x ^ ((1 : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val := by
      rw [pow_val_one, ← mul_inv_eq_one, h]
    exact hne (Units.ext (ZMod.val_injective _
      (pow_injOn_Iio_orderOf (ZMod.val_lt _) (ZMod.val_lt _) h1)))
  · rw [inv_mul_cancel_right]
    exact hu

/-- The character sum of `x ^ w`, for a unit `w`, is a sum of roots of unity over an orbit. -/
theorem charSum_pow_unit {A : SchurRing F G} (hA : A.IsDense) (χ : G →* ℂ) {x : G}
    [NeZero (orderOf x)] (w : (ZMod (orderOf x))ˣ) :
    A.charSum χ (x ^ (w : ZMod (orderOf x)).val) = ZMod.orbitSum (χ x) (A.unitStabilizer x) w := by
  classical
  obtain ⟨σ, hσ⟩ := exists_mulAut_apply_eq_pow x w
  rw [← hσ, charSum_mulAut, charSum, ZMod.orbitSum]
  symm
  refine sum_bij (fun u _ => x ^ (u : ZMod (orderOf x)).val)
    (fun u hu => mem_unitStabilizer.mp (mem_filter.mp hu).2) ?_ ?_ ?_
  · intro u _ v _ h
    exact Units.ext (ZMod.val_injective _
      (pow_injOn_Iio_orderOf (ZMod.val_lt _) (ZMod.val_lt _) h))
  · intro y hy
    obtain ⟨u, rfl⟩ := exists_unit_of_orderOf_eq (A.orderOf_eq_of_mem_basicSet hA hy)
    exact ⟨u, mem_filter.mpr ⟨mem_univ _, hy⟩, rfl⟩
  · intro u _
    change _ = χ (σ (x ^ (u : ZMod (orderOf x)).val))
    rw [map_pow, hσ, ← pow_val_mul, map_pow]

omit [Finite G] [IsCyclic G] in
theorem isPrimitiveRoot_map {χ : G →* ℂ} (hχ : Function.Injective χ) (x : G) :
    IsPrimitiveRoot (χ x) (orderOf x) :=
  (IsPrimitiveRoot.orderOf x).map_of_injective hχ

/-- **The character sum of a free basic set is not zero.** -/
theorem IsFreeAt.charSum_ne_zero {A : SchurRing F G} (hA : A.IsDense) {χ : G →* ℂ}
    (hχ : Function.Injective χ) {x : G} (hfree : A.IsFreeAt x) : A.charSum χ x ≠ 0 := by
  have : NeZero (orderOf x) := ⟨(orderOf_pos x).ne'⟩
  have h := charSum_pow_unit hA χ (1 : (ZMod (orderOf x))ˣ)
  rw [pow_val_one] at h
  rw [h]
  exact ZMod.orbitSum_ne_zero (isPrimitiveRoot_map hχ x) (hfree.unitStabilizer hA) 1

/-- **An automorphism that keeps the character sum of a free basic set keeps this basic set.** -/
theorem IsFreeAt.mem_of_charSum_eq {A : SchurRing F G} (hA : A.IsDense) {χ : G →* ℂ}
    (hχ : Function.Injective χ) {x : G} (hfree : A.IsFreeAt x) {σ : MulAut G}
    (h : A.charSum χ (σ x) = A.charSum χ x) : σ x ∈ A.basicSet x := by
  have : NeZero (orderOf x) := ⟨(orderOf_pos x).ne'⟩
  obtain ⟨w, hw⟩ := exists_unit_of_orderOf_eq (MulEquiv.orderOf_eq σ x)
  have h1 := charSum_pow_unit hA χ (1 : (ZMod (orderOf x))ˣ)
  rw [pow_val_one, ← h, hw, charSum_pow_unit hA χ w] at h1
  have h2 := ZMod.mem_of_orbitSum_eq (isPrimitiveRoot_map hχ x) (hfree.unitStabilizer hA) h1.symm
  rw [inv_one, one_mul] at h2
  rw [hw]
  exact mem_unitStabilizer.mp h2

end Free

end Algebra.SchurRing
