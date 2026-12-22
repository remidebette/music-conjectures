module

public import KnownResultsPaperLib.Algebra.SchurRing.CyclicPrime
public import KnownResultsPaperLib.Algebra.SchurRing.PrimePowerMap
public import PaperLib.Algebra.SchurRing.BasicExt
public import PaperLib.Algebra.SchurRing.Stabilizer

/-!
# Primitive Schur rings over a cyclic group

A Schur ring over `G` is *primitive* when `1` and `G` are the only subgroups that are unions of
basic sets. **Over a cyclic group of composite order, a primitive Schur ring in characteristic 0 is
trivial**: all the elements but `1` form one basic set
(`Algebra.SchurRing.isTrivial_of_primitive_of_not_prime`).

The proof looks at the subgroup `P` of order `p`, for a prime `p` that divides the order.

* By Schur's theorem on `p`-th powers, a basic set is a union of cosets of `P` outside `P`
  (`mul_mem_basicSet_of_primitive`).
* It meets `P` (`exists_pow_eq_one_of_primitive`), so all the basic sets but `{1}` are images of one
  another by automorphisms and have the same size.
* If another prime `q` divides the order, a basic set has an element `y` of order `q`. It has then
  `y * z` for `z` in `P`, and then `z`. So every basic set but `{1}` holds `P` without `1`
  (`isTrivial_of_primitive_of_ne`).
* If `p ^ 2` divides the order (`isTrivial_of_primitive`): in the product of a basic set with its
  inverse, an element of `P` has a large coefficient, so every element does. This leaves no room
  for two basic sets.

**Sources.** The theorem is due to I. Schur: H. Wielandt, *Finite Permutation Groups* (Academic
Press, 1964), §25. The proof here is another one for the orders that a square divides. The Lean
rests on PaperLib's Schur rings (`PaperLib/Algebra/SchurRing/`, release v4.36.0; PaperLib is
AI-written and agent-reviewed).
-/

@[expose] public section

open scoped Pointwise

open Finset

namespace Algebra.SchurRing

variable {F G : Type*} [Field F] [CharZero F] [CommGroup G] [Finite G] [IsCyclic G]

/-- A Schur ring is primitive when it has no union of basic sets that is a subgroup, other than `1`
and the whole group. -/
def IsPrimitive (A : SchurRing F G) : Prop :=
  ∀ H : Subgroup G, A.IsASubgroup H → H = ⊥ ∨ H = ⊤

/-- Outside the subgroup of order `p`, a basic set of a primitive Schur ring is a union of its
cosets. -/
theorem mul_mem_basicSet_of_primitive (A : SchurRing F G) (hA : A.IsPrimitive) {p : ℕ}
    (hp : p.Prime) (hpG : p ∣ Nat.card G) {g y z : G} (hy : y ∈ A.basicSet g) (hy1 : y ^ p ≠ 1)
    (hz : z ^ p = 1) : y * z ∈ A.basicSet g := by
  classical
  have := Fintype.ofFinite G
  have := Fact.mk hp
  let E : Set G := {h | ¬ p ∣ #{u ∈ A.basicSet g | u ^ p = h}}
  have hE : A.IsASet E := A.isASet_card_pow_ne_zero hp (A.isASet_basicSet g)
  -- the `p`-th powers form a proper subgroup, so `E` has at most the element `1`
  have hEle : Subgroup.closure E ≤ (powMonoidHom p : G →* G).range := by
    rw [Subgroup.closure_le]
    intro h hh
    obtain ⟨u, hu⟩ : (({u ∈ A.basicSet g | u ^ p = h} : Finset G)).Nonempty := by
      rw [← ne_empty_iff_nonempty]; intro h0
      exact hh (by rw [h0, card_empty]; exact dvd_zero p)
    exact ⟨u, (mem_filter.mp hu).2⟩
  have hbot : Subgroup.closure E = ⊥ := by
    refine (hA _ (A.isASubgroup_closure_of_isASet hE)).resolve_right fun htop => ?_
    have hsurj : Function.Surjective fun x : G => x ^ p := fun x => by
      obtain ⟨w, hw⟩ := hEle (htop ▸ Subgroup.mem_top x)
      exact ⟨w, hw⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hpG
    have hx1 : x = 1 := Finite.injective_iff_surjective.mpr hsurj (by
      rw [one_pow, ← hx, pow_orderOf_eq_one])
    rw [hx1, orderOf_one] at hx
    exact hp.one_lt.ne hx
  have hdvd : p ∣ #{u ∈ A.basicSet g | u ^ p = y ^ p} := by
    by_contra h
    have : y ^ p ∈ Subgroup.closure E := Subgroup.subset_closure h
    rw [hbot, Subgroup.mem_bot] at this
    exact hy1 this
  -- at most `p` elements have the same `p`-th power as `y`, so all of them are in the basic set
  have hle : #{u : G | u ^ p = y ^ p} ≤ p := by
    refine le_trans (card_le_card_of_injOn (fun u => u / y) (fun u hu => ?_)
      fun u _ v _ h => div_left_injective h) (IsCyclic.card_pow_eq_one_le (α := G) hp.pos)
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
    rw [div_pow, hu, div_self']
  have hsub : ({u ∈ A.basicSet g | u ^ p = y ^ p} : Finset G) ⊆
      ({u : G | u ^ p = y ^ p} : Finset G) := filter_subset_filter _ (subset_univ _)
  have hpos : 0 < #{u ∈ A.basicSet g | u ^ p = y ^ p} :=
    card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, rfl⟩⟩
  have hge := Nat.le_of_dvd hpos hdvd
  have heq := eq_of_subset_of_card_le hsub (hle.trans hge)
  have : y * z ∈ ({u : G | u ^ p = y ^ p} : Finset G) := by simp [mul_pow, hz]
  rw [← heq] at this
  exact (mem_filter.mp this).1

/-- A basic set of a primitive Schur ring has an element of the subgroup of order `p`. -/
theorem exists_pow_eq_one_of_primitive (A : SchurRing F G) (hA : A.IsPrimitive) {p : ℕ}
    (hp : p.Prime) (hpG : p ∣ Nat.card G) (g : G) :
    ∃ y ∈ A.basicSet g, y ^ p = 1 := by
  by_contra! h
  have := Fact.mk hp
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hpG
  have hzp : z ^ p = 1 := hz ▸ pow_orderOf_eq_one z
  classical
  have hmem : z ∈ MulAction.stabilizer G (A.basicSet g) :=
    MulAction.mem_stabilizer_finset_iff_smul_finset_subset.mpr fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_smul_finset.mp hy
      rw [smul_eq_mul, mul_comm]
      exact A.mul_mem_basicSet_of_primitive hA hp hpG hx (h x hx) hzp
  rcases hA _ (A.isASubgroup_stabilizer_finset (A.basicSet_nonempty g) (A.isASet_basicSet g))
    with hb | ht
  · rw [hb, Subgroup.mem_bot] at hmem
    rw [hmem, orderOf_one] at hz
    exact hp.one_lt.ne hz
  · have h1 : g⁻¹ ∈ MulAction.stabilizer G (A.basicSet g) := ht ▸ Subgroup.mem_top _
    have h2 : g⁻¹ * g ∈ A.basicSet g := by
      have := Finset.smul_mem_smul_finset (a := g⁻¹) (A.mem_basicSet_self g)
      rwa [MulAction.mem_stabilizer_iff.mp h1] at this
    rw [inv_mul_cancel] at h2
    exact h 1 h2 (one_pow p)

omit [CharZero F] [Finite G] [IsCyclic G] in
/-- `1` is alone in its basic set. -/
theorem ne_one_of_mem_basicSet (A : SchurRing F G) {g y : G} (hg : g ≠ 1)
    (hy : y ∈ A.basicSet g) : y ≠ 1 := by
  rintro rfl
  rw [A.mem_basicSet_comm, basicSet_one, mem_singleton] at hy
  exact hg hy

/-- The basic sets of a primitive Schur ring, other than `{1}`, have the same size. -/
theorem card_basicSet_eq_of_primitive (A : SchurRing F G) (hA : A.IsPrimitive) {p : ℕ}
    (hp : p.Prime) (hpG : p ∣ Nat.card G) {g h : G} (hg : g ≠ 1) (hh : h ≠ 1) :
    #(A.basicSet g) = #(A.basicSet h) := by
  classical
  obtain ⟨y, hy, hy1⟩ := A.exists_pow_eq_one_of_primitive hA hp hpG g
  obtain ⟨z, hz, hz1⟩ := A.exists_pow_eq_one_of_primitive hA hp hpG h
  have := Fact.mk hp
  obtain ⟨σ, rfl⟩ := IsCyclic.exists_mulAut_apply_eq
    ((orderOf_eq_prime hy1 (A.ne_one_of_mem_basicSet hg hy)).trans
      (orderOf_eq_prime hz1 (A.ne_one_of_mem_basicSet hh hz)).symm)
  rw [← A.basicSet_eq_of_mem (A.basicSet_mem g) hy, ← A.basicSet_eq_of_mem (A.basicSet_mem h) hz]
  refine card_bij (fun x _ => σ x) (fun x hx => (A.mulAut_mem_basicSet_iff σ).mpr hx)
    (fun _ _ _ _ h => σ.injective h) fun x hx => ⟨σ⁻¹ x, ?_, MulAut.apply_inv_self _ σ x⟩
  rw [← A.mulAut_mem_basicSet_iff σ, MulAut.apply_inv_self]
  exact hx

/-- **A primitive Schur ring over a cyclic group whose order is divisible by a square is
trivial.** -/
theorem isTrivial_of_primitive (A : SchurRing F G) (hA : A.IsPrimitive) {p : ℕ}
    (hp : p.Prime) (hpG : p ^ 2 ∣ Nat.card G) : A.IsTrivial := by
  classical
  have := Fintype.ofFinite G
  have := Fact.mk hp
  have hpG' : p ∣ Nat.card G := (dvd_pow_self p two_ne_zero).trans hpG
  rw [isTrivial_iff]
  refine ⟨inferInstance, fun g hg x => ⟨A.ne_one_of_mem_basicSet hg, fun hx => ?_⟩⟩
  by_contra hxg
  set Y := A.basicSet g with hY
  -- the elements of `Y` outside the subgroup of order `p`, and inside
  set a := #{y ∈ Y | y ^ p ≠ 1} with ha
  set b := #{y ∈ Y | y ^ p = 1} with hb
  have hab : b + a = #Y := card_filter_add_card_filter_not _
  -- `b < p`
  have hbp : b < p := by
    have h1 : ({y ∈ Y | y ^ p = 1} : Finset G) ⊂ ({y : G | y ^ p = 1} : Finset G) := by
      refine (ssubset_iff_of_subset (filter_subset_filter _ (subset_univ _))).mpr ⟨1, by simp, ?_⟩
      exact fun h => A.ne_one_of_mem_basicSet hg (mem_filter.mp h).1 rfl
    exact (card_lt_card h1).trans_le (IsCyclic.card_pow_eq_one_le (α := G) hp.pos)
  -- `p ≤ a`: some element of `Y` is outside, with its coset
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hpG'
  have hzp : z ^ p = 1 := hz ▸ pow_orderOf_eq_one z
  obtain ⟨y, hyY, hy1⟩ : ∃ y ∈ Y, y ^ p ≠ 1 := by
    by_contra! h
    have hle : Subgroup.closure (Y : Set G) ≤ (powMonoidHom p : G →* G).ker := by
      rw [Subgroup.closure_le]; exact fun y hy => h y hy
    rcases hA _ (A.isASubgroup_closure_of_isASet (A.isASet_basicSet g)) with h0 | h0
    · have : g ∈ Subgroup.closure (Y : Set G) := Subgroup.subset_closure (A.mem_basicSet_self g)
      rw [h0, Subgroup.mem_bot] at this
      exact hg this
    · obtain ⟨w, hw⟩ := IsCyclic.exists_generator (α := G)
      have hw1 : w ^ p = 1 := hle (h0 ▸ Subgroup.mem_top w)
      have h2 := Nat.le_of_dvd hp.pos ((orderOf_eq_card_of_forall_mem_zpowers hw ▸ hpG).trans
        (orderOf_dvd_of_pow_eq_one hw1))
      nlinarith [hp.one_lt]
  have hpa : p ≤ a := by
    have h1 : #(range p) ≤ a := by
      refine card_le_card_of_injOn (fun i => y * z ^ i) (fun i _ => ?_) fun i hi j hj hij => ?_
      · have hzi : (z ^ i) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hzp, one_pow]
        refine mem_coe.mpr (mem_filter.mpr
          ⟨A.mul_mem_basicSet_of_primitive hA hp hpG' hyY hy1 hzi, ?_⟩)
        rw [mul_pow, hzi, mul_one]; exact hy1
      · exact pow_injOn_Iio_orderOf (by simpa [hz] using hi) (by simpa [hz] using hj)
          (mul_left_cancel hij)
    simpa using h1
  -- the coefficients of the product of `Y` and its inverse
  let c : G → ℕ := fun h => #{q ∈ Y ×ˢ dual Y | q.1 * q.2 = h}
  have hconst : ∀ h k, k ∈ A.basicSet h → c k = c h := by
    intro h k hk
    have hm : simpleQuantity F Y * simpleQuantity F (dual Y) ∈ A :=
      A.mul_mem (A.simpleQuantity_mem_of_mem_basicSets (A.basicSet_mem g))
        (A.simpleQuantity_mem_of_mem_basicSets (A.dual_mem_basicSets _ (A.basicSet_mem g)))
    have := A.mem_iff_coeff_eq_basicSet.mp hm h k hk
    rw [simpleQuantity_mul_coeff, simpleQuantity_mul_coeff] at this
    exact Nat.cast_injective this
  have hsmall : ∀ w : G, w ^ p = 1 → a ≤ c w := by
    intro w hw
    refine card_le_card_of_injOn (fun y => (y * w, y⁻¹)) (fun y hy => ?_) fun y _ y' _ h => ?_
    · obtain ⟨hy, hy1⟩ := mem_filter.mp (mem_coe.mp hy)
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr
        ⟨A.mul_mem_basicSet_of_primitive hA hp hpG' hy hy1 hw, by simpa using hy⟩, ?_⟩)
      simp [mul_comm y w]
    · exact inv_injective (Prod.ext_iff.mp h).2
  have hall : ∀ h, a ≤ c h := by
    intro h
    by_cases hh : h = 1
    · exact hh ▸ hsmall 1 (one_pow p)
    · obtain ⟨w, hw, hw1⟩ := A.exists_pow_eq_one_of_primitive hA hp hpG' h
      exact hconst h w hw ▸ hsmall w hw1
  have hone : #Y ≤ c 1 := by
    refine card_le_card_of_injOn (fun y => (y, y⁻¹)) (fun y hy => ?_)
      fun y _ y' _ h => (Prod.ext_iff.mp h).1
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hy, by simpa using hy⟩, by simp⟩)
  have hsum : ∑ h, c h = #Y * #Y := by
    have h1 := card_eq_sum_card_fiberwise (s := Y ×ˢ dual Y) (t := univ)
      (f := fun q : G × G => q.1 * q.2) fun _ _ => mem_coe.mpr (mem_univ _)
    rw [← h1, card_product, dual, card_map]
  -- two basic sets and `1` already make the sum too large
  have hdisj : Disjoint Y (A.basicSet x) := A.basicSet_disjoint_of_ne fun h =>
    hxg (hY ▸ h ▸ A.mem_basicSet_self x)
  have hlow : #Y + (#Y + #Y) * a ≤ ∑ h, c h := by
    have hcard : #(Y ∪ A.basicSet x) = #Y + #Y := by
      rw [card_union_of_disjoint hdisj, A.card_basicSet_eq_of_primitive hA hp hpG' hx hg]
    have h1 : (1 : G) ∉ Y ∪ A.basicSet x := fun h => (mem_union.mp h).elim
      (fun h => A.ne_one_of_mem_basicSet hg h rfl) fun h => A.ne_one_of_mem_basicSet hx h rfl
    calc #Y + (#Y + #Y) * a ≤ c 1 + ∑ h ∈ Y ∪ A.basicSet x, c h := by
          refine Nat.add_le_add hone ?_
          rw [← hcard, ← smul_eq_mul]
          exact card_nsmul_le_sum _ _ _ fun h _ => hall h
      _ = ∑ h ∈ insert 1 (Y ∪ A.basicSet x), c h := (sum_insert h1).symm
      _ ≤ ∑ h, c h := sum_le_sum_of_subset (subset_univ _)
  rw [hsum, ← hab] at hlow
  nlinarith

/-- A primitive Schur ring over a cyclic group whose order has two distinct prime factors is
trivial. -/
theorem isTrivial_of_primitive_of_ne (A : SchurRing F G) (hA : A.IsPrimitive) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpG : p ∣ Nat.card G) (hqG : q ∣ Nat.card G) :
    A.IsTrivial := by
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  -- an element whose `p`-th and `q`-th powers are `1` is `1`
  have hone : ∀ w : G, w ^ p = 1 → w ^ q = 1 → w = 1 := fun w h1 h2 => by
    have h := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
    rw [hcop.gcd_eq_one, Nat.dvd_one] at h
    exact orderOf_eq_one_iff.mp h
  have key : ∀ g : G, g ≠ 1 → ∀ z : G, z ^ p = 1 → z ≠ 1 → z ∈ A.basicSet g := by
    intro g hg z hz hz1
    obtain ⟨y, hy, hyq⟩ := A.exists_pow_eq_one_of_primitive hA hq hqG g
    have hy1 := A.ne_one_of_mem_basicSet hg hy
    have h1 := A.mul_mem_basicSet_of_primitive hA hp hpG hy (fun h => hy1 (hone y h hyq)) hz
    have h2 : (y * z) ^ q ≠ 1 := by
      rw [mul_pow, hyq, one_mul]
      exact fun h => hz1 (hone z hz h)
    have h3 := A.mul_mem_basicSet_of_primitive hA hq hqG h1 h2 (z := y⁻¹) (by
      rw [inv_pow, hyq, inv_one])
    rwa [mul_inv_cancel_comm] at h3
  have := Fintype.ofFinite G
  have := Fact.mk hp
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hpG
  have hzp : z ^ p = 1 := hz ▸ pow_orderOf_eq_one z
  have hz1 : z ≠ 1 := fun h => hp.one_lt.ne (by rw [← hz, h, orderOf_one])
  have hz' : ∀ g : G, g ≠ 1 → A.basicSet z = A.basicSet g := fun g hg =>
    A.basicSet_eq_of_mem (A.basicSet_mem g) (key g hg z hzp hz1)
  rw [isTrivial_iff]
  refine ⟨inferInstance, fun g hg x => ⟨A.ne_one_of_mem_basicSet hg, fun hx => ?_⟩⟩
  rw [← hz' g hg, hz' x hx]
  exact A.mem_basicSet_self x

/-- **A primitive Schur ring over a cyclic group of composite order is trivial** (Schur). -/
theorem isTrivial_of_primitive_of_not_prime (A : SchurRing F G) (hA : A.IsPrimitive)
    (hG : ¬ (Nat.card G).Prime) (hG1 : Nat.card G ≠ 1) : A.IsTrivial := by
  obtain ⟨p, hp, m, hm⟩ := Nat.exists_prime_and_dvd hG1
  have hm1 : m ≠ 1 := fun h => hG (by rw [hm, h, mul_one]; exact hp)
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
  by_cases hpq : p = q
  · subst hpq
    exact A.isTrivial_of_primitive hA hp (by rw [hm, pow_two]; exact Nat.mul_dvd_mul_left p hqm)
  · exact A.isTrivial_of_primitive_of_ne hA hp hq hpq (hm ▸ dvd_mul_right p m)
      (hm ▸ hqm.mul_left p)

end Algebra.SchurRing
