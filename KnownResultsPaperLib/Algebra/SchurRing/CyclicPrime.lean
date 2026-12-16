module

public import PaperLib.Algebra.SchurRing.Abelian
public import PaperLib.Algebra.SchurRing.Traditional
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Schur rings over a cyclic group of prime order

A Schur ring over a group is a partition of the group, into *basic sets*, whose formal sums are
closed under products. **Over a cyclic group of prime order every Schur ring is an orbit ring**
(`Algebra.SchurRing.isOrbit_of_card_prime`): its basic sets are the orbits of a group of
automorphisms. This is the first case of the classification of the Schur rings over the finite
cyclic groups.

Two facts hold over every finite cyclic group, in characteristic 0, and are the start of the general
case:

* an automorphism sends basic sets to basic sets (`mulAut_mem_basicSet_iff`), since it is a power
  map with an exponent prime to the order: this is Schur's multiplier theorem;
* two elements of the same order in one basic set are exchanged by an automorphism that keeps this
  basic set (`exists_mulAut_of_mem_basicSet`).

**Sources.** The classification is due to K. H. Leung and S. H. Man; it is stated in A. Misseldine,
"Counting Schur rings over cyclic groups", arXiv:1508.03757, Theorem 3.3, p. 10, and the prime case
is Corollary 3.5 there, pp. 10–11. The Lean rests on PaperLib's Schur rings and its multiplier
theorem, `Algebra.SchurRing.isASet_zpow_image_of_coprime`
(`PaperLib/Algebra/SchurRing/Abelian.lean`, release v4.36.0; PaperLib is AI-written and
agent-reviewed).
-/

@[expose] public section

/-- In a finite cyclic group an automorphism sends any element to any other of the same order. -/
theorem IsCyclic.exists_mulAut_apply_eq {G : Type*} [CommGroup G] [Finite G] [IsCyclic G] {x y : G}
    (h : orderOf x = orderOf y) : ∃ σ : MulAut G, σ x = y := by
  have hy : y ∈ Subgroup.zpowers x := by
    have hle : Subgroup.zpowers y ≤ Subgroup.zpowers x := by
      rw [IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers, Nat.card_zpowers, h]
    exact hle (Subgroup.mem_zpowers y)
  obtain ⟨k, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp (mem_powers_iff_mem_zpowers.mpr hy)
  have hpos := orderOf_pos x
  have hk : (orderOf x).Coprime k := by
    rw [(isOfFinOrder_of_finite x).orderOf_pow] at h
    rcases Nat.div_eq_self.mp h.symm with h | h
    · omega
    · exact h
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective (orderOf_dvd_natCard x) (ZMod.unitOfCoprime k hk.symm)
  have hu' : ((u : ZMod (Nat.card G)).val : ZMod (orderOf x)) = k := by
    have := congrArg Units.val hu
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] at this
    rw [← this, ZMod.natCast_val]
  refine ⟨MulEquiv.ofBijective (powMonoidHom (u : ZMod (Nat.card G)).val)
    (powCoprime (ZMod.val_coe_unit_coprime u).symm).bijective, ?_⟩
  exact pow_eq_pow_iff_modEq.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mp hu')

namespace Algebra.SchurRing

variable {F G : Type*} [Field F] [CharZero F] [CommGroup G] [Finite G] [IsCyclic G]

omit [CharZero F] [Finite G] [IsCyclic G] in
/-- Two Schur rings with the same basic set at every element are equal. -/
theorem ext_basicSet {A B : SchurRing F G} (h : ∀ g, A.basicSet g = B.basicSet g) : A = B := by
  have key : ∀ {A B : SchurRing F G}, (∀ g, A.basicSet g = B.basicSet g) →
      A.basicSets ⊆ B.basicSets := fun {A B} h D hD => by
    obtain ⟨g, hg⟩ := A.nonempty_of_mem D hD
    rw [← A.basicSet_eq_of_mem hD hg, h]
    exact B.basicSet_mem g
  exact ext (Set.Subset.antisymm (key h) (key fun g => (h g).symm))

omit [Finite G] in
/-- **Schur's multiplier theorem on a cyclic group**, for automorphisms: they permute the basic
sets of a Schur ring. -/
theorem mulAut_mem_basicSet_iff (A : SchurRing F G) (σ : MulAut G) {g x : G} :
    σ x ∈ A.basicSet (σ g) ↔ x ∈ A.basicSet g := by
  -- one inclusion for every automorphism gives the other, by the inverse
  suffices key : ∀ (τ : MulAut G) (g x : G), τ x ∈ A.basicSet (τ g) → x ∈ A.basicSet g by
    refine ⟨key σ g x, fun h => key σ⁻¹ (σ g) (σ x) ?_⟩
    simpa using h
  intro τ g x h
  rcases subsingleton_or_nontrivial G with _ | _
  · rw [Subsingleton.elim x g]; exact A.mem_basicSet_self g
  obtain ⟨m, hm⟩ := MonoidHom.map_cyclic (τ : G →* G)
  replace hm : ∀ z, τ z = z ^ m := hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    obtain ⟨z, hz⟩ := exists_ne (1 : G)
    exact hz (τ.injective (by rw [hm, hm, zpow_zero, zpow_zero]))
  have htor : ∀ z : G, IsOfFinOrder z → Int.gcd m (orderOf z) = 1 := by
    intro z hz
    obtain ⟨q, hq⟩ : Int.gcd m (orderOf z) ∣ orderOf z :=
      Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
    obtain ⟨r, hr⟩ : (Int.gcd m (orderOf z) : ℤ) ∣ m := Int.gcd_dvd_left _ _
    have h1 : z ^ q = 1 := by
      apply τ.injective
      rw [hm, map_one, ← zpow_natCast, ← zpow_mul]
      have : (q : ℤ) * m = (orderOf z : ℤ) * r := by
        calc (q : ℤ) * m = q * (Int.gcd m (orderOf z) * r) := by rw [← hr]
          _ = ((Int.gcd m (orderOf z) * q : ℕ) : ℤ) * r := by push_cast; ring
          _ = _ := by rw [← hq]
      rw [this, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    have hpos := hz.orderOf_pos
    have hq0 : 0 < q := Nat.pos_of_mul_pos_left (hq ▸ hpos)
    have hle := Nat.le_of_dvd hq0 (orderOf_dvd_of_pow_eq_one h1)
    have hd0 : 0 < Int.gcd m (orderOf z) := Nat.pos_of_mul_pos_right (hq ▸ hpos)
    have : Int.gcd m (orderOf z) * q ≤ 1 * q := by omega
    have := Nat.le_of_mul_le_mul_right this hq0
    omega
  have hS := A.isASet_zpow_image_of_coprime hm0 htor (A.isASet_basicSet g)
  obtain ⟨y, hy, hyx⟩ := hS (τ g) ⟨g, A.mem_basicSet_self g, (hm g).symm⟩ h
  rwa [← τ.injective ((hm y).trans hyx)]

/-- Two elements of the same order in one basic set are exchanged by an automorphism that keeps
this basic set. -/
theorem exists_mulAut_of_mem_basicSet (A : SchurRing F G) {g x : G} (hx : x ∈ A.basicSet g)
    (h : orderOf g = orderOf x) :
    ∃ σ : MulAut G, σ g = x ∧ ∀ y, σ y ∈ A.basicSet g ↔ y ∈ A.basicSet g := by
  obtain ⟨σ, rfl⟩ := IsCyclic.exists_mulAut_apply_eq h
  refine ⟨σ, rfl, fun y => ?_⟩
  have e : A.basicSet (σ g) = A.basicSet g := A.basicSet_eq_of_mem (A.basicSet_mem g) hx
  rw [← A.mulAut_mem_basicSet_iff σ (g := g) (x := y), e]

/-- The automorphisms that keep every basic set of a Schur ring. -/
def stabilizer (A : SchurRing F G) : Subgroup (MulAut G) where
  carrier := {σ | ∀ g, σ g ∈ A.basicSet g}
  one_mem' g := A.mem_basicSet_self g
  mul_mem' {σ τ} hσ hτ g := by
    have := hσ (τ g)
    rwa [A.basicSet_eq_of_mem (A.basicSet_mem g) (hτ g)] at this
  inv_mem' {σ} hσ g := by
    have := hσ (σ⁻¹ g)
    rw [MulAut.apply_inv_self] at this
    exact A.mem_basicSet_comm.mp this

/-- **Every Schur ring over a cyclic group of prime order is an orbit ring.** -/
theorem isOrbit_of_card_prime (A : SchurRing F G) (hp : (Nat.card G).Prime) : A.IsOrbit := by
  have : Finite (MulAut G) := Finite.of_injective (fun σ : MulAut G => (σ : G → G))
    DFunLike.coe_injective
  have order : ∀ {z : G}, z ≠ 1 → orderOf z = Nat.card G := fun {z} hz =>
    (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_natCard z)).resolve_left
      fun h => hz (orderOf_eq_one_iff.mp h)
  refine ⟨A.stabilizer, inferInstance, ext_basicSet fun g => Finset.ext fun x => ?_⟩
  rw [mem_orbit_basicSet_iff]
  refine ⟨fun hx => ?_, fun ⟨σ, hσ, h⟩ => h ▸ hσ g⟩
  by_cases hg : g = 1
  · subst hg
    rw [basicSet_one, Finset.mem_singleton] at hx
    exact ⟨1, A.stabilizer.one_mem, hx.symm⟩
  have hx1 : x ≠ 1 := by
    rintro rfl
    rw [A.mem_basicSet_comm, basicSet_one, Finset.mem_singleton] at hx
    exact hg hx
  obtain ⟨σ, hσ, -⟩ := A.exists_mulAut_of_mem_basicSet hx ((order hg).trans (order hx1).symm)
  refine ⟨σ, fun z => ?_, hσ⟩
  by_cases hz : z = 1
  · rw [hz, map_one]; exact A.mem_basicSet_self 1
  -- `z` is the image of `g` by an automorphism, which commutes with `σ`
  obtain ⟨τ, rfl⟩ := IsCyclic.exists_mulAut_apply_eq ((order hg).trans (order hz).symm)
  obtain ⟨m, hm⟩ := MonoidHom.map_cyclic (σ : G →* G)
  replace hm : ∀ w, σ w = w ^ m := hm
  rw [hm, ← map_zpow, ← hm, A.mulAut_mem_basicSet_iff, hσ]
  exact hx

end Algebra.SchurRing
