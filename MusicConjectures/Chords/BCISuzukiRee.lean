module

public import MusicConjectures.Chords.BCIPSLTwo
public import MusicConjectures.Chords.BCIRankOne
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import TauCeti.GroupTheory.SpecificGroups.CFSG.ReeG2.NormalClosure
public import TauCeti.GroupTheory.SpecificGroups.CFSG.ReeG2.TitsSystem
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Simple
public import TauCeti.NumberTheory.PrimitivePrimeDivisors.Zsigmondy

/-!
# The statement on the Suzuki groups and the Ree groups `²G₂(q)` of the classification

The Suzuki groups `Sz(q) = ²B₂(q)`, `q = 2 ^ (2 m + 1)`, and the Ree groups `²G₂(q)`,
`q = 3 ^ (2 m + 1)`, `1 ≤ m`, are groups of rank one (`BCIRankOne.lean`), with `q ^ 2` and `q ^ 3`
elements in `U`. The statement `SimplePrimeOnce` follows from `RankOne.simplePrimeOnce`, where the
prime `r` is a primitive prime divisor of `p ^ (2 a) - 1` (theorem of Zsigmondy).

* `simplePrimeOnce_lie_reeG2`: the groups `²G₂(q)`. The subgroup of `U` has index 1 or 3, so it has
  the commutators of `U`.
* `simplePrimeOnce_lie_suzuki`: the groups `Sz(q)`. The index can be 4 too; then the subgroup has at
  least half of the centre of `U`, and `RankOne.card_inf_ne` excludes one half.

M. Suzuki, *On a class of doubly transitive groups*, Annals of Mathematics 75 (1962), 105-145;
R. Ree, *A family of simple groups associated with the simple Lie algebra of type (G₂)*, American
Journal of Mathematics 83 (1961), 432-462.
-/

@[expose] public section

open MulAction OrbitCover.Squarefree

namespace TauCeti

/-! ## The groups `²G₂(q)` -/

namespace ReeG2LieIndex

variable (d : ReeG2LieIndex)

/-- The derived subgroup of the group of the fixed points is the whole group. -/
theorem eq_top_of_le {N : Subgroup d.FixedPoints} (hB : d.fixedBorelSubgroup ≤ N)
    (hw : d.fixedWeylRepresentative ∈ N) : N = ⊤ := by
  refine top_le_iff.1 fun g _ => ?_
  rcases d.mem_fixedBorelSubgroup_or_mem_doubleCoset g with h | h
  · exact hB h
  · obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.1 h
    exact N.mul_mem (N.mul_mem (hB ha) hw) (hB hb)

theorem commutator_fixedPoints : commutator d.FixedPoints = ⊤ :=
  d.eq_top_of_le d.fixedBorelSubgroup_le_commutator d.fixedWeylRepresentative_mem_commutator

/-- The normal core of the Borel subgroup is trivial. -/
theorem normalCore_fixedBorelSubgroup : d.fixedBorelSubgroup.normalCore = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
  have hgB := d.fixedBorelSubgroup.normalCore_le hg
  obtain ⟨t, rfl⟩ := (d.fixedWeylRepresentative_conj_mem_fixedBorelSubgroup_iff hgB).1
    (d.fixedBorelSubgroup.normalCore_le (d.fixedBorelSubgroup.normalCore_normal.conj_mem _ hg _))
  have h1 : d.fixedTorus t * d.fixedUnipotent 0 0 1 * (d.fixedTorus t)⁻¹ *
      (d.fixedUnipotent 0 0 1)⁻¹ ∈
        d.fixedBorelSubgroup.normalCore ⊓ d.fixedUnipotentSubgroup := by
    refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
    · rw [mul_assoc, mul_assoc]
      refine mul_mem hg ?_
      rw [← mul_assoc]
      exact d.fixedBorelSubgroup.normalCore_normal.conj_mem _
        (d.fixedBorelSubgroup.normalCore.inv_mem hg) _
    · refine mul_mem ?_ (inv_mem (d.fixedUnipotent_mem_fixedUnipotentSubgroup _ _ _))
      rw [d.fixedTorus_conj_fixedUnipotent]
      exact d.fixedUnipotent_mem_fixedUnipotentSubgroup _ _ _
  rw [d.normalCore_fixedBorelSubgroup_inf_fixedUnipotentSubgroup, Subgroup.mem_bot,
    mul_inv_eq_one, d.fixedTorus_conj_fixedUnipotent, d.fixedUnipotent_inj, mul_one] at h1
  rw [show t = 1 from Units.ext h1.2.2, map_one]

/-- The group of the fixed points is simple. -/
theorem isSimpleGroup_fixedPoints : IsSimpleGroup d.FixedPoints := by
  have : Group.IsPerfect d.FixedPoints := ⟨d.commutator_fixedPoints⟩
  have := d.isPGroup_fixedUnipotentSubgroup.isNilpotent
  have : Nontrivial d.FixedPoints := ⟨⟨d.fixedUnipotent 1 0 0, 1, fun h =>
    one_ne_zero (d.fixedUnipotent_eq_one_iff.1 h).1⟩⟩
  have hB : d.titsSystem.subgroupB = d.fixedBorelSubgroup := d.titsSystem_subgroupB
  refine ⟨fun H _ => ?_⟩
  rcases d.titsSystem.le_normalCore_or_eq_top_of_normal d.isIrreducible_titsSystem
    (hB ▸ d.fixedBorelSubgroup_le_normalizer_fixedUnipotentSubgroup)
    (d.eq_top_of_le d.fixedBorelSubgroup_le_normalClosure_fixedUnipotentSubgroup
      d.fixedWeylRepresentative_mem_normalClosure_fixedUnipotentSubgroup) H with h | h
  · rw [hB, d.normalCore_fixedBorelSubgroup] at h
    exact Or.inl (le_bot_iff.1 h)
  · exact Or.inr h

theorem three_le_fieldExponent : 3 ≤ d.val.fieldExponent := by
  obtain ⟨⟨_, hv⟩, h⟩ := d
  obtain ⟨m, rfl⟩ := (LieTypeIndex.isReeG2_iff_exists _).1 h
  have h : 1 ≤ m := ((LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1)
  have h1 : ValidLieTypeIndex.fieldExponent ⟨_, hv⟩ = 2 * m + 1 :=
    LieTypeIndex.fieldExponent_reeG2 m
  exact (by omega : 3 ≤ 2 * m + 1).trans_eq h1.symm

/-- The Ree groups `²G₂(q)` as groups of rank one. -/
noncomputable def rankOne : RankOne d.FixedPoints (d.FixedPoints ⧸ d.fixedBorelSubgroup) 3
    (3 * d.val.fieldExponent) (3 ^ d.val.fieldExponent - 1) :=
  RankOne.ofDoubleCoset three_ne_zero d.fixedBorelSubgroup d.fixedUnipotentSubgroup
    d.fixedWeylRepresentative d.fixedUnipotentSubgroup_le_fixedBorelSubgroup
    (fun b hb u hu => (Subgroup.mem_normalizer_iff.1
      (d.fixedBorelSubgroup_le_normalizer_fixedUnipotentSubgroup hb) u).1 hu)
    d.fixedWeylRepresentative_notMem_fixedBorelSubgroup
    (fun u hu h => Subgroup.disjoint_def.1
      d.disjoint_fixedUnipotentSubgroup_map_conj_fixedBorelSubgroup hu
      (by rwa [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]))
    (fun g => (d.mem_fixedBorelSubgroup_or_mem_doubleCoset_fixedUnipotentSubgroup g).imp_right
      fun h => by
        obtain ⟨u, hu, b, hb, h⟩ := DoubleCoset.mem_doubleCoset.1 h
        exact ⟨u, hu, b, hb, h⟩)
    (by rw [d.natCard_fixedUnipotentSubgroup, d.fieldOrder_eq_three_pow, ← pow_mul, mul_comm])
    (by rw [d.natCard_fixedBorelSubgroup, d.fieldOrder_eq_three_pow, ← pow_mul, mul_comm 3])
    (by
      have h1 := d.val.fieldExponent_pos
      have h2 : 3 ∣ 3 ^ d.val.fieldExponent := dvd_pow_self 3 h1.ne'
      have h3 : 0 < 3 ^ d.val.fieldExponent := Nat.pow_pos (by decide)
      omega)

/-- **The statement on the simple groups `²G₂(q)`.** -/
theorem simplePrimeOnce {n : ℕ} (hn : AlmostSquarefree n) : SimplePrimeOnce d.Group n := by
  have := d.isSimpleGroup_fixedPoints
  have hk := d.three_le_fieldExponent
  have : Finite d.FixedPoints := by
    refine Nat.finite_of_card_ne_zero ?_
    have h1 := d.rankOne.card_group
    have h2 : 1 < 3 ^ d.val.fieldExponent := Nat.one_lt_pow (by omega) (by decide)
    have h3 : 0 < 3 ^ d.val.fieldExponent - 1 := by omega
    rw [h1]
    positivity
  have huv : d.fixedUnipotent 1 0 0 * d.fixedUnipotent 0 1 0 ≠
      d.fixedUnipotent 0 1 0 * d.fixedUnipotent 1 0 0 := by
    rw [d.fixedUnipotent_mul_fixedUnipotent, d.fixedUnipotent_mul_fixedUnipotent, Ne,
      d.fixedUnipotent_inj]
    rintro ⟨-, -, h⟩
    have h2 : (2 : d.val.Closure) ≠ 0 := by
      have : CharP d.val.Closure 3 := inferInstance
      exact Ring.two_ne_zero (by rw [ringChar.eq d.val.Closure 3]; decide)
    refine h2 ?_
    have h1 := congrArg (Subtype.val : d.val.fixedField → d.val.Closure) h
    simp at h1
    linear_combination -h1
  have hcomm : ¬ IsMulCommutative d.FixedPoints := fun h => huv (h.is_comm.comm _ _)
  refine d.rankOne.simplePrimeOnce (E := 1) (by omega) ?_ (fun L hL e he hLe => ?_)
    (exists_prime_orderOf_eq le_rfl (by omega))
    (DerivedCentralQuotient.mulEquivOfIsSimpleGroup hcomm).symm hn
    (by simpa using hn.2 3 Nat.prime_three (by omega))
  · generalize d.val.fieldExponent = k at hk
    intro e he s hs0 hs
    obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
    · omega
    intro hdvd
    have h3 : 27 ≤ 3 ^ k := by simpa using Nat.pow_le_pow_right three_pos hk
    have h1 := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdvd
    have h2 : 3 ^ k * 3 ≤ 3 ^ (3 * k - 1) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right three_pos (by omega)
    have h4 : (3 ^ k - 1) * (3 ^ 1 - s) ≤ (3 ^ k - 1) * 2 := Nat.mul_le_mul_left _ (by omega)
    have h5 : 1 * 3 ^ (3 * k - 1) ≤ s * 3 ^ (3 * k - 1) := Nat.mul_le_mul_right _ hs0
    omega
  · exact d.rankOne.eq_top_of_relIndex hL (by omega) hLe
      (d.fixedUnipotent_mem_fixedUnipotentSubgroup _ _ _)
      (d.fixedUnipotent_mem_fixedUnipotentSubgroup _ _ _) huv

end ReeG2LieIndex

/-! ## The Suzuki groups -/

namespace Suzuki

variable {m : ℕ}

/-- The element `u(a, b)` of the Suzuki group. -/
noncomputable def unip (a b : GaloisField 2 (2 * m + 1)) : suzukiGroup m :=
  ⟨_, unipotent_mem_suzukiGroup a b⟩

theorem unip_mul (a b c d : GaloisField 2 (2 * m + 1)) :
    unip a b * unip c d = unip (a + c) (b + d + a * c ^ 2 ^ (m + 1)) :=
  Subtype.ext (unipotent_mul_unipotent m a b c d)

theorem unip_inj {a b c d : GaloisField 2 (2 * m + 1)} :
    unip a b = unip c d ↔ a = c ∧ b = d :=
  Subtype.ext_iff.trans (unipotent_inj m)

theorem unip_zero : unip (m := m) 0 0 = 1 := Subtype.ext (unipotent_zero_zero m)

theorem mem_unipotentSubgroupOf {g : suzukiGroup m} :
    g ∈ unipotentSubgroupOf m ↔ ∃ a b, unip a b = g := by
  rw [Subgroup.mem_subgroupOf, mem_unipotentSubgroup]
  exact ⟨fun ⟨a, b, h⟩ => ⟨a, b, Subtype.ext h⟩, fun ⟨a, b, h⟩ => ⟨a, b, congrArg Subtype.val h⟩⟩

/-- The element `h(κ)` of the Suzuki group. -/
noncomputable def tor (κ : (GaloisField 2 (2 * m + 1))ˣ) : suzukiGroup m :=
  ⟨_, torus_mem_suzukiGroup m κ⟩

theorem mem_borelSubgroupOf {g : suzukiGroup m} :
    g ∈ borelSubgroupOf m ↔ ∃ κ a b, tor κ * unip a b = g := by
  rw [Subgroup.mem_subgroupOf, mem_borelSubgroup]
  exact ⟨fun ⟨κ, a, b, h⟩ => ⟨κ, a, b, Subtype.ext h⟩,
    fun ⟨κ, a, b, h⟩ => ⟨κ, a, b, congrArg Subtype.val h⟩⟩

theorem tor_mul_unip_mul_inv (κ : (GaloisField 2 (2 * m + 1))ˣ) (b : GaloisField 2 (2 * m + 1)) :
    tor κ * unip 0 b * (tor κ)⁻¹ = unip 0 (b / (κ : GaloisField 2 (2 * m + 1)) ^ 2 ^ (m + 1)) :=
  Subtype.ext ((torus_mul_unipotent_mul_torus_inv m κ 0 b).trans (by rw [mul_zero]; rfl))

theorem tor_mul_unip_inj {κ κ' : (GaloisField 2 (2 * m + 1))ˣ}
    {a b a' b' : GaloisField 2 (2 * m + 1)} (h : tor κ * unip a b = tor κ' * unip a' b') :
    κ = κ' ∧ a = a' ∧ b = b' := by
  have h1 : κ = κ' := by
    have := congrArg (fun g : suzukiGroup m => ((g : GL (Fin 4) (GaloisField 2 (2 * m + 1))) :
      Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) 0 0) h
    refine Units.ext ?_
    simpa [tor, unip, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply] using this
  subst h1
  exact ⟨rfl, unip_inj.1 (mul_left_cancel h)⟩

theorem card_unipotentSubgroupOf :
    Nat.card (unipotentSubgroupOf m) = 2 ^ (2 * (2 * m + 1)) := by
  let F : GaloisField 2 (2 * m + 1) × GaloisField 2 (2 * m + 1) → unipotentSubgroupOf m :=
    fun x => ⟨unip x.1 x.2, mem_unipotentSubgroupOf.2 ⟨_, _, rfl⟩⟩
  have hF : Function.Bijective F := by
    refine ⟨fun x y h => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := unip_inj.1 (congrArg Subtype.val h)
      exact Prod.ext h1 h2
    · rintro ⟨g, hg⟩
      obtain ⟨a, b, rfl⟩ := mem_unipotentSubgroupOf.1 hg
      exact ⟨(a, b), rfl⟩
  rw [← Nat.card_eq_of_bijective F hF, Nat.card_prod, GaloisField.card 2 _ (by omega), ← pow_add,
    ← two_mul]

theorem card_borelSubgroupOf :
    Nat.card (borelSubgroupOf m) = 2 ^ (2 * (2 * m + 1)) * (2 ^ (2 * m + 1) - 1) := by
  let F : (GaloisField 2 (2 * m + 1))ˣ × GaloisField 2 (2 * m + 1) × GaloisField 2 (2 * m + 1) →
      borelSubgroupOf m :=
    fun x => ⟨tor x.1 * unip x.2.1 x.2.2, mem_borelSubgroupOf.2 ⟨_, _, _, rfl⟩⟩
  have hF : Function.Bijective F := by
    refine ⟨fun x y h => ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := tor_mul_unip_inj (congrArg Subtype.val h)
      exact Prod.ext h1 (Prod.ext h2 h3)
    · rintro ⟨g, hg⟩
      obtain ⟨κ, a, b, rfl⟩ := mem_borelSubgroupOf.1 hg
      exact ⟨(κ, a, b), rfl⟩
  rw [← Nat.card_eq_of_bijective F hF, Nat.card_prod, Nat.card_prod, Nat.card_units,
    GaloisField.card 2 _ (by omega), ← pow_add, ← two_mul, mul_comm]

theorem borelSubgroupOf_conj_mem {b u : suzukiGroup m} (hb : b ∈ borelSubgroupOf m)
    (hu : u ∈ unipotentSubgroupOf m) : b * u * b⁻¹ ∈ unipotentSubgroupOf m :=
  (Subgroup.mem_normalizer_iff.1 (borelSubgroupOf_le_normalizer m hb) u).1 hu

/-- The Suzuki groups as groups of rank one. -/
noncomputable def rankOne (hm : m ≠ 0) : RankOne (suzukiGroup m) (suzukiGroup m ⧸ borelSubgroupOf m)
    2 (2 * (2 * m + 1)) (2 ^ (2 * m + 1) - 1) :=
  have hw : ∀ u ∈ unipotentSubgroupOf m, (weylOf m)⁻¹ * u * weylOf m ∈ borelSubgroupOf m →
      u = 1 := by
    intro u hu h
    obtain ⟨a, b, rfl⟩ := mem_unipotentSubgroupOf.1 hu
    have h1 : (weyl m)⁻¹ * unipotent m a b * weyl m ∈ borelSubgroup m := h
    rw [weyl_inv, weyl_mul_unipotent_mul_weyl_mem_borelSubgroup_iff] at h1
    rw [h1.1, h1.2, unip_zero]
  RankOne.ofDoubleCoset two_ne_zero (borelSubgroupOf m) (unipotentSubgroupOf m) (weylOf m)
    (fun _ h => unipotentSubgroup_le_borelSubgroup m h)
    (fun _ hb _ hu => borelSubgroupOf_conj_mem hb hu)
    (fun h => by
      have h1 := hw (unip 1 0) (mem_unipotentSubgroupOf.2 ⟨_, _, rfl⟩)
        ((borelSubgroupOf m).mul_mem ((borelSubgroupOf m).mul_mem
          ((borelSubgroupOf m).inv_mem h) (mem_borelSubgroupOf.2 ⟨1, 1, 0, by
            rw [show tor (m := m) 1 = 1 from Subtype.ext (map_one _), one_mul]⟩)) h)
      rw [← unip_zero, unip_inj] at h1
      exact one_ne_zero h1.1)
    hw
    (fun g => by
      have hvalid : (LieTypeIndex.suzuki m).Valid := by
        simpa [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
          LieTypeIndex.isDuplicateRepresentative_iff, Nat.one_le_iff_ne_zero] using hm
      have hg : (g : GL (Fin 4) (GaloisField 2 (2 * m + 1))) ∈
          SuzukiLieIndex.finiteFixedSubgroup m hvalid := by
        rw [SuzukiLieIndex.finiteFixedSubgroup_eq_suzukiGroup]
        exact g.property
      by_cases h : ((g : GL (Fin 4) (GaloisField 2 (2 * m + 1))) :
          Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) 0 3 = 0
      · obtain ⟨κ, a, b, hκ⟩ := SuzukiLieIndex.exists_eq_torus_mul_unipotent hg h
        exact Or.inl (mem_borelSubgroup.mpr ⟨κ, a, b, hκ.symm⟩)
      · obtain ⟨a, b, κ, c, d, hκ⟩ :=
          SuzukiLieIndex.exists_eq_unipotent_mul_weyl_mul_torus_mul_unipotent hg h
        exact Or.inr ⟨unip a b, mem_unipotentSubgroupOf.2 ⟨_, _, rfl⟩, tor κ * unip c d,
          mem_borelSubgroupOf.2 ⟨_, _, _, rfl⟩, Subtype.ext hκ⟩)
    card_unipotentSubgroupOf card_borelSubgroupOf (by
      have h2 : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := pow_succ' _ _
      have h3 : 0 < 2 ^ (2 * m) := Nat.pow_pos (by decide)
      omega)

/-- The subgroup of the elements `u(0, b)`. -/
def centre (m : ℕ) : Subgroup (suzukiGroup m) where
  carrier := {g | ∃ b, unip 0 b = g}
  mul_mem' := by
    rintro _ _ ⟨b, rfl⟩ ⟨c, rfl⟩
    exact ⟨b + c, by rw [unip_mul]; simp⟩
  one_mem' := ⟨0, unip_zero⟩
  inv_mem' := by
    rintro _ ⟨b, rfl⟩
    refine ⟨b, eq_inv_of_mul_eq_one_left ?_⟩
    rw [unip_mul, ← unip_zero, unip_inj]
    simp [CharTwo.add_self_eq_zero]

theorem mem_centre {g : suzukiGroup m} : g ∈ centre m ↔ ∃ b, unip 0 b = g := Iff.rfl

theorem card_centre : Nat.card (centre m) = 2 ^ (2 * m + 1) := by
  let F : GaloisField 2 (2 * m + 1) → centre m := fun b => ⟨unip 0 b, b, rfl⟩
  have hF : Function.Bijective F := by
    refine ⟨fun x y h => (unip_inj.1 (congrArg Subtype.val h)).2, ?_⟩
    rintro ⟨_, b, rfl⟩
    exact ⟨b, rfl⟩
  rw [← Nat.card_eq_of_bijective F hF, GaloisField.card 2 _ (by omega)]

/-- The map `a ↦ a ^ (1 + θ)` is injective. -/
theorem eq_of_mul_pow_eq {a c : GaloisField 2 (2 * m + 1)}
    (h : a * a ^ 2 ^ (m + 1) = c * c ^ 2 ^ (m + 1)) : a = c := by
  have h2 := congrArg (· ^ 2 ^ (m + 1)) h
  simp only [mul_pow, pow_two_pow_succ_pow_two_pow_succ] at h2
  have h0 : ∀ x : GaloisField 2 (2 * m + 1), x * x ^ 2 ^ (m + 1) = 0 → x = 0 := fun x hx =>
    (mul_eq_zero.1 hx).elim id fun h => (pow_eq_zero_iff (by positivity)).1 h
  by_cases hc : c * c ^ 2 ^ (m + 1) = 0
  · rw [h0 a (h.trans hc), h0 c hc]
  · refine mul_right_cancel₀ hc ?_
    linear_combination h2 - a * h

/-- **The statement on the Suzuki groups.** -/
theorem simplePrimeOnce (hm : m ≠ 0) {T : Type} [Group T] (e : suzukiGroup m ≃* T) {n : ℕ}
    (hn : AlmostSquarefree n) : SimplePrimeOnce T n := by
  have := isSimpleGroup_suzukiGroup m hm
  have hk : 3 ≤ 2 * m + 1 := by omega
  have hcomm : ∀ u ∈ unipotentSubgroupOf m, ∀ z ∈ centre m, u * z = z * u := by
    rintro u hu _ ⟨c, rfl⟩
    obtain ⟨a, b, rfl⟩ := mem_unipotentSubgroupOf.1 hu
    rw [unip_mul, unip_mul, unip_inj]
    simp [add_comm]
  have hZU : centre m ≤ unipotentSubgroupOf m := by
    rintro _ ⟨b, rfl⟩
    exact mem_unipotentSubgroupOf.2 ⟨_, _, rfl⟩
  have hsq : ∀ a b : GaloisField 2 (2 * m + 1), unip a b * unip a b =
      unip 0 (a * a ^ 2 ^ (m + 1)) := fun a b => by
    rw [unip_mul, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_add]
  have hconj : ∀ (κ : (GaloisField 2 (2 * m + 1))ˣ) (a b c : GaloisField 2 (2 * m + 1)),
      tor κ * unip a b * unip 0 c * (tor κ * unip a b)⁻¹ =
        unip 0 (c / (κ : GaloisField 2 (2 * m + 1)) ^ 2 ^ (m + 1)) := fun κ a b c => by
    rw [← tor_mul_unip_mul_inv, mul_assoc (tor κ),
      hcomm _ (mem_unipotentSubgroupOf.2 ⟨a, b, rfl⟩) _ ⟨c, rfl⟩]
    group
  have hstab : stabilizer (suzukiGroup m) (rankOne hm).o = borelSubgroupOf m :=
    stabilizer_quotient _
  have hZB : ∀ b ∈ stabilizer (suzukiGroup m) (rankOne hm).o, ∀ z ∈ centre m,
      b * z * b⁻¹ ∈ centre m := by
    rw [hstab]
    rintro b hb _ ⟨c, rfl⟩
    obtain ⟨κ, a, b, rfl⟩ := mem_borelSubgroupOf.1 hb
    exact ⟨_, (hconj κ a b c).symm⟩
  refine (rankOne hm).simplePrimeOnce (E := 2) (by omega) ?_ (fun L hL i hi hLi => ?_)
    (exists_prime_orderOf_two_eq (by omega) (by omega)) e hn (by simpa using hn.1)
  · generalize 2 * m + 1 = k at hk
    intro e he s hs0 hs hdvd
    have h3 : 8 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right two_pos hk
    have h1 := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdvd
    obtain rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 := by omega
    · omega
    · obtain rfl : s = 1 := by omega
      have h2 : 2 ^ k ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right two_pos (by omega)
      omega
    · obtain rfl | hk4 : k = 3 ∨ 4 ≤ k := by omega
      · obtain rfl | rfl | rfl : s = 1 ∨ s = 2 ∨ s = 3 := by omega
        · exact absurd hdvd (by decide)
        · exact absurd hdvd (by decide)
        · exact absurd hdvd (by decide)
      · have h2 : 2 ^ k * 2 ^ 2 ≤ 2 ^ (2 * k - 2) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
        have h4 : (2 ^ k - 1) * (2 ^ 2 - s) ≤ (2 ^ k - 1) * 3 := Nat.mul_le_mul_left _ (by omega)
        have h5 : 1 * 2 ^ (2 * k - 2) ≤ s * 2 ^ (2 * k - 2) := Nat.mul_le_mul_right _ hs0
        omega
  · rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · obtain ⟨κ, hκ⟩ : ∃ κ : GaloisField 2 (2 * m + 1), κ ^ 2 ^ (m + 1) ≠ κ := by
        obtain ⟨κ, hκ⟩ := (exists_pow_two_pow_succ_ne_sq_iff (n := m)).2 hm
        by_contra! h
        have h1 := pow_two_pow_succ_pow_two_pow_succ (n := m) (κ : GaloisField 2 (2 * m + 1))
        rw [h, h] at h1
        exact hκ ((h _).trans h1)
      refine (rankOne hm).eq_top_of_relIndex hL hi2 hLi (u := unip 1 0) (v := unip κ 0)
        (mem_unipotentSubgroupOf.2 ⟨_, _, rfl⟩) (mem_unipotentSubgroupOf.2 ⟨_, _, rfl⟩) fun h => ?_
      rw [unip_mul, unip_mul, unip_inj] at h
      exact hκ (by simpa using h.2)
    obtain rfl : i = 2 := by omega
    by_cases hZL : centre m ≤ L
    · have h1 := (rankOne hm).normalClosure_le hL hZL hZB
      rcases Subgroup.Normal.eq_bot_or_eq_top
        (Subgroup.normalClosure (centre m : Set (suzukiGroup m))) with h | h
      · have h2 : unip (m := m) 0 1 ∈ Subgroup.normalClosure (centre m : Set (suzukiGroup m)) :=
          Subgroup.subset_normalClosure ⟨1, rfl⟩
        rw [h, Subgroup.mem_bot, ← unip_zero, unip_inj] at h2
        exact absurd h2.2 one_ne_zero
      · exact top_le_iff.1 (h ▸ h1)
    refine absurd (RankOne.card_inf_of_sq (by omega) card_unipotentSubgroupOf card_centre ?_ ?_ hLi
      hZL) ((rankOne hm).card_inf_ne hk rfl hL hZU ?_ hZB hcomm ?_)
    · intro u hu
      obtain ⟨a, b, rfl⟩ := mem_unipotentSubgroupOf.1 hu
      exact ⟨_, (hsq a b).symm⟩
    · intro u hu v hv h
      obtain ⟨a, b, rfl⟩ := mem_unipotentSubgroupOf.1 hu
      obtain ⟨c, d, rfl⟩ := mem_unipotentSubgroupOf.1 hv
      rw [hsq, hsq, unip_inj] at h
      obtain rfl := eq_of_mul_pow_eq h.2
      refine ⟨d - b, eq_inv_mul_of_mul_eq ?_⟩
      rw [unip_mul, unip_inj]
      simp
    · rintro _ ⟨b, rfl⟩
      rw [hsq, ← unip_zero]
      simp
    · rw [hstab]
      rintro b hb _ ⟨c, rfl⟩ hc h
      obtain ⟨κ, a, b, rfl⟩ := mem_borelSubgroupOf.1 hb
      have h1 := hconj κ a b c
      rw [h, mul_inv_cancel_right, unip_inj] at h1
      have hc0 : c ≠ 0 := fun h => hc (h ▸ unip_zero)
      have h2 : (κ : GaloisField 2 (2 * m + 1)) ^ 2 ^ (m + 1) = 1 := by
        have h3 := h1.2
        rw [eq_div_iff (pow_ne_zero _ κ.ne_zero)] at h3
        exact mul_left_cancel₀ hc0 (h3.trans (mul_one c).symm)
      have h4 : κ = 1 := Units.ext
        ((bijective_iterateFrobenius (GaloisField 2 (2 * m + 1)) 2 (m + 1)).1 (by
          rw [iterateFrobenius_def, iterateFrobenius_def, h2, Units.val_one, one_pow]))
      rw [h4, show tor (m := m) 1 = 1 from Subtype.ext (map_one _), one_mul]
      exact mem_unipotentSubgroupOf.2 ⟨_, _, rfl⟩

end Suzuki

end TauCeti

namespace OrbitCover.Squarefree

open TauCeti

variable {n : ℕ} (hn : AlmostSquarefree n)
include hn

/-- **The statement on the Suzuki groups `Sz(q)` of the classification.** -/
theorem simplePrimeOnce_lie_suzuki {m : ℕ} (hv : (LieTypeIndex.suzuki m).Valid) :
    SimplePrimeOnce (ValidLieTypeIndex.Group ⟨_, hv⟩) n := by
  have hm : 1 ≤ m := ((LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1)
  unfold ValidLieTypeIndex.Group
  rw [ValidLieTypeIndex.steinberg_suzuki]
  have h : SimplePrimeOnce (SuzukiLieIndex.of m hv).Group n :=
    Suzuki.simplePrimeOnce (by omega) (SuzukiLieIndex.groupEquivSuzukiGroup m hv).symm hn
  exact h

/-- **The statement on the Ree groups `²G₂(q)` of the classification.** -/
theorem simplePrimeOnce_lie_reeG2 {m : ℕ} (hv : (LieTypeIndex.reeG2 m).Valid) :
    SimplePrimeOnce (ValidLieTypeIndex.Group ⟨_, hv⟩) n := by
  unfold ValidLieTypeIndex.Group
  rw [ValidLieTypeIndex.steinberg_reeG2]
  have h := ReeG2LieIndex.simplePrimeOnce ⟨⟨_, hv⟩, by simp⟩ hn
  exact h

end OrbitCover.Squarefree
