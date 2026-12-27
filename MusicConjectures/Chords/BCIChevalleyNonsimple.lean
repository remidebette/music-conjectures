module

public import MusicConjectures.Chords.BCIChevalleySylow
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Commutator.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.SimplyLaced
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.NotG2
public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Subgroups of small index contain the root groups that are not simple

Let `U` be the product of the positive root groups of a Chevalley group over a field with `q`
elements, a power of `p`, and `V` the product of those which are not simple. A subgroup `L` such
that `L ∩ U` has a small index in `U` contains `V`:

* `ChevalleyDatum.V_le_of_relIndex_eq_prime`: index `p`, if no structure constant is 0 in the field:
  this is so for the types `A`, `D`, `E` (`structureConstant_ne_zero_of_isSimplyLaced`), and for
  all types but `G₂` if `p` is odd (`structureConstant_ne_zero_of_ne_G2`).
* `ChevalleyDatum.V_le_of_relIndex_eq_four`: index 4, for the types `A`, `D`, `E`, `p = 2` and
  `q ≥ 4`.

The first is the formula for the commutators of the root groups, from the highest roots down. For
the second, let `T` be a subgroup of index 2 between `L ∩ U` and `U`, and `γ = α + β` a sum of
positive roots. `T` contains some `x_α(a)` and some `x_β(c)`, with `a` and `c` not 0, and one of
`x_β(s)`, `x_α(r)`, `x_α(r) x_β(s)`. For `r = z/c` and `s = z/a`, a commutator of two of these
elements is `x_γ(±z)`, and it is in `L`.

R. Steinberg, *Lectures on Chevalley Groups*, §3, Lemma 15; R. W. Carter, *Simple Groups of Lie
Type*, §5.2.
-/

@[expose] public section

open Multiplicative
open scoped commutatorElement

/-- A subgroup which contains a subgroup of index `p` of a `p`-group `U` contains the commutators of
`U`. -/
theorem Subgroup.commutator_le_of_relIndex_eq_prime {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] {U K : Subgroup G} (hU : IsPGroup p U) (h : K.relIndex U = p) : ⁅U, U⁆ ≤ K := by
  have hp : p.Prime := Fact.out
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hU
  have hi : (K.subgroupOf U).index = p := h
  have hn0 : n ≠ 0 := by
    rintro rfl
    have := (K.subgroupOf U).index_dvd_card
    rw [hi, hn, pow_zero] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have : (K.subgroupOf U).Normal :=
    Subgroup.normal_of_index_eq_minFac_card (by rw [hi, hn, hp.pow_minFac hn0])
  have hc : Nat.card (U ⧸ K.subgroupOf U) = p := hi
  have hcyc := isCyclic_of_prime_card hc
  have h1 : _root_.commutator U ≤ K.subgroupOf U :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.1 ⟨⟨IsCyclic.commGroup.mul_comm⟩⟩
  rw [Subgroup.commutator_le]
  intro x hx y hy
  have h2 : ⁅(⟨x, hx⟩ : U), ⟨y, hy⟩⁆ ∈ K.subgroupOf U :=
    h1 (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  exact h2

/-- Between a subgroup of index 4 and a 2-group `U` there is a subgroup of index 2 in `U`. -/
theorem Subgroup.exists_relIndex_eq_two_of_relIndex_eq_four {G : Type*} [Group G] [Finite G]
    {U L : Subgroup G} (hU : IsPGroup 2 U) (h : L.relIndex U = 4) :
    ∃ T ≤ U, T.relIndex U = 2 ∧ L.relIndex T = 2 := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hU
  have h1 := L.relIndex_mul_card U
  rw [h, hn] at h1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := by
    refine ⟨n - 2, ?_⟩
    have : 2 ^ 2 ∣ 2 ^ n := ⟨_, h1.symm⟩
    have := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 this
    omega
  have h2 : Nat.card (L ⊓ U : Subgroup G) = 2 ^ m := by
    rw [pow_add] at h1
    omega
  obtain ⟨T, hT, hLT, hTU⟩ := Sylow.exists_subgroup_card_pow_prime_le_le Nat.prime_two
    (n := m + 1) (H := L ⊓ U) (L := U) (by rw [h2]; exact pow_dvd_pow 2 (by omega))
    (by rw [hn]; exact pow_dvd_pow 2 (by omega)) inf_le_right
  have hpos : 0 < 2 ^ m := by positivity
  refine ⟨T, hTU, Nat.eq_of_mul_eq_mul_right hpos ?_, Nat.eq_of_mul_eq_mul_right hpos ?_⟩
  · have := T.relIndex_mul_card U
    rw [inf_eq_left.2 hTU, hT, hn, pow_succ, pow_add] at this
    linarith
  · have := L.relIndex_mul_card T
    rw [le_antisymm (inf_le_inf_left L hTU) (le_inf inf_le_left hLT), hT, h2, pow_succ] at this
    linarith

namespace TauCeti.DynkinType

variable {t : DynkinType} {ht : t.Valid} {α β γ : Fin t.numRoots}

/-- In the types `A`, `D`, `E`, `α + β` and `β - α` are not both roots. -/
theorem sub_notMem_range_root_of_isSimplyLaced (hs : t.IsSimplyLaced)
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β) :
    (t.simplyConnectedRootDatum ht).root β - (t.simplyConnectedRootDatum ht).root α ∉
      Set.range (t.simplyConnectedRootDatum ht).root := by
  rintro ⟨δ, hδ⟩
  set P := t.simplyConnectedRootDatum ht
  have hc : ∀ i j, P.pairing i j = P.pairing j i :=
    t.pairing_simplyConnectedRootDatum_comm ht hs
  have h1 : ∀ k, P.pairing γ k = P.pairing α k + P.pairing β k := fun k => by
    rw [← P.root_coroot'_eq_pairing, hγ, map_add, P.root_coroot'_eq_pairing,
      P.root_coroot'_eq_pairing]
  have h2 : ∀ k, P.pairing δ k = P.pairing β k - P.pairing α k := fun k => by
    rw [← P.root_coroot'_eq_pairing, hδ, map_sub, P.root_coroot'_eq_pairing,
      P.root_coroot'_eq_pairing]
  have := h1 α
  have := h1 β
  have := h1 γ
  have := h2 α
  have := h2 β
  have := h2 δ
  have := hc α β
  have := hc α γ
  have := hc β γ
  have := hc α δ
  have := hc β δ
  simp only [P.pairing_same] at *
  omega

/-- In the types `A`, `D`, `E`, the structure constants of the sums of roots are 1 and -1. -/
theorem structureConstant_eq_one_or_of_isSimplyLaced (hs : t.IsSimplyLaced)
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β) :
    t.structureConstant ht α β = 1 ∨ t.structureConstant ht α β = -1 := by
  let _ := t.isReduced_simplyConnectedRootDatum ht
  have h := structureConstant_eq_natCast_or_eq_neg_natCast (ht := ht) ⟨γ, hγ⟩
  rw [RootPairing.chainBotCoeff_eq_zero_iff.2
    (.inr (sub_notMem_range_root_of_isSimplyLaced hs hγ))] at h
  simpa using h

theorem structureConstant_ne_zero_of_isSimplyLaced (hs : t.IsSimplyLaced) (K : Type*) [Field K]
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β) :
    ((t.structureConstant ht α β : ℤ) : K) ≠ 0 := by
  rcases structureConstant_eq_one_or_of_isSimplyLaced hs hγ with h | h <;> rw [h] <;> simp

/-- In all types but `G₂`, the structure constants of the sums of roots are not 0 in a field of odd
characteristic. -/
theorem structureConstant_ne_zero_of_ne_G2 (hG : t ≠ G2) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β) :
    ((t.structureConstant ht α β : ℤ) : K) ≠ 0 := by
  have := isNotG2_rationalRootSystem_of_ne_G2 (ht := ht) hG
  have hb : (t.simplyConnectedRootDatum ht).chainBotCoeff α β ≤ 1 := by
    rw [← t.chainBotCoeff_rationalRootSystem ht]
    have hγQ : (t.rationalRootSystem ht).root γ =
        (t.rationalRootSystem ht).root α + (t.rationalRootSystem ht).root β := by
      simpa only [one_nsmul] using
        (t.root_rationalRootSystem_eq_nsmul_add_iff ht α β γ 1).mpr (by rwa [one_nsmul])
    rw [(t.rationalRootSystem ht).chainBotCoeff_if_one_zero ⟨γ, hγQ⟩]
    split_ifs <;> omega
  have h := structureConstant_eq_natCast_or_eq_neg_natCast (ht := ht) ⟨γ, hγ⟩
  interval_cases (t.simplyConnectedRootDatum ht).chainBotCoeff α β <;>
    rcases h with h | h <;> rw [h] <;> norm_num <;> simpa using h2

namespace ChevalleyDatum

universe v

variable (D : ChevalleyDatum t ht) (K : Type v) [Field K]

/-- The formula for the commutators of two root groups, modulo the roots `2α + β` and `α + 2β`, for
all types but `G₂`. -/
theorem exists_commutatorElement_eq (hG : t ≠ G2)
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β)
    {N : Subgroup (D.points K)}
    (hN : ∀ δ, ((t.simplyConnectedRootDatum ht).root δ =
        (t.simplyConnectedRootDatum ht).root γ + (t.simplyConnectedRootDatum ht).root α ∨
      (t.simplyConnectedRootDatum ht).root δ =
        (t.simplyConnectedRootDatum ht).root γ + (t.simplyConnectedRootDatum ht).root β) →
      ∀ w, D.rootSubgroupPoints δ K w ∈ N) (u v : K) :
    ∃ n ∈ N, ⁅D.rootSubgroupPoints α K (ofAdd u), D.rootSubgroupPoints β K (ofAdd v)⁆ =
      D.rootSubgroupPoints γ K (ofAdd ((t.structureConstant ht α β : K) * (u * v))) * n := by
  have := isNotG2_rationalRootSystem_of_ne_G2 (ht := ht) hG
  set P := t.simplyConnectedRootDatum ht
  have hγQ : (t.rationalRootSystem ht).root γ =
      (t.rationalRootSystem ht).root α + (t.rationalRootSystem ht).root β := by
    simpa only [one_nsmul] using
      (t.root_rationalRootSystem_eq_nsmul_add_iff ht α β γ 1).mpr (by rwa [one_nsmul])
  have hlin := (t.rationalRootSystem ht).linearIndependent_of_add_mem_range_root' ⟨γ, hγQ⟩
  by_cases h1 : 2 • P.root α + P.root β ∈ Set.range P.root
  · obtain ⟨δ, hδ⟩ := h1
    exact ⟨_, hN δ (.inl (by rw [hδ, hγ]; module)) _,
      D.commutatorElement_rootSubgroup_of_root_eq_two_nsmul_add hγ hδ
        (three_nsmul_add_notMem_range_root α β) (add_two_nsmul_notMem_range_root hlin ⟨δ, hδ⟩)
        K u v⟩
  · by_cases h2 : P.root α + 2 • P.root β ∈ Set.range P.root
    · obtain ⟨δ, hδ⟩ := h2
      have h3 : P.root α + 3 • P.root β ∉ Set.range P.root := by
        rw [add_comm]
        exact three_nsmul_add_notMem_range_root β α
      exact ⟨_, hN δ (.inr (by rw [hδ, hγ]; module)) _,
        D.commutatorElement_rootSubgroup_of_root_eq_add_two_nsmul hγ hδ h1 h3 K u v⟩
    · exact ⟨1, one_mem _, by
        rw [mul_one]
        exact D.commutatorElement_rootSubgroup_of_root_eq_add hγ h1 h2 K u v⟩

/-- To show that a subgroup contains the root groups of the positive roots that are not simple, one
can take them from the highest roots down. -/
theorem nonsimple_le_of_forall {N : Subgroup (D.points K)}
    (h : ∀ α i γ, (t.simplyConnectedBase ht).IsPos α → (t.simplyConnectedBase ht).IsPos i →
      (t.simplyConnectedRootDatum ht).root γ =
        (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root i →
      (∀ δ, (t.simplyConnectedBase ht).height γ < (t.simplyConnectedBase ht).height δ →
        ∀ w, D.rootSubgroupPoints δ K w ∈ N) → ∀ w, D.rootSubgroupPoints γ K w ∈ N) :
    D.subsystemPoints (posRoots (t.rationalRootSystem ht) (t.rationalBase ht) \
      (t.rationalBase ht).support) K ≤ N := by
  let _ := t.isReduced_simplyConnectedRootDatum ht
  set b := t.simplyConnectedBase ht
  have key : ∀ γ, b.IsPos γ → γ ∉ b.support → ∀ w, D.rootSubgroupPoints γ K w ∈ N := by
    by_contra! hc
    obtain ⟨γ₀, h1, h2, w₀, h3⟩ := hc
    obtain ⟨γ, ⟨hγ, hγ', w, hw⟩, hmax⟩ := Set.exists_max_image
      {γ | b.IsPos γ ∧ γ ∉ b.support ∧ ∃ w, D.rootSubgroupPoints γ K w ∉ N} b.height
      (Set.toFinite _) ⟨γ₀, h1, h2, w₀, h3⟩
    obtain ⟨i, hi, α, hα, e⟩ := exists_isPos_root_eq_add_of_notMem_support hγ hγ'
    refine hw (h α i γ hα (RootPairing.Base.isPos_of_mem_support hi) e (fun δ hδ w' => ?_) w)
    by_contra hw'
    have h4 := b.isPos_iff.1 hγ
    refine absurd (hmax δ ⟨b.isPos_iff.2 (h4.trans hδ), fun hs => ?_, w', hw'⟩) (not_le.2 hδ)
    rw [b.height_one_of_mem_support hs] at hδ
    omega
  refine D.subsystemPoints_le_iff.2 fun γ hγ w => key γ ?_ ?_ w
  · have := hγ.1
    rwa [t.posRoots_rationalRootSystem ht, mem_posRoots] at this
  · have := hγ.2
    rwa [t.support_rationalBase ht] at this

/-- If no structure constant is 0 in the field, the root groups of the positive roots that are not
simple are generated by commutators of positive root groups. -/
theorem nonsimple_le_of_commutator_le (hG : t ≠ G2)
    (hk : ∀ α β γ, (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β →
      ((t.structureConstant ht α β : ℤ) : K) ≠ 0)
    {N : Subgroup (D.points K)} (hN : ⁅D.positivePoints K, D.positivePoints K⁆ ≤ N) :
    D.subsystemPoints (posRoots (t.rationalRootSystem ht) (t.rationalBase ht) \
      (t.rationalBase ht).support) K ≤ N := by
  have hpos : ∀ δ, (t.simplyConnectedBase ht).IsPos δ → ∀ w,
      D.rootSubgroupPoints δ K w ∈ D.positivePoints K := fun δ hδ w =>
    D.rootSubgroupPoints_mem_positivePoints K
      (by rwa [t.posRoots_rationalRootSystem ht, mem_posRoots]) w
  refine D.nonsimple_le_of_forall K fun α i γ hα hi hγ hhigh w => ?_
  have hα' := (t.simplyConnectedBase ht).isPos_iff.1 hα
  have hi' := (t.simplyConnectedBase ht).isPos_iff.1 hi
  obtain ⟨n, hn, e⟩ := D.exists_commutatorElement_eq K hG hγ (N := N) (by
    rintro δ (hδ | hδ) <;> refine hhigh δ ?_ <;>
      rw [(t.simplyConnectedBase ht).height_add hδ] <;> omega)
    ((t.structureConstant ht α i : K)⁻¹ * w.toAdd) 1
  have h1 := hN (Subgroup.commutator_mem_commutator
    (hpos α hα (ofAdd ((t.structureConstant ht α i : K)⁻¹ * w.toAdd))) (hpos i hi (ofAdd 1)))
  rw [e, mul_one, mul_inv_cancel_left₀ (hk α i γ hγ), ofAdd_toAdd] at h1
  exact (N.mul_mem_cancel_right hn).1 h1

/-- For the types `A`, `D`, `E` in characteristic 2, over a field with more than 2 elements: the
commutators of a subgroup of index 2 of `U` give the root groups of the positive roots that are not
simple. -/
theorem nonsimple_le_of_index_two (hs : t.IsSimplyLaced) [CharP K 2] (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1)
    {T N : Subgroup (D.points K)}
    (hT : ∀ x ∈ D.positivePoints K, ∀ y ∈ D.positivePoints K, x ∉ T → y ∉ T → x * y ∈ T)
    (hN : ⁅T, T⁆ ≤ N) :
    D.subsystemPoints (posRoots (t.rationalRootSystem ht) (t.rationalBase ht) \
      (t.rationalBase ht).support) K ≤ N := by
  have hpos : ∀ δ, (t.simplyConnectedBase ht).IsPos δ → ∀ w,
      D.rootSubgroupPoints δ K w ∈ D.positivePoints K := fun δ hδ w =>
    D.rootSubgroupPoints_mem_positivePoints K
      (by rwa [t.posRoots_rationalRootSystem ht, mem_posRoots]) w
  -- `T` contains an element of each positive root group, other than 1
  have hne : ∀ δ, (t.simplyConnectedBase ht).IsPos δ →
      ∃ a : K, a ≠ 0 ∧ D.rootSubgroupPoints δ K (ofAdd a) ∈ T := by
    intro δ hδ
    obtain ⟨a, ha0, ha1⟩ := hK
    by_cases h1 : D.rootSubgroupPoints δ K (ofAdd 1) ∈ T
    · exact ⟨1, one_ne_zero, h1⟩
    by_cases h2 : D.rootSubgroupPoints δ K (ofAdd a) ∈ T
    · exact ⟨a, ha0, h2⟩
    refine ⟨a + 1, fun h => ha1 (by rw [eq_neg_of_add_eq_zero_left h, CharTwo.neg_eq]), ?_⟩
    rw [ofAdd_add, map_mul]
    exact hT _ (hpos δ hδ _) _ (hpos δ hδ _) h2 h1
  refine D.nonsimple_le_of_forall K fun α β γ hα hβ hγ _ w => ?_
  have hsum : ∀ {α β γ : Fin t.numRoots}, (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β →
      2 • (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∉
        Set.range (t.simplyConnectedRootDatum ht).root := by
    rintro α β γ hγ ⟨δ, hδ⟩
    exact sub_notMem_range_root_of_isSimplyLaced hs (α := α) (β := γ) (γ := δ)
      (by rw [hδ, hγ]; module) ⟨β, by rw [hγ]; module⟩
  have h2 := hsum hγ
  have h3 : (t.simplyConnectedRootDatum ht).root α + 2 • (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root := by
    rw [add_comm]
    exact hsum (hγ.trans (add_comm _ _))
  have hf := D.commutatorElement_rootSubgroup_of_root_eq_add hγ h2 h3 K
  have hk := structureConstant_ne_zero_of_isSimplyLaced (ht := ht) hs K hγ
  set k := ((t.structureConstant ht α β : ℤ) : K)
  obtain ⟨a, ha, haT⟩ := hne α hα
  obtain ⟨c, hc, hcT⟩ := hne β hβ
  have hw : ∀ r s : K, r * s = k⁻¹ * w.toAdd →
      D.rootSubgroupPoints γ K (ofAdd (k * (r * s))) = D.rootSubgroupPoints γ K w := by
    intro r s h
    rw [h, mul_inv_cancel_left₀ hk, ofAdd_toAdd]
  have e1 : a * (a⁻¹ * (k⁻¹ * w.toAdd)) = k⁻¹ * w.toAdd := mul_inv_cancel_left₀ ha _
  have e2 : k⁻¹ * w.toAdd * c⁻¹ * c = k⁻¹ * w.toAdd := inv_mul_cancel_right₀ hc _
  set s := a⁻¹ * (k⁻¹ * w.toAdd)
  set r := k⁻¹ * w.toAdd * c⁻¹
  by_cases hsT : D.rootSubgroupPoints β K (ofAdd s) ∈ T
  · rw [← hw a s e1, ← hf]
    exact hN (Subgroup.commutator_mem_commutator haT hsT)
  by_cases hrT : D.rootSubgroupPoints α K (ofAdd r) ∈ T
  · rw [← hw r c e2, ← hf]
    exact hN (Subgroup.commutator_mem_commutator hrT hcT)
  have h4 := hT _ (hpos α hα _) _ (hpos β hβ _) hrT hsT
  have h5 := hN (Subgroup.commutator_mem_commutator haT h4)
  have h6 : Commute (D.rootSubgroupPoints α K (ofAdd a)) (D.rootSubgroupPoints α K (ofAdd r)) :=
    (Commute.all _ _).map _
  have h7 : Commute (D.rootSubgroupPoints α K (ofAdd r))
      (D.rootSubgroupPoints γ K (ofAdd (k * (a * s)))) :=
    D.commute_rootSubgroup_of_root_eq_add hγ (by rwa [hγ, ← add_assoc, ← two_nsmul]) K _ _
  rw [commutatorElement_mul_right_eq_mul_conj, commutatorElement_eq_one_iff_commute.2 h6, one_mul,
    hf, h7.eq, mul_inv_cancel_right, hw a s e1] at h5
  exact h5

section RootGroups

variable {K} {p f : ℕ} (hK : Nat.card K = p ^ f)

theorem map_rootGroups_U :
    (D.rootGroups K hK).U.map (D.elementarySubgroup K).subtype = D.positivePoints K := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (D.mem_rootGroups_U_iff K hK y).1 hy
  · intro hx
    exact ⟨⟨x, D.positivePoints_le_elementarySubgroup K hx⟩, (D.mem_rootGroups_U_iff K hK _).2 hx,
      rfl⟩

theorem V_le_iff {L : Subgroup (D.elementarySubgroup K)} :
    (D.rootGroups K hK).V ≤ L ↔
      D.subsystemPoints (posRoots (t.rationalRootSystem ht) (t.rationalBase ht) \
        (t.rationalBase ht).support) K ≤ L.map (D.elementarySubgroup K).subtype := by
  constructor
  · intro h x hx
    exact ⟨⟨x, D.subsystemPoints_le_elementarySubgroup K _ hx⟩, h hx, rfl⟩
  · intro h x hx
    obtain ⟨y, hy, e⟩ := h hx
    rwa [← Subtype.ext e]

/-- A subgroup which contains `U` contains `V`. -/
theorem V_le_of_relIndex_eq_one {L : Subgroup (D.elementarySubgroup K)}
    (h : L.relIndex (D.rootGroups K hK).U = 1) : (D.rootGroups K hK).V ≤ L :=
  le_sup_left.trans (Subgroup.relIndex_eq_one.1 h)

/-- If no structure constant is 0 in the field, a subgroup `L` such that `L ∩ U` has index `p` in
`U` contains `V`. -/
theorem V_le_of_relIndex_eq_prime [Finite K] [Fact p.Prime] (hG : t ≠ G2)
    (hk : ∀ α β γ, (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β →
      ((t.structureConstant ht α β : ℤ) : K) ≠ 0)
    {L : Subgroup (D.elementarySubgroup K)} (h : L.relIndex (D.rootGroups K hK).U = p) :
    (D.rootGroups K hK).V ≤ L := by
  refine (D.V_le_iff hK).2 (D.nonsimple_le_of_commutator_le K hG hk ?_)
  rw [← D.map_rootGroups_U hK, ← Subgroup.map_commutator]
  exact Subgroup.map_mono
    (Subgroup.commutator_le_of_relIndex_eq_prime (D.rootGroups K hK).isPGroup h)

/-- For the types `A`, `D`, `E` in characteristic 2, over a field with more than 2 elements, a
subgroup `L` such that `L ∩ U` has index 4 in `U` contains `V`. -/
theorem V_le_of_relIndex_eq_four {hK : Nat.card K = 2 ^ f} [Finite K] (hs : t.IsSimplyLaced)
    (hf : 1 < f) {L : Subgroup (D.elementarySubgroup K)}
    (h : L.relIndex (D.rootGroups K hK).U = 4) : (D.rootGroups K hK).V ≤ L := by
  let _ := Fintype.ofFinite K
  have hK' : Fintype.card K = 2 ^ f := by rw [← Nat.card_eq_fintype_card, hK]
  have : CharP K 2 := charP_of_card_eq_prime_pow hK'
  have h01 : ∃ a : K, a ≠ 0 ∧ a ≠ 1 := by
    classical
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {0, 1})
      (t := (Finset.univ : Finset K)) (Finset.card_le_two.trans_lt (by
        rw [Finset.card_univ, hK']
        exact lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right two_pos hf)))
    exact ⟨a, by simpa using ha⟩
  have hU : IsPGroup 2 (D.rootGroups K hK).U := (D.rootGroups K hK).isPGroup
  obtain ⟨T, hTU, h1, h2⟩ := Subgroup.exists_relIndex_eq_two_of_relIndex_eq_four hU h
  refine (D.V_le_iff hK).2 (D.nonsimple_le_of_index_two K hs h01
    (T := T.map (D.elementarySubgroup K).subtype) ?_ ?_)
  · rw [← D.map_rootGroups_U hK]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxT hyT
    refine ⟨x * y, ?_, map_mul _ _ _⟩
    have := (Subgroup.mul_mem_iff_of_index_two h1 (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)).2
      (iff_of_false (fun h => hxT ⟨x, h, rfl⟩) (fun h => hyT ⟨y, h, rfl⟩))
    exact this
  · rw [← Subgroup.map_commutator]
    exact Subgroup.map_mono (Subgroup.commutator_le_of_relIndex_eq_prime (hU.to_le hTU) h2)

end RootGroups

end ChevalleyDatum

end TauCeti.DynkinType
