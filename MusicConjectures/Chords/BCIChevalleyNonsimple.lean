module

public import MusicConjectures.Chords.BCIChevalleySylow
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Commutator.Basic
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Commutator.G2
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.Rational
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.SimplyLaced
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.NotG2
public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import all TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.Basic
import all TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.Length

/-!
# Subgroups of small index contain the root groups that are not simple

Let `U` be the product of the positive root groups of a Chevalley group over a field with `q`
elements, a power of `p`, and `V` the product of those which are not simple. A subgroup `L` such
that `L ∩ U` has a small index in `U` contains `V`:

* `ChevalleyDatum.V_le_of_relIndex_eq_prime`: index `p`, for all types, if `q ≠ 2`, and `q ≠ 3` for
  the type `G₂`.
* `ChevalleyDatum.V_le_of_relIndex_eq_four`: index 4, `p = 2`, for all types if `q ≥ 8`, and for the
  types `A`, `D`, `E` if `q = 4`.

Let `T = U` in the first case, and `T` a subgroup of index 2 between `L ∩ U` and `U` in the
second. `L` contains the commutators of `T`. For two positive roots `α` and `β`, `L` contains the
commutators of `X_α` with the elements of `X_β` that are in `T`, or those of `X_β` with the elements
of `X_α` that are in `T` (`ChevalleyDatum.commutatorElement_mem_or`). From the highest roots down,
the formula for the commutators then gives the root groups:

* If `γ = α + β` and the structure constant is not 0 in the field, one element of `T`, not 1, in
  each root group is enough (`ChevalleyDatum.rootSubgroupPoints_mem_of_commutator`).
* If the constant is 2 and `p = 2`, then `γ = 2 α + β` for a root `β`, and the commutators are
  `x_(α + β)(± u v) x_γ(± u² v)`. Two of them with the same `u v` separate the two root groups: this
  needs two elements of `T`, not 1, in each root group, and that each element of the field is a
  square (`ChevalleyDatum.rootSubgroupPoints_mem_of_commutator_sq`).
* `G₂` with `p = 3` has a similar step, with `u³ v` in place of `u² v`, and needs `q ≥ 9`
  (`ChevalleyDatum.nonsimple_le_G2`).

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

variable {t : DynkinType} {ht : t.Valid} {α β γ δ : Fin t.numRoots}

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

/-- In all types but `G₂`, a root string has at most one root below. -/
theorem chainBotCoeff_le_one_of_ne_G2 (hG : t ≠ G2)
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β) :
    (t.simplyConnectedRootDatum ht).chainBotCoeff α β ≤ 1 := by
  have := isNotG2_rationalRootSystem_of_ne_G2 (ht := ht) hG
  rw [← t.chainBotCoeff_rationalRootSystem ht]
  have hγQ : (t.rationalRootSystem ht).root γ =
      (t.rationalRootSystem ht).root α + (t.rationalRootSystem ht).root β := by
    simpa only [one_nsmul] using
      (t.root_rationalRootSystem_eq_nsmul_add_iff ht α β γ 1).mpr (by rwa [one_nsmul])
  rw [(t.rationalRootSystem ht).chainBotCoeff_if_one_zero ⟨γ, hγQ⟩]
  split_ifs <;> omega

/-- In all types but `G₂`, the structure constants of the sums of roots are not 0 in a field of odd
characteristic. -/
theorem structureConstant_ne_zero_of_ne_G2 (hG : t ≠ G2) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β) :
    ((t.structureConstant ht α β : ℤ) : K) ≠ 0 := by
  have hb := chainBotCoeff_le_one_of_ne_G2 hG hγ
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
    (h : ∀ α i γ, (t.simplyConnectedBase ht).IsPos α → i ∈ (t.simplyConnectedBase ht).support →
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
    refine hw (h α i γ hα hi e (fun δ hδ w' => ?_) w)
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

section Commutators

variable {K} {T N : Subgroup (D.points K)}

/-- Let `T` be a subgroup of index at most 2 of `U`, and `N` a subgroup which contains the
commutators of `T`. The commutators of two root groups `X_α` and `X_β` are in `N`, as soon as the
element of `X_β` is in `T`, or as soon as the element of `X_α` is in `T`. -/
theorem commutatorElement_mem_or
    (hT : ∀ x ∈ D.positivePoints K, ∀ y ∈ D.positivePoints K, x ∉ T → y ∉ T → x * y ∈ T)
    (hN : ⁅T, T⁆ ≤ N) (hα : ∀ w, D.rootSubgroupPoints α K w ∈ D.positivePoints K)
    (hβ : ∀ w, D.rootSubgroupPoints β K w ∈ D.positivePoints K) :
    (∀ u v : K, D.rootSubgroupPoints β K (ofAdd v) ∈ T →
      ⁅D.rootSubgroupPoints α K (ofAdd u), D.rootSubgroupPoints β K (ofAdd v)⁆ ∈ N) ∨
    ∀ u v : K, D.rootSubgroupPoints α K (ofAdd u) ∈ T →
      ⁅D.rootSubgroupPoints α K (ofAdd u), D.rootSubgroupPoints β K (ofAdd v)⁆ ∈ N := by
  by_cases h : ∀ v, D.rootSubgroupPoints β K v ∈ T
  · exact .inr fun u v hu => hN (Subgroup.commutator_mem_commutator hu (h _))
  push Not at h
  obtain ⟨v₀, hv₀⟩ := h
  refine .inl fun u v hv => ?_
  by_cases hu : D.rootSubgroupPoints α K (ofAdd u) ∈ T
  · exact hN (Subgroup.commutator_mem_commutator hu hv)
  have h1 := hN (Subgroup.commutator_mem_commutator (hT _ (hα (ofAdd u)) _ (hβ v₀) hu hv₀) hv)
  have h2 : Commute (D.rootSubgroupPoints β K v₀) (D.rootSubgroupPoints β K (ofAdd v)) :=
    (Commute.all _ _).map _
  have h3 : ⁅D.rootSubgroupPoints α K (ofAdd u) * D.rootSubgroupPoints β K v₀,
      D.rootSubgroupPoints β K (ofAdd v)⁆ =
        ⁅D.rootSubgroupPoints α K (ofAdd u), D.rootSubgroupPoints β K (ofAdd v)⁆ := by
    rw [commutatorElement_def, mul_assoc (D.rootSubgroupPoints α K (ofAdd u)), h2.eq,
      commutatorElement_def]
    group
  rwa [h3] at h1

/-- If the commutators of `X_α` and `X_β` are `x_γ(k u v)`, `k ≠ 0`, modulo `N`, then `N` contains
`X_γ`. -/
theorem rootSubgroupPoints_mem_of_commutator
    (h : (∀ u v : K, D.rootSubgroupPoints β K (ofAdd v) ∈ T →
        ⁅D.rootSubgroupPoints α K (ofAdd u), D.rootSubgroupPoints β K (ofAdd v)⁆ ∈ N) ∨
      ∀ u v : K, D.rootSubgroupPoints α K (ofAdd u) ∈ T →
        ⁅D.rootSubgroupPoints α K (ofAdd u), D.rootSubgroupPoints β K (ofAdd v)⁆ ∈ N)
    (hα : ∃ a : K, a ≠ 0 ∧ D.rootSubgroupPoints α K (ofAdd a) ∈ T)
    (hβ : ∃ a : K, a ≠ 0 ∧ D.rootSubgroupPoints β K (ofAdd a) ∈ T) {k : K} (hk : k ≠ 0)
    (hf : ∀ u v : K, ∃ n ∈ N,
      ⁅D.rootSubgroupPoints α K (ofAdd u), D.rootSubgroupPoints β K (ofAdd v)⁆ =
        D.rootSubgroupPoints γ K (ofAdd (k * (u * v))) * n) (w : Multiplicative K) :
    D.rootSubgroupPoints γ K w ∈ N := by
  have key : ∀ u v : K, k * (u * v) = w.toAdd →
      ⁅D.rootSubgroupPoints α K (ofAdd u), D.rootSubgroupPoints β K (ofAdd v)⁆ ∈ N →
      D.rootSubgroupPoints γ K w ∈ N := by
    intro u v e h1
    obtain ⟨n, hn, e1⟩ := hf u v
    rw [e1, e, ofAdd_toAdd] at h1
    exact (N.mul_mem_cancel_right hn).1 h1
  obtain ⟨a, ha, haT⟩ := hα
  obtain ⟨b, hb, hbT⟩ := hβ
  rcases h with h | h
  · exact key (k⁻¹ * w.toAdd * b⁻¹) b (by field_simp) (h _ _ hbT)
  · exact key a (a⁻¹ * (k⁻¹ * w.toAdd)) (by field_simp) (h _ _ haT)

/-- If the commutators of `X_α` and `X_β` are `x_δ(c u v) x_γ(k u² v)`, `k ≠ 0`, modulo `N`, and
each element of the field is a square, then `N` contains `X_γ`: two commutators with the same `u v`
separate `X_γ` from `X_δ`. -/
theorem rootSubgroupPoints_mem_of_commutator_sq (hsq : ∀ w : K, ∃ z, z ^ 2 = w)
    (h : (∀ u v : K, D.rootSubgroupPoints β K (ofAdd v) ∈ T →
        ⁅D.rootSubgroupPoints α K (ofAdd u), D.rootSubgroupPoints β K (ofAdd v)⁆ ∈ N) ∨
      ∀ u v : K, D.rootSubgroupPoints α K (ofAdd u) ∈ T →
        ⁅D.rootSubgroupPoints α K (ofAdd u), D.rootSubgroupPoints β K (ofAdd v)⁆ ∈ N)
    (hα : ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ D.rootSubgroupPoints α K (ofAdd a) ∈ T ∧
      D.rootSubgroupPoints α K (ofAdd b) ∈ T)
    (hβ : ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ D.rootSubgroupPoints β K (ofAdd a) ∈ T ∧
      D.rootSubgroupPoints β K (ofAdd b) ∈ T) {c k : K} (hk : k ≠ 0)
    (hf : ∀ u v : K, ∃ n ∈ N,
      ⁅D.rootSubgroupPoints α K (ofAdd u), D.rootSubgroupPoints β K (ofAdd v)⁆ =
        D.rootSubgroupPoints δ K (ofAdd (c * (u * v))) *
          D.rootSubgroupPoints γ K (ofAdd (k * (u ^ 2 * v))) * n) (w : Multiplicative K) :
    D.rootSubgroupPoints γ K w ∈ N := by
  have key : ∀ u v u' v' : K, u * v = u' * v' → k * (u ^ 2 * v) - k * (u' ^ 2 * v') = w.toAdd →
      ⁅D.rootSubgroupPoints α K (ofAdd u), D.rootSubgroupPoints β K (ofAdd v)⁆ ∈ N →
      ⁅D.rootSubgroupPoints α K (ofAdd u'), D.rootSubgroupPoints β K (ofAdd v')⁆ ∈ N →
      D.rootSubgroupPoints γ K w ∈ N := by
    intro u v u' v' e e' h1 h2
    obtain ⟨n, hn, e1⟩ := hf u v
    obtain ⟨n', hn', e2⟩ := hf u' v'
    rw [e1, N.mul_mem_cancel_right hn, e] at h1
    rw [e2, N.mul_mem_cancel_right hn'] at h2
    have h3 := N.mul_mem (N.inv_mem h2) h1
    rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← map_inv, ← map_mul, ← ofAdd_neg,
      ← ofAdd_add, neg_add_eq_sub, e', ofAdd_toAdd] at h3
  rcases h with h | h
  · obtain ⟨a, b, ha, hb, hab, haT, hbT⟩ := hβ
    have hab' := sub_ne_zero.2 hab.symm
    obtain ⟨z, hz⟩ := hsq (k⁻¹ * w.toAdd * (a * b) * (b - a)⁻¹)
    refine key (z * a⁻¹) a (z * b⁻¹) b (by field_simp) ?_ (h _ _ haT) (h _ _ hbT)
    have e : k * ((z * a⁻¹) ^ 2 * a) - k * ((z * b⁻¹) ^ 2 * b) =
        k * z ^ 2 * (b - a) * (a * b)⁻¹ := by field_simp
    rw [e, hz]
    field_simp
  · obtain ⟨a, b, ha, hb, hab, haT, hbT⟩ := hα
    have hab' := sub_ne_zero.2 hab
    set z := k⁻¹ * w.toAdd * (a - b)⁻¹ with hz
    refine key a (a⁻¹ * z) b (b⁻¹ * z) (by field_simp) ?_ (h _ _ haT) (h _ _ hbT)
    have e : k * (a ^ 2 * (a⁻¹ * z)) - k * (b ^ 2 * (b⁻¹ * z)) = k * z * (a - b) := by field_simp
    rw [e, hz]
    field_simp

theorem rootSubgroupPoints_mem_positivePoints_of_isPos {δ : Fin t.numRoots}
    (hδ : (t.simplyConnectedBase ht).IsPos δ) (w : Multiplicative K) :
    D.rootSubgroupPoints δ K w ∈ D.positivePoints K :=
  D.rootSubgroupPoints_mem_positivePoints K
    (by rwa [t.posRoots_rationalRootSystem ht, mem_posRoots]) w

/-- Let `T` be a subgroup of index at most 2 of `U`, in a type which is not `G₂`. A subgroup which
contains the commutators of `T` contains the root groups of the positive roots that are not simple,
if `T` has an element other than 1 in each positive root group, and if no structure constant is 0 in
the field, or each element of the field is a square and `T` has two elements other than 1 in each
positive root group. -/
theorem nonsimple_le (hG : t ≠ G2)
    (hT : ∀ x ∈ D.positivePoints K, ∀ y ∈ D.positivePoints K, x ∉ T → y ∉ T → x * y ∈ T)
    (hN : ⁅T, T⁆ ≤ N)
    (h1 : ∀ δ, (t.simplyConnectedBase ht).IsPos δ →
      ∃ a : K, a ≠ 0 ∧ D.rootSubgroupPoints δ K (ofAdd a) ∈ T)
    (h2 : (∀ α β γ, (t.simplyConnectedRootDatum ht).root γ =
        (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β →
        ((t.structureConstant ht α β : ℤ) : K) ≠ 0) ∨
      (∀ w : K, ∃ z, z ^ 2 = w) ∧ ∀ δ, (t.simplyConnectedBase ht).IsPos δ →
        ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ D.rootSubgroupPoints δ K (ofAdd a) ∈ T ∧
          D.rootSubgroupPoints δ K (ofAdd b) ∈ T) :
    D.subsystemPoints (posRoots (t.rationalRootSystem ht) (t.rationalBase ht) \
      (t.rationalBase ht).support) K ≤ N := by
  refine D.nonsimple_le_of_forall K fun α i γ hα his hγ hhigh => ?_
  rw [add_comm] at hγ
  set b := t.simplyConnectedBase ht
  have hi : b.IsPos i := RootPairing.Base.isPos_of_mem_support his
  have hα' := b.isPos_iff.1 hα
  have hi' := b.height_one_of_mem_support his
  by_cases hk : ((t.structureConstant ht i α : ℤ) : K) ≠ 0
  · refine D.rootSubgroupPoints_mem_of_commutator
      (D.commutatorElement_mem_or hT hN (D.rootSubgroupPoints_mem_positivePoints_of_isPos hi)
        (D.rootSubgroupPoints_mem_positivePoints_of_isPos hα)) (h1 i hi) (h1 α hα) hk
      (D.exists_commutatorElement_eq K hG hγ ?_)
    rintro δ (hδ | hδ) <;> refine hhigh δ ?_ <;> rw [b.height_add hδ] <;> omega
  obtain ⟨hsq, h2⟩ := h2.resolve_left fun h => hk (h _ _ _ hγ)
  have := isNotG2_rationalRootSystem_of_ne_G2 (ht := ht) hG
  let _ := t.isReduced_simplyConnectedRootDatum ht
  have hbot : (t.simplyConnectedRootDatum ht).chainBotCoeff i α = 1 := by
    have h3 := chainBotCoeff_le_one_of_ne_G2 hG hγ
    have h4 := structureConstant_eq_natCast_or_eq_neg_natCast (ht := ht) ⟨γ, hγ⟩
    by_contra h5
    rw [show (t.simplyConnectedRootDatum ht).chainBotCoeff i α = 0 by omega] at h4
    refine hk ?_
    rcases h4 with h4 | h4 <;> rw [h4] <;> simp
  obtain ⟨β, hβ⟩ : (t.simplyConnectedRootDatum ht).root α -
      (t.simplyConnectedRootDatum ht).root i ∈ Set.range (t.simplyConnectedRootDatum ht).root := by
    by_contra h3
    rw [RootPairing.chainBotCoeff_eq_zero_iff.2 (.inr h3)] at hbot
    omega
  have hα2 : (t.simplyConnectedRootDatum ht).root α = (t.simplyConnectedRootDatum ht).root i +
      (t.simplyConnectedRootDatum ht).root β := by rw [hβ]; module
  have hγ2 : (t.simplyConnectedRootDatum ht).root γ =
      2 • (t.simplyConnectedRootDatum ht).root i + (t.simplyConnectedRootDatum ht).root β := by
    rw [hγ, hα2]; module
  have hβpos : b.IsPos β := by
    have h3 := b.height_add hα2
    have h4 := b.height_ne_zero β
    rw [b.isPos_iff]
    omega
  have hli := (t.simplyConnectedRootDatum ht).linearIndependent_of_add_mem_range_root' ⟨α, hα2⟩
  have hbot2 := (t.simplyConnectedRootDatum ht).chainBotCoeff_of_add hli
    (hα2.trans (add_comm _ _))
  have hc1 := structureConstant_eq_natCast_or_eq_neg_natCast (ht := ht) ⟨α, hα2⟩
  have hc2 := structureConstant_eq_natCast_or_eq_neg_natCast (ht := ht) ⟨γ, hγ⟩
  rw [show (t.simplyConnectedRootDatum ht).chainBotCoeff i β = 0 by omega] at hc1
  rw [hbot] at hc2
  have hαQ : (t.rationalRootSystem ht).root α =
      (t.rationalRootSystem ht).root i + (t.rationalRootSystem ht).root β := by
    simpa only [one_nsmul] using
      (t.root_rationalRootSystem_eq_nsmul_add_iff ht i β α 1).mpr (by rwa [one_nsmul])
  refine D.rootSubgroupPoints_mem_of_commutator_sq hsq
    (D.commutatorElement_mem_or hT hN (D.rootSubgroupPoints_mem_positivePoints_of_isPos hi)
      (D.rootSubgroupPoints_mem_positivePoints_of_isPos hβpos)) (h2 i hi) (h2 β hβpos) ?_
    fun u v => ⟨1, one_mem _, (D.commutatorElement_rootSubgroup_of_root_eq_two_nsmul_add hα2 hγ2
      (three_nsmul_add_notMem_range_root i β) (add_two_nsmul_notMem_range_root
        ((t.rationalRootSystem ht).linearIndependent_of_add_mem_range_root' ⟨α, hαQ⟩)
        ⟨γ, hγ2⟩) K u v).trans (mul_one _).symm⟩
  rcases hc1 with h3 | h3 <;> rcases hc2 with h4 | h4 <;> rw [h3, h4] <;> norm_num

end Commutators

section G2

variable {ht : G2.Valid} (D : ChevalleyDatum G2 ht) {K} {T N : Subgroup (D.points K)}

theorem root_G2_eq_add {k l m : Fin 12} (h : g2Root m = g2Root k + g2Root l) :
    (G2.simplyConnectedRootDatum ht).root m =
      (G2.simplyConnectedRootDatum ht).root k + (G2.simplyConnectedRootDatum ht).root l := by
  rw [simplyConnectedRootDatum_G2, g2SimplyConnectedRootDatum_root]
  exact h

theorem chainBotCoeff_G2_eq_zero {k l : Fin 12} (h : ∀ m, g2Root m ≠ g2Root l - g2Root k) :
    (G2.simplyConnectedRootDatum ht).chainBotCoeff k l = 0 := by
  refine RootPairing.chainBotCoeff_eq_zero_iff.2 (.inr ?_)
  rw [simplyConnectedRootDatum_G2, g2SimplyConnectedRootDatum_root]
  rintro ⟨m, hm⟩
  exact h m hm

/-- The structure constants of `G₂` that are used, with `a` the short simple root and `b` the long
one: `N(a, b) = ±1`, `N(a, a + b) = ±2`, `N(a, 2 a + b) = ±3` and `N(b, 3 a + b) = ±1`. -/
theorem structureConstant_G2 :
    (G2.structureConstant ht (0 : Fin 12) (1 : Fin 12) = 1 ∨
      G2.structureConstant ht (0 : Fin 12) (1 : Fin 12) = -1) ∧
    (G2.structureConstant ht (0 : Fin 12) (2 : Fin 12) = 2 ∨
      G2.structureConstant ht (0 : Fin 12) (2 : Fin 12) = -2) ∧
    (G2.structureConstant ht (0 : Fin 12) (3 : Fin 12) = 3 ∨
      G2.structureConstant ht (0 : Fin 12) (3 : Fin 12) = -3) ∧
    (G2.structureConstant ht (1 : Fin 12) (4 : Fin 12) = 1 ∨
      G2.structureConstant ht (1 : Fin 12) (4 : Fin 12) = -1) := by
  let _ := G2.isReduced_simplyConnectedRootDatum ht
  have h2 := root_G2_eq_add (ht := ht) (k := 0) (l := 1) (m := 2) (by decide)
  have h3 := root_G2_eq_add (ht := ht) (k := 0) (l := 2) (m := 3) (by decide)
  have h4 := root_G2_eq_add (ht := ht) (k := 0) (l := 3) (m := 4) (by decide)
  have h5 := root_G2_eq_add (ht := ht) (k := 1) (l := 4) (m := 5) (by decide)
  have b1 := chainBotCoeff_G2_eq_zero (ht := ht) (k := 0) (l := 1) (by decide)
  have b4 := chainBotCoeff_G2_eq_zero (ht := ht) (k := 1) (l := 4) (by decide)
  have b2 := (G2.simplyConnectedRootDatum ht).chainBotCoeff_of_add
    ((G2.simplyConnectedRootDatum ht).linearIndependent_of_add_mem_range_root' ⟨_, h2⟩)
    (h2.trans (add_comm _ _))
  have b3 := (G2.simplyConnectedRootDatum ht).chainBotCoeff_of_add
    ((G2.simplyConnectedRootDatum ht).linearIndependent_of_add_mem_range_root' ⟨_, h3⟩)
    (h3.trans (add_comm _ _))
  have c1 := structureConstant_eq_natCast_or_eq_neg_natCast (ht := ht) ⟨_, h2⟩
  have c2 := structureConstant_eq_natCast_or_eq_neg_natCast (ht := ht) ⟨_, h3⟩
  have c3 := structureConstant_eq_natCast_or_eq_neg_natCast (ht := ht) ⟨_, h4⟩
  have c4 := structureConstant_eq_natCast_or_eq_neg_natCast (ht := ht) ⟨_, h5⟩
  rw [b3, b2, b1] at c3
  rw [b2, b1] at c2
  rw [b1] at c1
  rw [b4] at c4
  exact ⟨by simpa using c1, by simpa using c2, by simpa using c3, by simpa using c4⟩

/-- The analogue of `nonsimple_le` for `G₂`. If 3 is 0 in the field, all the root groups are asked
to be in `T`, and the field to have two elements, not 0, whose squares are not the same. -/
theorem nonsimple_le_G2
    (hT : ∀ x ∈ D.positivePoints K, ∀ y ∈ D.positivePoints K, x ∉ T → y ∉ T → x * y ∈ T)
    (hN : ⁅T, T⁆ ≤ N)
    (h1 : ∀ δ, (G2.simplyConnectedBase ht).IsPos δ →
      ∃ a : K, a ≠ 0 ∧ D.rootSubgroupPoints δ K (ofAdd a) ∈ T)
    (h2 : (2 : K) ≠ 0 ∨ (∀ w : K, ∃ z, z ^ 2 = w) ∧ ∀ δ, (G2.simplyConnectedBase ht).IsPos δ →
        ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ D.rootSubgroupPoints δ K (ofAdd a) ∈ T ∧
          D.rootSubgroupPoints δ K (ofAdd b) ∈ T)
    (h3 : (3 : K) ≠ 0 ∨ (∀ δ, (G2.simplyConnectedBase ht).IsPos δ →
        ∀ w, D.rootSubgroupPoints δ K w ∈ T) ∧ ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a ^ 2 ≠ b ^ 2) :
    D.subsystemPoints (posRoots (G2.rationalRootSystem ht) (G2.rationalBase ht) \
      (G2.rationalBase ht).support) K ≤ N := by
  have hpos : ∀ k : Fin 12, (k : ℕ) < 6 → (G2.simplyConnectedBase ht).IsPos k := fun k hk => by
    have h := (mem_posRoots_rational_g2_iff ht k).2 hk
    rw [posRoots_rationalRootSystem] at h
    exact (mem_posRoots _ _ _).1 h
  have hor := fun (k l : Fin 12) (hk : (k : ℕ) < 6) (hl : (l : ℕ) < 6) =>
    commutatorElement_mem_or (t := G2) D (α := k) (β := l) hT hN
      (D.rootSubgroupPoints_mem_positivePoints_of_isPos (hpos k hk))
      (D.rootSubgroupPoints_mem_positivePoints_of_isPos (hpos l hl))
  have r2 := root_G2_eq_add (ht := ht) (k := 0) (l := 1) (m := 2) (by decide)
  have r3 := root_G2_eq_add (ht := ht) (k := 0) (l := 2) (m := 3) (by decide)
  have r4 := root_G2_eq_add (ht := ht) (k := 0) (l := 3) (m := 4) (by decide)
  have r5 := root_G2_eq_add (ht := ht) (k := 1) (l := 4) (m := 5) (by decide)
  have r5' := root_G2_eq_add (ht := ht) (k := 3) (l := 2) (m := 5) (by decide)
  obtain ⟨c1, c2, c3, c4⟩ := structureConstant_G2 (ht := ht)
  have hf := D.commutatorElement_rootSubgroup_of_g2_short_long r2 r3 r4 r5' K
  -- `3 a + 2 b`
  have h5 : ∀ w, D.rootSubgroupPoints (5 : Fin 12) K w ∈ N :=
    D.rootSubgroupPoints_mem_of_commutator (hor 1 4 (by decide) (by decide))
      (h1 _ (hpos _ (by decide))) (h1 _ (hpos _ (by decide)))
      (k := ((G2.structureConstant ht (1 : Fin 12) (4 : Fin 12) : ℤ) : K))
      (by rcases c4 with h | h <;> rw [h] <;> simp)
      fun u v => ⟨1, one_mem _, (D.commutatorElement_rootSubgroup_G2_of_long_sum (by decide) r5
        K u v).trans (mul_one _).symm⟩
  -- `2 a + b`, if 2 is not 0
  have h43 : (2 : K) ≠ 0 → ((3 : K) = 0 ∨ ∀ w, D.rootSubgroupPoints (4 : Fin 12) K w ∈ N) →
      ∀ w, D.rootSubgroupPoints (3 : Fin 12) K w ∈ N := by
    intro h20 h4
    refine D.rootSubgroupPoints_mem_of_commutator (hor 0 2 (by decide) (by decide))
      (h1 _ (hpos _ (by decide))) (h1 _ (hpos _ (by decide)))
      (k := ((G2.structureConstant ht (0 : Fin 12) (2 : Fin 12) / 2 : ℤ) : K) * 2) ?_ fun u v =>
        ⟨_, ?_, (D.commutatorElement_rootSubgroup_of_g2_short_pair r3 r4 r5' K u v).trans
          (by rw [mul_assoc (D.rootSubgroupPoints (3 : Fin 12) K _), mul_assoc 2 u v,
            ← mul_assoc _ (2 : K)])⟩
    · rcases c2 with h | h <;> rw [h] <;> norm_num [h20]
    · refine N.mul_mem ?_ (h5 _)
      rcases h4 with h4 | h4
      · simp [h4]
      · exact h4 _
  -- `3 a + b` and `2 a + b`
  have h34 : (∀ w, D.rootSubgroupPoints (4 : Fin 12) K w ∈ N) ∧
      ∀ w, D.rootSubgroupPoints (3 : Fin 12) K w ∈ N := by
    by_cases h30 : (3 : K) = 0
    · obtain ⟨hall, a, b, ha, hb, hab⟩ := h3.resolve_left (not_not.2 h30)
      have h20 : (2 : K) ≠ 0 := fun h => one_ne_zero (α := K) (by linear_combination h30 - h)
      have h3' := h43 h20 (.inl h30)
      refine ⟨fun w => ?_, h3'⟩
      set e := ((G2.structureConstant ht (0 : Fin 12) (1 : Fin 12) *
        (G2.structureConstant ht (0 : Fin 12) (2 : Fin 12) / 2) *
          (G2.structureConstant ht (0 : Fin 12) (3 : Fin 12) / 3) : ℤ) : K) with he
      have he0 : e ≠ 0 := by
        rcases c1 with h | h <;> rcases c2 with h' | h' <;> rcases c3 with h'' | h'' <;>
          rw [he, h, h', h''] <;> norm_num
      have key : ∀ u z : K, u ≠ 0 →
          D.rootSubgroupPoints (2 : Fin 12) K
            (ofAdd ((G2.structureConstant ht (0 : Fin 12) (1 : Fin 12) : K) * z)) *
          D.rootSubgroupPoints (4 : Fin 12) K (ofAdd (e * (u ^ 2 * z))) ∈ N := by
        intro u z hu
        have h := hN (Subgroup.commutator_mem_commutator
          (hall _ (hpos 0 (by decide)) (ofAdd u)) (hall _ (hpos 1 (by decide)) (ofAdd (u⁻¹ * z))))
        rw [hf, N.mul_mem_cancel_right (h5 _), mul_inv_cancel_left₀ hu, mul_assoc,
          (D.commute_rootSubgroup (α := (3 : Fin 12)) (β := (4 : Fin 12)) ?_ ?_ K _ _).eq,
          ← mul_assoc, N.mul_mem_cancel_right (h3' _)] at h
        · convert h using 5
          field_simp
        · rw [simplyConnectedRootDatum_G2, g2SimplyConnectedRootDatum_root]
          rintro ⟨m, hm⟩
          exact (by decide : ∀ m, g2Root m ≠ g2Root 3 + g2Root 4) m hm
        · rw [simplyConnectedRootDatum_G2, g2SimplyConnectedRootDatum_root]
          exact (by decide : g2Root 3 + g2Root 4 ≠ 0)
      have hab' := sub_ne_zero.2 hab
      set z := e⁻¹ * w.toAdd * (a ^ 2 - b ^ 2)⁻¹ with hz
      have h := N.mul_mem (N.inv_mem (key b z hb)) (key a z ha)
      rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← map_inv, ← map_mul, ← ofAdd_neg,
        ← ofAdd_add, show -(e * (b ^ 2 * z)) + e * (a ^ 2 * z) = w.toAdd by
          rw [hz]; field_simp; ring, ofAdd_toAdd] at h
    · have h4 : ∀ w, D.rootSubgroupPoints (4 : Fin 12) K w ∈ N :=
        D.rootSubgroupPoints_mem_of_commutator (hor 0 3 (by decide) (by decide))
          (h1 _ (hpos _ (by decide))) (h1 _ (hpos _ (by decide)))
          (k := ((G2.structureConstant ht (0 : Fin 12) (3 : Fin 12) : ℤ) : K))
          (by rcases c3 with h | h <;> rw [h] <;> simpa using h30)
          fun u v => ⟨1, one_mem _, (D.commutatorElement_rootSubgroup_G2_of_long_sum (by decide) r4
            K u v).trans (mul_one _).symm⟩
      refine ⟨h4, ?_⟩
      rcases h2 with h2 | ⟨hsq, h2⟩
      · exact h43 h2 (.inr h4)
      · refine D.rootSubgroupPoints_mem_of_commutator_sq hsq (hor 0 1 (by decide) (by decide))
          (h2 _ (hpos _ (by decide))) (h2 _ (hpos _ (by decide)))
          (k := ((G2.structureConstant ht (0 : Fin 12) (1 : Fin 12) *
            (G2.structureConstant ht (0 : Fin 12) (2 : Fin 12) / 2) : ℤ) : K)) ?_
          fun u v => ⟨_, N.mul_mem (h4 _) (h5 _), (hf u v).trans (mul_assoc _ _ _)⟩
        rcases c1 with h | h <;> rcases c2 with h' | h' <;> rw [h, h'] <;> norm_num
  -- `a + b`
  have hassoc : ∀ x y z w : D.points K, x * y * z * w = x * (y * z * w) := fun x y z w => by
    simp only [mul_assoc]
  have h22 : ∀ w, D.rootSubgroupPoints (2 : Fin 12) K w ∈ N :=
    D.rootSubgroupPoints_mem_of_commutator (hor 0 1 (by decide) (by decide))
      (h1 _ (hpos _ (by decide))) (h1 _ (hpos _ (by decide)))
      (k := ((G2.structureConstant ht (0 : Fin 12) (1 : Fin 12) : ℤ) : K))
      (by rcases c1 with h | h <;> rw [h] <;> simp)
      fun u v => ⟨_, N.mul_mem (N.mul_mem (h34.2 _) (h34.1 _)) (h5 _), (hf u v).trans
        (hassoc _ _ _ _)⟩
  have h4 : ∀ k : Fin 12, (k : ℕ) < 6 → ¬ (k : ℕ) < 2 → k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
    decide
  refine D.subsystemPoints_le_iff.2 fun γ hγ => ?_
  have h6 : ((γ : Fin 12) : ℕ) < 6 := (mem_posRoots_rational_g2_iff ht γ).1 hγ.1
  have h7 : ¬ ((γ : Fin 12) : ℕ) < 2 := fun h => hγ.2 (by
    rw [support_rationalBase]
    exact (mem_support_simplyConnectedBase G2 ht).2 h)
  obtain h | h | h | h := h4 γ h6 h7
  · exact h ▸ h22
  · exact h ▸ h34.2
  · exact h ▸ h34.1
  · exact h ▸ h5

end G2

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

/-- Two elements, not 0, in a subset of the field which contains `a + b` for all `a` and `b` out of
it, if the field has at least 8 elements. -/
theorem _root_.Set.exists_two_of_add_mem [Finite K] {S : Set K}
    (hS : ∀ a ∉ S, ∀ b ∉ S, a + b ∈ S) (hK : 8 ≤ Nat.card K) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ∈ S ∧ b ∈ S := by
  by_contra! h
  have h1 : (S \ {0}).ncard ≤ 1 := by
    refine (Set.ncard_le_one_iff (Set.toFinite _)).2 fun {a b} ha hb => ?_
    by_contra hab
    exact h a b ha.2 hb.2 hab ha.1 hb.1
  have h2 := Set.ncard_le_ncard_sdiff_add_ncard S {0}
  rw [Set.ncard_singleton] at h2
  have h3 := Set.ncard_add_ncard_compl S
  obtain ⟨c, hc⟩ : Sᶜ.Nonempty := (Set.ncard_pos).1 (by omega)
  have h4 := Set.ncard_le_ncard (s := (c + ·) '' Sᶜ) (t := S)
    (by rintro _ ⟨b, hb, rfl⟩; exact hS c hc b hb)
  rw [Set.ncard_image_of_injective _ (add_right_injective c)] at h4
  omega

/-- A subgroup `L` such that `L ∩ U` has index `p` in `U` contains `V`, over a field with more than
2 elements, and more than 3 for `G₂`. -/
theorem V_le_of_relIndex_eq_prime [Finite K] [Fact p.Prime] (hq : p ^ f ≠ 2)
    (hG : t = G2 → p ^ f ≠ 3) {L : Subgroup (D.elementarySubgroup K)}
    (h : L.relIndex (D.rootGroups K hK).U = p) : (D.rootGroups K hK).V ≤ L := by
  classical
  let _ := Fintype.ofFinite K
  have hpr : p.Prime := Fact.out
  have hK' : Fintype.card K = p ^ f := by rw [← Nat.card_eq_fintype_card, hK]
  have : CharP K p := charP_of_card_eq_prime_pow hK'
  have hN : ⁅D.positivePoints K, D.positivePoints K⁆ ≤ L.map (D.elementarySubgroup K).subtype := by
    rw [← D.map_rootGroups_U hK, ← Subgroup.map_commutator]
    exact Subgroup.map_mono
      (Subgroup.commutator_le_of_relIndex_eq_prime (D.rootGroups K hK).isPGroup h)
  have hall : ∀ δ, (t.simplyConnectedBase ht).IsPos δ → ∀ w,
      D.rootSubgroupPoints δ K w ∈ D.positivePoints K := fun δ hδ =>
    D.rootSubgroupPoints_mem_positivePoints_of_isPos hδ
  have hT : ∀ x ∈ D.positivePoints K, ∀ y ∈ D.positivePoints K, x ∉ D.positivePoints K →
      y ∉ D.positivePoints K → x * y ∈ D.positivePoints K := fun x hx _ _ hx' => absurd hx hx'
  have h1 : ∀ δ, (t.simplyConnectedBase ht).IsPos δ →
      ∃ a : K, a ≠ 0 ∧ D.rootSubgroupPoints δ K (ofAdd a) ∈ D.positivePoints K :=
    fun δ hδ => ⟨1, one_ne_zero, hall δ hδ _⟩
  -- for `p = 2`
  have h2 : (2 : K) ≠ 0 ∨ (∀ w : K, ∃ z, z ^ 2 = w) ∧
      ∀ δ, (t.simplyConnectedBase ht).IsPos δ → ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
        D.rootSubgroupPoints δ K (ofAdd a) ∈ D.positivePoints K ∧
          D.rootSubgroupPoints δ K (ofAdd b) ∈ D.positivePoints K := by
    refine or_iff_not_imp_left.2 fun h2 => ⟨fun w => ?_, fun δ hδ => ?_⟩
    · obtain ⟨z, hz⟩ := FiniteField.isSquare_of_char_two
        (CharP.ringChar_of_prime_eq_zero Nat.prime_two (by simpa using h2)) w
      exact ⟨z, by rw [hz, sq]⟩
    · have h3 : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).1 (by simpa using h2)
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).1 h3
      obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {0, 1})
        (t := (Finset.univ : Finset K)) (Finset.card_le_two.trans_lt (by
          rw [Finset.card_univ, hK']
          refine lt_of_le_of_ne ?_ hq.symm
          exact Nat.le_of_dvd (by positivity) (dvd_pow_self 2 fun h => by
            have := Fintype.one_lt_card (α := K)
            rw [hK', h] at this
            omega)))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      exact ⟨a, 1, ha.1, one_ne_zero, ha.2, hall δ hδ _, hall δ hδ _⟩
  refine (D.V_le_iff hK).2 ?_
  by_cases hG' : t = G2
  · subst hG'
    refine D.nonsimple_le_G2 hT hN h1 h2 (or_iff_not_imp_left.2 fun h3 => ⟨hall, ?_⟩)
    have h4 : p ∣ 3 := (CharP.cast_eq_zero_iff K p 3).1 (by simpa using h3)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).1 h4
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {0, 1, -1})
      (t := (Finset.univ : Finset K)) (Finset.card_le_three.trans_lt (by
        rw [Finset.card_univ, hK']
        refine lt_of_le_of_ne ?_ (hG rfl).symm
        exact Nat.le_of_dvd (by positivity) (dvd_pow_self 3 fun h => by
          have := Fintype.one_lt_card (α := K)
          rw [hK', h] at this
          omega)))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    refine ⟨a, 1, ha.1, one_ne_zero, fun h => ?_⟩
    exact (sq_eq_one_iff.1 (h.trans (one_pow 2))).elim ha.2.1 ha.2.2
  · exact D.nonsimple_le hG' hT hN h1 (h2.imp_left fun h2 _ _ _ =>
      structureConstant_ne_zero_of_ne_G2 hG' K h2)

/-- A subgroup `L` such that `L ∩ U` has index 4 in `U` contains `V`, in characteristic 2, over a
field with more than 4 elements, or 4 for the types `A`, `D`, `E`. -/
theorem V_le_of_relIndex_eq_four {hK : Nat.card K = 2 ^ f} [Finite K]
    (hf : 1 < f ∧ t.IsSimplyLaced ∨ 2 < f) {L : Subgroup (D.elementarySubgroup K)}
    (h : L.relIndex (D.rootGroups K hK).U = 4) : (D.rootGroups K hK).V ≤ L := by
  let _ := Fintype.ofFinite K
  have hK' : Fintype.card K = 2 ^ f := by rw [← Nat.card_eq_fintype_card, hK]
  have : CharP K 2 := charP_of_card_eq_prime_pow hK'
  have hU : IsPGroup 2 (D.rootGroups K hK).U := (D.rootGroups K hK).isPGroup
  obtain ⟨T', hTU, h1, h2⟩ := Subgroup.exists_relIndex_eq_two_of_relIndex_eq_four hU h
  set T := T'.map (D.elementarySubgroup K).subtype with hTdef
  have hN : ⁅T, T⁆ ≤ L.map (D.elementarySubgroup K).subtype := by
    rw [hTdef, ← Subgroup.map_commutator]
    exact Subgroup.map_mono (Subgroup.commutator_le_of_relIndex_eq_prime (hU.to_le hTU) h2)
  have hT : ∀ x ∈ D.positivePoints K, ∀ y ∈ D.positivePoints K, x ∉ T → y ∉ T → x * y ∈ T := by
    rw [← D.map_rootGroups_U hK]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxT hyT
    refine ⟨x * y, ?_, map_mul _ _ _⟩
    have := (Subgroup.mul_mem_iff_of_index_two h1 (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)).2
      (iff_of_false (fun h => hxT ⟨x, h, rfl⟩) (fun h => hyT ⟨y, h, rfl⟩))
    exact this
  have hS : ∀ δ, (t.simplyConnectedBase ht).IsPos δ →
      ∀ a ∉ {a : K | D.rootSubgroupPoints δ K (ofAdd a) ∈ T},
        ∀ b ∉ {a : K | D.rootSubgroupPoints δ K (ofAdd a) ∈ T},
          a + b ∈ {a : K | D.rootSubgroupPoints δ K (ofAdd a) ∈ T} := by
    intro δ hδ a ha b hb
    have hpos := D.rootSubgroupPoints_mem_positivePoints_of_isPos (K := K) hδ
    simpa using hT _ (hpos _) _ (hpos _) ha hb
  refine (D.V_le_iff hK).2 ?_
  rcases hf with ⟨hf, hs⟩ | hf
  · have hG : t ≠ G2 := by
      rintro rfl
      simp at hs
    refine D.nonsimple_le hG hT hN (fun δ hδ => ?_)
      (.inl fun _ _ _ => structureConstant_ne_zero_of_isSimplyLaced hs K)
    classical
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {0, 1})
      (t := (Finset.univ : Finset K)) (Finset.card_le_two.trans_lt (by
        rw [Finset.card_univ, hK']
        exact lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right two_pos hf)))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    by_contra! hc
    refine hc (a + 1) (fun h => ha.2 (by rw [eq_neg_of_add_eq_zero_left h, CharTwo.neg_eq]))
      (hS δ hδ a (hc a ha.1) 1 (hc 1 one_ne_zero))
  · have hsq : ∀ w : K, ∃ z, z ^ 2 = w := fun w => by
      obtain ⟨z, hz⟩ := FiniteField.isSquare_of_char_two (ringChar.eq K 2) w
      exact ⟨z, by rw [hz, sq]⟩
    have h8 : 8 ≤ Nat.card K := by
      rw [hK]
      exact Nat.pow_le_pow_right (n := 2) two_pos hf
    have htwo := fun δ hδ => Set.exists_two_of_add_mem (hS δ hδ) h8
    have hone : ∀ δ, (t.simplyConnectedBase ht).IsPos δ →
        ∃ a : K, a ≠ 0 ∧ D.rootSubgroupPoints δ K (ofAdd a) ∈ T := fun δ hδ => by
      obtain ⟨a, -, ha, -, -, haT, -⟩ := htwo δ hδ
      exact ⟨a, ha, haT⟩
    by_cases hG : t = G2
    · subst hG
      refine D.nonsimple_le_G2 hT hN hone (.inr ⟨hsq, htwo⟩) (.inl fun h => ?_)
      have h0 : (2 : K) = 0 := CharTwo.two_eq_zero
      exact one_ne_zero (α := K) (by linear_combination h - h0)
    · exact D.nonsimple_le hG hT hN hone (.inr ⟨hsq, htwo⟩)

end RootGroups

end ChevalleyDatum

end TauCeti.DynkinType
