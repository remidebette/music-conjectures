module

public import KnownResults.GroupTheory.SpecificGroups.SpinChevalleyDatum
public import MusicConjectures.Chords.BCIPSLTwo
public import MusicConjectures.Chords.BCITwistedFamily
public import MusicConjectures.Chords.BCITwistedSmall
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Presentation.Comparison
public import TauCeti.Algebra.Lie.D4.Tripled.Realization
public import TauCeti.Algebra.Lie.E6.DoubledMinuscule.Realization
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import TauCeti.GroupTheory.SpecificGroups.CFSG.TrialityD4.NegativeRoot
public import TauCeti.GroupTheory.SpecificGroups.CFSG.TwistedE6.NegativeRoot
public import TauCeti.GroupTheory.SpecificGroups.CFSG.TypeD.NegativeRoot
public import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.SimplyLaced

/-!
# The statement on the simple groups `²D_r(q)`, `²E₆(q)` and `³D₄(q)` of the classification

The classification of finite simple groups, as stated in Tau Ceti, defines the simple groups of a
twisted family from an endomorphism `F` of a group of matrices over an algebraically closed field.
`BCITwistedFamily.lean` proves the statement `SimplePrimeOnce` for the composite of a graph
automorphism and a Frobenius map of the simply connected Chevalley group. Two Chevalley groups with
the same weights are isomorphic, by an isomorphism which preserves the root subgroups, and an
endomorphism is determined by its values on the root subgroups of the simple roots and of their
negatives. So the two groups are isomorphic (`ChevalleyDatum.fixedPointCandidateEquiv`), and the
statement holds, with `BCITwistedSmall.lean` for `q = 2`, for

* `simplePrimeOnce_lie_twistedD`: the groups `²D_r(q)`, but for the multiples `n` of 4 if `q = 2`
  and `r > 6`;
* `simplePrimeOnce_lie_twistedE6`: the groups `²E₆(q)`;
* `simplePrimeOnce_lie_trialityD4`: the groups `³D₄(q)`, but for `n = 28` if `q = 2`.

R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, American Mathematical
Society, 2016, chapter 3, Corollary 5 to Theorem 4', and chapter 11.
-/

@[expose] public section

open Multiplicative

namespace TauCeti.DynkinType

universe v

variable {t : DynkinType} {ht : t.Valid}

namespace ChevalleyDatum

/-- Two homomorphisms from a Chevalley group with all the weights are equal if they are on the root
subgroups of the simple roots and of their negatives. -/
theorem hom_ext_scChevalleyDatum {K : Type v} [Field K] {A : Type*} [Group A]
    {f g : (t.scChevalleyDatum ht).points K →* A}
    (h1 : ∀ i u, f ((t.scChevalleyDatum ht).rootSubgroupPoints (t.simpleIndex ht i) K u) =
      g ((t.scChevalleyDatum ht).rootSubgroupPoints (t.simpleIndex ht i) K u))
    (h2 : ∀ i u, f ((t.scChevalleyDatum ht).rootSubgroupPoints
        ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i)
          (t.simpleIndex ht i)) K u) =
      g ((t.scChevalleyDatum ht).rootSubgroupPoints
        ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i)
          (t.simpleIndex ht i)) K u)) : f = g := by
  have h : (t.scChevalleyDatum ht).elementarySubgroup K ≤ f.eqLocus g := by
    refine ((t.scChevalleyDatum ht).elementarySubgroup_le_iff K _).2 fun γ u => ?_
    refine (Subgroup.closure_le _).2 ?_
      ((t.scChevalleyDatum ht).rootSubgroupPoints_mem_closure γ K u)
    refine Set.iUnion_subset fun i => Set.union_subset ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact h1 i u
    · rintro _ ⟨u, rfl⟩
      exact h2 i u
  exact MonoidHom.ext fun x => h (mem_elementarySubgroup_scChevalleyDatum ht K x)

/-- The points of a Chevalley datum with all the weights are those of the simply connected one. -/
theorem exists_mulEquiv_scChevalleyDatum (D : ChevalleyDatum t ht) (hD : D.weightLattice = ⊤)
    (K : Type v) [Field K] :
    ∃ θ : (t.scChevalleyDatum ht).points K ≃* D.points K, ∀ γ u,
      θ ((t.scChevalleyDatum ht).rootSubgroupPoints γ K u) = D.rootSubgroupPoints γ K u := by
  have heq : D.weightLattice = (t.scChevalleyDatum ht).weightLattice :=
    hD.trans (t.scChevalleyDatum_weightLattice ht).symm
  let e1 : (t.scChevalleyDatum ht).points K ≃*
      (t.scChevalleyDatum ht).extendedElementarySubgroup K :=
    Subgroup.topEquiv.symm.trans
      (MulEquiv.subgroupCongr ((t.scChevalleyDatum ht).extendedElementarySubgroup_eq_top K).symm)
  let e2 : D.extendedElementarySubgroup K ≃* D.points K :=
    (MulEquiv.subgroupCongr (D.extendedElementarySubgroup_eq_top K)).trans Subgroup.topEquiv
  refine ⟨(e1.trans (extendedElementaryComparisonEquiv K D heq)).trans e2, fun γ u => ?_⟩
  exact congrArg Subtype.val (extendedElementaryComparisonEquiv_rootSubgroupPoints D heq γ u)

/-- **The group of the fixed points in terms of the simple root subgroups.** If the endomorphism
`F` of a group which is isomorphic to the points of a Chevalley datum with all the weights acts on
the root subgroups of the simple roots and of their negatives by a symmetry `σ` of the diagram and
the power `p ^ k`, the simple group which it defines is the one of the composite of the graph
automorphism of `σ` and of the Frobenius map of the simply connected group. -/
theorem nonempty_fixedPointCandidate_mulEquiv (D : ChevalleyDatum t ht)
    (hD : D.weightLattice = ⊤) {σ : Equiv.Perm (Fin t.rank)} (hσ : σ ∈ t.diagramSymmetry)
    (p k : ℕ) (K : Type v) [Field K] [ExpChar K p] {A : Type v} [Group A] (ψ : D.points K ≃* A)
    (x y : Fin t.rank → Multiplicative K → A)
    (hx : ∀ i u, ψ (D.rootSubgroupPoints (t.simpleIndex ht i) K u) = x i u)
    (hy : ∀ i u, ψ (D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
      (t.simpleIndex ht i) (t.simpleIndex ht i)) K u) = y i u)
    (F : A →* A) (hFx : ∀ i u, F (x i u) = x (σ i) (ofAdd (toAdd u ^ p ^ k)))
    (hFy : ∀ i u, F (y i u) = y (σ i) (ofAdd (toAdd u ^ p ^ k))) :
    Nonempty (FixedPointCandidate (twistedPoints ht hσ p k K) ≃* FixedPointCandidate F) := by
  obtain ⟨θ, hθ⟩ := D.exists_mulEquiv_scChevalleyDatum hD K
  have hfr : ∀ γ (u : Multiplicative K), (t.scChevalleyDatum ht).frobenius p k K
      ((t.scChevalleyDatum ht).rootSubgroupPoints γ K u) =
        (t.scChevalleyDatum ht).rootSubgroupPoints γ K (ofAdd (toAdd u ^ p ^ k)) := fun γ u =>
    (t.scChevalleyDatum ht).frobenius_rootSubgroupPoints p k K γ (toAdd u)
  refine ⟨FixedPointCandidate.congr (θ.trans ψ) (hom_ext_scChevalleyDatum (fun i u => ?_)
    fun i u => ?_)⟩
  · change ψ (θ (t.chevalleyGraphAut ht hσ K ((t.scChevalleyDatum ht).frobenius p k K _))) =
      F (ψ (θ _))
    rw [hfr, chevalleyGraphAut_rootSubgroupPoints_simpleIndex, hθ, hθ, hx, hx, hFx]
  · change ψ (θ (t.chevalleyGraphAut ht hσ K ((t.scChevalleyDatum ht).frobenius p k K _))) =
      F (ψ (θ _))
    rw [hfr, chevalleyGraphAut_rootSubgroupPoints_reflectionPerm_simpleIndex, hθ, hθ, hy, hy, hFy]

end ChevalleyDatum

end TauCeti.DynkinType

namespace OrbitCover.Squarefree

open TauCeti TauCeti.DynkinType

variable {n : ℕ} (hn : AlmostSquarefree n)
include hn

/-- **The statement on the simple groups `²D_r(q)` of the classification**, but for the multiples of
4 if `q = 2` and `r > 6`. -/
theorem simplePrimeOnce_lie_twistedD {r : ℕ} {q : PrimePower}
    (hv : (LieTypeIndex.twistedD r q).Valid)
    (hq : ValidLieTypeIndex.fieldOrder ⟨_, hv⟩ = 2 → 4 ∣ n → r ≤ 6) :
    SimplePrimeOnce (ValidLieTypeIndex.Group ⟨_, hv⟩) n := by
  let d : TypeTwistedDLieIndex := ⟨⟨_, hv⟩, by simp⟩
  have hr : 4 ≤ r := d.toTypeDDiagramLieIndex.four_le_rank
  have ht : (DynkinType.D r).Valid := d.val.dynkinType_valid
  have hσ := graphPermD_mem_diagramSymmetry hr
  have hpk := d.val.fieldOrder_eq_characteristic_pow
  have h1 : 1 < d.val.characteristic ^ d.val.fieldExponent :=
    Nat.one_lt_pow d.val.fieldExponent_pos.ne' (Fact.out : d.val.characteristic.Prime).one_lt
  have horth := (cartanMatrix_eq_zero_of_sameCycle_or_eq_A_even ht (by simp) hσ).resolve_right
    (by rintro ⟨_, _, h, _⟩; exact absurd h (by simp))
  have hfix : ∀ i : Fin r, 2 ≤ (i : ℕ) → graphPermD r (by omega) i = i := fun i hi =>
    graphPermD_apply_of_ne_of_ne r (by omega) i
      (by omega) (by omega)
  have h : SimplePrimeOnce (FixedPointCandidate (twistedPoints ht hσ d.val.characteristic
      d.val.fieldExponent d.val.Closure)) n := by
    by_cases h2 : d.val.characteristic ^ d.val.fieldExponent = 2 ∧ 4 ∣ n
    · exact simplePrimeOnce_twistedD_two hr (hq (hpk.trans h2.1) h2.2) horth h2.1 hn h2.2
    · exact simplePrimeOnce_twisted ht hσ d.val.characteristic d.val.fieldExponent horth h1
        (K := d.val.Closure) (by simp) (by simp)
        (.inl (nodes_twisted ht hσ _ _ _ horth h1 (i := (⟨2, by omega⟩ : Fin r))
          (j := (⟨3, by omega⟩ : Fin r)) (l := (⟨0, by omega⟩ : Fin r)) (hfix _ le_rfl)
          (hfix _ (by simp)) (by simp) (by simp) (by simp))) hn
        fun h => not_and.1 h2 h
  unfold ValidLieTypeIndex.Group
  rw [ValidLieTypeIndex.steinberg_twistedD, GraphTwistedIndex.steinberg_twistedD]
  have hperm := GraphTwistedIndex.diagramPerm_twistedD hv
  obtain ⟨e⟩ := (TypeDSpinCarrier.chevalleyDatum r hr ht).nonempty_fixedPointCandidate_mulEquiv
    (TypeDSpinCarrier.chevalleyDatum_weightLattice r hr ht) hσ d.val.characteristic
    d.val.fieldExponent d.val.Closure
    (TypeDSpinCarrier.chevalleyDatumPointsEquiv r hr ht d.val.Closure)
    (fun i u => TypeDSpinCarrier.rootSubgroupPoints r hr (.inl i) d.val.Closure u)
    (fun i u => TypeDSpinCarrier.rootSubgroupPoints r hr (.inr i) d.val.Closure u)
    (fun i u => TypeDSpinCarrier.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex
      r hr ht i _ u)
    (fun i u => TypeDSpinCarrier.chevalleyDatumPointsEquiv_rootSubgroupPoints_neg_simpleIndex
      r hr ht i _ u)
    d.steinberg
    (fun i u => by
      have h := d.steinberg_simpleRootSubgroup i u
      rw [hpk] at h
      let d' := d.toTypeDDiagramLieIndex
      exact (congrArg (fun f => d.steinberg (f u)) (d'.simpleRootSubgroup_def i)).symm.trans
        (h.trans ((DFunLike.congr_fun (d'.simpleRootSubgroup_def _) _).trans
          (congrArg (fun σ : Equiv.Perm (Fin r) =>
            TypeDSpinCarrier.rootSubgroupPoints r hr (.inl (σ i)) d.val.Closure _) hperm))))
    (fun i u => by
      have h := d.steinberg_rootSubgroupPoints_inr i u
      rw [hpk] at h
      exact h.trans (congrArg (fun σ : Equiv.Perm (Fin r) => TypeDSpinCarrier.rootSubgroupPoints
        r hr (.inr (σ i)) d.val.Closure _) hperm))
  exact h.congr e

/-- **The statement on the simple groups `²E₆(q)` of the classification.** -/
theorem simplePrimeOnce_lie_twistedE6 {q : PrimePower}
    (hv : (LieTypeIndex.twistedE6 q).Valid) :
    SimplePrimeOnce (ValidLieTypeIndex.Group ⟨_, hv⟩) n := by
  let d : TypeTwistedE6LieIndex := ⟨⟨_, hv⟩, by simp⟩
  have ht : DynkinType.E6.Valid := d.val.dynkinType_valid
  have hσ := graphPermE6_mem_diagramSymmetry
  have hpk := d.val.fieldOrder_eq_characteristic_pow
  have h1 : 1 < d.val.characteristic ^ d.val.fieldExponent :=
    Nat.one_lt_pow d.val.fieldExponent_pos.ne' (Fact.out : d.val.characteristic.Prime).one_lt
  have horth := (cartanMatrix_eq_zero_of_sameCycle_or_eq_A_even ht (by simp) hσ).resolve_right
    (by rintro ⟨_, _, h, _⟩; exact absurd h (by simp))
  have h : SimplePrimeOnce (FixedPointCandidate (twistedPoints ht hσ d.val.characteristic
      d.val.fieldExponent d.val.Closure)) n := by
    by_cases h2 : d.val.characteristic ^ d.val.fieldExponent = 2 ∧ 4 ∣ n
    · exact simplePrimeOnce_twistedE6_two horth h2.1 hn h2.2
    · exact simplePrimeOnce_twisted ht hσ d.val.characteristic d.val.fieldExponent horth h1
        (K := d.val.Closure) (by simp) (by simp)
        (.inl (nodes_twisted ht hσ _ _ _ horth h1 (i := (1 : Fin 6)) (j := (3 : Fin 6))
          (l := (0 : Fin 6)) graphPermE6_apply_one graphPermE6_apply_three
          (by decide : (1 : Fin 6) ≠ 3) (by decide : (1 : Fin 6) ≠ 0)
          (by decide : (3 : Fin 6) ≠ 0))) hn
        fun h => not_and.1 h2 h
  unfold ValidLieTypeIndex.Group
  rw [ValidLieTypeIndex.steinberg_twistedE6, GraphTwistedIndex.steinberg_twistedE6]
  have hperm := GraphTwistedIndex.diagramPerm_twistedE6 hv
  obtain ⟨e⟩ := E6DoubledMinuscule.chevalleyDatum.nonempty_fixedPointCandidate_mulEquiv
    E6DoubledMinuscule.chevalleyDatum_weightLattice hσ d.val.characteristic
    d.val.fieldExponent d.val.Closure (E6DoubledMinuscule.chevalleyDatumPointsEquiv d.val.Closure)
    (fun i u => E6DoubledMinuscule.rootSubgroupPoints (.inl i) d.val.Closure u)
    (fun i u => E6DoubledMinuscule.rootSubgroupPoints (.inr i) d.val.Closure u)
    (fun i u => E6DoubledMinuscule.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex i _ u)
    (fun i u =>
      E6DoubledMinuscule.chevalleyDatumPointsEquiv_rootSubgroupPoints_neg_simpleIndex i _ u)
    d.steinberg
    (fun i u => by
      have h := d.steinberg_simpleRootSubgroup i u
      rw [hpk] at h
      exact (congrArg (fun f => d.steinberg (f u)) (d.simpleRootSubgroup_def i)).symm.trans
        (h.trans ((DFunLike.congr_fun (d.simpleRootSubgroup_def _) _).trans
          (congrArg (fun σ : Equiv.Perm (Fin 6) =>
            E6DoubledMinuscule.rootSubgroupPoints (.inl (σ i)) d.val.Closure _) hperm))))
    (fun i u => by
      have h := d.steinberg_rootSubgroupPoints_inr i u
      rw [hpk] at h
      exact h.trans (congrArg (fun σ : Equiv.Perm (Fin 6) =>
        E6DoubledMinuscule.rootSubgroupPoints (.inr (σ i)) d.val.Closure _) hperm))
  exact h.congr e

/-- **The statement on the simple groups `³D₄(q)` of the classification**, but for `n = 28` if
`q = 2`. -/
theorem simplePrimeOnce_lie_trialityD4 {q : PrimePower}
    (hv : (LieTypeIndex.trialityD4 q).Valid)
    (hq : ValidLieTypeIndex.fieldOrder ⟨_, hv⟩ = 2 → n ≠ 28) :
    SimplePrimeOnce (ValidLieTypeIndex.Group ⟨_, hv⟩) n := by
  let d : TypeTrialityD4LieIndex := ⟨⟨_, hv⟩, by simp⟩
  have ht : (DynkinType.D 4).Valid := d.val.dynkinType_valid
  have hσ := trialityPermD4_mem_diagramSymmetry
  have hpk := d.val.fieldOrder_eq_characteristic_pow
  have h1 : 1 < d.val.characteristic ^ d.val.fieldExponent :=
    Nat.one_lt_pow d.val.fieldExponent_pos.ne' (Fact.out : d.val.characteristic.Prime).one_lt
  have horth := (cartanMatrix_eq_zero_of_sameCycle_or_eq_A_even ht (by simp) hσ).resolve_right
    (by rintro ⟨_, _, h, _⟩; exact absurd h (by simp))
  have h : SimplePrimeOnce (FixedPointCandidate (twistedPoints ht hσ d.val.characteristic
      d.val.fieldExponent d.val.Closure)) n := by
    by_cases h2 : d.val.characteristic ^ d.val.fieldExponent = 2 ∧ 4 ∣ n
    · exact simplePrimeOnce_trialityD4_two horth h2.1 hn h2.2 (hq (hpk.trans h2.1))
    · exact simplePrimeOnce_twisted ht hσ d.val.characteristic d.val.fieldExponent horth h1
        (K := d.val.Closure) (by simp) (by simp)
        (.inr (nodes_triality ht _ _ _ horth h1)) hn
        fun h => not_and.1 h2 h
  unfold ValidLieTypeIndex.Group
  rw [ValidLieTypeIndex.steinberg_trialityD4, GraphTwistedIndex.steinberg_trialityD4]
  have hperm := GraphTwistedIndex.diagramPerm_trialityD4 hv
  obtain ⟨e⟩ := D4Tripled.chevalleyDatum.nonempty_fixedPointCandidate_mulEquiv
    D4Tripled.chevalleyDatum_weightLattice hσ d.val.characteristic
    d.val.fieldExponent d.val.Closure (D4Tripled.chevalleyDatumPointsEquiv d.val.Closure)
    (fun i u => D4Tripled.rootSubgroupPoints (.inl i) d.val.Closure u)
    (fun i u => D4Tripled.rootSubgroupPoints (.inr i) d.val.Closure u)
    (fun i u => D4Tripled.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex i _ u)
    (fun i u => D4Tripled.chevalleyDatumPointsEquiv_rootSubgroupPoints_neg_simpleIndex i _ u)
    d.steinberg
    (fun i u => by
      have h := d.steinberg_simpleRootSubgroup i u
      rw [hpk] at h
      exact (congrArg (fun f => d.steinberg (f u)) (d.simpleRootSubgroup_def i)).symm.trans
        (h.trans ((DFunLike.congr_fun (d.simpleRootSubgroup_def _) _).trans
          (congrArg (fun σ : Equiv.Perm (Fin 4) =>
            D4Tripled.rootSubgroupPoints (.inl (σ i)) d.val.Closure _) hperm))))
    (fun i u => by
      have h := d.steinberg_rootSubgroupPoints_inr i u
      rw [hpk] at h
      exact h.trans (congrArg (fun σ : Equiv.Perm (Fin 4) =>
        D4Tripled.rootSubgroupPoints (.inr (σ i)) d.val.Closure _) hperm))
  exact h.congr e

end OrbitCover.Squarefree
