module

public import MusicConjectures.Chords.BCIHeisenberg
public import MusicConjectures.Chords.BCITwistedOrder
public import MusicConjectures.Chords.BCITwistedTwo
import all TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.Basic

/-!
# The group `³D₄(2)` acts on at least 32 points

Let `θ` be the highest root of `D₄` and `E` the group of the fixed points in the product of the root
groups of the roots `γ` with `⟨γ, θ⟩ > 0`. These are the positive roots other than the three simple
roots of an orbit of the symmetry of order 3, so `E` has `2 ^ 12 / 2 ^ 3 = 2 ^ 9` elements
(`card_heisenbergPoints_triality`; the order of `U` comes from the longest element of the Weyl
group). The element `z = x_θ(1)` of its centre is not in the centre of the derived group, so it
moves a point in each nontrivial action of the simple group on `n` points, and
`2 · 2 ^ 9 ≤ n ^ 2` by `BCIHeisenberg.lean`. So `n ≥ 32`.

* `simplePrimeOnce_trialityD4_two_of_lt`: the statement on `³D₄(2)` for `n < 32`.

R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, American Mathematical
Society, 2016, §9 and chapter 11.
-/

@[expose] public section

open Multiplicative Function

namespace TauCeti.TitsSystem.RootGroups

variable {G : Type*} [Group G] [Finite G] {T : TitsSystem G} {p q : ℕ}

/-- The double coset `BwB` has at most `|U| |B|` elements. -/
theorem card_bruhatCell_le (R : T.RootGroups p q) (w : T.WeylGroup) :
    Nat.card (T.bruhatCell w) ≤ Nat.card R.U * Nat.card T.subgroupB := by
  obtain ⟨n, hn⟩ := exists_rep w
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_surjective (fun x : R.U × T.subgroupB => ⟨x.1 * n * x.2, by
    simpa [mul_assoc] using mul_mem_bruhatCell (R.U_le x.1.2) (mem_bruhatCell_of_mk hn) x.2.2⟩) ?_
  rintro ⟨g, hg⟩
  obtain ⟨n', hn', b, hb, c, hc, rfl⟩ := R.exists_mul_of_mem_bruhatCell hg
  have h : (n : G)⁻¹ * n' ∈ T.subgroupB :=
    ((T.mem_intersection _).1 (QuotientGroup.eq.1 (hn.trans hn'.symm)) : _)
  refine ⟨⟨⟨b, hb⟩, ⟨(n : G)⁻¹ * n' * c, mul_mem h (R.U_le hc)⟩⟩, Subtype.ext ?_⟩
  simp [mul_assoc]

end TauCeti.TitsSystem.RootGroups

namespace TauCeti.DynkinType

/-- The highest root of `D₄`: it is orthogonal to the simple roots but the one of the middle node,
and the simple symmetry of order 3 fixes it. -/
theorem exists_heisenberg_triality (ht : (D 4).Valid)
    (hσ : trialityPermD4 ∈ (D 4).diagramSymmetry) :
    ∃ θ, (D 4).diagramRootPerm ht hσ θ = θ ∧
      (∀ γ ∈ heisenbergRoots ht θ, 0 < ((D 4).simplyConnectedBase ht).height γ) ∧
      (∀ γ, 2 ≤ ((D 4).simplyConnectedBase ht).height γ → γ ∈ heisenbergRoots ht θ) ∧
      (D 4).simpleIndex ht (2 : Fin 4) ∈ heisenbergRoots ht θ := by
  have := (D 4).isReduced_simplyConnectedRootDatum ht
  have hs : (D 4).IsSimplyLaced := by simp
  obtain ⟨θ, k₀, hc, h0⟩ := hasSingleBondRoot_of_ne_A ht (by simp)
  have hθ := diagramRootPerm_eq_self ht hσ hc h0
  set P := (D 4).simplyConnectedRootDatum ht with hP
  set b := (D 4).simplyConnectedBase ht
  have hcomm : ∀ i j, P.pairing i j = P.pairing j i :=
    (D 4).pairing_simplyConnectedRootDatum_comm ht hs
  have hpair : ∀ j, P.pairing θ j = P.root θ k₀ * P.coroot j k₀ := fun j => by
    rw [← RootPairing.root_coroot_eq_pairing,
      (D 4).toLinearMap_simplyConnectedRootDatum_apply_apply ht,
      dotProduct, Finset.sum_eq_single k₀ (fun k _ hk => by rw [h0 k hk, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h)]
  have h1 : 0 < P.root θ k₀ := by
    have := hpair θ
    rw [RootPairing.pairing_same] at this
    by_contra! h
    nlinarith [hc k₀]
  have hk₀ : k₀ = (2 : Fin 4) := by
    have h2 : P.root θ (trialityPermD4 k₀) = P.root θ k₀ := by
      have := congrFun ((D 4).root_diagramRootPerm ht hσ θ) (trialityPermD4 k₀)
      rw [hθ] at this
      exact this.trans (congrArg _ (Equiv.symm_apply_apply _ _))
    have h3 : (trialityPermD4 : Equiv.Perm (Fin 4)) k₀ = k₀ := by
      by_contra h
      rw [h0 _ h] at h2
      omega
    exact (by decide : ∀ k : Fin 4, trialityPermD4 k = k → k = 2) k₀ h3
  have hsimple : ∀ k, P.pairing ((D 4).simpleIndex ht k) θ = P.root θ k := fun k => by
    rw [hcomm, ← RootPairing.root_coroot_eq_pairing,
      (D 4).toLinearMap_simplyConnectedRootDatum_apply_apply ht, (D 4).coroot_simpleIndex ht,
      dotProduct_single, mul_one]
  have hone : ∀ γ, b.height γ = 1 → ∃ k, (D 4).simpleIndex ht k = γ := fun γ h => by
    rw [b.height_eq_one_iff, ← (D 4).support_rationalBase ht] at h
    exact exists_simpleIndex_eq_of_mem_support h
  have hnonneg : ∀ k, 0 ≤ P.root θ k := fun k => by
    by_cases h : k = k₀
    · rw [h]; exact h1.le
    · rw [h0 k h]
  have hD4 : ∀ i j : Fin 4, CartanMatrix.D 4 i j = -1 → i = 2 ∨ j = 2 := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  have key : ∀ m : ℕ, ∀ γ, b.height γ = m + 1 →
      0 ≤ P.pairing γ θ ∧ (1 ≤ m → 0 < P.pairing γ θ) := by
    intro m
    induction m with
    | zero =>
      intro γ hγ
      obtain ⟨k, rfl⟩ := hone γ (by simpa using hγ)
      exact ⟨hsimple k ▸ hnonneg k, by omega⟩
    | succ m ih =>
      intro γ hγ
      obtain ⟨α, β, hα, hβ, e⟩ := exists_height_root_eq_add (ht := ht) (γ := γ) (by
        change 1 < b.height γ
        push_cast at hγ
        omega)
      replace hα : b.height α = m + 1 := by
        change b.height γ = b.height α + 1 at hα
        push_cast at hγ
        omega
      obtain ⟨h2, h3⟩ := ih α hα
      obtain ⟨j, rfl⟩ := hone β hβ
      have h4 : P.pairing γ θ = P.pairing α θ + P.pairing ((D 4).simpleIndex ht j) θ :=
        pairing_eq_add e θ
      rw [hsimple] at h4
      have h5 := hnonneg j
      suffices 0 < P.pairing γ θ from ⟨this.le, fun _ => this⟩
      by_cases hm : 1 ≤ m
      · have := h3 hm
        omega
      obtain ⟨i, rfl⟩ := hone α (by rw [hα]; omega)
      have h6 : (D 4).cartanMatrix i j = -1 := by
        rw [← (D 4).pairing_simpleIndex ht]
        exact pairing_eq_neg_one_of_root_eq_add hs e
      rw [cartanMatrix_D4] at h6
      rw [hsimple] at h4
      have h7 := hnonneg i
      have h8 : i = (2 : Fin 4) ∨ j = (2 : Fin 4) :=
        hD4 i j h6
      rw [← hk₀] at h8
      rcases h8 with rfl | rfl <;> omega
  refine ⟨θ, hθ, fun γ hγ => ?_, fun γ hγ => ?_, ?_⟩
  · by_contra! h
    have h2 := b.height_ne_zero γ
    have h3 : b.height (P.reflectionPerm γ γ) = -b.height γ := b.height_reflectionPerm_self γ
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (a := -b.height γ - 1) (by omega)
    have h4 := (key m _ (by rw [h3]; omega)).1
    rw [RootPairing.pairing_reflectionPerm_self_left] at h4
    have h5 : 0 < P.pairing γ θ := hγ
    omega
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (a := b.height γ - 1) (by omega)
    exact (key m γ (by omega)).2 (by omega)
  · change 0 < P.pairing _ θ
    exact ((hsimple _).trans (congrArg _ hk₀.symm)).symm ▸ h1

variable {ht : (D 4).Valid} {hσ : trialityPermD4 ∈ (D 4).diagramSymmetry} {K : Type*} [Field K]
  [ExpChar K 2] [IsAlgClosed K]
  (horth : ∀ i j : Fin (D 4).rank, (trialityPermD4).SameCycle i j → i ≠ j →
    (D 4).cartanMatrix i j = 0)

/-- `E` is in `U`, and it has at least `2 ^ 9` elements. -/
theorem card_heisenbergPoints_triality {θ : Fin (D 4).numRoots}
    (hθ : (D 4).diagramRootPerm ht hσ θ = θ)
    (hpos : ∀ γ ∈ heisenbergRoots ht θ, 0 < ((D 4).simplyConnectedBase ht).height γ)
    (h2 : ∀ γ, 2 ≤ ((D 4).simplyConnectedBase ht).height γ → γ ∈ heisenbergRoots ht θ)
    (h2' : (D 4).simpleIndex ht (2 : Fin 4) ∈ heisenbergRoots ht θ) :
    heisenbergPoints ht hσ K θ ≤
        (twistedRootGroups ht hσ 2 1 K horth (by norm_num)).U ∧
      2 ^ 9 ≤ Nat.card (heisenbergPoints ht hσ K θ) := by
  have hq : 1 < 2 ^ 1 := by norm_num
  have hfin := finite_fixedSubgroup_twistedEnd ht hσ 2 1 K hq
  let T := twistedTitsSystem ht hσ 2 1 K horth hq
  let R : T.RootGroups 2 (2 ^ 1) := twistedRootGroups ht hσ 2 1 K horth hq
  refine ⟨fun x hx => (mem_twistedRootGroups_U_iff ht hσ 2 1 K horth hq x).2 ?_, ?_⟩
  · rw [← ChevalleyDatum.layer_one]
    exact ((D 4).scChevalleyDatum ht).subsystemPoints_le_iff.2 (fun γ hγ u =>
      ChevalleyDatum.rootSubgroupPoints_mem_layer (hpos γ hγ) u) hx
  let ν : Fin 2 → Fin 4 := ![0, 2]
  let O : Fin 2 → Finset (Fin 4) := ![{0, 1, 3}, {2}]
  have hO : ∀ i j, j ∈ O i ↔ (trialityPermD4).SameCycle (ν i) j := by decide +kernel
  have hν : ∀ i j, ν j ∈ O i → i = j := by decide
  have hcov : ∀ j, ∃ i, j ∈ O i := by decide
  obtain ⟨e, he⟩ := exists_equiv_simple ht hσ 2 1 K horth hq (ν := ν) (O := O) hO hν hcov
  -- the orders of the simple root groups
  have hcard : ∀ i, Nat.card (R.X (e i)) = 2 ^ (O i).card := fun i => by
    refine (natCard_twistedRootGroups_X ht hσ 2 1 K horth hq (e i)).trans ?_
    rw [one_mul, ← Set.ncard_coe_finset]
    congr 2
    ext l
    exact (he i l).symm
  have hX0 : Nat.card (R.X (e 0)) = 8 := hcard 0
  have hX1 : Nat.card (R.X (e 1)) = 2 := hcard 1
  -- the group `E` contains the root groups but one
  have hle : R.part {e 0}ᶜ ≤ heisenbergPoints ht hσ K θ := by
    refine R.part_le_iff.2 ⟨fun x hx => ?_, fun s hs' x hx => ?_⟩
    · have := (mem_twistedRootGroups_V_iff ht hσ 2 1 K horth hq x).1 hx
      exact ((D 4).scChevalleyDatum ht).subsystemPoints_le_iff.2 (fun γ hγ u =>
        ((D 4).scChevalleyDatum ht).rootSubgroupPoints_mem_subsystemPoints K (h2 γ hγ) u) this
    · obtain ⟨i, rfl⟩ := e.surjective s
      have hi : i = 1 := by
        have : i ≠ 0 := fun h => hs' (h ▸ rfl)
        omega
      subst hi
      have h3 := (mem_iSup_simpleRootGroup_iff ht hσ K _ _).1 hx
      refine ((D 4).scChevalleyDatum ht).subsystemPoints_le_iff.2 (fun γ hγ u =>
        ((D 4).scChevalleyDatum ht).rootSubgroupPoints_mem_subsystemPoints K ?_ u) h3
      obtain ⟨m, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hγ
      clear hγ
      induction m with
      | zero =>
        have h4 : twistedNode ht hσ 2 1 K horth hq (e 1) = (2 : Fin 4) :=
          Finset.mem_singleton.1 ((he 1 _).2 (Equiv.Perm.SameCycle.refl _ _))
        change (D 4).simpleIndex ht (twistedNode ht hσ 2 1 K horth hq (e 1)) ∈ _
        rw [h4]
        exact h2'
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (diagramRootPerm_mem_heisenbergRoots hθ).2 ih
  -- the order of `U`, from the element `(s₀ s₁) ^ 3` of the Weyl group
  let v : T.WeylGroup → Fin 2 → ℤ := fun w i => twistedHeight ht hσ 2 1 K horth hq w (ν i)
  have hv : ∀ w j, v w j = twistedHeight ht hσ 2 1 K horth hq w
      (twistedNode ht hσ 2 1 K horth hq (e j)) := fun w j =>
    (twistedHeight_eq_of_sameCycle ht hσ 2 1 K horth hq w
      ((he j _).1 ((hO j _).2 (Equiv.Perm.SameCycle.refl _ _)))).symm
  have hM : ∀ i j, ∑ l ∈ O j, CartanMatrix.D 4 (ν i) l = !![2, -1; -3, 2] i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  have hmul : ∀ w i j, v (e j * w) i = v w i - !![2, -1; -3, 2] i j * v w j := fun w i j => by
    rw [hv w j, ← hM, ← cartanMatrix_D 4]
    exact twistedHeight_mul ht hσ 2 1 K horth hq (he j) w (ν i)
  have hcell : ∀ w j, 0 < v w j → Nat.card (T.bruhatCell (e j * w)) =
      Nat.card (R.X (e j)) * Nat.card (T.bruhatCell w) := fun w j h => by
    rw [hv] at h
    exact R.card_bruhatCell_simple_mul
      ((twistedHeight_node_pos_iff ht hσ 2 1 K horth hq w (e j)).1 h)
  have hv1 : ∀ i, v 1 i = 1 := fun i => by
    change ((D 4).simplyConnectedBase ht).height _ = 1
    rw [map_one, inv_one, map_one]
    exact ((D 4).simplyConnectedBase ht).height_one_of_mem_support
      ((D 4).support_rationalBase ht ▸ (D 4).simpleIndex_mem_support (ht := ht) _)
  have step : ∀ w (a b : ℤ) (c : ℕ), v w 0 = a → v w 1 = b → 0 < b → 0 < a + b →
      Nat.card (T.bruhatCell w) = c * Nat.card T.subgroupB →
      v (e 0 * (e 1 * w)) 0 = -(a + b) ∧ v (e 0 * (e 1 * w)) 1 = 3 * a + 2 * b ∧
        Nat.card (T.bruhatCell (e 0 * (e 1 * w))) = 16 * c * Nat.card T.subgroupB := by
    intro w a b c ha hb hb0 hab hw
    have h3 : v (e 1 * w) 0 = a + b := by rw [hmul, ha, hb]; simp
    have h4 : v (e 1 * w) 1 = -b := by rw [hmul, hb]; simp; ring
    refine ⟨by rw [hmul, h3]; simp; ring, by rw [hmul, h3, h4]; simp; ring, ?_⟩
    rw [hcell _ _ (by omega), hcell _ _ (by omega), hX0, hX1, hw]
    ring
  obtain ⟨a1, b1, c1⟩ := step 1 1 1 1 (hv1 0) (hv1 1) (by norm_num) (by norm_num)
    (by rw [T.bruhatCell_one, one_mul]; rfl)
  obtain ⟨a2, b2, c2⟩ := step _ _ _ _ a1 b1 (by norm_num) (by norm_num) c1
  obtain ⟨-, -, c3⟩ := step _ _ _ _ a2 b2 (by norm_num) (by norm_num) c2
  have h3 := R.card_bruhatCell_le (e 0 * (e 1 * (e 0 * (e 1 * (e 0 * (e 1 * 1))))))
  rw [c3] at h3
  have h4 := Nat.le_of_mul_le_mul_right h3 Nat.card_pos
  have h5 := R.card_U (e 0)
  rw [hX0] at h5
  have h6 := Subgroup.card_le_of_le hle
  omega

open OrbitCover.Squarefree

/-- **The statement on `³D₄(2)` for `n < 32`**: the group has no nontrivial action on fewer than 32
points. -/
theorem simplePrimeOnce_trialityD4_two_of_lt {p k : ℕ} {K : Type} [Field K] [ExpChar K p]
    [IsAlgClosed K] [Fact p.Prime] {ht : (D 4).Valid}
    {hσ : trialityPermD4 ∈ (D 4).diagramSymmetry}
    (horth : ∀ i j : Fin (D 4).rank, (trialityPermD4).SameCycle i j → i ≠ j →
      (D 4).cartanMatrix i j = 0) (hpk : p ^ k = 2) {n : ℕ} (hn : n < 32) :
    SimplePrimeOnce (FixedPointCandidate (twistedPoints ht hσ p k K)) n := by
  obtain ⟨rfl, rfl⟩ := (Fact.out : p.Prime).eq_two_and_eq_one_of_pow_eq_two hpk
  have hq : 1 < 2 ^ 1 := by norm_num
  have hs : (D 4).IsSimplyLaced := by simp
  have hG : D 4 ≠ G2 := by simp
  have hfin := finite_fixedSubgroup_twistedEnd ht hσ 2 1 K hq
  let T := twistedTitsSystem ht hσ 2 1 K horth hq
  let R : T.RootGroups 2 (2 ^ 1) := twistedRootGroups ht hσ 2 1 K horth hq
  have : Nontrivial T.simple := by
    obtain ⟨a, b, h, -⟩ := nodes_triality ht 2 1 K horth hq
    exact ⟨a, b, fun e => h (e ▸ rfl)⟩
  have hirr : T.IsIrreducible :=
    (twistedFixedPointData ht hσ 2 1 K horth hq).isIrreducible_fixedPoints
      (((D 4).scChevalleyDatum ht).isIrreducible_elementaryTitsSystem K)
  have hVU : R.V ≤ ⁅R.U, R.U⁆ := twistedRootGroups_V_le_commutator ht hσ 2 1 K horth hq hs hG
  have hc : ∀ s ∈ T.subgroupB ⊓ T.subgroupN, ∀ t ∈ T.subgroupB ⊓ T.subgroupN, s * t = t * s :=
    fun _ hx _ hy => mul_comm_of_mem_twisted ht hσ 2 1 K horth hq hx hy
  have hZU := normalCore_twistedTitsSystem_subgroupB_inf_U ht hσ 2 1 K horth hq
  obtain ⟨hperf, hnt⟩ := isPerfect_and_nontrivial_commutator_twisted ht hσ 2 1 K horth hq hs hG
  have hU : R.U ≤ commutator _ :=
    R.normalClosure_eq_commutator hVU hirr.exists_mul_ne hq hc ▸ Subgroup.le_normalClosure
  obtain ⟨θ, hθ, hpos, h2, h2'⟩ := exists_heisenberg_triality ht hσ
  obtain ⟨z, hz1, hz, hcomm, hcenter⟩ := heisenberg_twisted (K := K) hs horth hθ hpos
  obtain ⟨hEU, hcard⟩ := card_heisenbergPoints_triality (K := K) horth hθ hpos h2 h2'
  let j : heisenbergPoints ht hσ K θ →* commutator (fixedSubgroup (twistedEnd ht hσ 2 1 K)) :=
    Subgroup.inclusion (hEU.trans hU)
  have h : SimplePrimeOnce (FixedPointCandidate (twistedEnd ht hσ 2 1 K)) n := by
    refine simplePrimeOnce_of_forall_normal (QuotientGroup.mk' _)
      (QuotientGroup.mk'_surjective _) fun {X} _ _ _ _ G φ hφ hker _ _ hX _ => ?_
    exfalso
    -- `z` moves a point
    obtain ⟨x, hx⟩ : ∃ x : X, j z • x ≠ x := by
      by_contra! h
      have h3 : j z ∈ φ.ker := (MonoidHom.mem_ker).2 (Subtype.ext (Equiv.ext fun x =>
        (hφ (j z) x).symm.trans (h x)))
      rw [hker, QuotientGroup.ker_mk', R.center_commutator_eq hq hirr hVU hc hZU] at h3
      exact hz1 (Subtype.ext (Subgroup.mem_bot.1 (hZU.le ⟨h3, hEU z.2⟩)))
    let _ : MulAction (heisenbergPoints ht hσ K θ) X := MulAction.compHom X j
    have h3 := MulAction.two_mul_card_le_sq hz hcomm hcenter (X := X) (x := x) hx
    rw [hX] at h3
    nlinarith
  let ψ : ((D 4).scChevalleyDatum ht).elementarySubgroup K ≃*
      ((D 4).scChevalleyDatum ht).points K :=
    (MulEquiv.subgroupCongr (eq_top_iff.2 fun g _ =>
      mem_elementarySubgroup_scChevalleyDatum ht K g)).trans Subgroup.topEquiv
  exact SimplePrimeOnce.congr h (FixedPointCandidate.congr ψ (MonoidHom.ext fun _ => rfl))

end TauCeti.DynkinType
