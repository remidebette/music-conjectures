module

public import MusicConjectures.Chords.BCIChevalleyFamily
public import MusicConjectures.Chords.BCITwistedDiagram
public import MusicConjectures.Chords.BCITwistedRootGroups

/-!
# The Weyl group of the groups `²D_r(q)`, `²E₆(q)` and `³D₄(q)`

The Weyl group of the Tits system of the fixed points (`BCITwistedRootGroups.lean`) is the group of
the elements of the Weyl group fixed by the symmetry `σ` of the diagram (`twistedWeylHom`); its
simple reflections are those of the orbits of `σ` on the nodes. This file proves the conditions of
the general argument of `notes/problems/bci-lie-type-argument.md` on this Weyl group.

* `exists_length_twisted`: a double coset without elements of length 0 or 1, from
  `BCITwistedDiagram.lean`.
* `nodes_twisted`: three simple reflections, if `σ` fixes two nodes and there is a third one.
* `nodes_triality`: for the symmetry of order 3 of `D₄`, two simple reflections whose product `x`
  satisfies `x ^ 3 ≠ 1`.

R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, American Mathematical
Society, 2016, chapter 11; R. W. Carter, *Simple Groups of Lie Type*, Wiley, 1972, §§13.1-13.3.
-/

@[expose] public section

/-- In a group with three commuting involutions, different, that an endomorphism permutes in a
circle, the fixed elements of the group that they generate are 1 and their product. -/
theorem Subgroup.eq_one_or_eq_of_mem_closure_of_map_eq {W : Type*} [Group W] {x y z v : W}
    (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1) (hxy : Commute x y) (hyz : Commute y z)
    (hxz : Commute x z) (h1 : x ≠ y) (h2 : y ≠ z) (h3 : x ≠ z) {φ : W →* W} (hφx : φ x = y)
    (hφy : φ y = z) (hφz : φ z = x) (hv : v ∈ closure {x, y, z}) (hφ : φ v = v) :
    v = 1 ∨ v = x * y * z := by
  have h : ∃ a b c : ℕ, v = x ^ a * y ^ b * z ^ c := by
    clear hφ
    have hinv : ∀ w ∈ ({x, y, z} : Set W), w⁻¹ = w := by
      rintro w (rfl | rfl | rfl)
      exacts [inv_eq_of_mul_eq_one_left hx, inv_eq_of_mul_eq_one_left hy,
        inv_eq_of_mul_eq_one_left hz]
    have hstep : ∀ w ∈ ({x, y, z} : Set W), ∀ u, (∃ a b c : ℕ, u = x ^ a * y ^ b * z ^ c) →
        ∃ a b c : ℕ, w * u = x ^ a * y ^ b * z ^ c := by
      rintro w hw u ⟨a, b, c, rfl⟩
      rcases hw with rfl | rfl | rfl
      · exact ⟨a + 1, b, c, by rw [pow_succ']; group⟩
      · refine ⟨a, b + 1, c, ?_⟩
        rw [pow_succ', ← mul_assoc, ← mul_assoc, ← mul_assoc, (hxy.symm.pow_right a).eq]
      · refine ⟨a, b, c + 1, ?_⟩
        rw [pow_succ', ← mul_assoc, ← mul_assoc, ← mul_assoc, (hxz.symm.pow_right a).eq,
          mul_assoc (x ^ a), (hyz.symm.pow_right b).eq, ← mul_assoc]
    induction hv using closure_induction_left with
    | one => exact ⟨0, 0, 0, by simp⟩
    | mul_left w hw u _ ih => exact hstep w hw u ih
    | inv_mul_cancel w hw u _ ih => rw [hinv w hw]; exact hstep w hw u ih
  have hpow : ∀ {w : W}, w * w = 1 → ∀ a : ℕ, w ^ a = 1 ∨ w ^ a = w := by
    intro w hw a
    rcases Nat.even_or_odd' a with ⟨m, rfl | rfl⟩
    · exact .inl (by rw [pow_mul, sq, hw, one_pow])
    · exact .inr (by rw [pow_succ, pow_mul, sq, hw, one_pow, one_mul])
  obtain ⟨a, b, c, rfl⟩ := h
  rcases hpow hx a with ha | ha <;> rcases hpow hy b with hb | hb <;>
    rcases hpow hz c with hc | hc <;> rw [ha, hb, hc] at hφ ⊢ <;>
    simp only [one_mul, mul_one, map_mul, map_one, hφx, hφy, hφz, true_or, or_true] at hφ ⊢
  · exact absurd hφ h3
  · exact absurd hφ h2.symm
  · rw [hyz.eq] at hφ
    exact absurd (mul_left_cancel hφ) h1
  · exact absurd hφ h1.symm
  · exact absurd (mul_left_cancel (hxy.eq.trans hφ)) h2
  · exact absurd (mul_right_cancel (hφ.symm.trans hyz.eq)) h3

namespace TauCeti.DynkinType

universe v

variable {t : DynkinType} (ht : t.Valid) {σ : Equiv.Perm (Fin t.rank)} (hσ : σ ∈ t.diagramSymmetry)
  (p k : ℕ) (K : Type v) [Field K]

theorem weylGroupEquiv_simpleReflection (i : Fin t.rank) :
    (t.diagramAut ht hσ).weylGroupEquiv (simpleReflection ht i) = simpleReflection ht (σ i) := by
  rw [RootPairing.Equiv.weylGroupEquiv_ofIdx, diagramAut_indexEquiv, diagramRootPerm_simpleIndex]

theorem sameCycle_nodePerm_iff {i j} : (nodePerm ht K σ).SameCycle i j ↔
    σ.SameCycle ((t.scChevalleyDatum ht).simpleNode K i)
      ((t.scChevalleyDatum ht).simpleNode K j) := by
  have hpow : ∀ (n : ℕ) i, (t.scChevalleyDatum ht).simpleNode K ((nodePerm ht K σ ^ n) i) =
      (σ ^ n) ((t.scChevalleyDatum ht).simpleNode K i) := by
    intro n i
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, simpleNode_nodePerm, ih]
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    rw [hpow]
    exact (Equiv.Perm.SameCycle.refl _ _).pow_right
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [← hpow] at hn
    rw [← ((t.scChevalleyDatum ht).simpleNode_bijective K).1 hn]
    exact (Equiv.Perm.SameCycle.refl _ _).pow_right

/-- The parabolic subgroups of the Weyl group of the Tits system, in the Weyl group. -/
theorem mem_closure_simpleReflection
    {J : Set ((t.scChevalleyDatum ht).elementaryTitsSystem K).simple}
    {a : ((t.scChevalleyDatum ht).elementaryTitsSystem K).WeylGroup}
    (ha : a ∈ ((t.scChevalleyDatum ht).elementaryTitsSystem K).coxeterSystem.parabolic J) :
    (t.scChevalleyDatum ht).elementaryTitsWeylGroupMulEquiv K a ∈
      Subgroup.closure (simpleReflection ht '' ((t.scChevalleyDatum ht).simpleNode K '' J)) := by
  rw [← TitsSystem.closure_image_eq_parabolic] at ha
  have h : Subgroup.closure (Subtype.val '' J) ≤
      (Subgroup.closure (simpleReflection ht '' ((t.scChevalleyDatum ht).simpleNode K '' J))).comap
        ((t.scChevalleyDatum ht).elementaryTitsWeylGroupMulEquiv K).toMonoidHom := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, hi, rfl⟩
    exact Subgroup.subset_closure ⟨_, ⟨i, hi, rfl⟩,
      (t.scChevalleyDatum ht).simpleReflection_simpleNode K i⟩
  exact h ha

variable [ExpChar K p] [IsAlgClosed K]
  (horth : ∀ i j, σ.SameCycle i j → i ≠ j → t.cartanMatrix i j = 0) (hq : 1 < p ^ k)

/-- The Tits system of the fixed points. -/
noncomputable abbrev twistedTitsSystem : TitsSystem (fixedSubgroup (twistedEnd ht hσ p k K)) :=
  TitsSystem.fixedPoints (twistedFixedPointData ht hσ p k K horth hq)

/-- The Weyl group of the fixed points, in the Weyl group. -/
noncomputable def twistedWeylHom :
    (twistedTitsSystem ht hσ p k K horth hq).WeylGroup →*
      (t.simplyConnectedRootDatum ht).weylGroup :=
  ((t.scChevalleyDatum ht).elementaryTitsWeylGroupMulEquiv K).toMonoidHom.comp
    (twistedFixedPointData ht hσ p k K horth hq).weylHom

theorem twistedWeylHom_injective :
    Function.Injective (twistedWeylHom ht hσ p k K horth hq) :=
  ((t.scChevalleyDatum ht).elementaryTitsWeylGroupMulEquiv K).injective.comp
    (twistedFixedPointData ht hσ p k K horth hq).weylHom_injective

theorem weylGroupEquiv_twistedWeylHom (w) :
    (t.diagramAut ht hσ).weylGroupEquiv (twistedWeylHom ht hσ p k K horth hq w) =
      twistedWeylHom ht hσ p k K horth hq w :=
  (weylProjection_weylMap ht hσ p k K _).symm.trans (congrArg _
    ((twistedFixedPointData ht hσ p k K horth hq).weylEnd_weylHom w))

theorem exists_twistedWeylHom_eq {w : (t.simplyConnectedRootDatum ht).weylGroup}
    (hw : (t.diagramAut ht hσ).weylGroupEquiv w = w) :
    ∃ v, twistedWeylHom ht hσ p k K horth hq v = w := by
  set e := (t.scChevalleyDatum ht).elementaryTitsWeylGroupMulEquiv K
  obtain ⟨v, hv⟩ := (twistedFixedPointData ht hσ p k K horth hq).exists_weylHom_eq (w := e.symm w)
    (e.injective ((weylProjection_weylMap ht hσ p k K _).trans (by
      rw [show (t.scChevalleyDatum ht).elementaryTitsWeylGroupMulEquiv K (e.symm w) = w from
        e.apply_symm_apply w, hw])))
  exact ⟨v, (congrArg e hv).trans (e.apply_symm_apply w)⟩

/-- A node of the orbit of a simple reflection of the fixed points. -/
noncomputable def twistedNode (s : (twistedTitsSystem ht hσ p k K horth hq).simple) :
    Fin t.rank :=
  (t.scChevalleyDatum ht).simpleNode K ((twistedFixedPointData ht hσ p k K horth hq).node s)

theorem image_simpleNode_orbit (s : (twistedTitsSystem ht hσ p k K horth hq).simple) :
    (t.scChevalleyDatum ht).simpleNode K ''
        (twistedFixedPointData ht hσ p k K horth hq).orbit s =
      {j | σ.SameCycle (twistedNode ht hσ p k K horth hq s) j} := by
  ext j
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (sameCycle_nodePerm_iff ht K).1 hi
  · intro hj
    obtain ⟨i, rfl⟩ := ((t.scChevalleyDatum ht).simpleNode_bijective K).2 j
    exact ⟨i, (sameCycle_nodePerm_iff ht K).2 hj, rfl⟩

theorem twistedWeylHom_mem (s : (twistedTitsSystem ht hσ p k K horth hq).simple) :
    twistedWeylHom ht hσ p k K horth hq s ∈ Subgroup.closure (simpleReflection ht ''
      {j | σ.SameCycle (twistedNode ht hσ p k K horth hq s) j}) := by
  rw [← image_simpleNode_orbit]
  exact mem_closure_simpleReflection ht K
    ((twistedFixedPointData ht hσ p k K horth hq).weylHom_mem s)

theorem twistedWeylHom_ne_one (s : (twistedTitsSystem ht hσ p k K horth hq).simple) :
    twistedWeylHom ht hσ p k K horth hq s ≠ 1 := fun h =>
  (twistedTitsSystem ht hσ p k K horth hq).simple_ne_one s.2
    (twistedWeylHom_injective ht hσ p k K horth hq (h.trans (map_one _).symm))

/-- The simple reflections of the fixed points are the orbits of `σ`. -/
theorem eq_of_sameCycle_twistedNode {s s' : (twistedTitsSystem ht hσ p k K horth hq).simple}
    (h : σ.SameCycle (twistedNode ht hσ p k K horth hq s) (twistedNode ht hσ p k K horth hq s')) :
    s = s' :=
  (twistedFixedPointData ht hσ p k K horth hq).eq_of_mem_orbit
    ((sameCycle_nodePerm_iff ht K).2 h)
    ((twistedFixedPointData ht hσ p k K horth hq).node_mem_orbit s')

theorem exists_sameCycle_twistedNode (i : Fin t.rank) :
    ∃ s, σ.SameCycle (twistedNode ht hσ p k K horth hq s) i := by
  obtain ⟨j, rfl⟩ := ((t.scChevalleyDatum ht).simpleNode_bijective K).2 i
  obtain ⟨s, hs⟩ := (twistedFixedPointData ht hσ p k K horth hq).exists_mem_orbit j
  exact ⟨s, (sameCycle_nodePerm_iff ht K).1 hs⟩

theorem twistedWeylHom_mem_compl {s : (twistedTitsSystem ht hσ p k K horth hq).simple}
    {a : (twistedTitsSystem ht hσ p k K horth hq).WeylGroup}
    (ha : a ∈ (twistedTitsSystem ht hσ p k K horth hq).coxeterSystem.parabolic {s}ᶜ) :
    twistedWeylHom ht hσ p k K horth hq a ∈ Subgroup.closure (simpleReflection ht ''
      {j | σ.SameCycle (twistedNode ht hσ p k K horth hq s) j}ᶜ) := by
  rw [← TitsSystem.closure_image_eq_parabolic] at ha
  have h : Subgroup.closure (Subtype.val '' {s}ᶜ) ≤ (Subgroup.closure (simpleReflection ht ''
      {j | σ.SameCycle (twistedNode ht hσ p k K horth hq s) j}ᶜ)).comap
        (twistedWeylHom ht hσ p k K horth hq) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨s', hs', rfl⟩
    have hsub : {j | σ.SameCycle (twistedNode ht hσ p k K horth hq s') j} ⊆
        {j | σ.SameCycle (twistedNode ht hσ p k K horth hq s) j}ᶜ := fun j hj hj' =>
      hs' (eq_of_sameCycle_twistedNode ht hσ p k K horth hq
        (Equiv.Perm.SameCycle.trans hj (Equiv.Perm.SameCycle.symm hj')))
    exact Subgroup.closure_mono (Set.image_mono hsub)
      (twistedWeylHom_mem ht hσ p k K horth hq s')
  exact h ha

/-- For each `s`, a double coset of the parabolic subgroup without `s` has no element of length 0
or 1. -/
theorem exists_length_twisted (hs : t.IsSimplyLaced) (hA : ∀ n, t ≠ A n) (hr : 1 < t.rank)
    (s : (twistedTitsSystem ht hσ p k K horth hq).simple) :
    ∃ w, ∀ a ∈ (twistedTitsSystem ht hσ p k K horth hq).coxeterSystem.parabolic {s}ᶜ,
      ∀ b ∈ (twistedTitsSystem ht hσ p k K horth hq).coxeterSystem.parabolic {s}ᶜ,
        2 ≤ (twistedTitsSystem ht hσ p k K horth hq).coxeterSystem.length (a * w * b) := by
  obtain ⟨w, hwσ, hw⟩ := exists_fixed_forall_notMem ht hσ hs (hasSingleBondRoot_of_ne_A ht hA) hr
    horth (twistedNode ht hσ p k K horth hq s)
  obtain ⟨v, rfl⟩ := exists_twistedWeylHom_eq ht hσ p k K horth hq hwσ
  refine ⟨v, fun a ha b hb => ?_⟩
  obtain ⟨h1, h2⟩ := hw _ (twistedWeylHom_mem_compl ht hσ p k K horth hq ha) _
    (twistedWeylHom_mem_compl ht hσ p k K horth hq hb)
  rw [← map_mul, ← map_mul] at h1 h2
  by_contra! hlt
  obtain h0 | h0 : (twistedTitsSystem ht hσ p k K horth hq).coxeterSystem.length (a * v * b) = 0 ∨
    (twistedTitsSystem ht hσ p k K horth hq).coxeterSystem.length (a * v * b) = 1 := by omega
  · rw [CoxeterSystem.length_eq_zero_iff] at h0
    exact h1 (by rw [h0, map_one]; exact one_mem _)
  · rw [CoxeterSystem.length_eq_one_iff] at h0
    obtain ⟨s', hs'⟩ := h0
    rw [TitsSystem.coxeterSystem_simple] at hs'
    rw [hs'] at h1 h2
    by_cases h : s' = s
    · exact h2 (h ▸ twistedWeylHom_mem ht hσ p k K horth hq s')
    · exact h1 (twistedWeylHom_mem_compl ht hσ p k K horth hq (by
        rw [← TitsSystem.closure_image_eq_parabolic]
        exact Subgroup.subset_closure ⟨s', h, rfl⟩))

/-- There are three simple reflections if `σ` fixes two nodes and there is a third one. -/
theorem nodes_twisted {i j l : Fin t.rank} (hi : σ i = i) (hj : σ j = j) (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) :
    ∃ a b c : (twistedTitsSystem ht hσ p k K horth hq).simple, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha⟩ := exists_sameCycle_twistedNode ht hσ p k K horth hq i
  obtain ⟨b, hb⟩ := exists_sameCycle_twistedNode ht hσ p k K horth hq j
  obtain ⟨c, hc⟩ := exists_sameCycle_twistedNode ht hσ p k K horth hq l
  refine ⟨a, b, c, ?_, ?_, ?_⟩
  · rintro rfl
    exact hij ((ha.symm.trans hb).eq_of_left hi)
  · rintro rfl
    exact hil ((ha.symm.trans hc).eq_of_left hi)
  · rintro rfl
    exact hjl ((hb.symm.trans hc).eq_of_left hj)

end TauCeti.DynkinType

namespace TauCeti.DynkinType

universe v

/-- The reflections of the simple roots of `D₄`, on the coordinates of a weight. -/
def reflectD4 (i : Fin (D 4).rank) (x : Fin (D 4).rank → ℤ) : Fin (D 4).rank → ℤ :=
  fun j => x j - x i * CartanMatrix.D 4 i j

variable (ht : (D 4).Valid)

theorem cartanMatrix_D4 (i j : Fin (D 4).rank) :
    (D 4).cartanMatrix i j = CartanMatrix.D 4 i j :=
  congrFun (congrFun (cartanMatrix_D 4) i) j

theorem simpleReflection_D4_smul (i : Fin (D 4).rank) (x : Fin (D 4).rank → ℤ) :
    simpleReflection ht i • x = reflectD4 i x := by
  rw [ofIdx_smul_eq, (D 4).coroot_simpleIndex ht, dotProduct_single, mul_one,
    (D 4).root_simpleIndex ht]
  funext j
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cartanMatrix_D4, reflectD4]

variable (p k : ℕ) (K : Type v) [Field K] [ExpChar K p] [IsAlgClosed K]
  (horth : ∀ i j, Equiv.Perm.SameCycle (α := Fin (D 4).rank) trialityPermD4 i j → i ≠ j →
    (D 4).cartanMatrix i j = 0) (hq : 1 < p ^ k)

/-- For the symmetry of order 3 of `D₄`, the product `x` of the two simple reflections satisfies
`x ^ 3 ≠ 1`. -/
theorem nodes_triality :
    ∃ a b : (twistedTitsSystem ht trialityPermD4_mem_diagramSymmetry p k K horth hq).simple,
      (a : (twistedTitsSystem ht trialityPermD4_mem_diagramSymmetry p k K horth hq).WeylGroup) * b ≠
          b * a ∧
        ((a : (twistedTitsSystem ht trialityPermD4_mem_diagramSymmetry p k K horth hq).WeylGroup) *
          b) ^ 3 ≠ 1 := by
  have hσ := trialityPermD4_mem_diagramSymmetry
  let σ : Equiv.Perm (Fin (D 4).rank) := trialityPermD4
  let s : Fin (D 4).rank → ((D 4).simplyConnectedRootDatum ht).weylGroup := simpleReflection ht
  have hs : ∀ i x, s i • x = reflectD4 i x := simpleReflection_D4_smul ht
  let n : Fin 4 → Fin (D 4).rank := id
  have hsq : ∀ i, s i * s i = 1 := fun i => RootPairing.weylGroup.ofIdx_mul_self _ _
  have hne : ∀ i j : Fin 4, i ≠ j → s i ≠ s j := by
    intro i j hij h
    have h1 := (hs i fun _ => 1).symm.trans ((congrArg (· • fun _ => (1 : ℤ)) h).trans (hs j _))
    have h2 : ∀ i j : Fin 4, i ≠ j → ∃ l, (1 : ℤ) - 1 * CartanMatrix.D 4 i l ≠
      1 - 1 * CartanMatrix.D 4 j l := by decide
    obtain ⟨l, hl⟩ := h2 i j hij
    exact hl (congrFun h1 l)
  have hcomm : ∀ i j, CartanMatrix.D 4 i j = 0 → CartanMatrix.D 4 j i = 0 →
      Commute (s i) (s j) := fun i j h h' =>
    RootPairing.weylGroup.commute_ofIdx_of_isOrthogonal _
      ⟨((D 4).pairing_simpleIndex ht i j).trans ((cartanMatrix_D4 i j).trans h),
        ((D 4).pairing_simpleIndex ht j i).trans ((cartanMatrix_D4 j i).trans h')⟩
  have hφ : ∀ i, ((D 4).diagramAut ht hσ).weylGroupEquiv (s i) = s (σ i) :=
    weylGroupEquiv_simpleReflection ht hσ
  obtain ⟨a, ha⟩ := exists_sameCycle_twistedNode ht hσ p k K horth hq (n 0)
  obtain ⟨b, hb⟩ := exists_sameCycle_twistedNode ht hσ p k K horth hq (n 2)
  set ψ := twistedWeylHom ht hσ p k K horth hq
  have h03 : trialityPermD4.SameCycle 0 3 := ⟨1, by simp⟩
  have h31 : trialityPermD4.SameCycle 3 1 := ⟨1, by simp⟩
  have hO : ∀ j, σ.SameCycle (n 0) j → j = n 0 ∨ j = n 3 ∨ j = n 1 := by
    intro j h
    have hj : j ≠ n 2 := by
      rintro rfl
      exact absurd (Equiv.Perm.SameCycle.eq_of_right h trialityPermD4_apply_two)
        (by decide : (0 : Fin 4) ≠ 2)
    exact (by decide : ∀ j : Fin 4, j ≠ 2 → j = 0 ∨ j = 3 ∨ j = 1) j hj
  have hO' : ∀ j, σ.SameCycle (n 2) j → j = n 2 := fun j h =>
    (Equiv.Perm.SameCycle.eq_of_left h trialityPermD4_apply_two).symm
  have hψa : ψ a = s (n 0) * s (n 3) * s (n 1) := by
    refine (Subgroup.eq_one_or_eq_of_mem_closure_of_map_eq (hsq _) (hsq _) (hsq _)
      (hcomm _ _ (by decide) (by decide)) (hcomm _ _ (by decide) (by decide))
      (hcomm _ _ (by decide) (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
      (hne _ _ (by decide)) (φ := (((D 4).diagramAut ht hσ).weylGroupEquiv).toMonoidHom)
      ((hφ _).trans (congrArg s trialityPermD4_apply_zero))
      ((hφ _).trans (congrArg s trialityPermD4_apply_three))
      ((hφ _).trans (congrArg s trialityPermD4_apply_one)) ?_
      (weylGroupEquiv_twistedWeylHom ht hσ p k K horth hq a)).resolve_left
      (twistedWeylHom_ne_one ht hσ p k K horth hq a)
    refine Subgroup.closure_mono ?_ (twistedWeylHom_mem ht hσ p k K horth hq a)
    rintro _ ⟨j, hj, rfl⟩
    rcases hO j (ha.symm.trans hj) with rfl | rfl | rfl
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]
  have hψb : ψ b = s (n 2) := by
    have h3 : ψ b ∈ Subgroup.closure {s (n 2)} := by
      refine Subgroup.closure_mono ?_ (twistedWeylHom_mem ht hσ p k K horth hq b)
      rintro _ ⟨j, hj, rfl⟩
      rw [hO' j (hb.symm.trans hj)]
      rfl
    obtain ⟨m, hm⟩ := Subgroup.mem_closure_singleton.1 h3
    rcases Int.even_or_odd' m with ⟨m, rfl | rfl⟩
    · rw [zpow_mul, zpow_two, hsq, one_zpow] at hm
      exact absurd hm.symm (twistedWeylHom_ne_one ht hσ p k K horth hq b)
    · rw [zpow_add, zpow_mul, zpow_two, hsq, one_zpow, one_mul, zpow_one] at hm
      exact hm.symm
  let ρ : Fin (D 4).rank → ℤ := fun _ => 1
  refine ⟨a, b, fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (fun w => ψ w • ρ) h
    simp only [map_mul, hψa, hψb, mul_smul, hs] at h1
    exact absurd (congrFun h1 (n 2)) (by decide)
  · have h1 := congrArg (fun w => ψ w • ρ) h
    simp only [map_mul, map_one, hψa, hψb, pow_succ, pow_zero, one_mul, mul_smul,
      one_smul, hs] at h1
    exact absurd (congrFun h1 (n 2)) (by decide)

end TauCeti.DynkinType
