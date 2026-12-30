module

public import MusicConjectures.Chords.BCIBasedFixedPoints
public import MusicConjectures.Chords.BCIReeF4SmallIndex

/-!
# The Tits system of `²F₄(q)`

The fixed points of the Steinberg endomorphism `reeEnd K m` of `F₄` have a Tits system
(`reeFixedPointData`), from `BCIBasedFixedPoints.lean`. The square of this endomorphism is the
Frobenius map `x ↦ x ^ q`, `q = 2^(2m+1)` (`reeEnd_reeEnd`), and it exchanges the nodes `i` and
`3 - i` of the diagram. The groups of the two orbits of simple roots are the groups of the lists
`[r, rho r]`, for `r = 0, 3`, and `[r, rho r, 5, 7]`, for `r = 1, 2` (`mem_iSup_iff`).

R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, American Mathematical
Society, 2016, §11; R. W. Carter, *Simple Groups of Lie Type*, Wiley, 1972, Chapters 13-14.
-/

@[expose] public section

open Multiplicative
open scoped commutatorElement

namespace TauCeti.F4ShortRoot

open DynkinType

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [IsAlgClosed K] {m : ℕ}

/-! ### The Steinberg endomorphism -/

theorem reeEnd_reeEnd_x (i : Fin 48) (u : K) :
    reeEnd K m (reeEnd K m (x i u)) = x i (u ^ reeOrder m) := by
  rw [reeEnd_x, reeEnd_x, rho_rho, pow_pow_reeExp]

theorem reeEnd_reeEnd [CharP K 2] (g : chevalleyDatum.points K) :
    reeEnd K m (reeEnd K m g) = chevalleyDatum.frobenius 2 (2 * m + 1) K g := by
  have h := chevalleyDatum.mem_elementarySubgroup_of_isAlgClosed K g
  have hle : chevalleyDatum.elementarySubgroup K ≤
      ((reeEnd K m).comp (reeEnd K m)).eqLocus (chevalleyDatum.frobenius 2 (2 * m + 1) K) := by
    rw [ChevalleyDatum.elementarySubgroup_def, Subgroup.closure_le]
    refine Set.iUnion_subset fun γ => ?_
    rintro _ ⟨u, rfl⟩
    exact (reeEnd_reeEnd_x γ u.toAdd).trans
      (chevalleyDatum.frobenius_rootSubgroupPoints 2 (2 * m + 1) K γ u.toAdd).symm
  exact hle h

theorem characterMap_reeEnd_sq [CharP K 2] :
    (isBased_reeEnd K m).isStandard.characterMap ^ 2 = ((2 ^ (2 * m + 1) : ℕ) : ℤ) • 1 := by
  have h : HPow.hPow (α := Monoid.End (chevalleyDatum.points K)) (reeEnd K m) 2 =
      chevalleyDatum.frobenius 2 (2 * m + 1) K :=
    MonoidHom.ext fun g => (DFunLike.congr_fun
      (pow_two (M := Monoid.End (chevalleyDatum.points K)) (reeEnd K m)) g).trans (reeEnd_reeEnd g)
  refine (ChevalleyDatum.IsStandard.characterMap_pow (F := reeEnd K m) _ 2).symm.trans
    ((ChevalleyDatum.IsStandard.characterMap_congr h _
      (chevalleyDatum.isStandard_frobenius 2 _)).trans ?_)
  rw [ChevalleyDatum.IsStandard.characterMap_frobenius, Nat.cast_smul_eq_nsmul]

theorem rootPerm_reeEnd (γ : Fin 48) :
    (isBased_reeEnd K m).isStandard.rootPerm (γ : Fin F4.numRoots) = rho γ := by
  apply ChevalleyDatum.IsStandard.rootPerm_eq_of_map_range
  apply le_antisymm
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨_, (reeEnd_x K m γ u.toAdd).symm⟩
  · rintro _ ⟨u, rfl⟩
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u.toAdd
      (Nat.pos_of_ne_zero (two_pow_mul_reeExp_ne_zero (m := m) γ))
    refine ⟨_, ⟨ofAdd v, rfl⟩, ?_⟩
    exact (reeEnd_x K m γ v).trans (by rw [hv]; rfl)

/-! ### The groups of the orbits of simple roots -/

theorem f4Reflection_rho (i j : Fin 48) :
    rho (f4ReflectionIndex i j) = f4ReflectionIndex (rho i) (rho j) := by
  rw [← rho_eq, ← rho_eq, ← rho_eq, f4SpecialIsogenyIndex_f4ReflectionIndex]

theorem reflectionPerm_eq (i j : Fin 48) :
    (F4.simplyConnectedRootDatum valid_F4).reflectionPerm (i : Fin F4.numRoots) j =
      f4ReflectionIndex i j := by
  rw [simplyConnectedRootDatum_F4]
  exact f4SimplyConnectedRootDatum_reflectionPerm i j

/-- The simple root of a node. -/
theorem simpleIndex_eq (i : Fin 4) :
    (F4.simpleIndex valid_F4 i : Fin 48) = Fin.castAdd 44 i := simpleIndex_F4 valid_F4 i

theorem rho_castAdd (i : Fin 4) : rho (Fin.castAdd 44 i) = Fin.castAdd 44 (lengthPermF4 i) := by
  rw [← rho_eq, f4SpecialIsogenyIndex_castAdd]

theorem rho_simpleIndex (i : Fin 4) : rho (F4.simpleIndex valid_F4 i : Fin F4.numRoots) =
    F4.simpleIndex valid_F4 (lengthPermF4 i : Fin 4) :=
  (congrArg rho (simpleIndex_eq i)).trans ((rho_castAdd i).trans (simpleIndex_eq _).symm)

theorem rootPerm_reeEnd_reflectionPerm (i : Fin 4) (γ : Fin 48) :
    (isBased_reeEnd K m).isStandard.rootPerm ((F4.simplyConnectedRootDatum valid_F4).reflectionPerm
        (F4.simpleIndex valid_F4 i) (γ : Fin F4.numRoots)) =
      (F4.simplyConnectedRootDatum valid_F4).reflectionPerm
        (F4.simpleIndex valid_F4 (lengthPermF4 i : Fin 4))
          ((isBased_reeEnd K m).isStandard.rootPerm (γ : Fin F4.numRoots)) := by
  refine (congrArg _ (reflectionPerm_eq _ _)).trans ((rootPerm_reeEnd _).trans
    ((f4Reflection_rho _ _).trans ?_))
  refine (reflectionPerm_eq _ _).symm.trans ?_
  rw [← rootPerm_reeEnd (K := K) (m := m) γ, ← rho_simpleIndex]

/-- The roots of the group of an orbit that are not simple. -/
def blockTail (r : Fin 48) : List (Fin 48) := if r = 0 ∨ r = 3 then [] else [5, 7]

/-- The positive roots that are combinations of the simple roots `r` and `rho r`. -/
def block (r : Fin 48) : List (Fin 48) := r :: rho r :: blockTail r

theorem isPaired_block : ∀ r : Fin 48, (r : ℕ) < 4 → isPaired (block r) := by
  decide +kernel

variable [CharP K 2]

omit [Algebra (ZMod 2) K] [IsAlgClosed K] in
theorem exists_commutatorElement_one_two (u v : K) :
    ∃ w, ⁅x 1 u, x 2 v⁆ = x 5 (u * v) * x 7 w := by
  obtain ⟨s, hs, e⟩ := exists_commutatorElement_mul_eq (α := 1) (A := []) (β := 2) (B := [])
    (δ := 5) (S := [7]) (by decide +kernel) u v (one_mem _) (one_mem _)
  obtain ⟨w, n, hn, rfl⟩ := exists_eq_mul_of_mem (i := 7) (l := []) (by decide +kernel) hs
  have hb : partPoints K [] ≤ ⊥ := partPoints_le_iff.2 (by simp)
  obtain rfl := Subgroup.mem_bot.1 (hb hn)
  exact ⟨w, by simpa using e⟩

/-- The commutator of the two simple root groups of the double bond, with its two terms: the special
isogeny exchanges the two terms. -/
theorem commutatorElement_one_two (u v : K) :
    ⁅x 1 u, x 2 v⁆ = x 5 (u * v) * x 7 (u * v ^ 2) := by
  obtain ⟨w, hw⟩ := exists_commutatorElement_one_two u v
  obtain ⟨w', hw'⟩ := exists_commutatorElement_one_two (v ^ 2) u
  have h := congrArg (specialIsogenyEnd K) hw
  rw [map_commutatorElement, map_mul, specialIsogenyEnd_x, specialIsogenyEnd_x,
    specialIsogenyEnd_x, specialIsogenyEnd_x, show reeExp 1 = 1 by decide,
    show reeExp 2 = 2 by decide, show reeExp 5 = 2 by decide, show reeExp 7 = 1 by decide,
    show rho 1 = 2 by decide, show rho 2 = 1 by decide, show rho 5 = 7 by decide,
    show rho 7 = 5 by decide, pow_one, pow_one, ← commutatorElement_inv, hw', mul_inv_rev,
    ← x_neg, ← x_neg, CharTwo.neg_eq, CharTwo.neg_eq,
    x_mul_comm (i := 7) (j := 5) (by decide) (by decide) (by decide +kernel),
    x_mul_comm (i := 7) (j := 5) (by decide) (by decide) (by decide +kernel)] at h
  have h1 := x_mul_inj (i := 5) (l := [7]) (by decide +kernel) (x_mem_partPoints (by simp) _)
    (x_mem_partPoints (by simp) _) h
  rw [hw, ← h1, mul_comm (v ^ 2)]

/-- The root groups of the roots 1 and 2 generate the group of the roots 1, 2, 5, 7. -/
theorem partPoints_block_le {r : Fin 48} (hr : (r : ℕ) < 4)
    {N : Subgroup (chevalleyDatum.points K)} (h1 : ∀ u, x r u ∈ N) (h2 : ∀ u, x (rho r) u ∈ N) :
    partPoints K (block r) ≤ N := by
  have key (h1 : ∀ u, x 1 u ∈ N) (h2 : ∀ u, x 2 u ∈ N) : (∀ u, x 5 u ∈ N) ∧ ∀ u, x 7 u ∈ N := by
    have h7 : ∀ u, x 7 u ∈ N := fun c => by
      obtain ⟨t, ht⟩ : ∃ t : K, t ∉ ({0, 1} : Set K) := by
        have := IsAlgClosed.instInfinite (K := K)
        exact ((Set.toFinite ({0, 1} : Set K)).infinite_compl).nonempty
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
      have h0 : t + 1 ≠ 0 := fun h => ht.2 (CharTwo.add_eq_zero.1 h)
      have e1 := commutatorElement_one_two (c / t) t
      have e2 := commutatorElement_one_two (c / (t + 1)) (t + 1)
      have hc {a b : chevalleyDatum.points K} (ha : a ∈ N) (hb : b ∈ N) : ⁅a, b⁆ ∈ N :=
        mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
      have h := mul_mem (inv_mem (hc (h1 (c / t)) (h2 t)))
        (hc (h1 (c / (t + 1))) (h2 (t + 1)))
      rw [e1, e2, div_mul_cancel₀ _ ht.1, div_mul_cancel₀ _ h0] at h
      have h' : x 7 c = (x 5 c * x 7 (c / t * t ^ 2))⁻¹ *
          (x 5 c * x 7 (c / (t + 1) * (t + 1) ^ 2)) := by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← x_neg, ← x_add]
        congr 1
        field_simp
        ring
      rw [h']
      exact h
    refine ⟨fun c => ?_, h7⟩
    have e1 := commutatorElement_one_two c 1
    rw [mul_one] at e1
    rw [eq_mul_inv_of_mul_eq e1.symm]
    exact mul_mem (mul_mem (mul_mem (mul_mem (h1 _) (h2 _)) (inv_mem (h1 _))) (inv_mem (h2 _)))
      (inv_mem (h7 _))
  have hcases : ∀ r : Fin 48, (r : ℕ) < 4 → r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by decide
  refine partPoints_le_iff.2 ?_
  obtain rfl | rfl | rfl | rfl := hcases r hr
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = rho 0 := by simpa [block, blockTail] using hi
    exacts [h1, h2]
  · obtain ⟨h5, h7⟩ := key h1 h2
    intro i hi
    obtain rfl | rfl | rfl | rfl : i = 1 ∨ i = rho 1 ∨ i = 5 ∨ i = 7 := by
      simpa [block, blockTail] using hi
    exacts [h1, h2, h5, h7]
  · obtain ⟨h5, h7⟩ := key h2 h1
    intro i hi
    obtain rfl | rfl | rfl | rfl : i = 2 ∨ i = rho 2 ∨ i = 5 ∨ i = 7 := by
      simpa [block, blockTail] using hi
    exacts [h1, h2, h5, h7]
  · intro i hi
    obtain rfl | rfl : i = 3 ∨ i = rho 3 := by simpa [block, blockTail] using hi
    exacts [h1, h2]

/-! ### The Tits system -/

variable (K)

/-- The Tits system of `F₄`. -/
noncomputable abbrev titsF4 : TitsSystem (chevalleyDatum.elementarySubgroup K) :=
  chevalleyDatum.elementaryTitsSystem K

instance : Finite (titsF4 K).simple := chevalleyDatum.finite_simple K

/-- The simple root of a simple reflection, as a number less than 4. -/
noncomputable def nodeRoot (i : (titsF4 K).simple) : Fin 48 := chevalleyDatum.simpleRootOf K i

omit [Algebra (ZMod 2) K] [IsAlgClosed K] [CharP K 2] in
theorem nodeRoot_eq (i : (titsF4 K).simple) :
    nodeRoot K i = Fin.castAdd 44 (chevalleyDatum.simpleNode K i : Fin 4) := simpleIndex_eq _

omit [Algebra (ZMod 2) K] [IsAlgClosed K] [CharP K 2] in
theorem nodeRoot_lt (i : (titsF4 K).simple) : (nodeRoot K i : ℕ) < 4 := by
  rw [nodeRoot_eq]
  exact (chevalleyDatum.simpleNode K i : Fin 4).2

omit [Algebra (ZMod 2) K] [IsAlgClosed K] [CharP K 2] in
theorem nodeRoot_injective : Function.Injective (nodeRoot K) :=
  chevalleyDatum.simpleRootOf_injective K

omit [Algebra (ZMod 2) K] [IsAlgClosed K] [CharP K 2] in
theorem exists_nodeRoot_eq {r : Fin 48} (hr : (r : ℕ) < 4) : ∃ i, nodeRoot K i = r := by
  obtain ⟨i, hi⟩ := (chevalleyDatum.simpleNode_bijective K).2 (⟨r, hr⟩ : Fin 4)
  refine ⟨i, ?_⟩
  rw [nodeRoot_eq, hi]
  rfl

/-- The permutation of the simple reflections. -/
noncomputable def reePerm : Equiv.Perm (titsF4 K).simple :=
  chevalleyDatum.simplePerm K (lengthPermF4 : Equiv.Perm (Fin 4))

omit [Algebra (ZMod 2) K] [IsAlgClosed K] [CharP K 2] in
theorem nodeRoot_reePerm (i) : nodeRoot K (reePerm K i) = rho (nodeRoot K i) := by
  refine Eq.trans ?_ (rho_simpleIndex (chevalleyDatum.simpleNode K i : Fin 4)).symm
  exact congrArg (F4.simpleIndex valid_F4) (chevalleyDatum.simpleNode_simplePerm K
    (lengthPermF4 : Equiv.Perm (Fin 4)) i)

omit [Algebra (ZMod 2) K] [IsAlgClosed K] [CharP K 2] in
theorem sameCycle_reePerm_iff {i j} : (reePerm K).SameCycle i j ↔
    nodeRoot K j = nodeRoot K i ∨ nodeRoot K j = rho (nodeRoot K i) := by
  have hsq : ∀ i, reePerm K (reePerm K i) = i := fun i => nodeRoot_injective K (by
    rw [nodeRoot_reePerm, nodeRoot_reePerm, rho_rho])
  constructor
  · rintro ⟨n, rfl⟩
    have h2 : reePerm K ^ (2 : ℤ) = 1 := Equiv.ext fun i => by
      rw [zpow_two]; exact hsq i
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [zpow_mul, h2, one_zpow]
      exact .inl rfl
    · rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
      exact .inr (nodeRoot_reePerm K i)
  · rintro (h | h)
    · rw [nodeRoot_injective K h]
    · rw [← nodeRoot_reePerm] at h
      rw [nodeRoot_injective K h]
      exact ⟨1, by simp⟩

/-- The product of the root groups of an orbit of simple reflections. -/
theorem mem_iSup_iff (i) (g : chevalleyDatum.elementarySubgroup K) :
    g ∈ ⨆ j ∈ {j | (reePerm K).SameCycle i j}, chevalleyDatum.simpleRootGroup K j ↔
      (g : chevalleyDatum.points K) ∈ partPoints K (block (nodeRoot K i)) := by
  have hX (j) : (chevalleyDatum.simpleRootGroup K j).map
      (chevalleyDatum.elementarySubgroup K).subtype =
      (chevalleyDatum.rootSubgroupPoints (nodeRoot K j : Fin F4.numRoots) K).range :=
    Subgroup.map_subgroupOf_eq_of_le fun g _ =>
      chevalleyDatum.mem_elementarySubgroup_of_isAlgClosed K g
  have h : (⨆ j ∈ {j | (reePerm K).SameCycle i j}, chevalleyDatum.simpleRootGroup K j).map
      (chevalleyDatum.elementarySubgroup K).subtype = partPoints K (block (nodeRoot K i)) := by
    simp only [Subgroup.map_iSup, hX]
    have hle (j) (hj : (reePerm K).SameCycle i j) :
        (chevalleyDatum.rootSubgroupPoints (nodeRoot K j : Fin F4.numRoots) K).range ≤
          ⨆ j ∈ {j | (reePerm K).SameCycle i j},
            (chevalleyDatum.rootSubgroupPoints (nodeRoot K j : Fin F4.numRoots) K).range :=
      le_iSup₂ (f := fun j (_ : j ∈ {j | (reePerm K).SameCycle i j}) =>
        (chevalleyDatum.rootSubgroupPoints (nodeRoot K j : Fin F4.numRoots) K).range) j hj
    refine le_antisymm (iSup₂_le fun j hj => ?_)
      (partPoints_block_le (nodeRoot_lt K i) (fun u => hle i (.refl _ _) ⟨ofAdd u, rfl⟩)
        fun u => ?_)
    · rintro _ ⟨u, rfl⟩
      refine x_mem_partPoints (i := nodeRoot K j) ?_ u.toAdd
      rcases (sameCycle_reePerm_iff K).1 hj with h | h <;> rw [h] <;> simp [block]
    · have h1 := hle (reePerm K i) ⟨1, by simp⟩ ⟨ofAdd u, rfl⟩
      rw [nodeRoot_reePerm] at h1
      exact h1
  rw [← h]
  exact (Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)).symm

variable (m)

/-- The data for the Tits system of the fixed points of the Steinberg endomorphism. -/
noncomputable def reeFixedPointData :
    (titsF4 K).FixedPointData (ChevalleyDatum.elementaryEnd (reeEnd K m)) :=
  ChevalleyDatum.basedFixedPointData (isBased_reeEnd K m)
    (injective_one_sub_of_pow_eq_smul_one characterMap_reeEnd_sq (by
      have : 1 < 2 ^ (2 * m + 1) := Nat.one_lt_two_pow (by omega)
      exact_mod_cast this.ne'))
    (σ := (lengthPermF4 : Equiv.Perm (Fin 4)))
    (rootPerm_reeEnd_reflectionPerm (K := K) (m := m))
    (fun i => by
      have hp := isPaired_block _ (nodeRoot_lt K i)
      obtain ⟨n, hn, hF⟩ := exists_fixed (K := K) (m := m) hp (one_pow _)
      refine ⟨⟨x (nodeRoot K i) 1 * n, chevalleyDatum.mem_elementarySubgroup_of_isAlgClosed K _⟩,
        hF, fun h => ?_, (mem_iSup_iff K i _).2 (mul_mem (x_mem_partPoints (by simp [block]) _)
          (partPoints_mono (List.subset_cons_self _ _) hn))⟩
      have h1 : x (nodeRoot K i) (1 : K) * n = x (nodeRoot K i) 0 * 1 := by
        rw [x_zero, one_mul]; exact congrArg Subtype.val h
      exact one_ne_zero (x_mul_inj (isChain_of_isPaired hp) hn (one_mem _) h1))

/-- The simple root of a node of the orbit of a simple reflection of the fixed points. -/
noncomputable def orbitRoot (s : (TitsSystem.fixedPoints (reeFixedPointData K m)).simple) :
    Fin 48 := nodeRoot K ((reeFixedPointData K m).node s)

theorem orbitRoot_lt (s : (TitsSystem.fixedPoints (reeFixedPointData K m)).simple) :
    (orbitRoot K m s : ℕ) < 4 := nodeRoot_lt K _

theorem mem_orbit_iff {s : (TitsSystem.fixedPoints (reeFixedPointData K m)).simple} {j} :
    j ∈ (reeFixedPointData K m).orbit s ↔
    nodeRoot K j = orbitRoot K m s ∨ nodeRoot K j = rho (orbitRoot K m s) :=
  sameCycle_reePerm_iff K

theorem mem_iSup_orbit_iff (s : (TitsSystem.fixedPoints (reeFixedPointData K m)).simple)
    (g : chevalleyDatum.elementarySubgroup K) :
    g ∈ ⨆ j ∈ (reeFixedPointData K m).orbit s, chevalleyDatum.simpleRootGroup K j ↔
      (g : chevalleyDatum.points K) ∈ partPoints K (block (orbitRoot K m s)) :=
  mem_iSup_iff K ((reeFixedPointData K m).node s) g

end TauCeti.F4ShortRoot
