module

public import MusicConjectures.Chords.BCIReeF4RootGroups
public import MusicConjectures.Chords.BCITwistedFamily

/-!
# The statement on the simple groups `²F₄(q)`, `q = 2^(2m+1) > 2`

The general argument of `notes/problems/bci-lie-type-argument.md`, on the group of the points of
`F₄` fixed by the Steinberg endomorphism (`reeEnd`). The Weyl group of its Tits system has two
simple reflections, which act on the roots of `F₄` as `s₀ s₃` and `(s₁ s₂)²`
(`weylPerm_weylHom_simple`).

* `TitsSystem.exists_length_of_two`: with two simple reflections `a`, `b` such that `ab ≠ ba` and
  `(ab)³ ≠ 1`, a double coset of `⟨a⟩` has no element of length 0 or 1.
* `simplePrimeOnce_reeEnd`: the statement on the derived group modulo its centre, for `m ≠ 0`.
* `simplePrimeOnce_lie_reeF4`: the statement on the groups `²F₄(q)` of the classification.

R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, American Mathematical
Society, 2016, §11; R. W. Carter, *Simple Groups of Lie Type*, Wiley, 1972, Chapters 13-14.
-/

@[expose] public section

open Multiplicative TauCeti

/-- With two simple reflections `a`, `b` such that `ab ≠ ba` and `(ab)³ ≠ 1`, for each of them a
double coset of the parabolic subgroup without it has no element of length 0 or 1. -/
theorem TauCeti.TitsSystem.exists_length_of_two {G : Type*} [Group G] (T : TitsSystem G)
    {a b : T.simple} (hab : ∀ i, i = a ∨ i = b) (h1 : (a : T.WeylGroup) * b ≠ b * a)
    (h2 : ((a : T.WeylGroup) * b) ^ 3 ≠ 1) (j : T.simple) :
    ∃ w, ∀ x ∈ T.coxeterSystem.parabolic {j}ᶜ, ∀ y ∈ T.coxeterSystem.parabolic {j}ᶜ,
      2 ≤ T.coxeterSystem.length (x * w * y) := by
  -- the statement for `j = a`, for both orders of the two reflections
  have key : ∀ a b : T.simple, (∀ i, i = a ∨ i = b) → (a : T.WeylGroup) * b ≠ b * a →
      ((a : T.WeylGroup) * b) ^ 3 ≠ 1 → ∃ w, ∀ x ∈ T.coxeterSystem.parabolic {a}ᶜ,
        ∀ y ∈ T.coxeterSystem.parabolic {a}ᶜ, 2 ≤ T.coxeterSystem.length (x * w * y) := by
    intro a b hab h1 h2
    have ha : (a : T.WeylGroup) * a = 1 := mul_eq_one_iff_eq_inv.2 (T.inv_simple a.2).symm
    have hb : (b : T.WeylGroup) * b = 1 := mul_eq_one_iff_eq_inv.2 (T.inv_simple b.2).symm
    have hpar : ∀ x ∈ T.coxeterSystem.parabolic {a}ᶜ, x = 1 ∨ x = b := by
      intro x hx
      rw [← TitsSystem.closure_image_eq_parabolic] at hx
      have h3 : x ∈ Subgroup.closure {(b : T.WeylGroup)} := by
        refine Subgroup.closure_mono ?_ hx
        rintro _ ⟨i, hi, rfl⟩
        rw [(hab i).resolve_left hi]
        rfl
      obtain ⟨n, rfl⟩ := Subgroup.mem_closure_singleton.1 h3
      rcases Int.even_or_odd' n with ⟨n, rfl | rfl⟩
      · exact .inl (by rw [zpow_mul, zpow_two, hb, one_zpow])
      · exact .inr (by rw [zpow_add, zpow_mul, zpow_two, hb, one_zpow, one_mul, zpow_one])
    generalize hA : (a : T.WeylGroup) = A at *
    generalize hB : (b : T.WeylGroup) = B at *
    have ha' (x : T.WeylGroup) : A * (A * x) = x := by rw [← mul_assoc, ha, one_mul]
    have hb' (x : T.WeylGroup) : B * (B * x) = x := by rw [← mul_assoc, hb, one_mul]
    have h3 : A * (B * A) ≠ B := fun h => h1 (by
      have := congrArg (A * ·) h
      simpa only [ha'] using this.symm)
    have h5 : A * (B * (A * (B * (A * B)))) ≠ 1 := fun h => h2 (by
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using h)
    refine ⟨A * B * A, fun x hx y hy => ?_⟩
    by_contra! hlt
    have h0 : x * (A * B * A) * y = 1 ∨ x * (A * B * A) * y = A ∨ x * (A * B * A) * y = B := by
      obtain h0 | h0 : T.coxeterSystem.length (x * (A * B * A) * y) = 0 ∨
        T.coxeterSystem.length (x * (A * B * A) * y) = 1 := by omega
      · exact .inl (T.coxeterSystem.length_eq_zero_iff.1 h0)
      · obtain ⟨i, hi⟩ := T.coxeterSystem.length_eq_one_iff.1 h0
        rw [TitsSystem.coxeterSystem_simple] at hi
        rcases hab i with rfl | rfl
        · exact .inr (.inl (hi.trans hA))
        · exact .inr (.inr (hi.trans hB))
    have h6 : ∃ z, (z = 1 ∨ z = A ∨ z = B) ∧ A * (B * A) = x⁻¹ * (z * y⁻¹) :=
      ⟨_, h0, by group⟩
    obtain ⟨z, hz, e⟩ := h6
    have e' : B = A * ((A * (B * A)) * A) := by simp only [mul_assoc, ha', ha, mul_one]
    have hA1 : A ≠ 1 := fun h => h1 (by rw [h, one_mul, mul_one])
    have hB1 : B ≠ 1 := fun h => h1 (by rw [h, one_mul, mul_one])
    have hAB : B ≠ A := fun h => h1 (by rw [h])
    have h7 : B ≠ A * (B * (A * (B * A))) := fun h => h5 (by
      have := congrArg (· * B) h
      simpa only [mul_assoc, hb] using this.symm)
    have hbi : B⁻¹ = B := inv_eq_of_mul_eq_one_left hb
    rw [e] at e'
    rcases hpar x hx with rfl | rfl <;> rcases hpar y hy with rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;>
      simp only [hbi, inv_one, one_mul, mul_one, mul_assoc, ha, hb, ha', right_eq_mul,
        left_eq_mul] at e' <;>
      first
        | exact hA1 e' | exact hB1 e' | exact hAB e' | exact h3 e'.symm | exact h7 e'
  rcases hab j with h | h <;> rw [h]
  · exact key _ _ hab h1 h2
  · refine key _ _ (fun i => (hab i).symm) h1.symm fun h => h2 ?_
    have := congrArg (·⁻¹) h
    simpa only [← inv_pow, mul_inv_rev, T.inv_simple a.2, T.inv_simple b.2, inv_one] using this

namespace TauCeti.F4ShortRoot

open DynkinType TitsSystem.FixedPointData

/-! ### The Weyl group -/

/-- The product of the reflections of a list of simple roots, on the 48 roots. -/
def evalWord (l : List (Fin 48)) (γ : Fin 48) : Fin 48 := l.foldr f4ReflectionIndex γ

/-- Words for the elements of the group generated by the reflections of the roots `r`, `rho r`. -/
def orbitWords (r : Fin 48) : List (List (Fin 48)) :=
  if r = 0 ∨ r = 3 then [[], [0], [3], [0, 3]]
  else [[], [1], [2], [1, 2], [2, 1], [1, 2, 1], [2, 1, 2], [1, 2, 1, 2]]

/-- The word of the longest element of this group. -/
def longWord (r : Fin 48) : List (Fin 48) := if r = 0 ∨ r = 3 then [0, 3] else [1, 2, 1, 2]

variable (K : Type) [Field K] [Algebra (ZMod 2) K] [IsAlgClosed K] [CharP K 2] (m : ℕ)

omit [Algebra (ZMod 2) K] [IsAlgClosed K] [CharP K 2] in
theorem weylPerm_injective : Function.Injective (weylPerm K) :=
  ((F4.simplyConnectedRootDatum valid_F4).weylGroupToPerm_injective_of_corootSpan_eq_top
    (F4.span_coroot_simplyConnectedRootDatum valid_F4)).comp
      (chevalleyDatum.elementaryTitsWeylGroupMulEquiv K).injective

omit [Algebra (ZMod 2) K] [IsAlgClosed K] [CharP K 2] in
theorem exists_weylPerm_eq_evalWord {i : (titsF4 K).simple} {w : (titsF4 K).WeylGroup}
    (hw : w ∈ (titsF4 K).coxeterSystem.parabolic {j | (reePerm K).SameCycle i j}) :
    ∃ l ∈ orbitWords (nodeRoot K i), ∀ γ, weylPerm K w γ = evalWord l γ := by
  have hd : ∀ r : Fin 48, (r : ℕ) < 4 → ∀ l ∈ orbitWords r,
      (∃ l' ∈ orbitWords r, ∀ γ, f4ReflectionIndex r (evalWord l γ) = evalWord l' γ) ∧
        ∃ l' ∈ orbitWords r, ∀ γ, f4ReflectionIndex (rho r) (evalWord l γ) = evalWord l' γ := by
    decide +kernel
  have hstep : ∀ j, (reePerm K).SameCycle i j → ∀ w : (titsF4 K).WeylGroup,
      (∃ l ∈ orbitWords (nodeRoot K i), ∀ γ, weylPerm K w γ = evalWord l γ) →
        ∃ l ∈ orbitWords (nodeRoot K i), ∀ γ, weylPerm K (j * w) γ = evalWord l γ := by
    rintro j hj w ⟨l, hl, h⟩
    have e : ∀ γ, weylPerm K (j * w) γ = f4ReflectionIndex (nodeRoot K j) (evalWord l γ) :=
      fun γ => by rw [map_mul, Equiv.Perm.mul_apply, weylPerm_simple, h]
    rcases (sameCycle_reePerm_iff K).1 hj with h1 | h1 <;> rw [h1] at e
    · obtain ⟨l', hl', h'⟩ := (hd _ (nodeRoot_lt K i) l hl).1
      exact ⟨l', hl', fun γ => (e γ).trans (h' γ)⟩
    · obtain ⟨l', hl', h'⟩ := (hd _ (nodeRoot_lt K i) l hl).2
      exact ⟨l', hl', fun γ => (e γ).trans (h' γ)⟩
  rw [← TitsSystem.closure_image_eq_parabolic] at hw
  induction hw using Subgroup.closure_induction_left with
  | one =>
    refine ⟨[], ?_, fun γ => by rw [map_one]; rfl⟩
    exact (by decide +kernel : ∀ r : Fin 48, (r : ℕ) < 4 → [] ∈ orbitWords r) _ (nodeRoot_lt K i)
  | mul_left x hx y _ ih =>
    obtain ⟨j, hj, rfl⟩ := hx
    exact hstep j hj _ ih
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [TitsSystem.inv_simple _ j.2]
    exact hstep j hj _ ih

/-- The Tits system of the fixed points of the Steinberg endomorphism. -/
noncomputable abbrev titsReeF4 :
    TitsSystem (fixedSubgroup (ChevalleyDatum.elementaryEnd (reeEnd K m))) :=
  TitsSystem.fixedPoints (reeFixedPointData K m)

/-- The action of the Weyl group of the fixed points on the 48 roots. -/
noncomputable def reeWeylPerm : (titsReeF4 K m).WeylGroup →* Equiv.Perm (Fin 48) :=
  (weylPerm K).comp (reeFixedPointData K m).weylHom

theorem reeWeylPerm_injective : Function.Injective (reeWeylPerm K m) :=
  (weylPerm_injective K).comp (reeFixedPointData K m).weylHom_injective

/-- The simple reflections of the fixed points act as `s₀ s₃` and `(s₁ s₂)²`. -/
theorem reeWeylPerm_simple (s : (titsReeF4 K m).simple) (γ : Fin 48) :
    reeWeylPerm K m s γ = evalWord (longWord (orbitRoot K m s)) γ := by
  obtain ⟨l, hl, h⟩ := exists_weylPerm_eq_evalWord K ((reeFixedPointData K m).weylHom_mem s)
  have hd : ∀ r : Fin 48, (r : ℕ) < 4 → ∀ l ∈ orbitWords r,
      (∀ γ, evalWord l (rho γ) = rho (evalWord l γ)) → l = [] ∨ l = longWord r := by
    decide +kernel
  rcases hd _ (orbitRoot_lt K m s) l hl (fun γ => by
    rw [← h, ← h]; exact weylPerm_weylHom_rho K m s γ) with rfl | rfl
  · refine absurd (reeWeylPerm_injective K m ?_) ((titsReeF4 K m).simple_ne_one s.2)
    ext1 γ
    rw [map_one]
    exact h γ
  · exact h γ

/-- The two simple reflections, with the roots of their groups and their action on the 48 roots. -/
theorem exists_simple_reeF4_eq : ∃ a b : (titsReeF4 K m).simple, (∀ s, s = a ∨ s = b) ∧
    (∀ k, k ∈ block (orbitRoot K m a) ↔ k ∈ block 0) ∧
    (∀ k, k ∈ block (orbitRoot K m b) ↔ k ∈ block 1) ∧
    (∀ γ, reeWeylPerm K m a γ = evalWord [0, 3] γ) ∧
      ∀ γ, reeWeylPerm K m b γ = evalWord [1, 2, 1, 2] γ := by
  obtain ⟨a, ha⟩ := exists_orbitRoot (K := K) (m := m) 0 (by decide)
  obtain ⟨b, hb⟩ := exists_orbitRoot (K := K) (m := m) 1 (by decide)
  have hd : ∀ r : Fin 48, (r : ℕ) < 4 → (0 ∈ block r → longWord r = [0, 3]) ∧
      (1 ∈ block r → longWord r = [1, 2, 1, 2]) ∧ (0 ∈ block r ∨ 1 ∈ block r) := by
    decide +kernel
  refine ⟨a, b, fun s => ?_, ha, hb, fun γ => ?_, fun γ => ?_⟩
  · have key (s s' : (titsReeF4 K m).simple) (k : Fin 48) (h : k ∈ block (orbitRoot K m s))
        (h' : k ∈ block (orbitRoot K m s')) : s = s' :=
      (reeFixedPointData K m).eq_of_mem_orbit (s := s)
        (i := (reeFixedPointData K m).node s')
        ((mem_orbit_iff K m).2 (mem_block_iff _ _ k (orbitRoot_lt K m s) (orbitRoot_lt K m s')
          h h'))
        ((reeFixedPointData K m).node_mem_orbit s')
    exact (hd _ (orbitRoot_lt K m s)).2.2.imp (fun h => key s a 0 h ((ha 0).2 (by decide)))
      fun h => key s b 1 h ((hb 1).2 (by decide))
  · rw [reeWeylPerm_simple, (hd _ (orbitRoot_lt K m a)).1 ((ha 0).2 (by decide))]
  · rw [reeWeylPerm_simple, (hd _ (orbitRoot_lt K m b)).2.1 ((hb 1).2 (by decide))]

/-- The two simple reflections do not commute, and the cube of their product is not 1. -/
theorem exists_simple_reeF4 : ∃ a b : (titsReeF4 K m).simple, (∀ s, s = a ∨ s = b) ∧
    (a : (titsReeF4 K m).WeylGroup) * b ≠ b * a ∧
      ((a : (titsReeF4 K m).WeylGroup) * b) ^ 3 ≠ 1 := by
  obtain ⟨a, b, hab, -, -, ha', hb'⟩ := exists_simple_reeF4_eq K m
  refine ⟨a, b, hab, fun h => ?_, fun h => ?_⟩
  · have h1 := fun γ => congrArg (fun w => reeWeylPerm K m w γ) h
    simp only [map_mul, Equiv.Perm.mul_apply, ha', hb'] at h1
    exact absurd h1 (by decide +kernel)
  · have h1 := fun γ => congrArg (fun w => reeWeylPerm K m w γ) h
    simp only [map_mul, map_one, pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply,
      Equiv.Perm.one_apply, ha', hb'] at h1
    exact absurd h1 (by decide +kernel)

/-! ### The conditions on the Borel subgroup -/

/-- The fixed points, in the points of the group. -/
noncomputable abbrev reeVal :
    fixedSubgroup (ChevalleyDatum.elementaryEnd (reeEnd K m)) →* chevalleyDatum.points K :=
  (chevalleyDatum.elementarySubgroup K).subtype.comp (Subgroup.subtype _)

omit [CharP K 2] in
theorem reeVal_injective : Function.Injective (reeVal K m) := fun _ _ h =>
  Subtype.ext (Subtype.ext h)

theorem frobenius_reeVal (g) : reeVal K m g ∈
    fixedSubgroup (chevalleyDatum.frobenius 2 (2 * m + 1) K) := by
  have hF : reeEnd K m (reeVal K m g) = reeVal K m g := congrArg Subtype.val g.2
  exact (reeEnd_reeEnd _).symm.trans ((congrArg _ hF).trans hF)

theorem finite_fixedSubgroup_reeEnd :
    Finite (fixedSubgroup (ChevalleyDatum.elementaryEnd (reeEnd K m))) := by
  have := chevalleyDatum.finite_fixedSubgroup_frobenius_of_isDomain 2 (2 * m + 1) K
    (by norm_num) (by omega)
  exact Finite.of_injective (fun g => (⟨_, frobenius_reeVal K m g⟩ :
    fixedSubgroup (chevalleyDatum.frobenius 2 (2 * m + 1) K)))
      fun g h e => reeVal_injective K m (Subtype.mk.inj e)

theorem map_reeRootGroups_U : (reeRootGroups K m).U.map (reeVal K m) = fixedPart K m reeU := by
  ext g
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨(mem_rootGroupsF4_U_iff K _).1 (((foldedRootGroups K m).mem_U_iff g).1 hg),
      congrArg Subtype.val g.2⟩
  · rintro ⟨hg, hF⟩
    refine ⟨⟨⟨g, chevalleyDatum.mem_elementarySubgroup_of_isAlgClosed K g⟩, Subtype.ext hF⟩, ?_,
      rfl⟩
    exact ((foldedRootGroups K m).mem_U_iff _).2 ((mem_rootGroupsF4_U_iff K _).2 hg)

theorem map_reeRootGroups_V : (reeRootGroups K m).V.map (reeVal K m) = fixedPart K m reeV := by
  ext g
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨hg, congrArg Subtype.val g.2⟩
  · rintro ⟨hg, hF⟩
    exact ⟨⟨⟨g, chevalleyDatum.mem_elementarySubgroup_of_isAlgClosed K g⟩, Subtype.ext hF⟩, hg, rfl⟩

/-- The subgroups of index 1, 2 or 4 contain `V`, if `q ≥ 8`. -/
theorem reeRootGroups_V_le_of_relIndex (hq : 8 ≤ reeOrder m)
    {L : Subgroup (fixedSubgroup (ChevalleyDatum.elementaryEnd (reeEnd K m)))} {i : ℕ}
    (hi : i ≤ 2) (h : L.relIndex (reeRootGroups K m).U = 2 ^ i) : (reeRootGroups K m).V ≤ L := by
  obtain ⟨hfin, hp⟩ := finite_isPGroup_fixedPart K m
  rw [← Subgroup.map_le_map_iff_of_injective (reeVal_injective K m), map_reeRootGroups_V]
  refine fixedPart_le_of_index hq hp hi ?_
  rw [← map_reeRootGroups_U, Subgroup.relIndex_map_map_of_injective _ _ (reeVal_injective K m), h]

/-- `V` is in the group of the commutators of `U`, if `q ≥ 8`. -/
theorem reeRootGroups_V_le_commutator (hq : 8 ≤ reeOrder m) :
    (reeRootGroups K m).V ≤ ⁅(reeRootGroups K m).U, (reeRootGroups K m).U⁆ := by
  rw [← Subgroup.map_le_map_iff_of_injective (reeVal_injective K m), map_reeRootGroups_V,
    Subgroup.map_commutator, map_reeRootGroups_U]
  exact fixedPart_reeV_le_of hq (fun _ hg _ hh => Subgroup.commutator_mem_commutator hg hh)
    inf_le_right ((Subgroup.commutator_le_self _).trans inf_le_right) (fixedPart_mono (by decide))
    (fixedPart_mono (by decide)) (isChain_of_isPaired (by decide +kernel))
    (isChain_of_isPaired (by decide +kernel))
    (fun c d hc hd => add_mem_coords (fun _ hg _ _ h _ => absurd hg h) (by decide +kernel)
      (by decide) hc hd)
    (fun c d hc hd => add_mem_coords (fun _ hg _ _ h _ => absurd hg h) (by decide +kernel)
      (by decide) hc hd)

/-- The elements of `B ∩ N` of the fixed points are in the torus. -/
theorem exists_torusPoints_eq_reeVal {g}
    (hg : g ∈ (titsReeF4 K m).subgroupB ⊓ (titsReeF4 K m).subgroupN) :
    ∃ s, chevalleyDatum.torusPoints K s = reeVal K m g :=
  chevalleyDatum.exists_torusPoints_eq K (x := g) ⟨hg.1, hg.2⟩

theorem mul_comm_of_mem_reeF4 {g h}
    (hg : g ∈ (titsReeF4 K m).subgroupB ⊓ (titsReeF4 K m).subgroupN)
    (hh : h ∈ (titsReeF4 K m).subgroupB ⊓ (titsReeF4 K m).subgroupN) : g * h = h * g := by
  obtain ⟨a, ha⟩ := exists_torusPoints_eq_reeVal K m hg
  obtain ⟨b, hb⟩ := exists_torusPoints_eq_reeVal K m hh
  apply reeVal_injective K m
  rw [map_mul, map_mul, ← ha, ← hb, ← map_mul, ← map_mul, mul_comm]

/-- The index of `U` in `B` is odd. -/
theorem not_dvd_relIndex_reeRootGroups_U :
    ¬ 2 ∣ (reeRootGroups K m).U.relIndex (titsReeF4 K m).subgroupB := by
  have := finite_fixedSubgroup_reeEnd K m
  refine (reeRootGroups K m).not_dvd_relIndex_U
    (Nat.prime_two.not_dvd_pow_sub_one (show 2 * m + 1 ≠ 0 by omega)) fun g hg => ?_
  obtain ⟨s, hs⟩ := exists_torusPoints_eq_reeVal K m hg
  have h1 := frobenius_reeVal K m g
  rw [← hs, chevalleyDatum.torusPoints_mem_fixedSubgroup_frobenius_iff] at h1
  apply reeVal_injective K m
  have h2 : s ^ (2 ^ (2 * m + 1) - 1) = 1 := by
    refine mul_right_cancel (b := s) ?_
    rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, h1, one_mul]
  rw [map_pow, ← hs, ← map_pow, h2, map_one, map_one]

/-! ### The statement -/

open OrbitCover.Squarefree

/-- **The statement on the simple group of the fixed points** of the Steinberg endomorphism of
`F₄`, `q = 2^(2m+1) > 2`. -/
theorem simplePrimeOnce_reeEnd (hm : m ≠ 0) {n : ℕ} (hn : AlmostSquarefree n) :
    SimplePrimeOnce (FixedPointCandidate (reeEnd K m)) n := by
  have hq : 8 ≤ reeOrder m := by
    simpa using Nat.pow_le_pow_right two_pos (show 3 ≤ 2 * m + 1 by omega)
  have hq1 : 1 < reeOrder m := by omega
  have := finite_fixedSubgroup_reeEnd K m
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, b, hab, h1, h3⟩ := exists_simple_reeF4 K m
  have hnt : Nontrivial (titsReeF4 K m).simple := ⟨a, b, fun e => h1 (e ▸ rfl)⟩
  have hirr : (titsReeF4 K m).IsIrreducible := (reeFixedPointData K m).isIrreducible_fixedPoints
    (chevalleyDatum.isIrreducible_elementaryTitsSystem K)
  let R := reeRootGroups K m
  have hVU : R.V ≤ ⁅R.U, R.U⁆ := reeRootGroups_V_le_commutator K m hq
  have hc : ∀ s ∈ (titsReeF4 K m).subgroupB ⊓ (titsReeF4 K m).subgroupN,
      ∀ t ∈ (titsReeF4 K m).subgroupB ⊓ (titsReeF4 K m).subgroupN, s * t = t * s :=
    fun _ hx _ hy => mul_comm_of_mem_reeF4 K m hx hy
  -- the derived group is perfect and not trivial
  have hperf := R.isPerfect_commutator hVU hirr.exists_mul_ne hq1 hc
  have hnt' : Nontrivial (commutator (fixedSubgroup (ChevalleyDatum.elementaryEnd
      (reeEnd K m)))) := by
    obtain ⟨x, hx, h1⟩ := R.exists_mem_X_ne_one hq1 a
    have hxU : x ∈ R.U := R.part_univ ▸ R.X_le_part (Set.mem_univ a) hx
    have := R.normalClosure_eq_commutator hVU hirr.exists_mul_ne hq1 hc
    exact ⟨⟨x, this ▸ Subgroup.subset_normalClosure hxU⟩, 1, fun h => h1 (congrArg Subtype.val h)⟩
  have h : SimplePrimeOnce
      (FixedPointCandidate (ChevalleyDatum.elementaryEnd (reeEnd K m))) n := by
    refine simplePrimeOnce_of_forall_equalOrbits (QuotientGroup.mk' _)
      (QuotientGroup.mk'_surjective _) fun hX hor => ?_
    exact R.exists_stabilizer_commutator_eq_top hq1 hirr (.inr ⟨a, b, h1, h3⟩)
      ((titsReeF4 K m).exists_length_of_two hab h1 h3) (not_dvd_relIndex_reeRootGroups_U K m)
      hVU hc (e := 2) (by omega)
      (fun L i hi hL => reeRootGroups_V_le_of_relIndex K m hq hi hL) (hX.symm ▸ hn.1) hor
  let ψ : chevalleyDatum.elementarySubgroup K ≃* chevalleyDatum.points K :=
    (MulEquiv.subgroupCongr (eq_top_iff.2 fun g _ =>
      chevalleyDatum.mem_elementarySubgroup_of_isAlgClosed K g)).trans Subgroup.topEquiv
  exact SimplePrimeOnce.congr h (FixedPointCandidate.congr ψ (MonoidHom.ext fun _ => rfl))

/-- An isomorphism that intertwines two endomorphisms intertwines their powers. -/
theorem _root_.MulEquiv.apply_pow_end {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {f : Monoid.End G} {f' : Monoid.End H} (h : ∀ g, e (f g) = f' (e g)) (k : ℕ) (g : G) :
    e ((f ^ k) g) = (f' ^ k) (e g) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (ih _).trans (congrArg _ (h g))

end TauCeti.F4ShortRoot

namespace OrbitCover.Squarefree

open TauCeti F4ShortRoot

theorem ReeF4LieIndex.simplePrimeOnce (d : ReeF4LieIndex) {m : ℕ} (hm : m ≠ 0)
    (hd : d.val.fieldExponent = 2 * m + 1) {n : ℕ} (hn : AlmostSquarefree n) :
    SimplePrimeOnce d.Group n := by
  refine (simplePrimeOnce_reeEnd d.val.Closure m hm hn).congr
    (FixedPointCandidate.congr (F' := d.steinberg) (primeFieldEquiv d.val.Closure)
      (MonoidHom.ext fun g => ((primeFieldEquiv d.val.Closure).apply_pow_end
        (primeFieldEquiv_specialIsogenyEnd d.val.Closure) (2 * m + 1) g).trans ?_))
  rw [ReeF4LieIndex.steinberg_def, ReeF4LieIndex.halfFrobenius_def, hd]
  rfl

/-- **The statement on the Ree groups `²F₄(q)` of the classification**, `q > 2`. -/
theorem simplePrimeOnce_lie_reeF4 {n : ℕ} (hn : AlmostSquarefree n) {m : ℕ}
    (hv : (LieTypeIndex.reeF4 m).Valid) : SimplePrimeOnce (ValidLieTypeIndex.Group ⟨_, hv⟩) n := by
  have hm : 1 ≤ m := (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  unfold ValidLieTypeIndex.Group
  rw [ValidLieTypeIndex.steinberg_reeF4]
  have h := ReeF4LieIndex.simplePrimeOnce ⟨⟨_, hv⟩, by simp⟩ (m := m) (by omega)
    (LieTypeIndex.fieldExponent_reeF4 m) hn
  exact h

end OrbitCover.Squarefree
