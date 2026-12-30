module

public import MusicConjectures.Chords.BCIDerivedRootGroups
public import MusicConjectures.Chords.BCIOrders
public import TauCeti.GroupTheory.DerivedCentralQuotient
public import TauCeti.GroupTheory.TitsSystem.NormalClosure

/-!
# The statement on a group with a Tits system from its order

Let `G` be a finite group with a Tits system and root groups, and `S` its quotient by the largest
normal subgroup in `B`. A prime `r` that divides the index of `B`, larger than the number of simple
reflections and than the orders of the simple root groups, is not the order of an automorphism of
`S` that preserves the image of `U` (`TitsSystem.RootGroups.mulAut_eq_one_of_surjective`): such an
automorphism preserves the normaliser of this image, which is the image of `B`
(`TitsSystem.RootGroups.normalizer_map_U`). So `simplePrimeOnce_of_orders` applies
(`TitsSystem.RootGroups.simplePrimeOnce_of_index`), and to the derived group of `G` modulo its
centre (`TitsSystem.RootGroups.simplePrimeOnce_derivedCentralQuotient`).
-/

@[expose] public section

/-- The index of the preimage of `K` by `f` is that of `K`, if `K` and the range of `f` generate the
group in one product. -/
theorem Subgroup.index_comap_of_forall_exists_mul_eq {G H : Type*} [Group G] [Group H] (f : H →* G)
    {K : Subgroup G} (hf : ∀ g, ∃ x, ∃ t ∈ K, f x * t = g) : (K.comap f).index = K.index := by
  refine Nat.card_congr (Equiv.ofBijective (Quotient.map' f fun a b h => ?_)
    ⟨?_, ?_⟩)
  · rw [QuotientGroup.leftRel_apply, Subgroup.mem_comap] at h
    rw [QuotientGroup.leftRel_apply]
    simpa using h
  · rintro ⟨a⟩ ⟨b⟩ h
    have h1 := QuotientGroup.leftRel_apply.1 (Quotient.exact' h)
    refine Quotient.sound' (QuotientGroup.leftRel_apply.2 ?_)
    rw [Subgroup.mem_comap]
    simpa using h1
  · rintro ⟨g⟩
    obtain ⟨x, t, ht, rfl⟩ := hf g
    exact ⟨QuotientGroup.mk x, (QuotientGroup.mk_mul_of_mem (f x) ht).symm⟩

namespace TauCeti.TitsSystem.RootGroups

open OrbitCover.Squarefree

section

variable {G : Type*} [Group G] {T : TitsSystem G} {p q : ℕ} (R : T.RootGroups p q)

include R in
/-- The normaliser of the image of `U` in a quotient by a subgroup of `B` is the image of `B`. -/
theorem normalizer_map_U {S : Type*} [Group S] {π : G →* S} (hπ : Function.Surjective π)
    (hker : π.ker ≤ T.subgroupB) (hq : 1 < q) :
    Subgroup.normalizer (R.U.map π : Set S) = T.subgroupB.map π := by
  have hB : T.subgroupB.map π ≤ Subgroup.normalizer (R.U.map π : Set S) := by
    rintro _ ⟨b, hb, rfl⟩
    have h1 : ∀ b ∈ T.subgroupB, ∀ x ∈ R.U.map π, π b * x * (π b)⁻¹ ∈ R.U.map π := by
      rintro b hb _ ⟨x, hx, rfl⟩
      exact ⟨b * x * b⁻¹, R.conj_mem_U hb hx, by simp⟩
    refine Subgroup.mem_normalizer_iff.2 fun x => ⟨h1 b hb x, fun hx => ?_⟩
    have := h1 b⁻¹ (inv_mem hb) _ hx
    simpa [mul_assoc] using this
  refine le_antisymm (fun x hx => ?_) hB
  obtain ⟨x, rfl⟩ := hπ x
  refine Subgroup.mem_map_of_mem _ ?_
  rw [← Subgroup.mem_comap] at hx
  have h := T.standardParabolic_eq_of_subgroupB_le (Subgroup.map_le_iff_le_comap.1 hB)
  rw [← h] at hx
  refine (Eq.trans (congrArg _ ?_) T.standardParabolic_empty).le hx
  refine Set.eq_empty_iff_forall_notMem.2 fun i hi => ?_
  obtain ⟨n, hn⟩ := exists_rep (T := T) (i : T.WeylGroup)
  obtain ⟨x, hx, hx1⟩ := R.exists_mem_X_ne_one hq i
  have h1 := R.simple_conj_mem_bruhatCell hn hx hx1
  have h2 : x ∈ R.U := R.part_univ ▸ R.X_le_part (Set.mem_univ i) hx
  have h3 : n * x * (n : G)⁻¹ ∈ T.subgroupB := by
    obtain ⟨y, hy, hyx⟩ := (Subgroup.mem_normalizer_iff.1 (hi (mem_bruhatCell_of_mk hn)) (π x)).1
      (Subgroup.mem_map_of_mem _ h2)
    have h4 : y⁻¹ * (n * x * (n : G)⁻¹) ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hyx, map_mul, map_mul, map_inv]
      exact inv_mul_cancel _
    exact (Subgroup.mul_mem_cancel_left _ (inv_mem (R.U_le hy))).1 (hker h4)
  have h4 := T.eq_of_mem_bruhatCell_of_mem (T.bruhatCell_one.ge h3) h1
  have h5 := T.coxeterSystem.length_simple i
  rw [T.coxeterSystem_simple, ← h4, T.coxeterSystem.length_one] at h5
  omega

end

section

variable {G : Type*} [Group G] [Finite G] {T : TitsSystem G} {p q : ℕ} [Fact p.Prime]
  (R : T.RootGroups p q)

include R in
/-- **The statement on the quotient of a group with a Tits system by the largest normal subgroup in
`B`**, from a multiple `N` of the order of the group and a divisor `s` of the index of `B`. -/
theorem simplePrimeOnce_of_index [Finite T.simple] {S : Type} [Group S] [Nontrivial S]
    {π : G →* S} (hπ : Function.Surjective π) (hker : π.ker = T.subgroupB.normalCore) (hq : 1 < q)
    (hU : ¬ p ∣ R.U.index) {s N : ℕ} (hs : s ∣ T.subgroupB.index) (hN0 : N ≠ 0)
    (hN : Nat.card G ∣ N) {P l : List ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ∣ s ∧ Nat.card T.simple < r ∧ (∀ i, Nat.card (R.X i) < r) ∧
      ¬ r ^ 2 ∣ N)
    (hl : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ N → q ∈ P ∨ q ∈ l) {n : ℕ} (hn : AlmostSquarefree n)
    (H : s ∣ Nat.card S → ∀ k ∈ (almostSquarefreeList l).filter fun k =>
      k ≠ 1 ∧ ∀ r ∈ P, r ≤ (k - 1).gcd N, k = n → SimplePrimeOnce S k) : SimplePrimeOnce S n := by
  have hkerB : π.ker ≤ T.subgroupB := hker.trans_le (Subgroup.normalCore_le _)
  have hsS : s ∣ Nat.card S := by
    rw [← Subgroup.index_map_eq _ hπ hkerB] at hs
    exact hs.trans (Subgroup.index_dvd_card _)
  let Q : Sylow p S := (IsPGroup.toSylow R.isPGroup hU).mapSurjective hπ
  have hQ : (Q : Subgroup S) = R.U.map π := rfl
  refine simplePrimeOnce_of_orders hN0 ((Subgroup.card_dvd_of_surjective hπ).trans hN) (P := P)
    (fun r hr => ?_) hl Q (fun r hr φ hφ hφQ => ?_) hn (H hsS)
  · obtain ⟨h1, h2, -, -, h3⟩ := hP r hr
    exact ⟨h1, h2.trans hsS, h3⟩
  · obtain ⟨h1, -, h2, h3, -⟩ := hP r hr
    refine R.mulAut_eq_one_of_surjective hπ hker h1 h2 h3 hφ fun x hx => ?_
    -- `φ` preserves the normaliser of the image of `U`
    replace hφQ : ∀ x ∈ R.U.map π, φ x ∈ R.U.map π := hφQ
    have : Finite S := Finite.of_surjective π hπ
    have hφU : (R.U.map π).map φ.toMonoidHom = R.U.map π := by
      refine Subgroup.eq_of_le_of_card_ge (Subgroup.map_le_iff_le_comap.2 hφQ) ?_
      exact (Subgroup.card_map_of_injective (K := R.U.map π) φ.injective).ge
    have hU : ∀ z, φ z ∈ R.U.map π ↔ z ∈ R.U.map π := fun z => by
      refine ⟨fun h => ?_, fun h => hφQ z h⟩
      rw [← hφU] at h
      obtain ⟨y, hy, hyx⟩ := h
      exact φ.injective hyx ▸ hy
    replace hx := Subgroup.mem_map_of_mem π hx
    rw [← R.normalizer_map_U hπ hkerB hq, Subgroup.mem_normalizer_iff] at hx ⊢
    intro y
    obtain ⟨z, rfl⟩ := φ.surjective y
    change φ z ∈ R.U.map π ↔ φ (π x) * φ z * (φ (π x))⁻¹ ∈ R.U.map π
    rw [← map_inv, ← map_mul, ← map_mul, hU, hU]
    exact hx z

end

/-- The centre of the derived group is its intersection with the largest normal subgroup in `B`. -/
theorem center_commutator_eq {G : Type*} [Group G] [Finite G] {T : TitsSystem G} {p q : ℕ}
    [Fact p.Prime] (R : T.RootGroups p q) (hq : 1 < q) [Nontrivial T.simple]
    (hirr : T.IsIrreducible) (hVU : R.V ≤ ⁅R.U, R.U⁆)
    (hc : ∀ s ∈ T.subgroupB ⊓ T.subgroupN, ∀ t ∈ T.subgroupB ⊓ T.subgroupN, s * t = t * s)
    (hZU : T.subgroupB.normalCore ⊓ R.U = ⊥) :
    Subgroup.center (commutator G) = T.subgroupB.normalCore.subgroupOf (commutator G) := by
  have hΓ := R.normalClosure_eq_commutator hVU hirr.exists_mul_ne hq hc
  have hperf := R.isPerfect_commutator hVU hirr.exists_mul_ne hq hc
  have : Group.IsNilpotent R.U := R.isPGroup.isNilpotent
  have : Group.IsPerfect (Subgroup.normalClosure (R.U : Set G)) := by rwa [hΓ]
  have h := T.center_normalClosure_eq_normalCore_subgroupOf hirr (U := R.U)
    (R.part_univ ▸ R.le_normalizer_part Set.univ) (fun b hb => ?_) hZU
  · rwa [hΓ] at h
  · obtain ⟨u, hu, h, hB, hN, rfl⟩ := R.exists_mul_eq hb
    exact mul_mem (Subgroup.mem_sup_left hu) (Subgroup.mem_sup_right ⟨hB, hN⟩)

/-- **The statement on the derived group modulo its centre**, from a multiple `N` of the order of
the group and a divisor `s` of the index of `B`. -/
theorem simplePrimeOnce_derivedCentralQuotient {G : Type} [Group G] [Finite G] {T : TitsSystem G}
    {p q : ℕ} [Fact p.Prime] (R : T.RootGroups p q) [Finite T.simple] [Nontrivial T.simple]
    (hq : 1 < q) (hirr : T.IsIrreducible) (hB : ¬ p ∣ R.U.relIndex T.subgroupB)
    (hVU : R.V ≤ ⁅R.U, R.U⁆)
    (hc : ∀ s ∈ T.subgroupB ⊓ T.subgroupN, ∀ t ∈ T.subgroupB ⊓ T.subgroupN, s * t = t * s)
    (hZU : T.subgroupB.normalCore ⊓ R.U = ⊥)
    {s N : ℕ} (hs : s ∣ T.subgroupB.index) (hN0 : N ≠ 0) (hN : Nat.card G ∣ N) {P l : List ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ∣ s ∧ Nat.card T.simple < r ∧ (∀ i, Nat.card (R.X i) < r) ∧
      ¬ r ^ 2 ∣ N)
    (hl : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ N → q ∈ P ∨ q ∈ l) {n : ℕ} (hn : AlmostSquarefree n)
    (H : s ∣ Nat.card (DerivedCentralQuotient G) → ∀ k ∈ (almostSquarefreeList l).filter fun k =>
      k ≠ 1 ∧ ∀ r ∈ P, r ≤ (k - 1).gcd N, k = n → SimplePrimeOnce (DerivedCentralQuotient G) k) :
    SimplePrimeOnce (DerivedCentralQuotient G) n := by
  have hΓ := R.normalClosure_eq_commutator hVU hirr.exists_mul_ne hq hc
  have hU : R.U ≤ commutator G := hΓ ▸ Subgroup.le_normalClosure
  have hf := R.exists_commutator_mul_eq hVU hirr.exists_mul_ne hq hc
  have hperf := R.isPerfect_commutator hVU hirr.exists_mul_ne hq hc
  set T' := T.comap (commutator G).subtype hf
  set σ := comapSimpleEquiv T hf
  have : Finite T'.simple := Finite.of_equiv _ σ.symm
  have hcore : T'.subgroupB.normalCore = T.subgroupB.normalCore.subgroupOf (commutator G) :=
    T.normalCore_comap_subgroupB _ hf
  have hcenter : Subgroup.center (commutator G) = T'.subgroupB.normalCore := by
    rw [hcore, R.center_commutator_eq hq hirr hVU hc hZU]
  have : Nontrivial (DerivedCentralQuotient G) := by
    obtain ⟨a⟩ := (inferInstance : Nontrivial T.simple).to_nonempty
    obtain ⟨x, hx, h1⟩ := R.exists_mem_X_ne_one hq a
    have hxU : x ∈ R.U := R.part_univ ▸ R.X_le_part (Set.mem_univ a) hx
    refine ⟨QuotientGroup.mk ⟨x, hU hxU⟩, 1, fun h => h1 ?_⟩
    rw [QuotientGroup.eq_one_iff, hcenter, hcore] at h
    exact Subgroup.mem_bot.1 (hZU.le ⟨h, hxU⟩)
  refine (R.subgroupOf hU hf).simplePrimeOnce_of_index (QuotientGroup.mk'_surjective _)
    ((QuotientGroup.ker_mk' _).trans hcenter) hq (R.not_dvd_index_subgroupOf_U hU hf hq hB)
    (s := s) ?_ hN0 ((Subgroup.card_subgroup_dvd_card _).trans hN) (P := P) (fun r hr => ?_) hl hn H
  · rwa [comap_subgroupB, Subgroup.index_comap_of_forall_exists_mul_eq _ fun g => by
      obtain ⟨x, t, ht, h⟩ := hf g
      exact ⟨x, t, ht.1, h⟩]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hP r hr
    refine ⟨h1, h2, (Nat.card_congr σ).trans_lt h3, fun i => ?_, h5⟩
    refine (Nat.card_congr (Subgroup.subgroupOfEquivOfLe ?_).toEquiv).trans_lt (h4 (σ i))
    exact (R.part_univ ▸ R.X_le_part (Set.mem_univ _)).trans hU

end TauCeti.TitsSystem.RootGroups
