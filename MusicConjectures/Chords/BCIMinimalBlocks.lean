module

public import MusicConjectures.Chords.BCIBlockDegree
public import MusicConjectures.Chords.BCIMinimal
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-!
# Minimal groups: the alternating blocks

`G` is a minimal group (`IsMinimal`, `BCIMinimal.lean`) that keeps the partition in the orbits of
`c ^ M`, `M k = N`. The group that `G` induces on the block of a point `y` is `blockGroup G (c ^ M)
y`.

* `isPreprimitive_blockGroup`: it is primitive, if `k` is the least size of the parts, not all
  single points, of a partition that `G` keeps.
* `exists_conj_eq_of_forall_isConj`: let a group `E` map onto each of finitely many simple groups,
  so that only `1` goes to `1` in all of them. Two elements of `E` with conjugate images in each are
  conjugate in `E`.
* `IsMinimal.le_orbKeep_of_alternatingGroup_le`: if the group of each block contains all the even
  permutations of the block, `5 ≤ k`, and `r < k` is an odd prime divisor of `k`, then `G` keeps a
  partition in blocks of `r` points.

The third is the last case of the proof of Theorem 1.8, pp. 600–602, of M. Muzychuk, *On the
isomorphism problem for cyclic combinatorial objects*, Discrete Math. 197/198 (1999), 589–606. There
it goes through the minimal normal subgroups of the kernel; the second statement replaces them.
-/

@[expose] public section

/-- Let a group `E` map onto finitely many simple groups `A i`, so that only `1` goes to `1` in all
of them. Two elements of `E` whose images are conjugate in each `A i` are conjugate in `E`. -/
theorem exists_conj_eq_of_forall_isConj {ι E : Type*} [Finite ι] [Group E] {A : ι → Type*}
    [∀ i, Group (A i)] [∀ i, IsSimpleGroup (A i)] (φ : ∀ i, E →* A i)
    (hφ : ∀ i, Function.Surjective (φ i)) (h1 : ∀ x, (∀ i, φ i x = 1) → x = 1) {a b : E}
    (hab : ∀ i, IsConj (φ i b) (φ i a)) : IsConj b a := by
  classical
  have := Fintype.ofFinite ι
  -- a conjugation that is right in the factors of `J`
  have main : ∀ J : Finset ι, ∃ g : E, ∀ i ∈ J, φ i (g * b * g⁻¹) = φ i a := by
    intro J
    induction J using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert D J _ ih =>
      obtain ⟨g, hg⟩ := ih
      let N : Subgroup E := ⨅ i ∈ J, (φ i).ker
      have hN : ∀ x, x ∈ N ↔ ∀ i ∈ J, φ i x = 1 := fun x => by
        simp [N, Subgroup.mem_iInf, MonoidHom.mem_ker]
      have hNn : N.Normal := ⟨fun x hx y => (hN _).2 fun i hi => by simp [(hN x).1 hx i hi]⟩
      rcases (hNn.map _ (hφ D)).eq_bot_or_eq_top with h | h
      · refine ⟨g, fun i hi => ?_⟩
        rcases Finset.mem_insert.1 hi with rfl | hi
        · have h2 : φ i (g * b * g⁻¹ * a⁻¹) ∈ N.map (φ i) :=
            Subgroup.mem_map_of_mem _ ((hN _).2 fun j hj => by
              rw [map_mul, hg j hj, map_inv, mul_inv_cancel])
          rwa [h, Subgroup.mem_bot, map_mul, map_inv, mul_inv_eq_one] at h2
        · exact hg i hi
      · have h2 : IsConj (φ D (g * b * g⁻¹)) (φ D a) := by
          refine IsConj.trans (IsConj.symm ?_) (hab D)
          exact isConj_iff.2 ⟨φ D g, by simp⟩
        obtain ⟨u, hu⟩ := isConj_iff.1 h2
        obtain ⟨x, hx, rfl⟩ := (h ▸ Subgroup.mem_top u : u ∈ N.map (φ D))
        refine ⟨x * g, fun i hi => ?_⟩
        have e : x * g * b * (x * g)⁻¹ = x * (g * b * g⁻¹) * x⁻¹ := by group
        rw [e, map_mul, map_mul, map_inv]
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hu
        · rw [(hN x).1 hx i hi, hg i hi, one_mul, inv_one, mul_one]
  obtain ⟨g, hg⟩ := main Finset.univ
  refine isConj_iff.2 ⟨g, mul_inv_eq_one.1 (h1 _ fun i => ?_)⟩
  rw [map_mul, hg i (Finset.mem_univ i), map_inv, mul_inv_cancel]

/-- Two permutations of odd prime order `r` that fix no point, on more than `r` points, are
conjugate by an even permutation. -/
theorem Equiv.Perm.isConj_alternatingGroup_of_pow_prime_eq_one {α : Type*} [Fintype α]
    [DecidableEq α] {r : ℕ} (hr : r.Prime) (hα : r < Nat.card α) {a b : alternatingGroup α}
    (ha : a ^ r = 1) (hb : b ^ r = 1) (ha' : ∀ x, a.1 x ≠ x) (hb' : ∀ x, b.1 x ≠ x) :
    IsConj b a := by
  have : Fact r.Prime := ⟨hr⟩
  have key : ∀ d : Equiv.Perm α, d ^ r = 1 → (∀ x, d x ≠ x) →
      d.cycleType = Multiset.replicate (Nat.card α / r) r := fun d hd hd' => by
    have h1 := Equiv.Perm.cycleType_of_pow_prime_eq_one hd
    have h2 := d.sum_cycleType
    have h3 : d.supportFinset = Finset.univ := by ext x; simp [hd' x]
    rw [h1, Multiset.sum_replicate, h3, Finset.card_univ, ← Nat.card_eq_fintype_card,
      smul_eq_mul] at h2
    rwa [← h2, Nat.mul_div_cancel _ hr.pos]
  have hka := key a.1 (congrArg Subtype.val ha) ha'
  obtain ⟨u, hu⟩ := isConj_iff.1 (Equiv.Perm.isConj_iff_cycleType_eq.2
    ((key b.1 (congrArg Subtype.val hb) hb').trans hka.symm))
  -- an odd permutation that commutes with `a`
  obtain ⟨t, ht, hta⟩ : ∃ t ∉ alternatingGroup α, t * a.1 = a.1 * t := by
    have h1 : ¬ Subgroup.centralizer {a.1} ≤ alternatingGroup α := fun h => by
      have h2 := Equiv.Perm.count_le_one_of_centralizer_le_alternating h r
      rw [hka, Multiset.count_replicate_self] at h2
      have h3 := congrArg Multiset.sum hka
      rw [Equiv.Perm.sum_cycleType, Multiset.sum_replicate, smul_eq_mul,
        show a.1.supportFinset = Finset.univ by ext x; simp [ha' x], Finset.card_univ,
        ← Nat.card_eq_fintype_card] at h3
      nlinarith [hr.pos]
    obtain ⟨t, ht, h2⟩ := not_le_iff_exists_mem_notMem.1 h1
    exact ⟨t, h2, Subgroup.mem_centralizer_singleton_iff.1 ht⟩
  by_cases hu' : u ∈ alternatingGroup α
  · exact isConj_iff.2 ⟨⟨u, hu'⟩, Subtype.ext hu⟩
  · refine isConj_iff.2 ⟨⟨t * u, ?_⟩, Subtype.ext ?_⟩
    · rw [Equiv.Perm.mem_alternatingGroup] at ht hu' ⊢
      rw [map_mul, (Int.units_eq_one_or _).resolve_left ht,
        (Int.units_eq_one_or _).resolve_left hu']
      decide
    · change t * u * b.1 * (t * u)⁻¹ = a.1
      rw [show t * u * b.1 * (t * u)⁻¹ = t * (u * b.1 * u⁻¹) * t⁻¹ by group, hu, hta,
        mul_inv_cancel_right]

namespace OrbitCover.Squarefree

open Equiv.Perm

variable {X : Type*} {N M : ℕ} {G : Subgroup (Equiv.Perm X)} {a c e : Equiv.Perm X}

/-- The elements of `G` that keep the orbit of `y` under `a`. -/
def blockStab (G : Subgroup (Equiv.Perm X)) (a : Equiv.Perm X) (y : X) :
    Subgroup (Equiv.Perm X) where
  carrier := {g | g ∈ G ∧ ∀ x, a.SameCycle y (g x) ↔ a.SameCycle y x}
  one_mem' := ⟨one_mem _, fun _ => Iff.rfl⟩
  mul_mem' := fun hf hg => ⟨mul_mem hf.1 hg.1, fun x => (hf.2 _).trans (hg.2 x)⟩
  inv_mem' := fun {g} hg => ⟨inv_mem hg.1, fun x => by simpa using (hg.2 (g⁻¹ x)).symm⟩

/-- The group that `G` induces on the orbit of `y` under `a`. -/
def blockGroup (G : Subgroup (Equiv.Perm X)) (a : Equiv.Perm X) (y : X) :
    Subgroup (Equiv.Perm {x // a.SameCycle y x}) :=
  (restrictHom (blockStab G a y) fun _ hg => hg.2).range

theorem range_partHom_le (y : X) : (partHom G a y).range ≤ blockGroup G a y := by
  rintro _ ⟨g, rfl⟩
  exact ⟨⟨g.1, g.2.1, partKer_keep g.2 y⟩, rfl⟩

/-- The kernel induces a normal subgroup of the group of a block. -/
theorem normal_range_partHom (hG : G ≤ orbKeep a) (y : X) :
    ((partHom G a y).range.subgroupOf (blockGroup G a y)).Normal := by
  refine ⟨?_⟩
  rintro ⟨_, t, rfl⟩ ⟨k, hk⟩ ⟨_, g, rfl⟩
  refine ⟨⟨_, conj_mem_partKer g.2.1 (hG g.2.1) k.2⟩, ?_⟩
  have hk' : partHom G a y k = restrictHom (blockStab G a y) (fun _ hg => hg.2) t := hk
  change _ = restrictHom (blockStab G a y) _ g * restrictHom (blockStab G a y) _ t *
    (restrictHom (blockStab G a y) _ g)⁻¹
  rw [← hk', ← map_inv]
  rfl

/-- **The group of a block of least size is primitive.** -/
theorem isPreprimitive_blockGroup [Finite X] (h : IsFullCycle N c) (hc : c ∈ G) {k : ℕ}
    (hMk : M * k = N) (hN : N ≠ 0) (hGM : G ≤ orbKeep (c ^ M))
    (hmin : ∀ M' k', M' * k' = N → 1 < k' → k' < k → ¬ G ≤ orbKeep (c ^ M')) (y : X) :
    MulAction.IsPreprimitive (blockGroup G (c ^ M) y) {x // (c ^ M).SameCycle y x} := by
  set a := c ^ M with ha
  have htr : MulAction.IsPretransitive (blockGroup G a y) {x // a.SameCycle y x} := ⟨fun u v => by
    obtain ⟨i, hi⟩ := u.2.symm.trans v.2
    exact ⟨⟨_, ⟨a ^ i, zpow_mem (pow_mem hc M) i, fun x => by simp⟩, rfl⟩, Subtype.ext hi⟩⟩
  by_contra hP
  obtain ⟨E, hE, ⟨u, v, huv, huvE⟩, u', v', huvE'⟩ := exists_setoid_of_not_isPreprimitive hP
  -- the partition of all the points
  let F : Setoid X :=
    { r := fun u v => a.SameCycle u v ∧ ∀ g ∈ G, ∀ (hu : a.SameCycle y (g u))
        (hv : a.SameCycle y (g v)), E ⟨g u, hu⟩ ⟨g v, hv⟩
      iseqv := ⟨fun u => ⟨SameCycle.refl _ _, fun _ _ _ _ => E.refl _⟩,
        fun h => ⟨h.1.symm, fun g hg hu hv => E.symm (h.2 g hg hv hu)⟩,
        fun h h' => ⟨h.1.trans h'.1, fun g hg hu hv =>
          have hw := hu.trans ((hGM hg _ _).1 h.1)
          E.trans (h.2 g hg hu hw) (h'.2 g hg hw hv)⟩⟩ }
  have hF : ∀ g ∈ G, ∀ x z, F x z ↔ F (g x) (g z) := fun g hg x z =>
    ⟨fun h => ⟨(hGM hg _ _).1 h.1, fun t ht => h.2 (t * g) (mul_mem ht hg)⟩,
      fun h => ⟨(hGM hg _ _).2 h.1, fun t ht => by
        simpa using h.2 (t * g⁻¹) (mul_mem ht (inv_mem hg))⟩⟩
  have hFE : ∀ s t : {x // a.SameCycle y x}, F s.1 t.1 ↔ E s t := fun s t => by
    refine ⟨fun h => h.2 1 (one_mem _) s.2 t.2, fun h => ⟨s.2.symm.trans t.2, fun g hg hu hv => ?_⟩⟩
    have hgs : g ∈ blockStab G a y := ⟨hg, fun x =>
      ⟨fun hx => s.2.trans ((hGM hg _ _).2 (hu.symm.trans hx)),
        fun hx => hu.trans ((hGM hg _ _).1 (s.2.symm.trans hx))⟩⟩
    exact (hE _ ⟨⟨g, hgs⟩, rfl⟩ s t).1 h
  have : Nonempty X := ⟨y⟩
  obtain ⟨M', ⟨k', hk'⟩, hs⟩ := h.exists_dvd F (hF c hc)
  have hM : M ∣ N := ⟨k, hMk.symm⟩
  -- `M` is a proper divisor of `M'`
  have hMM' : M ∣ M' := by
    have h1 := (sameCycle_pow_zpow_apply h.free hM y M').1 ((hs _ _).2 ⟨1, by simp⟩).1
    exact Int.natCast_dvd_natCast.1 h1
  have hne : M ≠ M' := by
    rintro rfl
    exact huvE' ((hFE _ _).1 ((hs _ _).2 (u'.2.symm.trans v'.2)))
  have hM0 : M' ≠ 0 := by rintro rfl; simp at hk'; exact hN hk'
  have hlt : M < M' := lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) hMM') hne
  have hk0 : k' ≠ 0 := by rintro rfl; simp at hk'; exact hN hk'
  refine hmin M' k' hk'.symm (by_contra fun h1 => ?_) ?_ fun g hg x z => ?_
  · obtain rfl : k' = 1 := by omega
    have h2 := (hs _ _).1 ((hFE _ _).2 huvE)
    rw [show M' = N by omega, h.pow_eq_one, sameCycle_one] at h2
    exact huv (Subtype.ext h2)
  · by_contra! h1
    have h2 : M * k < M' * k' :=
      (Nat.mul_le_mul_left M h1).trans_lt (Nat.mul_lt_mul_of_pos_right hlt (Nat.pos_of_ne_zero hk0))
    omega
  · rw [← hs, ← hs]
    exact hF g hg x z

/-- **Alternating blocks.** Let a minimal group `G` keep the partition in the orbits of `c ^ M`,
with `M k = N` and `5 ≤ k`, and let `r < k` be an odd prime divisor of `k`. If the group of each
block contains all the even permutations of the block, `G` keeps the partition in the orbits, of `r`
points, of `c ^ (N / r)`. -/
theorem IsMinimal.le_orbKeep_of_alternatingGroup_le [Fintype X] [DecidableEq X] (hG : IsMinimal N G)
    (hc : c ∈ G) (h : IsFullCycle N c) {k r : ℕ} (hMk : M * k = N) (hN : N ≠ 0)
    (hGM : G ≤ orbKeep (c ^ M))
    (h5 : 5 ≤ k) (hr : r.Prime) (hr2 : Odd r) (hrk : r ∣ k) (hlt : r < k)
    (hA : ∀ y, alternatingGroup {x // (c ^ M).SameCycle y x} ≤ blockGroup G (c ^ M) y) :
    G ≤ orbKeep (c ^ (N / r)) := by
  have : Fact r.Prime := ⟨hr⟩
  have hrN : r ∣ N := hrk.trans ⟨M, by rw [← hMk, mul_comm]⟩
  have hMr : M ∣ N / r := ⟨k / r, by rw [← hMk, Nat.mul_div_assoc _ hrk]⟩
  set a := c ^ M with ha
  have hcard : ∀ y, Nat.card {x // a.SameCycle y x} = k :=
    h.natCard_sameCycle hMk (left_ne_zero_of_mul (hMk ▸ hN))
  -- the elements of the kernel that are even on each block
  let E : Subgroup (partKer G a) := ⨅ y, (alternatingGroup _).comap (partHom G a y)
  have hE : ∀ {x}, x ∈ E ↔ ∀ y, partHom G a y x ∈ alternatingGroup _ := by
    simp [E, Subgroup.mem_iInf]
  have hEn : E.Normal := ⟨fun x hx g => hE.2 fun y => by
    have := hE.1 hx y
    rw [mem_alternatingGroup] at this ⊢
    simp [this]⟩
  have hmem : ∀ {d : Equiv.Perm X} (hd : d ∈ partKer G a), d ^ r = 1 → ⟨d, hd⟩ ∈ E := fun hd h1 =>
    hE.2 fun y => mem_alternatingGroup_of_pow_eq_one hr2 (by
      rw [← map_pow, ← map_one (partHom G a y)]
      exact congrArg _ (Subtype.ext h1))
  have hone : ∀ {d : Equiv.Perm X}, IsFullCycle N d → (d ^ (N / r)) ^ r = 1 := fun hd => by
    simpa using hd.pow_div_pow_eq_one hrN
  have hcK : c ^ (N / r) ∈ partKer G a := pow_mem_partKer hc hMr
  -- they induce all the even permutations of a block
  have hsurj : ∀ y, alternatingGroup _ ≤ E.map (partHom G a y) := fun y => by
    have hw1 : partHom G a y ⟨_, hcK⟩ ≠ 1 := fun h1 =>
      h.pow_div_apply_ne hN hrN y (congrArg Subtype.val
        (Equiv.congr_fun h1 ⟨y, SameCycle.refl _ y⟩))
    have h5' := (hcard y).symm ▸ h5
    have := normal_range_partHom hGM y
    have hwR : partHom G a y ⟨_, hcK⟩ ∈ (partHom G a y).range := MonoidHom.mem_range.2 ⟨_, rfl⟩
    have h1 := alternatingGroup_le_of_normal h5' (hA y)
      ((partHom G a y).range.subgroupOf (blockGroup G a y)) (Subgroup.ne_bot_iff_exists_ne_one.2
        ⟨⟨⟨_, range_partHom_le y hwR⟩, Subgroup.mem_subgroupOf.2 hwR⟩,
          fun h2 => hw1 (congrArg (fun x => x.1.1) h2)⟩)
    rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.2 (range_partHom_le y)] at h1
    have := hEn.map _ (partHom G a y).rangeRestrict_surjective
    have h2 := alternatingGroup_le_of_normal h5' h1 (E.map (partHom G a y).rangeRestrict)
      (Subgroup.ne_bot_iff_exists_ne_one.2
        ⟨⟨_, Subgroup.mem_map_of_mem _ (hmem hcK (hone h))⟩,
          fun h2 => hw1 (congrArg (fun x => x.1.1) h2)⟩)
    rwa [Subgroup.map_map] at h2
  let φ : ∀ y, E →* alternatingGroup {x // a.SameCycle y x} := fun y =>
    ((partHom G a y).comp E.subtype).codRestrict _ fun x => hE.1 x.2 y
  have hsimple : ∀ y, IsSimpleGroup (alternatingGroup {x // a.SameCycle y x}) := fun y =>
    alternatingGroup.isSimpleGroup ((hcard y).symm ▸ h5)
  refine hG.le_of_conj fun e he h' => ?_
  have heK : e ^ (N / r) ∈ partKer G a := by
    rw [partKer_congr (h.sameCycle_pow_iff h' ⟨k, hMk.symm⟩ (hGM he))]
    exact pow_mem_partKer he hMr
  have hne : ∀ {d : Equiv.Perm X} (h : IsFullCycle N d) (hd : d ^ (N / r) ∈ partKer G a) y x,
      (φ y ⟨⟨_, hd⟩, hmem hd (hone h)⟩).1 x ≠ x := fun h _ _ x h1 =>
    h.pow_div_apply_ne hN hrN x.1 (congrArg Subtype.val h1)
  have hconj : IsConj (⟨⟨_, heK⟩, hmem heK (hone h')⟩ : E) ⟨⟨_, hcK⟩, hmem hcK (hone h)⟩ :=
    exists_conj_eq_of_forall_isConj φ
      (fun y t => by
        obtain ⟨x, hx, hxt⟩ := hsurj y t.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxt⟩)
      (fun x hx => Subtype.ext (Subtype.ext (Equiv.ext fun y => congrArg Subtype.val
        (Equiv.congr_fun (congrArg Subtype.val (hx y)) ⟨y, SameCycle.refl _ y⟩))))
      fun y => isConj_alternatingGroup_of_pow_prime_eq_one hr ((hcard y).symm ▸ hlt)
        (by rw [← map_pow, ← map_one (φ y)]
            exact congrArg _ (Subtype.ext (Subtype.ext (hone h))))
        (by rw [← map_pow, ← map_one (φ y)]
            exact congrArg _ (Subtype.ext (Subtype.ext (hone h')))) (hne h hcK y) (hne h' heK y)
  obtain ⟨g, hg⟩ := isConj_iff.1 hconj
  have hg' : g.1.1 * e ^ (N / r) * g.1.1⁻¹ = c ^ (N / r) :=
    congrArg (fun x : E => x.1.1) hg
  refine ⟨g.1.1, g.1.2.1, ?_⟩
  rw [← hg', ← conj_pow]
  exact mem_orbKeep_pow _ _

end OrbitCover.Squarefree
