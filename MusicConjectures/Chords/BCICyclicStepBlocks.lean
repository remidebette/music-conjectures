module

public import MusicConjectures.Chords.BCIBlockStep
public import MusicConjectures.Chords.BCICyclicStepSylow
public import TauCeti.GroupTheory.Perm.Blocks

/-!
# The cyclic step for a group with a block system, on `ℓ m` points

`exists_step_of_blocks`. Let `ℓ` be a prime, `m < 2 ℓ` not a multiple of `ℓ`, and `N = ℓ m`. The
conclusion of `CyclicStep N`, for the prime `ℓ`, holds for each group `H` that keeps a partition of
the points, other than the two trivial ones, given the step on `ℓ` blocks of `m` points
(`BlockStep ℓ m`, `BCIBlockStep.lean`).

The parts are the orbits of `c ^ M` and of `c' ^ M`, for one divisor `M` of `N`
(`exists_common_dvd`). Three cases, each for general `N`:

* `ℓ` divides the size of a part (`exists_step_partwise`): the step is made on one part after the
  other, in the group that keeps what was obtained before;
* otherwise, if `ℓ M' = M` with `M' > 1` (`exists_step_quotient`): the step on the parts gives parts
  `ℓ` times larger, and the first case applies;
* `M = ℓ` (`exists_step_blocks`): `ℓ` blocks of `m` points, `BlockStep ℓ m`.

The proof on paper is in `notes/problems/bci-cyclic-step.md`.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

/-! ### `ℓ` blocks of `m` points -/

variable {X : Type} {N : ℕ} {H : Subgroup (Equiv.Perm X)} {c c' : Equiv.Perm X}

/-- The parts of a full cycle, numbered modulo `m`. -/
theorem IsFullCycle.exists_index (h : IsFullCycle N c) (x0 : X) {m : ℕ} (hm : m ∣ N) :
    ∃ β : X → ZMod m, (∀ (k : ℤ) x, β ((c ^ k) x) = β x + k) ∧
      ∀ x y, β x = β y ↔ (c ^ m).SameCycle x y := by
  choose f hf using fun y => h.trans x0 y
  refine ⟨fun y => (f y : ZMod m), fun k x => ?_, fun x y => ?_⟩
  · have h1 : (c ^ (-(k + f x) + f ((c ^ k) x))) x0 = x0 := by
      rw [zpow_add, Equiv.Perm.mul_apply, hf, zpow_neg, Equiv.Perm.inv_eq_iff_eq, zpow_add,
        Equiv.Perm.mul_apply, hf]
    have h2 := (Int.natCast_dvd_natCast.2 hm).trans ((zpow_apply_eq_iff h.free x0 _).1 h1)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    push_cast at h2 ⊢
    linear_combination h2
  · have h1 : (c ^ (f y - f x)) x = y := by
      have e : (c ^ (f y - f x)) x = (c ^ (f y - f x)) ((c ^ f x) x0) := by rw [hf]
      rw [e, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel, hf]
    conv_rhs => rw [← h1]
    rw [sameCycle_pow_zpow_apply h.free hm, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero, eq_comm]

variable [Finite X]

/-- **Third case**: `ℓ` blocks of `m` points, `ℓ` not a divisor of `m`. -/
theorem exists_step_blocks {ℓ m : ℕ} (hℓ : ℓ.Prime) (hℓm : ¬ ℓ ∣ m) (h2 : BlockStep ℓ m)
    (h : IsFullCycle (ℓ * m) c) (h' : IsFullCycle (ℓ * m) c') (hc : c ∈ H)
    (hc' : c' ∈ H) (hs : ∀ x y, (c ^ ℓ).SameCycle x y ↔ (c' ^ ℓ).SameCycle x y)
    (hH : H ≤ orbKeep (c ^ ℓ)) : Aligned H c c' m := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · exact ⟨1, one_mem _, fun x => (hX.false x).elim⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hone : ∀ {d : Equiv.Perm X}, IsFullCycle (ℓ * m) d → (d ^ m) ^ ℓ = 1 := fun hd => by
    rw [← pow_mul, mul_comm, hd.pow_eq_one]
  -- Sylow
  obtain ⟨Q, hQ, huQ, g1, hg1, hwQ⟩ := exists_isPGroup_conj_mem (ℓ := ℓ) (k := 1)
    (pow_mem hc m) (pow_mem hc' m) (by rw [pow_one]; exact hone h)
    (by rw [pow_one]; exact hone h')
  rw [← conj_pow] at hwQ
  have hf2 := h'.conj_by g1
  have hc2 : g1 * c' * g1⁻¹ ∈ H := mul_mem (mul_mem hg1 hc') (inv_mem hg1)
  have hs2 : ∀ x y, (c ^ ℓ).SameCycle x y ↔ ((g1 * c' * g1⁻¹) ^ ℓ).SameCycle x y := fun x y => by
    rw [conj_pow, sameCycle_conj, ← hs]
    exact inv_mem (hH hg1) x y
  obtain ⟨c2, hc2e⟩ : ∃ c2, c2 = g1 * c' * g1⁻¹ := ⟨_, rfl⟩
  rw [← hc2e] at hwQ hf2 hc2 hs2
  set a := c ^ ℓ with ha
  have hdvd : ℓ ∣ ℓ * m := dvd_mul_right _ _
  obtain ⟨β, hβ, hβs⟩ := h.exists_index x0 hdvd
  have hP : IsPGroup ℓ (Q ⊓ H : Subgroup _) := hQ.to_le inf_le_left
  have huP : c ^ m ∈ Q ⊓ H := ⟨huQ, pow_mem hc _⟩
  have hwP : c2 ^ m ∈ Q ⊓ H := ⟨hwQ, pow_mem hc2 _⟩
  -- on the blocks, `c2 ^ m` is a power of `c ^ m`
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ x, β ((c2 ^ m) x) = β x + (m * k : ℤ) := by
    have q1 := h.quotient hdvd (a := a) (fun _ _ => Iff.rfl) (hH hc)
    have : Nonempty (Quotient (SameCycle.setoid a)) := ⟨Quotient.mk _ x0⟩
    have hq := q1.card_eq
    set R := ((Q ⊓ H).subgroupOf (orbKeep a)).map (orbMap a) with hR
    have hRp : IsPGroup ℓ R := by
      refine IsPGroup.map (fun g => ?_) _
      obtain ⟨j, hj⟩ := hP ⟨g.1.1, g.2⟩
      exact ⟨j, Subtype.ext (Subtype.ext ((congrArg Subtype.val hj :)))⟩
    obtain ⟨j, hj⟩ := IsPGroup.iff_card.1 hRp
    have h3 : j < 2 := by
      by_contra h3
      have h4 : ℓ ^ 2 ∣ (ℓ).factorial := (pow_dvd_pow ℓ (not_lt.1 h3)).trans
        (hj ▸ (Subgroup.card_subgroup_dvd_card R).trans (by rw [Nat.card_perm, hq]))
      have := hℓ.sq_dvd_factorial_iff.mp h4
      have := hℓ.pos
      omega
    have hu : orbMap a ⟨c ^ m, hH huP.2⟩ ∈ R :=
      Subgroup.mem_map_of_mem _ (show _ ∈ Subgroup.subgroupOf _ _ from huP)
    have hw : orbMap a ⟨c2 ^ m, hH hwP.2⟩ ∈ R :=
      Subgroup.mem_map_of_mem _ (show _ ∈ Subgroup.subgroupOf _ _ from hwP)
    have hu1 : orderOf (orbMap a ⟨c ^ m, hH huP.2⟩) = ℓ := by
      refine orderOf_eq_prime ?_ fun h4 => ?_
      · rw [← map_pow, ← map_one (orbMap a)]
        exact congrArg _ (Subtype.ext (hone h))
      · have h5 := Equiv.congr_fun h4 (Quotient.mk _ x0)
        rw [orbMap_mk, Equiv.Perm.one_apply, mk_eq_mk, sameCycle_comm, ← hβs] at h5
        have h6 := hβ (m : ℤ) x0
        rw [zpow_natCast, ← h5] at h6
        simp [ZMod.natCast_eq_zero_iff, hℓm] at h6
    have h4 : Subgroup.zpowers (orbMap a ⟨c ^ m, hH huP.2⟩) = R :=
      Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).2 hu) (by
        rw [Nat.card_zpowers, hu1, hj]
        exact (Nat.pow_le_pow_right hℓ.pos (by omega : j ≤ 1)).trans (pow_one ℓ).le)
    rw [← h4] at hw
    obtain ⟨k, hk⟩ := hw
    refine ⟨k, fun x => ?_⟩
    have h5 := Equiv.congr_fun hk (Quotient.mk _ x)
    change ((orbMap a ⟨c ^ m, hH huP.2⟩) ^ k) _ = _ at h5
    rw [← map_zpow, orbMap_mk, orbMap_mk, mk_eq_mk, ← hβs] at h5
    change β (((c ^ m) ^ k) x) = _ at h5
    rw [← h5, ← zpow_natCast, ← zpow_mul, hβ]
  obtain ⟨κ, hκ⟩ : ∃ κ : ZMod ℓ, κ = (m * k : ℤ) := ⟨_, rfl⟩
  rw [← hκ] at hk
  have hκ0 : κ ≠ 0 := fun h0 => by
    have h3 := hk x0
    rw [h0, add_zero, eq_comm, hβs, hs2, ← zpow_natCast c2 m,
      sameCycle_pow_zpow_apply hf2.free hdvd, Int.natCast_dvd_natCast] at h3
    exact hℓm h3
  have hk0 : (k : ZMod ℓ) ≠ 0 := fun h0 => hκ0 (by rw [hκ, Int.cast_mul, h0, mul_zero])
  -- number the blocks so that both send the block `i` to the block `i + 1`
  let β' : X → ZMod ℓ := fun x => κ⁻¹ * β x
  have hβ' : ∀ x y, β' x = β' y ↔ β x = β y := fun x y =>
    mul_right_inj' (inv_ne_zero hκ0)
  have hz : c ^ ℓ ∈ blockKer H β' := ⟨pow_mem hc _, fun x => (hβ' _ _).2 (by
    rw [eq_comm, hβs]; exact ⟨1, by simp⟩)⟩
  have hz2 : c2 ^ ℓ ∈ blockKer H β' := ⟨pow_mem hc2 _, fun x => (hβ' _ _).2 (by
    rw [eq_comm, hβs, hs2]; exact ⟨1, by simp⟩)⟩
  have hzc : ∀ x y, β' x = β' y → (c ^ ℓ).SameCycle x y := fun x y hxy =>
    (hβs _ _).1 ((hβ' _ _).1 hxy)
  have hu' : ∀ x, β (((c ^ m) ^ k) x) = β x + κ := fun x => by
    rw [← zpow_natCast, ← zpow_mul, hβ, hκ]
  have hcard : ∀ i, Nat.card {x // β' x = i} = m := by
    intro i
    have hne : Nonempty {x // β' x = i} := by
      refine ⟨⟨(c ^ ((κ * i - β x0).val : ℤ)) x0, ?_⟩⟩
      change κ⁻¹ * β _ = i
      rw [hβ, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel, inv_mul_cancel_left₀ hκ0]
    refine IsFullCycle.card_eq (c := blockHom H β' i ⟨c ^ ℓ, hz⟩) ⟨fun x y => ?_, fun x t => ?_⟩
    · obtain ⟨t, ht⟩ := hzc x.1 y.1 (x.2.trans y.2.symm)
      exact ⟨t, by rw [← map_zpow]; exact Subtype.ext ht⟩
    · rw [← map_pow, Subtype.ext_iff]
      exact free_pow h.free rfl hℓ.ne_zero x.1 t
  obtain ⟨g, hg, hgu⟩ := h2 X H (Q ⊓ H) β' hcard inf_le_right hP _
    (zpow_mem huP k) _ hwP
    (by rw [← zpow_natCast, zpow_comm, zpow_natCast, hone h, one_zpow]) (hone hf2)
    (fun x => by
      change κ⁻¹ * _ = κ⁻¹ * _ + 1
      rw [hu', mul_add, inv_mul_cancel₀ hκ0])
    (fun x => by
      change κ⁻¹ * _ = κ⁻¹ * _ + 1
      rw [hk, mul_add, inv_mul_cancel₀ hκ0])
    _ hz _ hz2 hzc (fun x y hxy => (hs2 _ _).1 (hzc x y hxy))
    ((((Commute.refl c).pow_left m).zpow_left k).pow_right ℓ)
    (((Commute.refl c2).pow_left m).pow_right ℓ)
  refine ⟨g⁻¹ * g1, mul_mem (inv_mem hg) hg1, fun x y => ?_⟩
  have e : (g⁻¹ * g1 * c' * (g⁻¹ * g1)⁻¹) ^ m = (c ^ m) ^ k := by
    have e1 : g⁻¹ * g1 * c' * (g⁻¹ * g1)⁻¹ = g⁻¹ * c2 * g⁻¹⁻¹ := by
      rw [hc2e]; simp only [mul_inv_rev, mul_assoc]
    rw [e1, conj_pow, ← hgu]
    group
  rw [e]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨(k : ZMod ℓ)⁻¹.val * i, ?_⟩
    have h3 : (c ^ m) ^ (k * (k : ZMod ℓ)⁻¹.val - 1) = 1 := by
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (k * (k : ZMod ℓ)⁻¹.val - 1) ℓ).1 (by
        push_cast
        rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ hk0, sub_self])
      rw [ht, zpow_mul, zpow_natCast, hone h, one_zpow]
    rw [zpow_sub, zpow_one, mul_inv_eq_one] at h3
    rw [zpow_mul, ← zpow_mul _ k, h3, hi]
  · rintro ⟨i, hi⟩
    exact ⟨k * i, by rw [zpow_mul, hi]⟩

/-! ### All the partitions -/

/-- The partition in the images of a block `B`. -/
theorem _root_.MulAction.IsBlock.exists_setoid {X : Type*} {G : Subgroup (Equiv.Perm X)} {B : Set X}
    (hB : MulAction.IsBlock G B) : ∃ E : Setoid X, (∀ g ∈ G, ∀ x y, E x y ↔ E (g x) (g y)) ∧
      ∀ x ∈ B, ∀ y, E x y ↔ y ∈ B := by
  refine ⟨⟨fun x y => ∀ g ∈ G, g x ∈ B ↔ g y ∈ B, fun _ _ _ => Iff.rfl,
    fun h g hg => (h g hg).symm, fun h h' g hg => (h g hg).trans (h' g hg)⟩,
    fun g hg x y => ⟨fun h k hk => h (k * g) (mul_mem hk hg), fun h k hk => by
      simpa using h (k * g⁻¹) (mul_mem hk (inv_mem hg))⟩,
    fun x hx y => ⟨fun h => (h 1 (one_mem _)).1 hx, fun hy g hg => ?_⟩⟩
  have key : ∀ x y, x ∈ B → y ∈ B → g x ∈ B → g y ∈ B := fun x y hx hy h => by
    rw [← MulAction.isBlock_iff_smul_eq_of_mem.1 hB (g := ⟨g, hg⟩) hx h]
    exact ⟨y, hy, rfl⟩
  exact ⟨key x y hx hy, key y x hy hx⟩

/-- A transitive group that is not primitive keeps a partition, neither in points nor in one
part. -/
theorem exists_setoid_of_not_isPreprimitive {X : Type*} {G : Subgroup (Equiv.Perm X)}
    [MulAction.IsPretransitive G X] (hP : ¬ MulAction.IsPreprimitive G X) :
    ∃ E : Setoid X, (∀ g ∈ G, ∀ x y, E x y ↔ E (g x) (g y)) ∧
      (∃ x y, x ≠ y ∧ E x y) ∧ ∃ x y, ¬ E x y := by
  obtain ⟨B, hB, hBt⟩ : ∃ B : Set X, MulAction.IsBlock G B ∧ ¬ MulAction.IsTrivialBlock B := by
    by_contra! h
    exact hP { isTrivialBlock_of_isBlock := fun {B} hB => h B hB }
  rw [MulAction.IsTrivialBlock, not_or, Set.not_subsingleton_iff] at hBt
  obtain ⟨⟨x, hx, y, hy, hxy⟩, huniv⟩ := hBt
  obtain ⟨w, hw⟩ := (Set.ne_univ_iff_exists_notMem B).1 huniv
  obtain ⟨E, hE, hEB⟩ := hB.exists_setoid
  exact ⟨E, hE, ⟨x, y, hxy, (hEB x hx y).2 hy⟩, x, w, fun h => hw ((hEB x hx w).1 h)⟩

open MulAction Pointwise in
/-- **The smallest blocks.** Let `c` and `c'` be two full cycles on `N > 1` points in `H`. For some
divisor `M` of `N`, `H` keeps the partition in the orbits of `c ^ M`, which are those of `c' ^ M`,
and the group that `H` induces on the part `B` of `x0` is primitive. A power of `c` moves the
`d = N / M` points of `B` in one cycle. -/
theorem exists_minimal_blocks (h : IsFullCycle N c) (h' : IsFullCycle N c')
    (hc : c ∈ H) (hc' : c' ∈ H) [Nontrivial X] (hN : N ≠ 0) (x0 : X) :
    ∃ M d : ℕ, M * d = N ∧ 1 < d ∧ H ≤ orbKeep (c ^ M) ∧
      (∀ x y, (c ^ M).SameCycle x y ↔ (c' ^ M).SameCycle x y) ∧
      ∃ B : Set X, x0 ∈ B ∧ (∀ y, (c ^ M).SameCycle x0 y ↔ y ∈ B) ∧
        IsPreprimitive (stabilizer H B) B ∧
          ∃ z : stabilizer H B, IsFullCycle d (toPerm z : Equiv.Perm B) := by
  have : IsPretransitive H X := ⟨fun x y => by
    obtain ⟨k, hk⟩ := h.trans x y
    exact ⟨⟨c ^ k, zpow_mem hc k⟩, hk⟩⟩
  -- a smallest block `B` around `x0`
  have : Finite (BlockMem H x0) := Subtype.finite
  obtain ⟨⟨B, hxB, hB⟩, hmin, -⟩ := (eq_bot_or_exists_atom_le (⊤ : BlockMem H x0)).resolve_left
    fun h1 => by
      obtain ⟨y, hy⟩ := exists_ne x0
      have h2 : (Set.univ : Set X) = {x0} := congrArg Subtype.val h1
      exact hy (h2 ▸ Set.mem_univ y : y ∈ ({x0} : Set X))
  have hBn : Nontrivial B := Set.Nontrivial.coe_sort ((Set.nontrivial_iff_ne_singleton hxB).2
    fun h1 => hmin.ne_bot (Subtype.ext h1))
  -- its partition
  obtain ⟨E, hE, hEB⟩ := hB.exists_setoid
  obtain ⟨M, ⟨d, rfl⟩, e1, e2⟩ := exists_common_dvd h h' E (hE c hc) (hE c' hc')
  have hM0 : M ≠ 0 := left_ne_zero_of_mul hN
  have hs : ∀ x ∈ B, ∀ y, (c ^ M).SameCycle x y ↔ y ∈ B := fun x hx y => by
    rw [← e1, hEB x hx]
  -- `c ^ M` moves the points of `B` in one cycle
  have hgB : (⟨c ^ M, pow_mem hc M⟩ : H) ∈ stabilizer H B :=
    isBlock_iff_smul_eq_of_mem.1 hB (g := ⟨c ^ M, pow_mem hc M⟩) hxB ((hs x0 hxB _).1 ⟨1, by simp⟩)
  have hz : ∀ (k : ℕ) (x : B), (((toPerm (⟨_, hgB⟩ : stabilizer H B) : Equiv.Perm B) ^ k) x : X) =
      ((c ^ M) ^ k) x.1 := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih]; rfl
  have hfull : IsFullCycle d (toPerm (⟨_, hgB⟩ : stabilizer H B) : Equiv.Perm B) :=
    ⟨fun x y => by
      obtain ⟨k, hk⟩ := (hs _ x.2 _).2 y.2
      obtain ⟨m, hm⟩ := exists_pow_eq_zpow (c ^ M) k
      exact ⟨m, Subtype.ext (by rw [zpow_natCast, hz, hm, hk])⟩, fun x k => by
      rw [← free_pow h.free rfl hM0 x.1 k, Subtype.ext_iff, hz]⟩
  have : Nonempty B := ⟨⟨x0, hxB⟩⟩
  exact ⟨M, d, rfl, by rw [← hfull.card_eq]; exact Finite.one_lt_card,
    fun g hg x y => by rw [← e1, ← e1]; exact hE g hg x y,
    fun x y => (e1 x y).symm.trans (e2 x y), B, hxB, hs x0 hxB,
    hB.isPreprimitive_stabilizer_of_isAtom hxB hmin, _, hfull⟩

/-- **The cyclic step on `ℓ m` points for a group that keeps a partition**, `ℓ` prime, `m < 2 ℓ` and
`ℓ` not a divisor of `m`, from the step on `ℓ` blocks of `m` points. -/
theorem exists_step_of_blocks {ℓ m : ℕ} (hℓ : ℓ.Prime) (hm : m < 2 * ℓ) (hℓm : ¬ ℓ ∣ m)
    (h2 : BlockStep ℓ m) (h : IsFullCycle (ℓ * m) c) (h' : IsFullCycle (ℓ * m) c') (hc : c ∈ H)
    (hc' : c' ∈ H) (E : Setoid X) (hE : ∀ g ∈ H, ∀ x y, E x y ↔ E (g x) (g y))
    (hE1 : ∃ x y, x ≠ y ∧ E x y) (hE2 : ∃ x y, ¬ E x y) : Aligned H c c' m := by
  obtain ⟨x1, y1, hxy, hE1⟩ := hE1
  have : Nonempty X := ⟨x1⟩
  have hℓ2 := hℓ.two_le
  have hm0 : m ≠ 0 := by rintro rfl; exact hℓm (dvd_zero ℓ)
  obtain ⟨M, hM, e1, e2⟩ := exists_common_dvd h h' E (hE c hc) (hE c' hc')
  have hs : ∀ x y, (c ^ M).SameCycle x y ↔ (c' ^ M).SameCycle x y := fun x y =>
    (e1 x y).symm.trans (e2 x y)
  have hH : H ≤ orbKeep (c ^ M) := fun g hg x y => by rw [← e1, ← e1]; exact hE g hg x y
  have hM1 : M ≠ 1 := by
    rintro rfl
    obtain ⟨x, y, hxy⟩ := hE2
    exact hxy ((e1 x y).2 (by rw [pow_one]; exact h.trans x y))
  have hMN : M ≠ ℓ * m := by
    rintro rfl
    rw [e1, h.pow_eq_one, sameCycle_one] at hE1
    exact hxy hE1
  have hNℓ : ℓ * m / ℓ = m := Nat.mul_div_cancel_left _ hℓ.pos
  -- a proper divisor of `m` is smaller than `ℓ`
  have hlt : ∀ a b, a * b = m → a ≠ 1 → b < ℓ ∧ b ≠ 0 := fun a b hab ha => by
    have ha0 : a ≠ 0 := by rintro rfl; simp at hab; omega
    have hb0 : b ≠ 0 := by rintro rfl; simp at hab; omega
    refine ⟨?_, hb0⟩
    have : 2 * b ≤ a * b := Nat.mul_le_mul_right b (by omega)
    omega
  -- the step inside the parts
  have inside : ∀ {c'' M d}, IsFullCycle (ℓ * m) c'' → c'' ∈ H → M * d = m → M ≠ 1 →
      (∀ x y, (c ^ M).SameCycle x y ↔ (c'' ^ M).SameCycle x y) → Aligned H c c'' m := by
    intro c'' M d h'' hc'' hd hM1 hs
    obtain ⟨hdℓ, hd0⟩ := hlt M d hd hM1
    have := exists_step_partwise h h'' hc hc'' (M := M) (d := ℓ * d) (by rw [← hd]; ring)
      (by rintro rfl; simp at hd; omega) (cyclicStep_mul_of_lt hℓ hdℓ) hs
      (isMaxPrime_mul hℓ hdℓ hd0)
    rwa [hNℓ] at this
  by_cases hℓM : ℓ ∣ M
  · obtain ⟨M1, rfl⟩ := hℓM
    obtain ⟨d, hd⟩ := Nat.dvd_of_mul_dvd_mul_left hℓ.pos hM
    by_cases h1 : M1 = 1
    · subst h1
      rw [mul_one] at hs hH
      exact exists_step_blocks hℓ hℓm h2 h h' hc hc' hs hH
    -- first on the parts, then in each of the larger parts
    obtain ⟨hM1ℓ, hM10⟩ := hlt d M1 (by rw [mul_comm, ← hd])
      (by rintro rfl; exact hMN (by rw [hd, mul_one]))
    obtain ⟨g, hg, h3⟩ := exists_step_quotient h h' hc hc' hM (cyclicStep_mul_of_lt hℓ hM1ℓ _ _) hs
      hH (isMaxPrime_mul hℓ hM1ℓ hM10)
    rw [Nat.mul_div_cancel_left _ hℓ.pos] at h3
    exact (inside (h'.conj_by g) (conj_mem_of_mem hg hc') hd.symm h1 h3).of_conj hg
  · obtain ⟨d, hd⟩ := (((Nat.Prime.coprime_iff_not_dvd hℓ).2 hℓM).symm).dvd_of_dvd_mul_left hM
    exact inside h' hc' hd.symm hM1 hs

end OrbitCover.Squarefree
