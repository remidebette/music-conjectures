module

public import MusicConjectures.Chords.BCICyclicStepSucc
public import MusicConjectures.Chords.BCICyclicStepSylow

/-!
# The cyclic step for a group with a block system, on `ℓ m` points

`exists_step_of_blocks`. Let `ℓ` be a prime, `m < 2 ℓ` not a multiple of `ℓ`, and `N = ℓ m`. The
conclusion of `CyclicStep N`, for the prime `ℓ`, holds for each group `H` that keeps a partition of
the points, other than the two trivial ones, given the step on `ℓ` blocks of `m` points
(`BlockStep ℓ m`, `BCICyclicStepSucc.lean`).

The parts are the orbits of `c ^ M` and of `c' ^ M`, for one divisor `M` of `N`
(`IsFullCycle.exists_dvd`). Three cases, each for general `N`:

* `ℓ` divides the size of a part (`exists_step_partwise`): the step is made on one part after the
  other, in the group that keeps what was obtained before;
* otherwise, if `ℓ M' = M` with `M' > 1` (`exists_step_quotient`): the step on the parts gives parts
  `ℓ` times larger, and the first case applies;
* `M = ℓ` (`exists_step_blocks`): `ℓ` blocks of `m` points, `BlockStep ℓ m`.

The proof on paper is in `notes/problems/bci-cyclic-step-lean.md`, sections 3 and 6.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

/-- `c` is one cycle through all the points, of length `N`. -/
structure IsFullCycle {X : Type*} (N : ℕ) (c : Equiv.Perm X) : Prop where
  trans : ∀ x y, c.SameCycle x y
  free : ∀ x (k : ℕ), (c ^ k) x = x ↔ N ∣ k

section Cycle

variable {X : Type*} {N : ℕ} {c : Equiv.Perm X}

theorem conj_pow_apply_eq_iff {c g : Equiv.Perm X} (k : ℕ) (x : X) :
    ((g * c * g⁻¹) ^ k) x = x ↔ (c ^ k) (g⁻¹ x) = g⁻¹ x := by
  rw [conj_pow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.eq_inv_iff_eq]

theorem IsFullCycle.conj_by (h : IsFullCycle N c) (g : Equiv.Perm X) :
    IsFullCycle N (g * c * g⁻¹) :=
  ⟨fun _ _ => sameCycle_conj.2 (h.trans _ _), fun x k => by rw [conj_pow_apply_eq_iff, h.free]⟩

/-- `N ∣ k` for integer exponents. -/
theorem zpow_apply_eq_iff (h : ∀ x (k : ℕ), (c ^ k) x = x ↔ N ∣ k) (x : X) (k : ℤ) :
    (c ^ k) x = x ↔ (N : ℤ) ∣ k := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, h, Int.natCast_dvd_natCast]
  · rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq, eq_comm, h, dvd_neg,
      Int.natCast_dvd_natCast]

/-- The orbits of `c ^ M` are the classes modulo `M`. -/
theorem sameCycle_pow_zpow_apply (h : ∀ x (k : ℕ), (c ^ k) x = x ↔ N ∣ k) {M : ℕ} (hM : M ∣ N)
    (x : X) (k : ℤ) : (c ^ M).SameCycle x ((c ^ k) x) ↔ (M : ℤ) ∣ k := by
  constructor
  · rintro ⟨z, hz⟩
    have h1 : (c ^ (-k + M * z)) x = x := by
      rw [zpow_add, Equiv.Perm.mul_apply, zpow_mul, zpow_natCast, hz, ← Equiv.Perm.mul_apply,
        ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    have h2 := (Int.natCast_dvd_natCast.2 hM).trans ((zpow_apply_eq_iff h x _).1 h1)
    exact (dvd_neg.1 ((Int.dvd_add_left (dvd_mul_right _ _)).1 h2))
  · rintro ⟨z, rfl⟩
    exact ⟨z, by rw [zpow_mul, zpow_natCast]⟩

theorem IsFullCycle.card_eq [Finite X] [Nonempty X] (h : IsFullCycle N c) (hN : N ≠ 0) :
    Nat.card X = N := by
  refine le_antisymm (card_le_of_sameCycle hN h.trans h.free) ?_
  obtain ⟨x⟩ := ‹Nonempty X›
  rw [← Nat.card_fin N]
  refine Nat.card_le_card_of_injective (fun k : Fin N => (c ^ k.val) x) fun a b hab => ?_
  have h1 : (c ^ (-(a.val : ℤ) + b.val)) x = x := by
    rw [zpow_add, Equiv.Perm.mul_apply, zpow_natCast, ← show (c ^ a.val) x = (c ^ b.val) x from hab,
      ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
      Equiv.Perm.one_apply]
  obtain ⟨t, ht⟩ := (zpow_apply_eq_iff h.free x _).1 h1
  have ha := a.2
  have hb := b.2
  have ht0 : t = 0 := by
    by_contra h0
    rcases lt_or_gt_of_ne h0 with h2 | h2 <;> nlinarith
  rw [ht0, mul_zero] at ht
  exact Fin.ext (by omega)

/-- `c ^ M` has free orbits of length `N / M`. -/
theorem free_pow (h : ∀ x (k : ℕ), (c ^ k) x = x ↔ N ∣ k) {M d : ℕ} (hd : M * d = N) (hM : M ≠ 0)
    (x : X) (k : ℕ) : ((c ^ M) ^ k) x = x ↔ d ∣ k := by
  rw [← pow_mul, h, ← hd]
  exact mul_dvd_mul_iff_left hM

/-- **An invariant partition is made of the orbits of a power of `c`.** -/
theorem IsFullCycle.exists_dvd [Nonempty X] (h : IsFullCycle N c) (E : Setoid X)
    (hE : ∀ x y, E x y ↔ E (c x) (c y)) :
    ∃ M : ℕ, M ∣ N ∧ ∀ x y, E x y ↔ (c ^ M).SameCycle x y := by
  obtain ⟨x0⟩ := ‹Nonempty X›
  have hEz : ∀ (k : ℤ) x y, E x y ↔ E ((c ^ k) x) ((c ^ k) y) := by
    have h1 : ∀ (n : ℕ) x y, E x y ↔ E ((c ^ n) x) ((c ^ n) y) := by
      intro n
      induction n with
      | zero => exact fun _ _ => Iff.rfl
      | succ n ih =>
        intro x y
        rw [ih, hE, pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    intro k x y
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact h1 n x y
    · rw [h1 n ((c ^ (-(n : ℤ))) x), zpow_neg, zpow_natCast]; simp
  let S : AddSubgroup ℤ :=
    { carrier := {k | E x0 ((c ^ k) x0)}
      zero_mem' := E.refl _
      add_mem' := fun {a b} ha hb => E.trans ha (by
        have := (hEz a _ _).1 hb
        rwa [← Equiv.Perm.mul_apply, ← zpow_add] at this)
      neg_mem' := fun {a} ha => E.symm (by
        have := (hEz (-a) _ _).1 ha
        rwa [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero] at this) }
  obtain ⟨⟨a, haS⟩, ha⟩ := (AddSubgroup.isAddCyclic S).exists_zsmul_surjective
  have hS : ∀ k : ℤ, E x0 ((c ^ k) x0) ↔ (a.natAbs : ℤ) ∣ k := fun k => by
    change k ∈ S ↔ _
    rw [Int.natAbs_dvd]
    constructor
    · intro hk
      obtain ⟨m, hm⟩ := ha ⟨k, hk⟩
      exact ⟨m, by rw [mul_comm]; exact (congrArg Subtype.val hm).symm⟩
    · rintro ⟨m, rfl⟩
      have := S.zsmul_mem haS m
      rwa [smul_eq_mul, mul_comm] at this
  have hd : a.natAbs ∣ N := Int.natCast_dvd_natCast.1 ((hS N).1 (by
    rw [zpow_natCast, (h.free x0 N).2 dvd_rfl]))
  refine ⟨a.natAbs, hd, fun x y => ?_⟩
  obtain ⟨i, rfl⟩ := h.trans x0 x
  obtain ⟨k, rfl⟩ := h.trans ((c ^ i) x0) y
  rw [sameCycle_pow_zpow_apply h.free hd, ← hS, hEz i x0, ← Equiv.Perm.mul_apply,
    ← Equiv.Perm.mul_apply, ((Commute.refl c).zpow_zpow i k).eq]

/-- A full cycle on the orbits of `c ^ M`. -/
theorem IsFullCycle.quotient (h : IsFullCycle N c) {M : ℕ} (hM : M ∣ N) {a : Equiv.Perm X}
    (ha : ∀ x y, a.SameCycle x y ↔ (c ^ M).SameCycle x y) (hc : c ∈ orbKeep a) :
    IsFullCycle M (orbMap a ⟨c, hc⟩) where
  trans := fun x y => by
    induction x using Quotient.ind with | _ x
    induction y using Quotient.ind with | _ y
    obtain ⟨k, hk⟩ := h.trans x y
    exact ⟨k, by rw [← map_zpow, orbMap_mk]; exact congrArg _ hk⟩
  free := fun x k => by
    induction x using Quotient.ind with | _ x
    rw [← map_pow, orbMap_mk, mk_eq_mk, ha, sameCycle_comm]
    have := sameCycle_pow_zpow_apply h.free hM x k
    rwa [zpow_natCast, Int.natCast_dvd_natCast] at this

theorem mem_orbKeep_pow (c : Equiv.Perm X) (M : ℕ) : c ∈ orbKeep (c ^ M) :=
  mem_orbKeep_of_conj (.inl (by
    rw [(Commute.pow_right (Commute.refl c) M).eq, mul_inv_cancel_right]))

variable [Finite X]

/-- Two full cycles with the same number `M` of parts. -/
theorem exists_common_dvd [Nonempty X] {c' : Equiv.Perm X} (hN : N ≠ 0) (h : IsFullCycle N c)
    (h' : IsFullCycle N c') (E : Setoid X) (hE : ∀ x y, E x y ↔ E (c x) (c y))
    (hE' : ∀ x y, E x y ↔ E (c' x) (c' y)) :
    ∃ M : ℕ, M ∣ N ∧ (∀ x y, E x y ↔ (c ^ M).SameCycle x y) ∧
      ∀ x y, E x y ↔ (c' ^ M).SameCycle x y := by
  obtain ⟨M, hM, h1⟩ := h.exists_dvd E hE
  obtain ⟨M', hM', h2⟩ := h'.exists_dvd E hE'
  have hs : ∀ x y, (c ^ M).SameCycle x y ↔ (c' ^ M').SameCycle x y := fun x y =>
    (h1 x y).symm.trans (h2 x y)
  have q1 := h.quotient hM (a := c ^ M) (fun _ _ => Iff.rfl) (mem_orbKeep_pow c M)
  have q2 := h'.quotient hM' (a := c ^ M) hs (orbKeep_congr hs ▸ mem_orbKeep_pow c' M')
  have : Nonempty (Quotient (SameCycle.setoid (c ^ M))) := ⟨Quotient.mk _ (Classical.arbitrary X)⟩
  have e := (q1.card_eq (ne_zero_of_dvd_ne_zero hN hM)).symm.trans
    (q2.card_eq (ne_zero_of_dvd_ne_zero hN hM'))
  exact ⟨M, hM, h1, e ▸ h2⟩

end Cycle

/-! ### One part after the other -/

/-- **The step on each part.** `a` and `a'` have the same orbits, of `d` points, and `H` keeps each
of them. -/
theorem exists_step_parts {d : ℕ} (hd : CyclicStep d) {X : Type} [Finite X]
    {H : Subgroup (Equiv.Perm X)} {a a' : Equiv.Perm X} (ha : a ∈ H) (ha' : a' ∈ H)
    (hH : ∀ g ∈ H, ∀ x, a.SameCycle x (g x)) (hs : ∀ x y, a.SameCycle x y ↔ a'.SameCycle x y)
    (hf : ∀ x (k : ℕ), (a ^ k) x = x ↔ d ∣ k) (hf' : ∀ x (k : ℕ), (a' ^ k) x = x ↔ d ∣ k) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓd : ℓ ∣ d) (hmax : ∀ q : ℕ, q.Prime → q ∣ d → q ≤ ℓ) :
    ∃ h ∈ H, ∀ x y,
      (a ^ (d / ℓ)).SameCycle x y ↔ ((h * a' * h⁻¹) ^ (d / ℓ)).SameCycle x y := by
  classical
  have := Fintype.ofFinite X
  have hkeep : ∀ z, ∀ g ∈ H, ∀ x, a.SameCycle z (g x) ↔ a.SameCycle z x :=
    fun z g hg x => ⟨fun h1 => h1.trans (hH g hg x).symm, fun h1 => h1.trans (hH g hg x)⟩
  have hρs : ∀ h ∈ H, ∀ x y, a.SameCycle x y ↔ (h * a' * h⁻¹).SameCycle x y := fun h hh x y => by
    rw [sameCycle_conj, ← hs]
    have h1 := hH _ (inv_mem hh)
    exact ⟨fun h2 => (h1 x).symm.trans (h2.trans (h1 y)),
      fun h2 => (h1 x).trans (h2.trans (h1 y).symm)⟩
  -- the parts of the points of `T`
  have main : ∀ T : Finset X, ∃ h ∈ H, ∀ t ∈ T, ∀ x y, a.SameCycle t x → a.SameCycle t y →
      ((a ^ (d / ℓ)).SameCycle x y ↔ ((h * a' * h⁻¹) ^ (d / ℓ)).SameCycle x y) := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, by simp⟩
    | insert t0 T _ ih =>
      obtain ⟨h, hh, hT⟩ := ih
      set ρ := h * a' * h⁻¹ with hρ
      have hρH : ρ ∈ H := mul_mem (mul_mem hh ha') (inv_mem hh)
      let K : Subgroup (Equiv.Perm X) :=
        { carrier := {g | g ∈ H ∧ ∀ t ∈ T, ∀ x y, a.SameCycle t x → a.SameCycle t y →
            ((a ^ (d / ℓ)).SameCycle x y ↔ (a ^ (d / ℓ)).SameCycle (g x) (g y))}
          one_mem' := ⟨one_mem _, fun _ _ _ _ _ _ => Iff.rfl⟩
          mul_mem' := fun {f g} hf hg => ⟨mul_mem hf.1 hg.1, fun t ht x y hx hy =>
            (hg.2 t ht x y hx hy).trans
              (hf.2 t ht _ _ ((hkeep t g hg.1 x).2 hx) ((hkeep t g hg.1 y).2 hy))⟩
          inv_mem' := fun {g} hg => ⟨inv_mem hg.1, fun t ht x y hx hy => by
            have h1 := hg.2 t ht (g⁻¹ x) (g⁻¹ y) ((hkeep t _ (inv_mem hg.1) x).2 hx)
              ((hkeep t _ (inv_mem hg.1) y).2 hy)
            simpa using h1.symm⟩ }
      have haK : a ∈ K := ⟨ha, fun _ _ x y _ _ => mem_orbKeep_pow a (d / ℓ) x y⟩
      have hρK : ρ ∈ K := ⟨hρH, fun t ht x y hx hy => by
        rw [hT t ht x y hx hy, hT t ht _ _ ((hkeep t ρ hρH x).2 hx) ((hkeep t ρ hρH y).2 hy)]
        exact mem_orbKeep_pow ρ (d / ℓ) x y⟩
      obtain ⟨b, hb, h1⟩ := hd.on_part (S := a.SameCycle t0) (H := K)
        (fun g hg => hkeep t0 g hg.1) haK hρK (fun x y h1 h2 => h1.symm.trans h2)
        (fun x y h1 h2 => (hρs h hh _ _).1 (h1.symm.trans h2)) hf
        (fun x k => by rw [hρ, conj_pow_apply_eq_iff, hf']) hℓ hℓd hmax
      refine ⟨b * h, mul_mem hb.1 hh, fun t ht x y hx hy => ?_⟩
      have e : b * h * a' * (b * h)⁻¹ = b * ρ * b⁻¹ := by simp [hρ, mul_assoc]
      rw [e]
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact h1 x y hx hy
      · have hbi := inv_mem hb
        rw [conj_pow, sameCycle_conj, ← hT t ht _ _ ((hkeep t _ hbi.1 x).2 hx)
          ((hkeep t _ hbi.1 y).2 hy)]
        exact hbi.2 t ht x y hx hy
  obtain ⟨h, hh, h1⟩ := main Finset.univ
  refine ⟨h, hh, fun x y => ?_⟩
  by_cases hxy : a.SameCycle x y
  · exact h1 x (Finset.mem_univ x) x y (SameCycle.refl _ _) hxy
  · exact ⟨fun h2 => (hxy h2.of_pow).elim, fun h2 => (hxy ((hρs h hh x y).2 h2.of_pow)).elim⟩

variable {X : Type} [Finite X] {N : ℕ} {H : Subgroup (Equiv.Perm X)} {c c' : Equiv.Perm X}

/-- **First case**: `H` keeps the partition in the orbits of `c ^ M`, whose size `d` is a multiple
of `ℓ`. -/
theorem exists_step_partwise (h : IsFullCycle N c) (h' : IsFullCycle N c') (hc : c ∈ H)
    (hc' : c' ∈ H) {M d : ℕ} (hMd : M * d = N) (hM : M ≠ 0) (hd : CyclicStep d)
    (hs : ∀ x y, (c ^ M).SameCycle x y ↔ (c' ^ M).SameCycle x y) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓd : ℓ ∣ d) (hmax : ∀ q : ℕ, q.Prime → q ∣ d → q ≤ ℓ) :
    ∃ g ∈ H, ∀ x y, (c ^ (N / ℓ)).SameCycle x y ↔ ((g * c' * g⁻¹) ^ (N / ℓ)).SameCycle x y := by
  let K : Subgroup (Equiv.Perm X) :=
    { carrier := {g | g ∈ H ∧ ∀ x, (c ^ M).SameCycle x (g x)}
      one_mem' := ⟨one_mem _, fun x => SameCycle.refl _ x⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun x => (hb.2 x).trans (ha.2 (b x))⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun x => by simpa using (ha.2 (a⁻¹ x)).symm⟩ }
  obtain ⟨g, hg, h1⟩ := exists_step_parts hd (H := K) (a := c ^ M) (a' := c' ^ M)
    ⟨pow_mem hc M, fun x => ⟨1, by simp⟩⟩ ⟨pow_mem hc' M, fun x => (hs _ _).2 ⟨1, by simp⟩⟩
    (fun g hg => hg.2) hs (free_pow h.free hMd hM) (free_pow h'.free hMd hM) hℓ hℓd hmax
  refine ⟨g, hg.1, fun x y => ?_⟩
  have e : M * (d / ℓ) = N / ℓ := by rw [← hMd, Nat.mul_div_assoc _ hℓd]
  have := h1 x y
  rwa [← conj_pow, ← pow_mul, ← pow_mul, e] at this

/-- The cyclic step for one group `H`: `CyclicStep N` is `StepIn N H` for every `H`. -/
def StepIn {X : Type*} (N : ℕ) (H : Subgroup (Equiv.Perm X)) : Prop :=
  ∀ c c' : Equiv.Perm X, c ∈ H → c' ∈ H → (∀ x y, c.SameCycle x y) → (∀ x y, c'.SameCycle x y) →
    (∀ x (k : ℕ), (c ^ k) x = x ↔ N ∣ k) → (∀ x (k : ℕ), (c' ^ k) x = x ↔ N ∣ k) →
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ N → (∀ q : ℕ, q.Prime → q ∣ N → q ≤ ℓ) →
      ∃ h ∈ H, ∀ x y, (c ^ (N / ℓ)).SameCycle x y ↔ ((h * c' * h⁻¹) ^ (N / ℓ)).SameCycle x y

/-- **The step on the parts.** `H` keeps the partition in the orbits of `c ^ M`; after a conjugation
in `H`, the orbits of `c ^ (M / ℓ)` and of `c' ^ (M / ℓ)` are the same. The
hypothesis is the step for the group that `H` induces on the parts. -/
theorem exists_step_quotient_of_stepIn (h : IsFullCycle N c) (h' : IsFullCycle N c') (hc : c ∈ H)
    (hc' : c' ∈ H) {M : ℕ} (hMN : M ∣ N)
    (hMs : StepIn M ((H.subgroupOf (orbKeep (c ^ M))).map (orbMap (c ^ M))))
    (hs : ∀ x y, (c ^ M).SameCycle x y ↔ (c' ^ M).SameCycle x y) (hH : H ≤ orbKeep (c ^ M))
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ℓ ∣ M) (hmax : ∀ q : ℕ, q.Prime → q ∣ M → q ≤ ℓ) :
    ∃ g ∈ H, ∀ x y, (c ^ (M / ℓ)).SameCycle x y ↔ ((g * c' * g⁻¹) ^ (M / ℓ)).SameCycle x y := by
  set a := c ^ M with ha
  have q1 := h.quotient hMN (a := a) (fun _ _ => Iff.rfl) (hH hc)
  have q2 := h'.quotient hMN (a := a) hs (hH hc')
  obtain ⟨_, ⟨⟨g, hgK⟩, hg, rfl⟩, h1⟩ := hMs _ _
    (Subgroup.mem_map_of_mem _ (show (⟨c, hH hc⟩ : orbKeep a) ∈ H.subgroupOf _ from hc))
    (Subgroup.mem_map_of_mem _ (show (⟨c', hH hc'⟩ : orbKeep a) ∈ H.subgroupOf _ from hc'))
    q1.trans q2.trans q1.free q2.free ℓ hℓ hℓM hmax
  refine ⟨g, hg, fun x y => ?_⟩
  have h2 := h1 (Quotient.mk _ x) (Quotient.mk _ y)
  rw [sameCycle_orbMap (Nat.div_dvd_of_dvd hℓM) (fun _ _ => Iff.rfl)] at h2
  rw [h2, ← map_mul, ← map_inv, ← map_mul]
  have hk3 : g * c' * g⁻¹ ∈ orbKeep a := mul_mem (mul_mem hgK (hH hc')) (inv_mem hgK)
  refine sameCycle_orbMap (r := g * c' * g⁻¹) (Nat.div_dvd_of_dvd hℓM) (fun x y => ?_) hk3 x y
  rw [conj_pow, sameCycle_conj, ← hs]
  exact inv_mem hgK x y

/-- `exists_step_quotient_of_stepIn`, given the step on `M` points for every group. -/
theorem exists_step_quotient (h : IsFullCycle N c) (h' : IsFullCycle N c') (hc : c ∈ H)
    (hc' : c' ∈ H) {M : ℕ} (hMN : M ∣ N) (hMs : CyclicStep M)
    (hs : ∀ x y, (c ^ M).SameCycle x y ↔ (c' ^ M).SameCycle x y) (hH : H ≤ orbKeep (c ^ M))
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ℓ ∣ M) (hmax : ∀ q : ℕ, q.Prime → q ∣ M → q ≤ ℓ) :
    ∃ g ∈ H, ∀ x y, (c ^ (M / ℓ)).SameCycle x y ↔ ((g * c' * g⁻¹) ^ (M / ℓ)).SameCycle x y :=
  exists_step_quotient_of_stepIn h h' hc hc' hMN (hMs _ _) hs hH hℓ hℓM hmax

/-! ### `ℓ` blocks of `ℓ + 1` points -/

omit [Finite X] in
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

/-- **Third case**: `ℓ` blocks of `m` points, `ℓ` not a divisor of `m`. -/
theorem exists_step_blocks {ℓ m : ℕ} (hℓ : ℓ.Prime) (hℓm : ¬ ℓ ∣ m) (h2 : BlockStep ℓ m)
    (h : IsFullCycle (ℓ * m) c) (h' : IsFullCycle (ℓ * m) c') (hc : c ∈ H)
    (hc' : c' ∈ H) (hs : ∀ x y, (c ^ ℓ).SameCycle x y ↔ (c' ^ ℓ).SameCycle x y)
    (hH : H ≤ orbKeep (c ^ ℓ)) :
    ∃ g ∈ H, ∀ x y, (c ^ m).SameCycle x y ↔ ((g * c' * g⁻¹) ^ m).SameCycle x y := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · exact ⟨1, one_mem _, fun x => (hX.false x).elim⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hm0 : m ≠ 0 := by rintro rfl; exact hℓm (dvd_zero ℓ)
  have hone : ∀ {d : Equiv.Perm X}, IsFullCycle (ℓ * m) d → (d ^ m) ^ ℓ = 1 :=
    fun hd => Equiv.ext fun x => by
      rw [← pow_mul]; exact (hd.free x _).2 (by rw [mul_comm])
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
    have hq := q1.card_eq hℓ.ne_zero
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
    refine IsFullCycle.card_eq (c := blockHom H β' i ⟨c ^ ℓ, hz⟩) ⟨fun x y => ?_, fun x t => ?_⟩ hm0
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

/-- `CyclicStep (ℓ e)` for `e < ℓ`, by Sylow's theorem. -/
theorem cyclicStep_mul_of_lt {ℓ e : ℕ} (hℓ : ℓ.Prime) (he : e < ℓ) : CyclicStep (ℓ * e) :=
  cyclicStep_of_lt_sq fun p _ _ hmax => by
    have h1 : ℓ ≤ p := hmax ℓ hℓ (dvd_mul_right _ _)
    calc ℓ * e < ℓ * ℓ := Nat.mul_lt_mul_of_pos_left he hℓ.pos
      _ ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul h1 h1

omit [Finite X] in
/-- A transitive group that is not primitive keeps a partition, neither in points nor in one
part. -/
theorem exists_setoid_of_not_isPreprimitive {X : Type*} {G : Subgroup (Equiv.Perm X)}
    [MulAction.IsPretransitive G X] (hP : ¬ MulAction.IsPreprimitive G X) :
    ∃ E : Setoid X, (∀ g ∈ G, ∀ x y, E x y ↔ E (g x) (g y)) ∧
      (∃ x y, x ≠ y ∧ E x y) ∧ ∃ x y, ¬ E x y := by
  -- a set of imprimitivity `B`, and the partition it generates
  obtain ⟨B, hB, hBt⟩ : ∃ B : Set X, MulAction.IsBlock G B ∧ ¬ MulAction.IsTrivialBlock B := by
    by_contra! h
    exact hP { isTrivialBlock_of_isBlock := fun {B} hB => h B hB }
  rw [MulAction.IsTrivialBlock, not_or, Set.not_subsingleton_iff] at hBt
  obtain ⟨⟨x, hx, y, hy, hxy⟩, huniv⟩ := hBt
  obtain ⟨w, hw⟩ := (Set.ne_univ_iff_exists_notMem B).1 huniv
  refine ⟨⟨fun x y => ∀ g ∈ G, g x ∈ B ↔ g y ∈ B, fun _ _ _ => Iff.rfl,
    fun h g hg => (h g hg).symm, fun h h' g hg => (h g hg).trans (h' g hg)⟩, ?_,
    ⟨x, y, hxy, ?_⟩, x, w, fun h => hw ((h 1 (one_mem _)).1 hx)⟩
  · intro g hg x y
    refine ⟨fun h k hk => h (k * g) (mul_mem hk hg), fun h k hk => ?_⟩
    have := h (k * g⁻¹) (mul_mem hk (inv_mem hg))
    simpa using this
  · intro g hg
    have key : ∀ x y, x ∈ B → y ∈ B → g x ∈ B → g y ∈ B := fun x y hx hy h => by
      have h1 := MulAction.isBlock_iff_smul_eq_of_mem.1 hB (g := ⟨g, hg⟩) hx h
      rw [← h1]
      exact ⟨y, hy, rfl⟩
    exact ⟨key x y hx hy, key y x hy hx⟩

/-- **The cyclic step on `ℓ m` points for a group that keeps a partition**, `ℓ` prime, `m < 2 ℓ` and
`ℓ` not a divisor of `m`, from the step on `ℓ` blocks of `m` points. -/
theorem exists_step_of_blocks {ℓ m : ℕ} (hℓ : ℓ.Prime) (hm : m < 2 * ℓ) (hℓm : ¬ ℓ ∣ m)
    (h2 : BlockStep ℓ m)
    (h : IsFullCycle (ℓ * m) c) (h' : IsFullCycle (ℓ * m) c') (hc : c ∈ H)
    (hc' : c' ∈ H) (E : Setoid X) (hE : ∀ g ∈ H, ∀ x y, E x y ↔ E (g x) (g y))
    (hE1 : ∃ x y, x ≠ y ∧ E x y) (hE2 : ∃ x y, ¬ E x y) :
    ∃ g ∈ H, ∀ x y, (c ^ m).SameCycle x y ↔ ((g * c' * g⁻¹) ^ m).SameCycle x y := by
  obtain ⟨x1, y1, hxy, hE1⟩ := hE1
  have : Nonempty X := ⟨x1⟩
  have hℓ2 := hℓ.two_le
  have hm0 : m ≠ 0 := by rintro rfl; exact hℓm (dvd_zero ℓ)
  have hN : ℓ * m ≠ 0 := Nat.mul_ne_zero hℓ.ne_zero hm0
  obtain ⟨M, hM, e1, e2⟩ := exists_common_dvd hN h h' E (hE c hc) (hE c' hc')
  have hs : ∀ x y, (c ^ M).SameCycle x y ↔ (c' ^ M).SameCycle x y := fun x y =>
    (e1 x y).symm.trans (e2 x y)
  have hH : H ≤ orbKeep (c ^ M) := fun g hg x y => by rw [← e1, ← e1]; exact hE g hg x y
  have hM1 : M ≠ 1 := by
    rintro rfl
    obtain ⟨x, y, hxy⟩ := hE2
    exact hxy ((e1 x y).2 (by rw [pow_one]; exact h.trans x y))
  have hMN : M ≠ ℓ * m := by
    rintro rfl
    rw [e1, show c ^ (ℓ * m) = 1 from Equiv.ext fun x => (h.free x _).2 dvd_rfl,
      sameCycle_one] at hE1
    exact hxy hE1
  have hmax : ∀ e, e < ℓ → e ≠ 0 → ∀ q : ℕ, q.Prime → q ∣ ℓ * e → q ≤ ℓ := fun e he he0 q hq hd =>
    ((Nat.Prime.dvd_mul hq).1 hd).elim (fun h3 => Nat.le_of_dvd hℓ.pos h3)
      fun h3 => (Nat.le_of_dvd (Nat.pos_of_ne_zero he0) h3).trans he.le
  have hNℓ : ℓ * m / ℓ = m := Nat.mul_div_cancel_left _ hℓ.pos
  -- a proper divisor of `m` is smaller than `ℓ`
  have hlt : ∀ a b, a * b = m → a ≠ 1 → b < ℓ ∧ b ≠ 0 := fun a b hab ha => by
    have ha0 : a ≠ 0 := by rintro rfl; simp at hab; omega
    have hb0 : b ≠ 0 := by rintro rfl; simp at hab; omega
    refine ⟨?_, hb0⟩
    have : 2 * b ≤ a * b := Nat.mul_le_mul_right b (by omega)
    omega
  by_cases hℓM : ℓ ∣ M
  · obtain ⟨M1, rfl⟩ := hℓM
    obtain ⟨d, hd⟩ := Nat.dvd_of_mul_dvd_mul_left hℓ.pos hM
    have hd1 : d ≠ 1 := by
      rintro rfl
      exact hMN (by rw [hd, mul_one])
    by_cases h1 : M1 = 1
    · subst h1
      rw [mul_one] at hs hH
      exact exists_step_blocks hℓ hℓm h2 h h' hc hc' hs hH
    -- first on the parts, then in each of the larger parts
    obtain ⟨hM1ℓ, hM10⟩ := hlt d M1 (by rw [mul_comm, ← hd]) hd1
    obtain ⟨hdℓ, hd0⟩ := hlt M1 d hd.symm h1
    obtain ⟨g, hg, h3⟩ := exists_step_quotient h h' hc hc' hM (cyclicStep_mul_of_lt hℓ hM1ℓ) hs hH
      hℓ (dvd_mul_right _ _) (hmax M1 hM1ℓ hM10)
    rw [Nat.mul_div_cancel_left _ hℓ.pos] at h3
    obtain ⟨b, hb, h4⟩ := exists_step_partwise (H := H) h (h'.conj_by g) hc
      (mul_mem (mul_mem hg hc') (inv_mem hg)) (M := M1) (d := ℓ * d) (by rw [hd]; ring) hM10
      (cyclicStep_mul_of_lt hℓ hdℓ) h3 hℓ (dvd_mul_right _ _) (hmax d hdℓ hd0)
    rw [hNℓ] at h4
    refine ⟨b * g, mul_mem hb hg, fun x y => ?_⟩
    rw [h4, show b * g * c' * (b * g)⁻¹ = b * (g * c' * g⁻¹) * b⁻¹ by
      simp only [mul_inv_rev, mul_assoc]]
  · obtain ⟨d, hd⟩ := (((Nat.Prime.coprime_iff_not_dvd hℓ).2 hℓM).symm).dvd_of_dvd_mul_left hM
    obtain ⟨hdℓ, hd0⟩ := hlt M d hd.symm hM1
    have h3 := exists_step_partwise (H := H) h h' hc hc' (M := M) (d := ℓ * d) (by rw [hd]; ring)
      (ne_zero_of_dvd_ne_zero hN hM) (cyclicStep_mul_of_lt hℓ hdℓ) hs hℓ (dvd_mul_right _ _)
      (hmax d hdℓ hd0)
    rwa [hNℓ] at h3

end OrbitCover.Squarefree
