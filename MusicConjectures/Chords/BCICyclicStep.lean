module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.GroupAction.Period
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup

/-!
# The cyclic step: two full cycles in one group of permutations

Let `c` and `c'` be two *full cycles* of `N` points (`IsFullCycle N c`: one cycle through all the
points, of length `N`), in a group `H` of permutations. `Aligned H c c' M` says that a conjugation
of `c'` in `H` makes the orbits of `c' ^ M` equal to those of `c ^ M`.

`StepIn N H` is `Aligned H c c' (N / ℓ)` for all full cycles `c`, `c'` in `H`, with `ℓ` the largest
prime of `N`: the orbits in question are those of the subgroups of order `ℓ`. The **cyclic step**
`CyclicStep N` is `StepIn N H` for every `H`. For general `N` it is a **hypothesis**. The files
`BCICyclicStep*.lean` prove it for some `N`, and for solvable `H`.

What is proved here holds for each `N`:

* a partition kept by a full cycle `c` is made of the orbits of a power of `c`
  (`IsFullCycle.exists_dvd`, `exists_common_dvd`), and `c` acts on it as a full cycle
  (`IsFullCycle.quotient`);
* when `H` keeps the partition in the orbits of `c ^ M`, the step can be made inside one part after
  the other (`exists_step_partwise`), or on the parts (`exists_step_quotient`).
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

/-! ### The permutations that keep the orbits of a permutation -/

section Orbits

variable {X : Type*} {c c' g : Equiv.Perm X}

theorem exists_pow_eq_zpow [Finite X] (r : Equiv.Perm X) (z : ℤ) : ∃ k : ℕ, r ^ k = r ^ z :=
  (isOfFinOrder_of_finite r).mem_powers_iff_mem_zpowers.2 ⟨z, rfl⟩

/-- The permutations that carry orbits of `a` onto orbits of `a`. -/
def orbKeep (a : Equiv.Perm X) : Subgroup (Equiv.Perm X) where
  carrier := {g | ∀ x y, a.SameCycle x y ↔ a.SameCycle (g x) (g y)}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun ha hb x y => (hb x y).trans (ha _ _)
  inv_mem' := fun {g} hg x y => by simpa using (hg (g⁻¹ x) (g⁻¹ y)).symm

theorem mem_orbKeep_pow (c : Equiv.Perm X) (M : ℕ) : c ∈ orbKeep (c ^ M) := fun x y => by
  have h := sameCycle_conj (f := c ^ M) (g := c) (x := c x) (y := c y)
  rw [← conj_pow, mul_inv_cancel_right] at h
  simpa using h.symm

theorem orbKeep_congr {a b : Equiv.Perm X} (h : ∀ x y, a.SameCycle x y ↔ b.SameCycle x y) :
    orbKeep a = orbKeep b := by
  ext g
  exact ⟨fun hg x y => by rw [← h, ← h]; exact hg x y, fun hg x y => by rw [h, h]; exact hg x y⟩

/-- The action on the orbits of `a`. -/
def orbMap (a : Equiv.Perm X) :
    orbKeep a →* Equiv.Perm (Quotient (SameCycle.setoid a)) where
  toFun g := Quotient.congr g.1 g.2
  map_one' := Equiv.ext fun q => by induction q using Quotient.ind; rfl
  map_mul' g h := Equiv.ext fun q => by induction q using Quotient.ind; rfl

theorem orbMap_mk (a : Equiv.Perm X) (g : orbKeep a) (x : X) :
    orbMap a g (Quotient.mk (SameCycle.setoid a) x) =
      Quotient.mk (SameCycle.setoid a) (g.1 x) := rfl

theorem mk_eq_mk {a : Equiv.Perm X} {x y : X} :
    Quotient.mk (SameCycle.setoid a) x = Quotient.mk (SameCycle.setoid a) y ↔ a.SameCycle x y :=
  Quotient.eq (r := SameCycle.setoid a)

/-- The orbits of `c ^ M'` seen on the orbits of `c ^ M`, `M' ∣ M`. -/
theorem sameCycle_orbMap {M M' : ℕ} (hM : M' ∣ M) {a : Equiv.Perm X}
    (ha : ∀ x y, a.SameCycle x y ↔ (c ^ M).SameCycle x y) (hc : c ∈ orbKeep a) (x y : X) :
    (orbMap a ⟨c, hc⟩ ^ M').SameCycle (Quotient.mk (SameCycle.setoid a) x)
      (Quotient.mk (SameCycle.setoid a) y) ↔ (c ^ M').SameCycle x y := by
  constructor
  · rintro ⟨k, hk⟩
    rw [← map_pow, ← map_zpow, orbMap_mk, mk_eq_mk, ha] at hk
    obtain ⟨q, rfl⟩ := hM
    rw [pow_mul] at hk
    exact SameCycle.trans ⟨k, rfl⟩ hk.of_pow
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← map_pow, ← map_zpow, orbMap_mk]; exact congrArg _ hk⟩

end Orbits

/-! ### Full cycles -/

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

theorem IsFullCycle.card_eq [Finite X] [Nonempty X] (h : IsFullCycle N c) : Nat.card X = N := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨x⟩ := ‹Nonempty X›
  have h1 : MulAction.orbit (Subgroup.zpowers c) x = Set.univ := Set.eq_univ_iff_forall.2 fun y =>
    (h.trans x y).elim fun k hk => ⟨⟨c ^ k, k, rfl⟩, hk⟩
  rw [← Nat.card_univ, ← h1, Nat.card_eq_fintype_card, ← MulAction.minimalPeriod_eq_card]
  refine Nat.dvd_antisymm ?_ ?_
  · refine Function.IsPeriodicPt.minimalPeriod_dvd ?_
    rw [Function.IsPeriodicPt, Function.IsFixedPt, smul_iterate_apply]
    exact (h.free x N).2 dvd_rfl
  · rw [← h.free x, ← Equiv.Perm.smul_def, MulAction.pow_smul_eq_iff_minimalPeriod_dvd]

/-- One cycle through all the points is a full cycle. -/
theorem IsFullCycle.of_sameCycle [Finite X] (h : ∀ x y, c.SameCycle x y) :
    IsFullCycle (Nat.card X) c := by
  classical
  have := Fintype.ofFinite X
  refine ⟨h, fun x k => ?_⟩
  have h1 : MulAction.orbit (Subgroup.zpowers c) x = Set.univ := Set.eq_univ_iff_forall.2 fun y =>
    (h x y).elim fun k hk => ⟨⟨c ^ k, k, rfl⟩, hk⟩
  rw [← Nat.card_univ, ← h1, Nat.card_eq_fintype_card, ← MulAction.minimalPeriod_eq_card]
  exact MulAction.pow_smul_eq_iff_minimalPeriod_dvd (a := c) (b := x)

theorem IsFullCycle.pos [Finite X] [Nonempty X] (h : IsFullCycle N c) : 0 < N :=
  h.card_eq ▸ Nat.card_pos

theorem IsFullCycle.pow_eq_one (h : IsFullCycle N c) : c ^ N = 1 :=
  Equiv.ext fun x => (h.free x N).2 dvd_rfl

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

variable [Finite X]

/-- Two full cycles with the same number `M` of parts. -/
theorem exists_common_dvd [Nonempty X] {c' : Equiv.Perm X} (h : IsFullCycle N c)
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
  have e := q1.card_eq.symm.trans q2.card_eq
  exact ⟨M, hM, h1, e ▸ h2⟩

/-- Two full cycles that keep the orbits of the `M`-th power of the first one: the `M`-th power of
the second one has the same orbits. -/
theorem IsFullCycle.sameCycle_pow_iff {c' : Equiv.Perm X} {M : ℕ}
    (h : IsFullCycle N c) (h' : IsFullCycle N c') (hM : M ∣ N) (hc : c' ∈ orbKeep (c ^ M))
    (x y : X) : (c ^ M).SameCycle x y ↔ (c' ^ M).SameCycle x y := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨M', hM', h1, h2⟩ := exists_common_dvd h h' (Equiv.Perm.SameCycle.setoid (c ^ M))
    (mem_orbKeep_pow c M) hc
  have h3 : ∀ k : ℕ, M ∣ k ↔ M' ∣ k := fun k => by
    have h4 := sameCycle_pow_zpow_apply h.free hM x k
    have h5 := sameCycle_pow_zpow_apply h.free hM' x k
    rw [Int.natCast_dvd_natCast] at h4 h5
    rw [← h4, ← h5]
    exact h1 _ _
  obtain rfl : M = M' := Nat.dvd_antisymm ((h3 _).2 dvd_rfl) ((h3 _).1 dvd_rfl)
  exact h2 x y

end Cycle

/-! ### The step -/

/-- `ℓ` is the largest prime of `N`. -/
structure IsMaxPrime (ℓ N : ℕ) : Prop where
  prime : ℓ.Prime
  dvd : ℓ ∣ N
  le : ∀ q : ℕ, q.Prime → q ∣ N → q ≤ ℓ

theorem IsMaxPrime.of_dvd {ℓ d N : ℕ} (h : IsMaxPrime ℓ N) (hd : d ∣ N) (hℓ : ℓ ∣ d) :
    IsMaxPrime ℓ d := ⟨h.prime, hℓ, fun q hq hqd => h.le q hq (hqd.trans hd)⟩

theorem IsMaxPrime.pos {ℓ N : ℕ} (h : IsMaxPrime ℓ N) : 0 < N := Nat.pos_of_ne_zero (by
  rintro rfl
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (ℓ + 1)
  have := h.le q hqp (dvd_zero q)
  omega)

theorem isMaxPrime_mul {ℓ e : ℕ} (hℓ : ℓ.Prime) (he : e < ℓ) (he0 : e ≠ 0) :
    IsMaxPrime ℓ (ℓ * e) :=
  ⟨hℓ, dvd_mul_right _ _, fun _ hq hd => ((Nat.Prime.dvd_mul hq).1 hd).elim
  (Nat.le_of_dvd hℓ.pos) fun h => (Nat.le_of_dvd (Nat.pos_of_ne_zero he0) h).trans he.le⟩

/-- A conjugation of `c'` in `H` makes the orbits of `c' ^ M` equal to those of `c ^ M`. -/
def Aligned {X : Type*} (H : Subgroup (Equiv.Perm X)) (c c' : Equiv.Perm X) (M : ℕ) : Prop :=
  ∃ h ∈ H, ∀ x y, (c ^ M).SameCycle x y ↔ ((h * c' * h⁻¹) ^ M).SameCycle x y

section Aligned

variable {X : Type*} {H K : Subgroup (Equiv.Perm X)} {c c' : Equiv.Perm X} {M : ℕ}

theorem Aligned.mono (h : Aligned K c c' M) (hK : K ≤ H) : Aligned H c c' M :=
  h.imp fun _ => And.imp_left (@hK _)

/-- Two conjugations in turn. -/
theorem Aligned.of_conj {g : Equiv.Perm X} (h : Aligned H c (g * c' * g⁻¹) M) (hg : g ∈ H) :
    Aligned H c c' M := by
  obtain ⟨b, hb, h1⟩ := h
  refine ⟨b * g, mul_mem hb hg, fun x y => ?_⟩
  rw [h1, show b * g * c' * (b * g)⁻¹ = b * (g * c' * g⁻¹) * b⁻¹ by
    simp only [mul_inv_rev, mul_assoc]]

theorem conj_mem_of_mem {g : Equiv.Perm X} (hg : g ∈ H) (hc : c ∈ H) : g * c * g⁻¹ ∈ H :=
  mul_mem (mul_mem hg hc) (inv_mem hg)

end Aligned

/-- The cyclic step for one group `H`: two full cycles `c` and `c'` of `N` points in `H`, `ℓ` the
largest prime of `N`. Some conjugation in `H` makes the orbits of the subgroup of order `ℓ` of
`⟨c'⟩` equal to those of the subgroup of order `ℓ` of `⟨c⟩`. -/
def StepIn {X : Type*} (N : ℕ) (H : Subgroup (Equiv.Perm X)) : Prop :=
  ∀ c ∈ H, ∀ c' ∈ H, IsFullCycle N c → IsFullCycle N c' → ∀ ℓ, IsMaxPrime ℓ N →
    Aligned H c c' (N / ℓ)

/-- **The cyclic step** (a hypothesis for general `N`): `StepIn N H` for every group `H` of
permutations of a finite set. -/
def CyclicStep (N : ℕ) : Prop :=
  ∀ (X : Type) [Finite X] (H : Subgroup (Equiv.Perm X)), StepIn N H

/-- A group of permutations that keep `S` acts on `S`. -/
def restrictHom {X : Type*} {S : X → Prop} (H : Subgroup (Equiv.Perm X))
    (hS : ∀ g ∈ H, ∀ x, S (g x) ↔ S x) : H →* Equiv.Perm {x // S x} where
  toFun g := g.1.subtypePerm (hS g.1 g.2)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The step on a part `S` of the points, for each subgroup of `H`. -/
def StepOn {X : Type*} (N : ℕ) (H : Subgroup (Equiv.Perm X)) (S : X → Prop) : Prop :=
  ∀ K ≤ H, ∀ c ∈ K, ∀ c' ∈ K, (∀ x y, S x → S y → c.SameCycle x y) →
    (∀ x y, S x → S y → c'.SameCycle x y) → (∀ x (k : ℕ), (c ^ k) x = x ↔ N ∣ k) →
    (∀ x (k : ℕ), (c' ^ k) x = x ↔ N ∣ k) → ∀ ℓ, IsMaxPrime ℓ N →
      ∃ h ∈ K, ∀ x y, S x → S y →
        ((c ^ (N / ℓ)).SameCycle x y ↔ ((h * c' * h⁻¹) ^ (N / ℓ)).SameCycle x y)

/-- The step on `S` is the step for the groups that the subgroups of `H` induce on `S`. -/
theorem stepOn_of_stepIn {X : Type*} {N : ℕ} {H : Subgroup (Equiv.Perm X)} {S : X → Prop}
    (hS : ∀ g ∈ H, ∀ x, S (g x) ↔ S x)
    (hN : ∀ K ≤ H, ∀ hK : ∀ g ∈ K, ∀ x, S (g x) ↔ S x,
      StepIn N ((⊤ : Subgroup K).map (restrictHom K hK))) : StepOn N H S := by
  intro K hKH c hc c' hc' ht ht' hf hf' ℓ hℓ
  have hK : ∀ g ∈ K, ∀ x, S (g x) ↔ S x := fun g hg => hS g (hKH hg)
  have key : ∀ (g : K) (x y : {x // S x}),
      (restrictHom K hK g).SameCycle x y ↔ g.1.SameCycle x.1 y.1 :=
    fun g _ _ => sameCycle_subtypePerm (h := hK g.1 g.2)
  have full : ∀ g : K, (∀ x y, S x → S y → g.1.SameCycle x y) →
      (∀ x (k : ℕ), (g.1 ^ k) x = x ↔ N ∣ k) → IsFullCycle N (restrictHom K hK g) := fun g h1 h3 =>
    ⟨fun x y => (key g x y).2 (h1 _ _ x.2 y.2), fun x k => by
      rw [← map_pow, Subtype.ext_iff]; exact h3 x.1 k⟩
  obtain ⟨_, ⟨h, -, rfl⟩, hh⟩ := hN K hKH hK _ (Subgroup.mem_map_of_mem _ trivial) _
    (Subgroup.mem_map_of_mem _ trivial) (full ⟨c, hc⟩ ht hf) (full ⟨c', hc'⟩ ht' hf') ℓ hℓ
  refine ⟨h.1, h.2, fun x y hx hy => ?_⟩
  have := hh ⟨x, hx⟩ ⟨y, hy⟩
  rwa [← map_mul, ← map_inv, ← map_mul, ← map_pow, ← map_pow, key, key] at this

/-! ### One part after the other -/

/-- **The step on each part.** `a` and `a'` have the same orbits, of `d` points, and `H` keeps each
of them. -/
theorem exists_step_parts {d : ℕ} {X : Type*} [Finite X] {H : Subgroup (Equiv.Perm X)}
    {a a' : Equiv.Perm X} (hd : ∀ t, StepOn d H (a.SameCycle t)) (ha : a ∈ H) (ha' : a' ∈ H)
    (hH : ∀ g ∈ H, ∀ x, a.SameCycle x (g x)) (hs : ∀ x y, a.SameCycle x y ↔ a'.SameCycle x y)
    (hf : ∀ x (k : ℕ), (a ^ k) x = x ↔ d ∣ k) (hf' : ∀ x (k : ℕ), (a' ^ k) x = x ↔ d ∣ k) {ℓ : ℕ}
    (hℓ : IsMaxPrime ℓ d) : Aligned H a a' (d / ℓ) := by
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
      obtain ⟨b, hb, h1⟩ := hd t0 K (fun g hg => hg.1) a haK ρ hρK
        (fun x y h1 h2 => h1.symm.trans h2)
        (fun x y h1 h2 => (hρs h hh _ _).1 (h1.symm.trans h2)) hf
        (fun x k => by rw [hρ, conj_pow_apply_eq_iff, hf']) ℓ hℓ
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

variable {X : Type*} [Finite X] {N : ℕ} {H : Subgroup (Equiv.Perm X)} {c c' : Equiv.Perm X}

/-- **The step inside the parts**: `H` keeps the partition in the orbits of `c ^ M`, whose size `d`
is a multiple of `ℓ`. -/
theorem exists_step_partwise_of_stepOn (h : IsFullCycle N c) (h' : IsFullCycle N c') (hc : c ∈ H)
    (hc' : c' ∈ H) {M d : ℕ} (hMd : M * d = N) (hM : M ≠ 0)
    (hd : ∀ t, ∀ K ≤ H, (∀ g ∈ K, ∀ x, (c ^ M).SameCycle x (g x)) →
      StepOn d K ((c ^ M).SameCycle t))
    (hs : ∀ x y, (c ^ M).SameCycle x y ↔ (c' ^ M).SameCycle x y) {ℓ : ℕ} (hℓ : IsMaxPrime ℓ d) :
    Aligned H c c' (N / ℓ) := by
  let K : Subgroup (Equiv.Perm X) :=
    { carrier := {g | g ∈ H ∧ ∀ x, (c ^ M).SameCycle x (g x)}
      one_mem' := ⟨one_mem _, fun x => SameCycle.refl _ x⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun x => (hb.2 x).trans (ha.2 (b x))⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun x => by simpa using (ha.2 (a⁻¹ x)).symm⟩ }
  obtain ⟨g, hg, h1⟩ := exists_step_parts (H := K) (a := c ^ M) (a' := c' ^ M)
    (fun t => hd t K (fun _ hg => hg.1) fun _ hg => hg.2)
    ⟨pow_mem hc M, fun x => ⟨1, by simp⟩⟩ ⟨pow_mem hc' M, fun x => (hs _ _).2 ⟨1, by simp⟩⟩
    (fun g hg => hg.2) hs (free_pow h.free hMd hM) (free_pow h'.free hMd hM) hℓ
  refine ⟨g, hg.1, fun x y => ?_⟩
  have e : M * (d / ℓ) = N / ℓ := by rw [← hMd, Nat.mul_div_assoc _ hℓ.dvd]
  have := h1 x y
  rwa [← conj_pow, ← pow_mul, ← pow_mul, e] at this

/-- `exists_step_partwise_of_stepOn`, given the step on `d` points for every group. -/
theorem exists_step_partwise {X : Type} [Finite X] {H : Subgroup (Equiv.Perm X)}
    {c c' : Equiv.Perm X} (h : IsFullCycle N c) (h' : IsFullCycle N c') (hc : c ∈ H)
    (hc' : c' ∈ H) {M d : ℕ} (hMd : M * d = N) (hM : M ≠ 0) (hd : CyclicStep d)
    (hs : ∀ x y, (c ^ M).SameCycle x y ↔ (c' ^ M).SameCycle x y) {ℓ : ℕ} (hℓ : IsMaxPrime ℓ d) :
    Aligned H c c' (N / ℓ) :=
  exists_step_partwise_of_stepOn h h' hc hc' hMd hM (fun _ _ _ hK => stepOn_of_stepIn
    (fun g hg x => ⟨fun h1 => h1.trans (hK g hg x).symm, fun h1 => h1.trans (hK g hg x)⟩)
    fun _ _ _ => hd _ _) hs hℓ

omit [Finite X] in
/-- **The step on the parts.** `H` keeps the partition in the orbits of `c ^ M`. The hypothesis is
the step for the group that `H` induces on the parts. -/
theorem exists_step_quotient (h : IsFullCycle N c) (h' : IsFullCycle N c') (hc : c ∈ H)
    (hc' : c' ∈ H) {M : ℕ} (hMN : M ∣ N)
    (hMs : StepIn M ((H.subgroupOf (orbKeep (c ^ M))).map (orbMap (c ^ M))))
    (hs : ∀ x y, (c ^ M).SameCycle x y ↔ (c' ^ M).SameCycle x y) (hH : H ≤ orbKeep (c ^ M))
    {ℓ : ℕ} (hℓ : IsMaxPrime ℓ M) : Aligned H c c' (M / ℓ) := by
  set a := c ^ M with ha
  obtain ⟨_, ⟨⟨g, hgK⟩, hg, rfl⟩, h1⟩ := hMs _
    (Subgroup.mem_map_of_mem _ (show (⟨c, hH hc⟩ : orbKeep a) ∈ H.subgroupOf _ from hc)) _
    (Subgroup.mem_map_of_mem _ (show (⟨c', hH hc'⟩ : orbKeep a) ∈ H.subgroupOf _ from hc'))
    (h.quotient hMN (a := a) (fun _ _ => Iff.rfl) (hH hc)) (h'.quotient hMN (a := a) hs (hH hc'))
    ℓ hℓ
  refine ⟨g, hg, fun x y => ?_⟩
  have h2 := h1 (Quotient.mk _ x) (Quotient.mk _ y)
  rw [sameCycle_orbMap (Nat.div_dvd_of_dvd hℓ.dvd) (fun _ _ => Iff.rfl)] at h2
  rw [h2, ← map_mul, ← map_inv, ← map_mul]
  refine sameCycle_orbMap (c := g * c' * g⁻¹) (Nat.div_dvd_of_dvd hℓ.dvd) (fun x y => ?_)
    (conj_mem_of_mem hgK (hH hc')) x y
  rw [conj_pow, sameCycle_conj, ← hs]
  exact inv_mem hgK x y

end OrbitCover.Squarefree
