module

public import TauCeti.Data.Nat.Factorial.Prime
public import TauCeti.GroupTheory.GroupAction.Primitive.Basic
public import TauCeti.GroupTheory.GroupAction.Primitive.MultipleTransitivity
public import TauCeti.GroupTheory.GroupAction.Regular.MultipleTransitivity
public import TauCeti.GroupTheory.Perm.Jordan
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.GroupTheory.GroupAction.Jordan
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.Transfer

/-!
# Transitive groups on `m` points with an element of prime order `ℓ`

Let `ℓ` be a prime and `m > ℓ`, such that each divisor of `m` other than `m` is less than `ℓ`. Let
`G` be a transitive group of permutations of `m` points with an element `v` of order `ℓ`. This is
the group that a symmetry group induces on one of `ℓ` blocks of `m` points (`BCIBlockStep.lean`).

* `G` is primitive (`isPreprimitive_of_orderOf`): a permutation of order `ℓ` that keeps fewer than
  `ℓ` parts, of fewer than `ℓ` points, is the identity (`eq_one_of_small_classes`).
* If `G` is 2-transitive and `m` is not a power of a prime, two elements `≠ 1` of `G` do not commute
  up to conjugation (`exists_not_commute_conj`).
* A normal subgroup `N ≠ 1` of `G` has all the elements of order `ℓ` of `G`, in each of two cases.
  If `G` contains the alternating group, because this one is simple
  (`mem_of_alternatingGroup_le`). If `ℓ ^ 2` does not divide the order of `G`, because `ℓ` divides
  the order of `N` (`dvd_card_of_normal`): otherwise, by Frattini's argument, an element of order
  `ℓ` permutes the orbits of a Sylow subgroup of `N`, which are few and small.
* `alternatingGroup_le_of_orderOf`: `G` contains the alternating group if `ℓ + 3 ≤ m < 2 ℓ`
  (H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, Theorem 13.9;
  `TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem`).
* If `ℓ ^ 2` does not divide the order of `G`, some element of `G` normalises `⟨v⟩` and does not
  commute with `v`, by Burnside's transfer theorem (`exists_normalizes_not_commute`).

No classification is used.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

variable {X : Type*} [Finite X] {ℓ : ℕ}

/-- A divisor of `m < 2 ℓ`, other than `m`, is less than `ℓ`. -/
theorem lt_of_dvd_of_lt_two_mul {m d : ℕ} (hm0 : m ≠ 0) (hm : m < 2 * ℓ) (hd : d ∣ m)
    (hne : d ≠ m) : d < ℓ := by
  obtain ⟨e, rfl⟩ := hd
  rcases e with _ | _ | e
  · simp at hm0
  · simp at hne
  · nlinarith

/-- On fewer than `2 ℓ` points, `ℓ ^ 2` does not divide the order of a group of permutations. -/
theorem not_sq_dvd_card (hℓ : ℓ.Prime) (hcard : Nat.card X < 2 * ℓ)
    (G : Subgroup (Equiv.Perm X)) : ¬ ℓ ^ 2 ∣ Nat.card G := fun h => by
  have := hℓ.sq_dvd_factorial_iff.mp
    (h.trans ((Subgroup.card_subgroup_dvd_card G).trans (by rw [Nat.card_perm])))
  omega

/-- On fewer than `ℓ ^ 2` points, a permutation whose order is a power of `ℓ` has order `1` or
`ℓ`. -/
theorem pow_eq_one_of_card_lt (hℓ : ℓ.Prime) (hcard : Nat.card X < ℓ ^ 2) {v : Equiv.Perm X}
    {k : ℕ} (hv : v ^ ℓ ^ k = 1) : v ^ ℓ = 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hP : IsPGroup ℓ (Subgroup.zpowers v) := by
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 (orderOf_dvd_of_pow_eq_one hv)
    exact IsPGroup.of_card (n := j) (by rw [Nat.card_zpowers, hj])
  classical
  have := Fintype.ofFinite X
  refine Equiv.ext fun x => ?_
  obtain ⟨n, hn⟩ := hP.card_orbit x
  have hle : ℓ ^ n < ℓ ^ 2 := (hn ▸ Finite.card_subtype_le _).trans_lt hcard
  have hn1 : n ≤ 1 := by have := (Nat.pow_lt_pow_iff_right hℓ.one_lt).1 hle; omega
  have h1 : Function.minimalPeriod (v • ·) x ∣ ℓ := by
    rw [MulAction.minimalPeriod_eq_card, ← Nat.card_eq_fintype_card, hn]
    exact (pow_dvd_pow ℓ hn1).trans (by simp)
  exact (MulAction.pow_smul_eq_iff_minimalPeriod_dvd (a := v) (b := x)).2 h1

omit [Finite X] in
theorem exists_moved {v : Equiv.Perm X} (hv : v ≠ 1) : ∃ y, v y ≠ y := by
  by_contra! h
  exact hv (Equiv.ext h)

theorem eq_one_of_card_lt (hℓ : ℓ.Prime) (h : Nat.card X < ℓ) {v : Equiv.Perm X}
    (hv : v ^ ℓ = 1) : v = 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  by_contra h1
  have h2 := orderOf_dvd_natCard v
  rw [orderOf_eq_prime hv h1, Nat.card_perm, hℓ.dvd_factorial] at h2
  omega

/-- **A permutation of order `ℓ` that keeps fewer than `ℓ` parts, of fewer than `ℓ` points, is the
identity.** -/
theorem eq_one_of_small_classes (hℓ : ℓ.Prime) {v : Equiv.Perm X} (hv : v ^ ℓ = 1) (E : Setoid X)
    (hE : ∀ x y, E x y ↔ E (v x) (v y)) {b : ℕ} (hb : ∀ x, b ≤ Nat.card {y // E x y})
    (hbm : Nat.card X < b * ℓ) (hs : ∀ x, Nat.card {y // E x y} < ℓ) : v = 1 := by
  classical
  have := Fintype.ofFinite (Quotient E)
  -- there are fewer than `ℓ` parts
  have hq : Nat.card (Quotient E) < ℓ := by
    refine lt_of_mul_lt_mul_left (lt_of_le_of_lt ?_ hbm) (Nat.zero_le b)
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk E)).symm, Nat.card_sigma,
      Nat.card_eq_fintype_card, mul_comm, ← smul_eq_mul, ← Finset.card_univ]
    refine Finset.card_nsmul_le_sum _ _ _ fun q _ => ?_
    induction q using Quotient.inductionOn with
    | h x => exact (hb x).trans (Nat.card_congr (Equiv.subtypeEquivRight fun y =>
        ⟨fun h => Quotient.sound (E.symm h), fun h => E.symm (Quotient.exact h)⟩)).le
  let q : Equiv.Perm (Quotient E) := Quotient.congr v hE
  have hqn : ∀ (n : ℕ) x, (q ^ n) (Quotient.mk E x) = Quotient.mk E ((v ^ n) x) := fun n x => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, ih]; rfl
  have hq1 : q = 1 := eq_one_of_card_lt hℓ hq (Equiv.ext fun y => by
    induction y using Quotient.inductionOn with
    | h x => rw [hqn, hv]; rfl)
  refine Equiv.ext fun x => ?_
  have hx : ∀ y, E (v y) y := fun y => Quotient.exact (Equiv.congr_fun hq1 (Quotient.mk E y))
  let r : Equiv.Perm {y // E x y} := v.subtypePerm fun y =>
    ⟨fun h => E.trans h (hx y), fun h => E.trans h (E.symm (hx y))⟩
  have hr : r = 1 := eq_one_of_card_lt hℓ (hs x) (by
    refine Equiv.ext fun y => Subtype.ext ?_
    rw [Equiv.Perm.subtypePerm_pow]
    exact Equiv.congr_fun hv y.1)
  exact congrArg Subtype.val (Equiv.congr_fun hr ⟨x, E.refl x⟩)

/-! ### Partitions -/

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

variable {G : Subgroup (Equiv.Perm X)} [MulAction.IsPretransitive G X]

/-- **Such a group is primitive.** -/
theorem isPreprimitive_of_orderOf (hℓ : ℓ.Prime)
    (hd : ∀ d, d ∣ Nat.card X → d ≠ Nat.card X → d < ℓ) {a : Equiv.Perm X} (haG : a ∈ G)
    (ha : orderOf a = ℓ) : MulAction.IsPreprimitive G X := by
  by_contra hP
  obtain ⟨E, hE, ⟨x, y, hxy, h1⟩, x', y', h2⟩ := exists_setoid_of_not_isPreprimitive hP
  -- the parts have the same number `d` of points, a divisor of the number of points
  have hc : ∀ z, Nat.card {y // E x y} = Nat.card {y // E z y} := fun z => by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x z
    exact Nat.card_congr (g.1.subtypeEquiv fun y => hE g.1 g.2 x y)
  have hB : MulAction.IsBlock G {y | E x y} := by
    refine MulAction.isBlock_iff_smul_eq_of_nonempty.2 fun g ⟨z, ⟨w, hw, hwz⟩, hz⟩ => ?_
    have hgx : ∀ t, E x t ↔ E x (g.1 t) := fun t => by
      have h3 : E (g.1 x) x := E.trans ((hE g.1 g.2 x w).1 hw)
        (E.trans (by change E (g.1 w) z; rw [← hwz]; exact E.refl _) (E.symm hz))
      exact (hE g.1 g.2 x t).trans ⟨E.trans (E.symm h3), E.trans h3⟩
    ext t
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    exact (hgx _).trans (by
      rw [show g.1 (g⁻¹ • t) = t from smul_inv_smul g t]; exact Iff.rfl)
  have hdvd : Nat.card {y // E x y} ∣ Nat.card X := hB.ncard_dvd_card ⟨x, E.refl x⟩
  have hne : Nat.card {y // E x y} ≠ Nat.card X := fun h => by
    rw [hc x'] at h
    have h3 : {y | E x' y} = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by
      rw [Set.ncard_univ, ← h]; rfl)
    exact h2 (h3 ▸ Set.mem_univ y' : y' ∈ {y | E x' y})
  have h1' : 1 < Nat.card {y // E x y} := by
    have : Nontrivial {y // E x y} := ⟨⟨x, E.refl x⟩, ⟨y, h1⟩, fun h =>
      hxy (congrArg Subtype.val h)⟩
    exact Finite.one_lt_card
  obtain ⟨e, he⟩ := hdvd
  have hX : 0 < Nat.card X := Nat.card_pos_iff.2 ⟨⟨x⟩, inferInstance⟩
  have he' : e < ℓ := hd e ⟨_, he.trans (mul_comm _ _)⟩ fun h => by
    rw [← h] at he hX; nlinarith
  have h4 := eq_one_of_small_classes hℓ (ha ▸ pow_orderOf_eq_one a) E (hE a haG)
    (fun z => (hc z).le) (by rw [he]; exact Nat.mul_lt_mul_of_pos_left he' (by omega))
    (fun z => hc z ▸ hd _ ⟨e, he⟩ hne)
  rw [h4, orderOf_one] at ha
  exact hℓ.one_lt.ne ha

omit [Finite X] [MulAction.IsPretransitive G X] in
/-- An element of order `ℓ` is one cycle, of length `ℓ`. -/
theorem isCycle_of_orderOf [Fintype X] [DecidableEq X] (hℓ : ℓ.Prime) (h2 : Nat.card X < 2 * ℓ)
    {v : Equiv.Perm X} (hv : orderOf v = ℓ) : v.IsCycle ∧ v.supportFinset.card = ℓ := by
  rw [Nat.card_eq_fintype_card] at h2
  have h : v.IsCycle := isCycle_of_prime_order' (hv ▸ hℓ) (by omega)
  exact ⟨h, by rw [← h.orderOf, hv]⟩

omit [MulAction.IsPretransitive G X] in
/-- **Two elements `≠ 1` do not commute up to conjugation**, in a 2-transitive group whose degree is
not a power of a prime. -/
theorem exists_not_commute_conj [MulAction.IsMultiplyPretransitive G X 2] [Nonempty X]
    (hX : ¬ IsPrimePow (Nat.card X)) (hX1 : 1 < Nat.card X) {x y : G} (hx : x ≠ 1) (hy : y ≠ 1) :
    ∃ g : G, ¬ Commute x (g * y * g⁻¹) := by
  by_contra! hcon
  set N := Subgroup.normalClosure ({y} : Set G) with hNdef
  have hN : N ≠ ⊥ := fun h => hy (by
    have : y ∈ N := Subgroup.subset_normalClosure rfl
    rwa [h, Subgroup.mem_bot] at this)
  -- `x` is in the centraliser `C` of `N`
  set C := Subgroup.centralizer (N : Set G) with hCdef
  have hxC : x ∈ C := by
    have h1 : N ≤ Subgroup.centralizer {x} := by
      rw [hNdef, Subgroup.normalClosure, Subgroup.closure_le]
      intro z hz
      obtain ⟨_, rfl, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hz
      obtain ⟨g, rfl⟩ := isConj_iff.1 hc
      exact Subgroup.mem_centralizer_singleton_iff.2 (hcon g).symm.eq
    exact Subgroup.mem_centralizer_iff.2 fun n hn =>
      Subgroup.mem_centralizer_singleton_iff.1 (h1 hn)
  have hC : C ≠ ⊥ := fun h => hx (by rwa [h, Subgroup.mem_bot] at hxC)
  have hCN : C ≤ N :=
    Subgroup.centralizer_le_self_of_normal_of_isMultiplyPretransitive_two (Ω := X) N hN
  have : IsMulCommutative C := ⟨⟨fun a b => Subtype.ext
    ((Subgroup.mem_centralizer_iff.1 a.2 b.1 (hCN b.2)).symm)⟩⟩
  have hcan : IsCancelSMul C X := (C.isCancelSMul_iff_isMulCommutative_of_normal).2 this
  obtain ⟨-, -, p, hp, -, d, hd⟩ := C.exists_prime_pow_eq_one_of_normal_of_ne_bot (Ω := X) hC
  refine hX (hd ▸ hp.isPrimePow.pow fun h => ?_)
  rw [hd, h, pow_zero] at hX1
  exact lt_irrefl 1 hX1

/-! ### Normal subgroups -/

omit [MulAction.IsPretransitive G X] in
/-- **The order of a normal subgroup `≠ 1` is a multiple of `ℓ`**, for a prime divisor `p` of the
number `m` of points with `m < p ℓ`, if a power of `p` less than `m` is less than `ℓ`. -/
theorem dvd_card_of_normal [MulAction.IsPreprimitive G X] (hℓ : ℓ.Prime) (hG : ℓ ∣ Nat.card G)
    (hX : ¬ IsPrimePow (Nat.card X)) {p : ℕ} (hp : p.Prime) (hpX : p ∣ Nat.card X)
    (h1 : Nat.card X < p * ℓ) (h2 : ∀ b, p ^ b < Nat.card X → p ^ b < ℓ) (N : Subgroup G)
    [N.Normal] (hN : N ≠ ⊥) : ℓ ∣ Nat.card N := by
  by_contra hd
  have : Fact p.Prime := ⟨hp⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hNt : MulAction.IsPretransitive N X :=
    MulAction.IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot N hN
  -- Frattini's argument: some `a` of order `ℓ` normalises a Sylow `p`-subgroup of `N`
  let S : Sylow p N := default
  set T : Subgroup G := (S : Subgroup N).map N.subtype with hT
  set R := Subgroup.normalizer (T : Set G) with hR
  have h3 : ℓ ∣ Nat.card R := by
    have h4 : N.index = N.relIndex R := by
      rw [← Subgroup.relIndex_sup_right, hR, hT, S.normalizer_sup_eq_top,
        Subgroup.relIndex_top_right]
    rw [← N.card_mul_index, hℓ.dvd_mul, h4] at hG
    exact (hG.resolve_left hd).trans (Subgroup.relIndex_dvd_card _ _)
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' ℓ h3
  have ha' : orderOf (a.1.1 : Equiv.Perm X) = ℓ := by
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, ha]
  have hTp : IsPGroup p T := IsPGroup.map S.isPGroup _
  have hiff : ∀ x y, MulAction.orbitRel T X x y ↔ y ∈ MulAction.orbit T x := fun x y =>
    MulAction.orbitRel_apply.trans MulAction.mem_orbit_symm
  -- the sizes of the orbits
  have hs : ∀ x, p ≤ Nat.card {y // MulAction.orbitRel T X x y} ∧
      Nat.card {y // MulAction.orbitRel T X x y} < ℓ := by
    intro x
    have e : Nat.card {y // MulAction.orbitRel T X x y} = Nat.card (MulAction.orbit T x) :=
      Nat.card_congr (Equiv.subtypeEquivRight (hiff x))
    obtain ⟨n, hn⟩ := hTp.card_orbit x
    rw [e, hn]
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [pow_zero, Nat.card_eq_one_iff_unique] at hn
      have h4 : (S : Subgroup N) ≤ MulAction.stabilizer N x := fun g hg =>
        congrArg Subtype.val (hn.1.elim ⟨g.1 • x, ⟨⟨g.1, Subgroup.mem_map_of_mem _ hg⟩, rfl⟩⟩
          ⟨x, MulAction.mem_orbit_self x⟩)
      refine S.not_dvd_index (hpX.trans ?_)
      rw [← MulAction.index_stabilizer_of_transitive N x]
      exact Subgroup.index_dvd_of_le h4
    refine ⟨Nat.le_self_pow hn0 p,
      h2 n (lt_of_le_of_ne (hn ▸ Finite.card_subtype_le _) fun h => ?_)⟩
    exact hX (h ▸ hp.isPrimePow.pow hn0)
  have h4 : ∀ (g : R) x y, y ∈ MulAction.orbit T x → g.1.1 y ∈ MulAction.orbit T (g.1.1 x) := by
    rintro g x _ ⟨t, rfl⟩
    refine ⟨⟨g.1 * t.1 * g.1⁻¹, (Subgroup.mem_normalizer_iff.1 g.2 t.1).1 t.2⟩, ?_⟩
    change (g.1.1 * t.1.1 * g.1.1⁻¹) (g.1.1 x) = g.1.1 (t.1.1 x)
    simp
  have h5 := eq_one_of_small_classes hℓ (ha' ▸ pow_orderOf_eq_one a.1.1) (MulAction.orbitRel T X)
    (fun x y => by
      rw [hiff, hiff]
      refine ⟨h4 a x y, fun h => ?_⟩
      simpa using h4 a⁻¹ _ _ h) (fun x => (hs x).1) h1 fun x => (hs x).2
  rw [h5, orderOf_one] at ha'
  exact hℓ.one_lt.ne ha'

omit [Finite X] [MulAction.IsPretransitive G X] in
/-- If `ℓ ^ 2` does not divide the order of `G`, a normal subgroup whose order is a multiple of `ℓ`
has all the elements of order `ℓ`. -/
theorem mem_of_dvd_card (hℓ : ℓ.Prime) (hG : ¬ ℓ ^ 2 ∣ Nat.card G) (N : Subgroup G) [N.Normal]
    (hd : ℓ ∣ Nat.card N) {v : G} (hv : v ^ ℓ = 1) : v ∈ N := by
  have hi : ¬ ℓ ∣ N.index := fun h => hG (by
    rw [← N.card_mul_index, sq]; exact mul_dvd_mul hd h)
  rw [← QuotientGroup.eq_one_iff, ← orderOf_eq_one_iff]
  have h4 : orderOf (v : G ⧸ N) ∣ ℓ := orderOf_dvd_of_pow_eq_one (by
    rw [← QuotientGroup.mk_pow, hv, QuotientGroup.mk_one])
  exact ((Nat.dvd_prime hℓ).1 h4).resolve_right fun h =>
    hi (h ▸ orderOf_dvd_natCard (v : G ⧸ N))

/-- **An element that normalises `⟨v⟩` and does not commute with `v`**, by Burnside's transfer
theorem, if `v` is in each normal subgroup `≠ 1`. -/
theorem exists_normalizes_not_commute (hℓ : ℓ.Prime) (hG : ¬ ℓ ^ 2 ∣ Nat.card G)
    (h1 : ℓ < Nat.card X) {v : Equiv.Perm X} (hvG : v ∈ G) (hv : orderOf v = ℓ)
    (h : ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → ⟨v, hvG⟩ ∈ N) :
    ∃ m ∈ G, m * v * m⁻¹ ∈ Subgroup.zpowers v ∧ ¬ Commute m v := by
  by_contra! hcon
  have : Fact ℓ.Prime := ⟨hℓ⟩
  set a : G := ⟨v, hvG⟩ with ha
  have hao : orderOf a = ℓ := by rw [ha, Subgroup.orderOf_mk, hv]
  have hcV : Nat.card (Subgroup.zpowers a) = ℓ := by rw [Nat.card_zpowers, hao]
  have hpV : IsPGroup ℓ (Subgroup.zpowers a) := IsPGroup.of_card (n := 1) (by rw [hcV, pow_one])
  let P : Sylow ℓ G := hpV.toSylow fun h => hG (by
    rw [← (Subgroup.zpowers a).card_mul_index, hcV, sq]; exact mul_dvd_mul_left _ h)
  have hP : Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G) := by
    intro m hm
    obtain ⟨i, hi⟩ : m * a * m⁻¹ ∈ Subgroup.zpowers a :=
      (Subgroup.mem_normalizer_iff.1 hm a).1 (Subgroup.mem_zpowers a)
    have h4 : Commute m a := Subtype.ext
      (hcon m.1 m.2 ⟨i, by simpa [ha] using congrArg Subtype.val hi⟩).eq
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨j, rfl⟩
    exact ((h4.zpow_right j).eq).symm
  have hdvd : Nat.card X ∣ Nat.card G := by
    obtain ⟨x⟩ : Nonempty X := (Nat.card_pos_iff.1 (by omega : 0 < Nat.card X)).1
    rw [← MulAction.index_stabilizer_of_transitive G x]
    exact Subgroup.index_dvd_card _
  refine MonoidHom.not_dvd_card_ker_transferSylow P hP
    (hao.symm.dvd.trans <| Subgroup.orderOf_dvd_natCard _ (h _ fun hbot => ?_))
  have h5 := (MonoidHom.ker_transferSylow_isComplement' P hP).card_mul_card
  rw [hbot, Subgroup.card_bot, one_mul] at h5
  have h6 : Nat.card (P : Subgroup G) = ℓ := hcV
  have h7 := Nat.le_of_dvd hℓ.pos (h6 ▸ h5 ▸ hdvd)
  omega

/-! ### Large blocks -/

section Large

variable {X : Type*} [Fintype X] [DecidableEq X] {G : Subgroup (Equiv.Perm X)}

/-- Only the identity commutes with the alternating group of four points or more. -/
theorem eq_one_of_commute_alternating (h4 : 4 ≤ Nat.card X) {x : Equiv.Perm X}
    (h : ∀ a ∈ alternatingGroup X, Commute x a) : x = 1 := by
  rw [Nat.card_eq_fintype_card] at h4
  by_contra hx
  obtain ⟨p, hp⟩ := exists_moved hx
  -- two more points
  have h1 : (({p, x p} : Finset X)ᶜ).card ≥ 2 := by
    have := Finset.card_le_two (a := p) (b := x p)
    rw [Finset.card_compl]
    omega
  obtain ⟨q, hq, r, hr, hqr⟩ := Finset.one_lt_card.1 h1
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hq hr
  -- the 3-cycle on `x p`, `q`, `r` fixes `p` and moves `x p`
  have h2 : Equiv.swap (x p) q * Equiv.swap (x p) r ∈ alternatingGroup X := by
    rw [mem_alternatingGroup, map_mul, sign_swap (Ne.symm hq.2), sign_swap (Ne.symm hr.2)]
    decide
  have h3 := congrArg (fun f : Equiv.Perm X => f p) (h _ h2).eq
  simp only [Equiv.Perm.mul_apply] at h3
  rw [Equiv.swap_apply_of_ne_of_ne hp.symm (Ne.symm hr.1),
    Equiv.swap_apply_of_ne_of_ne hp.symm (Ne.symm hq.1), Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hr.2 (Ne.symm hqr)] at h3
  exact hr.2 h3.symm

/-- **Such a group contains the alternating group**, for `ℓ + 3 ≤ m`. -/
theorem alternatingGroup_le_of_orderOf [MulAction.IsPretransitive G X] (hℓ : ℓ.Prime)
    (h3 : ℓ + 3 ≤ Nat.card X) (h2 : Nat.card X < 2 * ℓ) {a : Equiv.Perm X} (haG : a ∈ G)
    (ha : orderOf a = ℓ) : alternatingGroup X ≤ G := by
  obtain ⟨hcyc, hs⟩ := isCycle_of_orderOf hℓ h2 ha
  exact TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem
    (isPreprimitive_of_orderOf hℓ (fun _ => lt_of_dvd_of_lt_two_mul (by omega) h2) haG ha) hℓ h3
    hcyc hs haG

/-- **A normal subgroup `≠ 1` contains the alternating group.** -/
theorem alternatingGroup_le_of_normal (h5 : 5 ≤ Nat.card X) (hA : alternatingGroup X ≤ G)
    (N : Subgroup G) [hN : N.Normal] (hN1 : N ≠ ⊥) : alternatingGroup X ≤ N.map G.subtype := by
  have : IsSimpleGroup (alternatingGroup X) := alternatingGroup.isSimpleGroup h5
  obtain ⟨⟨x, hx⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hN1
  have hx1' : x.1 ≠ 1 := fun h => hx1 (Subtype.ext (Subtype.ext h))
  -- a commutator of `x` with an even permutation
  obtain ⟨a, ha, hxa⟩ : ∃ a ∈ alternatingGroup X, ¬ Commute x.1 a := by
    by_contra! h
    exact hx1' (eq_one_of_commute_alternating (by omega) h)
  let M : Subgroup (alternatingGroup X) := (N.map G.subtype).subgroupOf (alternatingGroup X)
  have hM : M.Normal := ⟨by
    rintro b ⟨n, hn, hb⟩ g
    exact ⟨⟨g.1, hA g.2⟩ * n * ⟨g.1, hA g.2⟩⁻¹, hN.conj_mem n hn _, by
      simpa using hb⟩⟩
  have hM1 : M ≠ ⊥ := fun h => by
    have h1 : x.1 * a * x.1⁻¹ * a⁻¹ ∈ alternatingGroup X := by
      rw [mem_alternatingGroup] at ha ⊢
      simp [ha]
    have h2 : (⟨_, h1⟩ : alternatingGroup X) ∈ M := by
      refine ⟨x * (⟨a, hA ha⟩ * x⁻¹ * ⟨a, hA ha⟩⁻¹),
        N.mul_mem hx (hN.conj_mem _ (N.inv_mem hx) _), ?_⟩
      simp [mul_assoc]
    rw [h, Subgroup.mem_bot] at h2
    have h3 := congrArg Subtype.val h2
    exact hxa (mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h3))
  have hMt : M = ⊤ := hM.eq_bot_or_eq_top.resolve_left hM1
  intro b hb
  have : (⟨b, hb⟩ : alternatingGroup X) ∈ M := hMt ▸ Subgroup.mem_top _
  exact this

/-- An element of odd order is an even permutation. -/
theorem mem_alternatingGroup_of_pow_eq_one {v : Equiv.Perm X}
    (hℓ : Odd ℓ) (hv : v ^ ℓ = 1) : v ∈ alternatingGroup X := by
  rw [mem_alternatingGroup]
  refine (Int.units_eq_one_or (sign v)).resolve_right fun h => ?_
  have h1 := congrArg sign hv
  rw [map_pow, h, map_one, hℓ.neg_one_pow] at h1
  exact absurd h1 (by decide)

/-- If `G` contains the alternating group, a normal subgroup `≠ 1` has all the elements of odd
order. -/
theorem mem_of_alternatingGroup_le (h5 : 5 ≤ Nat.card X) (hA : alternatingGroup X ≤ G)
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) (hℓ : Odd ℓ) {v : G} (hv : v ^ ℓ = 1) : v ∈ N := by
  obtain ⟨n, hn, e⟩ := alternatingGroup_le_of_normal h5 hA N hN
    (mem_alternatingGroup_of_pow_eq_one hℓ (congrArg Subtype.val hv))
  exact Subtype.ext e ▸ hn

end Large

/-! ### The permutations that commute with `v`, on `ℓ + 1` or `ℓ + 2` points -/

section Centralizer

variable {X : Type*} [Finite X] {v : Equiv.Perm X}

omit [Finite X] in
/-- A permutation that commutes with a cycle is a power of it on the points that the cycle
moves. -/
theorem exists_zpow_eq_of_commute [Fintype X] [DecidableEq X] {c : Equiv.Perm X} (hv : v.IsCycle)
    (h : Commute c v) : ∃ i : ℤ, ∀ x, v x ≠ x → (c * (v ^ i)⁻¹) x = x := by
  obtain ⟨hc, i, hi⟩ := hv.commute_iff.1 h
  refine ⟨i, fun x hx => ?_⟩
  have h1 : v ((v ^ i)⁻¹ x) ≠ (v ^ i)⁻¹ x := fun h1 => hx (by
    rw [← zpow_neg, ← Equiv.Perm.mul_apply, ← ((Commute.refl v).zpow_left (-i)).eq,
      Equiv.Perm.mul_apply, EmbeddingLike.apply_eq_iff_eq] at h1
    exact h1)
  have h2 := congrArg (fun g : Equiv.Perm X => g ((v ^ i)⁻¹ x)) hi
  simp only [ofSubtype_apply_of_mem _ (mem_supportFinset_iff.2 h1), subtypePerm_apply] at h2
  rw [Equiv.Perm.mul_apply, ← h2, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

/-- On `ℓ + 1` points, a permutation that commutes with one of order `ℓ` is a power of it. -/
theorem mem_zpowers_of_commute (hℓ : ℓ.Prime) (hcard : Nat.card X = ℓ + 1) (hv : orderOf v = ℓ)
    {c : Equiv.Perm X} (h : Commute c v) : c ∈ Subgroup.zpowers v := by
  classical
  have := Fintype.ofFinite X
  have h2 := hℓ.two_le
  obtain ⟨hcyc, hs⟩ := isCycle_of_orderOf hℓ (by omega) hv
  obtain ⟨i, hi⟩ := exists_zpow_eq_of_commute hcyc h
  refine ⟨i, (mul_inv_eq_one.1 (card_supportFinset_le_one.1 ?_)).symm⟩
  calc _ ≤ (v.supportFinsetᶜ).card := Finset.card_le_card fun x hx => by
        rw [Finset.mem_compl, mem_supportFinset_iff]
        exact fun hvx => mem_supportFinset_iff.1 hx (hi x hvx)
    _ ≤ 1 := by rw [Finset.card_compl, ← Nat.card_eq_fintype_card]; omega

/-- An element of order `ℓ` on `ℓ + 1` or `ℓ + 2` points fixes one or two points. -/
theorem exists_fixed (hℓ : ℓ.Prime) (h1 : ℓ < Nat.card X) (h2 : Nat.card X < 2 * ℓ)
    (h3 : Nat.card X ≤ ℓ + 2) (hv : orderOf v = ℓ) : ∃ p q, ∀ x, v x = x ↔ x = p ∨ x = q := by
  classical
  have := Fintype.ofFinite X
  have hs := (isCycle_of_orderOf hℓ h2 hv).2
  rw [Nat.card_eq_fintype_card] at h1 h3
  have hc := Finset.card_compl v.supportFinset
  have key : ∀ y, y ∈ v.supportFinsetᶜ ↔ v y = y := fun y => by simp
  simp only [← key]
  rcases (by omega : (v.supportFinsetᶜ).card = 1 ∨ (v.supportFinsetᶜ).card = 2) with h | h
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h
    exact ⟨p, p, fun x => by rw [hp]; simp⟩
  · obtain ⟨p, q, -, hp⟩ := Finset.card_eq_two.1 h
    exact ⟨p, q, fun x => by rw [hp]; simp⟩

/-- **Two permutations that commute with `v` and are not powers of `v`: their product is a power of
`v`.** Each one is a power of `v` times the exchange of the two points that `v` fixes. -/
theorem mul_mem_zpowers_of_commute (hℓ : ℓ.Prime) (h1 : ℓ < Nat.card X) (h2 : Nat.card X < 2 * ℓ)
    (h3 : Nat.card X ≤ ℓ + 2) (hv : orderOf v = ℓ) {c c' : Equiv.Perm X} (h : Commute c v)
    (h' : Commute c' v) (hc : c ∉ Subgroup.zpowers v) (hc' : c' ∉ Subgroup.zpowers v) :
    c * c' ∈ Subgroup.zpowers v := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨p, q, hfix⟩ := exists_fixed hℓ h1 h2 h3 hv
  have key : ∀ {c : Equiv.Perm X}, Commute c v → c ∉ Subgroup.zpowers v →
      ∃ i : ℤ, c = Equiv.swap p q * v ^ i := by
    intro c h hc
    obtain ⟨i, hi⟩ := exists_zpow_eq_of_commute (isCycle_of_orderOf hℓ h2 hv).1 h
    refine ⟨i, mul_inv_eq_iff_eq_mul.1 ?_⟩
    set t := c * (v ^ i)⁻¹ with ht
    have htv : Commute t v := h.mul_left ((Commute.refl v).zpow_left i).inv_left
    have hcf : ∀ y, v y = y → t y = p ∨ t y = q := fun y hy => (hfix _).1 (by
      rw [← Equiv.Perm.mul_apply, ← htv.eq, Equiv.Perm.mul_apply, hy])
    have hp := hcf p ((hfix p).2 (.inl rfl))
    have hq := hcf q ((hfix q).2 (.inr rfl))
    have hne : t p = t q → p = q := fun h => t.injective h
    have hpq : t p = q ∧ t q = p := by
      by_cases h4 : t p = p ∧ t q = q
      · refine (hc ⟨i, (mul_inv_eq_one.1 (Equiv.ext fun x => ?_ : t = 1)).symm⟩).elim
        by_cases hx : v x = x
        · rcases (hfix x).1 hx with rfl | rfl
          exacts [h4.1, h4.2]
        · exact hi x hx
      · clear hi ht
        clear_value t
        rcases hp with hp | hp <;> rcases hq with hq | hq <;> simp_all
    refine Equiv.ext fun x => ?_
    by_cases hx : v x = x
    · rcases (hfix x).1 hx with rfl | rfl
      · rw [hpq.1, Equiv.swap_apply_left]
      · rw [hpq.2, Equiv.swap_apply_right]
    · rw [hi x hx, Equiv.swap_apply_of_ne_of_ne (fun h => hx ((hfix x).2 (.inl h)))
        fun h => hx ((hfix x).2 (.inr h))]
  obtain ⟨i, rfl⟩ := key h hc
  obtain ⟨j, rfl⟩ := key h' hc'
  have hs : Commute (v ^ i) (Equiv.swap p q) := by
    have := (h.mul_left ((Commute.refl v).zpow_left i).inv_left)
    rw [mul_inv_cancel_right] at this
    exact (this.zpow_right i).symm
  exact ⟨i + j, by
    change v ^ (i + j) = _
    rw [mul_assoc, ← mul_assoc (v ^ i), hs.eq, mul_assoc, ← mul_assoc, Equiv.swap_mul_self, one_mul,
      zpow_add]⟩

end Centralizer

end OrbitCover.Squarefree
