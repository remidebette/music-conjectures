module

public import TauCeti.GroupTheory.GroupAction.Simple.PrimeSucc
public import TauCeti.GroupTheory.GroupAction.MultipleTransitivity
public import TauCeti.GroupTheory.GroupAction.Primitive.MultipleTransitivity
public import TauCeti.GroupTheory.GroupAction.Regular.MultipleTransitivity
public import TauCeti.GroupTheory.Perm.Jordan
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.GroupTheory.GroupAction.Jordan
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.Transfer

/-!
# Transitive groups on fewer than `2 ℓ` points with an element of prime order `ℓ`

Let `ℓ` be a prime and `ℓ < m < 2 ℓ`, and let `G` be a transitive group of permutations of `m`
points with an element `v` of order `ℓ`. This is the group that a symmetry group induces on one of
`ℓ` blocks of `m` points (`BCIBlockStep.lean`). The element `v` is one cycle of length `ℓ`, so:

* `G` is primitive, and 2-transitive (`two_pretransitive_of_orderOf`), by a theorem of Jordan
  (H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, Theorem 13.2;
  `MulAction.IsPreprimitive.isMultiplyPreprimitive`);
* if `m` is not a power of a prime, two elements `≠ 1` of `G` do not commute up to conjugation
  (`exists_not_commute_conj`).

The step on blocks also needs that `ℓ` divides the order of each normal subgroup `≠ 1` of `G`
(`NormalDvd ℓ m`). Then such a subgroup has all the elements of `G` of order `ℓ`
(`NormalDvd.mem_of_pow_eq_one`), and some element of `G` normalises `⟨v⟩` and does not commute with
`v`, by Burnside's transfer theorem (`NormalDvd.exists_normalizes_not_commute`). It holds

* for `m = ℓ + 1` not a power of a prime (`normalDvd_succ`, a theorem of Tau Ceti);
* for `m = ℓ + 2` if neither `ℓ + 1` nor `ℓ + 2` is a power of a prime (`normalDvd_addTwo`);
* for `ℓ + 3 ≤ m`, where `G` contains the alternating group (`normalDvd_of_large`; Wielandt,
  Theorem 13.9; `TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem`).

No classification is used.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

/-- A number `≥ 2` that is not a power of a prime has two prime divisors. -/
theorem exists_primes_dvd {n : ℕ} (h2 : 2 ≤ n) (h : ¬ IsPrimePow n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ n ∧ r ∣ n := by
  obtain ⟨q, hq, r, hr, hqr⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le h2).1 h
  exact ⟨q, r, Nat.prime_of_mem_primeFactors hq, Nat.prime_of_mem_primeFactors hr, hqr,
    Nat.dvd_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hr⟩

variable {X : Type*} [Finite X] {ℓ : ℕ}

/-- On fewer than `2 ℓ` points, `ℓ ^ 2` does not divide the order of a group of permutations. -/
theorem not_sq_dvd_card (hℓ : ℓ.Prime) (hcard : Nat.card X < 2 * ℓ)
    (G : Subgroup (Equiv.Perm X)) : ¬ ℓ ^ 2 ∣ Nat.card G := fun h => by
  have := hℓ.sq_dvd_factorial_iff.mp
    (h.trans ((Subgroup.card_subgroup_dvd_card G).trans (by rw [Nat.card_perm])))
  omega

/-- On fewer than `2 ℓ` points, a permutation whose order is a power of `ℓ` has order `1` or
`ℓ`. -/
theorem pow_eq_one_of_card_lt (hℓ : ℓ.Prime) (hcard : Nat.card X < 2 * ℓ) {v : Equiv.Perm X}
    {k : ℕ} (hv : v ^ ℓ ^ k = 1) : v ^ ℓ = 1 := by
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 (orderOf_dvd_of_pow_eq_one hv)
  have h1 := not_sq_dvd_card hℓ hcard (Subgroup.zpowers v)
  rw [Nat.card_zpowers, hj, Nat.pow_dvd_pow_iff_le_right hℓ.one_lt] at h1
  exact orderOf_dvd_iff_pow_eq_one.1 (hj ▸ (pow_dvd_pow ℓ (by omega : j ≤ 1)).trans (by simp))

omit [Finite X] in
theorem exists_moved {v : Equiv.Perm X} (hv : v ≠ 1) : ∃ y, v y ≠ y := by
  by_contra! h
  exact hv (Equiv.ext h)

variable {G : Subgroup (Equiv.Perm X)} [MulAction.IsPretransitive G X]

/-- **Such a group is primitive.** -/
theorem isPreprimitive_of_orderOf (hℓ : ℓ.Prime) (h2 : Nat.card X < 2 * ℓ) {a : Equiv.Perm X}
    (haG : a ∈ G) (ha : orderOf a = ℓ) :
    MulAction.IsPreprimitive G X := by
  -- the cycle has more than half of the points, and `⟨a⟩` is primitive on them
  obtain ⟨y, hy⟩ := exists_moved (v := a) (by
    rintro rfl; rw [orderOf_one] at ha; exact hℓ.one_lt.ne ha)
  set Z := Subgroup.zpowers a with hZ
  have hZG : Z ≤ G := Subgroup.zpowers_le.2 haG
  have hc : Nat.card (MulAction.orbit Z y) = ℓ := by
    have h1 : Nat.card (MulAction.orbit Z y) ∣ ℓ := by
      have h2 := Subgroup.index_dvd_card (MulAction.stabilizer Z y)
      rwa [MulAction.index_stabilizer, ← Nat.card_coe_set_eq, Nat.card_zpowers, ha] at h2
    refine ((Nat.dvd_prime hℓ).1 h1).resolve_left fun h2 => hy ?_
    rw [Nat.card_eq_one_iff_unique] at h2
    exact congrArg Subtype.val (h2.1.elim
      ⟨a y, ⟨⟨a, Subgroup.mem_zpowers a⟩, rfl⟩⟩ ⟨y, MulAction.mem_orbit_self y⟩)
  have hO : MulAction.IsPreprimitive Z (MulAction.orbit Z y) :=
    MulAction.IsPreprimitive.of_prime_card (hc ▸ hℓ)
  let f : MulAction.orbit Z y →ₑ[Subgroup.inclusion hZG] X :=
    { toFun := Subtype.val
      map_smul' := fun _ _ => rfl }
  refine MulAction.IsPreprimitive.of_card_lt (f := f) ?_
  change Nat.card X < 2 * (Set.range (Subtype.val : MulAction.orbit Z y → X)).ncard
  rwa [Subtype.range_coe, ← Nat.card_coe_set_eq, hc]

omit [Finite X] in
/-- An element of order `ℓ` is one cycle, of length `ℓ`. -/
theorem isCycle_of_orderOf [Fintype X] [DecidableEq X] (hℓ : ℓ.Prime) (h2 : Nat.card X < 2 * ℓ)
    {v : Equiv.Perm X} (hv : orderOf v = ℓ) : v.IsCycle ∧ v.supportFinset.card = ℓ := by
  rw [Nat.card_eq_fintype_card] at h2
  have h : v.IsCycle := isCycle_of_prime_order' (hv ▸ hℓ) (by omega)
  exact ⟨h, by rw [← h.orderOf, hv]⟩

/-- **Such a group is `(m - ℓ + 1)`-transitive.** -/
theorem isMultiplyPretransitive_of_orderOf (hℓ : ℓ.Prime) {n : ℕ} (hm : Nat.card X = ℓ + n + 1)
    (h2 : Nat.card X < 2 * ℓ) {v : Equiv.Perm X} (hvG : v ∈ G) (hv : orderOf v = ℓ) :
    MulAction.IsMultiplyPretransitive G X (n + 2) := by
  classical
  have := Fintype.ofFinite X
  have hF := Nat.card_eq_fintype_card (α := X)
  obtain ⟨hcyc, hsupp⟩ := isCycle_of_orderOf hℓ h2 hv
  have := isPretransitive_of_isCycle_mem hcyc hvG
  have hs : ((v.supportFinset : Set X)ᶜ).ncard = n + 1 := by
    rw [← Finset.coe_compl, Set.ncard_coe_finset, Finset.card_compl]
    omega
  refine ((isPreprimitive_of_orderOf hℓ h2 hvG hv).isMultiplyPreprimitive hs (by
    have := hℓ.two_le; omega) (MulAction.IsPreprimitive.of_prime_card ?_)).isMultiplyPretransitive
  convert hℓ
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← hsupp]
  apply congr_arg
  ext x
  simp [SubMulAction.mem_ofFixingSubgroup_iff]

/-- Such a group is 2-transitive. -/
theorem two_pretransitive_of_orderOf (hℓ : ℓ.Prime) (h1 : ℓ < Nat.card X)
    (h2 : Nat.card X < 2 * ℓ) {v : Equiv.Perm X} (hvG : v ∈ G) (hv : orderOf v = ℓ) :
    MulAction.IsMultiplyPretransitive G X 2 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt h1
  have := isMultiplyPretransitive_of_orderOf (G := G) hℓ hn h2 hvG hv
  have h3 := hℓ.two_le
  exact MulAction.isMultiplyPretransitive_of_le (n := n + 2) (by omega) (by omega)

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

/-- In each transitive group of permutations of `m` points with an element of order `ℓ`, the order
of a normal subgroup `≠ 1` is divisible by `ℓ`. -/
def NormalDvd (ℓ m : ℕ) : Prop :=
  ∀ (X : Type) [Finite X] (G : Subgroup (Equiv.Perm X)) [MulAction.IsPretransitive G X],
    Nat.card X = m → ∀ v ∈ G, orderOf v = ℓ → ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ →
      ℓ ∣ Nat.card N

theorem normalDvd_succ (hℓ : ℓ.Prime) (h : ¬ IsPrimePow (ℓ + 1)) : NormalDvd ℓ (ℓ + 1) := by
  intro X _ G _ hcard v hvG hv N _ hN
  obtain ⟨q, r, hq, hr, hqr, hqd, hrd⟩ := exists_primes_dvd (by have := hℓ.two_le; omega) h
  exact TauCeti.prime_dvd_natCard_of_normal_of_card_eq_succ hℓ hcard hq hr hqr
    (hcard ▸ hqd) (hcard ▸ hrd) (a := (⟨v, hvG⟩ : G)) (by rw [Subgroup.orderOf_mk, hv]) N hN

theorem normalDvd_addTwo (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (h1 : ¬ IsPrimePow (ℓ + 1))
    (h2 : ¬ IsPrimePow (ℓ + 2)) : NormalDvd ℓ (ℓ + 2) := by
  intro X _ G _ hcard v hvG hv N hNn hN
  classical
  have := Fintype.ofFinite X
  have ht3 : MulAction.IsMultiplyPretransitive G X 3 :=
    isMultiplyPretransitive_of_orderOf (n := 1) hℓ hcard (by omega) hvG hv
  have ht2 := two_pretransitive_of_orderOf (G := G) hℓ (by omega) (by omega) hvG hv
  -- `v` fixes a point `x`
  obtain ⟨x, hvx⟩ : ∃ x, v x = x := by
    by_contra! h
    have h4 := (isCycle_of_orderOf hℓ (by omega) hv).2
    rw [Finset.eq_univ_of_forall fun x => mem_supportFinset_iff.2 (h x), Finset.card_univ,
      ← Nat.card_eq_fintype_card] at h4
    omega
  have hne : Nonempty X := ⟨x⟩
  have ht := MulAction.isPretransitive_of_is_two_pretransitive (G := G) (α := X)
  set S := MulAction.stabilizer G x with hS
  -- its stabiliser is faithful and transitive on the other points
  have hT : MulAction.IsMultiplyPretransitive S (SubMulAction.ofStabilizer G x) 2 :=
    SubMulAction.ofStabilizer.isMultiplyPretransitive.mp ht3
  have hT1 : MulAction.IsPretransitive S (SubMulAction.ofStabilizer G x) :=
    MulAction.isPretransitive_of_is_two_pretransitive
  have hY : Nat.card (SubMulAction.ofStabilizer G x) = ℓ + 1 := by
    rw [SubMulAction.nat_card_ofStabilizer_eq, hcard]
    omega
  have hfaith : FaithfulSMul S (SubMulAction.ofStabilizer G x) := ⟨fun {a b} hab =>
    Subtype.ext (Subtype.ext (Equiv.ext fun y => by
      by_cases hy : y = x
      · rw [hy]
        exact (MulAction.mem_stabilizer_iff.1 a.2).trans (MulAction.mem_stabilizer_iff.1 b.2).symm
      · exact congrArg Subtype.val (hab ⟨y, (SubMulAction.mem_ofStabilizer_iff G x).2 hy⟩)))⟩
  -- the stabiliser in `N` is not trivial
  have hNx : N.subgroupOf S ≠ ⊥ := by
    intro h
    have hNt : MulAction.IsPretransitive N X :=
      have : MulAction.IsPreprimitive G X := MulAction.isPreprimitive_of_is_two_pretransitive ht2
      MulAction.IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot N hN
    have hcan : IsCancelSMul N X := by
      refine isCancelSMul_iff_stabilizer_eq_bot.2 fun y => ?_
      obtain ⟨n, rfl⟩ := MulAction.exists_smul_eq N x y
      rw [Subgroup.eq_bot_iff_forall]
      intro g hg
      have h4 : n⁻¹ * g * n = 1 := by
        have h5 : (n⁻¹ * g * n).1 ∈ S := by
          rw [hS, MulAction.mem_stabilizer_iff]
          change (n⁻¹ * g * n) • x = x
          rw [mul_smul, mul_smul, MulAction.mem_stabilizer_iff.1 hg, inv_smul_smul]
        have h6 : (⟨_, h5⟩ : S) ∈ N.subgroupOf S := (n⁻¹ * g * n).2
        rw [h, Subgroup.mem_bot] at h6
        have h7 : (n⁻¹ * g * n).1 = 1 := congrArg (Subtype.val (p := (· ∈ S))) h6
        exact Subtype.ext h7
      have h7 : g = n * (n⁻¹ * g * n) * n⁻¹ := by group
      rw [h7, h4, mul_one, mul_inv_cancel]
    obtain ⟨-, -, p, hp, -, d, hd⟩ := N.exists_prime_pow_eq_one_of_normal_of_ne_bot (Ω := X) hN
    refine h2 (hcard ▸ hd ▸ hp.isPrimePow.pow fun h => ?_)
    rw [hcard, h, pow_zero] at hd
    omega
  obtain ⟨q, r, hq, hr, hqr, hqd, hrd⟩ := exists_primes_dvd (by omega) h1
  have hvS : (⟨v, hvG⟩ : G) ∈ S := MulAction.mem_stabilizer_iff.2 hvx
  have h4 : ℓ ∣ Nat.card (N.subgroupOf S) :=
    TauCeti.prime_dvd_natCard_of_normal_of_card_eq_succ (X := SubMulAction.ofStabilizer G x) hℓ hY
      hq hr hqr (hY ▸ hqd) (hY ▸ hrd) (a := ⟨⟨v, hvG⟩, hvS⟩)
      (by rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk, hv]) _ hNx
  refine h4.trans ?_
  rw [← Subgroup.inf_subgroupOf_right,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : N ⊓ S ≤ S)).toEquiv]
  exact Subgroup.card_dvd_of_le inf_le_left

namespace NormalDvd

variable {X : Type} [Finite X] {G : Subgroup (Equiv.Perm X)} [MulAction.IsPretransitive G X]

/-- **A normal subgroup `≠ 1` has all the elements of order `ℓ`.** -/
theorem mem_of_pow_eq_one (h : NormalDvd ℓ (Nat.card X)) (hℓ : ℓ.Prime) (h2 : Nat.card X < 2 * ℓ)
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) (v : G) (hv : v ^ ℓ = 1) : v ∈ N := by
  by_cases hv1 : v = 1
  · exact hv1 ▸ one_mem N
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hd := h X G rfl v.1 v.2 ((Subgroup.orderOf_coe v).trans (orderOf_eq_prime hv hv1)) N hN
  have hi : ¬ ℓ ∣ N.index := fun h => not_sq_dvd_card hℓ h2 G (by
    rw [← N.card_mul_index, sq]; exact mul_dvd_mul hd h)
  rw [← QuotientGroup.eq_one_iff, ← orderOf_eq_one_iff]
  have h4 : orderOf (v : G ⧸ N) ∣ ℓ := orderOf_dvd_of_pow_eq_one (by
    rw [← QuotientGroup.mk_pow, hv, QuotientGroup.mk_one])
  exact ((Nat.dvd_prime hℓ).1 h4).resolve_right fun h =>
    hi (h ▸ orderOf_dvd_natCard (v : G ⧸ N))

/-- **An element that normalises `⟨v⟩` and does not commute with `v`**, by Burnside's transfer
theorem. -/
theorem exists_normalizes_not_commute (h : NormalDvd ℓ (Nat.card X)) (hℓ : ℓ.Prime)
    (h1 : ℓ < Nat.card X) (h2 : Nat.card X < 2 * ℓ) {v : Equiv.Perm X} (hvG : v ∈ G)
    (hv : orderOf v = ℓ) : ∃ m ∈ G, m * v * m⁻¹ ∈ Subgroup.zpowers v ∧ ¬ Commute m v := by
  by_contra! hcon
  have : Fact ℓ.Prime := ⟨hℓ⟩
  set a : G := ⟨v, hvG⟩ with ha
  have hao : orderOf a = ℓ := by rw [ha, Subgroup.orderOf_mk, hv]
  have hcV : Nat.card (Subgroup.zpowers a) = ℓ := by rw [Nat.card_zpowers, hao]
  have hpV : IsPGroup ℓ (Subgroup.zpowers a) := IsPGroup.of_card (n := 1) (by rw [hcV, pow_one])
  let P : Sylow ℓ G := hpV.toSylow fun h => not_sq_dvd_card hℓ h2 G (by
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
    (h X G rfl v hvG hv _ fun hbot => ?_)
  have h5 := (MonoidHom.ker_transferSylow_isComplement' P hP).card_mul_card
  rw [hbot, Subgroup.card_bot, one_mul] at h5
  have h6 : Nat.card (P : Subgroup G) = ℓ := hcV
  have h7 := Nat.le_of_dvd hℓ.pos (h6 ▸ h5 ▸ hdvd)
  omega

end NormalDvd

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
    (isPreprimitive_of_orderOf hℓ h2 haG ha) hℓ h3 hcyc hs haG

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

end Large

theorem normalDvd_of_large {m : ℕ} (hℓ : ℓ.Prime) (h3 : ℓ + 3 ≤ m) (h2 : m < 2 * ℓ) :
    NormalDvd ℓ m := by
  intro X _ G _ hcard v hvG hv N _ hN
  classical
  have := Fintype.ofFinite X
  subst hcard
  obtain ⟨n, hn, e⟩ := alternatingGroup_le_of_normal (by omega)
    (alternatingGroup_le_of_orderOf hℓ h3 h2 hvG hv) N hN
    (mem_alternatingGroup_of_pow_eq_one (hℓ.odd_of_ne_two (by omega)) (hv ▸ pow_orderOf_eq_one v))
  rw [← hv, ← e]
  exact (Subgroup.orderOf_coe n).dvd.trans (Subgroup.orderOf_dvd_natCard N hn)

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

/-- A permutation that commutes with `v` is a power of `v`, up to one of square `1`. -/
theorem exists_mul_zpow_sq_eq_one (hℓ : ℓ.Prime) (h1 : ℓ < Nat.card X) (h2 : Nat.card X < 2 * ℓ)
    (h3 : Nat.card X ≤ ℓ + 2) (hv : orderOf v = ℓ) {c : Equiv.Perm X} (h : Commute c v) :
    ∃ i : ℤ, (c * (v ^ i)⁻¹) ^ 2 = 1 := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨p, q, hfix⟩ := exists_fixed hℓ h1 h2 h3 hv
  obtain ⟨i, hi⟩ := exists_zpow_eq_of_commute (isCycle_of_orderOf hℓ h2 hv).1 h
  refine ⟨i, Equiv.ext fun x => ?_⟩
  set t := c * (v ^ i)⁻¹
  have ht : Commute t v := h.mul_left ((Commute.refl v).zpow_left i).inv_left
  have hcf : ∀ y, v y = y → t y = p ∨ t y = q := fun y hy => (hfix _).1 (by
    rw [← Equiv.Perm.mul_apply, ← ht.eq, Equiv.Perm.mul_apply, hy])
  rw [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_cases hx : v x = x
  · have hp := hcf p ((hfix p).2 (.inl rfl))
    have hq := hcf q ((hfix q).2 (.inr rfl))
    have hne : t p = t q → p = q := fun h => t.injective h
    rcases (hfix x).1 hx with rfl | rfl <;> rcases hp with hp | hp <;> rcases hq with hq | hq <;>
      simp_all
  · rw [hi x hx, hi x hx]

/-- At most one permutation `≠ 1` of square `1` commutes with `v`, for `ℓ` odd: it exchanges the two
points that `v` fixes. -/
theorem eq_of_sq_eq_one (hℓ : ℓ.Prime) (hodd : Odd ℓ) (h1 : ℓ < Nat.card X)
    (h2 : Nat.card X < 2 * ℓ) (h3 : Nat.card X ≤ ℓ + 2) (hv : orderOf v = ℓ) {s t : Equiv.Perm X}
    (hs : Commute s v) (ht : Commute t v) (hs2 : s ^ 2 = 1) (ht2 : t ^ 2 = 1) (hs1 : s ≠ 1)
    (ht1 : t ≠ 1) : s = t := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨p, q, hfix⟩ := exists_fixed hℓ h1 h2 h3 hv
  have key : ∀ t : Equiv.Perm X, Commute t v → t ^ 2 = 1 → t ≠ 1 →
      (∀ x, v x ≠ x → t x = x) ∧ t p = q ∧ t q = p := by
    intro t ht ht2 ht1
    have hmove : ∀ x, v x ≠ x → t x = x := by
      obtain ⟨i, hi⟩ := exists_zpow_eq_of_commute (isCycle_of_orderOf hℓ h2 hv).1 ht
      intro x hx
      -- `t = t ^ ℓ` is `(v ^ i) ^ ℓ = 1` on the cycle
      set s := t * (v ^ i)⁻¹ with hs
      have hcs : Commute s (v ^ i) :=
        (ht.zpow_right i).mul_left (Commute.refl (v ^ i)).inv_left
      have e : t = t ^ ℓ := by
        obtain ⟨k, hk⟩ := hodd
        rw [hk, pow_succ, pow_mul, ht2, one_pow, one_mul]
      have e2 : t ^ ℓ = s ^ ℓ := by
        have : t = s * v ^ i := by rw [hs, inv_mul_cancel_right]
        rw [this, hcs.mul_pow, ← zpow_natCast (v ^ i), zpow_comm, zpow_natCast, ← hv,
          pow_orderOf_eq_one, one_zpow, mul_one]
      rw [e, e2]
      exact pow_apply_eq_self_of_apply_eq_self (hi x hx) ℓ
    have hcf : ∀ y, v y = y → t y = p ∨ t y = q := fun y hy => (hfix _).1 (by
      rw [← Equiv.Perm.mul_apply, ← ht.eq, Equiv.Perm.mul_apply, hy])
    have hp := hcf p ((hfix p).2 (.inl rfl))
    have hq := hcf q ((hfix q).2 (.inr rfl))
    have hne : t p = t q → p = q := fun h => t.injective h
    refine ⟨hmove, ?_⟩
    by_cases h : t p = p ∧ t q = q
    · refine (ht1 (Equiv.ext fun x => ?_)).elim
      by_cases hx : v x = x
      · rcases (hfix x).1 hx with rfl | rfl
        exacts [h.1, h.2]
      · exact hmove x hx
    · rcases hp with hp | hp <;> rcases hq with hq | hq <;> simp_all
  obtain ⟨c1, c2, c3⟩ := key s hs hs2 hs1
  obtain ⟨d1, d2, d3⟩ := key t ht ht2 ht1
  refine Equiv.ext fun x => ?_
  by_cases hx : v x = x
  · rcases (hfix x).1 hx with rfl | rfl
    · rw [c2, d2]
    · rw [c3, d3]
  · rw [c1 x hx, d1 x hx]

end Centralizer

end OrbitCover.Squarefree
