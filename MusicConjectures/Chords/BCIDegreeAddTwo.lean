module

public import MusicConjectures.Chords.BCILargeBlock
public import Mathlib.GroupTheory.GroupAction.Jordan

/-!
# Transitive groups on `ℓ + 2` points with an element of order `ℓ`

Let `ℓ` be an odd prime such that neither `ℓ + 1` nor `ℓ + 2` is a power of a prime (`ℓ = 13`,
`19`, `37`, `43`, `53`, …), and let `G` be a transitive group of permutations of `ℓ + 2` points with
an element `v` of order `ℓ`. The facts for the cyclic step on `ℓ` blocks of `ℓ + 2` points
(`BCICyclicStepAddTwo.lean`):

* `three_pretransitive_of_card_eq_add_two`: `G` is 3-transitive. The element `v` is a cycle that
  fixes two points, so this is a theorem of Jordan (H. Wielandt, *Finite Permutation Groups*,
  Academic Press, 1964, Theorem 13.1; `MulAction.IsPreprimitive.isMultiplyPreprimitive`);
* `exists_not_commute_conj_of_add_two`: for `x, y ≠ 1` in `G`, some conjugate of `y` does not
  commute with `x`;
* `mem_of_normal_of_add_two`: a normal subgroup `≠ 1` of `G` has all the elements of `G` of order
  `ℓ`;
* `exists_normalizes_not_commute_of_add_two`: some element of `G` normalises `⟨v⟩` and does not
  commute with `v`, by Burnside's transfer theorem;
* `sq_mem_zpowers_of_commute`, `pow_eq_pow_of_commute`: the permutations that commute with `v`.

No classification is used. The proof on paper is in `notes/problems/bci-cyclic-step-lean.md`,
section 8.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

/-- `n` is divisible by two different primes. -/
def HasTwoPrimes (n : ℕ) : Prop := ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ n ∧ r ∣ n

theorem HasTwoPrimes.ne_prime_pow {n : ℕ} (h : HasTwoPrimes n) {p : ℕ} (hp : p.Prime) (d : ℕ) :
    n ≠ p ^ d := by
  rintro rfl
  obtain ⟨q, r, hq, hr, hqr, hqd, hrd⟩ := h
  exact hqr (((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hqd)).trans
    ((Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow hrd)).symm)

variable {X : Type*} [Finite X] {ℓ : ℕ}

/-- On fewer than `2 ℓ` points, `ℓ ^ 2` does not divide the order of a group of permutations. -/
theorem not_sq_dvd_card_of_card_lt (hℓ : ℓ.Prime) (hcard : Nat.card X < 2 * ℓ)
    (G : Subgroup (Equiv.Perm X)) : ¬ ℓ ^ 2 ∣ Nat.card G := fun h => by
  have := hℓ.sq_dvd_factorial_iff.mp
    (h.trans ((Subgroup.card_subgroup_dvd_card G).trans (by rw [Nat.card_perm])))
  omega

/-! ### The permutations that commute with `v` -/

omit [Finite X] in
/-- A permutation that commutes with a cycle is a power of it on the points that the cycle moves. -/
theorem exists_zpow_eq_of_commute {v c : Equiv.Perm X} (hv : v.IsCycle) (h : Commute c v) :
    ∃ i : ℤ, ∀ x, v x ≠ x → c x = (v ^ i) x := by
  have hcomm : ∀ y, c (v y) = v (c y) := fun y => congrArg (· y) h.eq
  obtain ⟨y, hy, -⟩ := id hv
  have hcy : v (c y) ≠ c y := fun h1 => hy (c.injective (by rw [hcomm, h1]))
  obtain ⟨i, hi⟩ := hv.sameCycle hy hcy
  refine ⟨i, fun t ht => ?_⟩
  obtain ⟨j, rfl⟩ := hv.sameCycle hy ht
  rw [← Equiv.Perm.mul_apply c, (h.zpow_right j).eq, Equiv.Perm.mul_apply, ← hi,
    ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ((Commute.refl v).zpow_zpow i j).eq]

/-- An element of order `ℓ` on `ℓ + 2` points is a cycle, and fixes two points. -/
theorem isCycle_and_fixed (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (hcard : Nat.card X = ℓ + 2)
    {v : Equiv.Perm X} (hv : orderOf v = ℓ) :
    v.IsCycle ∧ ∃ p q, p ≠ q ∧ ∀ x, v x = x ↔ x = p ∨ x = q := by
  classical
  have := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card] at hcard
  have hcyc : v.IsCycle := isCycle_of_prime_order' (hv ▸ hℓ) (by omega)
  have hsupp : v.supportFinset.card = ℓ := by rw [← hcyc.orderOf, hv]
  have hc : (v.supportFinsetᶜ).card = 2 := by rw [Finset.card_compl]; omega
  obtain ⟨p, q, hpq, hx⟩ := Finset.card_eq_two.1 hc
  refine ⟨hcyc, p, q, hpq, fun y => ?_⟩
  have : y ∈ v.supportFinsetᶜ ↔ y = p ∨ y = q := by rw [hx]; simp
  rw [← this, Finset.mem_compl]
  simp

/-- The square of a permutation of `ℓ + 2` points that commutes with `v` is a power of `v`. -/
theorem sq_mem_zpowers_of_commute (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (hcard : Nat.card X = ℓ + 2)
    {v c : Equiv.Perm X} (hv : orderOf v = ℓ) (h : Commute c v) :
    c ^ 2 ∈ Subgroup.zpowers v := by
  obtain ⟨hcyc, p, q, hpq, hfix⟩ := isCycle_and_fixed hℓ h3 hcard hv
  have hcomm : ∀ y, c (v y) = v (c y) := fun y => congrArg (· y) h.eq
  have hcf : ∀ y, v y = y → v (c y) = c y := fun y hy => by rw [← hcomm, hy]
  obtain ⟨i, hi⟩ := exists_zpow_eq_of_commute hcyc h
  refine ⟨i + i, Equiv.ext fun x => ?_⟩
  change (v ^ (i + i)) x = (c ^ 2) x
  rw [sq, Equiv.Perm.mul_apply]
  by_cases hx : v x = x
  · rw [zpow_apply_eq_self_of_apply_eq_self hx]
    have hp := (hfix _).1 (hcf p ((hfix p).2 (.inl rfl)))
    have hq := (hfix _).1 (hcf q ((hfix q).2 (.inr rfl)))
    have hne : c p ≠ c q := fun h => hpq (c.injective h)
    rcases (hfix x).1 hx with rfl | rfl <;> rcases hp with hp | hp <;> rcases hq with hq | hq <;>
      simp_all
  · have h1 : v (c x) ≠ c x := fun h1 => hx (c.injective (by rw [hcomm, h1]))
    rw [hi _ h1, hi _ hx, zpow_add, Equiv.Perm.mul_apply]

/-- Two permutations of `ℓ + 2` points that commute with `v` have the same power `ℓ`, if neither
power is the identity: it exchanges the two points that `v` fixes. -/
theorem pow_eq_pow_of_commute (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (hcard : Nat.card X = ℓ + 2)
    {v c d : Equiv.Perm X} (hv : orderOf v = ℓ) (hc : Commute c v) (hd : Commute d v)
    (hc1 : c ^ ℓ ≠ 1) (hd1 : d ^ ℓ ≠ 1) : c ^ ℓ = d ^ ℓ := by
  obtain ⟨hcyc, p, q, hpq, hfix⟩ := isCycle_and_fixed hℓ h3 hcard hv
  have key : ∀ e : Equiv.Perm X, Commute e v → e ^ ℓ ≠ 1 →
      (∀ x, v x ≠ x → (e ^ ℓ) x = x) ∧ (e ^ ℓ) p = q ∧ (e ^ ℓ) q = p := by
    intro e he he1
    have hcomm : ∀ (n : ℕ) y, (e ^ n) (v y) = v ((e ^ n) y) := fun n y =>
      congrArg (· y) (he.pow_left n).eq
    obtain ⟨i, hi⟩ := exists_zpow_eq_of_commute hcyc he
    have h1 : ∀ x, v x ≠ x → (e ^ ℓ) x = x := by
      intro x hx
      have h2 : ∀ n : ℕ, (e ^ n) x = ((v ^ i) ^ n) x := fun n => by
        induction n with
        | zero => rfl
        | succ n ih =>
          have h4 : v ((e ^ n) x) ≠ (e ^ n) x := fun h4 => hx ((e ^ n).injective (by
            rw [hcomm, h4]))
          rw [pow_succ', Equiv.Perm.mul_apply, hi _ h4, ih, pow_succ', Equiv.Perm.mul_apply]
      rw [h2, ← zpow_natCast, zpow_comm, zpow_natCast, ← hv, pow_orderOf_eq_one, one_zpow,
        Equiv.Perm.one_apply]
    have hcf : ∀ y, v y = y → v ((e ^ ℓ) y) = (e ^ ℓ) y := fun y hy => by rw [← hcomm, hy]
    have hp := (hfix _).1 (hcf p ((hfix p).2 (.inl rfl)))
    have hq := (hfix _).1 (hcf q ((hfix q).2 (.inr rfl)))
    have hne : (e ^ ℓ) p ≠ (e ^ ℓ) q := fun h => hpq ((e ^ ℓ).injective h)
    refine ⟨h1, ?_⟩
    rcases hp with hp | hp
    · have hq' : (e ^ ℓ) q = q := hq.resolve_left fun h => hne (hp.trans h.symm)
      refine (he1 (Equiv.ext fun x => ?_)).elim
      by_cases hx : v x = x
      · rcases (hfix x).1 hx with rfl | rfl
        · exact hp
        · exact hq'
      · exact h1 x hx
    · exact ⟨hp, hq.resolve_right fun h => hne (hp.trans h.symm)⟩
  obtain ⟨c1, c2, c3⟩ := key c hc hc1
  obtain ⟨d1, d2, d3⟩ := key d hd hd1
  refine Equiv.ext fun x => ?_
  by_cases hx : v x = x
  · rcases (hfix x).1 hx with rfl | rfl
    · rw [c2, d2]
    · rw [c3, d3]
  · rw [c1 x hx, d1 x hx]

/-! ### The group -/

variable {G : Subgroup (Equiv.Perm X)} [MulAction.IsPretransitive G X]

/-- **Such a group is 3-transitive.** -/
theorem three_pretransitive_of_card_eq_add_two (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    (hcard : Nat.card X = ℓ + 2) {v : Equiv.Perm X} (hvG : v ∈ G) (hv : orderOf v = ℓ) :
    MulAction.IsMultiplyPretransitive G X 3 := by
  classical
  have := Fintype.ofFinite X
  have hG := isPreprimitive_of_orderOf hℓ (by omega) hvG hv
  have hF := Nat.card_eq_fintype_card (α := X)
  have hcyc := (isCycle_and_fixed hℓ h3 hcard hv).1
  have hsupp : v.supportFinset.card = ℓ := by rw [← hcyc.orderOf, hv]
  have := isPretransitive_of_isCycle_mem hcyc hvG
  have hs : ((v.supportFinset : Set X)ᶜ).ncard = 1 + 1 := by
    rw [← Finset.coe_compl, Set.ncard_coe_finset, Finset.card_compl]
    omega
  refine (hG.isMultiplyPreprimitive (n := 1) hs (by omega)
    (MulAction.IsPreprimitive.of_prime_card ?_)).isMultiplyPretransitive
  convert hℓ
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← hsupp]
  apply congr_arg
  ext x
  simp [SubMulAction.mem_ofFixingSubgroup_iff]

/-- Such a group is 2-transitive. -/
theorem two_pretransitive_of_card_eq_add_two (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    (hcard : Nat.card X = ℓ + 2) {v : Equiv.Perm X} (hvG : v ∈ G) (hv : orderOf v = ℓ) :
    MulAction.IsMultiplyPretransitive G X 2 := by
  have := three_pretransitive_of_card_eq_add_two hℓ h3 hcard hvG hv
  exact MulAction.isMultiplyPretransitive_of_le (n := 3) (by norm_num) (by
    omega)

/-- **Two elements `≠ 1` do not commute up to conjugation.** -/
theorem exists_not_commute_conj_of_add_two (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    (hcard : Nat.card X = ℓ + 2) (h2 : HasTwoPrimes (ℓ + 2))
    {v : Equiv.Perm X} (hvG : v ∈ G) (hv : orderOf v = ℓ) {x y : G} (hx : x ≠ 1) (hy : y ≠ 1) :
    ∃ g : G, ¬ Commute x (g * y * g⁻¹) := by
  by_contra! hcon
  have ht := two_pretransitive_of_card_eq_add_two (G := G) hℓ h3 hcard hvG hv
  have hne : Nonempty X := (Nat.card_pos_iff.1 (by omega : 0 < Nat.card X)).1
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
  exact h2.ne_prime_pow hp d (hcard ▸ hd)

/-- A normal subgroup `≠ 1` has order divisible by `ℓ`. -/
theorem dvd_card_of_normal_of_add_two (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (hcard : Nat.card X = ℓ + 2)
    (h1 : HasTwoPrimes (ℓ + 1)) (h2 : HasTwoPrimes (ℓ + 2)) {v : Equiv.Perm X} (hvG : v ∈ G)
    (hv : orderOf v = ℓ) (N : Subgroup G) [hNn : N.Normal] (hN : N ≠ ⊥) : ℓ ∣ Nat.card N := by
  have ht3 := three_pretransitive_of_card_eq_add_two (G := G) hℓ h3 hcard hvG hv
  have ht2 := two_pretransitive_of_card_eq_add_two (G := G) hℓ h3 hcard hvG hv
  -- `v` fixes the point `x`
  obtain ⟨-, x, q', -, hfix⟩ := isCycle_and_fixed hℓ h3 hcard hv
  have hvx : v x = x := (hfix x).2 (.inl rfl)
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
    exact h2.ne_prime_pow hp d (hcard ▸ hd)
  obtain ⟨q, r, hq, hr, hqr, hqd, hrd⟩ := h1
  have hvS : (⟨v, hvG⟩ : G) ∈ S := MulAction.mem_stabilizer_iff.2 hvx
  have h4 : ℓ ∣ Nat.card (N.subgroupOf S) :=
    TauCeti.prime_dvd_natCard_of_normal_of_card_eq_succ (X := SubMulAction.ofStabilizer G x) hℓ hY
      hq hr hqr (hY ▸ hqd) (hY ▸ hrd) (a := ⟨⟨v, hvG⟩, hvS⟩)
      (by rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk, hv]) _ hNx
  refine h4.trans ?_
  rw [← Subgroup.inf_subgroupOf_right,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : N ⊓ S ≤ S)).toEquiv]
  exact Subgroup.card_dvd_of_le inf_le_left

/-- **A normal subgroup `≠ 1` has all the elements of order `ℓ`.** -/
theorem mem_of_normal_of_add_two (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (hcard : Nat.card X = ℓ + 2)
    (h1 : HasTwoPrimes (ℓ + 1)) (h2 : HasTwoPrimes (ℓ + 2))
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) (v : G) (hv : v ^ ℓ = 1) : v ∈ N := by
  by_cases hv1 : v = 1
  · exact hv1 ▸ one_mem N
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have ho : orderOf v = ℓ := orderOf_eq_prime hv hv1
  have hd := dvd_card_of_normal_of_add_two hℓ h3 hcard h1 h2 v.2
    ((Subgroup.orderOf_coe v).trans ho) N hN
  have hi : ¬ ℓ ∣ N.index := fun h => not_sq_dvd_card_of_card_lt hℓ (by omega) G (by
    rw [← N.card_mul_index, sq]; exact mul_dvd_mul hd h)
  rw [← QuotientGroup.eq_one_iff, ← orderOf_eq_one_iff]
  have h4 : orderOf (v : G ⧸ N) ∣ ℓ := orderOf_dvd_of_pow_eq_one (by
    rw [← QuotientGroup.mk_pow, hv, QuotientGroup.mk_one])
  exact ((Nat.dvd_prime hℓ).1 h4).resolve_right fun h =>
    hi (h ▸ orderOf_dvd_natCard (v : G ⧸ N))

/-- **An element that normalises `⟨v⟩` and does not commute with `v`**, by Burnside's transfer
theorem. -/
theorem exists_normalizes_not_commute_of_add_two (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    (hcard : Nat.card X = ℓ + 2) (h1 : HasTwoPrimes (ℓ + 1)) (h2 : HasTwoPrimes (ℓ + 2))
    {v : Equiv.Perm X} (hvG : v ∈ G) (hv : orderOf v = ℓ) :
    ∃ m ∈ G, m * v * m⁻¹ ∈ Subgroup.zpowers v ∧ ¬ Commute m v := by
  by_contra! hcon
  have : Fact ℓ.Prime := ⟨hℓ⟩
  set a : G := ⟨v, hvG⟩ with ha
  have hao : orderOf a = ℓ := by rw [ha, Subgroup.orderOf_mk, hv]
  have hcV : Nat.card (Subgroup.zpowers a) = ℓ := by rw [Nat.card_zpowers, hao]
  have hpV : IsPGroup ℓ (Subgroup.zpowers a) := IsPGroup.of_card (n := 1) (by rw [hcV, pow_one])
  let P : Sylow ℓ G := hpV.toSylow fun h => not_sq_dvd_card_of_card_lt hℓ (by omega) G (by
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
  have hdvd : ℓ + 2 ∣ Nat.card G := by
    obtain ⟨x⟩ : Nonempty X := (Nat.card_pos_iff.1 (by omega : 0 < Nat.card X)).1
    rw [← hcard, ← MulAction.index_stabilizer_of_transitive G x]
    exact Subgroup.index_dvd_card _
  refine MonoidHom.not_dvd_card_ker_transferSylow P hP
    (dvd_card_of_normal_of_add_two hℓ h3 hcard h1 h2 hvG hv _ fun hbot => ?_)
  have h5 := (MonoidHom.ker_transferSylow_isComplement' P hP).card_mul_card
  rw [hbot, Subgroup.card_bot, one_mul] at h5
  have h6 : Nat.card (P : Subgroup G) = ℓ := hcV
  have h7 := Nat.le_of_dvd hℓ.pos (h6 ▸ h5 ▸ hdvd)
  omega

end OrbitCover.Squarefree
