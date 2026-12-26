module

public import MusicConjectures.Chords.BCICyclicStep
public import TauCeti.GroupTheory.GroupAction.Simple.PrimeSucc
public import TauCeti.GroupTheory.GroupAction.Primitive.MultipleTransitivity
public import TauCeti.GroupTheory.GroupAction.MultipleTransitivity
public import TauCeti.GroupTheory.GroupAction.Regular.MultipleTransitivity
public import Mathlib.GroupTheory.Transfer
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Transitive groups on `ℓ + 1` points with an element of order `ℓ`

Let `ℓ` be a prime such that `ℓ + 1` is not a power of a prime (`ℓ + 1 = 6, 12, 14, 18, …`), and let
`G` be a transitive group of permutations of `ℓ + 1` points with an element `v` of order `ℓ`. Three
facts for the cyclic step on `ℓ` blocks of `ℓ + 1` points (`BCICyclicStepSucc.lean`):

* `exists_not_commute_conj`: for `x, y ≠ 1` in `G`, some conjugate of `y` does not commute with `x`;
* `exists_normalizes_not_commute`: some element of `G` normalises `⟨v⟩` and does not commute with
  `v`. This is Burnside's transfer theorem;
* `mem_of_normal_of_pow_eq_one`: a normal subgroup `≠ 1` of `G` has all the elements of `G` of order
  `ℓ`.

They rest on two theorems of Tau Ceti: a normal subgroup `≠ 1` of `G` has order divisible by `ℓ`
(`prime_dvd_natCard_of_normal_of_card_eq_succ`), and it contains its centraliser
(`centralizer_le_self_of_normal_of_isMultiplyPretransitive_two`). No classification is used. The
proof on paper is in `notes/problems/bci-cyclic-step-lean.md`, section 3.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

variable {X : Type*} [Finite X] {ℓ : ℕ}

/-- `ℓ ^ 2` does not divide the order of a group of permutations of `ℓ + 1` points. -/
theorem not_sq_dvd_card (hℓ : ℓ.Prime) (hcard : Nat.card X = ℓ + 1)
    (G : Subgroup (Equiv.Perm X)) : ¬ ℓ ^ 2 ∣ Nat.card G := fun h => by
  have h1 := hℓ.two_le
  have := hℓ.sq_dvd_factorial_iff.mp
    (h.trans ((Subgroup.card_subgroup_dvd_card G).trans (by rw [Nat.card_perm, hcard])))
  omega

/-- An element of a group of permutations of `ℓ + 1` points whose order is a power of `ℓ` has order
`1` or `ℓ`. -/
theorem pow_eq_one_of_card_eq_succ (hℓ : ℓ.Prime) (hcard : Nat.card X = ℓ + 1) {v : Equiv.Perm X}
    {k : ℕ} (hv : v ^ ℓ ^ k = 1) : v ^ ℓ = 1 := by
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 (orderOf_dvd_of_pow_eq_one hv)
  have h1 : ¬ ℓ ^ 2 ∣ Nat.card (Subgroup.zpowers v) := not_sq_dvd_card hℓ hcard _
  rw [Nat.card_zpowers, hj] at h1
  have h2 : j < 2 := by
    by_contra h
    exact h1 (pow_dvd_pow ℓ (not_lt.1 h))
  exact orderOf_dvd_iff_pow_eq_one.1 (hj ▸ (pow_dvd_pow ℓ (by omega : j ≤ 1)).trans (by simp))

/-- On `ℓ + 1` points, a permutation that commutes with one of order `ℓ` is a power of it. -/
theorem mem_zpowers_of_commute (hℓ : ℓ.Prime) (hcard : Nat.card X = ℓ + 1) {v w : Equiv.Perm X}
    (hv : orderOf v = ℓ) (h : Commute w v) : w ∈ Subgroup.zpowers v := by
  classical
  have := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card] at hcard
  have h2 := hℓ.two_le
  have hcyc : v.IsCycle := isCycle_of_prime_order' (hv ▸ hℓ) (by omega)
  have hsupp : v.supportFinset.card = ℓ := by rw [← hcyc.orderOf, hv]
  have hc : (v.supportFinsetᶜ).card = 1 := by rw [Finset.card_compl]; omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hc
  have hfix : ∀ y, v y = y ↔ y = x := fun y => by
    rw [← Finset.mem_singleton (b := y), ← hx, Finset.mem_compl]; simp
  have hcomm : ∀ y, w (v y) = v (w y) := fun y => congrArg (· y) h.eq
  have hwx : w x = x := (hfix _).1 (by rw [← hcomm, (hfix x).2 rfl])
  obtain ⟨y, hy, -⟩ := id hcyc
  have hwy : v (w y) ≠ w y := fun h1 => hy (w.injective (by rw [hcomm, h1]))
  obtain ⟨i, hi⟩ := hcyc.sameCycle hy hwy
  refine ⟨i, Equiv.ext fun t => ?_⟩
  by_cases ht : v t = t
  · obtain rfl := (hfix t).1 ht
    exact (zpow_apply_eq_self_of_apply_eq_self ht i).trans hwx.symm
  · obtain ⟨j, rfl⟩ := hcyc.sameCycle hy ht
    change (v ^ i) ((v ^ j) y) = w ((v ^ j) y)
    rw [← Equiv.Perm.mul_apply w, (h.zpow_right j).eq, Equiv.Perm.mul_apply, ← hi,
      ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ((Commute.refl v).zpow_zpow i j).eq]

variable {G : Subgroup (Equiv.Perm X)} [MulAction.IsPretransitive G X]

omit [Finite X] in
theorem exists_moved {v : Equiv.Perm X} (hv : v ≠ 1) : ∃ y, v y ≠ y := by
  by_contra! h
  exact hv (Equiv.ext h)

omit [Finite X] in
/-- Such a group is 2-transitive. -/
theorem two_pretransitive_of_card_eq_succ (hℓ : ℓ.Prime) (hcard : Nat.card X = ℓ + 1)
    {v : Equiv.Perm X} (hvG : v ∈ G) (hv : orderOf v = ℓ) :
    MulAction.IsMultiplyPretransitive G X 2 := by
  obtain ⟨y, hy⟩ := exists_moved (v := v) (by
    rintro rfl; rw [orderOf_one] at hv; exact hℓ.one_lt.ne hv)
  refine TauCeti.is_two_pretransitive_of_card_eq_succ_of_smul_ne hℓ hcard
    (a := (⟨v, hvG⟩ : G)) (y := y) ?_ hy
  have : (⟨v, hvG⟩ : G) ^ ℓ = 1 := Subtype.ext (by simp [← hv, pow_orderOf_eq_one])
  rw [this, one_smul]

omit [Finite X] in
/-- A normal subgroup `≠ 1` has order divisible by `ℓ`. -/
theorem dvd_card_of_normal (hℓ : ℓ.Prime) (hcard : Nat.card X = ℓ + 1)
    (h2 : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ ℓ + 1 ∧ r ∣ ℓ + 1)
    {v : Equiv.Perm X} (hvG : v ∈ G) (hv : orderOf v = ℓ) (N : Subgroup G) [N.Normal]
    (hN : N ≠ ⊥) : ℓ ∣ Nat.card N := by
  obtain ⟨q, r, hq, hr, hqr, hqd, hrd⟩ := h2
  exact TauCeti.prime_dvd_natCard_of_normal_of_card_eq_succ hℓ hcard hq hr hqr
    (hcard ▸ hqd) (hcard ▸ hrd) (a := (⟨v, hvG⟩ : G)) (by rw [Subgroup.orderOf_mk, hv]) N hN

/-- **A normal subgroup `≠ 1` has all the elements of order `ℓ`.** -/
theorem mem_of_normal_of_pow_eq_one (hℓ : ℓ.Prime) (hcard : Nat.card X = ℓ + 1)
    (h2 : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ ℓ + 1 ∧ r ∣ ℓ + 1)
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) (v : G) (hv : v ^ ℓ = 1) : v ∈ N := by
  by_cases h1 : v = 1
  · exact h1 ▸ one_mem N
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have ho : orderOf v = ℓ := orderOf_eq_prime hv h1
  have hd := dvd_card_of_normal hℓ hcard h2 v.2 ((Subgroup.orderOf_coe v).trans ho) N hN
  have hi : ¬ ℓ ∣ N.index := fun h => not_sq_dvd_card hℓ hcard G (by
    rw [← N.card_mul_index, sq]; exact mul_dvd_mul hd h)
  rw [← QuotientGroup.eq_one_iff, ← orderOf_eq_one_iff]
  have h3 : orderOf (v : G ⧸ N) ∣ ℓ := orderOf_dvd_of_pow_eq_one (by
    rw [← QuotientGroup.mk_pow, hv, QuotientGroup.mk_one])
  rcases (Nat.dvd_prime hℓ).1 h3 with h | h
  · exact h
  · exact (hi (h ▸ orderOf_dvd_natCard (v : G ⧸ N))).elim

/-- **Two elements `≠ 1` do not commute up to conjugation.** -/
theorem exists_not_commute_conj (hℓ : ℓ.Prime) (hcard : Nat.card X = ℓ + 1)
    (h2 : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ ℓ + 1 ∧ r ∣ ℓ + 1)
    {v : Equiv.Perm X} (hvG : v ∈ G) (hv : orderOf v = ℓ) {x y : G} (hx : x ≠ 1) (hy : y ≠ 1) :
    ∃ g : G, ¬ Commute x (g * y * g⁻¹) := by
  by_contra! hcon
  have ht := two_pretransitive_of_card_eq_succ (G := G) hℓ hcard hvG hv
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
  obtain ⟨q, r, hq, hr, hqr, hqd, hrd⟩ := h2
  rw [← hcard, hd] at hqd hrd
  exact hqr (((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hqd)).trans
    ((Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow hrd)).symm)

/-- **An element that normalises `⟨v⟩` and does not commute with `v`**, by Burnside's transfer
theorem. -/
theorem exists_normalizes_not_commute (hℓ : ℓ.Prime) (hcard : Nat.card X = ℓ + 1)
    (h2 : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ ℓ + 1 ∧ r ∣ ℓ + 1)
    {v : Equiv.Perm X} (hvG : v ∈ G) (hv : orderOf v = ℓ) :
    ∃ m ∈ G, m * v * m⁻¹ ∈ Subgroup.zpowers v ∧ ¬ Commute m v := by
  by_contra! hcon
  have : Fact ℓ.Prime := ⟨hℓ⟩
  set a : G := ⟨v, hvG⟩ with ha
  have hao : orderOf a = ℓ := by rw [ha, Subgroup.orderOf_mk, hv]
  have hcV : Nat.card (Subgroup.zpowers a) = ℓ := by rw [Nat.card_zpowers, hao]
  have hpV : IsPGroup ℓ (Subgroup.zpowers a) := IsPGroup.of_card (n := 1) (by rw [hcV, pow_one])
  let P : Sylow ℓ G := hpV.toSylow fun h => not_sq_dvd_card hℓ hcard G (by
    rw [← (Subgroup.zpowers a).card_mul_index, hcV, sq]; exact mul_dvd_mul_left _ h)
  have hP : Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G) := by
    intro m hm
    have h3 : m * a * m⁻¹ ∈ Subgroup.zpowers a :=
      (Subgroup.mem_normalizer_iff.1 hm a).1 (Subgroup.mem_zpowers a)
    obtain ⟨i, hi⟩ := h3
    have h4 : Commute m a := Subtype.ext
      (hcon m.1 m.2 ⟨i, by simpa [ha] using congrArg Subtype.val hi⟩).eq
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨j, rfl⟩
    exact ((h4.zpow_right j).eq).symm
  have hdvd : ℓ + 1 ∣ Nat.card G := by
    obtain ⟨x⟩ : Nonempty X := (Nat.card_pos_iff.1 (by omega : 0 < Nat.card X)).1
    rw [← hcard, ← MulAction.index_stabilizer_of_transitive G x]
    exact Subgroup.index_dvd_card _
  refine MonoidHom.not_dvd_card_ker_transferSylow P hP
    (dvd_card_of_normal hℓ hcard h2 hvG hv _ fun hbot => ?_)
  have h5 := (MonoidHom.ker_transferSylow_isComplement' P hP).card_mul_card
  rw [hbot, Subgroup.card_bot, one_mul] at h5
  have h6 : Nat.card (P : Subgroup G) = ℓ := hcV
  have h7 := Nat.le_of_dvd hℓ.pos (h6 ▸ h5 ▸ hdvd)
  omega

end OrbitCover.Squarefree
