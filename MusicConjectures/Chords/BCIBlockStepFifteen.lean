module

public import MusicConjectures.Chords.BCIBlockStep
public import Mathlib.GroupTheory.NoncommCoprod

/-!
# The cyclic step on 7 blocks of 15 points

`blockStep_seven_fifteen : BlockStep 7 15`. The notation is that of `BCIBlockStep.lean`: `u` and `w`
of order 7 send the block `i` to the block `i + 1`, and `K` is the group of the elements of `H` that
keep each block. Here `15 > 2 * 7`, so an element of order 7 can have one or two cycles on a block.

* If 49 divides the order of a transitive group on a block, the group contains the alternating group
  (`alternatingGroup_le_of_sq_dvd`): it has an element that is one cycle of 7 points.
* If not, an element `v` of order 7 has two cycles and one fixed point, and an element of the group
  that commutes with `v` and is not a power of `v` exchanges the two cycles
  (`mul_mem_zpowers_of_commute_fifteen`). If `K` is faithful on each block, the proof of
  `eq_of_faithful` applies.
* If `K` is faithful on each block and 49 divides its order, the stabiliser in `K` of a point fixes
  exactly one point in each block (`exists_unique_fixed`). So the relation "the same stabiliser in
  `K`" cuts the points into 15 classes, with one point in each block. An element that turns each
  block in one cycle turns the 15 classes in one cycle, and `u` commutes with it. So `u` acts on the
  classes as an element whose order divides 7 and 15: it keeps each class. So does `w`, and `w u⁻¹`
  keeps each class and each block (`eq_of_faithful_fifteen`).

The proof on paper is in `notes/problems/bci-cyclic-step.md`, section 6.3.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

/-! ### The group of one block -/

section Block

variable {X : Type*} [Fintype X] [DecidableEq X] {ℓ : ℕ} {G : Subgroup (Equiv.Perm X)}

/-- **A primitive group on fewer than `3 ℓ` points whose order is a multiple of `ℓ ^ 2` contains the
alternating group.** -/
theorem alternatingGroup_le_of_sq_dvd [MulAction.IsPreprimitive G X] (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    (hX : Nat.card X < 3 * ℓ) (hG : ℓ ^ 2 ∣ Nat.card G) : alternatingGroup X ≤ G := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨S, hS⟩ := Sylow.exists_subgroup_card_pow_prime ℓ hG
  have hSp : IsPGroup ℓ S := IsPGroup.of_card hS
  have hcomm : ∀ a b : S, a * b = b * a :=
    (IsPGroup.isMulCommutative_of_card_eq_prime_sq hS).is_comm.comm
  -- a point `x` that `S` moves: its orbit has `ℓ` points
  obtain ⟨t, ht⟩ : ∃ t : S, t ≠ 1 := by
    have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.1 (by
      rw [hS]; exact Nat.one_lt_pow two_ne_zero hℓ.one_lt)
    exact exists_ne 1
  obtain ⟨x, hx⟩ := exists_moved (v := t.1.1) fun h => ht (Subtype.ext (Subtype.ext h))
  obtain ⟨n, hn⟩ := hSp.card_orbit x
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero, Nat.card_eq_one_iff_unique] at hn
    exact hx (congrArg Subtype.val
      (hn.1.elim ⟨t • x, ⟨t, rfl⟩⟩ ⟨x, MulAction.mem_orbit_self x⟩))
  have hn1 : n = 1 := by
    have h1 : ℓ ^ n < ℓ ^ 2 := by
      rw [← hn]
      exact (Finite.card_subtype_le _).trans_lt (hX.trans_le (by rw [sq]; gcongr))
    have := (Nat.pow_lt_pow_iff_right hℓ.one_lt).1 h1
    omega
  rw [hn1, pow_one] at hn
  -- an element `g ≠ 1` that fixes `x` fixes its orbit, so it is one cycle
  obtain ⟨g, hg1⟩ : ∃ g : MulAction.stabilizer S x, g ≠ 1 := by
    have h1 := (MulAction.stabilizer S x).card_mul_index
    rw [MulAction.index_stabilizer, ← Nat.card_coe_set_eq, hn, hS, sq] at h1
    have : Nontrivial (MulAction.stabilizer S x) := Finite.one_lt_card_iff_nontrivial.1 (by
      rw [Nat.eq_of_mul_eq_mul_right hℓ.pos h1]; exact hℓ.one_lt)
    exact exists_ne 1
  set a : Equiv.Perm X := g.1.1.1 with ha
  have ha1 : a ≠ 1 := fun h => hg1 (Subtype.ext (Subtype.ext (Subtype.ext h)))
  have hao : orderOf a = ℓ := by
    refine orderOf_eq_prime (pow_eq_one_of_card_lt hℓ (hX.trans_le (by rw [sq]; gcongr))
      (k := 2) ?_) ha1
    have h1 : g.1 ^ ℓ ^ 2 = 1 := hS ▸ pow_card_eq_one'
    exact congrArg (fun s : S => s.1.1) h1
  have hfix : ∀ y ∈ MulAction.orbit S x, a y = y := by
    rintro _ ⟨s, rfl⟩
    have h1 : g.1 • s • x = s • g.1 • x := by rw [← mul_smul, hcomm, mul_smul]
    rw [MulAction.mem_stabilizer_iff.1 g.2] at h1
    exact h1
  have hsupp : a.supportFinset.card + ℓ ≤ Nat.card X := by
    have h1 : (MulAction.orbit S x).ncard ≤ (↑(a.supportFinsetᶜ) : Set X).ncard :=
      Set.ncard_le_ncard (fun y hy => by simpa using hfix y hy)
    rw [← Nat.card_coe_set_eq, hn, Set.ncard_coe_finset, Finset.card_compl] at h1
    have h2 := a.supportFinset.card_le_univ
    rw [Nat.card_eq_fintype_card]
    omega
  have hcyc : a.IsCycle := isCycle_of_prime_order (hao ▸ hℓ) (by omega)
  have hs : a.supportFinset.card = ℓ := by rw [← hcyc.orderOf, hao]
  exact TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem inferInstance hℓ (by omega)
    hcyc hs g.1.1.2

theorem lt_seven_of_dvd_fifteen (d : ℕ) (h : d ∣ 15) (h1 : d ≠ 15) : d < 7 := by
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases d <;> omega

theorem sq_dvd_card_of_alternatingGroup_le (h15 : Nat.card X = 15) (h : alternatingGroup X ≤ G) :
    7 ^ 2 ∣ Nat.card G := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  refine Dvd.dvd.trans ?_ (Subgroup.card_dvd_of_le h)
  rw [nat_card_alternatingGroup, h15]
  decide +kernel

/-- On 15 points, an element of order 7 of a group whose order is not a multiple of 49 moves 14
points. -/
theorem card_support_fifteen [MulAction.IsPretransitive G X] (h15 : Nat.card X = 15)
    (hG : ¬ 7 ^ 2 ∣ Nat.card G) {v : Equiv.Perm X} (hvG : v ∈ G) (hv : orderOf v = 7) :
    v.supportFinset.card = 14 := by
  have h7 : Nat.Prime 7 := by norm_num
  have hle : v.supportFinset.card ≤ 15 := by
    rw [← h15, Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
  obtain ⟨n, hn⟩ := cycleType_prime_order (hv ▸ h7)
  have hsum : v.supportFinset.card = (n + 1) * 7 := by
    rw [← sum_cycleType, hn, hv, Multiset.sum_replicate, smul_eq_mul]
  have hn1 : n ≠ 0 := by
    rintro rfl
    refine hG (sq_dvd_card_of_alternatingGroup_le h15 ?_)
    exact TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem
      (isPreprimitive_of_orderOf h7 (h15 ▸ lt_seven_of_dvd_fifteen) hvG hv) h7 (by omega)
      (isCycle_of_prime_order (hv ▸ h7) (by omega)) hsum hvG
  omega

theorem normalMem_seven_fifteen : NormalMem 7 15 := by
  intro X _ G _ hcard N _ hN v hv
  classical
  have := Fintype.ofFinite X
  have h7 : Nat.Prime 7 := by norm_num
  have : Fact (Nat.Prime 7) := ⟨h7⟩
  by_cases hv1 : v = 1
  · exact hv1 ▸ one_mem N
  have hvo := orderOf_eq_prime hv hv1
  have hP : MulAction.IsPreprimitive G X := isPreprimitive_of_orderOf h7
    (hcard ▸ lt_seven_of_dvd_fifteen) v.2 ((Subgroup.orderOf_coe v).trans hvo)
  by_cases hG : 7 ^ 2 ∣ Nat.card G
  · exact mem_of_alternatingGroup_le (by omega)
      (alternatingGroup_le_of_sq_dvd h7 (by norm_num) (by omega) hG) N hN (by decide) hv
  · refine mem_of_dvd_card h7 hG N (dvd_card_of_normal h7 (hvo ▸ orderOf_dvd_natCard v)
      (hcard ▸ by decide +kernel) Nat.prime_five (hcard ▸ by norm_num) (by omega)
      (fun b hb => ?_) N hN) hv
    rw [hcard] at hb
    rcases b with _ | _ | b
    · norm_num
    · norm_num
    · have := Nat.one_le_pow b 5 (by norm_num)
      rw [pow_succ, pow_succ] at hb
      omega

theorem blockFacts_seven_fifteen : BlockFacts 7 15 :=
  ⟨by norm_num, by norm_num, lt_seven_of_dvd_fifteen, by decide +kernel, normalMem_seven_fifteen⟩

/-- **Two elements that commute with `v` and are not powers of `v`: their product is a power of
`v`**, on 15 points, for `v` of order 7. -/
theorem mul_mem_zpowers_of_commute_fifteen [MulAction.IsPretransitive G X] (h15 : Nat.card X = 15)
    (hG : ¬ 7 ^ 2 ∣ Nat.card G) {v c c' : Equiv.Perm X} (hvG : v ∈ G) (hv : orderOf v = 7)
    (hcG : c ∈ G) (hcG' : c' ∈ G) (h : Commute c v) (h' : Commute c' v)
    (hc : c ∉ Subgroup.zpowers v) (hc' : c' ∉ Subgroup.zpowers v) :
    c * c' ∈ Subgroup.zpowers v := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hsupp := card_support_fifteen h15 hG hvG hv
  have hv7 : v ^ 7 = 1 := hv ▸ pow_orderOf_eq_one v
  -- one fixed point
  have hfix : ∀ x y, v x = x → v y = y → x = y := by
    have h1 : v.supportFinsetᶜ.card ≤ 1 := by
      rw [Finset.card_compl, hsupp, ← Nat.card_eq_fintype_card, h15]
    exact fun x y hx hy => Finset.card_le_one.1 h1 x (by simpa using hx) y (by simpa using hy)
  have hper : ∀ x, v x ≠ x → Function.minimalPeriod (v • ·) x = 7 := fun x hx =>
    ((Nat.dvd_prime (by norm_num)).1 (Function.IsPeriodicPt.minimalPeriod_dvd (by
      change (v • ·)^[7] x = x
      rw [smul_iterate, hv7]; rfl))).resolve_left fun h1 =>
        hx (Function.minimalPeriod_eq_one_iff_isFixedPt.1 h1)
  -- two cycles
  have htwo : ∀ x y z, v x ≠ x → v y ≠ y → v z ≠ z →
      v.SameCycle x y ∨ v.SameCycle y z ∨ v.SameCycle x z := by
    intro x y z hx hy hz
    by_contra! hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    let C : X → Finset X := fun x => Finset.univ.filter fun y => v.SameCycle x y
    have hC : ∀ x, v x ≠ x → (C x).card = 7 := fun x hx => by
      rw [← hper x hx, MulAction.minimalPeriod_eq_card, ← Nat.card_eq_fintype_card,
        ← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun y => ?_)
      simp only [C, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨fun ⟨i, hi⟩ => ⟨⟨v ^ i, i, rfl⟩, hi⟩, fun ⟨⟨_, i, rfl⟩, hi⟩ => ⟨i, hi⟩⟩
    have hdisj : ∀ x y, ¬ v.SameCycle x y → Disjoint (C x) (C y) := fun x y hxy =>
      Finset.disjoint_left.2 fun t ht ht' => hxy
        ((Finset.mem_filter.1 ht).2.trans (Finset.mem_filter.1 ht').2.symm)
    have h4 := Finset.card_le_univ (C x ∪ C y ∪ C z)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdisj _ _ h3, hdisj _ _ h2⟩),
      Finset.card_union_of_disjoint (hdisj _ _ h1), hC x hx, hC y hy, hC z hz,
      ← Nat.card_eq_fintype_card, h15] at h4
    omega
  have hmove : ∀ {d : Equiv.Perm X}, Commute d v → ∀ x, v x ≠ x → v (d x) ≠ d x :=
    fun {d} hd x hx h1 => hx (d.injective (by
      rw [← Equiv.Perm.mul_apply, hd.eq, Equiv.Perm.mul_apply, h1]))
  -- an element that keeps one cycle is a power of `v`
  have key : ∀ {c : Equiv.Perm X}, c ∈ G → Commute c v → ∀ x, v x ≠ x → v.SameCycle x (c x) →
      c ∈ Subgroup.zpowers v := by
    rintro c hcG hcv x hx ⟨i, hi⟩
    obtain ⟨d, hd⟩ : ∃ d, d = (v ^ i)⁻¹ * c := ⟨_, rfl⟩
    have hdv : Commute d v := hd ▸ ((Commute.refl v).zpow_left i).inv_left.mul_left hcv
    have hdG : d ∈ G := hd ▸ mul_mem (inv_mem (zpow_mem hvG i)) hcG
    have hdx : d x = x := by rw [hd, Equiv.Perm.mul_apply, ← hi, Equiv.Perm.inv_eq_iff_eq]
    have hdC : ∀ y, v.SameCycle x y → d y = y := by
      rintro _ ⟨j, rfl⟩
      rw [← Equiv.Perm.mul_apply, (hdv.zpow_right j).eq, Equiv.Perm.mul_apply, hdx]
    have hd7 : d ^ 7 = 1 := by
      refine Equiv.ext fun y => ?_
      by_cases hy : v y = y
      · refine pow_apply_eq_self_of_apply_eq_self (hfix _ _ ?_ hy) 7
        rw [← Equiv.Perm.mul_apply, ← hdv.eq, Equiv.Perm.mul_apply, hy]
      by_cases hxy : v.SameCycle x y
      · exact pow_apply_eq_self_of_apply_eq_self (hdC y hxy) 7
      -- on the other cycle, `d` is a power of `v`
      have h1 : ¬ v.SameCycle x (d y) := fun h1 => hxy (by
        have := d.injective (hdC _ h1)
        rwa [this] at h1)
      obtain ⟨j, hj⟩ : v.SameCycle y (d y) := by
        rcases htwo x y (d y) hx hy (hmove hdv y hy) with h2 | h2 | h2
        exacts [(hxy h2).elim, h2, (h1 h2).elim]
      have h2 : ∀ n : ℕ, (d ^ n) y = ((v ^ j) ^ n) y := fun n => by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ, Equiv.Perm.mul_apply, ← hj, ← Equiv.Perm.mul_apply,
            ((hdv.zpow_right j).pow_left n).eq, Equiv.Perm.mul_apply, ih, ← Equiv.Perm.mul_apply,
            ← pow_succ']
      rw [h2, ← zpow_natCast, zpow_comm, zpow_natCast, hv7, one_zpow]
    have hd1 : d = 1 := by
      by_contra hd1
      have hdo := orderOf_eq_prime hd7 hd1
      -- `⟨v⟩` and `⟨d⟩` make a group of 49 elements
      let v' : G := ⟨v, hvG⟩
      let d' : G := ⟨d, hdG⟩
      have hcomm : ∀ (a : Subgroup.zpowers v') (b : Subgroup.zpowers d'),
          Commute ((Subgroup.zpowers v').subtype a) ((Subgroup.zpowers d').subtype b) := by
        rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
        have h1 : Commute v' d' := Subtype.ext hdv.eq.symm
        exact (h1.zpow_left i).zpow_right j
      have hinj : Function.Injective (MonoidHom.noncommCoprod _ _ hcomm) := by
        refine (MonoidHom.noncommCoprod_injective _ _ _).2
          ⟨Subtype.val_injective, Subtype.val_injective, ?_⟩
        rw [Subgroup.range_subtype, Subgroup.range_subtype, Subgroup.disjoint_def]
        rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
        have h1 : d ^ j = v ^ i := congrArg Subtype.val hj
        have h2 : (v ^ i) x = x := by
          rw [← h1]; exact zpow_apply_eq_self_of_apply_eq_self hdx j
        have h3 := MulAction.zpow_smul_eq_iff_minimalPeriod_dvd.1 (show v ^ i • x = x from h2)
        rw [hper x hx, ← hv, orderOf_dvd_iff_zpow_eq_one] at h3
        exact Subtype.ext h3
      refine hG (Dvd.dvd.trans ?_ (Subgroup.card_dvd_of_injective _ hinj))
      rw [Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers, Subgroup.orderOf_mk,
        Subgroup.orderOf_mk, hv, hdo]
      norm_num
    exact ⟨i, (inv_mul_eq_one.1 (hd.symm.trans hd1))⟩
  obtain ⟨x, hx⟩ := exists_moved (v := v) (by rintro rfl; simp at hv)
  have hx' := hmove h' x hx
  refine key (mul_mem hcG hcG') (h.mul_left h') x hx ?_
  rcases htwo x (c' x) (c (c' x)) hx hx' (hmove h _ hx') with h1 | h1 | h1
  · exact (hc' (key hcG' h' x hx h1)).elim
  · exact (hc (key hcG h _ hx' h1)).elim
  · exact h1

/-- On 15 points, a group whose order is a multiple of 49 does not fix two points. -/
theorem eq_of_fixed_fifteen (h15 : Nat.card X = 15) (hG : 7 ^ 2 ∣ Nat.card G) {p q : X}
    (hp : ∀ g ∈ G, g p = p) (hq : ∀ g ∈ G, g q = q) : p = q := by
  by_contra hpq
  have hT : ∀ g ∈ G, ∀ x, (g x ≠ p ∧ g x ≠ q) ↔ (x ≠ p ∧ x ≠ q) := fun g hg x => by
    rw [g.injective.ne_iff' (hp g hg), g.injective.ne_iff' (hq g hg)]
  set φ := restrictHom (S := fun x => x ≠ p ∧ x ≠ q) G hT with hφ
  have hinj : Function.Injective φ := (injective_iff_map_eq_one φ).2 fun g hg => by
    refine Subtype.ext (Equiv.ext fun x => ?_)
    by_cases hx : x ≠ p ∧ x ≠ q
    · exact congrArg Subtype.val (Equiv.congr_fun hg ⟨x, hx⟩)
    · rcases (by tauto : x = p ∨ x = q) with rfl | rfl
      exacts [hp g.1 g.2, hq g.1 g.2]
  have hc : Nat.card {x // x ≠ p ∧ x ≠ q} < 2 * 7 := by
    have h1 : (Finset.univ.filter fun x => x ≠ p ∧ x ≠ q) = ({p, q} : Finset X)ᶜ := by
      ext x; simp
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, h1, Finset.card_compl,
      Finset.card_pair hpq, ← Nat.card_eq_fintype_card, h15]
    norm_num
  refine not_sq_dvd_card (by norm_num) hc φ.range (hG.trans ?_)
  rw [Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv]

/-- **A group on 15 points whose order is a multiple of 49, 11 and 13 fixes a point**, if it does
not contain the alternating group. -/
theorem exists_fixed_fifteen (h15 : Nat.card X = 15) (h49 : 7 ^ 2 ∣ Nat.card G)
    (h11 : 11 ∣ Nat.card G) (h13 : 13 ∣ Nat.card G) (hA : ¬ alternatingGroup X ≤ G) :
    ∃ p, ∀ g ∈ G, g p = p := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  by_contra! hcon
  -- an element `e` of order 13 is one cycle, with two fixed points
  obtain ⟨e, he⟩ := exists_prime_orderOf_dvd_card' 13 h13
  have he' : orderOf e.1 = 13 := (Subgroup.orderOf_coe e).trans he
  obtain ⟨hcyc, hs⟩ := isCycle_of_orderOf (by norm_num) (by omega) he'
  obtain ⟨p, q, hfix⟩ := exists_fixed (by norm_num) (by omega) (by omega) (by omega) he'
  obtain ⟨y0, hy0⟩ := exists_moved (v := e.1) fun h => by rw [h, orderOf_one] at he'; omega
  -- one of the orbits of `p` and `q` does not meet the cycle
  have hor : (∀ g ∈ G, g p = p ∨ g p = q) ∨ ∀ g ∈ G, g q = p ∨ g q = q := by
    by_contra! h
    obtain ⟨⟨g, hg, hg1⟩, g', hg', hg2⟩ := h
    have hcy : ∀ x, e.1 x ≠ x → x ∈ MulAction.orbit G y0 := fun x hx => by
      obtain ⟨i, hi⟩ := hcyc.sameCycle hy0 hx
      exact ⟨e ^ i, hi⟩
    have hback : ∀ (g : Equiv.Perm X) (_ : g ∈ G) (x : X), (g x ≠ p ∧ g x ≠ q) →
        x ∈ MulAction.orbit G y0 := fun g hg x hx => by
      have h1 := hcy (g x) fun h => by rcases (hfix _).1 h with h | h; exacts [hx.1 h, hx.2 h]
      rw [← MulAction.orbit_eq_iff.2 h1]
      exact ⟨⟨g, hg⟩⁻¹, by change g⁻¹ (g x) = x; simp⟩
    have hall : ∀ x, x ∈ MulAction.orbit G y0 := fun x => by
      by_cases hx : e.1 x = x
      · rcases (hfix x).1 hx with rfl | rfl
        exacts [hback g hg _ hg1, hback g' hg' _ hg2]
      · exact hcy x hx
    have : MulAction.IsPretransitive G X :=
      (MulAction.isPretransitive_iff_orbit_eq_univ y0).2 (Set.eq_univ_of_forall hall)
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' 11 h11
    exact hA (alternatingGroup_le_of_orderOf (by norm_num) (by omega) (by omega) a.2
      ((Subgroup.orderOf_coe a).trans ha))
  -- so a subgroup of order 49 fixes `p` and `q`
  have key : ∀ p q : X, (∀ g ∈ G, g p = p ∨ g p = q) → False := by
    intro p q hor
    obtain ⟨g, hg, hgp⟩ := hcon p
    have hgq := (hor g hg).resolve_left hgp
    have hor' : ∀ h ∈ G, h q = p ∨ h q = q := fun h hh => by
      have h1 := hor _ (mul_mem hh hg)
      rwa [Equiv.Perm.mul_apply, hgq] at h1
    have hpq : p ≠ q := fun h => hgp (hgq.trans h.symm)
    obtain ⟨S, hS⟩ := Sylow.exists_subgroup_card_pow_prime 7 h49
    have hfixS : ∀ s ∈ S, s.1 p = p := fun s hs => by
      refine (hor s.1 s.2).resolve_right fun h1 => ?_
      have h2 : s.1 q = p := (hor' s.1 s.2).resolve_right fun h2 =>
        hpq (s.1.injective (h1.trans h2.symm))
      have h3 : (s.1 ^ 2) p = p := by rw [sq, Equiv.Perm.mul_apply, h1, h2]
      have h4 : s.1 ^ 49 = 1 := by
        have h5 : (⟨s, hs⟩ : S) ^ 7 ^ 2 = 1 := hS ▸ pow_card_eq_one'
        exact congrArg (fun s : S => s.1.1) h5
      have h5 : (s.1 ^ (2 * 24 + 1)) p = q := by
        rw [pow_succ', pow_mul, Equiv.Perm.mul_apply, pow_apply_eq_self_of_apply_eq_self h3, h1]
      rw [show 2 * 24 + 1 = 49 from rfl, h4] at h5
      exact hpq h5
    refine hpq (eq_of_fixed_fifteen (G := S.map G.subtype) h15 ?_ ?_ ?_)
    · rw [Subgroup.card_map_of_injective G.subtype_injective, hS]
    · rintro _ ⟨s, hs, rfl⟩
      exact hfixS s hs
    · rintro _ ⟨s, hs, rfl⟩
      exact (hor' s.1 s.2).resolve_left fun h1 =>
        hpq (s.1.injective ((hfixS s hs).trans h1.symm))
  rcases hor with h | h
  · exact key p q h
  · exact key q p fun g hg => (h g hg).symm

end Block

/-! ### The faithful case -/

section Faithful

variable {Y : Type} [Finite Y] {H : Subgroup (Equiv.Perm Y)} {β : Y → ZMod 7}

/-- **If 49 divides the order of `K`, faithful on each block, the stabiliser in `K` of a point fixes
exactly one point in each block**, and it is the stabiliser of this point. -/
theorem exists_unique_fixed (hcard : ∀ i, Nat.card {x // β x = i} = 15)
    (hK : 7 ^ 2 ∣ Nat.card (blockKer H β)) (hinj : ∀ i, Function.Injective (blockHom H β i))
    {z : Equiv.Perm Y} (hz : z ∈ blockKer H β) (hzc : ∀ x y, β x = β y → z.SameCycle x y) (y : Y) :
    (∀ i, ∃ x, β x = i ∧ ∀ k ∈ blockKer H β, k x = x ↔ k y = y) ∧
      ∀ x x', β x = β x' → (∀ k ∈ blockKer H β, k y = y → k x = x) →
        (∀ k ∈ blockKer H β, k y = y → k x' = x') → x = x' := by
  classical
  have := Fintype.ofFinite Y
  have h7 : Nat.Prime 7 := by norm_num
  set K := blockKer H β with hKdef
  -- the stabilisers have index 15
  have hindex : ∀ x : Y, Nat.card (MulAction.stabilizer K x) * 15 = Nat.card K := fun x => by
    rw [← (MulAction.stabilizer K x).card_mul_index, MulAction.index_stabilizer,
      ← Nat.card_coe_set_eq, ← hcard (β x)]
    congr 1
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x' => ⟨fun h => ?_, ?_⟩)
    · obtain ⟨k, hk⟩ := hzc x x' h.symm
      exact ⟨⟨z ^ k, zpow_mem hz k⟩, hk⟩
    · rintro ⟨k, rfl⟩
      exact k.2.2 x
  -- the order of `K`
  have hA : ∀ i, alternatingGroup {x // β x = i} ≤ (⊤ : Subgroup K).map (blockHom H β i) := by
    intro i
    have := isPretransitive_map (i := i) (L := ⊤) (z := ⟨z, hz⟩) trivial hzc
    have hc : 7 ^ 2 ∣ Nat.card ((⊤ : Subgroup K).map (blockHom H β i)) := by
      rwa [Subgroup.card_map_of_injective (hinj i), Subgroup.card_top]
    have : Fact (Nat.Prime 7) := ⟨h7⟩
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' 7 ((dvd_pow_self 7 two_ne_zero).trans hc)
    have := isPreprimitive_of_orderOf h7 (hcard i ▸ lt_seven_of_dvd_fifteen) a.2
      ((Subgroup.orderOf_coe a).trans ha)
    exact alternatingGroup_le_of_sq_dvd h7 (by norm_num) (by rw [hcard]; norm_num) hc
  have hnt : ∀ i, Nontrivial {x // β x = i} := fun i =>
    Finite.one_lt_card_iff_nontrivial.1 (by rw [hcard]; norm_num)
  have hAc : ∀ i, Nat.card (alternatingGroup {x // β x = i}) = Nat.factorial 15 / 2 := fun i => by
    have := hnt i
    rw [nat_card_alternatingGroup, hcard]
  -- the group `J` that the stabiliser of `y` induces on the block `i`
  set J : ∀ i, Subgroup (Equiv.Perm {x // β x = i}) := fun i =>
    (MulAction.stabilizer K y).map (blockHom H β i) with hJ
  have hJc : ∀ i, Nat.card (J i) = Nat.card (MulAction.stabilizer K y) := fun i =>
    Subgroup.card_map_of_injective (hinj i)
  have hdvd : Nat.factorial 15 / 2 ∣ Nat.card (MulAction.stabilizer K y) * 15 := by
    rw [hindex, ← hAc 0, ← Subgroup.card_top (G := K), ← Subgroup.card_map_of_injective (hinj 0)]
    exact Subgroup.card_dvd_of_le (hA 0)
  have hdvd' : 7 ^ 2 * 11 * 13 ∣ Nat.card (MulAction.stabilizer K y) := by
    refine Nat.dvd_of_mul_dvd_mul_right (by norm_num : 0 < 15) (Dvd.dvd.trans ?_ hdvd)
    decide +kernel
  have hJA : ∀ i, ¬ alternatingGroup {x // β x = i} ≤ J i := fun i h => by
    have h1 := Subgroup.card_dvd_of_le h
    rw [hAc, hJc] at h1
    have h2 : Nat.card K ∣ Nat.factorial 15 := by
      rw [← Subgroup.card_top (G := K), ← Subgroup.card_map_of_injective (hinj i), ← hcard i,
        ← Nat.card_perm]
      exact Subgroup.card_subgroup_dvd_card _
    have h3 := Nat.le_of_dvd (Nat.factorial_pos 15) h2
    have h4 := Nat.le_of_dvd Nat.card_pos h1
    rw [← hindex y] at h3
    have h5 : Nat.factorial 15 < Nat.factorial 15 / 2 * 15 := by decide +kernel
    omega
  constructor
  · intro i
    obtain ⟨p, hp⟩ := exists_fixed_fifteen (hcard i) (hJc i ▸ (Dvd.intro _ rfl).trans
      ((Dvd.intro _ rfl).trans hdvd')) (hJc i ▸ (Dvd.intro_left _ rfl).trans
      ((Dvd.intro _ rfl).trans hdvd')) (hJc i ▸ (Dvd.intro_left _ rfl).trans hdvd') (hJA i)
    refine ⟨p.1, p.2, ?_⟩
    have h1 : MulAction.stabilizer K y ≤ MulAction.stabilizer K p.1 := fun k hk =>
      congrArg Subtype.val (hp _ (Subgroup.mem_map_of_mem _ hk))
    have h2 := Subgroup.eq_of_le_of_card_ge h1 (by
      have h3 := hindex p.1
      have h4 := hindex y
      omega)
    exact fun k hk => (SetLike.ext_iff.1 h2 ⟨k, hk⟩).symm
  · intro x x' hxx h1 h2
    refine congrArg Subtype.val (eq_of_fixed_fifteen (G := J (β x)) (hcard _) (p := ⟨x, rfl⟩)
      (q := ⟨x', hxx.symm⟩) (hJc _ ▸ (Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans hdvd'))
      ?_ ?_)
    · rintro _ ⟨k, hk, rfl⟩
      exact Subtype.ext (h1 k.1 k.2 hk)
    · rintro _ ⟨k, hk, rfl⟩
      exact Subtype.ext (h2 k.1 k.2 hk)

/-- **If `K` is faithful on each block and 49 divides its order, `w = u`.** -/
theorem eq_of_faithful_fifteen (hcard : ∀ i, Nat.card {x // β x = i} = 15)
    (hK : 7 ^ 2 ∣ Nat.card (blockKer H β)) (hinj : ∀ i, Function.Injective (blockHom H β i))
    {u w z z' : Equiv.Perm Y} (huH : u ∈ H) (hwH : w ∈ H) (hu : u ^ 7 = 1) (hw : w ^ 7 = 1)
    (hβu : ∀ x, β (u x) = β x + 1) (hβw : ∀ x, β (w x) = β x + 1) (hz : z ∈ blockKer H β)
    (hz' : z' ∈ blockKer H β) (hzc : ∀ x y, β x = β y → z.SameCycle x y)
    (hzc' : ∀ x y, β x = β y → z'.SameCycle x y) (hzu : Commute u z) (hzw : Commute w z') :
    w = u := by
  -- `R x y`: the points `x` and `y` have the same stabiliser in `K`
  let R : Y → Y → Prop := fun x y => ∀ k ∈ blockKer H β, k x = x ↔ k y = y
  have hsymm : ∀ {x y}, R x y → R y x := fun h k hk => (h k hk).symm
  have htrans : ∀ {x y t}, R x y → R y t → R x t := fun h h' k hk => (h k hk).trans (h' k hk)
  have hconj : ∀ {g : Equiv.Perm Y} {c : ZMod 7}, g ∈ H → (∀ x, β (g x) = β x + c) →
      ∀ {x y}, R x y → R (g x) (g y) := by
    intro g c hg hgc x y h k hk
    have hk' := conj_mem_blockKer (inv_mem hg) (c := -c)
      (fun x => by rw [shift_inv hgc, sub_eq_add_neg]) hk
    have e : ∀ x, (g⁻¹ * k * g⁻¹⁻¹) x = x ↔ k (g x) = g x := fun x => by
      rw [inv_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
    rw [← e, ← e]
    exact h _ hk'
  have hclass := exists_unique_fixed hcard hK hinj hz hzc
  -- an element that commutes with a full cycle of the blocks keeps each class
  have key : ∀ t ζ : Equiv.Perm Y, t ∈ H → t ^ 7 = 1 → (∀ x, β (t x) = β x + 1) →
      ζ ∈ blockKer H β → (∀ x y, β x = β y → ζ.SameCycle x y) → Commute t ζ →
      ∀ y, R (t y) y := by
    intro t ζ ht ht7 hβt hζ hζc htζ y
    have hζj : ∀ (j : ℤ) {x y}, R x y → R ((ζ ^ j) x) ((ζ ^ j) y) := fun j =>
      hconj (c := 0) (zpow_mem hζ.1 j) fun x => by rw [(zpow_mem hζ j).2, add_zero]
    have hζ15 : ζ ^ 15 = 1 := Equiv.ext fun x => by
      have h1 : IsFullCycle _ (blockHom H β (β x) ⟨ζ, hζ⟩) := IsFullCycle.of_sameCycle fun a b => by
        obtain ⟨k, hk⟩ := hζc a.1 b.1 (a.2.trans b.2.symm)
        exact ⟨k, by rw [← map_zpow]; exact Subtype.ext hk⟩
      have h2 := h1.pow_eq_one
      rw [hcard, ← map_pow] at h2
      exact blockHom_eq_one_iff.1 h2 x rfl
    obtain ⟨x, hx, hxy⟩ := (hclass (t y)).1 (β y)
    obtain ⟨k, rfl⟩ := hζc y x hx.symm
    have hn : ∀ n : ℕ, R ((t ^ n) y) ((ζ ^ (k * n)) y) := fun n => by
      induction n with
      | zero =>
        rw [Nat.cast_zero, mul_zero, zpow_zero, pow_zero]
        exact fun _ _ => Iff.rfl
      | succ n ih =>
        have h1 := hconj ht hβt ih
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
          (htζ.zpow_right _).eq, Equiv.Perm.mul_apply] at h1
        have h2 := htrans h1 (hζj (k * n) (hsymm hxy))
        rwa [← Equiv.Perm.mul_apply, ← zpow_add, show k * n + k = k * (n + 1 : ℕ) by
          push_cast; ring] at h2
    have h15 := hn 15
    rwa [show 15 = 7 * 2 + 1 from rfl, pow_succ, pow_mul, ht7, one_pow, one_mul,
      show k * ((7 * 2 + 1 : ℕ) : ℤ) = (15 : ℕ) * k by push_cast; ring, zpow_mul, zpow_natCast,
      hζ15, one_zpow] at h15
  refine Equiv.ext fun x => ?_
  have h1 := key u z huH hu hβu hz hzc hzu x
  have h2 := key w z' hwH hw hβw hz' hzc' hzw x
  exact (hclass x).2 _ _ ((hβw x).trans (hβu x).symm) (fun k hk => (h2 k hk).2)
    fun k hk => (h1 k hk).2

end Faithful

/-- **The step on 7 blocks of 15 points.** -/
theorem blockStep_seven_fifteen : BlockStep 7 15 := by
  refine blockFacts_seven_fifteen.blockStep ?_
  intro Y _ H P β hcard hPH hP u huP w hwP hu hw hβu hβw z hz z' hz' hzc hzc' hzu hzw hinj
  by_cases hK : 7 ^ 2 ∣ Nat.card (blockKer H β)
  · exact eq_of_faithful_fifteen hcard hK hinj (hPH huP) (hPH hwP) hu hw hβu hβw hz hz' hzc hzc' hzu
      hzw
  classical
  have := Fintype.ofFinite Y
  refine eq_of_faithful blockFacts_seven_fifteen hK (fun v k k' hv hk hk' h3 h4 => ?_) hcard hPH hP
    huP hwP hu hβu hβw hz hz' hzc hzc' hzu hzw (hinj 0)
  have := isPretransitive_map (i := 0) (L := ⊤) (z := ⟨z, hz⟩) trivial hzc
  have hmem : ∀ k : blockKer H β,
      blockHom H β 0 k ∈ Subgroup.zpowers (blockHom H β 0 v) ↔ k ∈ Subgroup.zpowers v := fun k => by
    rw [← MonoidHom.map_zpowers]; exact Subgroup.mem_map_iff_mem (hinj 0)
  rw [← hmem, map_mul]
  exact mul_mem_zpowers_of_commute_fifteen (G := (⊤ : Subgroup _).map (blockHom H β 0)) (hcard 0)
    (by rwa [Subgroup.card_map_of_injective (hinj 0), Subgroup.card_top])
    (Subgroup.mem_map_of_mem _ trivial) ((orderOf_injective _ (hinj 0) v).trans hv)
    (Subgroup.mem_map_of_mem _ trivial) (Subgroup.mem_map_of_mem _ trivial) (hk.map _) (hk'.map _)
    (mt (hmem k).1 h3) (mt (hmem k').1 h4)

end OrbitCover.Squarefree
