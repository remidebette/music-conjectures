module

public import MusicConjectures.Chords.BCICyclicStepSucc
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# The cyclic step on three blocks of four points

`blockStep_three_four : BlockStep 3 4`. The permutations `u` and `w` of order 3 are in one
3-subgroup of `H`, both send the block `i` to the block `i + 1`, and each commutes with an element
of `H` that turns every block in one cycle. Then `u` and `w` are conjugate in `H`. The proof of
`BCICyclicStepSucc.lean` needs two primes in `ℓ + 1`, so it does not apply to `ℓ + 1 = 4`.

Let `K` be the group of the elements of `H` that keep each block, and `v = w u⁻¹ ≠ 1`.

* Some `q ≠ 1` of `K`, of order 3 on each block, commutes with `u` and `w`: a normal subgroup `≠ 1`
  of a 3-group has a central element `≠ 1` (`exists_mem_normal_commute`).
* Some `m` of `K` inverts `q` and commutes with `u`: on one block it is a word in the cycle and `q`,
  by a finite check on four points (`exists_word_four`). Some `m'` does the same for `w`.
* The elements of `K` that commute with `q` are powers of `q` on each block. So they commute with
  each other, their cubes are 1, and `m` inverts them. This applies to `v` and to `s = m⁻¹ m'`.
* A short computation then gives `s⁻² u s² = w` (`conj_sq_eq`).
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

/-! ### Two lemmas on groups -/

/-- A normal subgroup `≠ 1` of a finite `p`-group has an element `≠ 1` that commutes with all the
elements of the group. -/
theorem exists_mem_normal_commute {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) :
    ∃ q ∈ N, q ≠ 1 ∧ ∀ g : G, Commute g q := by
  have hG' : IsPGroup p (ConjAct G) := hG.of_equiv ConjAct.toConjAct
  have hd : p ∣ Nat.card N := (hG.to_subgroup N).card_eq_or_dvd.resolve_left fun h =>
    hN ((Subgroup.card_eq_one).1 h)
  obtain ⟨q, hq, h1⟩ := hG'.exists_fixed_point_of_prime_dvd_card_of_fixed_point N hd (a := 1)
    (fun g => smul_one g)
  refine ⟨q.1, q.2, fun h => h1 (Subtype.ext h.symm), fun g => ?_⟩
  have h2 := congrArg Subtype.val (hq (ConjAct.toConjAct g))
  rw [ConjAct.Subgroup.val_conj_smul, ConjAct.toConjAct_smul] at h2
  exact mul_inv_eq_iff_eq_mul.1 h2

/-- The computation of the step. -/
theorem conj_sq_eq {G : Type*} [Group G] {u v s m : G} (hum : Commute u m)
    (hm : m⁻¹ * v * m = v⁻¹) (hw : Commute (v * u) (m * s)) (hsv : Commute s v)
    (hv : v ^ 3 = 1) :
    (s ^ 2)⁻¹ * u * s ^ 2 = v * u := by
  set a := u * s * u⁻¹ with ha
  have h1 : v⁻¹ * a = s * v := by
    have e1 : v⁻¹ * a = m⁻¹ * (v * (m * u) * s) * u⁻¹ := by rw [← hm, ha]; group
    have e2 : v * (m * u) * s = m * s * (v * u) := by rw [← hum.eq, ← hw.eq]; group
    rw [e1, e2]; group
  have h2 : a = v ^ 2 * s := by
    rw [inv_mul_eq_iff_eq_mul, hsv.eq] at h1
    rw [h1, sq, mul_assoc]
  have h3 : u * s ^ 2 = a ^ 2 * u := by rw [ha, conj_pow]; group
  have h4 : a ^ 2 = v ^ 4 * s ^ 2 := by
    rw [h2, ((hsv.symm).pow_left 2).mul_pow, ← pow_mul]
  have h5 : v ^ 4 = v := by rw [pow_succ, hv, one_mul]
  rw [mul_assoc, h3, h4, h5, (hsv.symm.pow_right 2).eq]
  group

/-! ### Four points -/

/-- On four points, a cycle of length 4 and an element of order 3 give an element that inverts the
second. -/
theorem exists_word_fin_four : ∀ ζ κ : Equiv.Perm (Fin 4), (∀ x, ζ x ≠ x) → ζ ^ 2 ≠ 1 →
    κ ^ 3 = 1 → κ ≠ 1 → ∃ b : Bool,
      (ζ * κ ^ (bif b then 1 else 2) * ζ ^ 2) * κ * (ζ * κ ^ (bif b then 1 else 2) * ζ ^ 2)⁻¹ =
        κ⁻¹ := by
  decide +kernel

theorem exists_word_four {X : Type*} [Finite X] (hcard : Nat.card X = 4) {ζ κ : Equiv.Perm X}
    (hζ : ∀ x y, ζ.SameCycle x y) (h3 : κ ^ 3 = 1) (h1 : κ ≠ 1) : ∃ n : ℕ,
      (ζ * κ ^ n * ζ ^ 2) * κ * (ζ * κ ^ n * ζ ^ 2)⁻¹ = κ⁻¹ := by
  classical
  have := Fintype.ofFinite X
  have hF : Fintype.card X = 4 := Nat.card_eq_fintype_card.symm.trans hcard
  have hne : ∀ x, ζ x ≠ x := fun x hx => by
    have : Subsingleton X := ⟨fun a b => by
      have h4 : ∀ b, b = x := fun b => ((hζ x b).eq_of_left hx).symm
      rw [h4 a, h4 b]⟩
    have := Fintype.card_le_one_iff_subsingleton.2 this
    omega
  have hsq : ζ ^ 2 ≠ 1 := fun h => by
    obtain ⟨x⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
    have hc : ζ.IsCycle := ⟨x, hne x, fun y _ => hζ x y⟩
    have hs : ζ.supportFinset.card = 4 := by
      rw [← hF, ← Finset.card_univ]
      exact congrArg _ (Finset.eq_univ_iff_forall.2 fun x => mem_supportFinset_iff.2 (hne x))
    have h4 := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h)
    rw [hc.orderOf, hs] at h4
    omega
  let φ : Equiv.Perm X ≃* Equiv.Perm (Fin 4) := (Finite.equivFinOfCardEq hcard).permCongrHom
  obtain ⟨b, hb⟩ := exists_word_fin_four (φ ζ) (φ κ)
    (fun x h => hne ((Finite.equivFinOfCardEq hcard).symm x)
      ((Finite.equivFinOfCardEq hcard).injective (by simpa [φ] using h)))
    (by rw [← map_pow]; exact fun h => hsq (φ.injective (h.trans (map_one φ).symm)))
    (by rw [← map_pow, h3, map_one]) (fun h => h1 (φ.injective (h.trans (map_one φ).symm)))
  exact ⟨_, φ.injective (by simpa only [map_mul, map_inv, map_pow] using hb)⟩

/-! ### Three blocks of four points -/

/-- **The step on three blocks of four points.** -/
theorem blockStep_three_four : BlockStep 3 4 := by
  intro Y _ H P β hcard hPH hP u huP w hwP hu hw hβu hβw z hz z' hz' hzc hzc' hzu hzw
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : Nat.Prime 3 := Nat.prime_three
  by_cases hne : w = u
  · exact ⟨1, one_mem _, by simp [hne]⟩
  -- the element `v = w u⁻¹`
  have hvK : w * u⁻¹ ∈ blockKer H β := ⟨hPH (mul_mem hwP (inv_mem huP)), fun x => by
    rw [Equiv.Perm.mul_apply, hβw, shift_inv hβu, sub_add_cancel]⟩
  obtain ⟨v, hv⟩ : ∃ v : blockKer H β, v.1 = w * u⁻¹ := ⟨⟨_, hvK⟩, rfl⟩
  have hvP : v.1 ∈ P := hv ▸ mul_mem hwP (inv_mem huP)
  have hwe : w = v.1 * u := by rw [hv, inv_mul_cancel_right]
  -- an element `q ≠ 1` of `K` and of `P` that commutes with `u` and `w`
  obtain ⟨q, hqP, hq1, hqu, hqw⟩ : ∃ q : blockKer H β, q.1 ∈ P ∧ q ≠ 1 ∧ Commute u q.1 ∧
      Commute w q.1 := by
    let S : Subgroup (Equiv.Perm Y) :=
      { carrier := {g | g ∈ P ∧ ∃ c, ∀ x, β (g x) = β x + c}
        one_mem' := ⟨one_mem _, 0, fun x => (add_zero _).symm⟩
        mul_mem' := fun {a b} ⟨ha, c, hc⟩ ⟨hb, d, hd⟩ => ⟨mul_mem ha hb, d + c, fun x => by
          rw [Equiv.Perm.mul_apply, hc, hd, add_assoc]⟩
        inv_mem' := fun {g} ⟨hg, c, hc⟩ => ⟨inv_mem hg, -c, fun x => by
          rw [shift_inv hc, sub_eq_add_neg]⟩ }
    have hSP : S ≤ P := fun g hg => hg.1
    let N : Subgroup S := (blockKer H β).subgroupOf S
    have hN : N.Normal := ⟨fun a ha g => by
      obtain ⟨c, hc⟩ := g.2.2
      exact conj_mem_blockKer (hPH g.2.1) hc ha⟩
    have hvS : v.1 ∈ S := ⟨hvP, 0, fun x => by rw [v.2.2, add_zero]⟩
    have hN1 : N ≠ ⊥ := fun h => hne (by
      have h4 : (⟨v.1, hvS⟩ : S) ∈ N := v.2
      rw [h, Subgroup.mem_bot] at h4
      rw [hwe, congrArg Subtype.val h4]
      exact one_mul u)
    obtain ⟨q, hq, hq1, hqc⟩ := exists_mem_normal_commute (hP.to_le hSP) N hN1
    exact ⟨⟨q.1, hq⟩, q.2.1, fun h => hq1 (Subtype.ext (congrArg Subtype.val h :)),
      congrArg Subtype.val (hqc ⟨u, huP, 1, hβu⟩).eq, congrArg Subtype.val (hqc ⟨w, hwP, 1, hβw⟩).eq⟩
  -- block by block
  have hext : ∀ a b : blockKer H β, (∀ i, blockHom H β i a = blockHom H β i b) → a = b :=
    fun a b h => Subtype.ext (Equiv.ext fun x => blockHom_eq_iff.1 (h (β x)) x rfl)
  have htriv : ∀ t : Equiv.Perm Y, (∀ x, β (t x) = β x + 1) → ∀ (g : blockKer H β) (i : ZMod 3),
      Commute t g.1 → blockHom H β i g = 1 → g = 1 := by
    intro t ht g i htg hg
    refine Subtype.ext (Equiv.ext fun x => ?_)
    have h4 := blockHom_eq_one_iff.1 hg ((t ^ (i - β x).val) x) (by
      rw [shift_pow ht, ZMod.natCast_zmod_val, add_sub_cancel])
    have h5 := congrArg (fun f : Equiv.Perm Y => f x) (htg.pow_left (i - β x).val).eq
    simp only [Equiv.Perm.mul_apply] at h5
    rw [← h5] at h4
    exact (t ^ (i - β x).val).injective h4
  have hqi : ∀ i, orderOf (blockHom H β i q) = 3 := fun i =>
    orderOf_eq_prime (blockHom_pow_eq_one h3 (hcard i) hP hqP) fun h =>
      hq1 (htriv u hβu q i hqu h)
  have hqi3 : ∀ i, blockHom H β i q ^ 3 = 1 := fun i => orderOf_dvd_iff_pow_eq_one.1 (hqi i).dvd
  -- the elements of `K` that commute with `q`
  have hC : ∀ a : blockKer H β, Commute a q → ∀ i, ∃ j : ℤ,
      blockHom H β i a = blockHom H β i q ^ j := fun a ha i => by
    obtain ⟨j, hj⟩ := mem_zpowers_of_commute h3 (hcard i) (hqi i) (ha.map (blockHom H β i))
    exact ⟨j, hj.symm⟩
  have hCC : ∀ a b : blockKer H β, Commute a q → Commute b q → Commute a b := fun a b ha hb =>
    hext _ _ fun i => by
      obtain ⟨j, hj⟩ := hC a ha i
      obtain ⟨k, hk⟩ := hC b hb i
      rw [map_mul, map_mul, hj, hk, ((Commute.refl _).zpow_zpow j k).eq]
  have hC3 : ∀ a : blockKer H β, Commute a q → a ^ 3 = 1 := fun a ha => hext _ _ fun i => by
    obtain ⟨j, hj⟩ := hC a ha i
    rw [map_pow, hj, map_one, ← zpow_natCast, zpow_comm, zpow_natCast, hqi3 i,
      one_zpow]
  -- an element that inverts `q`
  have hM : ∀ t : Equiv.Perm Y, (∀ x, β (t x) = β x + 1) → Commute t q.1 → ∀ ζ : blockKer H β,
      (∀ x y, β x = β y → ζ.1.SameCycle x y) → Commute t ζ.1 →
      ∃ m : blockKer H β, m * q * m⁻¹ = q⁻¹ ∧ Commute t m.1 := by
    intro t ht htq ζ hζ htζ
    obtain ⟨n, hn⟩ := exists_word_four (hcard 0) (ζ := blockHom H β 0 ζ) (κ := blockHom H β 0 q)
      (fun x y => by
        obtain ⟨k, hk⟩ := hζ x.1 y.1 (x.2.trans y.2.symm)
        exact ⟨k, by rw [← map_zpow]; exact Subtype.ext hk⟩)
      (hqi3 0)
      (fun h => by have := hqi 0; rw [h, orderOf_one] at this; omega)
    have hm : Commute t (ζ * q ^ n * ζ ^ 2 : blockKer H β).1 :=
      (htζ.mul_right (htq.pow_right n)).mul_right (htζ.pow_right 2)
    refine ⟨ζ * q ^ n * ζ ^ 2, ?_, hm⟩
    rw [eq_inv_iff_mul_eq_one]
    refine htriv t ht _ 0 (((hm.mul_right htq).mul_right hm.inv_right).mul_right htq) ?_
    rw [map_mul, ← eq_inv_iff_mul_eq_one]
    simpa only [map_mul, map_inv, map_pow] using hn
  obtain ⟨m, hmq, hum⟩ := hM u hβu hqu ⟨z, hz⟩ hzc hzu
  obtain ⟨m', hmq', hwm⟩ := hM w hβw hqw ⟨z', hz'⟩ hzc' hzw
  have hmi : m⁻¹ * q * m = q⁻¹ := by
    have h4 : m * q⁻¹ * m⁻¹ = q := by simpa [mul_assoc] using congrArg (·⁻¹) hmq
    calc m⁻¹ * q * m = m⁻¹ * (m * q⁻¹ * m⁻¹) * m := by rw [h4]
      _ = q⁻¹ := by group
  have hvq : Commute v q := by
    have h4 : Commute v.1 q.1 := by rw [hv]; exact hqw.mul_left hqu.inv_left
    exact Subtype.ext h4.eq
  set s := m⁻¹ * m' with hs
  have hsq : Commute s q := by
    have h4 : s * q * s⁻¹ = q := by
      have h5 : s * q * s⁻¹ = m⁻¹ * (m' * q * m'⁻¹) * m := by rw [hs]; group
      have h6 : m⁻¹ * q⁻¹ * m = (m⁻¹ * q * m)⁻¹ := by group
      rw [h5, hmq', h6, hmi, inv_inv]
    exact mul_inv_eq_iff_eq_mul.1 h4
  have hmv : m⁻¹ * v * m = v⁻¹ := hext _ _ fun i => by
    obtain ⟨j, hj⟩ := hC v hvq i
    have h4 : (blockHom H β i m)⁻¹ * blockHom H β i q * blockHom H β i m =
        (blockHom H β i q)⁻¹ := by rw [← map_inv, ← map_mul, ← map_mul, hmi, map_inv]
    have h5 := conj_zpow (i := j) (a := (blockHom H β i m)⁻¹) (b := blockHom H β i q)
    rw [inv_inv, h4] at h5
    rw [map_mul, map_mul, map_inv, map_inv, hj, ← h5, inv_zpow]
  have key := conj_sq_eq (u := u) (v := v.1) (s := s.1) (m := m.1) hum
    (congrArg Subtype.val hmv) (by
      have h4 : m.1 * s.1 = m'.1 := congrArg Subtype.val (mul_inv_cancel_left m m')
      rw [h4, ← hwe]; exact hwm)
    (congrArg Subtype.val (hCC s v hsq hvq).eq) (congrArg Subtype.val (hC3 v hvq))
  refine ⟨(s.1 ^ 2)⁻¹, inv_mem (pow_mem s.2.1 2), ?_⟩
  rw [inv_inv, key, hwe]

end OrbitCover.Squarefree
