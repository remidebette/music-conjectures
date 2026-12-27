module

public import MusicConjectures.Chords.BCITwelvePrimitive
public import MusicConjectures.Chords.BCICyclicStepBlocks
public import MusicConjectures.Chords.BCICyclicStepThree
public import MusicConjectures.Chords.BCICyclicStepSylow
public import MusicConjectures.Chords.BCIPrimitive
public import TauCeti.GroupTheory.Perm.Jordan

/-!
# The cyclic step on 12 points

`cyclicStep_twelve : CyclicStep 12`. Let `H` be a group with a cycle of length 12. If `H` is not
primitive, it keeps a partition and `exists_step_of_blocks` applies, with `blockStep_three_four` for
three blocks of four points. The primitive case is `exists_step_twelve_of_isPreprimitive`:

* `H` is 2-transitive by the Burnside–Schur theorem (`two_pretransitive_of_isFullCycle`), and a
  cycle of length 12 is odd.
* By Sylow's theorem the two elements of order 3 are in one 3-group, up to a conjugation. This group
  has an orbit of three points (`exists_orbit_three`). There the two elements are equal or inverse,
  so they have the same orbits, or `H` has an element `v ≠ 1` of order 3 that fixes three points.
* In the second case `H` has all the permutations (`eq_top_of_two_pretransitive_twelve`), and the
  two cycles of length 12 are conjugate. Indeed `H` has an element of order 11
  (`exists_orderOf_eleven`), conjugate to its inverse because `H` has an odd element
  (`exists_conj_eq_inv`). So `H` has the 11 reflections of 11 points (`permCongr_reflection_mem`),
  and by a finite check (`exists_isCycle_pow`) a cycle of length 2, 3, 5 or 7. A theorem of Jordan
  ends the proof: H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, Theorem 13.9
  (`TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem`).

No list of 2-transitive groups is used.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

section Eleven

variable {X : Type*} [Fintype X] [DecidableEq X] {G : Subgroup (Equiv.Perm X)}

omit [DecidableEq X] in
/-- A 2-transitive group on 12 points has an element of order 11 that fixes a given point. -/
theorem exists_orderOf_eleven (hcard : Nat.card X = 12) [MulAction.IsMultiplyPretransitive G X 2]
    (x0 : X) : ∃ w ∈ G, orderOf w = 11 ∧ w x0 = x0 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have ht : MulAction.IsPretransitive (MulAction.stabilizer G x0)
      (SubMulAction.ofStabilizer G x0) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨g, hg1, hg2⟩ := MulAction.is_two_pretransitive_iff.1
      ‹MulAction.IsMultiplyPretransitive G X 2› (Ne.symm x.2) (Ne.symm y.2)
    exact ⟨⟨g, hg1⟩, Subtype.ext hg2⟩
  have h1 := SubMulAction.nat_card_ofStabilizer_add_one_eq (G := G) x0
  have hne : Nonempty (SubMulAction.ofStabilizer G x0) := (Nat.card_pos_iff.1 (by omega)).1
  have hd : 11 ∣ Nat.card (MulAction.stabilizer G x0) := by
    obtain ⟨x⟩ := hne
    have h2 := Subgroup.index_dvd_card (MulAction.stabilizer (MulAction.stabilizer G x0) x)
    rwa [MulAction.index_stabilizer_of_transitive, show Nat.card _ = 11 by omega] at h2
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' 11 hd
  exact ⟨w.1.1, w.1.2, by rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hw], w.2⟩

/-- In a group on 12 points with an odd element, an element of order 11 is conjugate to its
inverse. -/
theorem exists_conj_eq_inv (hcard : Nat.card X = 12) {w c : Equiv.Perm X} (hw : w ∈ G)
    (hw' : orderOf w = 11) (hc : c ∈ G) (hs : sign c = -1) : ∃ t ∈ G, t * w * t⁻¹ = w⁻¹ := by
  have h5 : ∀ z : ZMod 11, z = 0 ∨ z ^ 5 = 1 ∨ z ^ 5 = 10 := by clear * -; decide
  have h11 : Nat.Prime 11 := by norm_num
  have : Fact (Nat.Prime 11) := ⟨h11⟩
  have hw1 : w ^ 11 = 1 := hw' ▸ pow_orderOf_eq_one w
  have hsw : sign w = 1 := by
    rcases Int.units_eq_one_or (sign w) with h | h
    · exact h
    · have := congrArg sign hw1
      rw [map_pow, h, map_one] at this
      exact absurd this (by decide)
  have hwA : w ∈ G ⊓ alternatingGroup X := ⟨hw, hsw⟩
  have hwA' : c * w * c⁻¹ ∈ G ⊓ alternatingGroup X :=
    Subgroup.mem_inf.2 ⟨mul_mem (mul_mem hc hw) (inv_mem hc), mem_alternatingGroup.2 (by
      rw [map_mul, map_mul, hsw, map_inv]; simp)⟩
  obtain ⟨Q, hQ, hwQ, a, ha, haQ⟩ := exists_isPGroup_conj_mem (ℓ := 11) (k := 1) hwA hwA'
    (by rw [pow_one, hw1]) (by rw [pow_one, conj_pow, hw1]; simp)
  have hle : Subgroup.zpowers w ≤ Q := Subgroup.zpowers_le.2 hwQ
  have hQw : Subgroup.zpowers w = Q := by
    refine Subgroup.eq_of_le_of_card_ge hle ?_
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hQ
    have h2 : n < 2 := by
      by_contra h
      exact not_sq_dvd_card h11 (by rw [hcard]; norm_num) Q (hn ▸ pow_dvd_pow 11 (not_lt.1 h))
    rw [Nat.card_zpowers, hw', hn]
    exact (Nat.pow_le_pow_right (by norm_num) (by omega : n ≤ 1)).trans (by norm_num)
  set g := a * c with hg
  have hgG : g ∈ G := mul_mem ha.1 hc
  have hsg : sign g = -1 := by
    rw [hg, map_mul, hs, mem_alternatingGroup.1 ha.2]; simp
  have hgw : g * w * g⁻¹ ∈ Subgroup.zpowers w := by
    rw [hQw]; simpa [hg, mul_assoc] using haQ
  obtain ⟨m, hm⟩ := (mem_powers_iff_mem_zpowers.2 hgw)
  replace hm : w ^ m = g * w * g⁻¹ := hm
  have key : ∀ k : ℕ, g ^ k * w * (g ^ k)⁻¹ = w ^ m ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_inv_rev,
        show g * g ^ k * w * ((g ^ k)⁻¹ * g⁻¹) = g * (g ^ k * w * (g ^ k)⁻¹) * g⁻¹ by
          simp only [mul_assoc], ih, ← conj_pow, ← hm, ← pow_mul, pow_succ']
  have hcast : ∀ r s : ℕ, (r : ZMod 11) = s → w ^ r = w ^ s := fun r s h => by
    rw [pow_eq_pow_iff_modEq, hw']
    exact (ZMod.natCast_eq_natCast_iff r s 11).1 h
  rcases h5 m with h | h | h
  · have h1 : g * w * g⁻¹ = 1 := by rw [← hm, hcast m 0 (by simpa using h), pow_zero]
    have h2 : w = 1 := by simpa using h1
    rw [h2, orderOf_one] at hw'
    omega
  · exfalso
    have h1 : g ^ 5 * w * (g ^ 5)⁻¹ = w := by
      rw [key, hcast _ 1 (by push_cast; exact h), pow_one]
    have h2 : Commute (g ^ 5) w := mul_inv_eq_iff_eq_mul.1 h1
    obtain ⟨j, hj⟩ := mem_zpowers_of_commute h11 (by rw [hcard]) hw' h2
    have h3 : sign (g ^ 5) = 1 := by rw [← hj]; simp [hsw]
    rw [map_pow, hsg] at h3
    exact absurd h3 (by decide)
  · refine ⟨g ^ 5, pow_mem hgG 5, ?_⟩
    rw [key, hcast _ 10 (by push_cast; exact h), eq_inv_iff_mul_eq_one, ← pow_succ, hw1]

/-- The points numbered along an element of order 11: `e j = w ^ j y1` for `j < 11`. -/
theorem exists_numbering (hcard : Nat.card X = 12) {w : Equiv.Perm X} (hw : orderOf w = 11)
    {x0 y1 y2 : X} (h0 : w x0 = x0) (h1 : y1 ≠ x0) (h2 : y2 ≠ x0) (h12 : y1 ≠ y2) :
    ∃ w1 ∈ Subgroup.zpowers w, w1 ^ 11 = 1 ∧ ∃ e : Fin 12 ≃ X, e 1 = y2 ∧ e 11 = x0 ∧
      ∀ j : Fin 12, j.val < 11 → e j = (w1 ^ j.val) y1 := by
  have h11 : Nat.Prime 11 := by norm_num
  have : Fact (Nat.Prime 11) := ⟨h11⟩
  have hF : Fintype.card X = 12 := Nat.card_eq_fintype_card.symm.trans hcard
  have key : ∀ v : Equiv.Perm X, orderOf v = 11 → v x0 = x0 →
      v.IsCycle ∧ ∀ y, y ≠ x0 → v y ≠ y := by
    intro v hv hv0
    have hc : v.IsCycle := isCycle_of_prime_order' (hv ▸ h11) (by omega)
    refine ⟨hc, fun y hy h => ?_⟩
    have hs : v.supportFinset.card = 11 := by rw [← hc.orderOf, hv]
    have h3 : ({x0, y} : Finset X) ⊆ v.supportFinsetᶜ := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · simpa using hv0
      · rw [Finset.mem_singleton.1 hz]; simpa using h
    have h4 := Finset.card_le_card h3
    rw [Finset.card_pair hy.symm, Finset.card_compl] at h4
    omega
  obtain ⟨hc, hne⟩ := key w hw h0
  obtain ⟨j, hj⟩ := hc.sameCycle (hne y1 h1) (hne y2 h2)
  have hw11 : (w ^ j) ^ 11 = 1 := by
    rw [← zpow_natCast, zpow_comm, zpow_natCast, ← hw, pow_orderOf_eq_one, one_zpow]
  have ho : orderOf (w ^ j) = 11 := orderOf_eq_prime hw11 fun h => h12 (by
    rw [h] at hj; exact hj)
  have hx : ∀ k : ℕ, ((w ^ j) ^ k) x0 = x0 := fun k =>
    pow_apply_eq_self_of_apply_eq_self (zpow_apply_eq_self_of_apply_eq_self h0 j) k
  obtain ⟨hc', hne'⟩ := key _ ho (zpow_apply_eq_self_of_apply_eq_self h0 j)
  refine ⟨w ^ j, ⟨j, rfl⟩, hw11, ?_⟩
  set w1 := w ^ j with hw1
  let f : Fin 12 → X := fun k => if k.val < 11 then (w1 ^ k.val) y1 else x0
  have hlt : ∀ a b : ℕ, a < b → b < 11 → (w1 ^ a) y1 ≠ (w1 ^ b) y1 := by
    intro a b hab hb h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [add_assoc, pow_add, Equiv.Perm.mul_apply, EmbeddingLike.apply_eq_iff_eq] at h
    have h3 := orderOf_dvd_of_pow_eq_one ((hc'.pow_eq_one_iff' (hne' y1 h1)).2 h.symm)
    rw [ho] at h3
    have := Nat.le_of_dvd (Nat.succ_pos _) h3
    omega
  have hne0 : ∀ a : ℕ, (w1 ^ a) y1 ≠ x0 := fun a h => h1 ((w1 ^ a).injective (h.trans (hx a).symm))
  have hinj : Function.Injective f := by
    intro a b hab
    simp only [f] at hab
    split_ifs at hab with ha hb hb
    · rcases lt_trichotomy a.val b.val with h | h | h
      · exact (hlt _ _ h hb hab).elim
      · exact Fin.ext h
      · exact (hlt _ _ h ha hab.symm).elim
    · exact (hne0 _ hab).elim
    · exact (hne0 _ hab.symm).elim
    · exact Fin.ext (by omega)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by rw [hF, Fintype.card_fin]⟩
  refine ⟨Equiv.ofBijective f hbij, ?_, ?_, fun j hj => ?_⟩
  · change f 1 = y2
    simpa [f] using hj
  · change f 11 = x0
    simp [f]
  · change f j = _
    simp [f, hj]

omit [Fintype X] [DecidableEq X] in
/-- The 11 reflections are in the group. -/
theorem permCongr_reflection_mem {w t : Equiv.Perm X} {x0 y1 : X} {e : Fin 12 ≃ X}
    (hw : w ∈ G) (hw11 : w ^ 11 = 1) (ht : t ∈ G) (htw : t * w * t⁻¹ = w⁻¹) (ht0 : t x0 = x0)
    (hw0 : w x0 = x0) (e0 : e 11 = x0) (he : ∀ j : Fin 12, j.val < 11 → e j = (w ^ j.val) y1)
    (i : Fin 11) : e.permCongr (reflection i) ∈ G := by
  have hy1 : e 0 = y1 := by rw [he 0 (by decide)]; simp
  -- the image of `y1` by `t`
  obtain ⟨b, hb⟩ := e.surjective (t y1)
  have hb11 : b.val < 11 := by
    by_contra h
    have h1 : b = 11 := Fin.ext (by have := b.isLt; change b.val = 11; omega)
    rw [h1, e0, ← ht0] at hb
    have h2 := t.injective hb
    rw [← e0, ← hy1] at h2
    exact absurd (e.injective h2) (by decide)
  have hs : ∀ j : ℕ, t * w ^ j = (w ^ j)⁻¹ * t := fun j => by
    rw [← inv_pow, ← htw, conj_pow]; simp [mul_assoc]
  suffices h : e.permCongr (reflection i) = w ^ (i.val + 11 - b.val) * t by
    rw [h]; exact mul_mem (pow_mem hw _) ht
  refine Equiv.ext fun x => ?_
  obtain ⟨j, rfl⟩ := e.surjective x
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  by_cases hj : j.val < 11
  · have h1 : reflection i j = ⟨(i.val + 11 - j.val) % 11, by omega⟩ := by
      have : j ≠ 11 := by rintro rfl; exact absurd hj (by decide)
      simp [reflection, this]
    have h2 : (w ^ j.val)⁻¹ = w ^ (11 - j.val) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_add, Nat.add_sub_cancel' hj.le, hw11]
    rw [h1, he _ (Nat.mod_lt _ (by norm_num)), he j hj, ← Equiv.Perm.mul_apply, mul_assoc, hs,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hb, he b hb11, h2, ← Equiv.Perm.mul_apply,
      ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add]
    refine congrArg (fun g : Equiv.Perm X => g y1) (pow_eq_pow_of_modEq ?_ hw11)
    change (i.val + 11 - j.val) % 11 % 11 = _ % 11
    omega
  · have h1 : j = 11 := Fin.ext (by have := j.isLt; change j.val = 11; omega)
    subst h1
    rw [show reflection i 11 = 11 from by simp [reflection], e0, Equiv.Perm.mul_apply, ht0]
    exact (pow_apply_eq_self_of_apply_eq_self hw0 _).symm

/-- A 2-transitive group on 12 points with an odd element and an element `≠ 1` of order 3 that fixes
three points has all the permutations. -/
theorem eq_top_of_two_pretransitive_twelve (hcard : Nat.card X = 12)
    [MulAction.IsMultiplyPretransitive G X 2] {c v : Equiv.Perm X} (hc : c ∈ G) (hs : sign c = -1)
    (hv : v ∈ G) (hv3 : v ^ 3 = 1) (hv1 : v ≠ 1) {x0 y1 y2 : X} (h1 : y1 ≠ x0) (h2 : y2 ≠ x0)
    (h12 : y1 ≠ y2) (hx0 : v x0 = x0) (hy1 : v y1 = y1) (hy2 : v y2 = y2) : G = ⊤ := by
  obtain ⟨w, hwG, hw, hw0⟩ := exists_orderOf_eleven (G := G) hcard x0
  obtain ⟨t, htG, htw⟩ := exists_conj_eq_inv hcard hwG hw hc hs
  obtain ⟨w1, hw1, hw11, e, e1, e11, he⟩ := exists_numbering hcard hw hw0 h1 h2 h12
  obtain ⟨z, rfl⟩ := hw1
  simp only at hw11 he
  have e0 : e 0 = y1 := by rw [he 0 (by decide)]; simp
  have hF : Fintype.card X = 12 := Nat.card_eq_fintype_card.symm.trans hcard
  have ht0 : t x0 = x0 := by
    have h3 : w (t x0) = t x0 := by
      have h4 : t * w = w⁻¹ * t := mul_inv_eq_iff_eq_mul.1 htw
      have h5 := congrArg (fun g : Equiv.Perm X => g x0) h4
      simp only [Equiv.Perm.mul_apply, hw0] at h5
      exact (Equiv.Perm.eq_inv_iff_eq.1 h5)
    by_contra h
    have h5 : w.IsCycle := isCycle_of_prime_order' (hw ▸ by norm_num) (by omega)
    have h6 : ({x0, t x0} : Finset X) ⊆ w.supportFinsetᶜ := by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · simpa using hw0
      · rw [Finset.mem_singleton.1 hy]; simpa using h3
    have h7 := Finset.card_le_card h6
    rw [Finset.card_pair (Ne.symm h), Finset.card_compl, ← h5.orderOf, hw] at h7
    omega
  have htz : t * w ^ z * t⁻¹ = (w ^ z)⁻¹ := by rw [← conj_zpow, htw, inv_zpow]
  have hrefl := permCongr_reflection_mem (zpow_mem hwG z) hw11 htG htz ht0
    (zpow_apply_eq_self_of_apply_eq_self hw0 z) e11 he
  -- the finite check
  let φ : Equiv.Perm (Fin 12) ≃* Equiv.Perm X := e.permCongrHom
  have hφ : ∀ s x, φ s (e x) = e (s x) := fun s x => by simp [φ]
  have hu : ∀ x, e (φ.symm v x) = v (e x) := fun x => by rw [← hφ, MulEquiv.apply_symm_apply]
  obtain ⟨u, hu', i, k, p, hp, hp7, hcyc, hsupp⟩ := exists_isCycle_pow (v := φ.symm v)
    (e.injective (by rw [hu, e0, hy1])) (e.injective (by rw [hu, e1, hy2]))
    (e.injective (by rw [hu, e11, hx0])) (by rw [← map_pow, hv3, map_one])
    (fun h => hv1 (by rw [← φ.apply_symm_apply v, h, map_one]))
  have huG : φ u ∈ G := by
    rcases hu' with rfl | rfl
    · rwa [MulEquiv.apply_symm_apply]
    · rw [map_inv, MulEquiv.apply_symm_apply]; exact inv_mem hv
  set s := (u * reflection i) ^ k with hsdef
  have hsG : φ s ∈ G := by
    rw [hsdef, map_pow, map_mul]
    exact pow_mem (mul_mem huG (hrefl i)) k
  have hsc : (φ s).IsCycle := by
    obtain ⟨x, hx, hx'⟩ := hcyc
    refine ⟨e x, fun h => hx (e.injective (by rw [← hφ, h])), fun y hy => ?_⟩
    obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨n, hn⟩ := hx' (y := y) fun h => hy (by rw [hφ, h])
    exact ⟨n, by rw [← map_zpow, hφ, hn]⟩
  have hsp : (φ s).supportFinset.card = p := by
    rw [← hsc.orderOf, MulEquiv.orderOf_eq, hcyc.orderOf, hsupp]
  have hpre : MulAction.IsPreprimitive G X :=
    MulAction.isPreprimitive_of_is_two_pretransitive ‹_›
  have hA := TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hpre hp (by omega) hsc
    hsp hsG
  refine (Subgroup.eq_top_iff' G).2 fun g => ?_
  rcases Int.units_eq_one_or (sign g) with h | h
  · exact hA (mem_alternatingGroup.2 h)
  · have h3 : g * c⁻¹ ∈ G := hA (mem_alternatingGroup.2 (by rw [map_mul, map_inv, h, hs]; decide))
    simpa using mul_mem h3 hc

end Eleven

/-! ### Two elements of order 3 without fixed points -/

section Three

variable {X : Type*} [Finite X]

/-- On an orbit of three points, two elements of a 3-group without fixed points are equal or
inverse. -/
theorem exists_eq_on_orbit {P : Subgroup (Equiv.Perm X)} {x y : Equiv.Perm X} (hx : x ∈ P)
    (hy : y ∈ P) (hx3 : x ^ 3 = 1) (hy3 : y ^ 3 = 1) (hfx : ∀ a, x a ≠ a) (hfy : ∀ a, y a ≠ a)
    {a : X} (ha : Nat.card (MulAction.orbit P a) = 3) :
    ∃ q : Equiv.Perm X, (q = x ∨ q = x⁻¹) ∧ y a = q a ∧ y (q a) = q (q a) ∧
      y (q (q a)) = a ∧ q (q (q a)) = a := by
  have x3 : ∀ b, x (x (x b)) = b := fun b => congrArg (fun g : Equiv.Perm X => g b) hx3
  have y3 : ∀ b, y (y (y b)) = b := fun b => congrArg (fun g : Equiv.Perm X => g b) hy3
  have n1 := hfx a
  have n2 : x (x a) ≠ a := fun h => hfx a (by rw [← h, x3, h])
  have n3 : x (x a) ≠ x a := hfx (x a)
  -- the orbit is `a, x a, x (x a)`
  have horb : ∀ b, b ∈ MulAction.orbit P a → b = a ∨ b = x a ∨ b = x (x a) := by
    have h1 : ({a, x a, x (x a)} : Set X) ⊆ MulAction.orbit P a := by
      rintro b (rfl | rfl | rfl)
      · exact MulAction.mem_orbit_self _
      · exact ⟨⟨x, hx⟩, rfl⟩
      · exact ⟨⟨x, hx⟩ * ⟨x, hx⟩, rfl⟩
    have h2 : ({a, x a, x (x a)} : Set X).ncard = 3 :=
      Set.ncard_eq_three.2 ⟨_, _, _, n1.symm, n2.symm, n3.symm, rfl⟩
    have h3 := Set.eq_of_subset_of_ncard_le h1 (by rw [h2, ← Nat.card_coe_set_eq, ha])
    intro b hb
    rw [← h3] at hb
    exact hb
  have hya := horb (y a) ⟨⟨y, hy⟩, rfl⟩
  have hyya := horb (y (y a)) ⟨⟨y, hy⟩ * ⟨y, hy⟩, rfl⟩
  have m1 := hfy a
  have m2 : y (y a) ≠ a := fun h => hfy a (by rw [← h, y3, h])
  have m3 : y (y a) ≠ y a := hfy (y a)
  have hxi : x⁻¹ a = x (x a) := by rw [Equiv.Perm.inv_eq_iff_eq, x3]
  have hxi' : x⁻¹ (x (x a)) = x a := by rw [Equiv.Perm.inv_eq_iff_eq]
  have hxi'' : x⁻¹ (x a) = a := by rw [Equiv.Perm.inv_eq_iff_eq]
  rcases hya with h | h | h
  · exact (m1 h).elim
  · have h4 : y (y a) = x (x a) := by
      rcases hyya with h5 | h5 | h5
      · exact (m2 h5).elim
      · exact (m3 (h5.trans h.symm)).elim
      · exact h5
    refine ⟨x, .inl rfl, h, by rw [← h, h4, h], by rw [← h4, y3], x3 a⟩
  · have h4 : y (y a) = x a := by
      rcases hyya with h5 | h5 | h5
      · exact (m2 h5).elim
      · exact h5
      · exact (m3 (h5.trans h.symm)).elim
    refine ⟨x⁻¹, .inr rfl, by rw [hxi, h], by rw [hxi, hxi', ← h, h4], ?_, ?_⟩
    · rw [hxi, hxi', ← h4, y3]
    · rw [hxi, hxi', hxi'']

/-- A 3-group on 12 points without common fixed points has an orbit of three points. -/
theorem exists_orbit_three (hcard : Nat.card X = 12) {P : Subgroup (Equiv.Perm X)}
    (hP : IsPGroup 3 P) {x : Equiv.Perm X} (hx : x ∈ P) (hfx : ∀ a, x a ≠ a) :
    ∃ a : X, Nat.card (MulAction.orbit P a) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨a⟩ : Nonempty X := (Nat.card_pos_iff.1 (by omega)).1
  have key : ∀ b : X, Nat.card (MulAction.orbit P b) = 3 ∨ 9 ≤ Nat.card (MulAction.orbit P b) := by
    intro b
    obtain ⟨n, hn⟩ := hP.card_orbit b
    rw [hn]
    rcases n with _ | _ | n
    · rw [pow_zero, Nat.card_eq_one_iff_unique] at hn
      have h2 := hn.1.elim ⟨x b, ⟨x, hx⟩, rfl⟩ ⟨b, MulAction.mem_orbit_self b⟩
      exact (hfx b (congrArg Subtype.val h2)).elim
    · exact .inl rfl
    · refine .inr ?_
      rw [pow_add, pow_add]
      have := Nat.one_le_pow n 3 (by norm_num)
      omega
  rcases key a with h | h
  · exact ⟨a, h⟩
  have h1 := Set.ncard_add_ncard_compl (MulAction.orbit P a)
  rw [hcard, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at h1
  obtain ⟨n, hn⟩ := hP.card_orbit a
  obtain ⟨b, hb⟩ : (MulAction.orbit P a)ᶜ.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro h2
    rw [h2] at h1
    simp only [Nat.card_of_isEmpty, Nat.add_zero] at h1
    rw [h1] at hn
    have h3 : 2 ∣ 3 ^ n := ⟨6, hn.symm⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_three).1
      (Nat.prime_two.dvd_of_dvd_pow h3)
    omega
  refine ⟨b, (key b).resolve_right fun h3 => ?_⟩
  have h4 : MulAction.orbit P b ⊆ (MulAction.orbit P a)ᶜ := fun z hz hz' =>
    hb (MulAction.orbit_eq_iff.1 ((MulAction.orbit_eq_iff.2 hz).symm.trans
      (MulAction.orbit_eq_iff.2 hz')))
  have h5 := Set.ncard_le_ncard h4
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at h5
  omega

end Three

/-- **The cyclic step on 12 points for a primitive group.** -/
theorem exists_step_twelve_of_isPreprimitive {X : Type*} [Finite X] {H : Subgroup (Equiv.Perm X)}
    [MulAction.IsPreprimitive H X] {c c' : Equiv.Perm X} (h : IsFullCycle 12 c)
    (h' : IsFullCycle 12 c') (hc : c ∈ H) (hc' : c' ∈ H) :
    Aligned H c c' 4 := by
  classical
  have := Fintype.ofFinite X
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨1, one_mem _, fun x => (hX.false x).elim⟩
  have hcard : Nat.card X = 12 := h.card_eq
  have hF : Fintype.card X = 12 := Nat.card_eq_fintype_card.symm.trans hcard
  have hne : ∀ d : Equiv.Perm X, IsFullCycle 12 d → ∀ x, d x ≠ x := fun d hd x hx => by
    have := (hd.free x 1).1 (by rwa [pow_one])
    omega
  have hcyc : ∀ d : Equiv.Perm X, IsFullCycle 12 d → d.IsCycle ∧ d.supportFinset.card = 12 := by
    intro d hd
    obtain ⟨x⟩ := hX
    refine ⟨⟨x, hne d hd x, fun y _ => hd.trans x y⟩, ?_⟩
    rw [← hF, ← Finset.card_univ]
    exact congrArg _ (Finset.eq_univ_iff_forall.2 fun x => mem_supportFinset_iff.2 (hne d hd x))
  -- if `H` has all the permutations, `c` and `c'` are conjugate
  suffices hmain : Aligned H c c' 4 ∨ H = ⊤ by
    rcases hmain with h1 | h1
    · exact h1
    · obtain ⟨g, hg⟩ := isConj_iff.1 ((hcyc c' h').1.isConj (hcyc c h).1
        ((hcyc c' h').2.trans (hcyc c h).2.symm))
      exact ⟨g, h1 ▸ Subgroup.mem_top g, fun x y => by rw [hg]⟩
  -- `H` is 2-transitive
  have h2 : MulAction.IsMultiplyPretransitive H X 2 :=
    two_pretransitive_of_isFullCycle h hc (by norm_num) (by norm_num)
  have hs : sign c = -1 := by rw [(hcyc c h).1.sign, (hcyc c h).2]; decide
  have h43 : ∀ d : Equiv.Perm X, IsFullCycle 12 d → (d ^ 4) ^ 3 = 1 := fun d hd => by
    rw [← pow_mul]; exact Equiv.ext fun x => (hd.free x _).2 (by norm_num)
  have h4 : ∀ d : Equiv.Perm X, IsFullCycle 12 d → ∀ x, (d ^ 4) x ≠ x := fun d hd x hx =>
    absurd ((hd.free x 4).1 hx) (by norm_num)
  -- Sylow's theorem
  obtain ⟨P, hP, hxP, g, hg, hyP⟩ := exists_isPGroup_conj_mem (ℓ := 3) (k := 1)
    (pow_mem hc 4) (pow_mem hc' 4) (by rw [pow_one, h43 c h]) (by rw [pow_one, h43 c' h'])
  rw [← conj_pow] at hyP
  have hd := h'.conj_by g
  have hdH : g * c' * g⁻¹ ∈ H := conj_mem_of_mem hg hc'
  obtain ⟨a, ha⟩ := exists_orbit_three hcard hP hxP (h4 c h)
  obtain ⟨q, hq, e1, e2, e3, e4⟩ := exists_eq_on_orbit hxP hyP (h43 c h) (h43 _ hd) (h4 c h)
    (h4 _ hd) ha
  set y := (g * c' * g⁻¹) ^ 4 with hy
  have hqP : q ∈ P := by rcases hq with rfl | rfl; exacts [hxP, inv_mem hxP]
  have hqH : q ∈ H := by
    rcases hq with rfl | rfl; exacts [pow_mem hc 4, inv_mem (pow_mem hc 4)]
  have hqa : ∀ b, q b ≠ b := fun b hb => by
    rcases hq with rfl | rfl
    · exact h4 c h b hb
    · exact h4 c h b (Equiv.Perm.inv_eq_iff_eq.1 hb).symm
  set v := y * q⁻¹ with hv
  by_cases hv1 : v = 1
  · refine .inl ⟨g, hg, fun u z => ?_⟩
    have h5 : y = q := mul_inv_eq_one.1 hv1
    rw [← hy, h5]
    rcases hq with rfl | rfl
    · rfl
    · exact sameCycle_inv.symm
  refine .inr ?_
  have v1 : v (q a) = q a := by simp [hv, e1]
  have v2 : v (q (q a)) = q (q a) := by simp [hv, e2]
  have v3 : v a = a := by
    have h5 : q⁻¹ a = q (q a) := by rw [Equiv.Perm.inv_eq_iff_eq, e4]
    rw [hv, Equiv.Perm.mul_apply, h5, e3]
  -- a power of `v` of order 3
  obtain ⟨n, hn⟩ := IsPGroup.iff_orderOf.1 hP ⟨v, mul_mem hyP (inv_mem hqP)⟩
  rw [Subgroup.orderOf_mk] at hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by
    rintro rfl; exact hv1 (orderOf_eq_one_iff.1 (by simpa using hn)))
  refine eq_top_of_two_pretransitive_twelve (G := H) hcard hc hs (v := v ^ 3 ^ n)
    (pow_mem (mul_mem (pow_mem hdH 4) (inv_mem hqH)) _) ?_ ?_ (x0 := a) (y1 := q a)
    (y2 := q (q a)) (hqa a) (fun h5 => hqa a (by rw [← h5, e4, h5])) (hqa (q a)).symm
    (pow_apply_eq_self_of_apply_eq_self v3 _) (pow_apply_eq_self_of_apply_eq_self v1 _)
    (pow_apply_eq_self_of_apply_eq_self v2 _)
  · rw [← pow_mul, ← pow_succ, ← hn, pow_orderOf_eq_one]
  · intro h5
    have h6 := Nat.le_of_dvd (by positivity) (hn ▸ orderOf_dvd_of_pow_eq_one h5)
    exact absurd h6 (not_le.2 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)))

/-- **The cyclic step on 12 points.** -/
theorem cyclicStep_twelve : CyclicStep 12 := by
  intro Y _ H c hc c' hc' h h' ℓ hℓ
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨1, one_mem _, fun x => (hY.false x).elim⟩
  obtain rfl : ℓ = 3 := by
    refine le_antisymm ?_ (hℓ.le 3 Nat.prime_three (by norm_num))
    rcases (Nat.Prime.dvd_mul hℓ.prime).1 (show ℓ ∣ 2 ^ 2 * 3 from hℓ.dvd) with h | h
    · exact (Nat.le_of_dvd two_pos (hℓ.prime.dvd_of_dvd_pow h)).trans (by norm_num)
    · exact Nat.le_of_dvd three_pos h
  have : MulAction.IsPretransitive H Y := ⟨fun x y => by
    obtain ⟨k, hk⟩ := h.trans x y
    exact ⟨⟨c ^ k, zpow_mem hc k⟩, hk⟩⟩
  by_cases hP : MulAction.IsPreprimitive H Y
  · exact exists_step_twelve_of_isPreprimitive h h' hc hc'
  · obtain ⟨E, hE, hE1, hE2⟩ := exists_setoid_of_not_isPreprimitive hP
    exact exists_step_of_blocks Nat.prime_three
      (fun _ => lt_of_dvd_of_lt_two_mul (by norm_num) (by norm_num)) (by norm_num)
      blockStep_three_four h h' hc hc' E hE hE1 hE2

end OrbitCover.Squarefree
