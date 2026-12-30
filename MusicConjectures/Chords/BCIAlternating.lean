module

public import CFSG.ThirdParty.QiuzhenCFSG.Theory.AutAlternating
import all CFSG.ThirdParty.QiuzhenCFSG.Theory.AutAlternating
public import Maroti.Alternating.Bochert
public import Mathlib.NumberTheory.Bertrand
public import MusicConjectures.Chords.BCISimpleGroupOrders

/-!
# The statement on one simple group: the alternating groups

`BCISimpleGroups` proves the conjecture from the classification of finite simple groups and one
statement on each simple group `T` of its list, `SimplePrimeOnce T n`. Here that statement is proved
for the alternating groups `A_m`, `m ≥ 5` (`simplePrimeOnce_alternatingGroup`). So what is left is
the groups of Lie type and the sporadic groups (`bciNoteClockConjecture_of_lie_of_sporadic`; the
sporadic ones are treated in `BCISporadic`).

*Proof.* Let `G` be 2-transitive on `n` points, with a full cycle, and `A_m` as normal subgroup with
trivial centraliser. For `m ≠ 6`, `G` is a group of permutations of `m` points that contains the
even ones (O. Hölder, "Bildung zusammengesetzter Gruppen", Math. Ann. 46 (1895) 321–422; Lean proof
in Axiom Math's CFSG, vendored). Let `m ≥ 9`, and let `H` be the stabiliser of one of the `n`
points, seen on the `m` points. By Bertrand's postulate there is a prime `r` with
`m / 2 < r ≤ m`, and `r ^ 2` does not divide `m!`. If `r` divides `n`, this is the statement.
If not, `r` divides the order of `H`.
* If `H` is not transitive on the `m` points, it fixes one, as `G` is 2-transitive
  (`exists_fixed_of_not_isPretransitive`). So `n = m`, and `G` contains the even permutations.
* If `H` is transitive, it is primitive, by its element of order `r`. By Bochert's theorem
  (`Maroti.bochert`, vendored) `⌊(m + 1) / 2⌋! ≤ 2 n`. But `n` is the order of a permutation of `m`
  points, so `n ^ 3 ≤ 3 ^ m` (`Equiv.Perm.orderOf_pow_three_le`). This is impossible.

For `m ≤ 8` the orders are enough. For `m = 6` one needs that the order of the group of
automorphisms of `A_6` divides 1440 (`card_mulAut_alternatingGroup_six_dvd`).
-/

@[expose] public section

namespace Equiv.Perm

/-- The order of a permutation of `m` points is at most `3 ^ (m / 3)`. -/
theorem orderOf_pow_three_le {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    orderOf σ ^ 3 ≤ 3 ^ Fintype.card α := by
  have h3 : ∀ k : ℕ, k ^ 3 ≤ 3 ^ k := fun k => by
    rcases lt_or_ge k 3 with h | h
    · interval_cases k <;> norm_num
    · induction k, h using Nat.le_induction with
      | base => norm_num
      | succ k hk ih => rw [pow_succ 3 k]; nlinarith [mul_le_mul hk hk (by omega) (by omega)]
  have hprod : ∀ s : Multiset ℕ, s.prod ^ 3 ≤ 3 ^ s.sum := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.prod_cons, Multiset.sum_cons, mul_pow, pow_add]
      exact Nat.mul_le_mul (h3 a) ih
  have hpos : 0 < σ.cycleType.prod := Multiset.prod_pos fun k hk =>
    (two_le_of_mem_cycleType hk).trans' (by norm_num)
  have hle : orderOf σ ≤ σ.cycleType.prod := Nat.le_of_dvd hpos (by
    rw [← lcm_cycleType]
    exact Multiset.lcm_dvd.2 fun a ha => Multiset.dvd_prod ha)
  calc orderOf σ ^ 3 ≤ σ.cycleType.prod ^ 3 := Nat.pow_le_pow_left hle 3
    _ ≤ 3 ^ σ.cycleType.sum := hprod _
    _ ≤ 3 ^ Fintype.card α := Nat.pow_le_pow_right (by norm_num) σ.sum_cycleType_le

end Equiv.Perm

namespace OrbitCover.Squarefree

open Equiv.Perm

variable {m n : ℕ}

/-- A group with a normal subgroup `S` isomorphic to `A_m`, with trivial centraliser, is a group of
automorphisms of `A_m`. -/
theorem exists_hom_mulAut {G : Type*} [Group G] (S : Subgroup G) [S.Normal]
    (hS : Subgroup.centralizer (S : Set G) = ⊥) {T : Type*} [Group T] (e : S ≃* T) :
    ∃ φ : G →* MulAut T, Function.Injective φ ∧ ∀ t : T, φ (e.symm t) = MulAut.conj t := by
  refine ⟨(MulAut.congr e).toMonoidHom.comp MulAut.conjNormal,
    (MulAut.congr e).injective.comp ((injective_iff_map_eq_one _).2 fun g hg => ?_), fun t => ?_⟩
  · rw [← Subgroup.mem_bot, ← hS, Subgroup.mem_centralizer_iff]
    intro s hs
    have h1 := congrArg Subtype.val (DFunLike.congr_fun hg ⟨s, hs⟩)
    rw [MulAut.conjNormal_apply] at h1
    exact (mul_inv_eq_iff_eq_mul.1 h1).symm
  · ext x
    change e (MulAut.conjNormal ((e.symm t : S) : G) (e.symm x)) = _
    rw [show MulAut.conjNormal ((e.symm t : S) : G) (e.symm x) = e.symm t * e.symm x * (e.symm t)⁻¹
      from Subtype.ext (by rw [MulAut.conjNormal_apply]; rfl)]
    simp

/-- For `m ≠ 6`, such a group is a group of permutations of `m` points that contains the even ones
(O. Hölder). -/
theorem exists_hom_perm {G : Type*} [Group G] (S : Subgroup G) [S.Normal]
    (hS : Subgroup.centralizer (S : Set G) = ⊥) (h5 : 5 ≤ m) (h6 : m ≠ 6)
    (e : S ≃* alternatingGroup (Fin m)) :
    ∃ ψ : G →* Equiv.Perm (Fin m), Function.Injective ψ ∧ alternatingGroup (Fin m) ≤ ψ.range := by
  obtain ⟨φ, hφ, h⟩ := exists_hom_mulAut S hS e
  let a := MulEquiv.ofBijective _
    (CFSG.GroupTheory.AutAlternating.aut_alternatingGroup_bijective_conj m h5 h6)
  refine ⟨a.symm.toMonoidHom.comp φ, a.symm.injective.comp hφ, fun x hx => ⟨e.symm ⟨x, hx⟩, ?_⟩⟩
  change a.symm (φ _) = x
  rw [h, MulEquiv.symm_apply_eq]
  ext y
  simp [a]

section Intransitive

variable {G X : Type*} [Group G] [MulAction G X]

/-- Let `G` be 2-transitive on `X`, and act on `m` points by a group that contains the even
permutations. If the stabiliser of `x` is not transitive on the `m` points, it fixes one. -/
theorem exists_fixed_of_not_isPretransitive [MulAction.IsMultiplyPretransitive G X 2]
    (ψ : G →* Equiv.Perm (Fin m)) (hψ : alternatingGroup (Fin m) ≤ ψ.range) (x : X)
    (h : ¬ MulAction.IsPretransitive ((MulAction.stabilizer G x).map ψ) (Fin m)) :
    ∃ i, ∀ g ∈ MulAction.stabilizer G x, ψ g i = i := by
  set H := (MulAction.stabilizer G x).map ψ
  obtain ⟨a, b, hab⟩ : ∃ a b, b ∉ MulAction.orbit H a := by
    by_contra! h1
    exact h ⟨fun a b => h1 a b⟩
  set s := MulAction.orbit H a
  have hs : ∀ g ∈ MulAction.stabilizer G x, ∀ i, ψ g i ∈ s ↔ i ∈ s := fun g hg i =>
    MulAction.mem_orbit_symm.trans <| (by
      rw [show ψ g i = (⟨ψ g, g, hg, rfl⟩ : H) • i from rfl, MulAction.orbit_smul]
      exact MulAction.mem_orbit_symm)
  have ha : a ∈ s := MulAction.mem_orbit_self a
  by_contra! hfix
  obtain ⟨g, hg, hga⟩ := hfix a
  obtain ⟨g', hg', hgb⟩ := hfix b
  set a' := ψ g a
  set b' := ψ g' b
  have ha' : a' ∈ s := (hs g hg a).2 ha
  have hb' : b' ∉ s := fun h1 => hab ((hs g' hg' b).1 h1)
  have n1 : a ≠ b := fun e => hab (e ▸ ha)
  have n2 : a ≠ b' := fun e => hb' (e ▸ ha)
  have n3 : a' ≠ b := fun e => hab (e ▸ ha')
  have n4 : a' ≠ b' := fun e => hb' (e ▸ ha')
  -- one even permutation takes two points out of `s`, another one takes one
  obtain ⟨g₁, h₁⟩ := hψ (show Equiv.swap a b * Equiv.swap a' b' ∈ alternatingGroup (Fin m) by
    rw [mem_alternatingGroup, map_mul, sign_swap n1, sign_swap n4]; decide)
  obtain ⟨g₂, h₂⟩ := hψ (show Equiv.swap a b * Equiv.swap a a' ∈ alternatingGroup (Fin m) by
    rw [mem_alternatingGroup, map_mul, sign_swap n1, sign_swap hga.symm]; decide)
  have e1 : ψ g₁ a = b := by
    rw [h₁, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hga.symm n2, Equiv.swap_apply_left]
  have e2 : ψ g₁ a' = b' := by
    rw [h₁, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne n2.symm hgb]
  have e3 : ψ g₂ a' = b := by
    rw [h₂, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
  have e4 : ∀ i ∈ s, ψ g₂ i ∉ s → i = a' := fun i hi h1 => by
    by_contra hi'
    refine h1 ?_
    rcases eq_or_ne i a with rfl | hia
    · rwa [h₂, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hga n3]
    · rwa [h₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hi',
        Equiv.swap_apply_of_ne_of_ne hia (fun e : i = b => hab (e ▸ hi))]
  have hx1 : x ≠ g₁ • x := fun e => hab (e1 ▸ (hs g₁ e.symm a).2 ha)
  have hx2 : x ≠ g₂ • x := fun e => hab (e3 ▸ (hs g₂ e.symm a').2 ha')
  obtain ⟨k, hk, hk'⟩ := (MulAction.is_two_pretransitive_iff (G := G)).1 inferInstance hx1 hx2
  -- `k g₁ = g₂ l`, where `k` and `l` keep `s`
  have hl : g₂⁻¹ * (k * g₁) ∈ MulAction.stabilizer G x := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hk', inv_smul_smul]
  have hkl : ∀ i, ψ g₂ (ψ (g₂⁻¹ * (k * g₁)) i) = ψ k (ψ g₁ i) := fun i => by
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left, map_mul, Equiv.Perm.mul_apply]
  have h5 := e4 _ ((hs _ hl a).2 ha) (by rw [hkl, e1, hs k hk]; exact hab)
  have h6 := e4 _ ((hs _ hl a').2 ha') (by rw [hkl, e2, hs k hk]; exact hb')
  exact hga ((ψ (g₂⁻¹ * (k * g₁))).injective (h6.trans h5.symm))

/-- In that case `X` has `m` points. -/
theorem card_eq_of_not_isPretransitive [Finite X] [Nontrivial X] [Finite G]
    [MulAction.IsMultiplyPretransitive G X 2] (hm : 3 ≤ m)
    (ψ : G →* Equiv.Perm (Fin m)) (hψ : alternatingGroup (Fin m) ≤ ψ.range) (x : X)
    (h : ¬ MulAction.IsPretransitive ((MulAction.stabilizer G x).map ψ) (Fin m)) :
    Nat.card X = m := by
  obtain ⟨i, hi⟩ := exists_fixed_of_not_isPretransitive ψ hψ x h
  have hP : MulAction.IsPreprimitive G X :=
    MulAction.isPreprimitive_of_is_two_pretransitive inferInstance
  have hco := MulAction.IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G x
  let _ : MulAction G (Fin m) := MulAction.compHom (Fin m) ψ
  have hA := alternatingGroup.isPretransitive_of_three_le_card (Fin m) (by simpa using hm)
  have ht : MulAction.IsPretransitive G (Fin m) := ⟨fun a b => by
    obtain ⟨σ, hσ⟩ := hA.exists_smul_eq a b
    obtain ⟨g, hg⟩ := hψ σ.2
    exact ⟨g, (congrArg (fun f : Equiv.Perm (Fin m) => f a) hg).trans hσ⟩⟩
  have hle : MulAction.stabilizer G x ≤ MulAction.stabilizer G i := fun g hg => hi g hg
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hne : MulAction.stabilizer G i ≠ ⊤ := fun e => by
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G i j
    exact hj (hg ▸ (e ▸ Subgroup.mem_top g : g ∈ MulAction.stabilizer G i))
  have he := hle.eq_or_lt.resolve_right fun hlt => hne (hco.2 _ hlt)
  rw [← MulAction.index_stabilizer_of_transitive G x, he,
    MulAction.index_stabilizer_of_transitive, Nat.card_fin]

end Intransitive

/-- `8 · 3 ^ m < (⌊(m + 1) / 2⌋!) ^ 3` for `m ≥ 9`. -/
theorem eight_mul_three_pow_lt (hm : 9 ≤ m) :
    8 * 3 ^ m < ((m + 1) / 2).factorial ^ 3 := by
  obtain ⟨k, hk⟩ : ∃ k, k = (m + 1) / 2 := ⟨_, rfl⟩
  have h1 : ∀ k, 5 ≤ k → 8 * 3 ^ (2 * k) < k.factorial ^ 3 := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [Nat.factorial_succ, mul_pow, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
      have h2 : 6 ^ 3 ≤ (k + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      calc 8 * (3 ^ (2 * k) * 3 ^ 2) = 9 * (8 * 3 ^ (2 * k)) := by ring
        _ < 6 ^ 3 * k.factorial ^ 3 := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ h2
  rw [← hk]
  exact (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by norm_num) (by omega))).trans_lt
    (h1 k (by omega))

/-- A group of permutations of `n` points, whose order is that of `A_n` at least, contains the even
permutations. -/
theorem alternatingGroup_le_of_factorial_le {X : Type*} [Fintype X] [DecidableEq X]
    (G : Subgroup (Equiv.Perm X)) (h : (Nat.card X).factorial ≤ 2 * Nat.card G) :
    alternatingGroup X ≤ G := by
  refine alternatingGroup_le_of_index_le_two ?_
  have h1 := G.card_mul_index
  rw [Nat.card_perm] at h1
  have h2 : 0 < Nat.card G := Nat.card_pos
  by_contra! h3
  nlinarith

section Alternating

variable {X : Type*} [Fintype X] [DecidableEq X] {G : Subgroup (Equiv.Perm X)}

/-- The order of a group of permutations of `m` points that contains the even ones. -/
theorem factorial_le_of_alternatingGroup_le (h2 : 2 ≤ m) {H : Subgroup (Equiv.Perm (Fin m))}
    (h : alternatingGroup (Fin m) ≤ H) : m.factorial ≤ 2 * Nat.card H := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 h2
  have h1 := two_mul_nat_card_alternatingGroup (α := Fin m)
  rw [Nat.card_perm, Nat.card_fin] at h1
  have := Subgroup.card_le_of_le h
  omega

/-- A group of permutations of `m` points holds a full cycle on `n` points only if
`n ^ 3 ≤ 3 ^ m`. -/
theorem IsFullCycle.pow_three_le {X : Type*} [Nonempty X] {G : Subgroup (Equiv.Perm X)}
    {c : Equiv.Perm X} (h : IsFullCycle n c) (hc : c ∈ G) (ψ : G →* Equiv.Perm (Fin m))
    (hψ : Function.Injective ψ) : n ^ 3 ≤ 3 ^ m := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h1 : orderOf (ψ ⟨c, hc⟩) = n := by
    rw [orderOf_injective ψ hψ, ← Subgroup.orderOf_coe]
    exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h.pow_eq_one)
      ((h.free x _).1 (by rw [pow_orderOf_eq_one]; rfl))
  simpa [h1] using orderOf_pow_three_le (ψ ⟨c, hc⟩)

/-- The statement for `A_m`, `m ≥ 9`. A prime `r` with `m / 2 < r ≤ m` divides `n`, or the
stabiliser of a point has an element of order `r`. In the second case, if it is transitive on the
`m` points, it is primitive there, and Bochert's bound on its index is more than twice the largest
order of a permutation of `m` points. -/
theorem primeOnce_of_nine_le [Nontrivial X] [MulAction.IsMultiplyPretransitive G X 2] (hm : 9 ≤ m)
    (hn2 : 2 < n) {c : Equiv.Perm X} (hc : c ∈ G) (h : IsFullCycle n c)
    (ψ : G →* Equiv.Perm (Fin m)) (hψ : Function.Injective ψ) (hA : alternatingGroup (Fin m) ≤ ψ.range) :
    alternatingGroup X ≤ G ∨ ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ ¬ r ^ 2 ∣ Nat.card G := by
  have hcard : Nat.card ψ.range = Nat.card G := (Nat.card_congr (ψ.ofInjective hψ).toEquiv).symm
  have h1 : m.factorial ≤ 2 * Nat.card G :=
    hcard ▸ factorial_le_of_alternatingGroup_le (by omega) hA
  have h2 : Nat.card G ∣ m.factorial := by
    have := hcard ▸ ψ.range.card_subgroup_dvd_card
    rwa [Nat.card_perm, Nat.card_fin] at this
  obtain ⟨r, hr, hr1, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega)
  have hr3 : ¬ r ^ 2 ∣ Nat.card G := fun h3 => by
    have := hr.sq_dvd_factorial_iff.1 (h3.trans h2)
    omega
  by_cases hrn : r ∣ n
  · exact .inr ⟨r, hr, hrn, hr3⟩
  left
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have : MulAction.IsPretransitive G X := MulAction.isPretransitive_of_is_two_pretransitive
  set M := MulAction.stabilizer G x
  have hM : Nat.card M * n = Nat.card G := by
    rw [← h.card_eq, ← MulAction.index_stabilizer_of_transitive G x, Subgroup.card_mul_index]
  by_cases htr : MulAction.IsPretransitive (M.map ψ) (Fin m)
  swap
  · refine alternatingGroup_le_of_factorial_le G ?_
    rwa [card_eq_of_not_isPretransitive (by omega) ψ hA x htr]
  exfalso
  -- an element of order `r`
  have h3 : r ∣ Nat.card G := by
    have h4 : r ∣ m.factorial := hr.dvd_factorial.2 (by omega)
    have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 (by omega)
    have h5 := two_mul_nat_card_alternatingGroup (α := Fin m)
    rw [Nat.card_perm, Nat.card_fin] at h5
    rw [← h5] at h4
    exact ((hr.dvd_mul.1 h4).resolve_left fun h6 => by
      have := Nat.le_of_dvd (by norm_num) h6
      omega).trans (hcard ▸ Subgroup.card_dvd_of_le hA)
  have hcM : Nat.card (M.map ψ) = Nat.card M :=
    (Nat.card_congr (M.equivMapOfInjective ψ hψ).toEquiv).symm
  have h4 : r ∣ Nat.card (M.map ψ) := by
    rw [hcM]
    exact (hr.dvd_mul.1 (hM ▸ h3)).resolve_right hrn
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' r h4
  have hP : MulAction.IsPreprimitive (M.map ψ) (Fin m) := isPreprimitive_of_orderOf hr
    (fun d hd hne => lt_of_dvd_of_lt_two_mul (by simp; omega) (by simp; omega) hd hne) a.2
    (by rw [Subgroup.orderOf_coe, ha])
  have hn := h.pow_three_le hc ψ hψ
  have hMpos : 0 < Nat.card M := Nat.card_pos
  by_cases hAM : alternatingGroup (Fin m) ≤ M.map ψ
  · have h5 := factorial_le_of_alternatingGroup_le (by omega) hAM
    rw [hcM] at h5
    have h6 := Nat.le_of_dvd m.factorial_pos h2
    nlinarith
  · have h5 := Maroti.bochert _ hP hAM
    have h6 := (M.map ψ).card_mul_index
    rw [Nat.card_perm, Nat.card_fin, hcM] at h6
    have h7 : (M.map ψ).index ≤ 2 * n := by
      refine Nat.le_of_mul_le_mul_left ?_ hMpos
      rw [h6]
      linarith
    have h8 := Nat.pow_le_pow_left (h5.trans h7) 3
    have h9 := eight_mul_three_pow_lt hm
    rw [mul_pow] at h8
    omega

end Alternating

section Six

/-- An automorphism of `A_6` that keeps the class of the 3-cycles is given by a permutation. -/
private theorem mem_range_of_isThreeCycle {φ : MulAut (alternatingGroup (Fin 6))}
    {a : alternatingGroup (Fin 6)} (ha : a.1.IsThreeCycle) (h : (φ a).1.IsThreeCycle) :
    φ ∈ (MulAut.conjNormal (H := alternatingGroup (Fin 6))).range := by
  obtain ⟨σ, hσ⟩ := CFSG.GroupTheory.AutAlternating.aut_of_preserves_threeCycle 6 (by norm_num) φ
    fun c hc => by
      obtain ⟨g, hg⟩ := isConj_iff.1 (alternatingGroup.isThreeCycle_isConj (by simp) ha hc)
      rw [← hg, map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
      exact (cycleType_conj).trans h
  exact ⟨σ, hσ.symm⟩

/-- The order of the group of automorphisms of `A_6` divides 1440. -/
theorem card_mulAut_alternatingGroup_six_dvd :
    Nat.card (MulAut (alternatingGroup (Fin 6))) ∣ 1440 := by
  set K := (MulAut.conjNormal (H := alternatingGroup (Fin 6))).range
  have hK : Nat.card K ∣ 720 := by
    have h1 := Subgroup.card_range_dvd (MulAut.conjNormal (H := alternatingGroup (Fin 6)))
    rwa [Nat.card_perm, Nat.card_fin] at h1
  -- an automorphism that is not in `K` exchanges the two classes of elements of order 3
  let A : Finset (alternatingGroup (Fin 6)) := {x | x ^ 3 = 1 ∧ x.1.supportFinset.card = 3}
  let B : Finset (alternatingGroup (Fin 6)) := {x | x ^ 3 = 1 ∧ x ≠ 1 ∧ x.1.supportFinset.card ≠ 3}
  have hAB : A.card = B.card := by decide +kernel
  have hA : ∀ x ∈ A, x.1.IsThreeCycle := fun x hx =>
    card_supportFinset_eq_three_iff.1 (Finset.mem_filter.1 hx).2.2
  have hA1 : ∀ x ∈ A, x ≠ 1 := fun x hx h => by
    have := (Finset.mem_filter.1 hx).2.2
    simp [h] at this
  have h1 : ∀ φ : MulAut (alternatingGroup (Fin 6)), φ ∉ K → ∀ x ∈ A, φ x ∈ B := fun φ hφ x hx =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _,
      by rw [← map_pow, (Finset.mem_filter.1 hx).2.1, map_one],
      fun h => hA1 x hx ((map_eq_one_iff φ φ.injective).1 h), fun h =>
        hφ (mem_range_of_isThreeCycle (hA x hx) (card_supportFinset_eq_three_iff.1 h))⟩
  have h2 : ∀ φ : MulAut (alternatingGroup (Fin 6)), φ ∉ K → ∀ x ∈ B, φ x ∈ A := fun φ hφ x hx => by
    obtain ⟨-, h3, hx1, hx2⟩ := Finset.mem_filter.1 hx
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← map_pow, h3, map_one], ?_⟩
    by_contra h4
    have h5 : φ x ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← map_pow, h3, map_one],
      fun h => hx1 ((map_eq_one_iff φ φ.injective).1 h), h4⟩
    obtain ⟨y, hy, hxy⟩ := Finset.surj_on_of_inj_on_of_card_le (fun x _ => φ x) (h1 φ hφ)
      (fun _ _ _ _ h => φ.injective h) hAB.ge _ h5
    exact hx2 (φ.injective hxy ▸ (Finset.mem_filter.1 hy).2.2)
  have hi : K.index ∣ 2 := by
    by_cases hK1 : K = ⊤
    · simp [hK1]
    obtain ⟨a, ha⟩ : ∃ a, a ∉ K := by
      by_contra! h
      exact hK1 ((Subgroup.eq_top_iff' K).2 h)
    refine (Subgroup.index_eq_two_iff.2 ⟨a, fun b => ?_⟩).dvd
    by_cases hb : b ∈ K
    · exact .inr ⟨hb, fun h => ha ((K.mul_mem_cancel_left hb).1 h)⟩
    · obtain ⟨x, hx⟩ : A.Nonempty := by decide +kernel
      exact .inl ⟨mem_range_of_isThreeCycle (hA x hx) (hA _ (h2 b hb _ (h1 a ha x hx))), hb⟩
  rw [← K.card_mul_index]
  exact mul_dvd_mul hK hi

end Six

/-- **The statement on the alternating groups.** -/
theorem simplePrimeOnce_alternatingGroup (hn : AlmostSquarefree n) (hnp : ¬ n.Prime) (h4 : 4 < n)
    (h5 : 5 ≤ m) : SimplePrimeOnce (alternatingGroup (Fin m)) n := by
  have hT : ∀ p, p.Prime → p ≠ 2 → p ≤ m → p ∣ Nat.card (alternatingGroup (Fin m)) :=
    fun p hp hp2 hpm => by
      have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 (by omega)
      have h1 := two_mul_nat_card_alternatingGroup (α := Fin m)
      rw [Nat.card_perm, Nat.card_fin] at h1
      exact (hp.dvd_mul.1 (h1 ▸ hp.dvd_factorial.2 hpm)).resolve_left fun h2 =>
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)
  have h8 : ¬ 8 ∣ n := hn.1
  have h9 : ¬ 9 ∣ n := fun h => hn.2 3 Nat.prime_three (by norm_num) h
  intro X _ _ G S h2 hc hS hcent he
  obtain ⟨c, hcG, h⟩ := id hc
  obtain ⟨e⟩ := id he
  rcases isEmpty_or_nonempty X with hX | hX
  · exact .inl fun g _ => Subsingleton.elim 1 g ▸ one_mem G
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.1 (by rw [h.card_eq]; omega)
  rcases eq_or_ne m 6 with rfl | h6
  · obtain ⟨φ, hφ, -⟩ := exists_hom_mulAut S hcent e
    have hG := (Nat.card_congr (φ.ofInjective hφ).toEquiv ▸ φ.range.card_subgroup_dvd_card).trans
      card_mulAut_alternatingGroup_six_dvd
    rcases eq_or_ne n 6 with rfl | hn6
    · refine .inl (alternatingGroup_le_of_factorial_le G ?_)
      have h1 := two_mul_nat_card_alternatingGroup (α := Fin 6)
      rw [Nat.card_perm, Nat.card_fin, ← Nat.card_congr e.toEquiv] at h1
      have := Nat.le_of_dvd Nat.card_pos S.card_subgroup_dvd_card
      rw [h.card_eq]
      omega
    by_cases h5n : 5 ∣ n
    · exact .inr ⟨5, by norm_num, h5n, fun h => absurd (h.trans hG) (by norm_num)⟩
    exfalso
    -- `n` and `n - 1` divide the order of `G`
    have h3 : n * (n - 1) ∣ Nat.card G := by
      obtain ⟨x, y, hxy⟩ := exists_pair_ne X
      have h1 := MulAction.IsMultiplyPretransitive.index_of_fixingSubgroup_eq (G := G) {x, y}
        (by rwa [Set.ncard_pair hxy])
      rw [Set.ncard_pair hxy, h.card_eq, Nat.choose_two_right, Nat.factorial_two,
        Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd] at h1
      exact h1 ▸ Subgroup.index_dvd_card _
    have h3 := h3.trans hG
    have h10 : n < 39 := by
      by_contra! h7
      have := Nat.le_of_dvd (by norm_num) h3
      have : 39 * 38 ≤ n * (n - 1) := Nat.mul_le_mul h7 (by omega)
      omega
    clear h h2 hc hT hn hnp
    interval_cases n <;> revert h3 h5n h8 h9 hn6 <;> decide
  obtain ⟨ψ, hψ, hA⟩ := exists_hom_perm S hcent h5 h6 e
  rcases le_or_gt 9 m with h9m | h9m
  · exact primeOnce_of_nine_le h9m (by omega) hcG h ψ hψ hA
  have hn3 := h.pow_three_le hcG ψ hψ
  have hr : ∀ r, r.Prime → m < 2 * r → r ∣ n → ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ ¬ r ^ 2 ∣ Nat.card G :=
    fun r hr hrm hrn => ⟨r, hr, hrn, fun h3 => by
      have h1 := (Nat.card_congr (ψ.ofInjective hψ).toEquiv) ▸ ψ.range.card_subgroup_dvd_card
      rw [Nat.card_perm, Nat.card_fin] at h1
      have := hr.sq_dvd_factorial_iff.1 (h3.trans h1)
      omega⟩
  obtain rfl | h7 : m = 5 ∨ 7 ≤ m := by omega
  · have : n < 7 := by
      by_contra! h7
      have := Nat.pow_le_pow_left h7 3
      omega
    obtain rfl | rfl : n = 5 ∨ n = 6 := by omega
    · exact absurd (by norm_num) hnp
    · exact .inr (hr 3 (by norm_num) (by norm_num) (by norm_num))
  · have h19 : n < 19 := by
      by_contra! h7
      have := Nat.pow_le_pow_left h7 3
      have := Nat.pow_le_pow_right (n := 3) (by norm_num) (show m ≤ 8 by omega)
      omega
    have h7n : n ≠ 7 := fun e => hnp (e ▸ by norm_num)
    rcases lt_or_ge n 14 with h14 | h14
    · exact simplePrimeOnce_of_prime_dvd_card (p := 7) (by norm_num)
        (hT 7 (by norm_num) (by norm_num) h7) (by omega) h7n (by omega) (by omega)
        X G S h2 hc hS hcent he
    · have h17 : n ≠ 17 := fun e => hnp (e ▸ by norm_num)
      obtain rfl | rfl : n = 14 ∨ n = 15 := by omega
      · exact .inr (hr 7 (by norm_num) (by omega) (by norm_num))
      · exact .inr (hr 5 (by norm_num) (by omega) (by norm_num))

/-- **The whole conjecture from the classification of finite simple groups and the statement on the
simple groups of Lie type and on the sporadic ones.** -/
theorem bciNoteClockConjecture_of_lie_of_sporadic (hC : TauCeti.ClassificationStatement.{0})
    (hL : ∀ n, AlmostSquarefree n → ¬ n.Prime → 4 < n → ∀ i,
      SimplePrimeOnce (TauCeti.CFSGIndex.lie i).Group n)
    (hS : ∀ n, AlmostSquarefree n → ¬ n.Prime → 4 < n → ∀ i,
      SimplePrimeOnce (TauCeti.CFSGIndex.sporadic i).Group n) : BCINoteClockConjecture :=
  bciNoteClockConjecture_of_simplePrimeOnce hC fun n hn hp h4 i hi => match i with
    | .cyclic _ _ => (hi ⟨⟨fun a b => mul_comm (G := Multiplicative (ZMod _)) a b⟩⟩).elim
    | .alternating _ h5 => simplePrimeOnce_alternatingGroup hn hp h4 h5
    | .lie i => hL n hn hp h4 i
    | .sporadic i => hS n hn hp h4 i

end OrbitCover.Squarefree
