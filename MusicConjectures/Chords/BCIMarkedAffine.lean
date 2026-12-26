module

public import MusicConjectures.Chords.BCIMarkedNotes
public import MusicConjectures.Chords.BCIOfCyclicStep

/-!
# Chords with one marked note, whose web keeps the classes modulo a prime `M`

`π : ZMod n →+* ZMod M` is the reduction modulo `M`, and the web of `A` has a group `G` as in
`BCIMarkedNotes.lean`: `A` has in each class modulo `M` no note, all the notes, or all the notes of
one of these two kinds but for one *marked* note.

* `affineEquiv_of_marked`: if `A` has exactly one marked note, a chord `B` is an affine image of `A`
  when an isomorphism of their webs carries the classes modulo `M` to such classes. With the marked
  notes moved to 0, the classes that are full for `A` and for `B` correspond by an isomorphism of
  digraphs on `ZMod M`; for `M` = 2 and 5 this comes from a multiplication
  (`UnitOnClasses`, checked by computation), and a unit of `ZMod n` gives the same multiplication.
* `affineEquiv_or_sameCycle`: with no marked note `A` has the period `M`; with two of them there is
  a second system of parts.

The proof on paper is in `notes/problems/bci-cyclic-step.md`, section 8.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Finset

/-! ### The classes -/

/-- An isomorphism of two Cayley digraphs on `ZMod M` gives a multiplication that carries the first
set of differences to the second one. `β` is the inverse of the isomorphism, and
`d ↦ S (β d - β 0)` the second set. -/
def UnitOnClasses (M : ℕ) : Prop :=
  ∀ (β : Equiv.Perm (ZMod M)) (S : ZMod M → Bool),
    (∀ r s, r ≠ s → S (β r - β s) = S (β (r - s) - β 0)) →
      ∃ t, t ≠ 0 ∧ ∀ r, r ≠ 0 → S r = S (β (t * r) - β 0)

theorem unitOnClasses_two : UnitOnClasses 2 := by unfold UnitOnClasses; decide +kernel

theorem unitOnClasses_five : UnitOnClasses 5 := by unfold UnitOnClasses; decide +kernel

variable {n M : ℕ} [NeZero n]

/-- **Exactly one marked note.** -/
theorem affineEquiv_of_marked (hM : M.Prime) (hU : UnitOnClasses M) (hMn : M ∣ n)
    {π : ZMod n →+* ZMod M} {A B : Finset (ZMod n)}
    {a b : Equiv.Perm (ZMod n)} (hab : WebIso (A : Set (ZMod n)) B a b)
    (ha : ∀ x y, π x = π y ↔ π (a x) = π (a y))
    (hp : ∀ r, (∀ u, π u = π r → u ∈ A) ∨ (∀ u, π u = π r → u ∉ A) ∨
      ∃ v, π v = π r ∧ Marked π A v)
    {v : ZMod n} (hv : Marked π A v) (hu : ∀ w, Marked π A w → w = v) : AffineEquiv A B := by
  classical
  have : Fact M.Prime := ⟨hM⟩
  have hw : ∀ y z, z - y ∈ A ↔ b z - a y ∈ B := hab
  -- the marked note of `B`
  set v' := b v - a 0 with hv'
  have hmB : Marked π B v' := by
    have := marked_sub_of (x := 0) (z := v) hw ha (by simpa using hv)
    exact this
  have hbv : ∀ x, b (x + v) = a x + v' := fun x => by
    have h1 : Marked π B (b (x + v) - a x) := marked_sub_of hw ha (by simpa using hv)
    have h2 : Marked π A (b.symm (b (x + v) - a x + a 0) - 0) :=
      (marked_sub_iff hw ha).2 (by simpa using h1)
    have h3 := hu _ h2
    rw [sub_zero, Equiv.symm_apply_eq] at h3
    rw [hv', ← h3]; ring
  have key : ∀ x y, y - x + v ∈ A ↔ a y - a x + v' ∈ B := fun x y => by
    have := hw x (y + v)
    rwa [hbv, add_sub_right_comm, add_sub_right_comm] at this
  -- the classes
  have hcA : ∀ x y, π x = π y → π x ≠ 0 → (x + v ∈ A ↔ y + v ∈ A) := fun x y hxy hx => by
    have e : π (y + v) = π (x + v) := by rw [map_add, map_add, hxy]
    rcases hp (x + v) with h | h | ⟨w, hw1, hw2⟩
    · exact iff_of_true (h _ rfl) (h _ e)
    · exact iff_of_false (h _ rfl) (h _ e)
    · rw [hu w hw2, map_add] at hw1
      exact absurd (by simpa using hw1.symm) hx
  have hsurj : Function.Surjective π := ZMod.ringHom_surjective π
  let s := Function.surjInv hsurj
  have hs : ∀ r, π (s r) = r := Function.surjInv_eq hsurj
  let α : Equiv.Perm (ZMod M) := Equiv.ofBijective (fun r => π (a (s r)))
    (Finite.injective_iff_bijective.1 fun x y hxy => by
      rw [← hs x, ← hs y]; exact (ha _ _).2 hxy)
  have hα : ∀ x, α (π x) = π (a x) := fun x => (ha _ _).1 (hs _)
  let S : ZMod M → Bool := fun r => decide (s r + v ∈ A)
  have hS : ∀ x, π x ≠ 0 → (x + v ∈ A ↔ S (π x) = true) := fun x hx => by
    rw [decide_eq_true_iff]
    exact hcA _ _ (hs _).symm hx
  -- the classes of `B` through `α`
  have hSB : ∀ x y, π x ≠ π y → (a y - a x + v' ∈ B ↔ S (π y - π x) = true) := fun x y hxy => by
    rw [← key, hS _ (by rw [map_sub, sub_ne_zero]; exact hxy.symm), map_sub]
  have hB : ∀ x, π x ≠ 0 → (x + v' ∈ B ↔ S (α.symm (π x) - α.symm 0) = true) := fun x hx => by
    have h1 := hSB (a.symm 0) (a.symm x) fun h => hx (by
      rw [ha, Equiv.apply_symm_apply, Equiv.apply_symm_apply, map_zero] at h; exact h.symm)
    have h2 : ∀ x, π (a.symm x) = α.symm (π x) := fun x => by
      rw [Equiv.eq_symm_apply, hα, Equiv.apply_symm_apply]
    rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply, sub_zero, h2, h2, map_zero] at h1
  obtain ⟨t, ht, h1⟩ := hU α.symm S fun r r' hr => by
    obtain ⟨x, rfl⟩ := hsurj r
    obtain ⟨y, rfl⟩ := hsurj r'
    rw [Bool.eq_iff_iff]
    have h2 : ∀ x, π (a.symm x) = α.symm (π x) := fun x => by
      rw [Equiv.eq_symm_apply, hα, Equiv.apply_symm_apply]
    have h3 := hSB (a.symm y) (a.symm x) (by
      rw [h2, h2]; exact fun h => hr (α.symm.injective h).symm)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, h2, h2] at h3
    rw [← h3, ← π.map_sub, ← hB _ (by rwa [π.map_sub, sub_ne_zero])]
  obtain ⟨u, hut⟩ : ∃ u : (ZMod n)ˣ, π u = t := by
    obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hMn (Units.mk0 t ht)
    refine ⟨u, ?_⟩
    rw [Subsingleton.elim π (ZMod.castHom hMn (ZMod M))]
    exact congrArg Units.val hu
  have h0 : v ∈ A ↔ v' ∈ B := by simpa using key 0 0
  have main : ∀ y, y + v ∈ A ↔ u * y + v' ∈ B := fun y => by
    by_cases hy : π y = 0
    · by_cases hy0 : y = 0
      · simpa [hy0] using h0
      have e1 : π (y + v) = π v := by rw [map_add, hy, zero_add]
      have e2 : π (u * y + v') = π v' := by rw [map_add, map_mul, hy, mul_zero, zero_add]
      have e3 : y + v ≠ v := by simpa using hy0
      have e4 : u * y + v' ≠ v' := by simpa using hy0
      have hA : y + v ∈ A ↔ v ∉ A := by
        rcases hv with h | h
        · exact iff_of_false (fun h2 => e3 ((h _ e1).1 h2)) (not_not.2 ((h v rfl).2 rfl))
        · exact iff_of_true ((h _ e1).2 e3) fun h2 => (h v rfl).1 h2 rfl
      have hB : u * y + v' ∈ B ↔ v' ∉ B := by
        rcases hmB with h | h
        · exact iff_of_false (fun h2 => e4 ((h _ e2).1 h2)) (not_not.2 ((h v' rfl).2 rfl))
        · exact iff_of_true ((h _ e2).2 e4) fun h2 => (h v' rfl).1 h2 rfl
      rw [hA, hB, h0]
    · rw [hS y hy, h1 _ hy, hB _ (by rw [π.map_mul, hut]; exact mul_ne_zero ht hy),
        π.map_mul, hut]
  refine affineEquiv_iff.2 ⟨u, v' - u * v, u.isUnit, fun x => ?_⟩
  have := main (x - v)
  rwa [sub_add_cancel, mul_sub, sub_add_eq_add_sub, add_sub_assoc] at this

/-! ### The orbits of the powers of the translation by 1 -/

/-- The orbits of the translation by `M` are the classes modulo `M`. -/
theorem sameCycle_addRight_pow_iff (hM : M ∣ n) {x y : ZMod n} :
    (Equiv.addRight (1 : ZMod n) ^ M).SameCycle x y ↔
      ZMod.castHom hM (ZMod M) x = ZMod.castHom hM (ZMod M) y := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, (Equiv.addRight (1 : ZMod n) ^ m) x = y :=
    ⟨(y - x).val, by rw [addRight_one_pow, nsmul_one, ZMod.natCast_zmod_val, add_sub_cancel]⟩
  have h2 := sameCycle_pow_zpow_apply (isFullCycle_addRight_one n).free hM x m
  rw [zpow_natCast, Int.natCast_dvd_natCast] at h2
  rw [h2, addRight_one_pow, map_add, left_eq_add, nsmul_one, map_natCast,
    ZMod.natCast_eq_zero_iff]

/-- The orbits of the powers of a conjugate. -/
theorem sameCycle_inv_conj_pow {X : Type*} {a c : Equiv.Perm X} {m : ℕ} {x y : X} :
    ((a⁻¹ * c * a) ^ m).SameCycle x y ↔ (c ^ m).SameCycle (a x) (a y) := by
  have := Equiv.Perm.sameCycle_conj (f := c ^ m) (g := a⁻¹) (x := x) (y := y)
  rwa [← conj_pow, inv_inv] at this

/-- Two full cycles that keep the orbits of the `M`-th power of the first one: the `M`-th power of
the second one has the same orbits. -/
theorem IsFullCycle.sameCycle_pow_iff {X : Type*} [Finite X] {N : ℕ} {c c' : Equiv.Perm X}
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

/-! ### The three cases -/

/-- **Classes modulo a prime `M`, of `q + 1` notes, `q > M` a prime, with a 2-transitive group.**
The two chords are affine images of each other, or the group keeps the classes modulo `q + 1`. -/
theorem affineEquiv_or_le_orbKeep {q : ℕ} (hn : n = M * (q + 1)) (hM : M.Prime) (hq : q.Prime)
    (hMq : M < q) (hU : UnitOnClasses M) {A B : Finset (ZMod n)} {a b : Equiv.Perm (ZMod n)}
    (hA : chordPer (A : Set (ZMod n)) = ⊥) (hab : WebIso (A : Set (ZMod n)) B a b)
    {K : Subgroup (Equiv.Perm (ZMod n))}
    (hK : K ≤ (webGroup (A : Set (ZMod n))).map (MonoidHom.fst _ _))
    (hc : a⁻¹ * Equiv.addRight 1 * a ∈ K) (hH : K ≤ orbKeep (Equiv.addRight (1 : ZMod n) ^ M))
    (h2 : ∀ p p', (Equiv.addRight (1 : ZMod n) ^ M).SameCycle 0 p →
      (Equiv.addRight (1 : ZMod n) ^ M).SameCycle 0 p' → p ≠ 0 → p' ≠ 0 →
        ∃ g ∈ K, g 0 = 0 ∧ g p = p') :
    AffineEquiv A B ∨
      ¬ M ∣ q + 1 ∧ K ≤ orbKeep (Equiv.addRight (1 : ZMod n) ^ (q + 1)) := by
  classical
  have hMn : M ∣ n := ⟨_, hn⟩
  have hqn : q + 1 ∣ n := ⟨M, by rw [hn, mul_comm]⟩
  have : NeZero M := ⟨hM.ne_zero⟩
  set π := ZMod.castHom hMn (ZMod M) with hπ
  have horb : ∀ {x y}, (Equiv.addRight (1 : ZMod n) ^ M).SameCycle x y ↔ π x = π y :=
    sameCycle_addRight_pow_iff hMn
  have hf := isFullCycle_addRight_one n
  have hf' : IsFullCycle n (a⁻¹ * Equiv.addRight 1 * a) := by simpa using hf.conj_by a⁻¹
  -- the isomorphism carries classes to classes
  have ha : ∀ x y, π x = π y ↔ π (a x) = π (a y) := fun x y => by
    rw [← horb, ← horb, hf.sameCycle_pow_iff hf' hMn (hH hc), sameCycle_inv_conj_pow]
  have hcard : #(cls0 π) = q + 1 := by
    have h1 := card_eq_sum_card_fiberwise (f := π) (s := univ) (t := univ) fun _ _ => mem_univ _
    rw [sum_const_nat (m := #(cls0 π)), card_univ, card_univ, ZMod.card, ZMod.card] at h1
    · exact Nat.eq_of_mul_eq_mul_left hM.pos (h1.symm.trans hn)
    · intro r _
      obtain ⟨r, rfl⟩ := ZMod.ringHom_surjective π r
      refine card_equiv (Equiv.subRight r) fun x => ?_
      simp [cls0, sub_eq_zero]
  let G := webGroup (A : Set (ZMod n)) ⊓ K.comap (MonoidHom.fst _ _)
  have hGA : G ≤ webGroup (A : Set (ZMod n)) := inf_le_left
  have hGK : ∀ g ∈ K, ∃ w ∈ G, w.1 = g := fun g hg => by
    obtain ⟨w, hw, rfl⟩ := hK hg
    exact ⟨w, ⟨hw, hg⟩, rfl⟩
  have hG : ∀ g ∈ G, ∀ x y, π x = π y ↔ π (g.1 x) = π (g.1 y) := fun g hg x y => by
    rw [← horb, ← horb]; exact hH hg.2 x y
  have h2' : ∀ p p', π p = 0 → π p' = 0 → p ≠ 0 → p' ≠ 0 →
      ∃ g ∈ G, g.1 0 = 0 ∧ g.1 p = p' := fun p p' h1 h3 h4 h5 => by
    obtain ⟨g, hg, h6⟩ := h2 p p' (by rw [horb, h1, map_zero]) (by rw [horb, h3, map_zero]) h4 h5
    obtain ⟨w, hw, rfl⟩ := hGK g hg
    exact ⟨w, hw, h6⟩
  have hp := piece_cases hq hMq hcard hGA hG h2'
  by_cases h0 : ∃ v, Marked π A v
  · obtain ⟨v, hv⟩ := h0
    by_cases h1 : ∀ w, Marked π A w → w = v
    · exact .inl (affineEquiv_of_marked hM hU hMn hab ha hp hv h1)
    · push Not at h1
      obtain ⟨w, hw, hwv⟩ := h1
      refine .inr ⟨not_dvd_of_marked hn hq hMq hcard hGA hG h2' hw hv hwv, fun g hg x y => ?_⟩
      obtain ⟨g, hgG, rfl⟩ := hGK g hg
      have h3 := keeps_nsmul_of_marked hM hn hq hMq hcard hGA hG h2' hw hv hwv g hgG x y
      have h4 : ∀ x : ZMod n, M • x = 0 ↔ ZMod.castHom hqn (ZMod (q + 1)) x = 0 := fun x => by
        obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective x
        have h5 : n ∣ M * k ↔ M * (q + 1) ∣ M * k := by rw [← hn]
        rw [map_natCast, ZMod.natCast_eq_zero_iff, nsmul_eq_mul, ← Nat.cast_mul,
          ZMod.natCast_eq_zero_iff, h5, Nat.mul_dvd_mul_iff_left hM.pos]
      rwa [h4, h4, map_sub, map_sub, sub_eq_zero, sub_eq_zero, ← sameCycle_addRight_pow_iff,
        ← sameCycle_addRight_pow_iff] at h3
  · -- no marked note: `M` is a period
    exfalso
    have h1 : (M : ZMod n) ∈ chordPer (A : Set (ZMod n)) := fun x => by
      have e : π (x + M) = π x := by rw [map_add, map_natCast, ZMod.natCast_self, add_zero]
      rcases hp x with h | h | ⟨v, -, hv⟩
      · exact iff_of_true (h _ rfl) (h _ e)
      · exact iff_of_false (h _ rfl) (h _ e)
      · exact (h0 ⟨v, hv⟩).elim
    rw [hA, AddSubgroup.mem_bot, ZMod.natCast_eq_zero_iff] at h1
    have h3 := Nat.le_of_dvd hM.pos h1
    have := hq.pos
    have := hM.pos
    nlinarith

end OrbitCover.Squarefree
