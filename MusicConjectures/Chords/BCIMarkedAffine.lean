module

public import MusicConjectures.Chords.BCIMarkedNotes
public import MusicConjectures.Chords.BCIOfCyclicStep
public import MusicConjectures.Chords.BCICyclicStepSylow
public import MusicConjectures.Chords.BCIBlockDegree

/-!
# Chords with one marked note, whose web keeps the classes modulo a prime `M`

`π : ZMod n →+* ZMod M` is the reduction modulo `M`, and the web of `A` has a group `G` as in
`BCIMarkedNotes.lean`: `A` has in each class modulo `M` no note, all the notes, or all the notes of
one of these two kinds but for one *marked* note.

* `affineEquiv_of_marked`: if `A` has exactly one marked note, a chord `B` is an affine image of `A`
  when an isomorphism of their webs carries the classes modulo `M` to such classes. With the marked
  notes moved to 0, the classes that are full for `A` and for `B` correspond by an isomorphism of
  digraphs on `ZMod M`; this comes from a multiplication (`unitOnClasses_of_prime`, by Sylow's
  theorem), and a unit of `ZMod n` gives the same multiplication.
* `affineEquiv_or_le_orbKeep`: with no marked note `A` has the period `M`; with two of them there is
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

/-- A group of permutations of `ZMod M`, `M` prime, whose order is a power of `M` and that holds the
translation by 1 has only translations. -/
theorem le_zpowers_of_isPGroup {M : ℕ} (hM : M.Prime) {Q : Subgroup (Equiv.Perm (ZMod M))}
    (hQ : IsPGroup M Q) (hcQ : Equiv.addRight 1 ∈ Q) :
    Q ≤ Subgroup.zpowers (Equiv.addRight (1 : ZMod M)) := by
  have : Fact M.Prime := ⟨hM⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hQ
  have h1 : ¬ M ^ 2 ∣ Nat.card Q :=
    not_sq_dvd_card hM (by rw [Nat.card_zmod]; have := hM.pos; omega) Q
  have h2 : k < 2 := not_le.1 fun h => h1 (hk ▸ pow_dvd_pow M h)
  refine (Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).2 hcQ) ?_).ge
  rw [Nat.card_zpowers, orderOf_eq_prime (isFullCycle_addRight_one M).pow_eq_one fun h =>
    one_ne_zero (α := ZMod M) (by simpa using DFunLike.congr_fun h 0), hk]
  exact (Nat.pow_le_pow_right hM.pos (Nat.lt_succ_iff.1 h2)).trans (pow_one M).le

/-- **Coloured webs on a prime number of points.** Let `τ` and `τ'` colour `ZMod M`, `M` prime, `τ`
without period. If two permutations `α`, `β` carry the colour of each difference `z - y` to that of
`β z - α y`, then `τ'` is `τ` after an affine map. This is Babai's lemma for the group of the pairs
`(g, h)` that keep the colours; without period the first component gives the second. -/
theorem exists_affine_of_coloured {M : ℕ} (hM : M.Prime) {C : Type*} {τ τ' : ZMod M → C}
    (hτ : ∀ p, (∀ r, τ (r + p) = τ r) → p = 0) {α β : Equiv.Perm (ZMod M)}
    (h : ∀ y z, τ' (β z - α y) = τ (z - y)) :
    ∃ t s : ZMod M, t ≠ 0 ∧ ∀ r, τ' (t * r + s) = τ r := by
  have : Fact M.Prime := ⟨hM⟩
  let G : Subgroup (Equiv.Perm (ZMod M) × Equiv.Perm (ZMod M)) :=
    { carrier := {g | ∀ y z, τ (g.2 z - g.1 y) = τ (z - y)}
      one_mem' := fun _ _ => rfl
      mul_mem' := fun {g g'} hg hg' y z => (hg _ _).trans (hg' y z)
      inv_mem' := fun {g} hg y z => by simpa using (hg (g.1⁻¹ y) (g.2⁻¹ z)).symm }
  set c : Equiv.Perm (ZMod M) := Equiv.addRight 1 with hc
  have hc1 : ∀ x, c x = x + 1 := fun _ => rfl
  have hcM : c ^ M = 1 := (isFullCycle_addRight_one M).pow_eq_one
  have hcpow : ∀ a : Equiv.Perm (ZMod M), (a⁻¹ * c * a) ^ M = 1 := fun a => by
    have := conj_pow (a := a⁻¹) (b := c) (i := M)
    rw [inv_inv] at this
    rw [this, hcM]; group
  have hcG : (c, c) ∈ G := fun y z => by simp only [hc1, add_sub_add_right_eq_sub]
  have hcG' : (α⁻¹ * c * α, β⁻¹ * c * β) ∈ G := fun y z => by
    have e : ∀ (a : Equiv.Perm (ZMod M)) x, a ((a⁻¹ * c * a) x) = a x + 1 := fun a x => by
      simp [hc1]
    rw [← h, e, e, add_sub_add_right_eq_sub, h]
  -- Sylow, in `G`
  have hcyc : IsPGroup M (Subgroup.zpowers (⟨(c, c), hcG⟩ : G)) :=
    IsPGroup.of_card_dvd_pow (n := 1) (by
      rw [Nat.card_zpowers, pow_one]
      exact orderOf_dvd_of_pow_eq_one (Subtype.ext (Prod.ext hcM hcM)))
  obtain ⟨P, hP⟩ := hcyc.exists_le_sylow
  obtain ⟨x, hx⟩ := P.exists_isConj_of_orderOf_dvd_pow
    (g := ⟨(α⁻¹ * c * α, β⁻¹ * c * β), hcG'⟩) (n := 1) (by
      rw [pow_one]
      exact orderOf_dvd_of_pow_eq_one (Subtype.ext (Prod.ext (hcpow α) (hcpow β))))
  obtain ⟨g, hg⟩ := isConj_iff.1 hx.symm
  let f : G →* Equiv.Perm (ZMod M) := (MonoidHom.fst _ _).comp G.subtype
  have hcP : (⟨(c, c), hcG⟩ : G) ∈ (P : Subgroup G) := hP (Subgroup.mem_zpowers _)
  obtain ⟨z, hz⟩ := le_zpowers_of_isPGroup hM (P.isPGroup.map f) ⟨_, hcP, rfl⟩
    (Subgroup.mem_map_of_mem f x.2)
  obtain ⟨t, ht⟩ := exists_pow_eq_zpow c z
  have hg1 : c ^ t = g.1.1 * (α⁻¹ * c * α) * g.1.1⁻¹ :=
    (ht.trans hz).trans (congrArg (fun w : G => w.1.1) hg).symm
  -- the second component is the same translation
  have hg2 : c ^ t = g.1.2 * (β⁻¹ * c * β) * g.1.2⁻¹ := by
    set w := g.1.2 * (β⁻¹ * c * β) * g.1.2⁻¹ with hw
    have hwG : (c ^ t, w) ∈ G := by
      have h1 := G.mul_mem (G.mul_mem g.2 hcG') (G.inv_mem g.2)
      rw [hg1]
      exact h1
    ext1 x
    have h1 : ∀ r, τ (r + (w x - (x + t))) = τ r := fun r => by
      have h2 := hwG (x - r) x
      have h3 : (c ^ t) (x - r) = x - r + t := by rw [hc, addRight_one_pow, nsmul_one]
      change τ (w x - (c ^ t) (x - r)) = _ at h2
      rw [h3, sub_sub_cancel] at h2
      rw [← h2]; congr 1; ring
    rw [hc, addRight_one_pow, nsmul_one]
    exact (sub_eq_zero.1 (hτ _ h1)).symm
  -- both maps are affine, with the multiplier `t`
  have key : ∀ a k : Equiv.Perm (ZMod M), c ^ t = k * (a⁻¹ * c * a) * k⁻¹ →
      ∀ m : ℕ, a (k⁻¹ (m * t)) = a (k⁻¹ 0) + m := fun a k hk m => by
    have h1 : ∀ x, a (k⁻¹ (x + t)) = a (k⁻¹ x) + 1 := fun x => by
      have h2 : x + t = k (a⁻¹ (c (a (k⁻¹ x)))) := by
        rw [← nsmul_one, ← addRight_one_pow, ← hc, hk]; rfl
      rw [h2]; simp [hc1]
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, h1, ih, add_assoc]
  have ht0 : (t : ZMod M) ≠ 0 := fun h0 => by
    have h1 := key α g.1.1 hg1 1
    rw [h0, mul_zero, Nat.cast_one] at h1
    simp at h1
  refine ⟨(t : ZMod M)⁻¹, β (g.1.2⁻¹ 0) - α (g.1.1⁻¹ 0), inv_ne_zero ht0, fun r => ?_⟩
  have h1 := key β g.1.2 hg2 (r * (t : ZMod M)⁻¹).val
  rw [ZMod.natCast_zmod_val, inv_mul_cancel_right₀ ht0] at h1
  have h2 := G.inv_mem g.2 0 r
  calc _ = τ' (β (g.1.2⁻¹ r) - α (g.1.1⁻¹ 0)) := by rw [h1]; congr 1; ring
    _ = τ (g.1.2⁻¹ r - g.1.1⁻¹ 0) := h _ _
    _ = τ (r - 0) := h2
    _ = τ r := by rw [sub_zero]

/-- **Digraphs on a prime number of points.** The translation by 1 and its copy by `β` generate
Sylow subgroups of the group of the digraph. This is the case of prime order of a lemma of L. Babai,
Acta Math. Acad. Sci. Hungar. 29 (1977), 329–336. -/
theorem unitOnClasses_of_prime {M : ℕ} (hM : M.Prime) : UnitOnClasses M := by
  intro β S hβ
  have : Fact M.Prime := ⟨hM⟩
  let S' : ZMod M → Bool := fun d => S (β d - β 0)
  let G : Subgroup (Equiv.Perm (ZMod M)) :=
    { carrier := {g | ∀ r s, r ≠ s → S' (g r - g s) = S' (r - s)}
      one_mem' := fun _ _ _ => rfl
      mul_mem' := fun {g g'} hg hg' r s h =>
        (hg _ _ (g'.injective.ne h)).trans (hg' r s h)
      inv_mem' := fun {g} hg r s h => by
        simpa using (hg _ _ (g⁻¹.injective.ne h)).symm }
  set c : Equiv.Perm (ZMod M) := Equiv.addRight 1 with hc
  have hc1 : ∀ x, c x = x + 1 := fun _ => rfl
  have hcG : c ∈ G := fun r s _ => by rw [hc1, hc1, add_sub_add_right_eq_sub]
  have hcG' : β⁻¹ * c * β ∈ G := fun r s h => by
    have e : ∀ x, β ((β⁻¹ * c * β) x) = β x + 1 := fun x => by simp [hc1]
    have h1 := hβ _ _ ((β⁻¹ * c * β).injective.ne h)
    rw [e, e, add_sub_add_right_eq_sub] at h1
    exact h1.symm.trans (hβ r s h)
  have hcM : c ^ M = 1 := (isFullCycle_addRight_one M).pow_eq_one
  obtain ⟨Q, hQ, hcQ, g, hg, hgQ⟩ := exists_isPGroup_conj_mem (ℓ := M) (k := 1) hcG hcG'
    (by rwa [pow_one]) (by
      have := conj_pow (a := β⁻¹) (b := c) (i := M)
      rw [inv_inv] at this
      rw [pow_one, this, hcM]; group)
  obtain ⟨z, hz⟩ := le_zpowers_of_isPGroup hM hQ hcQ hgQ
  obtain ⟨t, ht⟩ := exists_pow_eq_zpow c z
  -- `γ = β g⁻¹` is affine
  have hγ : ∀ x, β (g⁻¹ (x + t)) = β (g⁻¹ x) + 1 := fun x => by
    have h1 : c ^ t = g * (β⁻¹ * c * β) * g⁻¹ := ht.trans hz
    have h2 : x + t = g (β⁻¹ (c (β (g⁻¹ x)))) := by
      rw [← nsmul_one, ← addRight_one_pow, ← hc, h1]; rfl
    rw [h2]; simp [hc1]
  have hγm : ∀ m : ℕ, β (g⁻¹ (m * t)) = β (g⁻¹ 0) + m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, hγ, ih, add_assoc]
  have ht0 : (t : ZMod M) ≠ 0 := fun h => by
    have := hγ 0
    rw [h, add_zero] at this
    simp at this
  refine ⟨t, ht0, fun r hr => ?_⟩
  have h1 := hγm r.val
  rw [ZMod.natCast_zmod_val] at h1
  have h3 : r * t ≠ 0 := mul_ne_zero hr ht0
  calc S r = S (β (g⁻¹ (r * t)) - β (g⁻¹ 0)) := by rw [h1, add_sub_cancel_left]
    _ = S' (g⁻¹ (r * t) - g⁻¹ 0) := hβ _ _ (g⁻¹.injective.ne h3)
    _ = S' (r * t - 0) := inv_mem hg _ _ h3
    _ = S (β (t * r) - β 0) := by rw [sub_zero, mul_comm]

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

/-- An isomorphism of webs carries the classes modulo `M` to such classes, when the copy of the
translation by 1 keeps them. -/
theorem castHom_eq_iff_of_mem_orbKeep (hM : M ∣ n) {a : Equiv.Perm (ZMod n)}
    (hc : a⁻¹ * Equiv.addRight 1 * a ∈ orbKeep (Equiv.addRight (1 : ZMod n) ^ M)) (x y : ZMod n) :
    ZMod.castHom hM (ZMod M) x = ZMod.castHom hM (ZMod M) y ↔
      ZMod.castHom hM (ZMod M) (a x) = ZMod.castHom hM (ZMod M) (a y) := by
  have hf := isFullCycle_addRight_one n
  have hf' : IsFullCycle n (a⁻¹ * Equiv.addRight 1 * a) := by simpa using hf.conj_by a⁻¹
  rw [← sameCycle_addRight_pow_iff hM, ← sameCycle_addRight_pow_iff hM,
    hf.sameCycle_pow_iff hf' hM hc, sameCycle_inv_conj_pow]

/-- A group on the notes, 2-transitive on the class of 0 modulo `M`, seen in the group of the
web. -/
theorem exists_partGroup (hM : M ∣ n) {A : Finset (ZMod n)} {K : Subgroup (Equiv.Perm (ZMod n))}
    (hK : K ≤ (webGroup (A : Set (ZMod n))).map (MonoidHom.fst _ _))
    (hH : K ≤ orbKeep (Equiv.addRight (1 : ZMod n) ^ M))
    (h2 : ∀ p p', (Equiv.addRight (1 : ZMod n) ^ M).SameCycle 0 p →
      (Equiv.addRight (1 : ZMod n) ^ M).SameCycle 0 p' → p ≠ 0 → p' ≠ 0 →
        ∃ g ∈ K, g 0 = 0 ∧ g p = p') :
    ∃ G ≤ webGroup (A : Set (ZMod n)), (∀ g ∈ G, g.1 ∈ K) ∧ (∀ g ∈ K, ∃ w ∈ G, w.1 = g) ∧
      (∀ g ∈ G, ∀ x y, ZMod.castHom hM (ZMod M) x = ZMod.castHom hM (ZMod M) y ↔
        ZMod.castHom hM (ZMod M) (g.1 x) = ZMod.castHom hM (ZMod M) (g.1 y)) ∧
      ∀ p p', ZMod.castHom hM (ZMod M) p = 0 → ZMod.castHom hM (ZMod M) p' = 0 → p ≠ 0 →
        p' ≠ 0 → ∃ g ∈ G, g.1 0 = 0 ∧ g.1 p = p' := by
  have hGK : ∀ g ∈ K, ∃ w ∈ webGroup (A : Set (ZMod n)) ⊓ K.comap (MonoidHom.fst _ _),
      w.1 = g := fun g hg => by
    obtain ⟨w, hw, rfl⟩ := hK hg
    exact ⟨w, ⟨hw, hg⟩, rfl⟩
  refine ⟨_, inf_le_left, fun g hg => hg.2, hGK, fun g hg x y => ?_, fun p p' h1 h3 h4 h5 => ?_⟩
  · rw [← sameCycle_addRight_pow_iff hM, ← sameCycle_addRight_pow_iff hM]; exact hH hg.2 x y
  · obtain ⟨g, hg, h6⟩ := h2 p p' (by rw [sameCycle_addRight_pow_iff hM, h1, map_zero])
      (by rw [sameCycle_addRight_pow_iff hM, h3, map_zero]) h4 h5
    obtain ⟨w, hw, rfl⟩ := hGK g hg
    exact ⟨w, hw, h6⟩

/-! ### The three cases -/

/-- **Classes modulo a prime `M`, of `q + 1` notes, `q > M` a prime, with a 2-transitive group.**
The two chords are affine images of each other, or the group keeps the classes modulo `q + 1`. -/
theorem affineEquiv_or_le_orbKeep {q : ℕ} (hn : n = M * (q + 1)) (hM : M.Prime) (hq : q.Prime)
    (hMq : M < q) {A B : Finset (ZMod n)} {a b : Equiv.Perm (ZMod n)}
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
  have hcard : #(cls0 π) = q + 1 := card_class hn 0
  obtain ⟨G, hGA, -, hGK, hG, h2'⟩ := exists_partGroup hMn hK hH h2
  have hp := piece_cases hq hMq hcard hGA hG h2'
  by_cases h0 : ∃ v, Marked π A v
  · obtain ⟨v, hv⟩ := h0
    by_cases h1 : ∀ w, Marked π A w → w = v
    · exact .inl (affineEquiv_of_marked hM (unitOnClasses_of_prime hM) hMn hab
        (castHom_eq_iff_of_mem_orbKeep hMn (hH hc)) hp hv h1)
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
