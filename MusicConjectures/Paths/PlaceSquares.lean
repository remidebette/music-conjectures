module

public import MusicConjectures.Paths.AbsorbSquares

/-!
# Room for squares in long tours

The step `s` has order `k`. Three bundles go along the classes modulo `s`; the bundle `r` has `g r`
tours, numbered by `L r`. A class has `k` places, and `k / g r` of them, at least, on each tour of
the bundle `r`. Squares of the bundles are placed one after the other.

* `exists_free_place`: a class has a place off a given set and on an unused tour, if the set is
  small.
* `Placed`: squares at different tours of their bundles, that share no edge and avoid some places.
* **`Placed.exists_insert`**: one more square of the bundle `r`, from the class `q` to the next one.
  Each square of the other bundles takes at most one place away.

This is our own.
-/

@[expose] public section

namespace LiftedTours

open Strands

variable {A : Type*} [AddCommGroup A] {s : A}

/-- **A free place in a class**, on a tour that is not in `U`. -/
theorem exists_free_place [DecidableEq A] {ν : Equiv.Perm A} {g : ℕ} [NeZero g] {L : A → ZMod g}
    (H : Bundle s ν g L) (U : Finset (ZMod g)) (Y : Finset A) (x₀ : A)
    (room : Y.card < addOrderOf s / g * (g - U.card)) :
    ∃ x, cls s x = cls s x₀ ∧ L x ∉ U ∧ x ∉ Y := by
  classical
  let f : ZMod g × ℕ → A := fun i => x₀ + ((i.1 - L x₀).val + i.2 * g) • s
  let I := Uᶜ ×ˢ Finset.range (addOrderOf s / g)
  have lt : ∀ i ∈ I, (i.1 - L x₀).val + i.2 * g < addOrderOf s := fun i hi => by
    have h1 := Finset.mem_range.1 (Finset.mem_product.1 hi).2
    have h2 := ZMod.val_lt (i.1 - L x₀)
    have h3 := Nat.div_mul_le_self (addOrderOf s) g
    have h4 := Nat.mul_le_mul_right g h1
    rw [Nat.succ_mul] at h4
    omega
  have lab : ∀ i, L (f i) = i.1 := fun i => by simp only [f, H.add_nsmul]; simp
  have inj : Set.InjOn f I := fun i hi j hj h => by
    have h1 : i.1 = j.1 := by rw [← lab i, ← lab j, h]
    have h2 := nsmul_injOn_Iio_addOrderOf (Set.mem_Iio.2 (lt i hi)) (Set.mem_Iio.2 (lt j hj))
      (add_left_cancel h)
    rw [h1] at h2
    exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_neZero g) (Nat.add_left_cancel h2))
  have card : I.card = addOrderOf s / g * (g - U.card) := by
    rw [Finset.card_product, Finset.card_compl, ZMod.card, Finset.card_range, mul_comm]
  obtain ⟨x, hx, hY⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show Y.card < (I.image f).card by rwa [Finset.card_image_of_injOn inj, card])
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
  refine ⟨f i, (cls_eq.2 ⟨((i.1 - L x₀).val + i.2 * g : ℕ), ?_⟩).symm, ?_, hY⟩
  · rw [natCast_zsmul]
  · rw [lab]; exact Finset.mem_compl.1 (Finset.mem_product.1 hi).1

variable {g : Fin 3 → ℕ}

/-- The squares of the bundle `r` start at `C r`. They are at different tours of the bundle, not at
those in `U r`, and in different classes; no two share an edge; none starts or ends in `D`. -/
structure Placed (s : A) (ν : Fin 3 → Equiv.Perm A) (L : ∀ r, A → ZMod (g r))
    (U : ∀ r, Finset (ZMod (g r))) (D : Finset A) (C : Fin 3 → Finset A) : Prop where
  inj : ∀ r, Set.InjOn (L r) (C r)
  lab : ∀ r, ∀ x ∈ C r, L r x ∉ U r
  ns : NoShared ν C
  base : ∀ r, Set.InjOn (cls s) (C r)
  off : ∀ r, ∀ x ∈ C r, x ∉ D ∧ ν r x ∉ D

theorem Placed.free {ν : Fin 3 → Equiv.Perm A} {L : ∀ r, A → ZMod (g r)}
    {U : ∀ r, Finset (ZMod (g r))} {D : Finset A} {C : Fin 3 → Finset A}
    (P : Placed s ν L U D C) (s0 : s ≠ 0) (r : Fin 3) : Free s (C r) := fun x hx h =>
  s0 (by simpa using P.base r h hx (by simp))

/-- One more square of the bundle `r`. -/
def add [DecidableEq A] (C : Fin 3 → Finset A) (r : Fin 3) (x : A) : Fin 3 → Finset A :=
  Function.update C r (insert x (C r))

omit [AddCommGroup A] in
theorem mem_add [DecidableEq A] {C : Fin 3 → Finset A} {r r' : Fin 3} {x y : A} :
    y ∈ add C r x r' ↔ y ∈ C r' ∨ r' = r ∧ y = x := by
  by_cases h : r' = r
  · subst h; simp [add, or_comm]
  · simp [add, h]

variable [DecidableEq A] {ν : Fin 3 → Equiv.Perm A}
  {μ : Fin 3 → Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)} [∀ r, NeZero (g r)]
  {L : ∀ r, A → ZMod (g r)} {U : ∀ r, Finset (ZMod (g r))} {D : Finset A} {C : Fin 3 → Finset A}

/-- **Room for one more square** of the bundle `r`, from the class `q` to the next one. No square
of this bundle starts in `q`, and no square joins `q` and the next class. -/
theorem Placed.exists_insert (P : Placed s ν L U D C)
    (H : ∀ r, Bundle s (ν r) (g r) (L r)) (hμ : ∀ r a, cls s (ν r a) = μ r (cls s a))
    (nofix : ∀ r q, μ r q ≠ q) (r : Fin 3) (q : A ⧸ AddSubgroup.zmultiples s)
    (h1 : ∀ x ∈ C r, cls s x ≠ q)
    (h2 : ∀ r', ∀ b ∈ C r', ¬ (cls s b = q ∧ cls s (ν r' b) = μ r q) ∧
      ¬ (cls s b = μ r q ∧ cls s (ν r' b) = q))
    {w : ℕ} {W : Finset A} (hW : W.card ≤ w)
    (near : ∀ x, cls s x = q → (∀ y ∈ C r, L r y ≠ L r x) → L r x ∉ U r →
      x ∈ D ∨ ν r x ∈ D → x ∈ W)
    (room : w + ∑ r' ∈ Finset.univ.erase r, (C r').card <
      addOrderOf s / g r * (g r - ((C r).card + (U r).card))) :
    ∃ x, cls s x = q ∧ x ∉ C r ∧ Placed s ν L U D (add C r x) := by
  classical
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective q
  -- the place that the square at `b` takes
  let φ : Fin 3 → A → A := fun r' b => if cls s b = cls s x₀ then b else
    if cls s (ν r' b) = cls s x₀ then ν r' b else
    if cls s b = μ r (cls s x₀) then (ν r).symm b else (ν r).symm (ν r' b)
  let Y := W ∪ (Finset.univ.erase r).biUnion fun r' => (C r').image (φ r')
  have cY : Y.card ≤ w + ∑ r' ∈ Finset.univ.erase r, (C r').card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hW (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun r' _ => Finset.card_image_le)))
  obtain ⟨x, hx, hl, hY⟩ := exists_free_place (H r) ((C r).image (L r) ∪ U r) Y x₀
    ((cY.trans_lt room).trans_le (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)) _)))
  simp only [Finset.mem_union, not_or, Finset.mem_image, not_exists, not_and, Y,
    Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true] at hl hY
  have hν : cls s (ν r x) = μ r (cls s x₀) := by rw [hμ, hx]
  have h0 := nofix r (cls s x₀)
  -- the squares of the other bundles
  have other : ∀ r', r' ≠ r → ∀ b ∈ C r', x ≠ b ∧ x ≠ ν r' b ∧ ν r x ≠ b ∧ ν r x ≠ ν r' b := by
    intro r' hr b hb
    have n := hY.2 r' hr b hb
    have n2 := h2 r' b hb
    have n3 := nofix r' (cls s b)
    rw [← hμ] at n3
    refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
    · rintro rfl; exact n (by simp only [φ, hx, ite_true])
    · rintro rfl
      exact n (by simp only [φ, hx, ite_true]; rw [ite_eq_right fun h => n3 (hx.trans h.symm)])
    · have e1 : cls s b = μ r (cls s x₀) := by rw [← h, hν]
      refine n ?_
      simp only [φ]
      rw [ite_eq_right fun h => h0 (e1.symm.trans h), ite_eq_right fun h => n2.2 ⟨e1, h⟩,
        ite_eq_left e1, ← h, Equiv.symm_apply_apply]
    · have e1 : cls s (ν r' b) = μ r (cls s x₀) := by rw [← h, hν]
      refine n ?_
      simp only [φ]
      rw [ite_eq_right fun h => n2.1 ⟨h, e1⟩, ite_eq_right fun h => h0 (e1.symm.trans h),
        ite_eq_right fun h => n3 (e1.trans h.symm), ← h, Equiv.symm_apply_apply]
  -- the squares of the same bundle
  have same : ∀ b ∈ C r, x ≠ b ∧ x ≠ ν r b ∧ ν r x ≠ b ∧ ν r x ≠ ν r b := fun b hb => by
    have n := hl.1 b hb
    refine ⟨?_, ?_, ?_, fun h => ?_⟩
    · rintro rfl; exact n rfl
    · rintro rfl; exact n ((H r).next b).symm
    · rintro rfl; exact n ((H r).next x)
    · exact n (by rw [(ν r).injective h])
  have any : ∀ r', ∀ b ∈ C r', x ≠ ν r' b ∧ ν r x ≠ b ∧ (x = b → r' = r) ∧
      (ν r x = ν r' b → r' = r) := fun r' b hb => by
    by_cases hr : r' = r
    · subst hr
      have := same b hb
      exact ⟨this.2.1, this.2.2.1, fun _ => rfl, fun _ => rfl⟩
    · have := other r' hr b hb
      exact ⟨this.2.1, this.2.2.1, fun h => (this.1 h).elim, fun h => (this.2.2.2 h).elim⟩
  have nx : x ≠ ν r x := fun h => h0 (by rw [← hν, ← h]; exact hx)
  refine ⟨x, hx, fun h => hl.1 x h rfl, fun r' => ?_, fun r' y hy => ?_, fun r₁ r₂ y hy z hz => ?_,
    fun r' => ?_, fun r' y hy => ?_⟩
  · intro y hy z hz h
    rcases mem_add.1 hy with h3 | ⟨-, rfl⟩ <;> rcases mem_add.1 hz with h4 | ⟨e, rfl⟩
    · exact P.inj r' h3 h4 h
    · subst e; exact (hl.1 y h3 h).elim
    · rcases mem_add.1 hy with h5 | ⟨rfl, -⟩
      exacts [P.inj r' h5 h4 h, (hl.1 z h4 h.symm).elim]
    · rfl
  · rcases mem_add.1 hy with h3 | ⟨rfl, rfl⟩
    exacts [P.lab r' y h3, hl.2]
  · rcases mem_add.1 hy with h3 | ⟨e, rfl⟩ <;> rcases mem_add.1 hz with h4 | ⟨e', rfl⟩
    · exact P.ns _ _ _ h3 _ h4
    · subst e'
      have := any r₁ y h3
      exact ⟨fun h => this.2.2.1 h.symm, this.2.1.symm, fun h => this.2.2.2 h.symm⟩
    · subst e
      have := any r₂ z h4
      exact ⟨fun h => (this.2.2.1 h).symm, this.1, fun h => (this.2.2.2 h).symm⟩
    · subst e e'; exact ⟨fun _ => rfl, nx, fun _ => rfl⟩
  · intro y hy z hz h
    rcases mem_add.1 hy with h3 | ⟨e, rfl⟩ <;> rcases mem_add.1 hz with h4 | ⟨e', rfl⟩
    · exact P.base r' h3 h4 h
    · subst e'; exact (h1 y h3 (h.trans hx)).elim
    · subst e; exact (h1 z h4 (h.symm.trans hx)).elim
    · rfl
  · rcases mem_add.1 hy with h3 | ⟨rfl, rfl⟩
    · exact P.off r' y h3
    · exact ⟨fun h => hY.1 (near y hx hl.1 hl.2 (Or.inl h)),
        fun h => hY.1 (near y hx hl.1 hl.2 (Or.inr h))⟩

end LiftedTours
