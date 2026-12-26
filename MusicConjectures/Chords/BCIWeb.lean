module

public import MusicConjectures.Chords.BCINoteClocks
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The web of a chord: its symmetries, and the reduction to chords without period

The *web* of a chord `A` on `ZMod n` is the graph that joins the note `y` to the block `z` when
`z - y ∈ A`. Here `A` is a subset of any additive commutative group.

* `WebIso A B a b`: the maps `a` (on the notes) and `b` (on the blocks) carry the web of `A` onto
  that of `B`. `webGroup A` is the group of the symmetries of the web of `A`.
* `chordPer A`: the group of the periods of `A`.
* `isBCI_of_aperiodic`: `ZMod n` is a BCI note clock when, on each divisor of `n`, two chords
  without period with isomorphic webs are affine images of each other.
-/

@[expose] public section

namespace OrbitCover

open Finset
open scoped Pointwise

/-! ### The group of a web -/

section Web

variable {G : Type*} [AddCommGroup G] {A B : Set G}

/-- The maps `a` on the notes and `b` on the blocks carry the web of `A` onto the web of `B`. -/
def WebIso (A B : Set G) (a b : G → G) : Prop := ∀ y z, z - y ∈ A ↔ b z - a y ∈ B

/-- The group of all the symmetries (notes, blocks) of the web of `A`. -/
def webGroup (A : Set G) : Subgroup (Equiv.Perm G × Equiv.Perm G) where
  carrier := {g | WebIso A A g.1 g.2}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun ha hb y z => (hb y z).trans (ha _ _)
  inv_mem' := fun {a} ha y z => by
    have := ha (a.1⁻¹ y) (a.2⁻¹ z)
    simpa using this.symm

theorem addRight_mem_webGroup (A : Set G) (t : G) :
    (Equiv.addRight t, Equiv.addRight t) ∈ webGroup A := fun y z => by simp

/-- An isomorphism of webs after a symmetry. -/
theorem WebIso.mul_inv {a b : Equiv.Perm G} (h : WebIso A B a b)
    {w : Equiv.Perm G × Equiv.Perm G} (hw : w ∈ webGroup A) :
    WebIso A B ⇑(a * w.1⁻¹) ⇑(b * w.2⁻¹) := fun y z =>
  (inv_mem hw y z).trans (h _ _)

/-- An isomorphism of webs brings the translations back to symmetries. -/
theorem WebIso.conj_mem {a b : Equiv.Perm G} (h : WebIso A B a b) (t : G) :
    (a⁻¹ * Equiv.addRight t * a, b⁻¹ * Equiv.addRight t * b) ∈ webGroup A := fun y z => by
  rw [h y z, h]
  simp

/-- The web seen from the blocks. -/
theorem WebIso.neg {a b : G → G} (h : WebIso A B a b) : WebIso (-A) (-B) b a := fun y z => by
  rw [Set.mem_neg, Set.mem_neg, neg_sub, neg_sub]
  exact h z y

/-- The **periods** of a chord. -/
def chordPer (A : Set G) : AddSubgroup G where
  carrier := {v | ∀ x, x ∈ A ↔ x + v ∈ A}
  zero_mem' := fun x => by simp
  add_mem' := fun {v w} hv hw x => by rw [hv x, hw (x + v), add_assoc]
  neg_mem' := fun {v} hv x => by simpa using (hv (x + -v)).symm

theorem chordPer_neg (A : Set G) : chordPer (-A) = chordPer A := by
  ext v
  rw [← neg_mem_iff]
  refine (Equiv.neg G).forall_congr fun x => ?_
  simp [add_comm]

end Web

/-! ### Chords without period -/

/-- The renaming `e` of the notes carries the blocks of `A` onto those of `B`. -/
def BlockRel {G : Type*} [AddCommGroup G] (A B : Set G) (e : Equiv.Perm G) : Prop :=
  (∀ x, ∃ y, ∀ w, x - w ∈ A ↔ y - e w ∈ B) ∧ ∀ y, ∃ x, ∀ w, x - w ∈ A ↔ y - e w ∈ B

section Per

variable {G : Type*} [AddCommGroup G] {A B : Set G} {e : Equiv.Perm G}

theorem mem_chordPer_iff_sub {w w' : G} :
    w - w' ∈ chordPer A ↔ ∀ x, x - w ∈ A ↔ x - w' ∈ A := by
  constructor
  · intro h x
    have := h (x - w)
    rwa [sub_add_sub_cancel] at this
  · intro h x
    have := h (x + w)
    rwa [add_sub_cancel_right, add_sub_assoc] at this

/-- Two notes that lie in the same blocks go to two notes that lie in the same blocks. -/
theorem BlockRel.chordPer_iff (h : BlockRel A B e) (w w' : G) :
    w - w' ∈ chordPer A ↔ e w - e w' ∈ chordPer B := by
  rw [mem_chordPer_iff_sub, mem_chordPer_iff_sub]
  constructor
  · intro hA y
    obtain ⟨x, hx⟩ := h.2 y
    rw [← hx, ← hx, hA]
  · intro hB x
    obtain ⟨y, hy⟩ := h.1 x
    rw [hy, hy, hB]

theorem BlockRel.card_chordPer (h : BlockRel A B e) :
    Nat.card (chordPer A) = Nat.card (chordPer B) :=
  Nat.card_congr ((e.trans (Equiv.subRight (e 0))).subtypeEquiv fun v => by
    simpa using h.chordPer_iff v 0)

/-- Without periods, a renaming of the notes gives a renaming of the blocks. -/
theorem BlockRel.exists_blocks [Finite G] (h : BlockRel A B e) (hB : chordPer B = ⊥) :
    ∃ f : Equiv.Perm G, WebIso A B e f := by
  choose f hf using h.1
  have hs : Function.Surjective f := fun y => by
    obtain ⟨x, hx⟩ := h.2 y
    refine ⟨x, sub_eq_zero.1 ?_⟩
    rw [← AddSubgroup.mem_bot, ← hB]
    intro b
    obtain ⟨w, hw⟩ := e.surjective (y - b)
    have h1 := (hx w).symm.trans (hf x w)
    rw [hw, sub_sub_cancel] at h1
    rwa [show b + (f x - y) = f x - (y - b) by abel]
  exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.1 hs), fun y z => hf z y⟩

end Per

/-! ### Two chords of at most one note -/

theorem mem_image_sub_iff {n : ℕ} {A : Finset (ZMod n)} {x y : ZMod n} :
    y ∈ A.image (x - ·) ↔ x - y ∈ A := by
  rw [mem_image]
  exact ⟨by rintro ⟨a, ha, rfl⟩; rwa [sub_sub_cancel], fun h => ⟨x - y, h, sub_sub_cancel x y⟩⟩

/-- Two chords of the same size, of at most one note, are affine images of each other. -/
theorem affineEquiv_of_card_le_one {n : ℕ} {A B : Finset (ZMod n)} (hAB : A.card = B.card)
    (h1 : A.card ≤ 1) : AffineEquiv A B := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h0
  · have hB0 : B.card = 0 := hAB ▸ h0
    rw [card_eq_zero.mp h0, card_eq_zero.mp hB0]
    exact AffineEquiv.refl _
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h0
    have hB1 : B.card = 1 := hAB ▸ h0
    obtain ⟨b, rfl⟩ := card_eq_one.mp hB1
    exact ⟨1, 1, b - a, mul_one 1, by simp⟩

/-! ### Reduction to chords without period -/

/-- **Reduction to chords without period.** If on each divisor of `n` the chords without period
are determined by their webs up to affine maps, `ZMod n` is a BCI note clock. -/
theorem isBCI_of_aperiodic {n : ℕ} [NeZero n]
    (h : ∀ (d : ℕ) [NeZero d], d ∣ n → ∀ (A B : Finset (ZMod d)) (e : Equiv.Perm (ZMod d)),
      chordPer (A : Set (ZMod d)) = ⊥ → chordPer (B : Set (ZMod d)) = ⊥ →
      BlockRel (A : Set (ZMod d)) B e → AffineEquiv A B) : IsBCI n := by
  intro A B hAB hN
  obtain ⟨e, he1, he2⟩ := (nerveIso_iff_blocks hAB).1 hN
  have hrel : ∀ x y, (A.image (x - ·)).map e.toEmbedding = B.image (y - ·) →
      ∀ w, x - w ∈ (A : Set (ZMod n)) ↔ y - e w ∈ (B : Set (ZMod n)) := by
    intro x y hxy w
    have h1 : e w ∈ (A.image (x - ·)).map e.toEmbedding ↔ e w ∈ B.image (y - ·) := by rw [hxy]
    rwa [mem_image_sub_iff, mem_map_equiv, Equiv.symm_apply_apply, mem_image_sub_iff] at h1
  have hR : BlockRel (A : Set (ZMod n)) B e :=
    ⟨fun x => (he1 x).imp fun y => hrel x y, fun y => (he2 y).imp fun x => hrel x y⟩
  -- the common group of periods is the kernel of the reduction to a divisor
  have hper : chordPer (A : Set (ZMod n)) = chordPer (B : Set (ZMod n)) :=
    IsAddCyclic.addSubgroup_eq_iff_card_eq.2 hR.card_chordPer
  obtain ⟨d, hd⟩ : Nat.card (chordPer (A : Set (ZMod n))) ∣ n := by
    simpa using AddSubgroup.card_addSubgroup_dvd_card (chordPer (A : Set (ZMod n)))
  have hdn : d ∣ n := ⟨_, hd.trans (mul_comm _ _)⟩
  have : NeZero d := ⟨fun h0 => NeZero.ne n (by rw [hd, h0, mul_zero])⟩
  let π : ZMod n →+* ZMod d := ZMod.castHom hdn (ZMod d)
  have hπ : Function.Surjective π := ZMod.castHom_surjective hdn
  have hker : π.toAddMonoidHom.ker = chordPer (A : Set (ZMod n)) := by
    apply IsAddCyclic.addSubgroup_eq_iff_card_eq.2
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.toAddMonoidHom.ker
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π.toAddMonoidHom hπ).toEquiv,
      Nat.card_zmod, Nat.card_zmod] at h1
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne d))
      (h1.symm.trans (hd.trans (mul_comm _ _)))
  have hA0 : ∀ v, π v = 0 ↔ v ∈ chordPer (A : Set (ZMod n)) := fun v => by rw [← hker]; rfl
  have hB0 : ∀ v, π v = 0 ↔ v ∈ chordPer (B : Set (ZMod n)) := fun v => by rw [hA0, hper]
  have hmem : ∀ D : Finset (ZMod n), (∀ v, π v = 0 ↔ v ∈ chordPer (D : Set (ZMod n))) →
      ∀ x, π x ∈ D.image π ↔ x ∈ D := by
    intro D hD x
    refine ⟨fun hx => ?_, fun hx => mem_image_of_mem _ hx⟩
    obtain ⟨y, hy, hyx⟩ := mem_image.1 hx
    have h1 := (hD (x - y)).1 (by rw [map_sub, hyx, sub_self]) y
    rw [add_sub_cancel] at h1
    exact h1.1 hy
  have hbot : ∀ D : Finset (ZMod n), (∀ v, π v = 0 ↔ v ∈ chordPer (D : Set (ZMod n))) →
      chordPer ((D.image π : Finset (ZMod d)) : Set (ZMod d)) = ⊥ := by
    intro D hD
    rw [eq_bot_iff]
    intro v hv
    obtain ⟨v, rfl⟩ := hπ v
    refine AddSubgroup.mem_bot.2 ((hD v).2 fun x => ?_)
    have h1 := hv (π x)
    rw [← map_add, mem_coe, mem_coe, hmem D hD, hmem D hD] at h1
    exact h1
  -- the renaming goes down to the divisor
  have hwd : ∀ x y, π x = π y ↔ π (e x) = π (e y) := by
    intro x y
    rw [← sub_eq_zero, ← map_sub, hA0, hR.chordPer_iff, ← hB0, map_sub, sub_eq_zero]
  let s := Function.surjInv hπ
  have hs : ∀ x, π (s x) = x := Function.surjInv_eq hπ
  let e' : Equiv.Perm (ZMod d) := Equiv.ofBijective (fun x => π (e (s x)))
    (Finite.injective_iff_bijective.1 fun x y hxy => by rw [← hs x, ← hs y]; exact (hwd _ _).2 hxy)
  have he' : ∀ x, e' (π x) = π (e x) := fun x => (hwd _ _).1 (hs _)
  have hR' : BlockRel ((A.image π : Finset (ZMod d)) : Set (ZMod d))
      ((B.image π : Finset (ZMod d)) : Set (ZMod d)) e' := by
    have key : ∀ x y, (∀ w, x - w ∈ (A : Set (ZMod n)) ↔ y - e w ∈ (B : Set (ZMod n))) →
        ∀ w, π x - w ∈ ((A.image π : Finset (ZMod d)) : Set (ZMod d)) ↔
          π y - e' w ∈ ((B.image π : Finset (ZMod d)) : Set (ZMod d)) := by
      intro x y hxy w
      obtain ⟨w, rfl⟩ := hπ w
      rw [he', ← map_sub, ← map_sub, mem_coe, mem_coe, hmem A hA0, hmem B hB0]
      exact hxy w
    constructor
    · intro x
      obtain ⟨x, rfl⟩ := hπ x
      obtain ⟨y, hy⟩ := hR.1 x
      exact ⟨π y, key x y hy⟩
    · intro y
      obtain ⟨y, rfl⟩ := hπ y
      obtain ⟨x, hx⟩ := hR.2 y
      exact ⟨π x, key x y hx⟩
  obtain ⟨u, v, b, huv, himg⟩ := h d hdn _ _ e' (hbot A hA0) (hbot B hB0) hR'
  -- lift the affine map
  obtain ⟨U, hU⟩ := ZMod.unitsMap_surjective hdn (Units.mk u v huv (by rw [mul_comm, huv]))
  have hUu : π (U : ZMod n) = u := congrArg Units.val hU
  obtain ⟨b, rfl⟩ := hπ b
  refine ⟨U, (U⁻¹ : (ZMod n)ˣ), b, Units.mul_inv U, ?_⟩
  have hsub : A.image (fun x => (U : ZMod n) * x + b) ⊆ B := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    rw [← hmem B hB0, map_add, map_mul, hUu, ← himg]
    exact mem_image_of_mem (fun x => u * x + π b) (mem_image_of_mem _ hx)
  refine eq_of_subset_of_card_le hsub ?_
  rw [card_image_of_injective _ fun x y hxy => U.isUnit.mul_left_cancel (add_right_cancel hxy), hAB]

/-- A renaming of the notes that carries blocks onto blocks is an isomorphism of nerves. -/
theorem BlockRel.nerveIso {d : ℕ} [NeZero d] {A B : Finset (ZMod d)} {e : Equiv.Perm (ZMod d)}
    (h : BlockRel (A : Set (ZMod d)) B e) : A.card = B.card ∧ NerveIso A B := by
  have key : ∀ x y, (∀ w, x - w ∈ (A : Set (ZMod d)) ↔ y - e w ∈ (B : Set (ZMod d))) →
      (A.image (x - ·)).map e.toEmbedding = B.image (y - ·) := by
    intro x y hxy
    ext w
    rw [mem_map_equiv, mem_image_sub_iff, mem_image_sub_iff]
    simpa using hxy (e.symm w)
  have hcard : A.card = B.card := by
    obtain ⟨y, hy⟩ := h.1 0
    have := congrArg card (key 0 y hy)
    rwa [card_map, card_image_of_injective _ sub_right_injective,
      card_image_of_injective _ sub_right_injective] at this
  exact ⟨hcard, (nerveIso_iff_blocks hcard).2
    ⟨e, fun x => (h.1 x).imp fun y => key x y, fun y => (h.2 y).imp fun x => key x y⟩⟩

end OrbitCover
