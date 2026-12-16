module

public import MusicConjectures.Chords.TetradClasses

/-!
# Chords that live on a smaller note clock

Let `n = k * m`. Multiplying the degrees by `k` places the note clock of `m` degrees inside the one
of `n` degrees (`spread`): the chord `{0, 1, 2, 3}` on 5 degrees becomes `{0, 5, 10, 15}` on 25.
**If the nerve of its cover determines a chord of four notes `A` on `m` degrees, with 0 and 1 in
`A`, the nerve determines its image on `n` degrees** (`settled_spread`).

A nerve isomorphism sends the degrees that can be reached from 0 to the degrees that can be reached
from one degree. There are `m` of them on both sides, so they are the multiples of `k`, and the
isomorphism restricts to the smaller note clock. A unit of `m` degrees is the remainder of a unit of
`n` degrees.
-/

@[expose] public section

open Finset

namespace OrbitCover

section Spread

variable {n k m : ℕ}

/-- The note clock of `m` degrees inside the note clock of `n = k * m` degrees. -/
def spread (n k : ℕ) {m : ℕ} (j : ZMod m) : ZMod n := k * (j.val : ZMod n)

theorem mul_eq_zero_of (hn : n = k * m) : (k : ZMod n) * m = 0 := by
  have : ((k * m : ℕ) : ZMod n) = 0 := by rw [← hn]; exact ZMod.natCast_self n
  exact_mod_cast this

theorem spread_natCast (hn : n = k * m) (a : ℕ) : spread n k (a : ZMod m) = k * (a : ZMod n) := by
  rw [spread, ZMod.val_natCast]
  have h : ((m * (a / m) + a % m : ℕ) : ZMod n) = a := by rw [Nat.div_add_mod]
  push_cast at h
  linear_combination (k : ZMod n) * h - ((a / m : ℕ) : ZMod n) * mul_eq_zero_of hn

variable [NeZero m]

theorem spread_add (hn : n = k * m) (i j : ZMod m) :
    spread n k (i + j) = spread n k i + spread n k j := by
  have : i + j = ((i.val + j.val : ℕ) : ZMod m) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [this, spread_natCast hn, spread, spread]; push_cast; ring

theorem spread_sub (hn : n = k * m) (i j : ZMod m) :
    spread n k (i - j) = spread n k i - spread n k j := by
  have := spread_add hn (i - j) j
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

theorem spread_mul (hn : n = k * m) [NeZero n] (U : ZMod n) (j : ZMod m) :
    U * spread n k j = spread n k ((U.val : ZMod m) * j) := by
  have : (U.val : ZMod m) * j = ((U.val * j.val : ℕ) : ZMod m) := by
    push_cast; rw [ZMod.natCast_zmod_val j]
  rw [this, spread_natCast hn, spread]; push_cast; rw [ZMod.natCast_zmod_val]; ring

theorem spread_injective (hn : n = k * m) [NeZero n] :
    Function.Injective (spread n k : ZMod m → ZMod n) := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => NeZero.ne n (by rw [hn, h, zero_mul])
  intro i j hij
  have lt : ∀ i : ZMod m, k * i.val < n := fun i => by
    have := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt i) hk
    omega
  have h : ((k * i.val : ℕ) : ZMod n) = ((k * j.val : ℕ) : ZMod n) := by
    push_cast; exact hij
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt i), Nat.mod_eq_of_lt (lt j)] at h
  exact ZMod.val_injective m (Nat.eq_of_mul_eq_mul_left hk h)

omit [NeZero m] in
theorem mul_spread (hn : n = k * m) (j : ZMod m) : (m : ZMod n) * spread n k j = 0 := by
  rw [spread]; linear_combination ((j.val : ℕ) : ZMod n) * mul_eq_zero_of hn

theorem exists_spread (hn : n = k * m) [NeZero n] {x : ZMod n} (hx : (m : ZMod n) * x = 0) :
    ∃ j : ZMod m, spread n k j = x := by
  have h₁ : ((m * x.val : ℕ) : ZMod n) = 0 := by
    push_cast; rw [ZMod.natCast_zmod_val]; exact hx
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h₁
  have hx' : x.val = k * q := by
    refine Nat.eq_of_mul_eq_mul_left (NeZero.pos m) ?_
    rw [hq, hn]; ring
  refine ⟨(q : ZMod m), ?_⟩
  rw [spread_natCast hn, ← ZMod.natCast_zmod_val x, hx']; push_cast; ring

end Spread

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- If `Y` sends the intervals of a set `S` into a subgroup `H`, it sends there the intervals that
`S` generates. -/
theorem sub_mem_of_mem_closure {S : Set (ZMod n)} {H : AddSubgroup (ZMod n)} {Y : ZMod n → ZMod n}
    (h : ∀ a ∈ S, ∀ x, Y (x + a) - Y x ∈ H) :
    ∀ d ∈ AddSubgroup.closure S, ∀ x, Y (x + d) - Y x ∈ H := by
  intro d hd
  induction hd using AddSubgroup.closure_induction with
  | mem a ha => exact h a ha
  | zero => intro x; rw [add_zero, sub_self]; exact H.zero_mem
  | add d d' _ _ ih ih' =>
    intro x
    have := H.add_mem (ih' (x + d)) (ih x)
    rwa [sub_add_sub_cancel, add_assoc] at this
  | neg d _ ih =>
    intro x
    have := H.neg_mem (ih (x + -d))
    rwa [neg_add_cancel_right, neg_sub] at this

/-- Then `S` generates no more intervals than there are in `H`. -/
theorem card_closure_le {S : Set (ZMod n)} {H : AddSubgroup (ZMod n)} {Y : ZMod n → ZMod n}
    (hinj : Function.Injective Y) (h : ∀ a ∈ S, ∀ x, Y (x + a) - Y x ∈ H) :
    Nat.card (AddSubgroup.closure S) ≤ Nat.card H :=
  Nat.card_le_card_of_injective
    (fun d => ⟨Y (0 + d.1) - Y 0, sub_mem_of_mem_closure h d.1 d.2 0⟩) fun _ _ hdd =>
      Subtype.ext (add_left_cancel (hinj (sub_left_injective (congrArg Subtype.val hdd))))

omit [NeZero n] in
/-- A nerve isomorphism sends the degrees reached from `0` by the notes of `A` to degrees reached
from the image of `0` by the notes of `B`. -/
theorem sub_mem_closure_of_nerveIso {A B : Finset (ZMod n)} (hAB : A.card = B.card)
    (h0A : (0 : ZMod n) ∈ A) (e : Equiv.Perm (ZMod n))
    (he : ∀ s : Finset (ZMod n), IsFace A s ↔ IsFace B (s.map e.toEmbedding)) :
    ∀ d ∈ AddSubgroup.closure (A : Set (ZMod n)), ∀ x,
      e (x + d) - e x ∈ AddSubgroup.closure (B : Set (ZMod n)) := by
  choose Y hY using blocks_of_nerveIso hAB e he
  refine sub_mem_of_mem_closure fun a ha x => ?_
  have h₁ := AddSubgroup.subset_closure (mem_coe.mpr (rename_mem hY (x + a) h0A))
  have h₂ := AddSubgroup.subset_closure (mem_coe.mpr (rename_mem hY (x + a) (mem_coe.mp ha)))
  have := AddSubgroup.sub_mem _ h₂ h₁
  rwa [sub_zero, add_sub_cancel_right, sub_sub_sub_cancel_left] at this

/-- As many degrees are reached on both sides. -/
theorem card_closure_le_of_nerveIso {A B : Finset (ZMod n)} (hAB : A.card = B.card)
    (h0A : (0 : ZMod n) ∈ A) (h : NerveIso A B) :
    Nat.card (AddSubgroup.closure (A : Set (ZMod n))) ≤
      Nat.card (AddSubgroup.closure (B : Set (ZMod n))) := by
  obtain ⟨e, he⟩ := h
  exact card_closure_le e.injective fun a ha =>
    sub_mem_closure_of_nerveIso hAB h0A e he a (AddSubgroup.subset_closure ha)

/-- **If the nerve determines a chord of four notes on `m` degrees, it determines the same chord
placed on `k * m` degrees.** Moves by the notes of the chord have to reach every degree. -/
theorem settled_spread {k m : ℕ} [NeZero m] (hn : n = k * m) {A : Finset (ZMod m)}
    (h0 : (0 : ZMod m) ∈ A) (h1 : (1 : ZMod m) ∈ AddSubgroup.closure (A : Set (ZMod m)))
    (hA : A.card = 4) (hs : Settled A) :
    Settled (A.image (spread n k)) := by
  have sinj := spread_injective (n := n) (k := k) (m := m) hn
  have s0 : spread n k (0 : ZMod m) = 0 := by simp [spread]
  set A' : Finset (ZMod n) := A.image (spread n k) with hA'
  have h0' : (0 : ZMod n) ∈ A' := mem_image.mpr ⟨0, h0, s0⟩
  have hcard : A'.card = 4 := by rw [hA', card_image_of_injective _ sinj, hA]
  -- it is enough to look at the chords that contain `0`
  have main : ∀ B : Finset (ZMod n), (0 : ZMod n) ∈ B → B.card = 4 → NerveIso A' B →
      AffineEquiv A' B := by
    intro B hB0 hB hN
    have hAB : A'.card = B.card := hcard.trans hB.symm
    -- the degrees reached by `A'` are the multiples of `k`
    have push : ∀ j ∈ AddSubgroup.closure (A : Set (ZMod m)),
        spread n k j ∈ AddSubgroup.closure (A' : Set (ZMod n)) := by
      intro j hj
      induction hj using AddSubgroup.closure_induction with
      | mem a ha => exact AddSubgroup.subset_closure (mem_coe.mpr (mem_image_of_mem _ ha))
      | zero => rw [s0]; exact zero_mem _
      | add x y _ _ hx hy => rw [spread_add hn]; exact add_mem hx hy
      | neg x _ hx => rw [← zero_sub, spread_sub hn, s0, zero_sub]; exact neg_mem hx
    have hk := push 1 h1
    have e1 : spread n k (1 : ZMod m) = k := by
      have := spread_natCast hn 1
      rwa [Nat.cast_one, Nat.cast_one, mul_one] at this
    rw [e1] at hk
    have reach : ∀ j : ZMod m, spread n k j ∈ AddSubgroup.closure (A' : Set (ZMod n)) := by
      intro j
      have := AddSubgroup.nsmul_mem _ hk j.val
      rwa [nsmul_eq_mul, mul_comm] at this
    have cardA : Nat.card (AddSubgroup.closure (A' : Set (ZMod n))) ≤ m := by
      have onto : ∀ x ∈ AddSubgroup.closure (A' : Set (ZMod n)),
          ∃ j : ZMod m, spread n k j = x := by
        intro x hx
        refine exists_spread hn ?_
        induction hx using AddSubgroup.closure_induction with
        | mem a ha =>
          obtain ⟨j, -, rfl⟩ := mem_image.mp (mem_coe.mp ha)
          exact mul_spread hn j
        | zero => exact mul_zero _
        | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
        | neg x _ hx => rw [mul_neg, hx, neg_zero]
      have := Nat.card_le_card_of_surjective
        (fun j : ZMod m => (⟨spread n k j, reach j⟩ : AddSubgroup.closure (A' : Set (ZMod n))))
        fun ⟨x, hx⟩ => by
          obtain ⟨j, hj⟩ := onto x hx
          exact ⟨j, Subtype.ext hj⟩
      rwa [Nat.card_zmod] at this
    have cardA' : m ≤ Nat.card (AddSubgroup.closure (A' : Set (ZMod n))) := by
      have := Nat.card_le_card_of_injective
        (fun j : ZMod m => (⟨spread n k j, reach j⟩ : AddSubgroup.closure (A' : Set (ZMod n))))
        fun i j hij => sinj (congrArg Subtype.val hij)
      rwa [Nat.card_zmod] at this
    have cardB : Nat.card (AddSubgroup.closure (B : Set (ZMod n))) = m :=
      le_antisymm ((card_closure_le_of_nerveIso hAB.symm hB0 hN.symm).trans cardA)
        (cardA'.trans (card_closure_le_of_nerveIso hAB h0' hN))
    -- so the degrees reached by `B` are multiples of `k` too
    have ontoB : ∀ x ∈ AddSubgroup.closure (B : Set (ZMod n)), ∃ j : ZMod m, spread n k j = x := by
      intro x hx
      refine exists_spread hn ?_
      have : Nat.card (AddSubgroup.closure (B : Set (ZMod n))) •
          (⟨x, hx⟩ : AddSubgroup.closure (B : Set (ZMod n))) = 0 := card_nsmul_eq_zero'
      rw [cardB] at this
      have := congrArg Subtype.val this
      simpa [nsmul_eq_mul] using this
    obtain ⟨e, he⟩ := hN
    have key := sub_mem_closure_of_nerveIso hAB h0' e he
    have step : ∀ j : ZMod m, ∃ j' : ZMod m, spread n k j' = e (spread n k j) - e 0 := by
      intro j
      have := key _ (reach j) 0
      rw [zero_add] at this
      exact ontoB _ this
    choose f hf using step
    have finj : Function.Injective f := by
      intro i j hij
      have : e (spread n k i) - e 0 = e (spread n k j) - e 0 := by rw [← hf, ← hf, hij]
      exact sinj (e.injective (sub_left_injective this))
    let f' : Equiv.Perm (ZMod m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp finj)
    -- the chord `B` on `m` degrees
    let B₀ : Finset (ZMod m) := univ.filter fun j => spread n k j ∈ B
    have hB₀ : B₀.image (spread n k) = B := by
      ext x
      constructor
      · intro hx
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hj).2
      · intro hx
        obtain ⟨j, rfl⟩ := ontoB x (AddSubgroup.subset_closure (mem_coe.mpr hx))
        exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hx⟩)
    have hB₀c : B₀.card = 4 := by rw [← hB, ← hB₀, card_image_of_injective _ sinj]
    have hN₀ : NerveIso A B₀ := by
      refine ⟨f', fun s => ?_⟩
      rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
      · simp [IsFace]
      -- a set of degrees is a face on `m` degrees when its image is one on `n` degrees
      have face : ∀ (C : Finset (ZMod m)) (s : Finset (ZMod m)), s.Nonempty →
          (IsFace C s ↔ IsFace (C.image (spread n k)) (s.image (spread n k))) := by
        intro C s ⟨i, hi⟩
        rw [isFace_iff_subset, isFace_iff_subset]
        constructor
        · rintro ⟨x, hx⟩
          refine ⟨spread n k x, fun z hz => ?_⟩
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
          obtain ⟨a, ha, hax⟩ := mem_image.mp (hx hj)
          exact mem_image.mpr ⟨_, mem_image_of_mem _ ha, by rw [← spread_sub hn, hax]⟩
        · rintro ⟨x, hx⟩
          obtain ⟨a, ha, hax⟩ := mem_image.mp (hx (mem_image_of_mem _ hi))
          obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
          have hx' : x = spread n k (i + a') := by
            rw [spread_add hn]; linear_combination hax
          refine ⟨i + a', fun j hj => ?_⟩
          obtain ⟨b, hb, hbx⟩ := mem_image.mp (hx (mem_image_of_mem _ hj))
          obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
          refine mem_image.mpr ⟨b', hb', sinj ?_⟩
          rw [spread_sub hn, ← hx']; exact hbx
      rw [face A s ⟨i₀, hi₀⟩, face B₀ _ ⟨f' i₀, mem_map_of_mem _ hi₀⟩, hB₀, he, isFace_iff_subset,
        isFace_iff_subset]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨x - e 0, fun z hz => ?_⟩
        obtain ⟨j', hj', rfl⟩ := mem_image.mp hz
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hj'
        obtain ⟨b, hb, hbx⟩ := mem_image.mp
          (hx (mem_map_of_mem e.toEmbedding (mem_image_of_mem _ hj)))
        refine mem_image.mpr ⟨b, hb, ?_⟩
        have h₁ : x - b = e (spread n k j) := hbx
        have h₂ : spread n k (f' j) = e (spread n k j) - e 0 := hf j
        change x - e 0 - b = spread n k (f' j)
        rw [h₂, ← h₁]; ring
      · rintro ⟨x, hx⟩
        refine ⟨x + e 0, fun z hz => ?_⟩
        obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
        obtain ⟨b, hb, hbx⟩ := mem_image.mp
          (hx (mem_image_of_mem _ (mem_map_of_mem f'.toEmbedding hj)))
        refine mem_image.mpr ⟨b, hb, ?_⟩
        have h₁ : x - b = spread n k (f' j) := hbx
        have h₂ : spread n k (f' j) = e (spread n k j) - e 0 := hf j
        change x + e 0 - b = e (spread n k j)
        linear_combination h₁ + h₂
    -- the affine map on `m` degrees comes from one on `n` degrees
    obtain ⟨u, v, b, huv, hb⟩ := hs B₀ hB₀c hN₀
    obtain ⟨U, hU⟩ := ZMod.unitsMap_surjective (n := m) (m := n) ⟨k, by rw [hn, mul_comm]⟩
      ⟨u, v, huv, by rw [mul_comm]; exact huv⟩
    have hU' : (((U : ZMod n).val : ℕ) : ZMod m) = u := by
      have := congrArg Units.val hU
      rw [ZMod.unitsMap_val] at this
      rw [ZMod.natCast_val]; exact this
    refine ⟨U, (U⁻¹ : (ZMod n)ˣ), spread n k b, U.mul_inv, ?_⟩
    rw [← hB₀, ← hb, hA', image_image, image_image]
    refine image_congr fun a _ => ?_
    simp only [Function.comp]
    rw [spread_mul hn, hU', spread_add hn]
  intro B hB hN
  obtain ⟨b, hb⟩ := card_pos.mp (by rw [hB]; norm_num : 0 < B.card)
  have hBC : AffineEquiv B (B.image fun x => 1 * x + -b) := ⟨1, 1, -b, one_mul 1, rfl⟩
  refine (main _ (mem_image.mpr ⟨b, hb, by ring⟩) ?_ (hN.trans hBC.nerveIso)).trans hBC.symm
  rw [card_image_of_injective, hB]
  intro x y hxy
  linear_combination hxy

end OrbitCover
