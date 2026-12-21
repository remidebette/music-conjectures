module

public import MusicConjectures.Chords.BCIFiberSylow
public import MusicConjectures.Chords.BCIPrimeProductSpecial
public import MusicConjectures.Chords.BCINoteClocks
public import MusicConjectures.Chords.TriadTheorem

/-!
# Four times a prime: chords with two split classes

On `4 p` notes, with `p` an odd prime, take two chords `A` and `B` of one size, each splitting
two classes modulo `4` at distance `2` (it holds some notes of the class, not all), and a bijection
`f` of the notes that sends classes into classes and carries the blocks `x - A` onto the blocks
`y - B`. Then `A` and `B` are affine images of each other (`affineEquiv_of_twoSplit`).

After a transposition of each chord the split classes are `0` and `2`: the even notes, a copy of
`ZMod (2 p)` (`spread`), hold the split part, and the odd classes are each full or empty. After a
transposition of the image, `f` keeps the even notes; restricted to them it carries the blocks of
the even parts onto each other, so these are affine images of each other on `2 p` notes
(`isBCI_twicePrime`). The slope `u` modulo `2 p` has two lifts modulo `4 p`, `u` and `u + 2 p`;
one of them also carries the full odd classes of `A` onto those of `B` (`z4_odd`).
-/

@[expose] public section

open Finset

namespace OrbitCover.PrimeProduct

open TwicePrime

/-! ### Finite facts on `ZMod 4` -/

theorem z4_eq_of_two_mul : ∀ d : ZMod 4, 2 * d = 0 → d = 0 ∨ d = 2 := by decide

/-- A bijection of `ZMod 4` fixing `0` and keeping `2` even keeps parity. -/
theorem z4_parity : ∀ ψ : ZMod 4 → ZMod 4, (∀ a c, ψ a = ψ c → a = c) → ψ 0 = 0 →
    2 * ψ 2 = 0 → ∀ c, 2 * ψ c = 2 * c := by
  decide +kernel

/-- On the odd classes, a bijection keeping parity agrees with `c ↦ (r + s) c + b` for one of
`s = 0`, `s = 2`. -/
theorem z4_odd : ∀ γ : ZMod 4 → ZMod 4, ∀ r b : ZMod 4, (∀ a c, γ a = γ c → a = c) →
    (∀ c, 2 * γ c = 2 * c) → 2 * r ≠ 0 → 2 * b = 0 →
      ∃ s : ZMod 4, 2 * s = 0 ∧ ∀ c, 2 * c ≠ 0 → (r + s) * c + b = γ c := by
  decide +kernel

variable {p : ℕ} [hp : Fact p.Prime]

set_option hygiene false in
/-- The even notes of `ZMod (4 p)`: a copy of `ZMod (2 p)`. -/
local notation "sp" => spread (4 * p) 2

omit hp in
theorem four_mul_eq : 4 * p = 2 * (2 * p) := by ring

omit hp in
/-- A transposition of a chord moves its split classes. -/
theorem isSplit_image_add {A : Finset (ZMod (4 * p))} (c : ZMod (4 * p)) (i : ZMod 4) :
    IsSplit (A.image (· + c)) i ↔ IsSplit A (i - red c) := by
  constructor
  · rintro ⟨⟨a, ha, hai⟩, b, hb, hbi⟩
    obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
    have h : red a' + red c = i := by rw [← map_add]; exact hai
    refine ⟨⟨a', ha', by rw [← h]; ring⟩, b - c,
      fun h' => hb (mem_image.mpr ⟨_, h', sub_add_cancel b c⟩), by rw [map_sub, hbi]⟩
  · rintro ⟨⟨a, ha, hai⟩, b, hb, hbi⟩
    refine ⟨⟨a + c, mem_image_of_mem _ ha, by rw [map_add, hai]; ring⟩, b + c, fun h => hb ?_,
      by rw [map_add, hbi]; ring⟩
    obtain ⟨b', hb', hbb⟩ := mem_image.mp h
    rwa [add_right_cancel hbb] at hb'

/-- A transposition of a chord keeps its blocks. -/
theorem blocks_image_add_right (A : Finset (ZMod (4 * p))) (c : ZMod (4 * p)) :
    blocks (A.image (· + c)) = blocks A := by
  have key : ∀ x, (A.image (· + c)).image (x - ·) = A.image ((x - c) - ·) := fun x => by
    rw [image_image]
    exact image_congr fun a _ => by simp only [Function.comp_apply]; ring
  ext s
  simp only [blocks, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x - c, (key x).symm⟩
  · rintro ⟨x, rfl⟩; exact ⟨x + c, by rw [key, add_sub_cancel_right]⟩

omit hp in
theorem affineEquiv_image_add (A : Finset (ZMod (4 * p))) (c : ZMod (4 * p)) :
    AffineEquiv A (A.image (· + c)) :=
  ⟨1, 1, c, one_mul 1, by simp only [one_mul]⟩

theorem exists_act_blk {A B : Finset (ZMod (4 * p))} {f : Equiv.Perm (ZMod (4 * p))}
    (hf : permImg f (blocks A) = blocks B) (x : ZMod (4 * p)) :
    ∃ y, TwicePrime.act f (blk A x) = blk B y := by
  have hmem : TwicePrime.act f (blk A x) ∈ permImg f (blocks A) :=
    mem_image_of_mem _ (mem_image_of_mem _ (mem_univ x))
  rw [hf] at hmem
  obtain ⟨y, -, hy⟩ := mem_image.mp hmem
  exact ⟨y, hy.symm⟩

theorem exists_act_blk' {A B : Finset (ZMod (4 * p))} {f : Equiv.Perm (ZMod (4 * p))}
    (hf : permImg f (blocks A) = blocks B) (y : ZMod (4 * p)) :
    ∃ x, TwicePrime.act f (blk A x) = blk B y := by
  have hmem : blk B y ∈ blocks B := mem_image_of_mem _ (mem_univ y)
  rw [← hf] at hmem
  obtain ⟨s, hs, hsy⟩ := mem_image.mp hmem
  obtain ⟨x, -, rfl⟩ := mem_image.mp hs
  exact ⟨x, hsy⟩

/-! ### The even notes -/

omit hp in
theorem two_mul_red_spread (w : ZMod (2 * p)) :
    2 * (red : ZMod (4 * p) →+* ZMod 4) (sp w) = 0 := by
  rw [spread, map_mul, map_natCast, map_natCast, ← mul_assoc, Nat.cast_ofNat,
    show (2 : ZMod 4) * 2 = 0 by decide, zero_mul]

theorem exists_spread {x : ZMod (4 * p)} (hx : 2 * red x = 0) :
    ∃ w : ZMod (2 * p), sp w = x := by
  have hv : ((x.val : ℕ) : ZMod (4 * p)) = x := ZMod.natCast_zmod_val x
  have h4 : ((2 * x.val : ℕ) : ZMod 4) = 0 := by
    rw [← hv, map_natCast] at hx
    push_cast
    exact hx
  rw [ZMod.natCast_eq_zero_iff] at h4
  obtain ⟨k, hk⟩ : 2 ∣ x.val := by omega
  refine ⟨(k : ZMod (2 * p)), ?_⟩
  rw [spread_natCast four_mul_eq, ← hv, hk]
  push_cast
  ring

theorem mem_image_sub_of {C : Finset (ZMod (4 * p))} {C' : Finset (ZMod (2 * p))}
    (hC : ∀ v, v ∈ C' ↔ sp v ∈ C) (x w : ZMod (2 * p)) :
    w ∈ C'.image (x - ·) ↔ sp w ∈ blk C (sp x) := by
  rw [mem_blk, ← spread_sub four_mul_eq, ← hC]
  simp only [mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩; rwa [sub_sub_cancel]
  · intro h; exact ⟨x - w, h, sub_sub_cancel x w⟩

theorem coprime_val {u : ZMod (2 * p)} (hu : IsUnit u) : Nat.Coprime u.val (2 * p) :=
  (ZMod.isUnit_iff_coprime u.val (2 * p)).mp (by rwa [ZMod.natCast_zmod_val])

theorem two_mul_red_val_ne_zero {u : ZMod (2 * p)} (hu : IsUnit u) :
    2 * (red : ZMod (4 * p) →+* ZMod 4) ((u.val : ℕ) : ZMod (4 * p)) ≠ 0 := by
  rw [map_natCast]
  intro h
  have h' : ((2 * u.val : ℕ) : ZMod 4) = 0 := by push_cast; exact h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp
    (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 p) (coprime_val hu)).symm
  omega

/-- **The two lifts of a unit modulo `2 p`**: `u` and `u + 2 p`, units modulo `4 p` in the two
odd classes modulo `4`. -/
theorem exists_lift_unit (hp2 : p ≠ 2) {u : ZMod (2 * p)} (hu : IsUnit u) {s : ZMod 4}
    (hs : 2 * s = 0) :
    ∃ U : ZMod (4 * p), IsUnit U ∧ ((U.val : ℕ) : ZMod (2 * p)) = u ∧
      red U = red ((u.val : ℕ) : ZMod (4 * p)) + s := by
  have hcop := coprime_val hu
  have hlt : u.val < 2 * p := ZMod.val_lt u
  have hcop4 : ∀ k, Nat.Coprime k (2 * p) → Nat.Coprime k (4 * p) := fun k hk => by
    rw [four_mul_eq]
    exact Nat.Coprime.mul_right (hk.coprime_dvd_right (dvd_mul_right 2 p)) hk
  rcases z4_eq_of_two_mul s hs with rfl | rfl
  · refine ⟨(u.val : ZMod (4 * p)), (ZMod.isUnit_iff_coprime _ _).mpr (hcop4 _ hcop), ?_,
      by rw [add_zero]⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.natCast_zmod_val]
  · refine ⟨((u.val + 2 * p : ℕ) : ZMod (4 * p)),
      (ZMod.isUnit_iff_coprime _ _).mpr (hcop4 _ (Nat.coprime_add_self_left.mpr hcop)), ?_, ?_⟩
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.cast_add, ZMod.natCast_self,
        add_zero, ZMod.natCast_zmod_val]
    · obtain ⟨k, hk⟩ := hp.out.odd_of_ne_two hp2
      have h2p : ((2 * p : ℕ) : ZMod 4) = 2 := by
        rw [show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) by decide, ZMod.natCast_eq_natCast_iff']
        omega
      rw [map_natCast, map_natCast, Nat.cast_add, h2p]

/-! ### Split classes `0` and `2`, and a bijection keeping parity -/

/-- **The core case**: the split classes of both chords are `0` and `2`, and `f` keeps the even
notes. -/
theorem affineEquiv_of_twoSplit_zero (hp2 : p ≠ 2) {A B : Finset (ZMod (4 * p))}
    (hAB : A.card = B.card) (f : Equiv.Perm (ZMod (4 * p)))
    (hf : permImg f (blocks A) = blocks B)
    (hred : ∀ x y, red y = red x → red (f y) = red (f x))
    (hpar : ∀ z, 2 * red (f z) = 2 * red z)
    (hA : ∀ i, IsSplit A i ↔ 2 * i = 0) (hB : ∀ i, IsSplit B i ↔ 2 * i = 0) :
    AffineEquiv A B := by
  classical
  -- classes go to classes
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : ZMod 4 → ZMod 4, ∀ i, ψ i = red (f (lift i)) := ⟨_, fun _ => rfl⟩
  have hψ : ∀ z, red (f z) = ψ (red z) := fun z => by
    rw [hψdef]; exact hred _ _ (red_lift (p := p) _).symm
  have hψs : Function.Surjective ψ := fun j =>
    ⟨red (f.symm (lift j)), by rw [← hψ, Equiv.apply_symm_apply, red_lift]⟩
  have hψi : Function.Injective ψ := Finite.injective_iff_surjective.mpr hψs
  have hψ2 : ∀ c, 2 * ψ c = 2 * c := fun c => by rw [hψdef, hpar, red_lift]
  -- blocks through an even note go to blocks through an even note
  have hsplit : ∀ x y, TwicePrime.act f (blk A x) = blk B y → (2 * red x = 0 ↔ 2 * red y = 0) := by
    intro x y hxy
    have key := isSplit_act (T := blk A x) (c := 0) hψ hψi
    rw [hxy, isSplit_blk, isSplit_blk, hA, hB, sub_zero] at key
    rw [key, mul_sub, hψ2, mul_zero, sub_zero]
  -- the bijection restricted to the even notes
  have hfE : ∀ w : ZMod (2 * p), ∃ w', sp w' = f (sp w) := fun w =>
    exists_spread (by rw [hpar, two_mul_red_spread])
  choose φ hφ using hfE
  have φinj : Function.Injective φ := fun w w' h =>
    spread_injective four_mul_eq (f.injective (by rw [← hφ, ← hφ, h]))
  let e : Equiv.Perm (ZMod (2 * p)) :=
    Equiv.ofBijective φ (Finite.injective_iff_bijective.mp φinj)
  have he : ∀ w, sp (e w) = f (sp w) := hφ
  -- the even parts
  obtain ⟨A', hA'⟩ : ∃ A' : Finset (ZMod (2 * p)), ∀ v, v ∈ A' ↔ sp v ∈ A :=
    ⟨univ.filter fun v => sp v ∈ A, fun v => by simp⟩
  obtain ⟨B', hB'⟩ : ∃ B' : Finset (ZMod (2 * p)), ∀ v, v ∈ B' ↔ sp v ∈ B :=
    ⟨univ.filter fun v => sp v ∈ B, fun v => by simp⟩
  have himg : ∀ x y, TwicePrime.act f (blk A (sp x)) = blk B (sp y) →
      (A'.image (x - ·)).map e.toEmbedding = B'.image (y - ·) := by
    intro x y hxy
    ext w
    have hw : f.symm (sp w) = sp (e.symm w) := by
      rw [Equiv.symm_apply_eq, ← he, Equiv.apply_symm_apply]
    rw [mem_map_equiv, mem_image_sub_of hA', mem_image_sub_of hB', ← hxy, mem_act, hw]
  have hy_even : ∀ x Y, TwicePrime.act f (blk A (sp x)) = blk B Y → ∃ y, sp y = Y := fun x Y hxy =>
    exists_spread ((hsplit _ _ hxy).mp (two_mul_red_spread x))
  have hx_even : ∀ X y, TwicePrime.act f (blk A X) = blk B (sp y) → ∃ x, sp x = X := fun X y hxy =>
    exists_spread ((hsplit _ _ hxy).mpr (two_mul_red_spread y))
  have hNI : NerveIso A' B' := by
    refine nerveIso_of_blocks e (fun x => ?_) (fun y => ?_)
    · obtain ⟨Y, hY⟩ := exists_act_blk hf (sp x)
      obtain ⟨y, rfl⟩ := hy_even x Y hY
      exact ⟨y, himg x y hY⟩
    · obtain ⟨X, hX⟩ := exists_act_blk' hf (sp y)
      obtain ⟨x, rfl⟩ := hx_even X y hX
      exact ⟨x, himg x y hX⟩
  -- the block through `0`
  obtain ⟨Y₀, hY₀⟩ := exists_act_blk hf (sp (0 : ZMod (2 * p)))
  obtain ⟨y₀, rfl⟩ := hy_even 0 Y₀ hY₀
  have hcard : A'.card = B'.card := by
    have := congrArg Finset.card (himg 0 y₀ hY₀)
    rwa [card_map, card_image_of_injective _ sub_right_injective,
      card_image_of_injective _ sub_right_injective] at this
  obtain ⟨u, v, b, huv, hu⟩ := isBCI_twicePrime hp2 A' B' hcard hNI
  -- the full odd classes
  obtain ⟨γ, hγ⟩ : ∃ γ : ZMod 4 → ZMod 4, ∀ c, γ c = red (sp y₀) - ψ (-c) :=
    ⟨_, fun _ => rfl⟩
  have hfull : ∀ c, IsFull A c → IsFull B (γ c) := by
    intro c hc
    have key := isFull_act (T := blk A (sp (0 : ZMod (2 * p)))) (c := -c) hψ hψi
    rw [hY₀, isFull_blk, isFull_blk, spread_zero, map_zero, zero_sub, neg_neg] at key
    rw [hγ]
    exact key.mp hc
  have γinj : ∀ a c, γ a = γ c → a = c := fun a c h => by
    rw [hγ, hγ, sub_right_inj] at h
    exact neg_inj.mp (hψi h)
  have γpar : ∀ c, 2 * γ c = 2 * c := fun c => by
    rw [hγ, mul_sub, two_mul_red_spread, hψ2, zero_sub, mul_neg, neg_neg]
  have hu' : IsUnit u := IsUnit.of_mul_eq_one v huv
  obtain ⟨s, hs2, hs⟩ := z4_odd γ _ _ γinj γpar (two_mul_red_val_ne_zero hu')
    (two_mul_red_spread b)
  obtain ⟨U, hU, hUval, hUred⟩ := exists_lift_unit hp2 hu' hs2
  obtain ⟨V, hUV⟩ := hU.exists_right_inv
  refine ⟨U, V, sp b, hUV, eq_of_subset_of_card_le ?_ (by
    rw [card_image_of_injective _ (injective_affine hUV), hAB])⟩
  intro w hw
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
  by_cases hae : 2 * red a = 0
  · obtain ⟨a', rfl⟩ := exists_spread hae
    have hub : u * a' + b ∈ B' := by
      rw [← hu]; exact mem_image_of_mem _ ((hA' a').mpr ha)
    rw [spread_mul four_mul_eq, hUval, ← spread_add four_mul_eq]
    exact (hB' _).mp hub
  · have hfa : IsFull A (red a) := by
      intro z hz
      by_contra hzA
      exact hae ((hA _).mp ⟨⟨a, ha, rfl⟩, z, hzA, hz⟩)
    apply hfull _ hfa
    rw [map_add, map_mul, hUred, hs _ hae]

/-- The split classes `0` and `2` in both chords, any bijection sending classes into classes:
after a transposition of the image, it keeps the even notes. -/
theorem affineEquiv_of_twoSplit_norm (hp2 : p ≠ 2) {A B : Finset (ZMod (4 * p))}
    (hAB : A.card = B.card) (f : Equiv.Perm (ZMod (4 * p)))
    (hf : permImg f (blocks A) = blocks B)
    (hred : ∀ x y, red y = red x → red (f y) = red (f x))
    (hA : ∀ i, IsSplit A i ↔ 2 * i = 0) (hB : ∀ i, IsSplit B i ↔ 2 * i = 0) :
    AffineEquiv A B := by
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : ZMod 4 → ZMod 4, ∀ i, ψ i = red (f (lift i)) := ⟨_, fun _ => rfl⟩
  have hψ : ∀ z, red (f z) = ψ (red z) := fun z => by
    rw [hψdef]; exact hred _ _ (red_lift (p := p) _).symm
  have hψs : Function.Surjective ψ := fun j =>
    ⟨red (f.symm (lift j)), by rw [← hψ, Equiv.apply_symm_apply, red_lift]⟩
  have hψi : Function.Injective ψ := Finite.injective_iff_surjective.mpr hψs
  obtain ⟨Y, hY⟩ := exists_act_blk hf 0
  have hsp : ∀ c, 2 * c = 0 → 2 * (red Y - ψ c) = 0 := by
    intro c hc
    have key := isSplit_act (T := blk A 0) (c := c) hψ hψi
    rw [hY, isSplit_blk, isSplit_blk, hA, hB, map_zero, zero_sub, mul_neg, hc, neg_zero] at key
    exact key.mp rfl
  have h0 := hsp 0 (mul_zero 2)
  have h2 := hsp 2 (by decide)
  have hpar := z4_parity (fun c => ψ c - ψ 0) (fun a c h => hψi (sub_left_inj.mp h))
    (sub_self _) (by linear_combination h0 - h2)
  set f₁ : Equiv.Perm (ZMod (4 * p)) := Equiv.addRight (-lift (p := p) (ψ 0)) * f with hf₁
  have hred₁ : ∀ z, red (f₁ z) = ψ (red z) - ψ 0 := fun z => by
    rw [Equiv.Perm.mul_apply, Equiv.coe_addRight, map_add, map_neg, red_lift, hψ,
      ← sub_eq_add_neg]
  refine affineEquiv_of_twoSplit_zero hp2 hAB f₁ ?_ ?_ ?_ hA hB
  · rw [hf₁, permImg_mul, hf]; exact blocks_image_add B _
  · intro x y hxy; rw [hred₁, hred₁, hxy]
  · intro z; rw [hred₁]; exact hpar (red z)

/-- **Two chords on `4 p` notes, each with two split classes, at distance `2`, are affine images
of each other if a bijection sending classes into classes carries the blocks of one onto those
of the other.** -/
theorem affineEquiv_of_twoSplit (hp2 : p ≠ 2) {A B : Finset (ZMod (4 * p))}
    (hAB : A.card = B.card) (f : Equiv.Perm (ZMod (4 * p)))
    (hf : permImg f (blocks A) = blocks B)
    (hred : ∀ x y, red y = red x → red (f y) = red (f x))
    (hA : ∀ i i', IsSplit A i → IsSplit A i' → 2 * (i - i') = 0)
    (hA2 : ∃ i i', IsSplit A i ∧ IsSplit A i' ∧ i ≠ i')
    (hB : ∀ i i', IsSplit B i → IsSplit B i' → 2 * (i - i') = 0)
    (hB2 : ∃ i i', IsSplit B i ∧ IsSplit B i' ∧ i ≠ i') : AffineEquiv A B := by
  have norm : ∀ C : Finset (ZMod (4 * p)),
      (∀ i i', IsSplit C i → IsSplit C i' → 2 * (i - i') = 0) →
      (∃ i i', IsSplit C i ∧ IsSplit C i' ∧ i ≠ i') →
      ∃ c : ZMod (4 * p), ∀ i, IsSplit (C.image (· + c)) i ↔ 2 * i = 0 := by
    rintro C hC ⟨i₁, i₂, h₁, h₂, h12⟩
    refine ⟨-lift i₁, fun i => ?_⟩
    rw [isSplit_image_add, map_neg, red_lift, sub_neg_eq_add]
    constructor
    · intro h
      have := hC _ _ h h₁
      rwa [add_sub_cancel_right] at this
    · intro h
      rcases z4_eq_of_two_mul i h with rfl | rfl
      · rwa [zero_add]
      · rcases z4_eq_of_two_mul _ (hC _ _ h₂ h₁) with h0 | h0
        · exact absurd (sub_eq_zero.mp h0) h12.symm
        · rwa [← h0, sub_add_cancel]
  obtain ⟨cA, hcA⟩ := norm A hA hA2
  obtain ⟨cB, hcB⟩ := norm B hB hB2
  refine (affineEquiv_image_add A cA).trans
    (AffineEquiv.trans ?_ (affineEquiv_image_add B cB).symm)
  refine affineEquiv_of_twoSplit_norm hp2 ?_ f ?_ hred hcA hcB
  · rw [card_image_of_injective _ (add_left_injective cA),
      card_image_of_injective _ (add_left_injective cB), hAB]
  · rw [blocks_image_add_right, blocks_image_add_right, hf]

end OrbitCover.PrimeProduct
