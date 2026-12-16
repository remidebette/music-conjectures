module

public import MusicConjectures.Chords.TetradClasses

/-!
# Four-note chords that contain all three thirds of the note clock

Let `n = 3 * t` and `A = {0, t, 2 * t, c}` a chord of four notes: an augmented triad and one more
note. **The nerve of the cover determines `A` up to an affine map** (`settled_triangle`), with no
condition on `n`.

This is a case of the theorem of H. Koike and I. Kovács ("Isomorphic tetravalent cyclic Haar
graphs", Ars Math. Contemp. 7 (2014), 215–235, arXiv:1212.3208, Theorem 1.1, p. 2), by another
proof.

* The chords `x`, `x + t` and `x + 2 * t` of the cover have three degrees in common. In a chord with
  no period, three shifts of the same three notes only exist when the three notes are a third of
  the note clock apart (`three_shifts`). So a nerve isomorphism sends thirds to thirds.
* The note `c` then keeps its name in every chord, and the number of steps after which `c` closes,
  up to thirds, is the same for both chords. A unit sends one to the other.
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ} [NeZero n]

/-- Three different notes `x`, `y`, `z` of a chord `{x, y, z, w}` that stay in the chord when moved
by `p` and by `s`: either the fourth note does too, or the three notes are a third of the note clock
apart. -/
theorem three_shifts {R : Type*} [CommRing R] {x y z w p s : R} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hxw : x ≠ w) (hyw : y ≠ w) (hzw : z ≠ w) (hp : p ≠ 0) (hs : s ≠ 0) (hps : p ≠ s)
    (x₁ : x + p = x ∨ x + p = y ∨ x + p = z ∨ x + p = w)
    (y₁ : y + p = x ∨ y + p = y ∨ y + p = z ∨ y + p = w)
    (z₁ : z + p = x ∨ z + p = y ∨ z + p = z ∨ z + p = w)
    (x₂ : x + s = x ∨ x + s = y ∨ x + s = z ∨ x + s = w)
    (y₂ : y + s = x ∨ y + s = y ∨ y + s = z ∨ y + s = w)
    (z₂ : z + s = x ∨ z + s = y ∨ z + s = z ∨ z + s = w) :
    (w + p = x ∨ w + p = y ∨ w + p = z) ∨ (w + s = x ∨ w + s = y ∨ w + s = z) ∨
      (3 * (x - y) = 0 ∧ 3 * (x - z) = 0 ∧ 3 * p = 0 ∧ 3 * s = 0) := by
  rcases x₁ with h₁ | h₁ | h₁ | h₁ <;> try (exfalso; grind)
  all_goals rcases y₁ with h₂ | h₂ | h₂ | h₂ <;> try (exfalso; grind)
  all_goals rcases z₁ with h₃ | h₃ | h₃ | h₃ <;> try (exfalso; grind)
  all_goals rcases x₂ with h₄ | h₄ | h₄ | h₄ <;> try (exfalso; grind)
  all_goals rcases y₂ with h₅ | h₅ | h₅ | h₅ <;> try (exfalso; grind)
  all_goals rcases z₂ with h₆ | h₆ | h₆ | h₆ <;> try (exfalso; grind)
  all_goals first
    | grind
    | exact .inl (.inr (.inr (by linear_combination h₄ - h₅ + h₂)))

section Triangle

variable {t : ℕ}

omit [NeZero n] in
theorem three_mul_third (hn : n = 3 * t) : (3 : ZMod n) * t = 0 := by
  have : ((3 * t : ℕ) : ZMod n) = 0 := by rw [← hn]; exact ZMod.natCast_self n
  exact_mod_cast this

/-- Only the three thirds of the note clock vanish when tripled. -/
theorem eq_third (hn : n = 3 * t) {x : ZMod n} (hx : 3 * x = 0) :
    x = 0 ∨ x = t ∨ x = 2 * t := by
  have h₁ : ((3 * x.val : ℕ) : ZMod n) = 0 := by
    push_cast; rw [ZMod.natCast_zmod_val]; exact hx
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h₁
  have hlt := ZMod.val_lt x
  have hk3 : k < 3 := by
    by_contra hge
    have : n * 3 ≤ n * k := Nat.mul_le_mul_left n (not_lt.mp hge)
    omega
  have hval : x.val = 0 ∨ x.val = t ∨ x.val = 2 * t := by
    interval_cases k <;> omega
  rcases hval with h₀ | h₀ | h₀
  · exact .inl ((ZMod.val_eq_zero x).mp h₀)
  · exact .inr (.inl (by rw [← h₀, ZMod.natCast_zmod_val]))
  · refine .inr (.inr ?_)
    rw [← ZMod.natCast_zmod_val x, h₀]; push_cast; ring

theorem third_ne_zero (hn : n = 3 * t) : (t : ZMod n) ≠ 0 := by
  intro h₀
  have hpos := NeZero.pos n
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h₀)
  omega

/-- **A chord of four notes that contains all three thirds of the note clock is determined by the
nerve of its cover up to an affine map.** -/
theorem settled_triangle (hn : n = 3 * t) {c : ZMod n} (hc : 3 * c ≠ 0) :
    Settled ({0, (t : ZMod n), 2 * (t : ZMod n), c} : Finset (ZMod n)) := by
  intro B hB hN
  have t3 := three_mul_third hn
  have t0 := third_ne_zero hn
  have c0 : c ≠ 0 := fun e => hc (by rw [e, mul_zero])
  have ct : c ≠ t := fun e => hc (by rw [e, t3])
  have ct2 : c ≠ 2 * t := fun e => hc (by rw [e]; linear_combination 2 * t3)
  have n02 : (0 : ZMod n) ≠ 2 * t := fun e => t0 (by linear_combination t3 + e)
  have n12 : (t : ZMod n) ≠ 2 * t := fun e => t0 (by linear_combination -e)
  set A : Finset (ZMod n) := {0, (t : ZMod n), 2 * (t : ZMod n), c} with hAdef
  have hA : A.card = 4 := by
    rw [hAdef, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_singleton] <;>
      simp [t0.symm, n02, c0.symm, n12, ct.symm, ct2.symm]
  have memA : ∀ a, a ∈ A ↔ a = 0 ∨ a = t ∨ a = 2 * t ∨ a = c := fun a => by simp [hAdef]
  have m0 : (0 : ZMod n) ∈ A := (memA _).mpr (.inl rfl)
  have m1 : (t : ZMod n) ∈ A := (memA _).mpr (.inr (.inl rfl))
  have m2 : 2 * (t : ZMod n) ∈ A := (memA _).mpr (.inr (.inr (.inl rfl)))
  have mc : c ∈ A := (memA _).mpr (.inr (.inr (.inr rfl)))
  -- no period
  have hper : Function.Injective fun x : ZMod n => A.image (x - ·) := by
    refine injective_blocks_of_forall hA fun q h4 hq himg => ?_
    have mem : ∀ a ∈ A, q + a ∈ A := fun a ha => himg ▸ mem_image_of_mem (q + ·) ha
    have third : 3 * q = 0 → False := fun h3 => hq (by linear_combination h4 - h3)
    have q0 := (memA _).mp (mem 0 m0)
    rw [add_zero] at q0
    rcases q0 with e | e | e | e
    · exact hq e
    · exact third (by rw [e, t3])
    · exact third (by rw [e]; linear_combination 2 * t3)
    · rcases (memA _).mp (mem _ m1) with e' | e' | e' | e'
      · exact third (by linear_combination 3 * e' - t3)
      · exact third (by linear_combination 3 * e')
      · exact third (by linear_combination 3 * e' + t3)
      · exact t0 (by linear_combination e' - e)
  have hperB := hN.injective_blocks (hA.trans hB.symm) hper
  have noPer : ∀ q : ZMod n, q ≠ 0 → ¬ ∀ b ∈ B, b + q ∈ B := by
    intro q hq hall
    refine hq ?_
    have : B.image ((0 : ZMod n) - ·) = B.image (q - ·) := by
      refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
        exact mem_image.mpr ⟨b + q, hall b hb, by ring⟩
      · rw [card_image_of_injective _ sub_right_injective,
          card_image_of_injective _ sub_right_injective]
    exact (hperB this).symm
  obtain ⟨e, he⟩ := hN
  choose Y hY using blocks_of_nerveIso (hA.trans hB.symm) e he
  have hinj := rename_injective hper hY
  -- thirds go to thirds
  have thirds : ∀ x, 3 * e (x + t) = 3 * e x ∧ 3 * e (x + 2 * t) = 3 * e x ∧
      3 * Y (x + t) = 3 * Y x := by
    intro x
    -- the chord `y` contains the degree `x + j`
    have mem : ∀ y j : ZMod n, y - (x + j) ∈ A → Y y - e (x + j) ∈ B := by
      intro y j hj
      have := rename_mem hY y hj
      rwa [sub_sub_cancel] at this
    have b00 := mem x 0 ((memA _).mpr (.inl (by ring)))
    have b01 := mem x t ((memA _).mpr (.inr (.inr (.inl (by linear_combination -t3)))))
    have b02 := mem x (2 * t) ((memA _).mpr (.inr (.inl (by linear_combination -t3))))
    have b10 := mem (x + t) 0 ((memA _).mpr (.inr (.inl (by ring))))
    have b11 := mem (x + t) t ((memA _).mpr (.inl (by ring)))
    have b12 := mem (x + t) (2 * t) ((memA _).mpr (.inr (.inr (.inl (by linear_combination -t3)))))
    have b20 := mem (x + 2 * t) 0 ((memA _).mpr (.inr (.inr (.inl (by ring)))))
    have b21 := mem (x + 2 * t) t ((memA _).mpr (.inr (.inl (by ring))))
    have b22 := mem (x + 2 * t) (2 * t) ((memA _).mpr (.inl (by ring)))
    rw [add_zero] at b00 b10 b20
    set X := Y x - e x with hX
    set Z := Y x - e (x + t) with hZ
    set W := Y x - e (x + 2 * t) with hW
    have nXZ : X ≠ Z := fun h => t0 (by linear_combination -(e.injective (sub_right_injective h)))
    have nXW : X ≠ W := fun h => n02 (by linear_combination e.injective (sub_right_injective h))
    have nZW : Z ≠ W := fun h => n12 (by linear_combination e.injective (sub_right_injective h))
    -- the fourth note
    have hsub : ({X, Z, W} : Finset (ZMod n)) ⊆ B := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have h1 : (B \ {X, Z, W}).card = 1 := by
      rw [card_sdiff_of_subset hsub, hB, card_eq_three.mpr ⟨X, Z, W, nXZ, nXW, nZW, rfl⟩]
    obtain ⟨V, hV⟩ := card_eq_one.mp h1
    have hV' : V ∈ B \ {X, Z, W} := by rw [hV]; exact mem_singleton_self V
    obtain ⟨VB, hVn⟩ := mem_sdiff.mp hV'
    simp only [mem_insert, mem_singleton, not_or] at hVn
    have memB : ∀ z, z ∈ B → z = X ∨ z = Z ∨ z = W ∨ z = V := by
      intro z hz
      by_cases h : z ∈ ({X, Z, W} : Finset (ZMod n))
      · simp only [mem_insert, mem_singleton] at h; tauto
      · have : z ∈ B \ {X, Z, W} := mem_sdiff.mpr ⟨hz, h⟩
        rw [hV, mem_singleton] at this; tauto
    set p := Y (x + t) - Y x with hp
    set s := Y (x + 2 * t) - Y x with hs
    have hp0 : p ≠ 0 := fun h => t0 (by linear_combination hinj (sub_eq_zero.mp h))
    have hs0 : s ≠ 0 := fun h => n02 (by linear_combination -(hinj (sub_eq_zero.mp h)))
    have hps : p ≠ s := fun h => n12 (by linear_combination hinj (sub_left_injective h))
    have x₁ : X + p ∈ B := by convert b10 using 1; ring
    have y₁ : Z + p ∈ B := by convert b11 using 1; ring
    have z₁ : W + p ∈ B := by convert b12 using 1; ring
    have x₂ : X + s ∈ B := by convert b20 using 1; ring
    have y₂ : Z + s ∈ B := by convert b21 using 1; ring
    have z₂ : W + s ∈ B := by convert b22 using 1; ring
    have close : ∀ q : ZMod n, q ≠ 0 → X + q ∈ B → Z + q ∈ B → W + q ∈ B →
        ¬ (V + q = X ∨ V + q = Z ∨ V + q = W) := by
      intro q hq h₁ h₂ h₃ h₄
      refine noPer q hq fun b hb => ?_
      rcases memB b hb with rfl | rfl | rfl | rfl
      · exact h₁
      · exact h₂
      · exact h₃
      · rcases h₄ with h₄ | h₄ | h₄ <;> rw [h₄] <;> assumption
    rcases three_shifts nXZ nXW nZW (Ne.symm hVn.1) (Ne.symm hVn.2.1) (Ne.symm hVn.2.2) hp0 hs0 hps
      (memB _ x₁) (memB _ y₁) (memB _ z₁) (memB _ x₂) (memB _ y₂) (memB _ z₂) with h | h | h
    · exact absurd h (close p hp0 x₁ y₁ z₁)
    · exact absurd h (close s hs0 x₂ y₂ z₂)
    · exact ⟨by linear_combination h.1, by linear_combination h.2.1, by linear_combination h.2.2.1⟩
  -- the names in the chord `0`
  set β := Y 0 - e 0 with hβ
  set γ := Y 0 - e (0 - c) with hγ
  have eβ : ∀ x, 3 * e (x - t) = 3 * e x ∧ 3 * e (x - 2 * t) = 3 * e x := by
    intro x
    have h := thirds x
    rw [show x - (t : ZMod n) = x + 2 * t by linear_combination -t3,
      show x - 2 * (t : ZMod n) = x + t by linear_combination -t3]
    exact ⟨h.2.1, h.1⟩
  have mβ : β ∈ B := by simpa using rename_mem hY 0 m0
  have mγ : γ ∈ B := rename_mem hY 0 mc
  -- the thirds above `β` are the names of the thirds
  have nameB : ∀ b ∈ B, 3 * b = 3 * β ∨ b = γ := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := rename_surj hY 0 hb
    rcases (memA a).mp ha with rfl | rfl | rfl | rfl
    · left; rw [sub_zero]
    · left; linear_combination -(eβ 0).1
    · left; linear_combination -(eβ 0).2
    · exact .inr rfl
  have m3 : ∀ z, 3 * z = 3 * β → z ∈ B := by
    intro z hz
    have b0 := mβ
    have b1 := rename_mem hY 0 m1
    have b2 := rename_mem hY 0 m2
    set b₁ := Y 0 - e (0 - t)
    set b₂ := Y 0 - e (0 - 2 * t)
    have h₁ : 3 * (b₁ - β) = 0 := by linear_combination -(eβ 0).1
    have h₂ : 3 * (b₂ - β) = 0 := by linear_combination -(eβ 0).2
    have n₁ : b₁ ≠ β := fun h => t0 (by
      linear_combination -(e.injective (sub_right_injective h)))
    have n₂ : b₂ ≠ β := fun h => n02 (by
      linear_combination (e.injective (sub_right_injective h)))
    have n₃ : b₁ ≠ b₂ := fun h => n12 (by
      linear_combination -(e.injective (sub_right_injective h)))
    have f₁ := (eq_third hn h₁).resolve_left (sub_ne_zero.mpr n₁)
    have f₂ := (eq_third hn h₂).resolve_left (sub_ne_zero.mpr n₂)
    have f₃ := eq_third hn (x := z - β) (by linear_combination hz)
    rcases f₃ with f₃ | f₃ | f₃
    · rw [sub_eq_zero.mp f₃]; exact b0
    · rcases f₁ with f₁ | f₁
      · rw [sub_left_injective (f₃.trans f₁.symm)]; exact b1
      · rcases f₂ with f₂ | f₂
        · rw [sub_left_injective (f₃.trans f₂.symm)]; exact b2
        · exact absurd (sub_left_injective (f₁.trans f₂.symm)) n₃
    · rcases f₁ with f₁ | f₁
      · rcases f₂ with f₂ | f₂
        · exact absurd (sub_left_injective (f₁.trans f₂.symm)) n₃
        · rw [sub_left_injective (f₃.trans f₂.symm)]; exact b2
      · rw [sub_left_injective (f₃.trans f₁.symm)]; exact b1
  have nβγ : 3 * γ ≠ 3 * β := by
    intro h
    -- then the four notes of `B` would be thirds
    have hsub : B ⊆ {β, β + t, β + 2 * t} := by
      intro b hb
      have hb' : 3 * (b - β) = 0 := by
        rcases nameB b hb with h' | h'
        · linear_combination h'
        · rw [h']; linear_combination h
      simp only [mem_insert, mem_singleton]
      rcases eq_third hn hb' with h' | h' | h'
      · exact .inl (sub_eq_zero.mp h')
      · exact .inr (.inl (by linear_combination h'))
      · exact .inr (.inr (by linear_combination h'))
    have := (card_le_card hsub).trans card_le_three
    omega
  -- `c` keeps its name
  have rc : ∀ x, Y x - e (x - c) = γ := by
    intro x
    refine (nameB _ (rename_mem hY x mc)).resolve_left fun h => ?_
    obtain ⟨a, ha, hae⟩ := rename_surj hY x mγ
    have hex : 3 * (Y x - e x) = 3 * γ := by
      rcases (memA a).mp ha with rfl | rfl | rfl | rfl
      · rw [← hae, sub_zero]
      · linear_combination 3 * hae + (eβ x).1
      · linear_combination 3 * hae + (eβ x).2
      · exact absurd (by rw [← hae]; exact h) nβγ
    rcases nameB _ (by simpa using rename_mem hY x m0) with h' | h'
    · exact nβγ (hex.symm.trans h')
    · rcases nameB _ (rename_mem hY x m1) with h'' | h''
      · exact nβγ (by linear_combination h'' + (eβ x).1 - hex)
      · exact t0 (by linear_combination -(e.injective (sub_right_injective (h''.trans h'.symm))))
  have r0 : ∀ x, 3 * e x = 3 * Y x - 3 * β := by
    intro x
    rcases nameB _ (by simpa using rename_mem hY x m0) with h' | h'
    · linear_combination -h'
    · exact absurd (by
        linear_combination (e.injective (sub_right_injective (h'.trans (rc x).symm)))) c0
  have Yc : ∀ x, 3 * Y (x + c) = 3 * Y x + 3 * (γ - β) := by
    intro x
    have h := rc (x + c)
    rw [add_sub_cancel_right] at h
    linear_combination 3 * h + r0 x
  have Yk : ∀ k : ℕ, 3 * Y (k * c) = 3 * Y 0 + k * (3 * (γ - β)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ZMod n) * c = k * c + c by push_cast; ring, Yc, ih]
      push_cast; ring
  have trip : ∀ x, 3 * x = 0 ↔ 3 * Y x = 3 * Y 0 := by
    have y₁ : 3 * Y t = 3 * Y 0 := by simpa using (thirds 0).2.2
    have y₂ : 3 * Y (2 * t) = 3 * Y 0 := by
      have := (thirds t).2.2
      rw [show (t : ZMod n) + t = 2 * t by ring] at this
      exact this.trans y₁
    intro x
    constructor
    · intro hx
      rcases eq_third hn hx with rfl | rfl | rfl
      · rfl
      · exact y₁
      · exact y₂
    · intro hx
      have n₁ : Y t - Y 0 ≠ 0 := fun h => t0 (hinj (sub_eq_zero.mp h))
      have n₂ : Y (2 * t) - Y 0 ≠ 0 := fun h => n02 (hinj (sub_eq_zero.mp h)).symm
      have n₃ : Y t ≠ Y (2 * t) := fun h => n12 (hinj h)
      have f₁ := (eq_third hn (x := Y t - Y 0) (by linear_combination y₁)).resolve_left n₁
      have f₂ := (eq_third hn (x := Y (2 * t) - Y 0) (by linear_combination y₂)).resolve_left n₂
      have e₁ : Y x = Y t → 3 * x = 0 := fun h => by rw [hinj h, t3]
      have e₂ : Y x = Y (2 * t) → 3 * x = 0 := fun h => by
        rw [hinj h]; linear_combination 2 * t3
      rcases eq_third hn (x := Y x - Y 0) (by linear_combination hx) with f | f | f
      · rw [hinj (sub_eq_zero.mp f), mul_zero]
      · rcases f₁ with f₁ | f₁
        · exact e₁ (sub_left_injective (f.trans f₁.symm))
        · rcases f₂ with f₂ | f₂
          · exact e₂ (sub_left_injective (f.trans f₂.symm))
          · exact absurd (sub_left_injective (f₁.trans f₂.symm)) n₃
      · rcases f₁ with f₁ | f₁
        · rcases f₂ with f₂ | f₂
          · exact absurd (sub_left_injective (f₁.trans f₂.symm)) n₃
          · exact e₂ (sub_left_injective (f.trans f₂.symm))
        · exact e₁ (sub_left_injective (f.trans f₁.symm))
  obtain ⟨u, v, huv, hu⟩ := exists_unit_mul_eq (3 * c) (3 * (γ - β)) (fun k => by
    have h₁ := trip (k * c)
    have h₂ := Yk k
    constructor
    · intro m; linear_combination h₁.mp (by linear_combination m) - h₂
    · intro m; linear_combination h₁.mpr (by linear_combination m + h₂))
  -- the affine map
  refine ⟨u, v, γ - u * c, huv, eq_of_subset_of_card_le (image_subset_iff.mpr fun a ha => ?_) ?_⟩
  · rcases (memA a).mp ha with rfl | rfl | rfl | rfl
    · exact m3 _ (by linear_combination -hu)
    · exact m3 _ (by linear_combination -hu + u * t3)
    · exact m3 _ (by linear_combination -hu + 2 * u * t3)
    · rw [add_sub_cancel]; exact mγ
  · rw [card_image_of_injective, hA, hB]
    intro x y hxy
    linear_combination v * hxy - (x - y) * huv

end Triangle

end OrbitCover
