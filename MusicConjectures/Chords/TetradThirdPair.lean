module

public import MusicConjectures.Chords.TetradThird

/-!
# Four-note chords with one pair of notes a third of the note clock apart

Let `n = 3 * t` and `A = {0, t, b, c}` a chord of four notes with no period. **If the numbers of
walks in the cover tell the third `t` and its opposite from the other intervals, and neither
`2 * (c - b)` nor `3 * (c - b)` is zero, the nerve of the cover determines `A` up to an affine map**
(`affineEquiv_of_nerveIso_thirdPair`), with no condition on `n`.

This is a case of the theorem of H. Koike and I. Kovács ("Isomorphic tetravalent cyclic Haar
graphs", Ars Math. Contemp. 7 (2014), 215–235, arXiv:1212.3208, Theorem 1.1, p. 2), by another
proof.

* A nerve isomorphism sends thirds to thirds (`map_third`), and it either keeps or reverses their
  direction. Two chords that share a degree have the same direction, or the other chord would
  contain all three thirds. So the direction is the same in all the chords that can be reached.
* The notes `0` and `t` then keep their names. So do `b` and `c`, and the renaming is constant.
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ} [NeZero n]

/-- Only one element other than zero vanishes when doubled. -/
theorem eq_of_double_eq_zero {a b : ZMod n} (ha : 2 * a = 0) (hb : 2 * b = 0) (ha0 : a ≠ 0)
    (hb0 : b ≠ 0) : a = b := by
  have key : ∀ x : ZMod n, 2 * x = 0 → x ≠ 0 → 2 * x.val = n := by
    intro x hx hx0
    have h₁ : ((2 * x.val : ℕ) : ZMod n) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact hx
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h₁
    have hlt := ZMod.val_lt x
    have hpos : x.val ≠ 0 := fun h => hx0 ((ZMod.val_eq_zero x).mp h)
    have hk2 : k < 2 := by
      by_contra hge
      have : n * 2 ≤ n * k := Nat.mul_le_mul_left n (not_lt.mp hge)
      omega
    interval_cases k <;> omega
  apply ZMod.val_injective n
  have := key a ha ha0
  have := key b hb hb0
  omega

variable {t : ℕ}

/-- A relabelling that keeps the numbers of walks sends thirds to thirds, when every degree `z`
whose label is the reflection through `f u` of the label of a degree a third away from `u` is a
third away from `u`. -/
theorem map_third_of_reflect (hn : n = 3 * t) (f : Equiv.Perm (ZMod n))
    (h₁ : ∀ u d z : ZMod n, (d = t ∨ d = 2 * t) → f z - f u = -(f (u + d) - f u) →
      z - u = t ∨ z - u = 2 * t) (x : ZMod n) :
    3 * (f (x + t) - f x) = 0 := by
  have t3 := three_mul_third hn
  have t0 := third_ne_zero hn
  -- a degree a third away from `u`, reflected through `u`, is a third away from `u`
  have refl : ∀ u d : ZMod n, (d = t ∨ d = 2 * t) →
      2 * f u - f (u + d) = f (u + t) ∨ 2 * f u - f (u + d) = f (u + 2 * t) := by
    intro u d hd
    obtain ⟨z, hz⟩ := f.surjective (2 * f u - f (u + d))
    have : z - u = t ∨ z - u = 2 * t := h₁ u d z hd (by rw [hz]; ring)
    rw [← hz]
    rcases this with h | h
    · exact .inl (congrArg f (by linear_combination h))
    · exact .inr (congrArg f (by linear_combination h))
  have npq : f (x + t) ≠ f x := fun h => t0 (by linear_combination f.injective h)
  have npr : f (x + 2 * t) ≠ f x := fun h => t0 (by linear_combination t3 - f.injective h)
  have nqr : f (x + t) ≠ f (x + 2 * t) := fun h => t0 (by linear_combination -(f.injective h))
  have r₁ := refl x t (.inl rfl)
  have r₂ := refl x (2 * t) (.inr rfl)
  have r₃ := refl (x + t) (2 * t) (.inr rfl)
  rw [show x + (t : ZMod n) + 2 * t = x by linear_combination t3,
    show x + (t : ZMod n) + t = x + 2 * t by ring] at r₃
  rcases r₁ with r₁ | r₁
  · rcases r₂ with r₂ | r₂
    · exact absurd (by linear_combination r₂ - r₁) nqr
    · refine absurd (sub_left_injective (eq_of_double_eq_zero (a := f (x + t) - f x)
        (b := f (x + 2 * t) - f x) ?_ ?_ (sub_ne_zero.mpr npq) (sub_ne_zero.mpr npr))) nqr
      · linear_combination -r₁
      · linear_combination -r₂
  · rcases r₃ with r₃ | r₃
    · linear_combination r₃ - r₁
    · exact absurd (by linear_combination r₃ + r₁) nqr

/-- A relabelling that keeps the numbers of walks sends thirds to thirds, when these numbers tell
the third and its opposite from the other intervals. -/
theorem map_third (hn : n = 3 * t) {A B : Finset (ZMod n)} (f : Equiv.Perm (ZMod n))
    (hf : ∀ m x y, walks B m 0 (f y - f x) = walks A m 0 (y - x))
    (h₁ : ∀ d : ZMod n, (∀ m, walks A m 0 d = walks A m 0 t) → d = t ∨ d = 2 * t) (x : ZMod n) :
    3 * (f (x + t) - f x) = 0 := by
  refine map_third_of_reflect hn f (fun u d z hd hz => h₁ _ fun m => ?_) x
  rw [← hf, hz, walks_neg, hf, add_sub_cancel_left]
  rcases hd with rfl | rfl
  · rfl
  · rw [← walks_neg A m (t : ZMod n)]
    congr 1
    linear_combination three_mul_third hn

set_option maxHeartbeats 1600000 in
-- one long proof: the renaming of the notes is followed from chord to chord
/-- **A chord of four notes with one pair of notes a third of the note clock apart is determined by
the nerve of its cover up to an affine map**, when it has no period, every relabelling that keeps
the numbers of walks sends thirds to thirds, and neither `2 * (c - b)` nor `3 * (c - b)` is zero. -/
theorem affineEquiv_of_nerveIso_thirdPair_of_map (hn : n = 3 * t) {b c : ZMod n}
    (hA : ({0, (t : ZMod n), b, c} : Finset (ZMod n)).card = 4)
    (hper : Function.Injective fun x : ZMod n => ({0, (t : ZMod n), b, c} : Finset _).image (x - ·))
    (hs : share {0, (t : ZMod n), b, c} 0 t ≤ 2)
    {B : Finset (ZMod n)}
    (h₁ : ∀ f : Equiv.Perm (ZMod n), (∀ m x y, walks B m 0 (f y - f x) =
      walks {0, (t : ZMod n), b, c} m 0 (y - x)) → ∀ x, 3 * (f (x + t) - f x) = 0)
    (h₂ : 2 * (c - b) ≠ 0) (h₃ : 3 * (c - b) ≠ 0) (hB : B.card = 4)
    (hN : NerveIso {0, (t : ZMod n), b, c} B) : AffineEquiv {0, (t : ZMod n), b, c} B := by
  set A : Finset (ZMod n) := {0, (t : ZMod n), b, c} with hAdef
  have t3 := three_mul_third hn
  have t0 := third_ne_zero hn
  have hbc : b ≠ c := fun e => h₂ (by rw [e]; ring)
  have memA : ∀ a, a ∈ A ↔ a = 0 ∨ a = t ∨ a = b ∨ a = c := fun a => by simp [hAdef]
  have m0 : (0 : ZMod n) ∈ A := (memA _).mpr (.inl rfl)
  have mt : (t : ZMod n) ∈ A := (memA _).mpr (.inr (.inl rfl))
  have mb : b ∈ A := (memA _).mpr (.inr (.inr (.inl rfl)))
  have mc : c ∈ A := (memA _).mpr (.inr (.inr (.inr rfl)))
  -- the four notes are different
  have dist : ∀ x y z : ZMod n, A ⊆ {x, y, z} → False := fun x y z h => by
    have := (card_le_card h).trans card_le_three
    omega
  have h0b : b ≠ 0 := fun e => dist 0 t c fun a ha => by
    have := (memA a).mp ha; simp only [mem_insert, mem_singleton]; rw [e] at this; tauto
  have h0c : c ≠ 0 := fun e => dist 0 t b fun a ha => by
    have := (memA a).mp ha; simp only [mem_insert, mem_singleton]; rw [e] at this; tauto
  have htb : b ≠ t := fun e => dist 0 t c fun a ha => by
    have := (memA a).mp ha; simp only [mem_insert, mem_singleton]; rw [e] at this; tauto
  have htc : c ≠ t := fun e => dist 0 t b fun a ha => by
    have := (memA a).mp ha; simp only [mem_insert, mem_singleton]; rw [e] at this; tauto
  obtain ⟨e, he⟩ := hN
  choose Y hY using blocks_of_nerveIso (hA.trans hB.symm) e he
  have hinj := rename_injective hper hY
  let Yp : Equiv.Perm (ZMod n) := Equiv.ofBijective Y (Finite.injective_iff_bijective.mp hinj)
  have wY : ∀ m x y, walks B m 0 (Y y - Y x) = walks A m 0 (y - x) := by
    intro m x y
    have := walks_rename_degree hY hinj m 0 y x
    rw [zero_add, zero_add] at this
    rw [← this]; congr 1; ring
  have we : ∀ m x y, walks B m 0 (e y - e x) = walks A m 0 (y - x) := by
    intro m x y
    have := walks_rename_chord hY hinj m 0 (-x) (-y)
    rw [show y - x = -x - -y by ring, ← this]
    congr 1
    rw [zero_sub, zero_sub, neg_neg, neg_neg]
    ring
  have Y3 : ∀ x, 3 * (Y (x + t) - Y x) = 0 := h₁ Yp wY
  have e3 : ∀ x, 3 * (e (x + t) - e x) = 0 := h₁ e we
  have Yn : ∀ x, Y (x + t) - Y x ≠ 0 := fun x h => t0 (by
    linear_combination hinj (sub_eq_zero.mp h))
  have en : ∀ x, e (x + t) - e x ≠ 0 := fun x h => t0 (by
    linear_combination e.injective (sub_eq_zero.mp h))
  -- two thirds are equal or opposite
  have two : ∀ u v : ZMod n, 3 * u = 0 → 3 * v = 0 → u ≠ 0 → v ≠ 0 → u = v ∨ u = -v := by
    intro u v hu hv hu0 hv0
    rcases (eq_third hn hu).resolve_left hu0 with h | h <;>
      rcases (eq_third hn hv).resolve_left hv0 with h' | h'
    · exact .inl (h.trans h'.symm)
    · exact .inr (by rw [h, h']; linear_combination t3)
    · exact .inr (by rw [h, h']; linear_combination t3)
    · exact .inl (h.trans h'.symm)
  -- the second step goes in the same direction as the first
  have next : ∀ f : ZMod n → ZMod n, Function.Injective f → (∀ x, 3 * (f (x + t) - f x) = 0) →
      (∀ x, f (x + t) - f x ≠ 0) → ∀ x, f (x + t + t) - f (x + t) = f (x + t) - f x := by
    intro f hfi hf3 hf0 x
    refine (two _ _ (hf3 _) (hf3 _) (hf0 _) (hf0 _)).resolve_right fun h => t0 ?_
    have := hfi (show f (x + t + t) = f x by linear_combination h)
    linear_combination t3 - this
  have Ynext := next Y hinj Y3 Yn
  have enext := next e e.injective e3 en
  -- `B` does not contain all three thirds
  have noTri : ∀ y s : ZMod n, 3 * s = 0 → s ≠ 0 → y ∈ B → y + s ∈ B → y + 2 * s ∈ B → False := by
    intro y s hs3 hs0 hy₀ hy₁ hy₂
    have hY0 : 3 ≤ share B 0 s := by
      have hsub : ({-y, -(y + s), -(y + 2 * s)} : Finset (ZMod n)) ⊆
          B.image ((0 : ZMod n) - ·) ∩ B.image (s - ·) := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        refine mem_inter.mpr ⟨?_, ?_⟩
        · rcases hz with rfl | rfl | rfl
          · exact mem_image.mpr ⟨_, hy₀, by ring⟩
          · exact mem_image.mpr ⟨_, hy₁, by ring⟩
          · exact mem_image.mpr ⟨_, hy₂, by ring⟩
        · rcases hz with rfl | rfl | rfl
          · exact mem_image.mpr ⟨_, hy₁, by ring⟩
          · exact mem_image.mpr ⟨_, hy₂, by ring⟩
          · exact mem_image.mpr ⟨_, hy₀, by linear_combination hs3⟩
      have hc3 : ({-y, -(y + s), -(y + 2 * s)} : Finset (ZMod n)).card = 3 := by
        refine card_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩
        · exact fun h => hs0 (by linear_combination h)
        · exact fun h => hs0 (by linear_combination hs3 - h)
        · exact fun h => hs0 (by linear_combination h)
      rw [← hc3]; exact card_le_card hsub
    have walks1 : ∀ (C : Finset (ZMod n)) d, walks C 1 0 d = share C 0 d := fun C d => by
      simp [walks]
    have hw := wY 1 0 (0 + t)
    rw [walks1, walks1, sub_zero, zero_add] at hw
    have hneg : share B 0 (-s) = share B 0 s := by
      rw [← walks1, ← walks1]; exact walks_neg B 1 s
    have h3' : 3 * (Y t - Y 0) = 0 := by simpa using Y3 0
    have h0' : Y t - Y 0 ≠ 0 := by simpa using Yn 0
    rcases two _ s h3' hs3 h0' hs0 with h | h
    · rw [h] at hw; omega
    · rw [h, hneg] at hw; omega
  -- a chord and a degree it contains have the same direction
  have dir : ∀ x {a}, a ∈ A → Y (x + t) - Y x = e (x - a + t) - e (x - a) := by
    intro x a ha
    refine (two _ _ (Y3 _) (e3 _) (Yn _) (en _)).resolve_right fun h => ?_
    have b₀ := rename_mem hY x ha
    have b₁ := rename_mem hY (x + t) ha
    have b₂ := rename_mem hY (x + t + t) ha
    rw [show x + (t : ZMod n) - a = x - a + t by ring] at b₁
    rw [show x + (t : ZMod n) + t - a = x - a + t + t by ring] at b₂
    refine noTri _ (2 * (Y (x + t) - Y x)) (by linear_combination 2 * Y3 x)
      (fun h' => Yn x (by linear_combination Y3 x - h')) b₀ ?_ ?_
    · convert b₁ using 1; linear_combination h
    · convert b₂ using 1; linear_combination 2 * h - Ynext x + enext (x - a)
  set τ := Y (0 + t) - Y 0 with hτ
  have τ3 : 3 * τ = 0 := Y3 0
  have τ0 : τ ≠ 0 := Yn 0
  let Q : ZMod n → Prop := fun x => Y (x + t) - Y x = τ
  have Qadd : ∀ x {a}, a ∈ A → Q x → Q (x + a) := by
    intro x a ha hx
    have d₁ := dir (x + a) ha
    have d₂ := dir x m0
    rw [add_sub_cancel_right] at d₁
    rw [sub_zero] at d₂
    exact d₁.trans (d₂.symm.trans hx)
  have Qsub : ∀ x {a}, a ∈ A → Q x → Q (x - a) := by
    intro x a ha hx
    have d₁ := dir (x - a) m0
    rw [sub_zero] at d₁
    exact d₁.trans ((dir x ha).symm.trans hx)
  -- the names of the notes
  let r : ZMod n → ZMod n → ZMod n := fun x a => Y x - e (x - a)
  have rmem : ∀ x {a}, a ∈ A → r x a ∈ B := fun x _ ha => rename_mem hY x ha
  have rinj : ∀ x {a a'}, r x a = r x a' → a = a' := fun x _ _ => rename_inj x
  have rt : ∀ x, Q x → r x t = r x 0 + τ := by
    intro x hx
    have d := dir x mt
    rw [sub_add_cancel] at d
    have hx' : Y (x + t) - Y x = τ := hx
    change Y x - e (x - t) = Y x - e (x - 0) + τ
    rw [sub_zero]
    linear_combination hx' - d
  have Q0 : Q 0 := rfl
  set β := r 0 0 with hβ
  set γ := r 0 b with hγ
  set δ := r 0 c with hδ
  have mβ : β ∈ B := rmem 0 m0
  have mβτ : β + τ ∈ B := rt 0 Q0 ▸ rmem 0 mt
  have hBeq : ∀ y ∈ B, y = β ∨ y = β + τ ∨ y = γ ∨ y = δ := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := rename_surj hY 0 hy
    rcases (memA a).mp ha with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl (rt 0 Q0))
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
  have hγδ : γ ≠ δ := fun e => hbc (rinj 0 e)
  have nβγ : γ ≠ β := fun e => h0b (rinj 0 e)
  have nβδ : δ ≠ β := fun e => h0c (rinj 0 e)
  have tri : β + 2 * τ ∉ B := fun h => noTri β τ τ3 τ0 mβ mβτ h
  -- `b` and `c` are not a third apart
  have n3 : 3 * (δ - γ) ≠ 0 := by
    intro h
    have h' : 3 * (e (0 - b) - e (0 - c)) = 0 := by
      have : δ - γ = e (0 - b) - e (0 - c) := by rw [hγ, hδ]; ring
      rw [← this]; exact h
    have hne : e (0 - b) - e (0 - c) ≠ 0 := fun h => hbc (by
      linear_combination -(e.injective (sub_eq_zero.mp h)))
    rcases two _ _ h' (e3 (0 - c)) hne (en _) with k | k
    · have := e.injective (sub_left_injective k)
      exact h₃ (by linear_combination 3 * this + t3)
    · have := e.injective (show e (0 - c + t + t) = e (0 - b) by
        linear_combination enext (0 - c) - k + e3 (0 - c))
      exact h₃ (by linear_combination -3 * this + 2 * t3)
  have r0 : ∀ x, Q x → r x 0 = β := by
    intro x hx
    have m₁ := hBeq _ (rmem x m0)
    have m₂ := rmem x mt
    rw [rt x hx] at m₂
    rcases m₁ with m₁ | m₁ | m₁ | m₁
    · exact m₁
    · rw [m₁] at m₂
      exact absurd (by convert m₂ using 1; ring) tri
    · exfalso
      rw [m₁] at m₂
      rcases hBeq _ m₂ with k | k | k | k
      · exact tri (by convert rmem 0 mb using 1; linear_combination τ3 - k)
      · exact nβγ (add_right_cancel k)
      · exact τ0 (by linear_combination k)
      · exact n3 (by rw [← k]; linear_combination τ3)
    · exfalso
      rw [m₁] at m₂
      rcases hBeq _ m₂ with k | k | k | k
      · exact tri (by convert rmem 0 mc using 1; linear_combination τ3 - k)
      · exact nβδ (add_right_cancel k)
      · exact n3 (by rw [← k]; linear_combination -τ3)
      · exact τ0 (by linear_combination k)
  have other : ∀ x, Q x → ∀ {a}, a ∈ A → a ≠ 0 → a ≠ t → r x a = γ ∨ r x a = δ := by
    intro x hx a ha ha0 hat
    rcases hBeq _ (rmem x ha) with m | m | m | m
    · exact absurd (rinj x (m.trans (r0 x hx).symm)) ha0
    · exact absurd (rinj x (m.trans (by rw [rt x hx, r0 x hx]))) hat
    · exact .inl m
    · exact .inr m
  have rb := fun x hx => other x hx mb h0b htb
  have rc := fun x hx => other x hx mc h0c htc
  -- from the chord `x` to the chord `x + (c - b)`
  have Qd : ∀ x, Q x → Q (x + (c - b)) := by
    intro x hx
    have := Qsub _ mb (Qadd x mc hx)
    rwa [show x + c - b = x + (c - b) by ring] at this
  have clash : ∀ x, r (x + (c - b)) c ≠ r x b := by
    intro x e'
    have e₂ : Y (x + (c - b)) - e (x + (c - b) - c) = Y x - e (x - b) := e'
    rw [show x + (c - b) - c = x - b by ring] at e₂
    exact hbc (by linear_combination -(hinj (sub_left_injective e₂)))
  have stepd : ∀ x, Q x → r x b = γ → r (x + (c - b)) b = γ := by
    intro x hq hx
    have n₁ : r (x + (c - b)) c ≠ γ := hx ▸ clash x
    rcases rb _ (Qd x hq) with m | m
    · exact m
    · exact absurd (rinj _ (m.trans ((rc _ (Qd x hq)).resolve_left n₁).symm)) hbc
  have stepd' : ∀ x, Q x → r x b = δ → r (x + (c - b)) b = δ := by
    intro x hq hx
    have n₁ : r (x + (c - b)) c ≠ δ := hx ▸ clash x
    rcases rb _ (Qd x hq) with m | m
    · exact absurd (rinj _ (m.trans ((rc _ (Qd x hq)).resolve_right n₁).symm)) hbc
    · exact m
  have rc' : ∀ x, Q x → r x b = γ → r x c = δ := fun x hq hx =>
    (rc x hq).resolve_left fun m => hbc (rinj x (hx.trans m.symm))
  have Yd : ∀ x, Q x → r x b = γ → Y (x + (c - b)) = Y x + (δ - γ) := by
    intro x hq hx
    have e₁ : Y (x + (c - b)) - e (x + (c - b) - c) = δ := rc' _ (Qd x hq) (stepd x hq hx)
    have e₂ : Y x - e (x - b) = γ := hx
    rw [show x + (c - b) - c = x - b by ring] at e₁
    linear_combination e₁ - e₂
  have n2 : 2 * (δ - γ) ≠ 0 := by
    intro h
    have y₁ := Yd 0 Q0 rfl
    have y₂ := Yd _ (Qd 0 Q0) (stepd 0 Q0 rfl)
    have := hinj (show Y (0 + (c - b) + (c - b)) = Y 0 by linear_combination y₂ + y₁ + h)
    exact h₂ (by linear_combination this)
  -- from the chord `x` to the chords `x + c` and `x + b`
  have stepc : ∀ x, Q x → r x b = γ → r (x + c) b = γ := by
    intro x hq hx
    have hq' := Qadd x mc hq
    refine (rb _ hq').resolve_right fun m => n2 ?_
    have m' : r (x + c) c = γ :=
      (rc _ hq').resolve_right fun m' => hbc (rinj _ (m.trans m'.symm))
    have e₁ : Y (x + c) - e (x + c - b) = δ := m
    have e₂ : Y (x + c) - e (x + c - c) = γ := m'
    have e₃ : Y x - e (x - 0) = β := r0 x hq
    have e₄ : Y (x + (c - b)) - e (x + (c - b) - 0) = β := r0 _ (Qd x hq)
    rw [show x + c - b = x + (c - b) by ring] at e₁
    rw [add_sub_cancel_right] at e₂
    rw [sub_zero] at e₃ e₄
    linear_combination -e₁ + e₂ - e₃ + e₄ - Yd x hq hx
  have stepb : ∀ x, Q x → r x b = γ → r (x + b) b = γ := by
    intro x hq hx
    have hq' := Qadd x mb hq
    refine (rb _ hq').resolve_right fun m => ?_
    have := stepd' _ hq' m
    rw [show x + b + (c - b) = x + c by ring, stepc x hq hx] at this
    exact hγδ this
  -- from the chord `x` to the chord `x + t`
  have stept : ∀ x, Q x → r x b = γ → r (x + t) b = γ := by
    intro x hq hx
    have d := dir x mb
    have h' : Y x - e (x - b) = γ := hx
    change Y (x + t) - e (x + t - b) = γ
    rw [show x + (t : ZMod n) - b = x - b + t by ring]
    linear_combination d + h'
  let P : ZMod n → Prop := fun x => Q x ∧ r x b = γ
  have Padd : ∀ a ∈ A, ∀ x, P x → P (x + a) := by
    intro a ha x hx
    refine ⟨Qadd x ha hx.1, ?_⟩
    rcases (memA a).mp ha with rfl | rfl | rfl | rfl
    · rw [add_zero]; exact hx.2
    · exact stept x hx.1 hx.2
    · exact stepb x hx.1 hx.2
    · exact stepc x hx.1 hx.2
  have iter : ∀ d, (∀ x, P x → P (x + d)) → ∀ (k : ℕ) x, P x → P (x + k * d) := by
    intro d hd k x hx
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [show x + ((k + 1 : ℕ) : ZMod n) * d = x + k * d + d by push_cast; ring]
      exact hd _ ih
  have all : ∀ d ∈ AddSubgroup.closure (A : Set (ZMod n)), ∀ x, P x → P (x + d) := by
    intro d hd
    induction hd using AddSubgroup.closure_induction with
    | mem a ha => exact Padd a (mem_coe.mp ha)
    | zero => intro x hx; rwa [add_zero]
    | add d d' _ _ ih ih' => intro x hx; rw [← add_assoc]; exact ih' _ (ih x hx)
    | neg d _ ih =>
      intro x hx
      have := iter d ih (-1 : ZMod n).val x hx
      rwa [ZMod.natCast_zmod_val, neg_one_mul] at this
  refine affineEquiv_of_rename_const (Y := Y) he m0 fun x hx a ha => ?_
  have hP : P x := by simpa using all x hx 0 ⟨Q0, rfl⟩
  change r x a = r 0 a
  rcases (memA a).mp ha with rfl | rfl | rfl | rfl
  · exact r0 x hP.1
  · rw [rt x hP.1, rt 0 Q0, r0 x hP.1]
  · exact hP.2
  · exact rc' x hP.1 hP.2

/-- **A chord of four notes with one pair of notes a third of the note clock apart is determined by
the nerve of its cover up to an affine map**, when it has no period, the numbers of walks tell the
third and its opposite from the other intervals, and neither `2 * (c - b)` nor `3 * (c - b)` is
zero. -/
theorem affineEquiv_of_nerveIso_thirdPair (hn : n = 3 * t) {b c : ZMod n}
    (hA : ({0, (t : ZMod n), b, c} : Finset (ZMod n)).card = 4)
    (hper : Function.Injective fun x : ZMod n => ({0, (t : ZMod n), b, c} : Finset _).image (x - ·))
    (hs : share {0, (t : ZMod n), b, c} 0 t ≤ 2)
    (h₁ : ∀ d : ZMod n, (∀ m, walks {0, (t : ZMod n), b, c} m 0 d =
      walks {0, (t : ZMod n), b, c} m 0 t) → d = t ∨ d = 2 * t)
    (h₂ : 2 * (c - b) ≠ 0) (h₃ : 3 * (c - b) ≠ 0) {B : Finset (ZMod n)} (hB : B.card = 4)
    (hN : NerveIso {0, (t : ZMod n), b, c} B) : AffineEquiv {0, (t : ZMod n), b, c} B :=
  affineEquiv_of_nerveIso_thirdPair_of_map hn hA hper hs (fun f hf => map_third hn f hf h₁) h₂ h₃ hB
    hN

end OrbitCover
