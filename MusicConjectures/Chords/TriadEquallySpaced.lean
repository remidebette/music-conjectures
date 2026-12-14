module

public import MusicConjectures.Chords.TriadRigidity
public import Mathlib.GroupTheory.OrderOfElement

/-!
# The triad theorem for three equally spaced notes

The triad `{0, a, 2a}` is not in general position: its Tonnetz is folded, each chord of the cover
meets four chords instead of six, and two consecutive chords share two degrees. The rigidity
argument of `TriadRigidity` does not apply. Here is the argument for this family.

* `two_shifts`, `eq_of_add_self_eq_zero`, `equallySpaced_of_blocks` : if three different chords
  `y₀ - B`, `y₁ - B`, `y₂ - B` of a triad `B` are such that the first two share two degrees and so
  do the last two, the three notes of `B` are equally spaced.
* `addOrderOf_le_of_steps`, `affineEquiv_of_nerveIso_of_same_shape` : an injective map of the
  indices whose steps along `a` are multiples of `c` shows that `a` has at most the order of `c`;
  so two chords cut on the same pattern of multiples, of `a` and of `c`, with isomorphic nerves,
  are affinely equivalent. This closes every family where the chord lies on a line.
* `affineEquiv_of_nerveIso_equallySpaced` : **if the nerve of `{0, a, 2a}` is isomorphic to the
  nerve of a triad, the two triads are affinely equivalent.**
* `affineEquiv_of_nerveIso_twelve` : on 12 notes this covers `{0, 1, 2}`, `{0, 2, 4}`, the
  diminished triad `{0, 3, 6}` and the augmented triad `{0, 4, 8}`.

The proof for `3a ≠ 0` reads two things off the nerve: that the second triad is equally spaced
too, with a step `c`, and that `a` and `c` have the same order (the chords reached from one chord
are those of its class modulo `a`). Two indices of the same order differ by an invertible factor.
For `3a = 0` every chord of the cover is repeated three times, which forces the second triad to
divide the note clock in three as well.

This family is part of the theorem of D. Wiedemann and M. E. Zieve ("Equivalence of sparse
circulants: the bipartite Ádám problem", arXiv:0706.1567, Theorem 1.1, p. 2), proved there for
all triads with sums of roots of unity.
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ}

/-- If two notes of a triad are again in the triad after a move by `d ≠ 0`, then the three notes
are equally spaced or `d` is half the note clock. -/
theorem two_shifts {a' b' d : ZMod n} (ha : a' ≠ 0) (hb : b' ≠ 0) (hab : a' ≠ b') (hd : d ≠ 0)
    {p₁ p₂ : ZMod n} (hp : p₁ ≠ p₂) (h₁ : p₁ ∈ ({0, a', b'} : Finset (ZMod n)))
    (h₂ : p₂ ∈ ({0, a', b'} : Finset (ZMod n)))
    (h₁' : p₁ + d ∈ ({0, a', b'} : Finset (ZMod n)))
    (h₂' : p₂ + d ∈ ({0, a', b'} : Finset (ZMod n))) :
    (a' + b' = 0 ∨ b' = a' + a' ∨ a' = b' + b') ∨ d + d = 0 := by
  simp only [mem_insert, mem_singleton] at h₁ h₂ h₁' h₂'
  rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ <;>
    rcases h₁' with h₁' | h₁' | h₁' <;> rcases h₂' with h₂' | h₂' | h₂' <;> grind

/-- Three notes that make a set of three are different. -/
theorem ne_of_card_eq_three {p q r : ZMod n} (hc : ({p, q, r} : Finset (ZMod n)).card = 3) :
    p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  refine ⟨?_, ?_, ?_⟩ <;> intro hh <;>
  · have hsub : ({p, q, r} : Finset (ZMod n)) ⊆ {p, r} ∨ ({p, q, r} : Finset (ZMod n)) ⊆ {p, q} := by
      first
      | left; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rw [hh] at *; tauto
      | right; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rw [hh] at *; tauto
    rcases hsub with hsub | hsub <;>
    · have := (card_le_card hsub).trans card_le_two
      omega

/-- A chord whose nerve is isomorphic to the nerve of a triad, and which is written with at most
three notes, has three notes. -/
theorem card_triad_of_nerveIso {A : Finset (ZMod n)} {a' b' : ZMod n} (hA : A.card = 3)
    (e : Equiv.Perm (ZMod n))
    (h : ∀ s : Finset (ZMod n), IsFace A s ↔ IsFace {0, a', b'} (s.map e.toEmbedding)) :
    ({0, a', b'} : Finset (ZMod n)).card = 3 := by
  obtain ⟨y, hy⟩ := isFace_iff_subset.mp ((h (A.image (0 - ·))).mp
    (isFace_iff_subset.mpr ⟨0, subset_rfl⟩))
  have h1 := card_le_card hy
  rw [card_map, card_image_of_injective _ sub_right_injective,
    card_image_of_injective _ sub_right_injective, hA] at h1
  have h2 : ({0, a', b'} : Finset (ZMod n)).card ≤ 3 := card_le_three
  omega

variable [NeZero n]

/-- There is at most one index that is half the note clock. -/
theorem eq_of_add_self_eq_zero {x y : ZMod n} (hx : x + x = 0) (hy : y + y = 0) (hx0 : x ≠ 0)
    (hy0 : y ≠ 0) : x = y := by
  have key : ∀ z : ZMod n, z + z = 0 → z ≠ 0 → z.val + z.val = n := by
    intro z hz hz0
    have h1 : ((z.val + z.val : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]; exact hz
    have h2 : n ∣ z.val + z.val := (ZMod.natCast_eq_zero_iff _ _).mp h1
    have h3 : z.val < n := ZMod.val_lt z
    have h4 : z.val ≠ 0 := fun h => hz0 ((ZMod.val_eq_zero z).mp h)
    exact Nat.eq_of_dvd_of_lt_two_mul (by omega) h2 (by omega)
  apply ZMod.val_injective n
  have := key x hx hx0
  have := key y hy hy0
  omega

/-- If three different chords `y₀ - B`, `y₁ - B`, `y₂ - B` of the cover of a triad `B` are such
that the first two share two degrees `z₁`, `z₂` and the last two share two degrees `w₁`, `w₂`,
then the three notes of `B` are equally spaced. -/
theorem equallySpaced_of_blocks {a' b' : ZMod n} (ha : a' ≠ 0) (hb : b' ≠ 0) (hab : a' ≠ b')
    {y₀ y₁ y₂ : ZMod n} (h01 : y₀ ≠ y₁) (h12 : y₁ ≠ y₂) (h02 : y₀ ≠ y₂)
    {z₁ z₂ w₁ w₂ : ZMod n} (hz : z₁ ≠ z₂) (hw : w₁ ≠ w₂)
    (hz₁ : y₀ - z₁ ∈ ({0, a', b'} : Finset (ZMod n)))
    (hz₂ : y₀ - z₂ ∈ ({0, a', b'} : Finset (ZMod n)))
    (hz₁' : y₁ - z₁ ∈ ({0, a', b'} : Finset (ZMod n)))
    (hz₂' : y₁ - z₂ ∈ ({0, a', b'} : Finset (ZMod n)))
    (hw₁ : y₁ - w₁ ∈ ({0, a', b'} : Finset (ZMod n)))
    (hw₂ : y₁ - w₂ ∈ ({0, a', b'} : Finset (ZMod n)))
    (hw₁' : y₂ - w₁ ∈ ({0, a', b'} : Finset (ZMod n)))
    (hw₂' : y₂ - w₂ ∈ ({0, a', b'} : Finset (ZMod n))) :
    a' + b' = 0 ∨ b' = a' + a' ∨ a' = b' + b' := by
  have s1 := two_shifts ha hb hab (d := y₁ - y₀) (sub_ne_zero.mpr (Ne.symm h01))
    (p₁ := y₀ - z₁) (p₂ := y₀ - z₂) (fun hh => hz (sub_right_injective hh)) hz₁ hz₂
    (by have e1 : y₀ - z₁ + (y₁ - y₀) = y₁ - z₁ := by ring
        rw [e1]; exact hz₁')
    (by have e1 : y₀ - z₂ + (y₁ - y₀) = y₁ - z₂ := by ring
        rw [e1]; exact hz₂')
  have s2 := two_shifts ha hb hab (d := y₂ - y₁) (sub_ne_zero.mpr (Ne.symm h12))
    (p₁ := y₁ - w₁) (p₂ := y₁ - w₂) (fun hh => hw (sub_right_injective hh)) hw₁ hw₂
    (by have e1 : y₁ - w₁ + (y₂ - y₁) = y₂ - w₁ := by ring
        rw [e1]; exact hw₁')
    (by have e1 : y₁ - w₂ + (y₂ - y₁) = y₂ - w₂ := by ring
        rw [e1]; exact hw₂')
  rcases s1 with s1 | s1
  · exact s1
  rcases s2 with s2 | s2
  · exact s2
  exfalso
  have heq := eq_of_add_self_eq_zero s1 s2 (sub_ne_zero.mpr (Ne.symm h01))
    (sub_ne_zero.mpr (Ne.symm h12))
  exact h02 (by linear_combination heq - s1)

/-- An injective map of the indices whose steps along `a` are multiples of `c` shows that `a` has
at most the order of `c`. -/
theorem addOrderOf_le_of_steps (f : ZMod n → ZMod n) (hf : Function.Injective f) (a c : ZMod n)
    (hstep : ∀ x, f (x + a) - f x ∈ AddSubgroup.zmultiples c) :
    addOrderOf a ≤ addOrderOf c := by
  let S : AddSubgroup (ZMod n) :=
    { carrier := {z | ∀ x, f (x + z) - f x ∈ AddSubgroup.zmultiples c}
      zero_mem' := fun x => by rw [add_zero, sub_self]; exact zero_mem _
      add_mem' := fun {z w} hz hw x => by
        have e1 : f (x + (z + w)) - f x = (f (x + z + w) - f (x + z)) + (f (x + z) - f x) := by
          rw [← add_assoc]; ring
        rw [e1]; exact add_mem (hw (x + z)) (hz x)
      neg_mem' := fun {z} hz x => by
        have h1 := hz (x + -z)
        have e1 : x + -z + z = x := by ring
        rw [e1] at h1
        have e2 : f (x + -z) - f x = -(f x - f (x + -z)) := by ring
        rw [e2]; exact neg_mem h1 }
  have hS : AddSubgroup.zmultiples a ≤ S := AddSubgroup.zmultiples_le.mpr hstep
  let g : AddSubgroup.zmultiples a → AddSubgroup.zmultiples c :=
    fun z => ⟨f (0 + z) - f 0, hS z.2 0⟩
  have hg : Function.Injective g := by
    intro z w hzw
    have h1 : f (0 + (z : ZMod n)) - f 0 = f (0 + (w : ZMod n)) - f 0 := congrArg Subtype.val hzw
    have h2 := hf (sub_left_injective h1)
    exact Subtype.ext (add_left_cancel h2)
  have := Nat.card_le_card_of_injective g hg
  rwa [Nat.card_zmultiples, Nat.card_zmultiples] at this

/-- **Same shape along a line.** Two chords cut on the same pattern `K` of multiples, one on the
multiples of `a` and the other on the multiples of `c` (moved by `t`), with isomorphic nerves, are
affinely equivalent: the chords reached from one chord are those of its class modulo `a`, so `a`
and `c` have the same order, and differ by an invertible factor. -/
theorem affineEquiv_of_nerveIso_of_same_shape {A B : Finset (ZMod n)} (e : Equiv.Perm (ZMod n))
    (h : ∀ s : Finset (ZMod n), IsFace A s ↔ IsFace B (s.map e.toEmbedding)) (K : Finset ℕ)
    (h0 : 0 ∈ K) (h1 : 1 ∈ K) {a c t : ZMod n} (ha : a ≠ 0) (hc : c ≠ 0)
    (hA : A = K.image fun k : ℕ => (k : ZMod n) * a)
    (hB : B = K.image fun k : ℕ => t + (k : ZMod n) * c) : AffineEquiv A B := by
  have hMA : ∀ x y, Meet A x y → y - x ∈ AddSubgroup.zmultiples a := by
    have mem : ∀ s ∈ A, s ∈ AddSubgroup.zmultiples a := by
      intro s hs
      rw [hA] at hs
      obtain ⟨k, -, rfl⟩ := mem_image.mp hs
      rw [← nsmul_eq_mul]; exact nsmul_mem (AddSubgroup.mem_zmultiples a) k
    rintro x y ⟨-, p, hp, q, hq, hpq⟩
    rw [← hpq]; exact sub_mem (mem p hp) (mem q hq)
  have hMB : ∀ x y, Meet B x y → y - x ∈ AddSubgroup.zmultiples c := by
    have mem : ∀ s ∈ B, s - t ∈ AddSubgroup.zmultiples c := by
      intro s hs
      rw [hB] at hs
      obtain ⟨k, -, rfl⟩ := mem_image.mp hs
      rw [add_sub_cancel_left, ← nsmul_eq_mul]; exact nsmul_mem (AddSubgroup.mem_zmultiples c) k
    rintro x y ⟨-, p, hp, q, hq, hpq⟩
    have e1 : y - x = (p - t) - (q - t) := by rw [← hpq]; ring
    rw [e1]; exact sub_mem (mem p hp) (mem q hq)
  have meetA : ∀ x, Meet A x (x + a) := by
    intro x
    refine ⟨fun hh => ha (by simpa using hh), ((1 : ℕ) : ZMod n) * a, ?_, ((0 : ℕ) : ZMod n) * a, ?_,
      by push_cast; ring⟩ <;> rw [hA]
    · exact mem_image.mpr ⟨1, h1, rfl⟩
    · exact mem_image.mpr ⟨0, h0, rfl⟩
  have meetB : ∀ y, Meet B y (y + c) := by
    intro y
    refine ⟨fun hh => hc (by simpa using hh), t + ((1 : ℕ) : ZMod n) * c, ?_,
      t + ((0 : ℕ) : ZMod n) * c, ?_, by push_cast; ring⟩ <;> rw [hB]
    · exact mem_image.mpr ⟨1, h1, rfl⟩
    · exact mem_image.mpr ⟨0, h0, rfl⟩
  have le1 : addOrderOf a ≤ addOrderOf c :=
    addOrderOf_le_of_steps e e.injective a c
      fun x => hMB _ _ ((NerveIso.meet_iff e h _ _).mp (meetA x))
  have le2 : addOrderOf c ≤ addOrderOf a :=
    addOrderOf_le_of_steps e.symm e.symm.injective c a fun y => hMA _ _
      ((NerveIso.meet_iff e h _ _).mpr (by
        rw [e.apply_symm_apply, e.apply_symm_apply]; exact meetB y))
  have hord : addOrderOf a = addOrderOf c := le_antisymm le1 le2
  obtain ⟨u, v, huv, huc⟩ := exists_unit_mul_eq a c (fun k => by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← addOrderOf_dvd_iff_nsmul_eq_zero,
      ← addOrderOf_dvd_iff_nsmul_eq_zero, hord])
  refine ⟨u, v, t, huv, ?_⟩
  rw [hA, hB, image_image]
  refine image_congr fun k _ => ?_
  simp only [Function.comp_apply]
  rw [← huc]; ring

/-- The triad theorem for three equally spaced notes, case `3a ≠ 0`. If the nerve of `{0, a, 2a}`,
with `3a ≠ 0`, is isomorphic to the nerve of `{0, a', b'}`, an affine map with invertible slope sends
the first triad onto the second. -/
theorem affineEquiv_of_nerveIso_equallySpaced_of_ne {a a' b' : ZMod n} (ha : a ≠ 0)
    (h2 : a + a ≠ 0) (h3 : a + a + a ≠ 0) (e : Equiv.Perm (ZMod n))
    (h : ∀ s : Finset (ZMod n),
      IsFace {0, a, a + a} s ↔ IsFace {0, a', b'} (s.map e.toEmbedding)) :
    AffineEquiv ({0, a, a + a} : Finset (ZMod n)) {0, a', b'} := by
  have hAc : ({0, a, a + a} : Finset (ZMod n)).card = 3 :=
    card_eq_three.mpr ⟨0, a, a + a, ha.symm, h2.symm, fun hh => ha (by simpa using hh), rfl⟩
  have hBc : ({0, a', b'} : Finset (ZMod n)).card = 3 := card_triad_of_nerveIso hAc e h
  obtain ⟨ha'0, hb'0, hab'⟩ := ne_of_card_eq_three hBc
  -- the chords of the first cover go to chords of the second
  choose Y hY using blocks_of_nerveIso (hAc.trans hBc.symm) e h
  have key : ∀ x s, s ∈ ({0, a, a + a} : Finset (ZMod n)) →
      Y x - e (x - s) ∈ ({0, a', b'} : Finset (ZMod n)) := by
    intro x s hs
    have hm : e (x - s) ∈ (({0, a, a + a} : Finset (ZMod n)).image (x - ·)).map e.toEmbedding :=
      mem_map_of_mem _ (mem_image_of_mem _ hs)
    rw [hY x] at hm
    obtain ⟨p, hp, hpe⟩ := mem_image.mp hm
    have : Y x - e (x - s) = p := by rw [← hpe]; ring
    rw [this]; exact hp
  have hT : ∀ x x', Y x = Y x' → ({0, a, a + a} : Finset (ZMod n)).image (x - ·) =
      ({0, a, a + a} : Finset (ZMod n)).image (x' - ·) := by
    intro x x' hxy
    have h1 := hY x
    rw [hxy, ← hY x'] at h1
    exact map_injective _ h1
  have m0 : (0 : ZMod n) ∈ ({0, a, a + a} : Finset (ZMod n)) := by simp
  have ma : a ∈ ({0, a, a + a} : Finset (ZMod n)) := by simp
  have maa : a + a ∈ ({0, a, a + a} : Finset (ZMod n)) := by simp
  have h01 : Y 0 ≠ Y a := by
    intro hh
    have hm : a ∈ ({0, a, a + a} : Finset (ZMod n)).image (a - ·) :=
      mem_image.mpr ⟨0, m0, by ring⟩
    rw [← hT 0 a hh] at hm
    obtain ⟨s, hs, hse⟩ := mem_image.mp hm
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with hs | hs | hs <;> rw [hs] at hse
    · exact ha (by linear_combination -hse)
    · exact h2 (by linear_combination -hse)
    · exact h3 (by linear_combination -hse)
  have h12 : Y a ≠ Y (a + a) := by
    intro hh
    have hm : a + a ∈ ({0, a, a + a} : Finset (ZMod n)).image (a + a - ·) :=
      mem_image.mpr ⟨0, m0, by ring⟩
    rw [← hT a (a + a) hh] at hm
    obtain ⟨s, hs, hse⟩ := mem_image.mp hm
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with hs | hs | hs <;> rw [hs] at hse
    · exact ha (by linear_combination -hse)
    · exact h2 (by linear_combination -hse)
    · exact h3 (by linear_combination -hse)
  have h02 : Y 0 ≠ Y (a + a) := by
    intro hh
    have hm : a ∈ ({0, a, a + a} : Finset (ZMod n)).image (a + a - ·) :=
      mem_image.mpr ⟨a, ma, by ring⟩
    rw [← hT 0 (a + a) hh] at hm
    obtain ⟨s, hs, hse⟩ := mem_image.mp hm
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with hs | hs | hs <;> rw [hs] at hse
    · exact ha (by linear_combination -hse)
    · exact h2 (by linear_combination -hse)
    · exact h3 (by linear_combination -hse)
  -- so the second triad is equally spaced
  have hshape : a' + b' = 0 ∨ b' = a' + a' ∨ a' = b' + b' := by
    refine equallySpaced_of_blocks ha'0.symm hb'0.symm hab' h01 h12 h02 (z₁ := e 0) (z₂ := e (-a))
      (w₁ := e 0) (w₂ := e a) (fun hh => ha (by simpa using e.injective hh))
      (fun hh => ha (by simpa using (e.injective hh).symm)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have := key 0 0 m0; rwa [sub_zero] at this
    · have := key 0 a ma; rwa [zero_sub] at this
    · have := key a a ma; rwa [sub_self] at this
    · have := key a (a + a) maa
      have e1 : a - (a + a) = -a := by ring
      rwa [e1] at this
    · have := key a a ma; rwa [sub_self] at this
    · have := key a 0 m0; rwa [sub_zero] at this
    · have := key (a + a) (a + a) maa; rwa [sub_self] at this
    · have := key (a + a) a ma
      have e1 : a + a - a = a := by ring
      rwa [e1] at this
  obtain ⟨t, c, hB⟩ : ∃ t c : ZMod n, ({0, a', b'} : Finset (ZMod n)) = {t, t + c, t + c + c} := by
    rcases hshape with hs | hs | hs
    · refine ⟨b', a', ?_⟩
      have e1 : b' + a' = 0 := by rw [add_comm]; exact hs
      rw [e1, zero_add]
      ext z; simp only [mem_insert, mem_singleton]; tauto
    · exact ⟨0, a', by rw [zero_add, ← hs]⟩
    · refine ⟨0, b', ?_⟩
      rw [zero_add, ← hs]
      ext z; simp only [mem_insert, mem_singleton]; tauto
  have hc : c ≠ 0 := by
    have := (ne_of_card_eq_three (p := t) (q := t + c) (r := t + c + c) (hB ▸ hBc)).1
    exact fun hh => this (by rw [hh, add_zero])
  -- and two chords of the same shape along a line are affinely equivalent
  refine affineEquiv_of_nerveIso_of_same_shape e h {0, 1, 2} (by simp) (by simp) (t := t) ha hc
    ?_ ?_
  · have e2 : ((2 : ℕ) : ZMod n) * a = a + a := by push_cast; ring
    rw [image_insert, image_insert, image_singleton, Nat.cast_zero, zero_mul, Nat.cast_one,
      one_mul, e2]
  · have e0 : t + ((0 : ℕ) : ZMod n) * c = t := by push_cast; ring
    have e1 : t + ((1 : ℕ) : ZMod n) * c = t + c := by push_cast; ring
    have e2 : t + ((2 : ℕ) : ZMod n) * c = t + c + c := by push_cast; ring
    rw [hB, image_insert, image_insert, image_singleton, e0, e1, e2]

/-- The triad theorem for three equally spaced notes, case `3a = 0`: the triad divides the note
clock in three, every chord of its cover is repeated three times, and the nerve forces the same
on the second triad. -/
theorem affineEquiv_of_nerveIso_equallySpaced_of_eq {a a' b' : ZMod n} (ha : a ≠ 0)
    (h3 : a + a + a = 0) (e : Equiv.Perm (ZMod n))
    (h : ∀ s : Finset (ZMod n),
      IsFace {0, a, a + a} s ↔ IsFace {0, a', b'} (s.map e.toEmbedding)) :
    AffineEquiv ({0, a, a + a} : Finset (ZMod n)) {0, a', b'} := by
  have h2 : a + a ≠ 0 := fun hh => ha (by linear_combination h3 - hh)
  have hAc : ({0, a, a + a} : Finset (ZMod n)).card = 3 :=
    card_eq_three.mpr ⟨0, a, a + a, ha.symm, h2.symm, fun hh => ha (by simpa using hh), rfl⟩
  have hBc : ({0, a', b'} : Finset (ZMod n)).card = 3 := card_triad_of_nerveIso hAc e h
  obtain ⟨ha'0, hb'0, hab'⟩ := ne_of_card_eq_three hBc
  -- every chord through the degree `0` is the triad itself
  have hT : ∀ s ∈ ({0, a, a + a} : Finset (ZMod n)),
      ({0, a, a + a} : Finset (ZMod n)).image (s - ·) = {0, a, a + a} := by
    intro s hs
    have e1 : (0 : ZMod n) - a = a + a := by linear_combination -h3
    have e2 : (0 : ZMod n) - (a + a) = a := by linear_combination -h3
    have e3 : a - (a + a) = a + a := by linear_combination -h3
    have e4 : a + a - a = a := by ring
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;>
      rw [image_insert, image_insert, image_singleton] <;>
      simp only [sub_zero, sub_self, e1, e2, e3, e4] <;>
      (ext z; simp only [mem_insert, mem_singleton]; tauto)
  -- so every chord of the second cover through the degree `e 0` is the same set
  have hC : ∀ y, e 0 ∈ ({0, a', b'} : Finset (ZMod n)).image (y - ·) →
      ({0, a', b'} : Finset (ZMod n)).image (y - ·) =
        ({0, a, a + a} : Finset (ZMod n)).map e.toEmbedding := by
    intro y hy
    obtain ⟨x, hx⟩ := blocks_of_nerveIso_symm (hAc.trans hBc.symm) e h y
    rw [← hx] at hy ⊢
    obtain ⟨z, hz, hze⟩ := mem_map.mp hy
    have hz0 : z = 0 := e.injective hze
    rw [hz0] at hz
    obtain ⟨s, hs, hsx⟩ := mem_image.mp hz
    have hxs : x = s := by linear_combination hsx
    rw [hxs, hT s hs]
  have c0 := hC (e 0 + 0) (mem_image.mpr ⟨0, by simp, by ring⟩)
  have ca := hC (e 0 + a') (mem_image.mpr ⟨a', by simp, by ring⟩)
  -- hence the second triad is unchanged by a move of `a'`
  have hmove : ∀ p ∈ ({0, a', b'} : Finset (ZMod n)), p - a' ∈ ({0, a', b'} : Finset (ZMod n)) := by
    intro p hp
    have hm : e 0 + a' - p ∈ ({0, a', b'} : Finset (ZMod n)).image (e 0 + a' - ·) :=
      mem_image_of_mem _ hp
    rw [ca, ← c0] at hm
    obtain ⟨q, hq, hqe⟩ := mem_image.mp hm
    have : p - a' = q := by linear_combination hqe
    rw [this]; exact hq
  have m1 := hmove 0 (by simp)
  have m2 := hmove b' (by simp)
  simp only [mem_insert, mem_singleton] at m1 m2
  have hb' : b' = a' + a' := by grind
  have h3' : a' + a' + a' = 0 := by grind
  -- `a` and `a'` both have order 3
  have o1 : addOrderOf a = 3 :=
    addOrderOf_eq_prime (by rw [nsmul_eq_mul]; push_cast; linear_combination h3) ha
  have o2 : addOrderOf a' = 3 :=
    addOrderOf_eq_prime (by rw [nsmul_eq_mul]; push_cast; linear_combination h3') ha'0.symm
  obtain ⟨u, v, huv, huc⟩ := exists_unit_mul_eq a a' (fun k => by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← addOrderOf_dvd_iff_nsmul_eq_zero,
      ← addOrderOf_dvd_iff_nsmul_eq_zero, o1, o2])
  refine ⟨u, v, 0, huv, ?_⟩
  rw [hb', image_insert, image_insert, image_singleton]
  have e1 : u * 0 + 0 = (0 : ZMod n) := by ring
  have e2 : u * a + 0 = a' := by rw [← huc]; ring
  have e3 : u * (a + a) + 0 = a' + a' := by rw [← huc]; ring
  rw [e1, e2, e3]

/-- **The triad theorem for three equally spaced notes.** If the nerve of `{0, a, 2a}` is
isomorphic to the nerve of `{0, a', b'}`, an affine map with invertible slope sends the first
triad onto the second. -/
theorem affineEquiv_of_nerveIso_equallySpaced {a a' b' : ZMod n} (ha : a ≠ 0) (h2 : a + a ≠ 0)
    (e : Equiv.Perm (ZMod n))
    (h : ∀ s : Finset (ZMod n),
      IsFace {0, a, a + a} s ↔ IsFace {0, a', b'} (s.map e.toEmbedding)) :
    AffineEquiv ({0, a, a + a} : Finset (ZMod n)) {0, a', b'} := by
  by_cases h3 : a + a + a = 0
  · exact affineEquiv_of_nerveIso_equallySpaced_of_eq ha h3 e h
  · exact affineEquiv_of_nerveIso_equallySpaced_of_ne ha h2 h3 e h

/-- On 12 notes: the chromatic cluster `{0, 1, 2}`, the whole-tone triad `{0, 2, 4}`, the
diminished triad `{0, 3, 6}` and the augmented triad `{0, 4, 8}` are each determined, up to affine
maps, by the nerve of their cover among all triads. -/
theorem affineEquiv_of_nerveIso_twelve {a' b' : ZMod 12} (e : Equiv.Perm (ZMod 12)) :
    ((∀ s : Finset (ZMod 12), IsFace {0, 1, 2} s ↔ IsFace {0, a', b'} (s.map e.toEmbedding)) →
      AffineEquiv ({0, 1, 2} : Finset (ZMod 12)) {0, a', b'}) ∧
    ((∀ s : Finset (ZMod 12), IsFace {0, 2, 4} s ↔ IsFace {0, a', b'} (s.map e.toEmbedding)) →
      AffineEquiv ({0, 2, 4} : Finset (ZMod 12)) {0, a', b'}) ∧
    ((∀ s : Finset (ZMod 12), IsFace {0, 3, 6} s ↔ IsFace {0, a', b'} (s.map e.toEmbedding)) →
      AffineEquiv ({0, 3, 6} : Finset (ZMod 12)) {0, a', b'}) ∧
    ((∀ s : Finset (ZMod 12), IsFace {0, 4, 8} s ↔ IsFace {0, a', b'} (s.map e.toEmbedding)) →
      AffineEquiv ({0, 4, 8} : Finset (ZMod 12)) {0, a', b'}) :=
  ⟨fun h => affineEquiv_of_nerveIso_equallySpaced (a := 1) (by decide) (by decide) e h,
    fun h => affineEquiv_of_nerveIso_equallySpaced (a := 2) (by decide) (by decide) e h,
    fun h => affineEquiv_of_nerveIso_equallySpaced (a := 3) (by decide) (by decide) e h,
    fun h => affineEquiv_of_nerveIso_equallySpaced (a := 4) (by decide) (by decide) e h⟩

end OrbitCover
