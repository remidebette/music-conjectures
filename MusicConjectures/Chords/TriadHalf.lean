module

public import MusicConjectures.Chords.TriadTheorem

/-!
# The triad theorem for triads with two notes half the note clock apart

On an even number of degrees write `h` for half the note clock. A triad `{0, h, b}` is not in
general position: the chords `x` and `x + h` of its cover share two degrees.

* `two_shifts_strong`, `exists_third` : if two different chords of the cover of a triad `B` share
  two degrees, then `B` is equally spaced or contains two notes half the note clock apart.
* `half_mem_zmultiples` : `h` is a multiple of `b` or of `b + h`; so the triad can be written
  with a third note `b` whose multiples reach `h`, and then lies on the line of `b`.
* `affineEquiv_of_nerveIso_half` : **if the nerve of a triad with two notes half the note clock
  apart is isomorphic to the nerve of a triad, the two triads are affinely equivalent.**
* `affineEquiv_of_nerveIso_oneThree_any` : the shape `{t, t + c, t + 3c}` on any number of
  degrees.
* `triadNerveConverse_of_not_three_dvd` : **the triad theorem on every number of degrees not
  divisible by 3.**

The proof for `{0, h, b}`: the nerve shows that the second triad is equally spaced (then
`TriadEquallySpaced` applies to it) or also contains `h`. In the second case both triads lie on
a line, the chords reached from one chord are those of its class modulo `b`, so the two third
notes have the same order and differ by an invertible factor, which keeps `h`.

This is part of the theorem of D. Wiedemann and M. E. Zieve ("Equivalence of sparse circulants:
the bipartite Ádám problem", arXiv:0706.1567, Theorem 1.1, p. 2). The last family, triads
with two notes a third of the note clock apart, is in `TriadThird`, with the theorem on every
number of degrees.
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ}

/-- If two notes of a triad are again in the triad after a move by `d ≠ 0`, then the three notes
are equally spaced, or `d` is half the note clock and exchanges the two notes. -/
theorem two_shifts_strong {a' b' d : ZMod n} (ha : a' ≠ 0) (hb : b' ≠ 0) (hab : a' ≠ b')
    (hd : d ≠ 0) {p₁ p₂ : ZMod n} (hp : p₁ ≠ p₂) (h₁ : p₁ ∈ ({0, a', b'} : Finset (ZMod n)))
    (h₂ : p₂ ∈ ({0, a', b'} : Finset (ZMod n)))
    (h₁' : p₁ + d ∈ ({0, a', b'} : Finset (ZMod n)))
    (h₂' : p₂ + d ∈ ({0, a', b'} : Finset (ZMod n))) :
    (a' + b' = 0 ∨ b' = a' + a' ∨ a' = b' + b') ∨ (d + d = 0 ∧ p₁ + d = p₂) := by
  simp only [mem_insert, mem_singleton] at h₁ h₂ h₁' h₂'
  rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ <;>
    rcases h₁' with h₁' | h₁' | h₁' <;> rcases h₂' with h₂' | h₂' | h₂' <;> grind

/-- A set of three notes is two of its notes and a third one. -/
theorem exists_third {S : Finset (ZMod n)} (hS : S.card = 3) {p p' : ZMod n} (hp : p ∈ S)
    (hp' : p' ∈ S) (hne : p ≠ p') : ∃ q, S = {p, p', q} := by
  have hc : ((S.erase p).erase p').card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hp'⟩), card_erase_of_mem hp, hS]
  obtain ⟨q, hq⟩ := card_eq_one.mp hc
  refine ⟨q, ?_⟩
  ext w
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hw
    by_cases h1 : w = p
    · exact Or.inl h1
    by_cases h2 : w = p'
    · exact Or.inr (Or.inl h2)
    have : w ∈ (S.erase p).erase p' := mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hw⟩⟩
    rw [hq] at this
    exact Or.inr (Or.inr (mem_singleton.mp this))
  · rintro (rfl | rfl | rfl)
    · exact hp
    · exact hp'
    · have : w ∈ (S.erase p).erase p' := by rw [hq]; exact mem_singleton_self w
      exact (mem_erase.mp (mem_erase.mp this).2).2

variable [NeZero n]

/-- Half the note clock is a multiple of `b` or of `b + h`. -/
theorem half_mem_zmultiples {h b : ZMod n} (hh0 : h ≠ 0) (hh : h + h = 0) :
    h ∈ AddSubgroup.zmultiples b ∨ h ∈ AddSubgroup.zmultiples (b + h) := by
  have hpos : 0 < addOrderOf b := addOrderOf_pos b
  rcases Nat.even_or_odd (addOrderOf b) with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    have hx : k • b + k • b = 0 := by
      have := addOrderOf_nsmul_eq_zero b
      rw [hk, add_nsmul] at this
      exact this
    have hx0 : k • b ≠ 0 := by
      intro h0
      have hdvd : addOrderOf b ∣ k := addOrderOf_dvd_of_nsmul_eq_zero h0
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    rw [← eq_of_add_self_eq_zero hx hh hx0 hh0]
    exact nsmul_mem (AddSubgroup.mem_zmultiples b) k
  · right
    have e1 : ((addOrderOf b : ℕ) : ZMod n) * b = 0 := by
      rw [← nsmul_eq_mul]; exact addOrderOf_nsmul_eq_zero b
    rw [hk] at e1
    push_cast at e1
    have e2 : ((2 * k + 1 : ℕ) : ZMod n) * (b + h) = h := by
      push_cast; linear_combination e1 + (k : ZMod n) * hh
    have hm : (2 * k + 1) • (b + h) ∈ AddSubgroup.zmultiples (b + h) :=
      nsmul_mem (AddSubgroup.mem_zmultiples (b + h)) (2 * k + 1)
    rw [nsmul_eq_mul, e2] at hm
    exact hm

/-- A triad `{0, h, b}` can be written with a third note whose multiples reach `h`. -/
theorem exists_half_normal {h b : ZMod n} (hh0 : h ≠ 0) (hh : h + h = 0)
    (hA : ({0, h, b} : Finset (ZMod n)).card = 3) :
    ∃ b₁ : ZMod n, AffineEquiv ({0, h, b} : Finset (ZMod n)) {0, h, b₁} ∧
      ({0, h, b₁} : Finset (ZMod n)).card = 3 ∧ h ∈ AddSubgroup.zmultiples b₁ := by
  obtain ⟨-, h2, h3⟩ := ne_of_card_eq_three hA
  rcases half_mem_zmultiples (b := b) hh0 hh with hm | hm
  · exact ⟨b, AffineEquiv.refl _, hA, hm⟩
  · refine ⟨b + h, ⟨1, 1, h, one_mul 1, ?_⟩, ?_, hm⟩
    · have e1 : 1 * 0 + h = h := by ring
      have e2 : 1 * h + h = 0 := by linear_combination hh
      have e3 : 1 * b + h = b + h := by ring
      rw [image_insert, image_insert, image_singleton, e1, e2, e3]
      ext z; simp only [mem_insert, mem_singleton]; tauto
    · exact card_eq_three.mpr ⟨0, h, b + h, hh0.symm,
        fun h0 => h3 (by linear_combination h0 + hh),
        fun h0 => h2 (by linear_combination h0), rfl⟩

/-- The case where both triads are written `{0, h, b}` and `{0, h, c}` with `h` a multiple of
`b` and of `c`. -/
theorem affineEquiv_of_nerveIso_half_core {h b c : ZMod n} (hh0 : h ≠ 0) (hh : h + h = 0)
    (hA : ({0, h, b} : Finset (ZMod n)).card = 3) (hB : ({0, h, c} : Finset (ZMod n)).card = 3)
    (hb : h ∈ AddSubgroup.zmultiples b) (hc : h ∈ AddSubgroup.zmultiples c)
    (hN : NerveIso ({0, h, b} : Finset (ZMod n)) {0, h, c}) :
    AffineEquiv ({0, h, b} : Finset (ZMod n)) {0, h, c} := by
  obtain ⟨e, hE⟩ := hN
  obtain ⟨-, hb0, -⟩ := ne_of_card_eq_three hA
  obtain ⟨-, hc0, -⟩ := ne_of_card_eq_three hB
  have steps : ∀ {x : ZMod n}, h ∈ AddSubgroup.zmultiples x → ∀ y z,
      Meet ({0, h, x} : Finset (ZMod n)) y z → z - y ∈ AddSubgroup.zmultiples x := by
    intro x hx y z
    have mem : ∀ s ∈ ({0, h, x} : Finset (ZMod n)), s ∈ AddSubgroup.zmultiples x := by
      intro s hs
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact zero_mem _
      · exact hx
      · exact AddSubgroup.mem_zmultiples _
    rintro ⟨-, p, hp, q, hq, hpq⟩
    rw [← hpq]; exact sub_mem (mem p hp) (mem q hq)
  have meet : ∀ {x : ZMod n}, x ≠ 0 → ∀ y, Meet ({0, h, x} : Finset (ZMod n)) y (y + x) :=
    fun {x} hx y => ⟨fun h0 => hx (by simpa using h0), x, by simp, 0, by simp, by ring⟩
  have le1 : addOrderOf b ≤ addOrderOf c :=
    addOrderOf_le_of_steps e e.injective b c
      fun x => steps hc _ _ ((NerveIso.meet_iff e hE _ _).mp (meet hb0.symm x))
  have le2 : addOrderOf c ≤ addOrderOf b :=
    addOrderOf_le_of_steps e.symm e.symm.injective c b fun y => steps hb _ _
      ((NerveIso.meet_iff e hE _ _).mpr (by
        rw [e.apply_symm_apply, e.apply_symm_apply]; exact meet hc0.symm y))
  have hord : addOrderOf b = addOrderOf c := le_antisymm le1 le2
  obtain ⟨u, v, huv, huc⟩ := exists_unit_mul_eq b c (fun k => by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← addOrderOf_dvd_iff_nsmul_eq_zero,
      ← addOrderOf_dvd_iff_nsmul_eq_zero, hord])
  have uh : u * h = h := eq_of_add_self_eq_zero (by linear_combination u * hh) hh
    (fun h0 => hh0 (by linear_combination v * h0 - h * huv)) hh0
  refine ⟨u, v, 0, huv, ?_⟩
  have e1 : u * 0 + 0 = (0 : ZMod n) := by ring
  have e2 : u * h + 0 = h := by rw [add_zero, uh]
  have e3 : u * b + 0 = c := by rw [add_zero, huc]
  rw [image_insert, image_insert, image_singleton, e1, e2, e3]

/-- **The triad theorem for `{0, h, b}`, `h` half the note clock.** -/
theorem affineEquiv_of_nerveIso_half {h b a' b' : ZMod n} (hh0 : h ≠ 0) (hh : h + h = 0)
    (hA : ({0, h, b} : Finset (ZMod n)).card = 3)
    (hN : NerveIso ({0, h, b} : Finset (ZMod n)) {0, a', b'}) :
    AffineEquiv ({0, h, b} : Finset (ZMod n)) {0, a', b'} := by
  obtain ⟨e, hE⟩ := id hN
  have hBc : ({0, a', b'} : Finset (ZMod n)).card = 3 := card_triad_of_nerveIso hA e hE
  obtain ⟨ha'0, hb'0, hab'⟩ := ne_of_card_eq_three hBc
  obtain ⟨-, h2, h3⟩ := ne_of_card_eq_three hA
  have nh : -h = h := by linear_combination -hh
  -- the chords `0` and `h` of the first cover share the degrees `0` and `h`
  choose Y hY using blocks_of_nerveIso (hA.trans hBc.symm) e hE
  have key : ∀ x s, s ∈ ({0, h, b} : Finset (ZMod n)) →
      Y x - e (x - s) ∈ ({0, a', b'} : Finset (ZMod n)) := by
    intro x s hs
    have hm : e (x - s) ∈ (({0, h, b} : Finset (ZMod n)).image (x - ·)).map e.toEmbedding :=
      mem_map_of_mem _ (mem_image_of_mem _ hs)
    rw [hY x] at hm
    obtain ⟨p, hp, hpe⟩ := mem_image.mp hm
    have : Y x - e (x - s) = p := by rw [← hpe]; ring
    rw [this]; exact hp
  have m0 : (0 : ZMod n) ∈ ({0, h, b} : Finset (ZMod n)) := by simp
  have mh : h ∈ ({0, h, b} : Finset (ZMod n)) := by simp
  have mb : b ∈ ({0, h, b} : Finset (ZMod n)) := by simp
  have k1 : Y 0 - e 0 ∈ ({0, a', b'} : Finset (ZMod n)) := by
    have := key 0 0 m0; rwa [sub_zero] at this
  have k2 : Y 0 - e h ∈ ({0, a', b'} : Finset (ZMod n)) := by
    have := key 0 h mh; rwa [zero_sub, nh] at this
  have k3 : Y h - e 0 ∈ ({0, a', b'} : Finset (ZMod n)) := by
    have := key h h mh; rwa [sub_self] at this
  have k4 : Y h - e h ∈ ({0, a', b'} : Finset (ZMod n)) := by
    have := key h 0 m0; rwa [sub_zero] at this
  have hYne : Y 0 ≠ Y h := by
    intro h0
    have hT : ({0, h, b} : Finset (ZMod n)).image (0 - ·) =
        ({0, h, b} : Finset (ZMod n)).image (h - ·) := by
      have h1 := hY 0
      rw [h0, ← hY h] at h1
      exact map_injective _ h1
    have hm : h - b ∈ ({0, h, b} : Finset (ZMod n)).image (h - ·) := mem_image_of_mem _ mb
    rw [← hT] at hm
    obtain ⟨s, hs, hse⟩ := mem_image.mp hm
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with hs | hs | hs <;> rw [hs] at hse
    · exact h3 (by linear_combination -hse)
    · exact h2 (by linear_combination -hse - hh)
    · exact hh0 (by linear_combination -hse)
  have hsh := two_shifts_strong ha'0.symm hb'0.symm hab' (d := Y h - Y 0)
    (sub_ne_zero.mpr hYne.symm) (p₁ := Y 0 - e 0) (p₂ := Y 0 - e h)
    (fun h0 => hh0 (e.injective (sub_right_injective h0)).symm) k1 k2
    (by have e1 : Y 0 - e 0 + (Y h - Y 0) = Y h - e 0 := by ring
        rw [e1]; exact k3)
    (by have e1 : Y 0 - e h + (Y h - Y 0) = Y h - e h := by ring
        rw [e1]; exact k4)
  rcases hsh with hs | ⟨hdd, hpd⟩
  · -- the second triad is equally spaced: the theorem for that family applies to it
    have hv : ∃ v ∈ threeVectors, lat a' b' v = 0 := by
      rcases hs with hs | hs | hs
      · exact ⟨(1, 1), by decide, by simp only [lat]; push_cast; linear_combination hs⟩
      · exact ⟨(2, -1), by decide, by simp only [lat]; push_cast; linear_combination -hs⟩
      · exact ⟨(-1, 2), by decide, by simp only [lat]; push_cast; linear_combination -hs⟩
    obtain ⟨t, c, hBs⟩ := shape_of_three hv
    exact (affineEquiv_of_nerveIso_progression hBs hBc hN.symm).symm
  · -- the second triad contains two notes half the note clock apart
    have hd : Y h - Y 0 = h :=
      eq_of_add_self_eq_zero hdd hh (sub_ne_zero.mpr hYne.symm) hh0
    rw [hd] at hpd
    obtain ⟨q, hBq⟩ := exists_third hBc k1 (hpd ▸ k2)
      (fun h0 => hh0 (by simpa using h0.symm))
    obtain ⟨q1, q2, q3⟩ := ne_of_card_eq_three (hBq ▸ hBc)
    have hTB : AffineEquiv ({0, h, q - (Y 0 - e 0)} : Finset (ZMod n)) {0, a', b'} := by
      refine ⟨1, 1, Y 0 - e 0, one_mul 1, ?_⟩
      have e1 : 1 * 0 + (Y 0 - e 0) = Y 0 - e 0 := by ring
      have e2 : 1 * h + (Y 0 - e 0) = Y 0 - e 0 + h := by ring
      have e3 : 1 * (q - (Y 0 - e 0)) + (Y 0 - e 0) = q := by ring
      rw [hBq, image_insert, image_insert, image_singleton, e1, e2, e3]
    have hCc : ({0, h, q - (Y 0 - e 0)} : Finset (ZMod n)).card = 3 :=
      card_eq_three.mpr ⟨0, h, q - (Y 0 - e 0), hh0.symm,
        fun h0 => q2 (by linear_combination h0),
        fun h0 => q3 (by linear_combination h0), rfl⟩
    obtain ⟨b₁, hAb, hc1, hm1⟩ := exists_half_normal hh0 hh hA
    obtain ⟨c₁, hCn, hc2, hm2⟩ := exists_half_normal hh0 hh hCc
    have hN₁ : NerveIso ({0, h, b₁} : Finset (ZMod n)) {0, h, c₁} :=
      hAb.symm.nerveIso.trans ((hN.trans hTB.symm.nerveIso).trans hCn.nerveIso)
    exact ((hAb.trans (affineEquiv_of_nerveIso_half_core hh0 hh hc1 hc2 hm1 hm2 hN₁)).trans
      hCn.symm).trans hTB

/-- The same for a triad placed anywhere: it contains `p` and `p + h`. -/
theorem affineEquiv_of_nerveIso_half_pair {A : Finset (ZMod n)} {h p a' b' : ZMod n}
    (hh0 : h ≠ 0) (hh : h + h = 0) (hA : A.card = 3) (hp : p ∈ A) (hp' : p + h ∈ A)
    (hN : NerveIso A {0, a', b'}) : AffineEquiv A {0, a', b'} := by
  obtain ⟨q, hAq⟩ := exists_third hA hp hp' (fun h0 => hh0 (by simpa using h0.symm))
  obtain ⟨-, q2, q3⟩ := ne_of_card_eq_three (hAq ▸ hA)
  have hT : AffineEquiv ({0, h, q - p} : Finset (ZMod n)) A := by
    refine ⟨1, 1, p, one_mul 1, ?_⟩
    have e1 : 1 * 0 + p = p := by ring
    have e2 : 1 * h + p = p + h := by ring
    have e3 : 1 * (q - p) + p = q := by ring
    rw [hAq, image_insert, image_insert, image_singleton, e1, e2, e3]
  have hc : ({0, h, q - p} : Finset (ZMod n)).card = 3 :=
    card_eq_three.mpr ⟨0, h, q - p, hh0.symm, fun h0 => q2 (by linear_combination h0),
      fun h0 => q3 (by linear_combination h0), rfl⟩
  exact hT.symm.trans (affineEquiv_of_nerveIso_half hh0 hh hc (hT.nerveIso.trans hN))

omit [NeZero n] in
/-- A direction of a triad is the step between two of its notes. -/
theorem exists_pair_of_unit (a b : ZMod n) : ∀ u ∈ hexUnits,
    ∃ p ∈ ({0, a, b} : Finset (ZMod n)), p + lat a b u ∈ ({0, a, b} : Finset (ZMod n)) := by
  intro u hu
  simp only [hexUnits, mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨0, by simp, ?_⟩
    have : (0 : ZMod n) + lat a b (1, 0) = a := by simp only [lat]; push_cast; ring
    rw [this]; simp
  · refine ⟨0, by simp, ?_⟩
    have : (0 : ZMod n) + lat a b (0, 1) = b := by simp only [lat]; push_cast; ring
    rw [this]; simp
  · refine ⟨a, by simp, ?_⟩
    have : a + lat a b (-1, 1) = b := by simp only [lat]; push_cast; ring
    rw [this]; simp
  · refine ⟨a, by simp, ?_⟩
    have : a + lat a b (-1, 0) = 0 := by simp only [lat]; push_cast; ring
    rw [this]; simp
  · refine ⟨b, by simp, ?_⟩
    have : b + lat a b (0, -1) = 0 := by simp only [lat]; push_cast; ring
    rw [this]; simp
  · refine ⟨b, by simp, ?_⟩
    have : b + lat a b (1, -1) = a := by simp only [lat]; push_cast; ring
    rw [this]; simp

/-- The triad theorem for the shape `{t, t + c, t + 3c}`, on any number of degrees. -/
theorem affineEquiv_of_nerveIso_oneThree_any {A : Finset (ZMod n)} {t c a' b' : ZMod n}
    (hA : A = {t, t + c, t + c + c + c}) (hAc : A.card = 3) (hN : NerveIso A {0, a', b'}) :
    AffineEquiv A {0, a', b'} := by
  obtain ⟨h1, h2, h3⟩ :=
    ne_of_card_eq_three (p := t) (q := t + c) (r := t + c + c + c) (hA ▸ hAc)
  have hc : c ≠ 0 := fun h0 => h1 (by rw [h0, add_zero])
  have hc3 : c + c + c ≠ 0 := fun h0 => h2 (by linear_combination -h0)
  have hc2 : c + c ≠ 0 := fun h0 => h3 (by linear_combination -h0)
  by_cases h4 : (4 : ZMod n) * c = 0
  · -- `{t + 3c, t + 4c, t + 5c}`: equally spaced
    refine affineEquiv_of_nerveIso_progression (t := t + c + c + c) (c := c) ?_ hAc hN
    have e1 : t + c + c + c + c = t := by linear_combination h4
    rw [hA, e1]; ext z; simp only [mem_insert, mem_singleton]; tauto
  by_cases h5 : (5 : ZMod n) * c = 0
  · -- `{t, t + 3c, t + 6c}`: equally spaced
    refine affineEquiv_of_nerveIso_progression (t := t) (c := c + c + c) ?_ hAc hN
    have e1 : t + (c + c + c) + (c + c + c) = t + c := by linear_combination h5
    have e2 : t + (c + c + c) = t + c + c + c := by ring
    rw [hA, e1, e2]; ext z; simp only [mem_insert, mem_singleton]; tauto
  by_cases h6 : (6 : ZMod n) * c = 0
  · -- `3c` is half the note clock
    refine affineEquiv_of_nerveIso_half_pair (h := c + c + c) (p := t) hc3
      (by linear_combination h6) hAc (by rw [hA]; simp) ?_ hN
    have e2 : t + (c + c + c) = t + c + c + c := by ring
    rw [hA, e2]; simp
  · have hT : AffineEquiv ({0, c, c + c + c} : Finset (ZMod n)) A := by
      refine ⟨1, 1, t, one_mul 1, ?_⟩
      have e1 : 1 * 0 + t = t := by ring
      have e2 : 1 * c + t = t + c := by ring
      have e3 : 1 * (c + c + c) + t = t + c + c + c := by ring
      rw [hA, image_insert, image_insert, image_singleton, e1, e2, e3]
    have hord : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → (k : ZMod n) * c ≠ 0 := by
      intro k hk1 hk6 hk
      interval_cases k <;> push_cast at hk
      · exact hc (by linear_combination hk)
      · exact hc2 (by linear_combination hk)
      · exact hc3 (by linear_combination hk)
      · exact h4 hk
      · exact h5 hk
      · exact h6 hk
    obtain ⟨e, h⟩ := hT.nerveIso.trans hN
    exact hT.symm.trans (affineEquiv_of_nerveIso_oneThree hord e h)

/-- The triad theorem when 3 does not divide the number of degrees, for triads written from
`0`. -/
theorem affineEquiv_of_nerveIso_triad_of_not_three_dvd (h3n : ¬ 3 ∣ n) {a b a' b' : ZMod n}
    (hc : ({0, a, b} : Finset (ZMod n)).card = 3)
    (hN : NerveIso ({0, a, b} : Finset (ZMod n)) {0, a', b'}) :
    AffineEquiv ({0, a, b} : Finset (ZMod n)) {0, a', b'} := by
  have hnz := lat_ne_zero_of_card hc
  by_cases hg : IsGenericTriad a b
  · obtain ⟨e, h⟩ := hN
    exact affineEquiv_of_nerveIso_generic hg e h
  unfold IsGenericTriad at hg
  push Not at hg
  obtain ⟨v, hv, h0, hv0⟩ := hg
  rcases short_cases v hv with hh | hh | hh | ⟨u, hu, rfl⟩ | hh | ⟨u, hu, rfl⟩
  · exact absurd hh hv0
  · exact absurd h0 (hnz v hh)
  · obtain ⟨t, c, hA⟩ := shape_of_three ⟨v, hh, h0⟩
    exact affineEquiv_of_nerveIso_progression hA hc hN
  · rw [lat_add] at h0
    obtain ⟨p, hp, hp'⟩ := exists_pair_of_unit a b u hu
    exact affineEquiv_of_nerveIso_half_pair (hnz u hu) h0 hc hp hp' hN
  · obtain ⟨t, c, hA⟩ := shape_of_seven ⟨v, hh, h0⟩
    exact affineEquiv_of_nerveIso_oneThree_any hA hc hN
  · rw [lat_add, lat_add] at h0
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact absurd (dvd_of_torsion 3 (x := lat a b u) (by push_cast; linear_combination h0)
      (hnz u hu)) h3n

/-- **The triad theorem on every number of degrees not divisible by 3**: two triads with
isomorphic nerves are affinely equivalent. -/
theorem triadNerveConverse_of_not_three_dvd (h3n : ¬ 3 ∣ n) : TriadNerveConverse n := by
  intro A B hA hB hN
  obtain ⟨a, b, hAa, hc⟩ := exists_affineEquiv_zero hA
  obtain ⟨a', b', hBb, -⟩ := exists_affineEquiv_zero hB
  have hN' : NerveIso ({0, a, b} : Finset (ZMod n)) {0, a', b'} :=
    (hAa.symm.nerveIso.trans hN).trans hBb.nerveIso
  exact (hAa.trans (affineEquiv_of_nerveIso_triad_of_not_three_dvd h3n hc hN')).trans hBb.symm

/-- On 12 notes: every triad that contains a tritone, such as `{0, 1, 6}`, is determined, up to
affine maps, by the nerve of its cover among all triads. -/
theorem affineEquiv_of_nerveIso_tritone_twelve {b a' b' : ZMod 12}
    (hA : ({0, 6, b} : Finset (ZMod 12)).card = 3)
    (hN : NerveIso ({0, 6, b} : Finset (ZMod 12)) {0, a', b'}) :
    AffineEquiv ({0, 6, b} : Finset (ZMod 12)) {0, a', b'} :=
  affineEquiv_of_nerveIso_half (by decide) (by decide) hA hN

end OrbitCover
