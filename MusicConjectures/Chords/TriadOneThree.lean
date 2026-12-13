module

public import MusicConjectures.Chords.TriadEquallySpaced

/-!
# The triad theorem for the shape `{0, a, 3a}`

The triad `{0, a, 3a}` is not in general position when `a` has order at least 7: its Tonnetz is
wound so tightly that the lattice vector `(3, -1)`, of squared length 7, comes back to the start.
Every chord of the cover still meets six chords, but the chords `x` and `x + a` have four common
neighbours instead of two.

* `sevenVectors`, `hex_extra`, `common_or_seven` : in a triad whose six directions are different,
  two chords that meet have the two common neighbours of the lattice, at most one more (the
  opposite of the step between them), unless a lattice vector of squared length 7 is wound onto
  zero.
* `shape_of_seven` : a triad with such a vector has the shape `{t, t + c, t + 3c}`.
* `affineEquiv_of_nerveIso_oneThree` : **if the nerve of `{0, a, 3a}`, with `a` of order at least
  7, is isomorphic to the nerve of a triad, the two triads are affinely equivalent.**

For `a` of order less than 7 the triad `{0, a, 3a}` is equally spaced (orders 4 and 5,
`TriadEquallySpaced`) or contains half the note clock (order 6).

With `TriadRigidity` and `TriadEquallySpaced` this covers every triad on a number of degrees
prime to 6. The family is part of the theorem of D. Wiedemann and M. E. Zieve ("Equivalence of
sparse circulants: the bipartite Ádám problem", arXiv:0706.1567, Theorem 1.1, p. 2).
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ}

/-- The lattice vectors of squared length 7. -/
def sevenVectors : Finset (ℤ × ℤ) :=
  {(2, 1), (1, 2), (3, -1), (-1, 3), (3, -2), (-2, 3),
    (-2, -1), (-1, -2), (-3, 1), (1, -3), (-3, 2), (2, -3)}

/-- For unit vectors `z`, `u₁`, `u₂`, the vector `u₁ - z - u₂` is zero (then `u₁` is a sixth of
a turn from `z`), or a unit vector, or the difference of two different unit vectors, or of
squared length 7, or else `u₁ = -z`. -/
theorem hex_extra : ∀ z ∈ hexUnits, ∀ u₁ ∈ hexUnits, ∀ u₂ ∈ hexUnits,
    u₁ = turn z ∨ u₁ = turnBack z ∨ u₁ = -z ∨ u₁ - z - u₂ ∈ hexUnits ∨
      (∃ p ∈ hexUnits, ∃ q ∈ hexUnits, p ≠ q ∧ u₁ - z - u₂ = p - q) ∨
      u₁ - z - u₂ ∈ sevenVectors := by
  decide +kernel

/-- In a triad whose six directions are different and not zero, a chord that meets both the
chord `y` and the chord one unit `z` away is a sixth of a turn from `z`, either way, or opposite
to `z`, unless a lattice vector of squared length 7 is wound onto zero. -/
theorem common_or_seven {a' b' : ZMod n} (hnz : ∀ u ∈ hexUnits, lat a' b' u ≠ 0)
    (hinj : Set.InjOn (lat a' b') hexUnits) {y r : ZMod n} {z : ℤ × ℤ} (hz : z ∈ hexUnits)
    (h1 : Meet {0, a', b'} y r) (h2 : Meet {0, a', b'} (y + lat a' b' z) r) :
    r = y + lat a' b' (turn z) ∨ r = y + lat a' b' (turnBack z) ∨ r = y + lat a' b' (-z) ∨
      ∃ v ∈ sevenVectors, lat a' b' v = 0 := by
  obtain ⟨-, u₁, hu₁, e₁⟩ := (meet_triad_iff a' b' _ _).mp h1
  obtain ⟨-, u₂, hu₂, e₂⟩ := (meet_triad_iff a' b' _ _).mp h2
  have h0 : lat a' b' (u₁ - z - u₂) = 0 := by
    rw [lat_sub, lat_sub]; linear_combination e₁ - e₂
  have hr : r = y + lat a' b' u₁ := by rw [e₁]; ring
  rcases hex_extra z hz u₁ hu₁ u₂ hu₂ with hh | hh | hh | hh | ⟨p, hp, q, hq, hpq, hv⟩ | hh
  · left; rw [hr, hh]
  · right; left; rw [hr, hh]
  · right; right; left; rw [hr, hh]
  · exact absurd h0 (hnz _ hh)
  · rw [hv, lat_sub] at h0
    exact absurd (hinj hp hq (sub_eq_zero.mp h0)) hpq
  · exact Or.inr (Or.inr (Or.inr ⟨_, hh, h0⟩))

/-- A triad with a lattice vector of squared length 7 wound onto zero has the shape
`{t, t + c, t + 3c}`. -/
theorem shape_of_seven {a' b' : ZMod n} (hv : ∃ v ∈ sevenVectors, lat a' b' v = 0) :
    ∃ t c : ZMod n, ({0, a', b'} : Finset (ZMod n)) = {t, t + c, t + c + c + c} := by
  have R : a' + a' + b' = 0 ∨ a' + b' + b' = 0 ∨ b' = a' + a' + a' ∨ a' = b' + b' + b' ∨
      a' + a' + a' = b' + b' ∨ b' + b' + b' = a' + a' := by
    obtain ⟨v, hv, h0⟩ := hv
    simp only [sevenVectors, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [lat] at h0 <;> push_cast at h0
    · exact Or.inl (by linear_combination h0)
    · exact Or.inr (Or.inl (by linear_combination h0))
    · exact Or.inr (Or.inr (Or.inl (by linear_combination -h0)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination -h0))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination h0)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linear_combination h0)))))
    · exact Or.inl (by linear_combination -h0)
    · exact Or.inr (Or.inl (by linear_combination -h0))
    · exact Or.inr (Or.inr (Or.inl (by linear_combination h0)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination h0))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination -h0)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linear_combination -h0)))))
  rcases R with hh | hh | hh | hh | hh | hh
  · refine ⟨a', -a', ?_⟩
    have e1 : a' + -a' = 0 := by ring
    have e2 : a' + -a' + -a' + -a' = b' := by linear_combination -hh
    rw [e2, e1]; ext z; simp only [mem_insert, mem_singleton]; tauto
  · refine ⟨b', -b', ?_⟩
    have e1 : b' + -b' = 0 := by ring
    have e2 : b' + -b' + -b' + -b' = a' := by linear_combination -hh
    rw [e2, e1]; ext z; simp only [mem_insert, mem_singleton]; tauto
  · exact ⟨0, a', by rw [zero_add, ← hh]⟩
  · refine ⟨0, b', ?_⟩
    rw [zero_add, ← hh]; ext z; simp only [mem_insert, mem_singleton]; tauto
  · refine ⟨b', a' - b', ?_⟩
    have e1 : b' + (a' - b') = a' := by ring
    have e2 : b' + (a' - b') + (a' - b') + (a' - b') = 0 := by linear_combination hh
    rw [e2, e1]; ext z; simp only [mem_insert, mem_singleton]; tauto
  · refine ⟨a', b' - a', ?_⟩
    have e1 : a' + (b' - a') = b' := by ring
    have e2 : a' + (b' - a') + (b' - a') + (b' - a') = 0 := by linear_combination hh
    rw [e2, e1]; ext z; simp only [mem_insert, mem_singleton]; tauto

theorem pigeon_four {α : Type*} {c₁ c₂ c₃ t₁ t₂ t₃ t₄ : α} (h₁ : t₁ = c₁ ∨ t₁ = c₂ ∨ t₁ = c₃)
    (h₂ : t₂ = c₁ ∨ t₂ = c₂ ∨ t₂ = c₃) (h₃ : t₃ = c₁ ∨ t₃ = c₂ ∨ t₃ = c₃)
    (h₄ : t₄ = c₁ ∨ t₄ = c₂ ∨ t₄ = c₃) :
    t₁ = t₂ ∨ t₁ = t₃ ∨ t₁ = t₄ ∨ t₂ = t₃ ∨ t₂ = t₄ ∨ t₃ = t₄ := by
  rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ <;>
    rcases h₃ with h₃ | h₃ | h₃ <;> rcases h₄ with h₄ | h₄ | h₄ <;> simp [h₁, h₂, h₃, h₄]

/-- The directions of `{0, a, 3a}` are `±a`, `±2a`, `±3a`: the unit vector `u` goes to
`(u.1 + 3 u.2) a`, and these six numbers and their differences are at most 6 in size. -/
theorem hex_oneThree : (∀ u ∈ hexUnits, ∃ m ∈ Icc (1 : ℕ) 6,
      u.1 + 3 * u.2 = (m : ℤ) ∨ u.1 + 3 * u.2 = -(m : ℤ)) ∧
    ∀ u ∈ hexUnits, ∀ w ∈ hexUnits, u ≠ w → ∃ m ∈ Icc (1 : ℕ) 6,
      (u.1 + 3 * u.2) - (w.1 + 3 * w.2) = (m : ℤ) ∨
        (u.1 + 3 * u.2) - (w.1 + 3 * w.2) = -(m : ℤ) := by
  decide +kernel

variable [NeZero n]

/-- If the six directions of a triad are different and not zero, every chord of its cover has six
neighbours. -/
theorem card_nbrs_of_injOn {a b : ZMod n} (hnz : ∀ u ∈ hexUnits, lat a b u ≠ 0)
    (hinj : Set.InjOn (lat a b) hexUnits) (x : ZMod n) : (nbrs {0, a, b} x).card = 6 := by
  have : nbrs {0, a, b} x = hexUnits.image fun u => x + lat a b u := by
    ext y
    simp only [nbrs, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hy
      obtain ⟨-, u, hu, hlat⟩ := (meet_triad_iff a b x y).mp hy
      exact ⟨u, hu, by rw [hlat]; ring⟩
    · rintro ⟨u, hu, rfl⟩
      exact meet_of_unit hnz hu (by ring)
  rw [this, card_image_of_injOn, card_hexUnits]
  intro u hu w hw huw
  exact hinj hu hw (add_left_cancel huw)

/-- **The triad theorem for the shape `{0, a, 3a}`.** If the nerve of `{0, a, 3a}`, where no
multiple `k a` with `1 ≤ k ≤ 6` is zero, is isomorphic to the nerve of `{0, a', b'}`, an affine
map with invertible slope sends the first triad onto the second. -/
theorem affineEquiv_of_nerveIso_oneThree {a a' b' : ZMod n}
    (hord : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → (k : ZMod n) * a ≠ 0) (e : Equiv.Perm (ZMod n))
    (h : ∀ s : Finset (ZMod n),
      IsFace {0, a, a + a + a} s ↔ IsFace {0, a', b'} (s.map e.toEmbedding)) :
    AffineEquiv ({0, a, a + a + a} : Finset (ZMod n)) {0, a', b'} := by
  have k1 : a ≠ 0 := fun hh => hord 1 (by norm_num) (by norm_num) (by push_cast; linear_combination hh)
  have k2 : a + a ≠ 0 := fun hh =>
    hord 2 (by norm_num) (by norm_num) (by push_cast; linear_combination hh)
  have k3 : a + a + a ≠ 0 := fun hh =>
    hord 3 (by norm_num) (by norm_num) (by push_cast; linear_combination hh)
  have k4 : a + a + a + a ≠ 0 := fun hh =>
    hord 4 (by norm_num) (by norm_num) (by push_cast; linear_combination hh)
  have k5 : a + a + a + a + a ≠ 0 := fun hh =>
    hord 5 (by norm_num) (by norm_num) (by push_cast; linear_combination hh)
  -- the six directions of the first triad
  have hlat : ∀ u : ℤ × ℤ, lat a (a + a + a) u = ((u.1 + 3 * u.2 : ℤ) : ZMod n) * a := by
    intro u; simp only [lat]; push_cast; ring
  have hm : ∀ m ∈ Icc (1 : ℕ) 6, ∀ k : ℤ, k = (m : ℤ) ∨ k = -(m : ℤ) → (k : ZMod n) * a ≠ 0 := by
    intro m hm k hk hh
    obtain ⟨hm1, hm6⟩ := mem_Icc.mp hm
    rcases hk with rfl | rfl
    · exact hord m hm1 hm6 (by push_cast at hh; exact hh)
    · exact hord m hm1 hm6 (by push_cast at hh; linear_combination -hh)
  have hnz : ∀ u ∈ hexUnits, lat a (a + a + a) u ≠ 0 := by
    intro u hu
    obtain ⟨m, hm', hk⟩ := hex_oneThree.1 u hu
    rw [hlat]; exact hm m hm' _ hk
  have hinj : Set.InjOn (lat a (a + a + a)) hexUnits := by
    intro u hu w hw huw
    by_contra hne
    obtain ⟨m, hm', hk⟩ := hex_oneThree.2 u hu w hw hne
    refine hm m hm' _ hk ?_
    rw [hlat, hlat] at huw
    push_cast at huw ⊢
    linear_combination huw
  -- so the second triad has six different directions too
  have hc : (nbrs {0, a', b'} (e 0)).card = 6 := by
    rw [← NerveIso.nbrs_map e h, card_map, card_nbrs_of_injOn hnz hinj]
  obtain ⟨hnz', hinj'⟩ := hex_of_card_nbrs (e 0) hc
  -- the chords `0` and `a` have four common neighbours
  have m0a : Meet {0, a, a + a + a} 0 a := meet_of_unit hnz (v := (1, 0)) (by decide)
    (by simp only [lat]; push_cast; ring)
  have c1 : Meet {0, a, a + a + a} 0 (-(a + a)) ∧ Meet {0, a, a + a + a} a (-(a + a)) :=
    ⟨meet_of_unit hnz (v := (1, -1)) (by decide) (by simp only [lat]; push_cast; ring),
      meet_of_unit hnz (v := (0, -1)) (by decide) (by simp only [lat]; push_cast; ring)⟩
  have c2 : Meet {0, a, a + a + a} 0 (-a) ∧ Meet {0, a, a + a + a} a (-a) :=
    ⟨meet_of_unit hnz (v := (-1, 0)) (by decide) (by simp only [lat]; push_cast; ring),
      meet_of_unit hnz (v := (1, -1)) (by decide) (by simp only [lat]; push_cast; ring)⟩
  have c3 : Meet {0, a, a + a + a} 0 (a + a) ∧ Meet {0, a, a + a + a} a (a + a) :=
    ⟨meet_of_unit hnz (v := (-1, 1)) (by decide) (by simp only [lat]; push_cast; ring),
      meet_of_unit hnz (v := (1, 0)) (by decide) (by simp only [lat]; push_cast; ring)⟩
  have c4 : Meet {0, a, a + a + a} 0 (a + a + a) ∧ Meet {0, a, a + a + a} a (a + a + a) :=
    ⟨meet_of_unit hnz (v := (0, 1)) (by decide) (by simp only [lat]; push_cast; ring),
      meet_of_unit hnz (v := (-1, 1)) (by decide) (by simp only [lat]; push_cast; ring)⟩
  obtain ⟨-, z, hz, ez⟩ := (meet_triad_iff a' b' _ _).mp ((NerveIso.meet_iff e h _ _).mp m0a)
  have hea : e a = e 0 + lat a' b' z := by rw [ez]; ring
  have tr : ∀ s, Meet {0, a, a + a + a} 0 s ∧ Meet {0, a, a + a + a} a s →
      e s = e 0 + lat a' b' (turn z) ∨ e s = e 0 + lat a' b' (turnBack z) ∨
        e s = e 0 + lat a' b' (-z) ∨ ∃ v ∈ sevenVectors, lat a' b' v = 0 := by
    intro s hs
    refine common_or_seven hnz' hinj' hz ((NerveIso.meet_iff e h _ _).mp hs.1) ?_
    rw [← hea]; exact (NerveIso.meet_iff e h _ _).mp hs.2
  -- so the second triad has a short vector of squared length 7
  have hseven : ∃ v ∈ sevenVectors, lat a' b' v = 0 := by
    by_contra hno
    have t1 := (tr _ c1).imp_right fun x => x.imp_right fun x => x.resolve_right hno
    have t2 := (tr _ c2).imp_right fun x => x.imp_right fun x => x.resolve_right hno
    have t3 := (tr _ c3).imp_right fun x => x.imp_right fun x => x.resolve_right hno
    have t4 := (tr _ c4).imp_right fun x => x.imp_right fun x => x.resolve_right hno
    rcases pigeon_four t1 t2 t3 t4 with hh | hh | hh | hh | hh | hh <;>
      have hh := e.injective hh
    · exact k1 (by linear_combination -hh)
    · exact k4 (by linear_combination -hh)
    · exact k5 (by linear_combination -hh)
    · exact k3 (by linear_combination -hh)
    · exact k4 (by linear_combination -hh)
    · exact k1 (by linear_combination -hh)
  obtain ⟨t, c, hB⟩ := shape_of_seven hseven
  -- and two chords of the same shape along a line are affinely equivalent
  have hAc : ({0, a, a + a + a} : Finset (ZMod n)).card = 3 :=
    card_eq_three.mpr ⟨0, a, a + a + a, k1.symm, k3.symm,
      fun hh => k2 (by linear_combination -hh), rfl⟩
  have hBc : ({0, a', b'} : Finset (ZMod n)).card = 3 := card_triad_of_nerveIso hAc e h
  have hc0 : c ≠ 0 := by
    have := (ne_of_card_eq_three (p := t) (q := t + c) (r := t + c + c + c) (hB ▸ hBc)).1
    exact fun hh => this (by rw [hh, add_zero])
  refine affineEquiv_of_nerveIso_of_same_shape e h {0, 1, 3} (by simp) (by simp) (t := t) k1 hc0
    ?_ ?_
  · have e3 : ((3 : ℕ) : ZMod n) * a = a + a + a := by push_cast; ring
    rw [image_insert, image_insert, image_singleton, Nat.cast_zero, zero_mul, Nat.cast_one,
      one_mul, e3]
  · have e0 : t + ((0 : ℕ) : ZMod n) * c = t := by push_cast; ring
    have e1 : t + ((1 : ℕ) : ZMod n) * c = t + c := by push_cast; ring
    have e3 : t + ((3 : ℕ) : ZMod n) * c = t + c + c + c := by push_cast; ring
    rw [hB, image_insert, image_insert, image_singleton, e0, e1, e3]

/-- On 12 notes: `{0, 1, 3}` is determined, up to affine maps, by the nerve of its cover among
all triads. -/
theorem affineEquiv_of_nerveIso_oneThree_twelve {a' b' : ZMod 12} (e : Equiv.Perm (ZMod 12))
    (h : ∀ s : Finset (ZMod 12), IsFace {0, 1, 3} s ↔ IsFace {0, a', b'} (s.map e.toEmbedding)) :
    AffineEquiv ({0, 1, 3} : Finset (ZMod 12)) {0, a', b'} :=
  affineEquiv_of_nerveIso_oneThree (a := 1) (by decide) e h

end OrbitCover
