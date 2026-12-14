module

public import MusicConjectures.Chords.TriadHalf

/-!
# The triad theorem for triads with two notes a third of the note clock apart, and for all triads

On a number of degrees divisible by 3 write `g` for a third of the note clock. A triad
`{0, g, b}` is not in general position: the chords `x`, `x + g`, `x + 2g` of its cover meet two by
two without sharing a degree, and the chords `x` and `x + g` have three common neighbours. On 12
notes these are the triads with a major third, the major and minor triads among them.

* `hex_extra'`, `common_or_nine` : in a triad with six different directions, if two chords that
  meet have three common neighbours, the step between them is a third of the note clock, unless a
  lattice vector of squared length 7 is wound onto zero.
* `eq_or_eq_neg_of_third` : the note clock has only two thirds, `g` and `-g`.
* `isFace_image_add` : moving a chord does not change the nerve of its cover.
* `affineEquiv_of_nerveIso_third_core`, `affineEquiv_of_nerveIso_third` : **the triad theorem for
  `{0, g, b}`.**
* `triadNerveConverse` : **the triad theorem on every number of degrees: two triads with
  isomorphic nerves are affinely equivalent.**

The proof for `{0, g, b}`. The nerve shows that the second triad has the shape `{0, a, 3a}` (then
`TriadOneThree` applies to it) or contains a third `g'` of the note clock too, and that the
isomorphism `e` moves by `±g'` along `g`. The chord `x` of the first cover has the degrees `x`,
`x - g`, `x - b`; its image is a chord of the second cover, in which the two degrees `g'` apart
are known, so the third one is known: `e (x - b)` is `e x - c` or `e x + g' - c`, according to the
sign. Hence the sign does not change along `b`, the steps of `e` along `g` and along `b` are
constant, and the end of `TriadRigidity` applies.

The theorem is due to D. Wiedemann and M. E. Zieve ("Equivalence of sparse circulants: the
bipartite Ádám problem", arXiv:0706.1567, Theorem 1.1, p. 2), who prove it with sums of roots of
unity. The proof here uses none: it reads the affine map off the Tonnetz of the triad.
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ}

/-- As `hex_extra`, keeping what the case `u₁ = -z` says. -/
theorem hex_extra' : ∀ z ∈ hexUnits, ∀ u₁ ∈ hexUnits, ∀ u₂ ∈ hexUnits,
    u₁ = turn z ∨ u₁ = turnBack z ∨ u₁ - z - u₂ = -(z + z + z) ∨ u₁ - z - u₂ ∈ hexUnits ∨
      (∃ p ∈ hexUnits, ∃ q ∈ hexUnits, p ≠ q ∧ u₁ - z - u₂ = p - q) ∨
      u₁ - z - u₂ ∈ sevenVectors := by
  decide +kernel

/-- Two different unit vectors differ by a unit vector, by a vector of squared length 3, or are
opposite. -/
theorem hex_diff : ∀ u ∈ hexUnits, ∀ w ∈ hexUnits, u ≠ w →
    u - w ∈ hexUnits ∨ u - w ∈ threeVectors ∨ u - w = u + u := by
  decide +kernel

/-- In a triad whose six directions are different and not zero, a chord that meets both the
chord `y` and the chord one unit `z` away is a sixth of a turn from `z`, either way, unless the
step `z` is a third of the note clock or a lattice vector of squared length 7 is wound onto
zero. -/
theorem common_or_nine {a' b' : ZMod n} (hnz : ∀ u ∈ hexUnits, lat a' b' u ≠ 0)
    (hinj : Set.InjOn (lat a' b') hexUnits) {y r : ZMod n} {z : ℤ × ℤ} (hz : z ∈ hexUnits)
    (h1 : Meet {0, a', b'} y r) (h2 : Meet {0, a', b'} (y + lat a' b' z) r) :
    r = y + lat a' b' (turn z) ∨ r = y + lat a' b' (turnBack z) ∨
      lat a' b' (z + z + z) = 0 ∨ ∃ v ∈ sevenVectors, lat a' b' v = 0 := by
  obtain ⟨-, u₁, hu₁, e₁⟩ := (meet_triad_iff a' b' _ _).mp h1
  obtain ⟨-, u₂, hu₂, e₂⟩ := (meet_triad_iff a' b' _ _).mp h2
  have h0 : lat a' b' (u₁ - z - u₂) = 0 := by
    rw [lat_sub, lat_sub]; linear_combination e₁ - e₂
  have hr : r = y + lat a' b' u₁ := by rw [e₁]; ring
  rcases hex_extra' z hz u₁ hu₁ u₂ hu₂ with hh | hh | hh | hh | ⟨p, hp, q, hq, hpq, hv⟩ | hh
  · left; rw [hr, hh]
  · right; left; rw [hr, hh]
  · right; right; left
    rw [hh, lat_neg] at h0
    exact neg_eq_zero.mp h0
  · exact absurd h0 (hnz _ hh)
  · rw [hv, lat_sub] at h0
    exact absurd (hinj hp hq (sub_eq_zero.mp h0)) hpq
  · exact Or.inr (Or.inr (Or.inr ⟨_, hh, h0⟩))

/-- Moving a chord does not change the nerve of its cover. -/
theorem isFace_image_add (B s : Finset (ZMod n)) (p : ZMod n) :
    IsFace (B.image (· + p)) s ↔ IsFace B s := by
  rw [isFace_iff_subset, isFace_iff_subset]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x - p, fun i hi => ?_⟩
    obtain ⟨y', hy', rfl⟩ := mem_image.mp (hx hi)
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
    exact mem_image.mpr ⟨y, hy, by ring⟩
  · rintro ⟨x, hx⟩
    refine ⟨x + p, fun i hi => ?_⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (hx hi)
    exact mem_image.mpr ⟨y + p, mem_image_of_mem _ hy, by ring⟩

variable [NeZero n]

/-- The note clock has only two thirds: two non-zero indices killed by 3 are equal or
opposite. -/
theorem eq_or_eq_neg_of_third {x y : ZMod n} (hx : x + x + x = 0) (hy : y + y + y = 0)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) : x = y ∨ x = -y := by
  have key : ∀ z : ZMod n, z + z + z = 0 → z ≠ 0 →
      3 * z.val = n ∨ 3 * z.val = 2 * n := by
    intro z hz hz0
    have h1 : ((3 * z.val : ℕ) : ZMod n) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; linear_combination hz
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h1
    have h3 : z.val < n := ZMod.val_lt z
    have h4 : z.val ≠ 0 := fun h => hz0 ((ZMod.val_eq_zero z).mp h)
    have hk3 : k < 3 := by
      by_contra hk3
      have : n * 3 ≤ n * k := Nat.mul_le_mul_left n (by omega)
      omega
    interval_cases k <;> omega
  have hxv := key x hx hx0
  have hyv := key y hy hy0
  by_cases hv : x.val = y.val
  · exact Or.inl (ZMod.val_injective n hv)
  · right
    have hsum : x.val + y.val = n := by omega
    have h1 : ((x.val + y.val : ℕ) : ZMod n) = 0 := by rw [hsum]; exact ZMod.natCast_self n
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h1
    linear_combination h1

/-- The case where the second triad is written `{0, g', c}` and the isomorphism moves by `±g'`
along `g`. -/
theorem affineEquiv_of_nerveIso_third_core {g b g' c : ZMod n} (hg0 : g ≠ 0)
    (hg3 : g + g + g = 0) (hg'0 : g' ≠ 0) (hg'3 : g' + g' + g' = 0)
    (hA : ({0, g, b} : Finset (ZMod n)).card = 3) (hB : ({0, g', c} : Finset (ZMod n)).card = 3)
    (e : Equiv.Perm (ZMod n))
    (h : ∀ s : Finset (ZMod n), IsFace {0, g, b} s ↔ IsFace {0, g', c} (s.map e.toEmbedding))
    (hd : ∀ x, e (x + g) - e x = g' ∨ e (x + g) - e x = -g') :
    AffineEquiv ({0, g, b} : Finset (ZMod n)) {0, g', c} := by
  obtain ⟨-, hb0, hgb⟩ := ne_of_card_eq_three hA
  obtain ⟨-, hc0, hgc⟩ := ne_of_card_eq_three hB
  have hgg : g + g ≠ 0 := fun h0 => hg0 (by linear_combination hg3 - h0)
  have hgg' : g' + g' ≠ 0 := fun h0 => hg'0 (by linear_combination hg'3 - h0)
  by_cases hcg : c + g' = 0
  · -- the second triad is equally spaced: the theorem for that family applies to it
    have hBs : ({0, g', c} : Finset (ZMod n)) = {c, c + g', c + g' + g'} := by
      rw [hcg, zero_add]; ext z; simp only [mem_insert, mem_singleton]; tauto
    exact (affineEquiv_of_nerveIso_progression hBs hB (NerveIso.symm ⟨e, h⟩)).symm
  -- the step along `g` is the same on the three chords `x`, `x + g`, `x + 2g`
  have haa : ∀ x, e (x + g + g) - e (x + g) = e (x + g) - e x := by
    intro x
    rcases hd x with h1 | h1 <;> rcases hd (x + g) with h2 | h2
    · linear_combination h2 - h1
    · exfalso
      have := e.injective (show e (x + g + g) = e x by linear_combination h1 + h2)
      exact hgg (by linear_combination this)
    · exfalso
      have := e.injective (show e (x + g + g) = e x by linear_combination h1 + h2)
      exact hgg (by linear_combination this)
    · linear_combination h2 - h1
  -- the chord `y` of the first cover goes to a chord of the second: the third degree is known
  choose Y hY using blocks_of_nerveIso (hA.trans hB.symm) e h
  have key : ∀ x s, s ∈ ({0, g, b} : Finset (ZMod n)) →
      Y x - e (x - s) ∈ ({0, g', c} : Finset (ZMod n)) := by
    intro x s hs
    have hm : e (x - s) ∈ (({0, g, b} : Finset (ZMod n)).image (x - ·)).map e.toEmbedding :=
      mem_map_of_mem _ (mem_image_of_mem _ hs)
    rw [hY x] at hm
    obtain ⟨p, hp, hpe⟩ := mem_image.mp hm
    have : Y x - e (x - s) = p := by rw [← hpe]; ring
    rw [this]; exact hp
  have hF : ∀ y, (e (y + g) - e y = g' → e (y - b) = e y - c) ∧
      (e (y + g) - e y = -g' → e (y - b) = e y + g' - c) := by
    intro y
    have kP := key y 0 (by simp)
    have kQ := key y g (by simp)
    have kR := key y b (by simp)
    rw [sub_zero] at kP
    simp only [mem_insert, mem_singleton] at kP kQ kR
    have hRP : e (y - b) ≠ e y := fun h0 => hb0 (by
      have := e.injective h0; linear_combination this)
    have hRQ : e (y - b) ≠ e (y - g) := fun h0 => hgb (by
      have := e.injective h0; linear_combination this)
    have hs := haa (y - g)
    have e1 : y - g + g = y := by ring
    rw [e1] at hs
    constructor <;> intro hsgn
    · rcases kP with kP | kP | kP <;> rcases kQ with kQ | kQ | kQ <;>
        rcases kR with kR | kR | kR <;> grind
    · rcases kP with kP | kP | kP <;> rcases kQ with kQ | kQ | kQ <;>
        rcases kR with kR | kR | kR <;> grind
  -- so the sign of the step along `g` does not change along `b`
  have hab : ∀ x, e (x + b + g) - e (x + b) = e (x + g) - e x := by
    intro x
    have e1 : x + b - b = x := by ring
    have e2 : x + b + g - b = x + g := by ring
    have s2 := haa (x + b)
    rcases hd (x + b) with h1 | h1
    · have f1 := (hF (x + b)).1 h1
      have f2 := (hF (x + b + g)).1 (by rw [s2]; exact h1)
      rw [e1] at f1; rw [e2] at f2
      linear_combination f1 - f2
    · have f1 := (hF (x + b)).2 h1
      have f2 := (hF (x + b + g)).2 (by rw [s2]; exact h1)
      rw [e1] at f1; rw [e2] at f2
      linear_combination f1 - f2
  -- and the step along `b` depends only on that sign
  have hstep : ∀ x, (e (x + g) - e x = g' → e (x + b) - e x = c) ∧
      (e (x + g) - e x = -g' → e (x + b) - e x = c - g') := by
    intro x
    have e1 : x + b - b = x := by ring
    constructor <;> intro hsgn
    · have f1 := (hF (x + b)).1 (by rw [hab]; exact hsgn)
      rw [e1] at f1; linear_combination -f1
    · have f1 := (hF (x + b)).2 (by rw [hab]; exact hsgn)
      rw [e1] at f1; linear_combination -f1
  have hba : ∀ x, e (x + g + b) - e (x + g) = e (x + b) - e x := by
    intro x
    rcases hd x with h1 | h1
    · rw [(hstep x).1 h1, (hstep (x + g)).1 (by rw [haa]; exact h1)]
    · rw [(hstep x).2 h1, (hstep (x + g)).2 (by rw [haa]; exact h1)]
  have hbb : ∀ x, e (x + b + b) - e (x + b) = e (x + b) - e x := by
    intro x
    rcases hd x with h1 | h1
    · rw [(hstep x).1 h1, (hstep (x + b)).1 (by rw [hab]; exact h1)]
    · rw [(hstep x).2 h1, (hstep (x + b)).2 (by rw [hab]; exact h1)]
  -- the end of the rigidity argument
  obtain ⟨g₀, i, j, α, β, hgen, hα, hβ⟩ := exists_gen g b
  obtain ⟨g₀', hline⟩ := line_of_steps e g b haa hab hba hbb i j g₀ hgen
  refine affineEquiv_of_nerveIso_line e h g₀ g₀' hline fun s hs => ?_
  simp only [mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨α, hα⟩
  · exact ⟨β, hβ⟩

/-- **The triad theorem for `{0, g, b}`, `g` a third of the note clock.** -/
theorem affineEquiv_of_nerveIso_third {g b a' b' : ZMod n} (hg0 : g ≠ 0)
    (hg3 : g + g + g = 0) (hA : ({0, g, b} : Finset (ZMod n)).card = 3)
    (hN : NerveIso ({0, g, b} : Finset (ZMod n)) {0, a', b'}) :
    AffineEquiv ({0, g, b} : Finset (ZMod n)) {0, a', b'} := by
  have hnz := lat_ne_zero_of_card hA
  by_cases hinj : Set.InjOn (lat g b) hexUnits
  swap
  · -- two directions coincide: the triad is equally spaced or contains half the note clock
    unfold Set.InjOn at hinj
    push Not at hinj
    obtain ⟨u, hu, w, hw, huw, hne⟩ := hinj
    have h0 : lat g b (u - w) = 0 := by rw [lat_sub, huw, sub_self]
    rcases hex_diff u hu w hw hne with hh | hh | hh
    · exact absurd h0 (hnz _ hh)
    · obtain ⟨t, c, hAs⟩ := shape_of_three ⟨_, hh, h0⟩
      exact affineEquiv_of_nerveIso_progression hAs hA hN
    · rw [hh, lat_add] at h0
      obtain ⟨p, hp, hp'⟩ := exists_pair_of_unit g b u hu
      exact affineEquiv_of_nerveIso_half_pair (hnz u hu) h0 hA hp hp' hN
  obtain ⟨e, hE⟩ := id hN
  have hBc : ({0, a', b'} : Finset (ZMod n)).card = 3 := card_triad_of_nerveIso hA e hE
  have hc : (nbrs {0, a', b'} (e 0)).card = 6 := by
    rw [← NerveIso.nbrs_map e hE, card_map, card_nbrs_of_injOn hnz hinj]
  obtain ⟨hnz', hinj'⟩ := hex_of_card_nbrs (e 0) hc
  by_cases hseven : ∃ v ∈ sevenVectors, lat a' b' v = 0
  · -- the second triad has the shape `{t, t + c, t + 3c}`: the theorem for it applies
    obtain ⟨t, c, hBs⟩ := shape_of_seven hseven
    exact (affineEquiv_of_nerveIso_oneThree_any hBs hBc hN.symm).symm
  -- the chords `x` and `x + g` have three common neighbours
  have la : lat g b (1, 0) = g := by simp [lat]
  have hthird : ∀ x, ∃ z ∈ hexUnits, e (x + g) - e x = lat a' b' z ∧
      lat a' b' (z + z + z) = 0 := by
    intro x
    have m0 : Meet {0, g, b} x (x + g) := meet_of_unit hnz (v := (1, 0)) (by decide)
      (by simp only [lat]; push_cast; ring)
    obtain ⟨-, z, hz, ez⟩ := (meet_triad_iff a' b' _ _).mp ((NerveIso.meet_iff e hE _ _).mp m0)
    refine ⟨z, hz, ez.symm, ?_⟩
    have hea : e (x + g) = e x + lat a' b' z := by rw [ez]; ring
    have tr : ∀ v ∈ hexUnits, Meet {0, g, b} (x + g) (x + lat g b v) →
        e (x + lat g b v) = e x + lat a' b' (turn z) ∨
        e (x + lat g b v) = e x + lat a' b' (turnBack z) ∨ lat a' b' (z + z + z) = 0 := by
      intro v hv r2
      have r1 : Meet {0, g, b} x (x + lat g b v) := meet_of_unit hnz hv (by ring)
      have := common_or_nine hnz' hinj' hz ((NerveIso.meet_iff e hE _ _).mp r1)
        (by rw [← hea]; exact (NerveIso.meet_iff e hE _ _).mp r2)
      rcases this with h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
      · exact absurd h1 hseven
    by_contra hno
    have unit : ∀ v : ℤ × ℤ, v - (1, 0) ∈ hexUnits → Meet {0, g, b} (x + g) (x + lat g b v) :=
      fun v hv' => meet_of_unit hnz hv' (by rw [lat_sub, la]; ring)
    have t1 := (tr (-1, 0) (by decide) (meet_of_unit hnz (v := (1, 0)) (by decide)
      (by simp only [lat]; push_cast; linear_combination -hg3))).imp_right
        fun x => x.resolve_right hno
    have t2 := (tr (0, 1) (by decide) (unit _ (by decide))).imp_right
      fun x => x.resolve_right hno
    have t3 := (tr (1, -1) (by decide) (unit _ (by decide))).imp_right
      fun x => x.resolve_right hno
    have cancel : ∀ v₁ ∈ hexUnits, ∀ v₂ ∈ hexUnits, v₁ ≠ v₂ →
        e (x + lat g b v₁) ≠ e (x + lat g b v₂) :=
      fun v₁ h₁ v₂ h₂ hv h0 => hv (hinj h₁ h₂ (add_left_cancel (e.injective h0)))
    rcases pigeon t1 t2 t3 with hp | hp | hp
    · exact cancel _ (by decide) _ (by decide) (by decide) hp
    · exact cancel _ (by decide) _ (by decide) (by decide) hp
    · exact cancel _ (by decide) _ (by decide) (by decide) hp
  -- the second triad contains a third `g'` of the note clock: write it `p + {0, g', c}`
  obtain ⟨z₀, hz₀, ez₀, h3z₀⟩ := hthird 0
  have hg'0 : lat a' b' z₀ ≠ 0 := hnz' z₀ hz₀
  have hg'3 : lat a' b' z₀ + lat a' b' z₀ + lat a' b' z₀ = 0 := by
    rw [← lat_add, ← lat_add]; exact h3z₀
  obtain ⟨p, hp, hp'⟩ := exists_pair_of_unit a' b' z₀ hz₀
  obtain ⟨q, hBq⟩ := exists_third hBc hp hp' (fun h0 => hg'0 (by simpa using h0.symm))
  obtain ⟨-, q2, q3⟩ := ne_of_card_eq_three (hBq ▸ hBc)
  have hBimg : ({0, a', b'} : Finset (ZMod n)) =
      ({0, lat a' b' z₀, q - p} : Finset (ZMod n)).image (· + p) := by
    have e1 : lat a' b' z₀ + p = p + lat a' b' z₀ := by ring
    have e2 : q - p + p = q := by ring
    rw [hBq, image_insert, image_insert, image_singleton, zero_add, e1, e2]
  have hB₀c : ({0, lat a' b' z₀, q - p} : Finset (ZMod n)).card = 3 :=
    card_eq_three.mpr ⟨0, lat a' b' z₀, q - p, hg'0.symm,
      fun h0 => q2 (by linear_combination h0),
      fun h0 => q3 (by linear_combination h0), rfl⟩
  have hE₀ : ∀ s : Finset (ZMod n), IsFace {0, g, b} s ↔
      IsFace {0, lat a' b' z₀, q - p} (s.map e.toEmbedding) := by
    intro s
    rw [hE s, hBimg, isFace_image_add]
  have hT : AffineEquiv ({0, lat a' b' z₀, q - p} : Finset (ZMod n)) {0, a', b'} := by
    refine ⟨1, 1, p, one_mul 1, ?_⟩
    rw [hBimg]
    refine image_congr fun x _ => ?_
    ring
  refine (affineEquiv_of_nerveIso_third_core hg0 hg3 hg'0 hg'3 hA hB₀c e hE₀ fun x => ?_).trans hT
  obtain ⟨z, hz, ez, h3z⟩ := hthird x
  rw [ez]
  exact eq_or_eq_neg_of_third (by rw [← lat_add, ← lat_add]; exact h3z) hg'3 (hnz' z hz) hg'0

/-- The same for a triad placed anywhere: it contains `p` and `p + g`. -/
theorem affineEquiv_of_nerveIso_third_pair {A : Finset (ZMod n)} {g p a' b' : ZMod n}
    (hg0 : g ≠ 0) (hg3 : g + g + g = 0) (hA : A.card = 3) (hp : p ∈ A) (hp' : p + g ∈ A)
    (hN : NerveIso A {0, a', b'}) : AffineEquiv A {0, a', b'} := by
  obtain ⟨q, hAq⟩ := exists_third hA hp hp' (fun h0 => hg0 (by simpa using h0.symm))
  obtain ⟨-, q2, q3⟩ := ne_of_card_eq_three (hAq ▸ hA)
  have hT : AffineEquiv ({0, g, q - p} : Finset (ZMod n)) A := by
    refine ⟨1, 1, p, one_mul 1, ?_⟩
    have e1 : 1 * 0 + p = p := by ring
    have e2 : 1 * g + p = p + g := by ring
    have e3 : 1 * (q - p) + p = q := by ring
    rw [hAq, image_insert, image_insert, image_singleton, e1, e2, e3]
  have hc : ({0, g, q - p} : Finset (ZMod n)).card = 3 :=
    card_eq_three.mpr ⟨0, g, q - p, hg0.symm, fun h0 => q2 (by linear_combination h0),
      fun h0 => q3 (by linear_combination h0), rfl⟩
  exact hT.symm.trans (affineEquiv_of_nerveIso_third hg0 hg3 hc (hT.nerveIso.trans hN))

/-- The triad theorem for triads written from `0`. -/
theorem affineEquiv_of_nerveIso_triad {a b a' b' : ZMod n}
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
    obtain ⟨p, hp, hp'⟩ := exists_pair_of_unit a b u hu
    exact affineEquiv_of_nerveIso_third_pair (hnz u hu) h0 hc hp hp' hN

/-- **The triad theorem.** On every number of degrees, two triads with isomorphic nerves are
affinely equivalent: the statement of Wiedemann and Zieve's Theorem 1.1, (2) ⇒ (1), for three
notes, proved here by the Tonnetz. -/
theorem triadNerveConverse : TriadNerveConverse n := by
  intro A B hA hB hN
  obtain ⟨a, b, hAa, hc⟩ := exists_affineEquiv_zero hA
  obtain ⟨a', b', hBb, -⟩ := exists_affineEquiv_zero hB
  have hN' : NerveIso ({0, a, b} : Finset (ZMod n)) {0, a', b'} :=
    (hAa.symm.nerveIso.trans hN).trans hBb.nerveIso
  exact (hAa.trans (affineEquiv_of_nerveIso_triad hc hN')).trans hBb.symm

/-- For three notes, on every number of degrees: the nerves of the covers are isomorphic exactly
when the triads are affinely equivalent. -/
theorem nerveIso_iff_affineEquiv_triad {A B : Finset (ZMod n)} (hA : A.card = 3)
    (hB : B.card = 3) : NerveIso A B ↔ AffineEquiv A B :=
  ⟨triadNerveConverse A B hA hB, AffineEquiv.nerveIso⟩

/-- On 12 notes: a triad whose cover has the nerve of the cover of the major triad `{0, 4, 7}`
is an affine image of it. -/
theorem affineEquiv_of_nerveIso_major_twelve {B : Finset (ZMod 12)} (hB : B.card = 3)
    (hN : NerveIso ({0, 4, 7} : Finset (ZMod 12)) B) :
    AffineEquiv ({0, 4, 7} : Finset (ZMod 12)) B :=
  triadNerveConverse _ _ (by decide) hB hN

end OrbitCover
