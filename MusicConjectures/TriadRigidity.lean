import MusicConjectures.OrbitCoverLibrary

/-!
# The triad theorem for triads in general position, by the rigidity of the Tonnetz

The nerve of the cover of a triad `{0, a, b}` is a Tonnetz wound on a torus: the chord of index
`x` shares a degree with the chords of indices `x ± a`, `x ± b`, `x ± (b - a)`, six neighbours
placed around `x` like the six neighbours of a point of the triangular lattice. Write
`lat a b (i, j) = i a + j b` for the winding of the lattice `ℤ × ℤ` onto the indices.

A triad is **in general position** when the winding sends no lattice vector of squared length at
most 9 to zero, other than the zero vector (the squared length of `(i, j)` is `i² + i j + j²`):
the picture is then faithful around every chord.

* `lat`, `hexUnits`, `shortVectors`, `IsGenericTriad` : the winding, the six unit vectors, the
  vectors of squared length at most 9, general position (decidable).
* `Meet`, `NerveIso.meet_iff`, `meet_triad_iff` : two chords of a cover meet when they share a
  degree; an isomorphism of nerves keeps this; for a triad it means that the indices differ by
  the image of a unit vector.
* `IsGenericTriad.common` : in general position, two chords that meet have exactly the two common
  neighbours of the lattice.
* `parallelogram` : an isomorphism of nerves from a triad in general position carries every
  lattice parallelogram on two neighbouring unit vectors to a parallelogram.
* `affineEquiv_of_nerveIso_generic` : **two triads with isomorphic nerves, one of them in general
  position with `a` and `b` reaching every index, are affinely equivalent.** No sum of roots of
  unity is used.
* `isGenericTriad_thirteen` : `{0, 1, 4}` is in general position on 13 degrees, and no triad is
  on 7 to 12 degrees.

This is part of a second route to the theorem of D. Wiedemann and M. E. Zieve ("Equivalence of
sparse circulants: the bipartite Ádám problem", arXiv:0706.1567, Theorem 1.1, p. 2). Missing for
the full theorem: triads `{0, a, b}` whose `a` and `b` do not reach every index, and the triads
not in general position (`notes/problems/orbit-covers.md`).
-/

open Finset

namespace OrbitCover

variable {n : ℕ}

/-! ### The lattice -/

/-- The winding of the lattice onto the indices: `(i, j)` goes to `i a + j b`. -/
def lat (a b : ZMod n) (v : ℤ × ℤ) : ZMod n := (v.1 : ZMod n) * a + (v.2 : ZMod n) * b

theorem lat_add (a b : ZMod n) (v w : ℤ × ℤ) : lat a b (v + w) = lat a b v + lat a b w := by
  simp only [lat, Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem lat_sub (a b : ZMod n) (v w : ℤ × ℤ) : lat a b (v - w) = lat a b v - lat a b w := by
  simp only [lat, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

theorem lat_neg (a b : ZMod n) (v : ℤ × ℤ) : lat a b (-v) = -lat a b v := by
  simp only [lat, Prod.fst_neg, Prod.snd_neg]; push_cast; ring

/-- The six unit vectors of the triangular lattice: `a`, `b`, `b - a` and their opposites. -/
def hexUnits : Finset (ℤ × ℤ) := {(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)}

/-- The lattice vectors of squared length at most 9. -/
def shortVectors : Finset (ℤ × ℤ) :=
  ((Icc (-3 : ℤ) 3) ×ˢ (Icc (-3 : ℤ) 3)).filter fun v => v.1 * v.1 + v.1 * v.2 + v.2 * v.2 ≤ 9

/-- A sixth of a turn. -/
def turn (v : ℤ × ℤ) : ℤ × ℤ := (-v.2, v.1 + v.2)

/-- A sixth of a turn the other way. -/
def turnBack (v : ℤ × ℤ) : ℤ × ℤ := (v.1 + v.2, -v.1)

/-- The triad `{0, a, b}` is in general position: no lattice vector of squared length at most 9
is wound onto zero, other than the zero vector. -/
def IsGenericTriad (a b : ZMod n) : Prop := ∀ v ∈ shortVectors, lat a b v = 0 → v = 0

instance (a b : ZMod n) : Decidable (IsGenericTriad a b) := by
  unfold IsGenericTriad; infer_instance

theorem hex_short : ∀ u ∈ hexUnits, u ∈ shortVectors ∧ u ≠ 0 := by decide

theorem hex_sub_short : ∀ u ∈ hexUnits, ∀ w ∈ hexUnits, u - w ∈ shortVectors := by decide

theorem hex_three_short : ∀ u ∈ hexUnits, ∀ w ∈ hexUnits, ∀ z ∈ hexUnits,
    u - w - z ∈ shortVectors := by decide

/-- A unit vector that is the sum of `z` and a unit vector is a sixth of a turn from `z`. -/
theorem hex_common : ∀ z ∈ hexUnits, ∀ u₁ ∈ hexUnits, ∀ u₂ ∈ hexUnits,
    u₁ = z + u₂ → u₁ = turn z ∨ u₁ = turnBack z := by decide

/-- For neighbouring unit vectors `u` and `w`, the two turns of `w - u` are `-u` and `w`. -/
theorem hex_adj : ∀ u ∈ hexUnits, ∀ w ∈ hexUnits, w - u ∈ hexUnits →
    (turn (w - u) = -u ∧ turnBack (w - u) = w) ∨ (turnBack (w - u) = -u ∧ turn (w - u) = w) := by
  decide

theorem hex_turn : ∀ u ∈ hexUnits, turn u ∈ hexUnits ∧ turnBack u ∈ hexUnits ∧ -u ∈ hexUnits ∧
    turn u - u ∈ hexUnits ∧ turnBack u - u ∈ hexUnits ∧ turn u ≠ turnBack u ∧ turn u ≠ -u ∧
    turnBack u ≠ -u := by decide

/-! ### Chords that meet -/

/-- Two chords of the cover of `A`, of indices `x` and `y`, meet: they are different and share a
degree. -/
def Meet (A : Finset (ZMod n)) (x y : ZMod n) : Prop :=
  x ≠ y ∧ ∃ a ∈ A, ∃ a' ∈ A, a - a' = y - x

/-- An isomorphism of nerves sends two chords with a common degree to two chords with a common
degree: the difference of their indices is an interval of the chord on both sides. -/
theorem NerveIso.sub_mem_iff {A B : Finset (ZMod n)} (e : Equiv.Perm (ZMod n))
    (h : ∀ s : Finset (ZMod n), IsFace A s ↔ IsFace B (s.map e.toEmbedding)) (x y : ZMod n) :
    (∃ a ∈ A, ∃ a' ∈ A, a - a' = y - x) ↔ ∃ b ∈ B, ∃ b' ∈ B, b - b' = e y - e x := by
  rw [← isFace_pair_iff, ← isFace_pair_iff, h]
  have : ({x, y} : Finset (ZMod n)).map e.toEmbedding = {e x, e y} := by
    ext z; simp
  rw [this]

theorem NerveIso.meet_iff {A B : Finset (ZMod n)} (e : Equiv.Perm (ZMod n))
    (h : ∀ s : Finset (ZMod n), IsFace A s ↔ IsFace B (s.map e.toEmbedding)) (x y : ZMod n) :
    Meet A x y ↔ Meet B (e x) (e y) :=
  and_congr e.injective.ne_iff.symm (NerveIso.sub_mem_iff e h x y)

/-- For a triad, two chords meet when their indices differ by the image of a unit vector. -/
theorem meet_triad_iff (a b x y : ZMod n) :
    Meet {0, a, b} x y ↔ x ≠ y ∧ ∃ u ∈ hexUnits, lat a b u = y - x := by
  unfold Meet
  refine and_congr_right fun hxy => ?_
  have hne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  constructor
  · rintro ⟨p, hp, q, hq, hpq⟩
    simp only [mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact absurd (by rw [← hpq]; ring) hne
    · exact ⟨(-1, 0), by decide, by rw [← hpq]; simp only [lat]; push_cast; ring⟩
    · exact ⟨(0, -1), by decide, by rw [← hpq]; simp only [lat]; push_cast; ring⟩
    · exact ⟨(1, 0), by decide, by rw [← hpq]; simp only [lat]; push_cast; ring⟩
    · exact absurd (by rw [← hpq]; ring) hne
    · exact ⟨(1, -1), by decide, by rw [← hpq]; simp only [lat]; push_cast; ring⟩
    · exact ⟨(0, 1), by decide, by rw [← hpq]; simp only [lat]; push_cast; ring⟩
    · exact ⟨(-1, 1), by decide, by rw [← hpq]; simp only [lat]; push_cast; ring⟩
    · exact absurd (by rw [← hpq]; ring) hne
  · rintro ⟨u, hu, hlat⟩
    simp only [hexUnits, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨a, by simp, 0, by simp, by rw [← hlat]; simp only [lat]; push_cast; ring⟩
    · exact ⟨b, by simp, 0, by simp, by rw [← hlat]; simp only [lat]; push_cast; ring⟩
    · exact ⟨b, by simp, a, by simp, by rw [← hlat]; simp only [lat]; push_cast; ring⟩
    · exact ⟨0, by simp, a, by simp, by rw [← hlat]; simp only [lat]; push_cast; ring⟩
    · exact ⟨0, by simp, b, by simp, by rw [← hlat]; simp only [lat]; push_cast; ring⟩
    · exact ⟨a, by simp, b, by simp, by rw [← hlat]; simp only [lat]; push_cast; ring⟩

/-- If the unit vectors are wound onto non-zero indices, a chord meets the chord one unit away. -/
theorem meet_of_unit {a b : ZMod n} (hnz : ∀ u ∈ hexUnits, lat a b u ≠ 0) {x y : ZMod n}
    {v : ℤ × ℤ} (hv : v ∈ hexUnits) (hd : y - x = lat a b v) : Meet {0, a, b} x y := by
  refine (meet_triad_iff a b x y).mpr ⟨fun hxy => hnz v hv ?_, v, hv, hd.symm⟩
  rw [← hd, hxy, sub_self]

/-! ### General position -/

theorem IsGenericTriad.ne_zero {a b : ZMod n} (hg : IsGenericTriad a b) :
    ∀ u ∈ hexUnits, lat a b u ≠ 0 :=
  fun u hu h0 => (hex_short u hu).2 (hg u (hex_short u hu).1 h0)

theorem IsGenericTriad.injOn {a b : ZMod n} (hg : IsGenericTriad a b) :
    Set.InjOn (lat a b) hexUnits := by
  intro u hu w hw huw
  exact sub_eq_zero.mp (hg (u - w) (hex_sub_short u hu w hw) (by rw [lat_sub, huw, sub_self]))

/-- In general position, a chord that meets both the chord `y` and the chord one unit `z` away
from it is one of the two that the lattice shows: a sixth of a turn from `z`, either way. -/
theorem IsGenericTriad.common {a b : ZMod n} (hg : IsGenericTriad a b) {y r : ZMod n}
    {z : ℤ × ℤ} (hz : z ∈ hexUnits) (h1 : Meet {0, a, b} y r)
    (h2 : Meet {0, a, b} (y + lat a b z) r) :
    r = y + lat a b (turn z) ∨ r = y + lat a b (turnBack z) := by
  obtain ⟨-, u₁, hu₁, e₁⟩ := (meet_triad_iff a b _ _).mp h1
  obtain ⟨-, u₂, hu₂, e₂⟩ := (meet_triad_iff a b _ _).mp h2
  have h0 : lat a b (u₁ - z - u₂) = 0 := by
    rw [lat_sub, lat_sub]; linear_combination e₁ - e₂
  have hv := hg _ (hex_three_short u₁ hu₁ z hz u₂ hu₂) h0
  have hu : u₁ = z + u₂ := by rw [sub_sub, sub_eq_zero] at hv; exact hv
  have hr : r = y + lat a b u₁ := by rw [e₁]; ring
  rcases hex_common z hz u₁ hu₁ u₂ hu₂ hu with h | h
  · left; rw [hr, h]
  · right; rw [hr, h]

theorem pigeon {α : Type*} {c₁ c₂ t₁ t₂ t₃ : α} (h₁ : t₁ = c₁ ∨ t₁ = c₂) (h₂ : t₂ = c₁ ∨ t₂ = c₂)
    (h₃ : t₃ = c₁ ∨ t₃ = c₂) : t₁ = t₂ ∨ t₁ = t₃ ∨ t₂ = t₃ := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃ <;>
    simp [h₁, h₂, h₃]

/-- **The parallelogram law.** An isomorphism of nerves from a triad in general position to a
triad whose unit vectors are wound onto six different non-zero indices sends the lattice
parallelogram on two neighbouring unit vectors `u`, `w` to a parallelogram. -/
theorem parallelogram {a b a' b' : ZMod n} (hg : IsGenericTriad a b)
    (hnz' : ∀ u ∈ hexUnits, lat a' b' u ≠ 0) (hinj' : Set.InjOn (lat a' b') hexUnits)
    (e : Equiv.Perm (ZMod n))
    (h : ∀ s : Finset (ZMod n), IsFace {0, a, b} s ↔ IsFace {0, a', b'} (s.map e.toEmbedding))
    (x : ZMod n) {u w : ℤ × ℤ} (hu : u ∈ hexUnits) (hw : w ∈ hexUnits)
    (hadj : w - u ∈ hexUnits) :
    e (x + lat a b u + lat a b w) - e (x + lat a b u) = e (x + lat a b w) - e x := by
  have hnz := hg.ne_zero
  have m01 : Meet {0, a, b} x (x + lat a b u) := meet_of_unit hnz hu (by ring)
  have m02 : Meet {0, a, b} x (x + lat a b w) := meet_of_unit hnz hw (by ring)
  have m12 : Meet {0, a, b} (x + lat a b u) (x + lat a b w) :=
    meet_of_unit hnz hadj (by rw [lat_sub]; ring)
  have M01 := (NerveIso.meet_iff e h _ _).mp m01
  have M02 := (NerveIso.meet_iff e h _ _).mp m02
  have M12 := (NerveIso.meet_iff e h _ _).mp m12
  obtain ⟨-, u', hu', eu'⟩ := (meet_triad_iff a' b' _ _).mp M01
  obtain ⟨-, w', hw', ew'⟩ := (meet_triad_iff a' b' _ _).mp M02
  -- the fourth corner of the parallelogram on the side of `B`
  set q := e (x + lat a b u) + e (x + lat a b w) - e x with hq
  have Q1 : Meet {0, a', b'} (e (x + lat a b u)) q :=
    meet_of_unit hnz' hw' (by rw [ew', hq]; ring)
  have Q2 : Meet {0, a', b'} (e (x + lat a b w)) q :=
    meet_of_unit hnz' hu' (by rw [eu', hq]; ring)
  have hes : e (e.symm q) = q := e.apply_symm_apply q
  have R1 : Meet {0, a, b} (x + lat a b u) (e.symm q) :=
    (NerveIso.meet_iff e h _ _).mpr (by rw [hes]; exact Q1)
  have R2 : Meet {0, a, b} (x + lat a b u + lat a b (w - u)) (e.symm q) := by
    have : x + lat a b u + lat a b (w - u) = x + lat a b w := by rw [lat_sub]; ring
    rw [this]
    exact (NerveIso.meet_iff e h _ _).mpr (by rw [hes]; exact Q2)
  have hr : e.symm q = x ∨ e.symm q = x + lat a b u + lat a b w := by
    rcases hg.common hadj R1 R2 with hc | hc <;> rcases hex_adj u hu w hw hadj with ⟨t1, t2⟩ | ⟨t1, t2⟩
    · left; rw [hc, t1, lat_neg]; ring
    · right; rw [hc, t2]
    · right; rw [hc, t2]
    · left; rw [hc, t1, lat_neg]; ring
  rcases hr with hr | hr
  · -- the fourth corner would be `e x`: then `e x` and its neighbour have three common neighbours
    exfalso
    have hqx : q = e x := by rw [← hes, hr]
    obtain ⟨ht, htb, hneg, htu, htbu, d12, d13, d23⟩ := hex_turn u' hu'
    have key : ∀ v ∈ hexUnits, Meet {0, a', b'} (e (x + lat a b u)) (e x + lat a' b' v) →
        e.symm (e x + lat a' b' v) = x + lat a b (turn u) ∨
          e.symm (e x + lat a' b' v) = x + lat a b (turnBack u) := by
      intro v hv hm
      refine hg.common hu ((NerveIso.meet_iff e h _ _).mpr ?_) ((NerveIso.meet_iff e h _ _).mpr ?_)
      · rw [e.apply_symm_apply]; exact meet_of_unit hnz' hv (by ring)
      · rw [e.apply_symm_apply]; exact hm
    have k1 := key (turn u') ht (meet_of_unit hnz' htu (by rw [lat_sub, eu']; ring))
    have k2 := key (turnBack u') htb (meet_of_unit hnz' htbu (by rw [lat_sub, eu']; ring))
    have k3 := key (-u') hneg (by
      have : e x + lat a' b' (-u') = e (x + lat a b w) := by
        rw [lat_neg, eu']; linear_combination hq - hqx
      rw [this]; exact M12)
    have cancel : ∀ v₁ ∈ hexUnits, ∀ v₂ ∈ hexUnits,
        e.symm (e x + lat a' b' v₁) = e.symm (e x + lat a' b' v₂) → v₁ = v₂ :=
      fun v₁ h₁ v₂ h₂ hv => hinj' h₁ h₂ (add_left_cancel (e.symm.injective hv))
    rcases pigeon k1 k2 k3 with hp | hp | hp
    · exact d12 (cancel _ ht _ htb hp)
    · exact d13 (cancel _ ht _ hneg hp)
    · exact d23 (cancel _ htb _ hneg hp)
  · have : e (x + lat a b u + lat a b w) = q := by rw [← hr, hes]
    rw [this, hq]; ring

/-! ### The neighbours of a chord, and what an isomorphism tells about the other triad -/

variable [NeZero n]

instance (A : Finset (ZMod n)) (x y : ZMod n) : Decidable (Meet A x y) := by
  unfold Meet; infer_instance

/-- The chords that meet the chord `x`. -/
def nbrs (A : Finset (ZMod n)) (x : ZMod n) : Finset (ZMod n) := univ.filter (Meet A x)

theorem NerveIso.nbrs_map {A B : Finset (ZMod n)} (e : Equiv.Perm (ZMod n))
    (h : ∀ s : Finset (ZMod n), IsFace A s ↔ IsFace B (s.map e.toEmbedding)) (x : ZMod n) :
    (nbrs A x).map e.toEmbedding = nbrs B (e x) := by
  ext y
  simp only [nbrs, mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (NerveIso.meet_iff e h x z).mp hz
  · intro hy
    exact ⟨e.symm y, (NerveIso.meet_iff e h x _).mpr (by rw [e.apply_symm_apply]; exact hy),
      e.apply_symm_apply y⟩

theorem card_hexUnits : hexUnits.card = 6 := by decide

/-- A chord of a triad's cover has at most six neighbours, and when it has six the unit vectors
are wound onto six different non-zero indices. -/
theorem hex_of_card_nbrs {a b : ZMod n} (p : ZMod n) (hc : (nbrs {0, a, b} p).card = 6) :
    (∀ u ∈ hexUnits, lat a b u ≠ 0) ∧ Set.InjOn (lat a b) hexUnits := by
  classical
  set F := hexUnits.filter fun u => lat a b u ≠ 0 with hF
  have hsub : nbrs {0, a, b} p ⊆ F.image fun u => p + lat a b u := by
    intro y hy
    obtain ⟨hpy, u, hu, hlat⟩ := (meet_triad_iff a b p y).mp (mem_filter.mp hy).2
    refine mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, ?_⟩, by rw [hlat]; ring⟩
    rw [hlat]; exact sub_ne_zero.mpr (Ne.symm hpy)
  have h1 : 6 ≤ (F.image fun u => p + lat a b u).card := hc ▸ card_le_card hsub
  have h2 : (F.image fun u => p + lat a b u).card ≤ F.card := card_image_le
  have h3 : F.card ≤ hexUnits.card := card_le_card (filter_subset _ _)
  rw [card_hexUnits] at h3
  have hFeq : F = hexUnits :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_hexUnits]; omega)
  have hinj : Set.InjOn (fun u => p + lat a b u) F :=
    card_image_iff.mp (by omega)
  refine ⟨fun u hu => ?_, fun u hu w hw huw => ?_⟩
  · have : u ∈ F := hFeq ▸ hu
    exact (mem_filter.mp this).2
  · exact hinj (by rw [hFeq]; exact hu) (by rw [hFeq]; exact hw) (by simp only [huw])

theorem IsGenericTriad.card_nbrs {a b : ZMod n} (hg : IsGenericTriad a b) (x : ZMod n) :
    (nbrs {0, a, b} x).card = 6 := by
  have : nbrs {0, a, b} x = hexUnits.image fun u => x + lat a b u := by
    ext y
    simp only [nbrs, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hy
      obtain ⟨-, u, hu, hlat⟩ := (meet_triad_iff a b x y).mp hy
      exact ⟨u, hu, by rw [hlat]; ring⟩
    · rintro ⟨u, hu, rfl⟩
      exact meet_of_unit hg.ne_zero hu (by ring)
  rw [this, card_image_of_injOn, card_hexUnits]
  intro u hu w hw huw
  exact hg.injOn hu hw (add_left_cancel huw)

/-! ### From the parallelogram law to an affine map -/

/-- A function on the indices that does not change along `a` nor along `b` is constant, when `a`
and `b` together reach every index. -/
theorem const_of_steps (F : ZMod n → ZMod n) (a b : ZMod n) (ha : ∀ x, F (x + a) = F x)
    (hb : ∀ x, F (x + b) = F x) (i j : ℕ) (hgen : (i : ZMod n) * a + (j : ZMod n) * b = 1)
    (x : ZMod n) : F x = F 0 := by
  have hka : ∀ (k : ℕ) (y : ZMod n), F (y + (k : ZMod n) * a) = F y := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      have e1 : y + ((k + 1 : ℕ) : ZMod n) * a = (y + (k : ZMod n) * a) + a := by push_cast; ring
      rw [e1, ha, ih]
  have hkb : ∀ (k : ℕ) (y : ZMod n), F (y + (k : ZMod n) * b) = F y := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      have e1 : y + ((k + 1 : ℕ) : ZMod n) * b = (y + (k : ZMod n) * b) + b := by push_cast; ring
      rw [e1, hb, ih]
  have h1 : ∀ y, F (y + 1) = F y := by
    intro y
    have e1 : y + 1 = (y + (i : ZMod n) * a) + (j : ZMod n) * b := by rw [← hgen]; ring
    rw [e1, hkb, hka]
  have hk : ∀ k : ℕ, F (k : ZMod n) = F 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, h1, ih]
  rw [← ZMod.natCast_zmod_val x]; exact hk _

/-- **The last step of the plan.** If an isomorphism of nerves moves by a constant step `a'`
along `a` and by a constant step `b'` along `b`, and `a` and `b` together reach every index
(`1` is a combination of them), then an affine map with invertible slope sends `A` onto `B`. -/
theorem affineEquiv_of_nerveIso_steps {A B : Finset (ZMod n)} (e : Equiv.Perm (ZMod n))
    (h : ∀ s : Finset (ZMod n), IsFace A s ↔ IsFace B (s.map e.toEmbedding))
    (a b a' b' : ZMod n) (ha : ∀ x, e (x + a) = e x + a') (hb : ∀ x, e (x + b) = e x + b')
    (i j : ℕ) (hgen : (i : ZMod n) * a + (j : ZMod n) * b = 1) : AffineEquiv A B := by
  have hka : ∀ (k : ℕ) (x : ZMod n), e (x + (k : ZMod n) * a) = e x + (k : ZMod n) * a' := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have e1 : x + ((k + 1 : ℕ) : ZMod n) * a = (x + (k : ZMod n) * a) + a := by push_cast; ring
      rw [e1, ha, ih]; push_cast; ring
  have hkb : ∀ (k : ℕ) (x : ZMod n), e (x + (k : ZMod n) * b) = e x + (k : ZMod n) * b' := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have e1 : x + ((k + 1 : ℕ) : ZMod n) * b = (x + (k : ZMod n) * b) + b := by push_cast; ring
      rw [e1, hb, ih]; push_cast; ring
  refine affineEquiv_of_nerveIso_step e h ((i : ZMod n) * a' + (j : ZMod n) * b') fun x => ?_
  have e1 : x + 1 = (x + (i : ZMod n) * a) + (j : ZMod n) * b := by rw [← hgen]; ring
  rw [e1, hkb, hka]; ring

/-- **The triad theorem in general position.** If the nerves of `{0, a, b}` and `{0, a', b'}` are
isomorphic, the first triad is in general position and `a`, `b` together reach every index, then
an affine map with invertible slope sends the first triad onto the second. -/
theorem affineEquiv_of_nerveIso_generic {a b a' b' : ZMod n} (hg : IsGenericTriad a b)
    (e : Equiv.Perm (ZMod n))
    (h : ∀ s : Finset (ZMod n), IsFace {0, a, b} s ↔ IsFace {0, a', b'} (s.map e.toEmbedding))
    (i j : ℕ) (hgen : (i : ZMod n) * a + (j : ZMod n) * b = 1) :
    AffineEquiv ({0, a, b} : Finset (ZMod n)) {0, a', b'} := by
  have hc : (nbrs {0, a', b'} (e 0)).card = 6 := by
    rw [← NerveIso.nbrs_map e h, card_map, hg.card_nbrs]
  obtain ⟨hnz', hinj'⟩ := hex_of_card_nbrs (e 0) hc
  have la : lat a b (1, 0) = a := by simp [lat]
  have lb : lat a b (0, 1) = b := by simp [lat]
  have lab : lat a b (1, -1) = a - b := by simp only [lat]; push_cast; ring
  have lba : lat a b (-1, 1) = b - a := by simp only [lat]; push_cast; ring
  -- the three parallelograms used
  have P1 : ∀ x, e (x + a + b) - e (x + a) = e (x + b) - e x := by
    intro x
    have := parallelogram hg hnz' hinj' e h x (u := (1, 0)) (w := (0, 1))
      (by decide) (by decide) (by decide)
    rwa [la, lb] at this
  have P2 : ∀ x, e (x + a + a) - e (x + b + a) = e (x + a) - e (x + b) := by
    intro x
    have := parallelogram hg hnz' hinj' e h (x + b) (u := (1, 0)) (w := (1, -1))
      (by decide) (by decide) (by decide)
    rw [la, lab] at this
    have e1 : x + b + a + (a - b) = x + a + a := by ring
    have e2 : x + b + (a - b) = x + a := by ring
    rwa [e1, e2] at this
  have P3 : ∀ x, e (x + b + b) - e (x + a + b) = e (x + b) - e (x + a) := by
    intro x
    have := parallelogram hg hnz' hinj' e h (x + a) (u := (0, 1)) (w := (-1, 1))
      (by decide) (by decide) (by decide)
    rw [lb, lba] at this
    have e1 : x + a + b + (b - a) = x + b + b := by ring
    have e2 : x + a + (b - a) = x + b := by ring
    rwa [e1, e2] at this
  have hba : ∀ x : ZMod n, x + b + a = x + a + b := fun x => by ring
  -- the step along `a` and the step along `b` do not depend on the chord
  have fa := const_of_steps (fun x => e (x + a) - e x) a b
    (fun x => by have p1 := P1 x; have p2 := P2 x; rw [hba] at p2; linear_combination p1 + p2)
    (fun x => by have p1 := P1 x; rw [hba]; linear_combination p1) i j hgen
  have fb := const_of_steps (fun x => e (x + b) - e x) a b
    (fun x => by have p1 := P1 x; linear_combination p1)
    (fun x => by have p1 := P1 x; have p3 := P3 x; linear_combination p1 + p3) i j hgen
  refine affineEquiv_of_nerveIso_steps e h a b (e (0 + a) - e 0) (e (0 + b) - e 0)
    (fun x => ?_) (fun x => ?_) i j hgen
  · have := fa x; linear_combination this
  · have := fb x; linear_combination this

/-- On 13 degrees the triad `{0, 1, 4}` is in general position, and no triad is on 7 to 12
degrees. -/
theorem isGenericTriad_thirteen : IsGenericTriad (1 : ZMod 13) 4 ∧
    (∀ a b : ZMod 7, ¬ IsGenericTriad a b) ∧ (∀ a b : ZMod 8, ¬ IsGenericTriad a b) ∧
    (∀ a b : ZMod 9, ¬ IsGenericTriad a b) ∧ (∀ a b : ZMod 10, ¬ IsGenericTriad a b) ∧
    (∀ a b : ZMod 11, ¬ IsGenericTriad a b) ∧ (∀ a b : ZMod 12, ¬ IsGenericTriad a b) := by
  decide +kernel

end OrbitCover
