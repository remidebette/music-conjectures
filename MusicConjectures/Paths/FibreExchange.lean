module

public import MusicConjectures.Paths.FibreEven

/-!
# Two edges taken out of a lifted tour with switches

`W` is a tour of `n` fibres, lifted (`Wheel`), with switches `D`, and it closes at `0` or `a + b`.
Take two edges `p — P p` and `q — P q` out that no switch uses. When do the other edges, and two new
ones, still join what they joined before?

* `Wheel.exists_round`: the edges of the colour form closed walks, and each can be given a
direction:
  forwards on the lifts `0`, `a + b`, backwards on the two others (or the opposite).
* `Wheel.Keeps.of_exchange`: they do when the new edges join the two starts and the two ends for
these
  directions. They also do when the two edges lie on different closed walks: each walk stays in one
  piece without one edge.

It follows from a count (`eq_of_two_defects`): a property that changes along a permutation at two
places only changes there as often one way as the other.
-/

@[expose] public section

namespace FibreSwitches

open TurnBlocks

universe v

variable {A : Type v}

/-- A property that a permutation keeps outside two places is kept there too, if it is the same at
the
two places and the same after them, or if another property that is kept everywhere separates them.
-/
theorem eq_of_two_defects [Finite A] (R : Equiv.Perm A) (F : A → Bool) {x y : A} (xy : x ≠ y)
    (off : ∀ z, z ≠ x → z ≠ y → F (R z) = F z)
    (h : (F x = F y ∧ F (R x) = F (R y)) ∨ ∃ G : A → Bool, (∀ z, G (R z) = G z) ∧ G x ≠ G y) (z :
        A) :
    F (R z) = F z := by
  have := Fintype.ofFinite A
  let c : Bool → ℤ := fun t => bif t then 1 else 0
  have cinj : ∀ s t, c s = c t → s = t := by decide
  have key : ∀ G : A → Bool, (∀ z, G (R z) = G z) →
      c (G x) * (c (F (R x)) - c (F x)) + c (G y) * (c (F (R y)) - c (F y)) = 0 := by
    intro G hG
    have h1 := Fintype.sum_eq_add (f := fun z => c (G z) * (c (F (R z)) - c (F z))) x y xy
      fun z hz => by rw [off z hz.1 hz.2, sub_self, mul_zero]
    rw [← h1]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_zero, ← Equiv.sum_comp R fun z => c (G z) * c (F z)]
    simp only [hG]
  have both : F (R x) = F x ∧ F (R y) = F y := by
    rcases h with ⟨h1, h2⟩ | ⟨G, hG, h1⟩
    · have := key (fun _ => true) fun _ => rfl
      rw [h1, h2] at this ⊢
      have h3 : F (R y) = F y := cinj _ _ (by
        simp only [c, Bool.cond_true, one_mul] at this ⊢
        omega)
      exact ⟨h3, h3⟩
    · have h2 := key G hG
      have h3 := key (fun z => !G z) fun z => by rw [hG]
      constructor <;> apply cinj <;> revert h1 h2 h3 <;> generalize G x = g <;>
        generalize G y = g' <;> cases g <;> cases g' <;> simp [c] <;> omega
  by_cases h1 : z = x
  · rw [h1, both.1]
  by_cases h2 : z = y
  · rw [h2, both.2]
  exact off z h1 h2

variable [AddCommGroup A] {a b : A} {n : ℕ} {P : Equiv.Perm A} {f : ℕ → Fin 4 → A} {h : Fin 4}
  {D : ℕ → Bool → Bool → Bool} {W : Wheel a b n P f h} {F : A → Bool}

namespace Wheel

theorem comm_along (W : Wheel a b n P f h) (z : A) (t : Bool) :
    P (z + along a b t) = P z + along a b t := by
  rw [← spot_turnBy, W.comm]

theorem symm_along (W : Wheel a b n P f h) (z : A) (t : Bool) :
    P.symm (z + along a b t) = P.symm z + along a b t := by
  rw [Equiv.symm_apply_eq, W.comm_along, Equiv.apply_symm_apply]

/-- A choice of direction for the lifts: the same along the tour, the other one at the distance `a`
or `b`. -/
structure Side (a b : A) (P : Equiv.Perm A) (u : A → Bool) : Prop where
  go : ∀ z, u (P z) = u z
  along : ∀ z t, u (z + along a b t) = !u z

theorem exists_side (W : Wheel a b n P f h) (hh : (label true h ^^ label false h) = false) :
    ∃ u, Side a b P u := by
  obtain ⟨u, h1, h2⟩ := W.exists_mark hh
  refine ⟨u, h1, fun z t => ?_⟩
  rw [← spot_turnBy, h2]
  cases t <;> cases u z <;> rfl

/-- The next place on the closed walk through `z`: forwards where `u` holds. -/
noncomputable def next (W : Wheel a b n P f h) (D : ℕ → Bool → Bool → Bool) (u : A → Bool) (z : A)
    : A :=
  let y := bif u z then z else P.symm z
  bif W.mark D false y then z + a else bif W.mark D true y then z + b else
    bif u z then P z else y

theorem next_next (W : Wheel a b n P f h) (ha : a + a = 0) (hb : b + b = 0)
    (out : ∀ z, (W.mark D false z && W.mark D true z) = false) {u : A → Bool} (hu : Side a b P u)
    (z : A) : W.next D (fun z => !u z) (W.next D u z) = z := by
  have two : ∀ (t : Bool) (z : A), z + along a b t + along a b t = z := fun t z => by
    cases t
    exacts [by rw [add_assoc]; exact (congrArg _ ha).trans (add_zero z),
      by rw [add_assoc]; exact (congrArg _ hb).trans (add_zero z)]
  -- the place whose gap decides
  set y := bif u z then z else P.symm z with hy
  have moved : ∀ t, (bif !u (z + along a b t) then z + along a b t else
      P.symm (z + along a b t)) = y + along a b t := fun t => by
    rw [hu.along, Bool.not_not, W.symm_along, hy]
    cases u z <;> rfl
  cases h1 : W.mark D false y
  · cases h2 : W.mark D true y
    · -- no switch
      have e : W.next D u z = bif u z then P z else y := by
        simp only [next, ← hy, h1, h2, Bool.cond_false]
      rw [e]
      cases h3 : u z
      · have h4 : y = P.symm z := by rw [hy, h3]; rfl
        have h5 : u y = false := by rw [← hu.go y, h4, Equiv.apply_symm_apply, h3]
        simp only [next, Bool.cond_false, h5, Bool.not_false, Bool.cond_true, h1, h2]
        rw [h4, Equiv.apply_symm_apply]
      · have h4 : y = z := by rw [hy, h3]; rfl
        rw [h4] at h1 h2
        simp only [next, Bool.cond_true, hu.go, h3, Bool.not_true, Bool.cond_false,
            Equiv.symm_apply_apply,
          h1, h2]
    · have e : W.next D u z = z + along a b true := by
        simp only [next, ← hy, h1, h2, Bool.cond_false, Bool.cond_true]; rfl
      have h3 : W.mark D true (y + along a b true) = true := by rw [W.mark_symm, h2]
      have h4 : W.mark D false (y + along a b true) = false := by
        have := out (y + along a b true)
        rwa [h3, Bool.and_true] at this
      rw [e]
      simp only [next, moved, h3, h4, Bool.cond_false, Bool.cond_true]
      exact two true z
  · have e : W.next D u z = z + along a b false := by
      simp only [next, ← hy, h1, Bool.cond_true]; rfl
    have h3 : W.mark D false (y + along a b false) = true := by rw [W.mark_symm, h1]
    rw [e]
    simp only [next, moved, h3, Bool.cond_true]
    exact two false z

/-- **The closed walks of a tour with switches**, as one permutation. -/
theorem exists_round (W : Wheel a b n P f h) (ha : a + a = 0) (hb : b + b = 0)
    (out : ∀ z, (W.mark D false z && W.mark D true z) = false) {u : A → Bool} (hu : Side a b P u) :
    ∃ R : Equiv.Perm A, ∀ z, R z = W.next D u z := by
  refine ⟨⟨W.next D u, W.next D fun z => !u z, W.next_next ha hb out hu, fun z => ?_⟩, fun _ => rfl⟩
  have := W.next_next ha hb out (u := fun z => !u z)
    ⟨fun z => by rw [hu.go], fun z t => by rw [hu.along]⟩ z
  simpa only [Bool.not_not] using this

/-- The first end of the edge from `z` on its closed walk. -/
def start (P : Equiv.Perm A) (u : A → Bool) (z : A) : A := bif u z then z else P z

/-- The second end. -/
def finish (P : Equiv.Perm A) (u : A → Bool) (z : A) : A := bif u z then P z else z

theorem next_start (W : Wheel a b n P f h) {u : A → Bool} (hu : Side a b P u) {p : A}
    (hp : ∀ t, W.mark D t p = false) : W.next D u (start P u p) = finish P u p := by
  cases h1 : u p <;>
    simp [next, start, finish, h1, hu.go, hp]

/-- What a property keeps along the edges, it keeps along the closed walks. -/
theorem keeps_next (hu : ∀ z t, W.mark D t z = true → F (z + along a b t) = F z)
    (hi : ∀ z t, W.mark D t z = true → F (P (z + along a b t)) = F (P z)) {u : A → Bool}
    (s : Side a b P u) {z : A}
    (go : ∀ y, start P u y = z → (∀ t, W.mark D t y = false) → F (P y) = F y) :
    F (W.next D u z) = F z := by
  cases h3 : u z
  · have e : P (P.symm z) = z := Equiv.apply_symm_apply ..
    cases h1 : W.mark D false (P.symm z)
    · cases h2 : W.mark D true (P.symm z)
      · simp only [next, h3, Bool.cond_false, h1, h2]
        have h4 : u (P.symm z) = false := by rw [← s.go, e, h3]
        have := go (P.symm z) (by rw [start, h4, Bool.cond_false, e]) (Bool.forall_bool.2 ⟨h1, h2⟩)
        rw [← this, e]
      · simp only [next, h3, Bool.cond_false, h1, h2, Bool.cond_true]
        have := hi _ _ h2
        rwa [W.comm_along, e] at this
    · simp only [next, h3, Bool.cond_false, h1, Bool.cond_true]
      have := hi _ _ h1
      rwa [W.comm_along, e] at this
  · cases h1 : W.mark D false z
    · cases h2 : W.mark D true z
      · simp only [next, h3, Bool.cond_true, h1, h2, Bool.cond_false]
        exact go z (by rw [start, h3, Bool.cond_true]) (Bool.forall_bool.2 ⟨h1, h2⟩)
      · simp only [next, h3, Bool.cond_true, h1, h2, Bool.cond_false]
        exact hu _ _ h2
    · simp only [next, h3, Bool.cond_true, h1]
      exact hu _ _ h1

theorem start_inj {u : A → Bool} (s : Side a b P u) {p q : A} (e : start P u p = start P u q) :
    p = q := by
  have h1 : ∀ z, u (start P u z) = u z := fun z => by
    cases h : u z <;> simp [start, h, s.go]
  have h2 : u p = u q := by rw [← h1 p, e, h1]
  rw [start, start, h2] at e
  cases h3 : u q
  · rw [h3, Bool.cond_false, Bool.cond_false] at e
    exact P.injective e
  · rwa [h3, Bool.cond_true, Bool.cond_true] at e

/-- **Two edges out.** The other edges keep what they kept, if the property is the same at the two
starts and at the two ends, or if the two edges lie on different closed walks. -/
theorem Keeps.of_exchange [Finite A] (ha : a + a = 0) (hb : b + b = 0)
    (out : ∀ z, (W.mark D false z && W.mark D true z) = false) {u : A → Bool} (s : Side a b P u)
    {p q : A} (pq : p ≠ q) (hp : ∀ t, W.mark D t p = false) (hq : ∀ t, W.mark D t q = false)
    (go : ∀ z, z ≠ p → z ≠ q → W.mark D false z = false → W.mark D true z = false → F (P z) = F z)
    (low : ∀ t z, W.mark D t z = true → F (z + along a b t) = F z)
    (high : ∀ t z, W.mark D t z = true → F (P (z + along a b t)) = F (P z))
    (h : (F (start P u p) = F (start P u q) ∧ F (finish P u p) = F (finish P u q)) ∨
      ∃ G : A → Bool, W.Keeps D G ∧ G p ≠ G q) : W.Keeps D F := by
  obtain ⟨R, hR⟩ := W.exists_round ha hb out s
  have all := eq_of_two_defects R F (x := start P u p) (y := start P u q)
    (fun e => pq (start_inj s e)) (fun z h1 h2 => by
      rw [hR]
      exact keeps_next (fun z t => low t z) (fun z t => high t z) s fun y h3 h4 =>
        go y (fun e => h1 (by rw [← h3, e])) (fun e => h2 (by rw [← h3, e])) (h4 _) (h4 _))
    (by
      rw [hR, hR, W.next_start s hp, W.next_start s hq]
      rcases h with h | ⟨G, K, h⟩
      · exact Or.inl h
      · refine Or.inr ⟨G, fun z => ?_, fun e => h ?_⟩
        · rw [hR]
          exact keeps_next (fun z t => K.low t z) (fun z t => K.high t z) s fun y _ h4 =>
            K.go y (h4 _) (h4 _)
        · have h1 : ∀ z, (∀ t, W.mark D t z = false) → G (start P u z) = G z := fun z hz => by
            cases h2 : u z <;> simp only [start, h2, Bool.cond_false, Bool.cond_true]
            exact K.go z (hz _) (hz _)
          rwa [h1 p hp, h1 q hq] at e)
  have edge : ∀ z, (∀ t, W.mark D t z = false) → F (P z) = F z := fun z hz => by
    have := all (start P u z)
    rw [hR, W.next_start s hz] at this
    cases h2 : u z <;> simp only [start, finish, h2, Bool.cond_false, Bool.cond_true] at this
    exacts [this.symm, this]
  exact ⟨fun z h1 h2 => edge z (Bool.forall_bool.2 ⟨h1, h2⟩), low, high⟩

end Wheel

end FibreSwitches
