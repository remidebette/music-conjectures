module

public import MusicConjectures.Paths.TourTable

/-!
# Eight neighbours on every large note clock

**`EightSteps.isHamiltonDecomposableInto_of_many_notes`**: `S` is a set of eight elements that
generates a finite cyclic group of more than 1 593 elements, without 0 and with the opposite of
each element. The graph splits into four Hamilton cycles. Nothing else is asked of the steps.

A step `y` cuts the note clock into *classes*: two notes are in one class if their difference is a
multiple of `y`. If some step has one class only, `EightNeighbours.lean` is enough. If not, take
the step `a` with the most classes.

If `a` has 53 classes or fewer, the conditions of the theorems are checked for all numbers of
classes in a finite table (`Four.of_few_tours`, in `TourTable.lean`).

If `a` has 54 classes or more, look at the three other steps modulo `a`.

* *One of them is a multiple of `a`* (`Four.of_dvd`). It has as many classes as `a`, so the two make
  the same tours, and `TwinSteps.lean` does it. If a third step, or its double, is a multiple of `a`
  too, these three leave many classes, and the last step has few tours for them (`Four.of_side`).
* *Twice one of them is a multiple of `a`* (`Four.of_half_in`). This is `HalfSteps.lean` or
  `StepInside.lean`. If a third step is as near, three steps have `4 M`, `2 M` and `M` or `3 M`
  classes: see below.
* *Two of them are in one class, or in opposite ones*, and `a` has order 4 or more. This is
  `TwoInOneClass.lean`, or `EachGenerates.lean` if all three are. One case is left there: the class
  has order 4. Then three steps have `4 M`, and `M` or `3 M` classes.
* *Three steps with `4 M`, and `M`, `2 M` or `3 M` classes* (`Four.of_quarters`). If the last step
  has at most `3 M - 27` classes, it has few tours for the `M` classes of the others. If `M` is 26
  or less, it has long layers, or three cycles join a part of its tours (`RoundsThenZigzag.lean`).
  If not, it has 54 classes or more, and it can take the place of `a`:
  it has no common divisor with `M`, so none of the bad cases happens for it.
* *Two of them are in one class, or in opposite ones, and `a` has order 3* (`Four.of_order_three`).
  Let the pair have `g` classes with `a`, and the last step `k`. If `k` is about `2 g` or more, the
  pair goes up together (`TwoStepsUp.lean`, `SharedGaps.lean`). If it is less than about `3 g`, the
  last step has few tours. The two ranges overlap, but for small `g` and `k`. There
  the last step has few tours for the `g` classes in other ways (`Four.of_wide_true`), one of the
  pair fills them alone (`FillingStep.lean`), or they are short layers (`ShortLayers.lean`).
* *None of these*: `a` shares no class, and `EightNeighbours.lean` does it.

Where `M` or the last number of classes is small, two more tables of `TourTable.lean` say which
theorem applies (`Four.of_table` and `Four.of_order_three`).

The bound comes from the steps of order 3. On 1 593 notes none of the theorems used here applies to
the steps 531, 59, 9 and 522. The step 531 has order 3, and 9 + 522 is a multiple of it. The step 59
makes 59 tours over the 9 classes of the three others, which have 177 elements each: more tours than
the theorems on layers take there (`Four.of_wide_true`, `Four.of_short`), and too few for
`Four.of_up`. On at most 100 notes
there is a finite check in `EightNeighboursClocks.lean`. Between the two, most choices of steps are
in one of the theorems used here, but not all are known to be.

This is part of the case of eight neighbours of a question of B. Alspach (Research problem 59,
*Discrete Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4); `EightNeighbours.lean` says
what else is claimed.
-/

@[expose] public section

namespace EightSteps
open SimpleGraph PaperLib.SimpleGraph ColourSwitch

variable {A : Type*} [AddCommGroup A]

namespace Four
open TourTable
variable {S : Finset A} {a b c d : A} [Finite A] [IsAddCyclic A]

/-- `a` has 54 classes or more and order 4 or more, no other step is a multiple of `a` or half of
one, and two steps in one class do not have order 4 modulo `a`. -/
theorem of_far (h : Four S a b c d) (index : 54 ≤ ix a) (four : 4 * ix a ≤ Nat.card A)
    (b2 : ¬ ix a ∣ 2 * ix b) (c2 : ¬ ix a ∣ 2 * ix c) (d2 : ¬ ix a ∣ 2 * ix d)
    (bc : SameClass a b c → ix a ≠ 4 * (ix b).gcd (ix a))
    (bd : SameClass a b d → ix a ≠ 4 * (ix b).gcd (ix a))
    (cd : SameClass a c d → ix a ≠ 4 * (ix c).gcd (ix a)) : Goal S := by
  have each : (ix b).gcd (ix a) = (ix c).gcd (ix a) → (ix c).gcd (ix a) = (ix d).gcd (ix a) →
      Goal S := by
    intro e f
    have b1 : (ix b).gcd (ix a) = 1 := by
      refine Nat.dvd_one.1 (h.gcd_eq ▸ Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd
        (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd ?_ ?_)))
      · rw [e]; exact Nat.gcd_dvd_left _ _
      · rw [e, f]; exact Nat.gcd_dvd_left _ _
    exact h.of_each index four b1 (e ▸ b1) (f ▸ e ▸ b1)
  by_cases k : SameClass a c d
  · by_cases l : SameClass a b c
    · exact each l.gcd k.gcd
    · exact h.of_two index four b2 c2 l k (cd k)
  by_cases l : SameClass a b c
  · by_cases l' : SameClass a b d
    · exact each l.gcd (l.gcd.symm.trans l'.gcd)
    · exact h.swap''.swap'.of_two index four d2 b2 (fun k => l' k.symm) l
        (bc l)
  · by_cases l' : SameClass a b d
    · exact h.swap'.of_two index four c2 b2 (fun k => l k.symm) l' (bd l')
    · exact h.of_many index b2 c2 d2 l l' k

/-- From 14 to 26 layers, and at most 53 tours (`TourTable.lean`). -/
theorem of_table (h : Four S a b c d) (large : 1593 < Nat.card A) {M : ℕ}
    (hM : (ix b).gcd ((ix c).gcd (ix d)) = M) (one : ix a ≠ 1) (h14 : 14 ≤ M) (h26 : M ≤ 26)
    (few : ix a ≤ 53) (parity : Odd (ix a) ∨ Even (ix b)) (kb : ix b ∣ 12 * M)
    (kc : ix c ∣ 12 * M) (kd : ix d ∣ 12 * M) : Goal S := by
  have a0 := ix_pos a
  have cop : (ix a).gcd M = 1 := by have := h.gcd_eq; rwa [hM] at this
  have dvd : ix a * M ∣ Nat.card A := Nat.Coprime.mul_dvd_of_dvd_of_dvd cop (ix_dvd a)
    (((hM ▸ Nat.gcd_dvd_left _ _ : M ∣ ix b)).trans (ix_dvd b))
  have t := below_iff.1 table_wide M (by omega) (by omega)
  rw [Bool.or_eq_true, Nat.ble_eq] at t
  have t := below_iff.1 (t.resolve_left (by omega)) (ix a) (by omega) (by omega)
  rw [cop, Bool.or_eq_true, Bool.or_eq_true] at t
  rcases t with (t | t) | t
  · exact absurd t (by decide)
  · exact h.of_wide_true (size_le dvd large) hM parity t
  · have no : ∀ {k}, k ∣ 12 * M → ¬ ix a ∣ k := fun hk h' => by
      have := Nat.le_of_dvd (by norm_num) (Nat.Coprime.dvd_of_dvd_mul_right cop (h'.trans hk))
      simp only [short, Bool.and_eq_true, Nat.ble_eq] at t
      omega
    exact h.of_short_true (size_le dvd large) hM (parity.imp_right Or.inl) (no kb) (no kc) (no kd) t

/-- One step has `4 M` classes, two others `M`, `2 M` or `3 M`. -/
theorem of_quarters (h : Four S a b c d) (large : 1593 < Nat.card A) {M : ℕ}
    (hb : ix b = 4 * M) (hc : ix c = M ∨ ix c = 2 * M ∨ ix c = 3 * M)
    (hd : ix d = M ∨ ix d = 3 * M) (ne : ix c ≠ 3 * M ∨ ix d ≠ 3 * M) (h14 : 14 ≤ M)
    (one : ix a ≠ 1) (le : ix a ≤ 4 * M) (order : 16 * M ≤ Nat.card A ∨ ix a ≤ 12) : Goal S := by
  have gM : (ix b).gcd ((ix c).gcd (ix d)) = M := by
    rw [hb]
    rcases hc with e | e | e <;> rcases hd with f | f <;> rw [e, f]
    · simp
    · simp
    · simp
    · rw [Nat.gcd_mul_right, Nat.gcd_mul_right]; norm_num
    · simp
    · exact absurd f (ne.resolve_left (absurd e))
  have cop : (ix a).Coprime M := by have := h.gcd_eq; rwa [gM] at this
  have evenb : Even (ix b) := by rw [hb]; exact ⟨2 * M, by ring⟩
  rcases Nat.lt_or_ge (ix a) 54 with few | many
  · rcases Nat.lt_or_ge 26 M with h27 | h26
    · exact h.of_side gM one (by omega) (by omega) (Or.inr evenb)
    · refine h.of_table large gM one h14 h26 (by omega) (Or.inr evenb) ?_ ?_ ?_
      · rw [hb]; exact Nat.mul_dvd_mul_right (by norm_num) M
      · rcases hc with e | e | e <;> rw [e]
        exacts [dvd_mul_left _ _, Nat.mul_dvd_mul_right (by norm_num) M,
          Nat.mul_dvd_mul_right (by norm_num) M]
      · rcases hd with e | e <;> rw [e]
        exacts [dvd_mul_left _ _, Nat.mul_dvd_mul_right (by norm_num) M]
  · have dvd : ∀ {k}, ix a ∣ k * M → ix a ∣ k := fun h => cop.dvd_of_dvd_mul_right h
    have no : ∀ {k}, 0 < k → k ≤ 8 → ¬ ix a ∣ k * M := fun k0 k8 h => by
      have := Nat.le_of_dvd k0 (dvd h); omega
    have small : ∀ k, 0 < k → (ix a).gcd (k * M) ≤ k := fun k hk => by
      rw [cop.symm.gcd_mul_right_cancel_right]; exact Nat.gcd_le_right _ hk
    have s1 := small 4 (by norm_num)
    have s2 := small 3 (by norm_num)
    have s3 := small 2 (by norm_num)
    refine h.of_far (by omega) (by omega) ?_ ?_ ?_ (fun _ => ?_) (fun _ => ?_) (fun _ => ?_)
    · rw [hb, ← mul_assoc]; exact no (by norm_num) (by norm_num)
    · rcases hc with e | e | e <;> rw [e]
      · exact no (by norm_num) (by norm_num)
      · rw [← mul_assoc]; exact no (by norm_num) (by norm_num)
      · rw [← mul_assoc]; exact no (by norm_num) (by norm_num)
    · rcases hd with e | e <;> rw [e]
      · exact no (by norm_num) (by norm_num)
      · rw [← mul_assoc]; exact no (by norm_num) (by norm_num)
    · rw [Nat.gcd_comm, hb]; omega
    · rw [Nat.gcd_comm, hb]; omega
    · rw [Nat.gcd_comm]
      rcases hc with e | e | e <;> rw [e] <;> omega

/-- The three other steps have `M` or `2 M` classes and leave `M ≥ 18`, and `a` has at most
`2 M`. -/
theorem of_twice (h : Four S a b c d) (large : 1593 < Nat.card A) {M : ℕ}
    (hM : (ix b).gcd ((ix c).gcd (ix d)) = M) (one : ix a ≠ 1) (h18 : 18 ≤ M) (le : ix a ≤ 2 * M)
    (parity : Odd (ix a) ∨ Even (ix b)) (kb : ix b ∣ 2 * M) (kc : ix c ∣ 2 * M)
    (kd : ix d ∣ 2 * M) : Goal S := by
  have up : 2 * M ∣ 12 * M := Nat.mul_dvd_mul_right (by norm_num) M
  rcases Nat.lt_or_ge 26 M with h27 | h26
  · exact h.of_side hM one (by omega) (by omega) parity
  · exact h.of_table large hM one (by omega) h26 (by omega) parity (kb.trans up) (kc.trans up)
      (kd.trans up)

/-- A second step has the same multiples as `a`, and a third step is a multiple of `a` or half of
one. -/
theorem of_three_in (h : Four S a b c d) (large : 1593 < Nat.card A) (index : 54 ≤ ix a)
    (hb : ix b = ix a) (lc : ix c ≤ ix a) (ld : ix d ≤ ix a) (one : ix d ≠ 1)
    (c2 : ix a ∣ 2 * ix c) : Goal S := by
  obtain ⟨k, hk⟩ := c2
  have c0 := ix_pos c
  have k0 : 0 < k := by rcases Nat.eq_zero_or_pos k with rfl | h; exacts [by omega, h]
  have k2 : k ≤ 2 := by
    by_contra h
    have := Nat.mul_le_mul_left (ix a) (not_le.1 h)
    omega
  have all := h.last.gcd_eq
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · -- `c` has half as many classes
    have ha : ix a = 2 * ix c := by omega
    have gM : (ix a).gcd ((ix b).gcd (ix c)) = ix c := by
      rw [hb, ha]; simp
    exact h.last.of_twice large gM one (by omega) (by omega) (Or.inr ⟨ix c, by omega⟩) ha.dvd
      (hb.trans ha).dvd (dvd_mul_left _ _)
  · have hc : ix c = ix a := by omega
    have gM : (ix a).gcd ((ix b).gcd (ix c)) = ix a := by rw [hb, hc]; simp
    rw [gM] at all
    have lt : ix d < ix a := lt_of_le_of_ne ld fun e => by rw [e, Nat.gcd_self] at all; omega
    rcases Nat.even_or_odd (ix d) with even | odd
    · rcases Nat.lt_or_ge (Nat.card A) (29 * ix a) with small | size
      · refine h.last.of_small gM (by omega) ?_ (by omega)
        obtain ⟨m, hm⟩ := ix_dvd a
        rw [hm, mul_comm 29] at small
        rw [hm, mul_comm 28]
        exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left small))
      · exact h.last.of_fills even hb (by rw [hc]) lt size
    · exact h.last.of_side gM one (by omega) (by omega) (Or.inl odd)

/-- `b` is half of a multiple of `a`, and no multiple of `a`. -/
theorem of_half_in (h : Four S a b c d) (large : 1593 < Nat.card A) (index : 54 ≤ ix a)
    (lc : ix c ≤ ix a) (ld : ix d ≤ ix a) (one : ix d ≠ 1) (one' : ix c ≠ 1)
    (hb : ix a = 2 * ix b) (nc : ¬ ix a ∣ ix c) (nd : ¬ ix a ∣ ix d) : Goal S := by
  -- one of the two others is half of a multiple of `b`
  have key : ∀ {c d : A}, Four S a b c d → ix c ≤ ix a → ix d ≤ ix a → ix d ≠ 1 →
      ¬ ix a ∣ ix c → ix b ∣ 2 * ix c → Goal S := by
    intro c d h lc ld one nc c2
    obtain ⟨k, hk⟩ := c2
    have c0 := ix_pos c
    have k0 : 0 < k := by rcases Nat.eq_zero_or_pos k with rfl | h; exacts [by omega, h]
    have k4 : k ≤ 4 := by
      by_contra h
      have := Nat.mul_le_mul_left (ix b) (not_le.1 h)
      omega
    have n4 : k ≠ 4 := by rintro rfl; exact nc ⟨1, by omega⟩
    by_cases e2 : k = 2
    · subst e2
      have hc : ix c = ix b := by omega
      have gM : (ix a).gcd ((ix b).gcd (ix c)) = ix b := by rw [hc, hb]; simp
      exact h.last.of_twice large gM one (by omega) (by omega) (Or.inr ⟨ix b, by omega⟩) hb.dvd
        (dvd_mul_left _ _) (hc ▸ dvd_mul_left _ _)
    obtain ⟨M, hM⟩ : ∃ M, ix b = 2 * M := by
      obtain rfl | rfl : k = 1 ∨ k = 3 := by omega
      · exact ⟨ix c, by omega⟩
      · exact ⟨ix b / 2, by omega⟩
    have gM : (ix a).gcd ((ix b).gcd (ix c)) = M := by
      obtain rfl | rfl : k = 1 ∨ k = 3 := by omega
      · rw [hb, hM, show ix c = M by omega, Nat.gcd_mul_left_left]
        exact Nat.gcd_eq_right ⟨4, by ring⟩
      · rw [hb, hM, show ix c = 3 * M by omega, Nat.gcd_mul_right, ← mul_assoc,
          Nat.gcd_mul_right]; norm_num
    refine h.last.of_quarters large (M := M) (by omega) (Or.inr (Or.inl hM)) ?_ (Or.inl (by omega))
      (by omega) one (by omega) ?_
    · obtain rfl | rfl : k = 1 ∨ k = 3 := by omega
      · left; omega
      · right; omega
    · -- the order of `a` is 3, or 4 or more
      have h3 := h.three_le
      rcases Nat.lt_or_ge (Nat.card A) (16 * M) with lt | ge
      · right
        obtain ⟨m, hm⟩ := ix_dvd a
        have : m = 3 := by
          have h1 : 3 ≤ m := by
            by_contra h'
            have := Nat.mul_le_mul_left (ix a) (Nat.le_of_lt_succ (not_le.1 h'))
            omega
          have h2 : m < 4 := by
            by_contra h'
            have := Nat.mul_le_mul_left (ix a) (not_lt.1 h')
            omega
          omega
        subst this
        have all := h.last.gcd_eq
        rw [gM] at all
        have dv := ix_dvd d
        rw [hm, show ix a * 3 = 12 * M by omega] at dv
        exact Nat.le_of_dvd (by norm_num) (Nat.Coprime.dvd_of_dvd_mul_right all dv)
      · exact Or.inl ge
  by_cases c2 : ix b ∣ 2 * ix c
  · exact key h lc ld one nc c2
  by_cases d2 : ix b ∣ 2 * ix d
  · exact key h.swap'' ld lc one' nd d2
  rcases Nat.lt_or_ge (Nat.card A) (10 * ix b) with small | size
  · refine h.swap.of_multiple hb ?_ c2 d2
    nlinarith
  · exact h.swap.of_half hb (by omega) size c2 d2

/-- `c` and `d` are in one class modulo `a`, of order 4. -/
theorem of_pair_four (h : Four S a b c d) (large : 1593 < Nat.card A) (index : 54 ≤ ix a)
    (four : 4 * ix a ≤ Nat.card A) (lb : ix b ≤ ix a) (lc : ix c ≤ ix a) (ld : ix d ≤ ix a)
    (one : ix b ≠ 1) (cd : SameClass a c d) (e : ix a = 4 * (ix c).gcd (ix a)) : Goal S := by
  have f := e
  rw [cd.gcd] at f
  have key : ∀ {x : A} {M : ℕ}, ix a = 4 * M → (ix x).gcd (ix a) = M → ix x ≤ ix a →
      ix x = M ∨ ix x = 3 * M := by
    intro x M h1 h2 h3
    obtain ⟨j, hj⟩ : M ∣ ix x := h2 ▸ Nat.gcd_dvd_left _ _
    have M0 : 0 < M := by have := ix_pos a; omega
    rw [hj, h1, mul_comm 4, Nat.gcd_mul_left] at h2
    have h2 : j.gcd 4 = 1 := Nat.eq_of_mul_eq_mul_left M0 (by omega)
    have j4 : j ≤ 4 := by
      rw [hj, h1, mul_comm 4] at h3
      exact Nat.le_of_mul_le_mul_left h3 M0
    interval_cases j
    · norm_num at h2
    · left; omega
    · norm_num at h2
    · right; omega
    · norm_num at h2
  obtain ⟨M, hM⟩ : ∃ M, (ix c).gcd (ix a) = M := ⟨_, rfl⟩
  rw [hM] at e
  have hc := key e hM lc
  have hd := key e (cd.gcd ▸ hM) ld
  by_cases both : ix c = 3 * M ∧ ix d = 3 * M
  · obtain ⟨c3, d3⟩ := both
    have cop : (ix b).Coprime M := by
      refine Nat.dvd_one.1 (h.gcd_eq ▸ Nat.dvd_gcd ((Nat.gcd_dvd_right _ _).trans ⟨4, by omega⟩)
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd
          ((Nat.gcd_dvd_right _ _).trans ⟨3, by omega⟩)
          ((Nat.gcd_dvd_right _ _).trans ⟨3, by omega⟩))))
    refine h.last.last.of_twins (by omega) (by omega) ?_ ?_ <;> rw [c3]
    · rintro ⟨k, hk⟩
      rw [e] at hk
      have : 8 = 3 * k := Nat.eq_of_mul_eq_mul_right (show 0 < M by omega) (by linarith)
      omega
    · intro k
      have := Nat.le_of_dvd two_pos (cop.symm.dvd_of_dvd_mul_right ((dvd_mul_left M 3).trans k))
      omega
  · exact h.swap.of_quarters large e (by tauto) hd (by tauto) (by omega) one (by omega)
      (Or.inl (by omega))

/-- A divisor of `3 a` is its common divisor with `a`, or three times that. -/
theorem eq_or_eq_three_mul {x a : ℕ} (a0 : 0 < a) (h : x ∣ 3 * a) :
    x = x.gcd a ∨ x = 3 * x.gcd a := by
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left x a
  obtain ⟨w, hw⟩ := Nat.gcd_dvd_right x a
  have g0 : 0 < x.gcd a := Nat.gcd_pos_of_pos_right _ a0
  have cop : u.Coprime w := by
    refine Nat.eq_of_mul_eq_mul_left g0 ?_
    rw [← Nat.gcd_mul_left, ← hu, ← hw, mul_one]
  have h3 : u ∣ 3 := by
    refine cop.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left g0 ?_)
    rw [← hu, mul_left_comm, ← hw]; exact h
  rcases (Nat.dvd_prime Nat.prime_three).1 h3 with rfl | rfl
  · left; rwa [mul_one] at hu
  · right; rwa [mul_comm] at hu

set_option maxHeartbeats 400000 in
/-- `a` has order 3, and `c` and `d` are in one class modulo `a`, or in opposite ones. -/
theorem of_order_three (h : Four S a b c d) (large : 1593 < Nat.card A)
    (order : Nat.card A = 3 * ix a) (b1 : ix b ≠ 1) (c1 : ix c ≠ 1) (d1 : ix d ≠ 1)
    (cd : SameClass a c d) : Goal S := by
  obtain ⟨g, hg⟩ : ∃ g, (ix c).gcd (ix a) = g := ⟨_, rfl⟩
  have hg' : (ix d).gcd (ix a) = g := cd.gcd ▸ hg
  obtain ⟨k, hk⟩ : ∃ k, (ix b).gcd (ix a) = k := ⟨_, rfl⟩
  have three : ∀ x : A, ix x = (ix x).gcd (ix a) ∨ ix x = 3 * (ix x).gcd (ix a) := fun x =>
    eq_or_eq_three_mul (ix_pos a) (order ▸ ix_dvd x)
  have tb := three b
  have tc := three c
  have td := three d
  rw [hk] at tb
  rw [hg] at tc
  rw [hg'] at td
  have g0 : 0 < g := hg ▸ Nat.gcd_pos_of_pos_left _ (ix_pos c)
  have ga : g ∣ ix a := hg ▸ Nat.gcd_dvd_right _ _
  have ka : k ∣ ix a := hk ▸ Nat.gcd_dvd_right _ _
  have kb : k ∣ ix b := hk ▸ Nat.gcd_dvd_left _ _
  have k0 : 0 < k := hk ▸ Nat.gcd_pos_of_pos_left _ (ix_pos b)
  -- not both have three times `g` classes
  have both : ¬ (ix c = 3 * g ∧ ix d = 3 * g) := by
    rintro ⟨e, f⟩
    have zero : ∀ x : A, x ∈ AddSubgroup.zmultiples a → x ∈ AddSubgroup.zmultiples c → x = 0 := by
      intro x m1 m2
      refine eq_zero_of_card_dvd_ix ?_
      have h1 := Nat.lcm_dvd (mem_iff_ix.1 m2) (mem_iff_ix.1 m1)
      have h2 := Nat.gcd_mul_lcm (ix c) (ix a)
      rw [hg, e, mul_comm 3, mul_assoc] at h2
      rw [order, ← Nat.eq_of_mul_eq_mul_left g0 h2, ← mul_comm 3 g, ← e]; exact h1
    have dc : d ∈ AddSubgroup.zmultiples c := mem_iff_ix.2 (by rw [e, f])
    have cc := AddSubgroup.mem_zmultiples c
    rcases cd with m | m
    · exact h.cd.ne (sub_eq_zero.1 (zero _ m (sub_mem cc dc)))
    · exact h.cd.ne_neg (zero _ m (add_mem cc dc))
  have g2 : 2 ≤ g := by
    by_contra h'
    obtain rfl : g = 1 := by omega
    omega
  have gM : (ix a).gcd ((ix c).gcd (ix d)) = g := by
    refine Nat.dvd_antisymm (hg ▸ Nat.dvd_gcd ?_ (Nat.gcd_dvd_left _ _)) (Nat.dvd_gcd ga
      (Nat.dvd_gcd (hg ▸ Nat.gcd_dvd_left _ _) (hg' ▸ Nat.gcd_dvd_left _ _)))
    exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have bg : (ix b).Coprime g := by have := h.swap.gcd_eq; rwa [gM] at this
  have kg : k.Coprime g := bg.coprime_dvd_left kb
  have c3 : ix c ∣ 3 * g := by
    rcases tc with e | e <;> rw [e]
    exact dvd_mul_left _ _
  have d3 : ix d ∣ 3 * g := by
    rcases td with e | e <;> rw [e]
    exact dvd_mul_left _ _
  have six : ∀ {x : A}, ix x ∣ 3 * g → k ∣ 2 * ix x → k ≤ 6 := fun {x} h1 h2 => by
    have h3 : k ∣ 6 * g := h2.trans (by
      rw [show 6 * g = 2 * (3 * g) by ring]; exact Nat.mul_dvd_mul_left 2 h1)
    exact Nat.le_of_dvd (by norm_num) (kg.dvd_of_dvd_mul_right h3)
  -- `b` has three times `k` classes, and `k` is 30 or more
  have far : ix b = 3 * k → 30 ≤ k → Goal S := by
    intro e k30
    have q : ∀ {x : A}, ix x ∣ 3 * g → ix b ≠ 4 * (ix x).gcd (ix b) := fun {x} h1 h2 => by
      have h3 : (ix x).gcd (ix b) ∣ (3 * g).gcd (3 * k) := Nat.dvd_gcd
        ((Nat.gcd_dvd_left _ _).trans h1) (e ▸ Nat.gcd_dvd_right _ _)
      rw [Nat.gcd_mul_left, Nat.gcd_comm g, kg] at h3
      have := Nat.le_of_dvd (by norm_num) h3
      omega
    refine h.swap.of_far (by omega) ?_ ?_ (fun h' => ?_) (fun h' => ?_) (fun _ => ?_) (fun _ => ?_)
      fun _ => q c3
    · obtain ⟨w, hw⟩ := ka
      have h3 := h.swap.three_le
      have w3 : 3 ≤ w := by
        rw [order, hw, e] at h3
        exact Nat.le_of_mul_le_mul_left (by linarith) (show 0 < 3 * k by omega)
      have n3 : w ≠ 3 := by
        rintro rfl
        rw [hw, e, mul_comm k, Nat.gcd_self] at hk
        omega
      have := Nat.mul_le_mul_left k (show 4 ≤ w by omega)
      omega
    · intro h'
      have h3 := Nat.dvd_gcd h' (dvd_mul_left (ix b) 2)
      rw [Nat.gcd_mul_left, Nat.gcd_comm, hk] at h3
      have := Nat.le_of_dvd (by omega) h3
      omega
    · have := six c3 (kb.trans h'); omega
    · have := six d3 (kb.trans h'); omega
    · rw [Nat.gcd_comm, hk]; omega
    · rw [Nat.gcd_comm, hk]; omega
  by_cases b3 : ix b = 3
  · rcases Nat.lt_or_ge (Nat.card A) (19 * g) with small | size
    · exact h.swap.of_small gM g2 (by omega) (by omega)
    · exact h.swap.of_index_three b3 (by rw [gM]; omega) (by rwa [gM])
  rcases Nat.lt_or_ge (Nat.card A) (29 * k) with small | size
  · rcases tb with e | e
    · obtain ⟨j, hj⟩ := ka
      have ne : ¬ (j = 9 ∧ k = 60) := by
        rintro ⟨rfl, rfl⟩
        have g9 : g ∣ 9 := kg.symm.dvd_of_dvd_mul_left (hj ▸ ga)
        have := Nat.le_of_dvd (by norm_num) g9
        interval_cases g <;> revert g9 kg <;> decide
      refine h.swap.of_multiple (u := j) (by rw [hj, e, mul_comm]) ?_ (fun h' => ?_) (fun h' => ?_)
      · have hN : Nat.card A = k * (3 * j) := by rw [order, hj]; ring
        rw [hN, mul_comm 29] at small
        have j9 : 3 * j < 29 := Nat.lt_of_mul_lt_mul_left small
        have h27 := Nat.mul_le_mul_left k (show 3 * j ≤ 27 by omega)
        rw [← hN] at h27
        have := Nat.mul_le_mul_left k (show 7 * j ≤ k + 2 by omega)
        rw [e, hN]; linarith
      · have := six c3 (kb.trans h'); omega
      · have := six d3 (kb.trans h'); omega
    · exact far e (by omega)
  have evenb : Even (ix b) → Even (ix a) := fun even => by
    have : Even k := by
      rcases tb with e | e <;> rw [e] at even
      · exact even
      · exact (Nat.even_mul.1 even).resolve_left (by decide)
    exact even_iff_two_dvd.2 (this.two_dvd.trans ka)
  by_cases up : ix c + ix d + 27 ≤ 2 * k
  · refine h.last.last.of_up cd c1 d1 (by rwa [Nat.gcd_comm, hk]) (by rwa [Nat.gcd_comm, hk]) ?_
    rcases Nat.even_or_odd g with even | odd
    · exact Or.inr (even_iff_two_dvd.2 (even.two_dvd.trans ga))
    · have o3 : Odd (3 * g) := Nat.odd_mul.2 ⟨by decide, odd⟩
      refine Or.inl ⟨?_, ?_⟩
      · rcases tc with e | e <;> rwa [e]
      · rcases td with e | e <;> rwa [e]
  by_cases f : ix b = 3 * k ∧ 30 ≤ k
  · exact far f.1 f.2
  have parity := (Nat.even_or_odd (ix b)).symm.imp_right evenb
  by_cases side : 40 ≤ g
  · exact h.swap.of_side gM b1 (by omega) (by omega) parity
  -- all numbers are small: the table for a step of order 3
  have k1 : k ≠ 1 := by rintro rfl; omega
  have le : TourTable.size (3 * (g * k)) ≤ Nat.card A :=
    size_le (order ▸ Nat.mul_dvd_mul_left 3 (kg.symm.mul_dvd_of_dvd_of_dvd ga ka)) large
  have t := below_iff.1 (below_iff.1 table_three g g2 (by omega)) k (by omega) (by omega)
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, Nat.ble_eq] at t
  by_cases sh : ix b = 3 * k ∧ TourTable.short (TourTable.size (3 * (g * k))) (3 * k) g = true
  · obtain ⟨e, sh⟩ := sh
    have n25 : 25 ≤ 3 * k := by
      simp only [TourTable.short, Bool.and_eq_true, Nat.ble_eq] at sh
      exact sh.1.1.1
    refine h.swap.of_short_true le gM (parity.imp_right Or.inl) (fun h' => ?_) (fun h' => ?_)
      (fun h' => ?_) (e ▸ sh)
    · rw [Nat.gcd_eq_left h'] at hk; omega
    · have := six c3 (kb.trans (h'.mul_left 2)); omega
    · have := six d3 (kb.trans (h'.mul_left 2)); omega
  have t : TourTable.three g k (ix b) = true := by
    rcases tb with e | e <;> rw [e]
    · exact t.1
    · exact t.2.resolve_left fun h => h.elim (fun h => f ⟨e, h⟩) fun h => sh ⟨e, h⟩
  rw [TourTable.three, Nat.Coprime.gcd_eq_one bg] at t
  generalize TourTable.size _ = N at t le
  simp only [show Nat.beq 1 1 = true from rfl, Bool.not_true, Bool.false_or, Bool.or_eq_true] at t
  rcases t with t | t
  · exact h.swap.of_wide_true le gM parity t
  · simp only [TourTable.fillsLong, Nat.gcd_self, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq,
      Nat.ble_eq] at t
    obtain ⟨⟨⟨⟨-, t2⟩, t3⟩, t4⟩, t5⟩ := t
    by_cases e : ix c = g
    · exact h.swap.swap'.of_fillsLong t2 (by rw [e, Nat.gcd_comm, hg']) (by rwa [e])
        (by rw [e]; exact t4.trans le) (by rw [e]; exact t5.imp_right (·.trans le))
    · have e : ix d = g := by omega
      exact h.swap''.swap.swap'.of_fillsLong t2 (by rw [e, Nat.gcd_comm, hg]) (by rwa [e])
        (by rw [e]; exact t4.trans le) (by rw [e]; exact t5.imp_right (·.trans le))

/-- Another step is a multiple of `a`. -/
theorem of_dvd (h : Four S a b c d) (large : 1593 < Nat.card A) (index : 54 ≤ ix a)
    (lb : ix b ≤ ix a) (lc : ix c ≤ ix a) (ld : ix d ≤ ix a) (c1 : ix c ≠ 1) (d1 : ix d ≠ 1)
    (hb : ix a ∣ ix b) : Goal S := by
  have e : ix b = ix a := le_antisymm lb (Nat.le_of_dvd (ix_pos b) hb)
  by_cases c2 : ix a ∣ 2 * ix c
  · exact h.of_three_in large index e lc ld d1 c2
  by_cases d2 : ix a ∣ 2 * ix d
  · exact h.swap''.of_three_in large index e ld lc c1 d2
  exact h.of_twins e.symm (by omega) c2 d2

/-- `a` has the most classes. -/
theorem of_max (h : Four S a b c d) (large : 1593 < Nat.card A) (lb : ix b ≤ ix a)
    (lc : ix c ≤ ix a) (ld : ix d ≤ ix a) : Goal S := by
  by_cases b1 : ix b = 1
  · exact h.swap.of_one b1
  by_cases c1 : ix c = 1
  · exact h.swap'.swap.of_one c1
  by_cases d1 : ix d = 1
  · exact h.last.of_one d1
  rcases Nat.lt_or_ge (ix a) 54 with few | index
  · -- the order of the three others
    have key : ∀ {b c d : A}, Four S a b c d → ix d ≠ 1 → ix b ≤ ix a → ix c ≤ ix b →
        ix d ≤ ix c → Goal S := fun h one h1 h2 h3 =>
      h.of_few_tours large one (by omega) h1 h2 h3
    rcases Nat.le_total (ix b) (ix c) with bc | bc <;>
      rcases Nat.le_total (ix b) (ix d) with bd | bd <;>
        rcases Nat.le_total (ix c) (ix d) with cd | cd
    · exact key h.swap'.swap''.swap' b1 ld cd bc
    · exact key h.swap'.swap'' b1 lc cd bd
    · exact key h.swap' d1 lc bc bd
    · exact key h.swap' d1 lc bc bd
    · exact key h.swap''.swap' c1 ld bd bc
    · exact key h.swap''.swap' c1 ld bd bc
    · exact key h.swap'' c1 lb bd cd
    · exact key h d1 lb bc cd
  -- another step is a multiple of `a`
  by_cases bn : ix a ∣ ix b
  · exact h.of_dvd large index lb lc ld c1 d1 bn
  by_cases cn : ix a ∣ ix c
  · exact h.swap'.of_dvd large index lc lb ld b1 d1 cn
  by_cases dn : ix a ∣ ix d
  · exact h.swap''.swap'.of_dvd large index ld lb lc b1 c1 dn
  -- or half of one
  have half : ∀ {x : A}, ix x ≤ ix a → ¬ ix a ∣ ix x → ix a ∣ 2 * ix x → ix a = 2 * ix x := by
    rintro x l n ⟨j, hj⟩
    have x0 := ix_pos x
    have j2 : j ≤ 2 := by
      by_contra h'
      have := Nat.mul_le_mul_left (ix a) (not_le.1 h')
      omega
    interval_cases j
    · omega
    · omega
    · exact absurd ⟨1, by omega⟩ n
  by_cases b2 : ix a ∣ 2 * ix b
  · exact h.of_half_in large index lc ld d1 c1 (half lb bn b2) cn dn
  by_cases c2 : ix a ∣ 2 * ix c
  · exact h.swap'.of_half_in large index lb ld d1 b1 (half lc cn c2) bn dn
  by_cases d2 : ix a ∣ 2 * ix d
  · exact h.swap''.swap'.of_half_in large index lb lc c1 b1 (half ld dn d2) bn cn
  have h3 := h.three_le
  obtain ⟨m, hm⟩ := ix_dvd a
  have m3 : 3 ≤ m := by
    rw [hm, mul_comm] at h3
    exact Nat.le_of_mul_le_mul_left h3 (ix_pos a)
  rcases Nat.lt_or_ge m 4 with lt | m4
  · obtain rfl : m = 3 := by omega
    rw [mul_comm] at hm
    by_cases cd : SameClass a c d
    · exact h.of_order_three large hm b1 c1 d1 cd
    by_cases bd : SameClass a b d
    · exact h.swap'.of_order_three large hm c1 b1 d1 bd
    by_cases bc : SameClass a b c
    · exact h.swap''.swap'.of_order_three large hm d1 b1 c1 bc
    exact h.of_many index b2 c2 d2 bc bd cd
  · have four : 4 * ix a ≤ Nat.card A := by
      rw [hm, mul_comm]; exact Nat.mul_le_mul_left _ m4
    by_contra no
    exact no (h.of_far index four b2 c2 d2
      (fun s e => no (h.swap''.swap'.of_pair_four large index four ld lb lc d1 s e))
      (fun s e => no (h.swap'.of_pair_four large index four lc lb ld c1 s e))
      fun s e => no (h.of_pair_four large index four lb lc ld b1 s e))

end Four

/-- **Eight neighbours on a large note clock.** Eight steps that generate a cyclic group of more
than 1 593 elements split its graph into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_many_notes [Finite A] [IsAddCyclic A] {S : Finset A}
    (large : 1593 < Nat.card A) (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨v, hv, st⟩ := exists_four_of_eight eight neg
    (add_self_ne_zero_of_cyclic (by rw [eight]; decide) zero neg)
  have h : Four S (v 0) (v 1) (v 2) (v 3) :=
    ⟨eight, neg, gen, hv 0, hv 1, hv 2, hv 3, st _ _ (by decide), st _ _ (by decide),
      st _ _ (by decide), st _ _ (by decide), st _ _ (by decide), st _ _ (by decide)⟩
  -- the step with the most classes first
  rcases (by omega : (ix (v 1) ≤ ix (v 0) ∧ ix (v 2) ≤ ix (v 0) ∧ ix (v 3) ≤ ix (v 0)) ∨
    (ix (v 0) ≤ ix (v 1) ∧ ix (v 2) ≤ ix (v 1) ∧ ix (v 3) ≤ ix (v 1)) ∨
    (ix (v 0) ≤ ix (v 2) ∧ ix (v 1) ≤ ix (v 2) ∧ ix (v 3) ≤ ix (v 2)) ∨
    (ix (v 0) ≤ ix (v 3) ∧ ix (v 1) ≤ ix (v 3) ∧ ix (v 2) ≤ ix (v 3))) with
    ⟨l, m, n⟩ | ⟨l, m, n⟩ | ⟨l, m, n⟩ | ⟨l, m, n⟩
  · exact h.of_max large l m n
  · exact h.swap.of_max large l m n
  · exact h.swap'.swap.of_max large l m n
  · exact h.last.of_max large l m n

end EightSteps
