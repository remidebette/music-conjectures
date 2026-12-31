module

public import MusicConjectures.Paths.StepIndices

/-!
# Eight neighbours on every large note clock

**`EightSteps.isHamiltonDecomposableInto_of_many_notes`**: `S` is a set of eight elements that
generates a finite cyclic group of more than 18 400 elements, without 0 and with the opposite of
each element. The graph splits into four Hamilton cycles. Nothing else is asked of the steps.

A step `y` cuts the note clock into *classes*: two notes are in one class if their difference is a
multiple of `y`. If some step has one class only, `EightNeighbours.lean` is enough. If not, take
the step `a` with the most classes.

If `a` has 53 classes or fewer (`Four.of_few`), look at the common divisors.

* *Two steps generate the note clock.* They carry the two others (`EightNeighboursHost.lean`), if
  these leave 35 classes or fewer. If they leave more, they have as many classes as each other, and
  `TwinSteps.lean` does it, but for some cases where three steps leave many layers.
* *No two do.* Then three steps leave an odd number of layers, 3 or more, and the last step has few
  tours for them (`Four.of_odd_share`). For some step has an odd number `n` of classes. It has a
  common divisor with each of the three others. Three odd numbers without common divisors, two by
  two, have a product of 105 or more, and `n` is 53 or less: so two of the three common divisors
  have one together. This is `ZigzagTours.lean`, or `LeafTour.lean` if there are 3 layers and
  the last step has an even number of tours. Example: the steps 10, 6, 12 and 15 on 61 200 notes,
  where 6, 12 and 15 leave 3 layers and 10 makes 10 tours.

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
  has at most `3 M - 39` classes, it has few tours for the `M` classes of the others. If `M` is 40
  or less, it has long layers, or three cycles join a part of its tours (`RoundsThenZigzag.lean`).
  If not, it has 54 classes or more, and it can take the place of `a`:
  it has no common divisor with `M`, so none of the bad cases happens for it.
* *Two of them are in one class, or in opposite ones, and `a` has order 3* (`Four.of_order_three`).
  Let the pair have `g` classes with `a`, and the last step `k`. If `k` is about `2 g` or more, the
  pair goes up together (`TwoStepsUp.lean`, `SharedGaps.lean`). If it is less than about `3 g`, the
  last step has few tours. The two ranges overlap, but for small `g` and `k`. There two steps that
  generate the note clock carry the two others (`EightNeighboursHost.lean`).
* *None of these*: `a` shares no class, and `EightNeighbours.lean` does it.

The bound comes from three steps with as many classes as each other, up to 53, and a last step with
an even number of them. Example of the hardest kind: steps with 53, 53, 53 and 52 classes. On at
most 100 notes, `EightNeighboursClocks.lean` is a finite check. Between the two, many choices of
steps are in one of the theorems used here, but not all are known to be.

This is part of the case of eight neighbours of a question of B. Alspach (Research problem 59,
*Discrete Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4); `EightNeighbours.lean` says
what else is claimed.
-/

@[expose] public section

namespace EightSteps
open SimpleGraph PaperLib.SimpleGraph ColourSwitch

variable {A : Type*} [AddCommGroup A]

namespace Four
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

/-- From 18 to 57 layers, or an odd number from 14 on, and not many more tours. -/
theorem of_long_or_rounds (h : Four S a b c d) (large : 18400 < Nat.card A) {M : ℕ}
    (hM : (ix b).gcd ((ix c).gcd (ix d)) = M) (one : ix a ≠ 1) (h14 : 14 ≤ M)
    (h18 : 18 ≤ M ∨ Odd M) (h57 : M ≤ 57) (le : ix a ≤ 3 * M + 40 ∨ 18 ≤ M ∧ ix a ≤ 87)
    (parity : Odd (ix a) ∨ Even (ix b)) : Goal S := by
  rcases Nat.lt_or_ge (ix a) 21 with few | many
  · refine h.of_layers hM one (by omega) h18 ?_ parity
    have : (6 * ix a + 17) * M ≤ (6 * 20 + 17) * 57 := Nat.mul_le_mul (by omega) h57
    omega
  · refine h.of_rounds hM (by omega) many ?_ (by omega) parity
    have h1 : (6 * ix a + 71) * M ≤ (18 * M + 311) * M := Nat.mul_le_mul_right _ (by omega)
    have h2 : (18 * M + 311) * M = 18 * M * M + 311 * M := by ring
    omega

/-- One step has `4 M` classes, two others `M`, `2 M` or `3 M`. -/
theorem of_quarters (h : Four S a b c d) (large : 18400 < Nat.card A) {M : ℕ}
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
  have small : ∀ k, 0 < k → (ix a).gcd (k * M) ≤ k := fun k hk => by
    rw [cop.symm.gcd_mul_right_cancel_right]; exact Nat.gcd_le_right _ hk
  rcases Nat.lt_or_ge 40 M with h41 | h40
  · rcases Nat.lt_or_ge (3 * M) (ix a + 39) with far | near
    · have dvd : ∀ {k}, ix a ∣ k * M → ix a ∣ k := fun h => cop.dvd_of_dvd_mul_right h
      have no : ∀ {k}, 0 < k → k ≤ 8 → ¬ ix a ∣ k * M := fun k0 k8 h => by
        have := Nat.le_of_dvd k0 (dvd h); omega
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
    · exact h.of_side gM one (by omega) near (Or.inr (by rw [hb]; exact ⟨2 * M, by ring⟩))
  · by_cases h18 : 18 ≤ M ∨ Odd M
    · exact h.of_long_or_rounds large gM one h14 h18 (by omega) (Or.inl (by omega))
        (Or.inr (by rw [hb]; exact ⟨2 * M, by ring⟩))
    -- `M` is 14 or 16: `a` and `b` generate the group
    rw [not_or, Nat.not_odd_iff_even] at h18
    have a2 : (ix a).Coprime 2 := cop.coprime_dvd_right h18.2.two_dvd
    have gen : (ix a).gcd (ix b) = 1 := by
      rw [hb, show 4 * M = 2 * (2 * M) by ring]
      exact a2.mul_right (a2.mul_right cop)
    refine h.of_pair gen (M := (ix c).gcd (ix d)) rfl (s := 68) (t := 51) (by omega) (by omega)
      (by omega) (by omega) ?_
    have : (ix c).gcd (ix d) = M := by
      rcases hc with e | e | e <;> rcases hd with f | f <;> rw [e, f]
      · simp
      · simp
      · simp
      · rw [Nat.gcd_mul_right]; norm_num
      · simp
      · exact absurd f (ne.resolve_left (absurd e))
    omega

/-- The three other steps leave `M ≥ 18` classes, and `a` has at most `2 M`. -/
theorem of_twice (h : Four S a b c d) (large : 18400 < Nat.card A) {M : ℕ}
    (hM : (ix b).gcd ((ix c).gcd (ix d)) = M) (one : ix a ≠ 1) (h18 : 18 ≤ M) (le : ix a ≤ 2 * M)
    (parity : Odd (ix a) ∨ Even (ix b)) : Goal S := by
  rcases Nat.lt_or_ge 40 M with h41 | h40
  · exact h.of_side hM one (by omega) (by omega) parity
  · exact h.of_long_or_rounds large hM one (by omega) (Or.inl h18) (by omega) (Or.inl (by omega))
      parity

/-- A second step has the same multiples as `a`, and a third step is a multiple of `a` or half of
one. -/
theorem of_three_in (h : Four S a b c d) (large : 18400 < Nat.card A) (index : 54 ≤ ix a)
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
    exact h.last.of_twice large gM one (by omega) (by omega) (Or.inr ⟨ix c, by omega⟩)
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
theorem of_half_in (h : Four S a b c d) (large : 18400 < Nat.card A) (index : 54 ≤ ix a)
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
      exact h.last.of_twice large gM one (by omega) (by omega) (Or.inr ⟨ix b, by omega⟩)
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
  · refine h.swap.of_multiple ⟨2, by omega⟩ ?_ c2 d2
    nlinarith
  · exact h.swap.of_half hb (by omega) size c2 d2

/-- `c` and `d` are in one class modulo `a`, of order 4. -/
theorem of_pair_four (h : Four S a b c d) (large : 18400 < Nat.card A) (index : 54 ≤ ix a)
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

/-- `a` and `b` generate the group and make few tours, and `d` has order 3. -/
theorem of_short (h : Four S a b c d) {g k : ℕ} (large : 0 < Nat.card A)
    (hd : Nat.card A = 3 * ix d) (ab : (ix a).gcd (ix b) = 1) (hg : (ix c).gcd (ix d) = g)
    (hk : (ix a).gcd (ix d) = k) (ag : (ix a).gcd g = 1) (ck : (ix c).gcd k = 1) (k1 : k ≠ 1)
    {t : ℕ} (la : ix a ≤ t) (lb : ix b ≤ t) (size : (20 * t + 29) * g ≤ Nat.card A) :
    Goal S := by
  refine h.of_host ab hg ag la lb (by nlinarith) ?_
  refine (Nat.even_or_odd g).symm.imp_right fun even =>
    ⟨by nlinarith, fun u hu v hv e => ?_⟩
  -- the subgroup of `a` and `d` holds neither `c` nor `2 c`
  have hH : (AddSubgroup.closure {a, d}).index = k := by rw [index_pair, hk]
  have ma : a ∈ AddSubgroup.closure {a, d} := AddSubgroup.subset_closure (by simp)
  have md : d ∈ AddSubgroup.closure {a, d} := AddSubgroup.subset_closure (by simp)
  generalize AddSubgroup.closure {a, d} = H at hH ma md
  have c2 : c + c ∉ H := by
    rw [add_self_mem_iff, hH]
    intro m
    have h2 : k ∣ 2 := (Nat.Coprime.symm ck).dvd_of_dvd_mul_right m
    have := Nat.le_of_dvd two_pos h2
    have k2 : k = 2 := by
      have : k ≠ 0 := by rintro rfl; omega
      omega
    have h3 : 2 ∣ (ix a).gcd g := Nat.dvd_gcd (k2 ▸ hk ▸ Nat.gcd_dvd_left _ _) even.two_dvd
    omega
  have c1 : c ∉ H := fun m => c2 (add_mem m m)
  have d3 : (3 : ℕ) • d = 0 := by
    have h1 := ix_mul_order d
    have : addOrderOf d = 3 := Nat.eq_of_mul_eq_mul_left (ix_pos d) (by linarith)
    rw [← this]; exact addOrderOf_nsmul_eq_zero d
  -- three times `g a` is not 0
  have z : (3 : ℕ) • (v - u) ≠ 0 := by
    rw [← e, add_sub_cancel_right, ← mul_nsmul']
    intro h0
    have h1 := Nat.le_of_dvd (by
      have := even
      rcases Nat.eq_zero_or_pos g with rfl | h
      · have := ix_pos a; rw [Nat.gcd_zero_right] at ag
        rw [Nat.gcd_eq_zero_iff] at hg; have := ix_pos c; omega
      · omega) (addOrderOf_dvd_of_nsmul_eq_zero h0)
    have h2 := ix_mul_order a
    have := Nat.mul_le_mul la h1
    nlinarith
  have m : v - u ∈ H := by rw [← e, add_sub_cancel_right]; exact nsmul_mem ma g
  have z' : ∀ {x : A}, x = v - u → (3 : ℕ) • x = 0 → False := fun h1 h2 => z (h1 ▸ h2)
  have dd : ∀ j : ℤ, (3 : ℕ) • (j • d) = 0 := fun j => by rw [smul_comm, d3, smul_zero]
  have out : ∀ {j : ℤ}, v - u = c + j • d → False := fun {j} h1 => c1 (by
    rw [h1] at m; simpa using sub_mem m (zsmul_mem md j))
  have out' : ∀ {j : ℤ}, v - u = -c + j • d → False := fun {j} h1 => c1 (by
    rw [h1] at m; simpa using sub_mem m (zsmul_mem md j))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with hu | hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv | hv <;>
    rw [hu, hv] at m z' out out' <;> first
      | exact z' (x := (0 : ℤ) • d) (by module) (dd _)
      | exact z' (x := (1 : ℤ) • d) (by module) (dd _)
      | exact z' (x := (-1 : ℤ) • d) (by module) (dd _)
      | exact z' (x := (2 : ℤ) • d) (by module) (dd _)
      | exact z' (x := (-2 : ℤ) • d) (by module) (dd _)
      | exact out (j := 0) (by module)
      | exact out (j := 1) (by module)
      | exact out (j := -1) (by module)
      | exact out' (j := 0) (by module)
      | exact out' (j := 1) (by module)
      | exact out' (j := -1) (by module)
      | exact c2 (by convert m using 1; module)
      | exact c2 (by convert neg_mem m using 1; module)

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

/-- The size that `of_short` asks for. -/
theorem exists_few {n b c d g : ℕ} (large : 18400 < n) (hb : b ≤ 87) (hg : g ≤ 17) (hc : c ≤ 3 * g)
    (hd : d ≤ 3 * g) (few : ¬ (4 ≤ g ∧ 21 ≤ b)) :
    ∃ t, b ≤ t ∧ c ≤ t ∧ d ≤ t ∧ (20 * t + 29) * g ≤ n := by
  rcases Nat.lt_or_ge g 4 with g4 | g4
  · exact ⟨87, by omega, by omega, by omega, by omega⟩
  · exact ⟨51, by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 400000 in
/-- `a` has order 3, and `c` and `d` are in one class modulo `a`, or in opposite ones. -/
theorem of_order_three (h : Four S a b c d) (large : 18400 < Nat.card A)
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
    · refine h.swap.of_multiple (e ▸ ka) (by rw [e]; nlinarith) (fun h' => ?_) (fun h' => ?_)
      · have := six c3 (kb.trans h'); omega
      · have := six d3 (kb.trans h'); omega
    · exact far e (by omega)
  have evenb : Even (ix b) → Even (ix a) := fun even => by
    have : Even k := by
      rcases tb with e | e <;> rw [e] at even
      · exact even
      · exact (Nat.even_mul.1 even).resolve_left (by decide)
    exact even_iff_two_dvd.2 (this.two_dvd.trans ka)
  by_cases up : ix c + ix d + 38 ≤ 2 * k
  · refine h.last.last.of_up cd c1 d1 (by rwa [Nat.gcd_comm, hk]) (by rwa [Nat.gcd_comm, hk]) ?_
    rcases Nat.even_or_odd g with even | odd
    · exact Or.inr (even_iff_two_dvd.2 (even.two_dvd.trans ga))
    · have o3 : Odd (3 * g) := Nat.odd_mul.2 ⟨by decide, odd⟩
      refine Or.inl ⟨?_, ?_⟩
      · rcases tc with e | e <;> rwa [e]
      · rcases td with e | e <;> rwa [e]
  by_cases side : ix b + 39 ≤ 3 * g ∧ 25 ≤ g
  · exact h.swap.of_side gM b1 side.2 side.1 ((Nat.even_or_odd _).symm.imp_right evenb)
  by_cases f : ix b = 3 * k ∧ 30 ≤ k
  · exact far f.1 f.2
  by_cases g18 : 18 ≤ g
  · exact h.swap.of_long_or_rounds large gM b1 (by omega) (Or.inl g18) (by omega) (by omega)
      ((Nat.even_or_odd _).symm.imp_right evenb)
  by_cases rounds : 4 ≤ g ∧ 21 ≤ ix b
  · refine h.swap.of_rounds gM rounds.1 rounds.2 ?_ (by omega)
      ((Nat.even_or_odd _).symm.imp_right evenb)
    have : (6 * ix b + 71) * g ≤ (6 * 87 + 71) * 17 := Nat.mul_le_mul (by omega) (by omega)
    omega
  -- all numbers are small
  have k1 : k ≠ 1 := by rintro rfl; omega
  have ck : (ix c).gcd k = 1 := Nat.dvd_one.1 (kg ▸ Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
    (hg ▸ Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans ka)))
  have dk : (ix d).gcd k = 1 := Nat.dvd_one.1 (kg ▸ Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
    (hg' ▸ Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans ka)))
  obtain ⟨t, t1, t2, t3, size⟩ := exists_few large (b := ix b) (c := ix c) (d := ix d) (g := g)
    (by omega) (by omega) (by omega) (by omega) rounds
  have pos : 0 < Nat.card A := by omega
  by_cases e : ix c = g
  · exact h.swap.swap'.swap''.of_short pos order (by rw [e]; exact bg) hg' hk bg dk k1 t1 t2 size
  · have f : ix d = g := by omega
    exact h.swap''.swap.swap'.swap''.of_short pos order (by rw [f]; exact bg) hg hk bg ck k1
      t1 t3 size

/-- Another step is a multiple of `a`. -/
theorem of_dvd (h : Four S a b c d) (large : 18400 < Nat.card A) (index : 54 ≤ ix a)
    (lb : ix b ≤ ix a) (lc : ix c ≤ ix a) (ld : ix d ≤ ix a) (c1 : ix c ≠ 1) (d1 : ix d ≠ 1)
    (hb : ix a ∣ ix b) : Goal S := by
  have e : ix b = ix a := le_antisymm lb (Nat.le_of_dvd (ix_pos b) hb)
  by_cases c2 : ix a ∣ 2 * ix c
  · exact h.of_three_in large index e lc ld d1 c2
  by_cases d2 : ix a ∣ 2 * ix d
  · exact h.swap''.of_three_in large index e ld lc c1 d2
  exact h.of_twins e.symm (by omega) c2 d2

/-- Three odd numbers other than 1 with no common divisors, two by two, have a product of 105 or
more. So if they divide `n < 105`, two of them have a common divisor. -/
theorem two_share {n p q r : ℕ} (n0 : 0 < n) (n105 : n < 105) (hp : p ∣ n) (hq : q ∣ n)
    (hr : r ∣ n) (op : Odd p) (oq : Odd q) (or : Odd r) (p1 : p ≠ 1) (q1 : q ≠ 1) (r1 : r ≠ 1) :
    p.gcd q ≠ 1 ∨ p.gcd r ≠ 1 ∨ q.gcd r ≠ 1 := by
  by_contra h
  simp only [not_or, not_not] at h
  obtain ⟨pq, pr, qr⟩ := h
  have dvd : p * q * r ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (Nat.Coprime.mul_left pr qr) (Nat.Coprime.mul_dvd_of_dvd_of_dvd pq hp hq) hr
  have le := Nat.le_of_dvd n0 dvd
  obtain ⟨p', rfl⟩ := op
  obtain ⟨q', rfl⟩ := oq
  obtain ⟨r', rfl⟩ := or
  have p5 : p' ≤ 5 := by
    by_contra h
    have := Nat.mul_le_mul (Nat.mul_le_mul (show 13 ≤ 2 * p' + 1 by omega)
      (show 3 ≤ 2 * q' + 1 by omega)) (show 3 ≤ 2 * r' + 1 by omega)
    omega
  have q5 : q' ≤ 5 := by
    by_contra h
    have := Nat.mul_le_mul (Nat.mul_le_mul (show 3 ≤ 2 * p' + 1 by omega)
      (show 13 ≤ 2 * q' + 1 by omega)) (show 3 ≤ 2 * r' + 1 by omega)
    omega
  have r5 : r' ≤ 5 := by
    by_contra h
    have := Nat.mul_le_mul (Nat.mul_le_mul (show 3 ≤ 2 * p' + 1 by omega)
      (show 3 ≤ 2 * q' + 1 by omega)) (show 13 ≤ 2 * r' + 1 by omega)
    omega
  have table : ∀ p q r : Fin 6, (p.1 = 0 ∨ q.1 = 0 ∨ r.1 = 0) ∨
      ((2 * p.1 + 1).gcd (2 * q.1 + 1) ≠ 1 ∨ (2 * p.1 + 1).gcd (2 * r.1 + 1) ≠ 1 ∨
        (2 * q.1 + 1).gcd (2 * r.1 + 1) ≠ 1) ∨
      105 ≤ (2 * p.1 + 1) * (2 * q.1 + 1) * (2 * r.1 + 1) := by
    decide +kernel
  rcases table ⟨p', by omega⟩ ⟨q', by omega⟩ ⟨r', by omega⟩ with h | h | h <;> dsimp only at h
  · omega
  · exact h.elim (· pq) (·.elim (· pr) (· qr))
  · omega

/-- `b`, `c` and `d` have a common divisor `p` in their numbers of classes, one of which is odd:
they leave long layers, an odd number of them. -/
theorem of_odd_share (h : Four S a b c d) (large : 18400 < Nat.card A) (ta : ix a ≤ 53)
    (tb : ix b ≤ 53) (a3 : 3 ≤ ix a) {p : ℕ} (p1 : p ≠ 1) (pb : p ∣ ix b) (pc : p ∣ ix c)
    (pd : p ∣ ix d) (odd : Odd (ix b) ∨ Odd (ix c) ∨ Odd (ix d))
    (parity : Odd (ix a) ∨ Even (ix b) ∧ (5 ≤ p ∨ ¬ ix a ∣ ix b ∧ ¬ ix a ∣ ix c ∧ ¬ ix a ∣ ix d)) :
    Goal S := by
  obtain ⟨M, hM⟩ : ∃ M, (ix b).gcd ((ix c).gcd (ix d)) = M := ⟨_, rfl⟩
  have Mb : M ∣ ix b := hM ▸ Nat.gcd_dvd_left _ _
  have Mc : M ∣ ix c := hM ▸ (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have Md : M ∣ ix d := hM ▸ (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have oM : Odd M := by
    rcases odd with o | o | o
    exacts [o.of_dvd_nat Mb, o.of_dvd_nat Mc, o.of_dvd_nat Md]
  have pM : p ∣ M := hM ▸ Nat.dvd_gcd pb (Nat.dvd_gcd pc pd)
  have M0 : 0 < M := oM.pos
  have le := Nat.le_of_dvd M0 pM
  have M53 := (Nat.le_of_dvd (ix_pos b) Mb).trans tb
  have M1 : M ≠ 1 := by rintro rfl; exact p1 (Nat.dvd_one.1 pM)
  obtain ⟨j, hj⟩ := id oM
  refine h.of_odd_layers hM a3 oM (by omega) ?_ (parity.imp_right fun ⟨e, t⟩ => ⟨e, ?_⟩)
  · have : (6 * ix a + 29) * M ≤ (6 * 53 + 29) * 53 := Nat.mul_le_mul (by omega) M53
    omega
  · rcases Nat.lt_or_ge M 5 with lt | m5
    · refine Or.inr ⟨?_, t.resolve_left (by omega)⟩
      have : min (ix a) 11 * ix a * M ≤ 11 * 53 * 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (min_le_right _ _) ta) (by omega)
      omega
    · exact Or.inl m5

/-- `a`, `b` and `c` have a common divisor, `ix a` is odd, `ix b` and `ix d` are even. -/
theorem of_few_even (h : Four S a b c d) (large : 18400 < Nat.card A)
    (tb : ix b ≤ 53) (tc : ix c ≤ 53) (td : ix d ≤ 53) (oa : Odd (ix a)) (eb : Even (ix b))
    (ed : Even (ix d)) (ad : (ix a).gcd (ix d) ≠ 1) {p : ℕ} (p1 : p ≠ 1) (pa : p ∣ ix a)
    (pb : p ∣ ix b) (pc : p ∣ ix c) : Goal S := by
  have op := oa.of_dvd_nat pa
  have qa := Nat.gcd_dvd_left (ix a) (ix d)
  have qd := Nat.gcd_dvd_right (ix a) (ix d)
  have oq := oa.of_dvd_nat qa
  have d0 := ix_pos d
  generalize (ix a).gcd (ix d) = q at *
  have d3 : 3 ≤ ix d := by
    have := Nat.le_of_dvd d0 qd
    obtain ⟨j, hj⟩ := oq
    omega
  by_cases p5 : 5 ≤ p
  · exact h.last.swap'.of_odd_share large td tb d3 p1 pb pa pc (Or.inr (Or.inl oa))
      (Or.inr ⟨eb, Or.inl p5⟩)
  obtain rfl : p = 3 := by
    obtain ⟨j, hj⟩ := op
    omega
  have q5 : 5 ≤ q := by
    have q3 : q ≠ 3 := by
      rintro rfl
      have := Nat.dvd_gcd pa (Nat.dvd_gcd pb (Nat.dvd_gcd pc qd))
      rw [h.gcd_eq] at this
      exact absurd this (by decide)
    obtain ⟨j, hj⟩ := oq
    omega
  by_cases db : ix d ∣ ix b
  · exact h.swap.swap'.swap.of_odd_share large tc tb (Nat.le_of_dvd (ix_pos c) pc) ad
      (qd.trans db) qa qd (Or.inr (Or.inl oa)) (Or.inr ⟨eb, Or.inl q5⟩)
  by_cases dc : ix d ∣ ix c
  · exact h.swap.swap'.of_odd_share large tb tc (Nat.le_of_dvd (ix_pos b) pb) ad
      (qd.trans dc) qa qd (Or.inr (Or.inl oa))
      (Or.inr ⟨even_iff_two_dvd.2 (ed.two_dvd.trans dc), Or.inl q5⟩)
  exact h.last.swap'.of_odd_share large td tb d3 p1 pb pa pc (Or.inr (Or.inl oa))
    (Or.inr ⟨eb, Or.inr ⟨db, fun k => Nat.not_even_iff_odd.2 oa
      (even_iff_two_dvd.2 (ed.two_dvd.trans k)), dc⟩⟩)

/-- `a`, `b` and `c` have a common divisor, and `ix a` is odd. -/
theorem of_few_triple (h : Four S a b c d) (large : 18400 < Nat.card A) (ta : ix a ≤ 53)
    (tb : ix b ≤ 53) (tc : ix c ≤ 53) (td : ix d ≤ 53) (d1 : ix d ≠ 1) (oa : Odd (ix a))
    (ad : (ix a).gcd (ix d) ≠ 1) (bd : (ix b).gcd (ix d) ≠ 1) (cd : (ix c).gcd (ix d) ≠ 1)
    {p : ℕ} (p1 : p ≠ 1) (pa : p ∣ ix a) (pb : p ∣ ix b) (pc : p ∣ ix c) : Goal S := by
  have d0 := ix_pos d
  rcases Nat.even_or_odd (ix d) with ed | od
  swap
  · refine h.last.of_odd_share large td ta ?_ p1 pa pb pc (Or.inl oa) (Or.inl od)
    obtain ⟨j, hj⟩ := od
    omega
  rcases Nat.even_or_odd (ix b) with eb | ob
  · exact h.of_few_even large tb tc td oa eb ed ad p1 pa pb pc
  rcases Nat.even_or_odd (ix c) with ec | oc
  · exact h.swap'.of_few_even large tc tb td oa ec ed ad p1 pa pc pb
  have three : ∀ {x : A}, Odd (ix x) → p ∣ ix x → 3 ≤ ix x := fun {x} o m => by
    have x0 := ix_pos x
    have x1 : ix x ≠ 1 := fun e => p1 (Nat.dvd_one.1 (e ▸ m))
    obtain ⟨j, hj⟩ := o
    omega
  have qa := Nat.gcd_dvd_left (ix a) (ix d)
  have qb := Nat.gcd_dvd_left (ix b) (ix d)
  have qc := Nat.gcd_dvd_left (ix c) (ix d)
  have ra := Nat.gcd_dvd_right (ix a) (ix d)
  have rb := Nat.gcd_dvd_right (ix b) (ix d)
  have rc := Nat.gcd_dvd_right (ix c) (ix d)
  generalize (ix a).gcd (ix d) = u at *
  generalize (ix b).gcd (ix d) = v at *
  generalize (ix c).gcd (ix d) = w at *
  rcases two_share d0 (by omega) ra rb rc (oa.of_dvd_nat qa) (ob.of_dvd_nat qb)
    (oc.of_dvd_nat qc) ad bd cd with k | k | k
  · exact h.swap'.swap.of_odd_share large tc ta (three oc pc) k ((Nat.gcd_dvd_left _ _).trans qa)
      ((Nat.gcd_dvd_right _ _).trans qb) ((Nat.gcd_dvd_left _ _).trans ra) (Or.inl oa) (Or.inl oc)
  · exact h.swap.of_odd_share large tb ta (three ob pb) k ((Nat.gcd_dvd_left _ _).trans qa)
      ((Nat.gcd_dvd_right _ _).trans qc) ((Nat.gcd_dvd_left _ _).trans ra) (Or.inl oa) (Or.inl ob)
  · exact h.of_odd_share large ta tb (three oa pa) k ((Nat.gcd_dvd_left _ _).trans qb)
      ((Nat.gcd_dvd_right _ _).trans qc) ((Nat.gcd_dvd_left _ _).trans rb) (Or.inl ob) (Or.inl oa)

/-- `ix a` is odd, and no two steps generate the group. -/
theorem of_few_odd (h : Four S a b c d) (large : 18400 < Nat.card A) (ta : ix a ≤ 53)
    (tb : ix b ≤ 53) (tc : ix c ≤ 53) (td : ix d ≤ 53) (oa : Odd (ix a))
    (ab : (ix a).gcd (ix b) ≠ 1) (ac : (ix a).gcd (ix c) ≠ 1) (ad : (ix a).gcd (ix d) ≠ 1)
    (bc : (ix b).gcd (ix c) ≠ 1) (bd : (ix b).gcd (ix d) ≠ 1) (cd : (ix c).gcd (ix d) ≠ 1) :
    Goal S := by
  have one : ∀ {x y : A}, (ix x).gcd (ix y) ≠ 1 → ix y ≠ 1 := fun k e => k (by
    rw [e, Nat.gcd_one_right])
  have qa := Nat.gcd_dvd_left (ix a) (ix b)
  have qb := Nat.gcd_dvd_left (ix a) (ix c)
  have qc := Nat.gcd_dvd_left (ix a) (ix d)
  rcases two_share (ix_pos a) (by omega) qa qb qc (oa.of_dvd_nat qa) (oa.of_dvd_nat qb)
    (oa.of_dvd_nat qc) ab ac ad with k | k | k
  · exact h.of_few_triple large ta tb tc td (one ad) oa ad bd cd k
      ((Nat.gcd_dvd_left _ _).trans qa) ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  · exact h.swap''.of_few_triple large ta tb td tc (one ac) oa ac bc (by rwa [Nat.gcd_comm]) k
      ((Nat.gcd_dvd_left _ _).trans qa) ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  · exact h.swap'.swap''.of_few_triple large ta tc td tb (one ab) oa ab (by rwa [Nat.gcd_comm])
      (by rwa [Nat.gcd_comm]) k ((Nat.gcd_dvd_left _ _).trans qb)
      ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))

/-- `a` and `b` generate the group, `c` and `d` have `M ≥ 36` classes each, and `2 a` is a multiple
of `c`. -/
theorem of_few_in (h : Four S a b c d) (large : 18400 < Nat.card A) (ta : ix a ≤ 53)
    (tb : ix b ≤ 53) (b1 : ix b ≠ 1) (gen : (ix a).gcd (ix b) = 1) {M : ℕ} (h36 : 36 ≤ M)
    (hc : ix c = M) (hd : ix d = M) (a2 : M ∣ 2 * ix a) : Goal S := by
  have a0 := ix_pos a
  obtain ⟨k, hk⟩ := a2
  have k2 : k ≤ 2 := by
    by_contra h'
    have := Nat.mul_le_mul_left M (not_le.1 h')
    omega
  have size : ∀ {m}, m ≤ 53 → (6 * ix b + 17) * m ≤ 335 * 53 := fun hm =>
    Nat.mul_le_mul (by omega) hm
  interval_cases k
  · omega
  · -- three steps leave half as many layers
    have e : M = 2 * ix a := by omega
    have gM : (ix c).gcd ((ix a).gcd (ix d)) = ix a := by
      rw [hc, hd, e]; simp
    refine h.swap.swap'.of_layers gM b1 (by omega) (Or.inl (by omega)) ?_
      (Or.inr ⟨ix a, by omega⟩)
    have := size ta
    omega
  · have e : ix a = M := by omega
    have gM : (ix a).gcd ((ix c).gcd (ix d)) = M := by rw [hc, hd, e]; simp
    by_cases parity : Odd (ix b) ∨ Even (ix a)
    · refine h.swap.of_layers gM b1 (by omega) (Or.inl (by omega)) ?_ parity
      have := size (e ▸ ta)
      omega
    · simp only [not_or, Nat.not_even_iff_odd] at parity
      refine h.swap.of_host (t := 53) (by rwa [Nat.gcd_comm]) (M := M) (by rw [hc, hd]; simp)
        (by rw [← e, Nat.gcd_comm]; exact gen) tb ta ?_ (Or.inl (e ▸ parity.2))
      have : (6 * 53 + 29) * M ≤ 347 * 53 := Nat.mul_le_mul le_rfl (by omega)
      omega

/-- Two steps generate the group, and no step has more than 53 classes. -/
theorem of_few_pair (h : Four S a b c d) (large : 18400 < Nat.card A) (ta : ix a ≤ 53)
    (tb : ix b ≤ 53) (tc : ix c ≤ 53) (td : ix d ≤ 53) (gen : (ix a).gcd (ix b) = 1) :
    Goal S := by
  by_cases a1 : ix a = 1
  · exact h.of_one a1
  by_cases b1 : ix b = 1
  · exact h.swap.of_one b1
  obtain ⟨M, hM⟩ : ∃ M, (ix c).gcd (ix d) = M := ⟨_, rfl⟩
  rcases Nat.lt_or_ge M 36 with few | h36
  · refine h.of_pair gen hM ta tb tc td ?_
    have : (8 * 53 + 53) * M ≤ 477 * 35 := Nat.mul_le_mul le_rfl (by omega)
    omega
  have one : ∀ {x : A}, M ∣ ix x → ix x ≤ 53 → ix x = M := fun {x} ⟨k, hk⟩ l => by
    have x0 := ix_pos x
    have k1 : k < 2 := by
      by_contra h'
      have := Nat.mul_le_mul_left M (not_lt.1 h')
      omega
    interval_cases k <;> omega
  have hc := one (hM ▸ Nat.gcd_dvd_left _ _) tc
  have hd := one (hM ▸ Nat.gcd_dvd_right _ _) td
  by_cases a2 : M ∣ 2 * ix a
  · exact h.of_few_in large ta tb b1 gen h36 hc hd a2
  by_cases b2 : M ∣ 2 * ix b
  · exact h.swap.of_few_in large tb ta a1 (by rwa [Nat.gcd_comm]) h36 hc hd b2
  exact h.last.last.of_twins (by rw [hc, hd]) (by omega) (by rwa [hc]) (by rwa [hc])

/-- **No step has more than 53 classes.** If two steps generate the group, they carry the two
others. If not, three steps leave an odd number of layers, 3 or more, and the last step has few
tours for them. -/
theorem of_few (h : Four S a b c d) (large : 18400 < Nat.card A) (ta : ix a ≤ 53)
    (tb : ix b ≤ 53) (tc : ix c ≤ 53) (td : ix d ≤ 53) : Goal S := by
  by_cases ab : (ix a).gcd (ix b) = 1
  · exact h.of_few_pair large ta tb tc td ab
  by_cases ac : (ix a).gcd (ix c) = 1
  · exact h.swap'.of_few_pair large ta tc tb td ac
  by_cases ad : (ix a).gcd (ix d) = 1
  · exact h.swap''.swap'.of_few_pair large ta td tb tc ad
  by_cases bc : (ix b).gcd (ix c) = 1
  · exact h.swap.swap'.of_few_pair large tb tc ta td bc
  by_cases bd : (ix b).gcd (ix d) = 1
  · exact h.swap.swap''.swap'.of_few_pair large tb td ta tc bd
  by_cases cd : (ix c).gcd (ix d) = 1
  · exact h.last.last.of_few_pair large tc td ta tb cd
  have sym : ∀ {x y : A}, (ix x).gcd (ix y) ≠ 1 → (ix y).gcd (ix x) ≠ 1 := fun h => by
    rwa [Nat.gcd_comm]
  rcases Nat.even_or_odd (ix a) with ea | oa
  swap
  · exact h.of_few_odd large ta tb tc td oa ab ac ad bc bd cd
  rcases Nat.even_or_odd (ix b) with eb | ob
  swap
  · exact h.swap.of_few_odd large tb ta tc td ob (sym ab) bc bd ac ad cd
  rcases Nat.even_or_odd (ix c) with ec | oc
  swap
  · exact h.swap'.swap.of_few_odd large tc ta tb td oc (sym ac) (sym bc) cd ab ad bd
  rcases Nat.even_or_odd (ix d) with ed | od
  swap
  · exact h.last.of_few_odd large td ta tb tc od (sym ad) (sym bd) (sym cd) ab ac bc
  have := Nat.dvd_gcd ea.two_dvd (Nat.dvd_gcd eb.two_dvd (Nat.dvd_gcd ec.two_dvd ed.two_dvd))
  rw [h.gcd_eq] at this
  exact absurd this (by decide)

/-- `a` has the most classes. -/
theorem of_max (h : Four S a b c d) (large : 18400 < Nat.card A) (lb : ix b ≤ ix a)
    (lc : ix c ≤ ix a) (ld : ix d ≤ ix a) : Goal S := by
  by_cases b1 : ix b = 1
  · exact h.swap.of_one b1
  by_cases c1 : ix c = 1
  · exact h.swap'.swap.of_one c1
  by_cases d1 : ix d = 1
  · exact h.last.of_one d1
  rcases Nat.lt_or_ge (ix a) 54 with few | index
  · exact h.of_few large (by omega) (by omega) (by omega) (by omega)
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
than 18 400 elements split its graph into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_many_notes [Finite A] [IsAddCyclic A] {S : Finset A}
    (large : 18400 < Nat.card A) (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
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
