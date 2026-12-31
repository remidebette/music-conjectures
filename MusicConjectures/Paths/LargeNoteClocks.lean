module

public import MusicConjectures.Paths.TourTable

/-!
# Eight neighbours on every large note clock

**`EightSteps.isHamiltonDecomposableInto_of_many_notes`**: `S` is a set of eight elements that
generates a finite cyclic group of more than 1 440 elements, without 0 and with the opposite of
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
* *Two of them are in one class, or in opposite ones*. This is `TwoInOneClass.lean`, or
  `EachGenerates.lean` if all three are (`Four.of_far`). One case is left there: the class has order
  4. Then three steps have `4 M`, and `M` or `3 M` classes.
* *Three steps with `4 M`, and `M`, `2 M` or `3 M` classes* (`Four.of_quarters`). If the last step
  has at most `3 M - 27` classes, it has few tours for the `M` classes of the others. If `M` is 26
  or less, it has long layers, or three cycles join a part of its tours (`RoundsThenZigzag.lean`).
  If not, it has 54 classes or more, and it can take the place of `a`:
  it has no common divisor with `M`, so none of the bad cases happens for it.
* *None of these*: `a` shares no class, and `EightNeighbours.lean` does it.

Where `M` is small, one more table of `TourTable.lean` says which theorem applies
(`Four.of_table`).

The bound comes from the steps 45, 40, 24 and 2 on 1 440 notes: none of the theorems used here
applies to them. The step 45 has 45 classes, 4 too few for its order, which is 32. The step 2 makes
two tours only, but the three others reach all notes, so there are no layers to join them in.

On at most 100 notes there is a finite check in `EightNeighboursClocks.lean`. Between the two, most
choices of steps are in one of the theorems used here, but not all are known to be.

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

/-- From 14 to 26 layers, and at most 53 tours (`TourTable.lean`). -/
theorem of_table (h : Four S a b c d) (large : 1440 < Nat.card A) {M : ℕ}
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
theorem of_quarters (h : Four S a b c d) (large : 1440 < Nat.card A) {M : ℕ}
    (hb : ix b = 4 * M) (hc : ix c = M ∨ ix c = 2 * M ∨ ix c = 3 * M)
    (hd : ix d = M ∨ ix d = 3 * M) (ne : ix c ≠ 3 * M ∨ ix d ≠ 3 * M) (h14 : 14 ≤ M)
    (one : ix a ≠ 1) : Goal S := by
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
    refine h.of_far (.of_le many) (by omega) (by omega) (by omega) ?_ ?_ ?_ (fun _ => ?_)
      (fun _ => ?_) (fun _ => ?_)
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
theorem of_twice (h : Four S a b c d) (large : 1440 < Nat.card A) {M : ℕ}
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
theorem of_three_in (h : Four S a b c d) (large : 1440 < Nat.card A) (index : 54 ≤ ix a)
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
theorem of_half_in (h : Four S a b c d) (large : 1440 < Nat.card A) (index : 54 ≤ ix a)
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
      (by omega) one
    obtain rfl | rfl : k = 1 ∨ k = 3 := by omega
    · left; omega
    · right; omega
  by_cases c2 : ix b ∣ 2 * ix c
  · exact key h lc ld one nc c2
  by_cases d2 : ix b ∣ 2 * ix d
  · exact key h.swap'' ld lc one' nd d2
  rcases Nat.lt_or_ge (Nat.card A) (10 * ix b) with small | size
  · refine h.swap.of_multiple hb ?_ c2 d2
    nlinarith
  · exact h.swap.of_half hb (by omega) size c2 d2

/-- `c` and `d` are in one class modulo `a`, of order 4. -/
theorem of_pair_four (h : Four S a b c d) (large : 1440 < Nat.card A) (index : 54 ≤ ix a)
    (lc : ix c ≤ ix a) (ld : ix d ≤ ix a) (one : ix b ≠ 1) (cd : SameClass a c d)
    (e : ix a = 4 * (ix c).gcd (ix a)) : Goal S := by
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
  · exact h.swap.of_quarters large e (by tauto) hd (by tauto) (by omega) one

/-- Another step is a multiple of `a`. -/
theorem of_dvd (h : Four S a b c d) (large : 1440 < Nat.card A) (index : 54 ≤ ix a)
    (lb : ix b ≤ ix a) (lc : ix c ≤ ix a) (ld : ix d ≤ ix a) (c1 : ix c ≠ 1) (d1 : ix d ≠ 1)
    (hb : ix a ∣ ix b) : Goal S := by
  have e : ix b = ix a := le_antisymm lb (Nat.le_of_dvd (ix_pos b) hb)
  by_cases c2 : ix a ∣ 2 * ix c
  · exact h.of_three_in large index e lc ld d1 c2
  by_cases d2 : ix a ∣ 2 * ix d
  · exact h.swap''.of_three_in large index e ld lc c1 d2
  exact h.of_twins e.symm (by omega) c2 d2

/-- `a` has the most classes. -/
theorem of_max (h : Four S a b c d) (large : 1440 < Nat.card A) (lb : ix b ≤ ix a)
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
  by_contra no
  exact no (h.of_far (.of_le index) (by omega) b1 c1 b2 c2 d2
    (fun s e => no (h.swap''.swap'.of_pair_four large index lb lc d1 s e))
    (fun s e => no (h.swap'.of_pair_four large index lb ld c1 s e))
    fun s e => no (h.of_pair_four large index lc ld b1 s e))

end Four

/-- **Eight neighbours on a large note clock.** Eight steps that generate a cyclic group of more
than 1 440 elements split its graph into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_many_notes [Finite A] [IsAddCyclic A] {S : Finset A}
    (large : 1440 < Nat.card A) (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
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
