module

public import MusicConjectures.Paths.ClockPatterns
public import MusicConjectures.Paths.TourTable

/-!
# Eight neighbours on a note clock of up to 1 440 notes: which theorem applies

Four steps on `n` notes that reach all notes. Their greatest common divisors with `n` are the
numbers of classes `a ≥ b ≥ c ≥ d` of the four steps. For most choices of these numbers one of the
theorems of `StepIndices.lean` applies, and the others are written in a list `Q`, for which there
are patterns (`ClockPatterns.lean`).

* `more`: ten theorems that `TourTable.lean` does not use for more than 1 440 notes. They are tried
  with the steps in any order (`orders`).
* `row n Q`: the kernel goes through all choices of numbers of classes for `n` notes. One of the
  theorems applies, or the choice is in the list.
* `of_covered`: from the four numbers of classes to the steps. A unit brings the last step to its
  greatest common divisor with `n`.
* **`of_row`**: if the kernel has checked the row for `n`, and the choices in the list are settled,
  then all graphs with eight neighbours on `n` notes split into four Hamilton cycles.

Example: on 102 notes, the choice 17, 2, 2 and 2 is in the list. The steps 17, 2, 4 and 8 have these
numbers of classes.
-/

@[expose] public section

namespace EightSteps
namespace MiddleTable

open TourTable Four

/-! ### What the kernel computes -/

/-- There are enough classes modulo a step of order `m` with `d` classes:
`LiftedTours.EnoughClasses`. -/
def enough (m d : ℕ) : Bool :=
  Nat.beq m 3 && Nat.ble 7 d || Nat.beq m 4 && Nat.ble 24 d ||
    (Nat.beq m 5 || Nat.beq m 7 || Nat.ble 8 m) && Nat.ble (3 * m) (d + 2) || Nat.ble 54 d ||
    Nat.ble 5 m && (List.range 10).any fun t => Nat.ble (4 * t + 9) d &&
      Nat.ble (m + 2 * t) (d + 1) && (List.range (m + 1)).all fun g =>
        !Nat.beq (m % g) 0 || Nat.ble (LiftedTours.labelsKept g) t

/-- `x` is not a multiple of `a`. -/
def off (a x : ℕ) : Bool := Nat.ble 1 (x % a)

/-- More theorems, for `N` notes only: `of_multiple`, `of_fillsLong`, `of_many` or `of_two`,
`of_index_three`, `of_small`, `of_each`, `of_half`, `of_half_layers`, `of_two_tours` and
`of_pow_two`. -/
def more (N a b c d : ℕ) : Bool :=
  (Nat.beq (b % a) 0 && Nat.ble (4 * b + N) ((a + 2) * a) && off a (2 * c) && off a (2 * d)) ||
  fillsLong N a b c d ||
  (off a (2 * b) && off a (2 * c) && off a (2 * d) && !Nat.beq (b.gcd a) (c.gcd a) &&
    !Nat.beq (b.gcd a) (d.gcd a) && (!Nat.beq (c.gcd a) (d.gcd a) ||
      Nat.ble 26 a && Nat.ble (3 * a) N && !Nat.beq a (4 * c.gcd a)) && enough (N / a) a) ||
  (Nat.beq a 3 && !Nat.beq (b.gcd (c.gcd d)) 1 && Nat.ble (19 * b.gcd (c.gcd d)) N) ||
  small N a (b.gcd (c.gcd d)) ||
  (Nat.ble (4 * a) N && Nat.beq (b.gcd a) 1 && Nat.beq (c.gcd a) 1 && Nat.beq (d.gcd a) 1 &&
    enough (N / a) a) ||
  (Nat.beq b (2 * a) && Nat.ble 9 a && Nat.ble (10 * a) N && off a (2 * c) && off a (2 * d)) ||
  (Nat.ble 3 a && Nat.beq (a % 2) 1 && Nat.ble 2 b && Nat.beq (c.gcd d) (2 * b) && off a c &&
    off a d && Nat.ble (6 * a * b) N && (Nat.beq b 2 || Nat.ble ((3 * a + 26) * b) N)) ||
  (Nat.ble 3 a && Nat.beq (a % 2) 1 && Nat.ble 2 (c.gcd d) && Nat.beq b (2 * c.gcd d) &&
    !Nat.beq c (c.gcd d) && !Nat.beq d (c.gcd d) && off a c && off a d &&
    Nat.ble (6 * a * c.gcd d) N &&
    (Nat.beq (c.gcd d) 2 || Nat.ble ((3 * a + 26) * c.gcd d) N)) ||
  (Nat.ble 3 a && Nat.ble 1 (Nat.log2 (b / a)) && Nat.beq b (2 ^ Nat.log2 (b / a) * a) &&
    off a (2 * c) && off a (2 * d) && (Nat.beq ((c + d) % 2) 1 ||
      Nat.beq (a % 2) 1 && Nat.beq (c % 2) 1 && Nat.beq (d % 2) 1))

/-- `f` holds for four numbers in one of 12 orders: each one may come first, and each other one
second. -/
def orders (f : ℕ → ℕ → ℕ → ℕ → Bool) (a b c d : ℕ) : Bool :=
  let g := fun a b c d => f a b c d || f a c b d || f a d b c
  g a b c d || g b a c d || g c a b d || g d a b c

/-- A choice of numbers of classes, on `n` notes, as a number in base 1 441. -/
def code (n a b c d : ℕ) : ℕ := a + 1441 * (b + 1441 * (c + 1441 * (d + 1441 * n)))

/-- `f` of the list of the divisors of `n` from 2 to `k + 1`, before the list `D`. -/
def divisors (n : ℕ) (f : List ℕ → Bool) (k : ℕ) : List ℕ → Bool :=
  Nat.rec f (fun k next D => ClockPatterns.force (Nat.add k 2) fun d =>
    bif Nat.beq (Nat.mod n d) 0 then next (d :: D) else next D) k

/-- One of the theorems applies to each choice `a ≥ b ≥ c ≥ d ≥ 2` of divisors of `n` up to `n / 3`,
or the choice is in the list `Q`. -/
def row (n : ℕ) (Q : List ℕ) : Bool :=
  divisors n (fun D => D.all fun a => D.all fun b => Nat.blt a b || D.all fun c => Nat.blt b c ||
    D.all fun d => Nat.blt c d || !Nat.beq (a.gcd (b.gcd (c.gcd d))) 1 || settled n a b c d ||
      far n a b c d || orders (more n) a b c d || Q.any (Nat.beq (code n a b c d))) (n / 3 - 1) []

/-- `f` of the choices in `Q` that are for `l` notes or more and for less than `h`. -/
def select (l h : ℕ) (f : List ℕ → Bool) : List ℕ → List ℕ → Bool
  | [], R => f R
  | q :: Q, R => bif Nat.ble l (ClockPatterns.dig 1441 q 4) &&
      Nat.blt (ClockPatterns.dig 1441 q 4) h then select l h f Q (q :: R) else select l h f Q R

/-- The rows for `k` note clocks, from `l` notes on. -/
def rows (Q : List ℕ) (l k : ℕ) : Bool :=
  select l (l + k) (fun Q => (List.range k).all fun i => ClockPatterns.force (l + i) (row · Q)) Q []

/-! ### What the table says -/

theorem enough_of_true {m d : ℕ} (m0 : 0 < m) (h : enough m d = true) :
    LiftedTours.EnoughClasses m d := by
  simp only [enough, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, List.any_eq_true,
    List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  rcases h with (((h | h) | h) | h) | ⟨h5, t, ht, ⟨h1, h2⟩, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨t, by omega, fun g hg => ?_, h1, h2⟩, h5⟩)))
    refine (h3 g (Nat.lt_succ_of_le (Nat.le_of_dvd m0 hg))).resolve_left fun h => ?_
    exact Bool.eq_false_iff.1 h (by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hg)

theorem not_dvd_of_off {a x : ℕ} (h : off a x = true) : ¬ a ∣ x := fun h' => by
  rw [off, Nat.ble_eq, Nat.mod_eq_zero_of_dvd h'] at h; omega

theorem ne_of_beq {x y : ℕ} (h : (!Nat.beq x y) = true) : x ≠ y := fun e => by
  subst e; simp at h

section
variable {A : Type*} [AddCommGroup A] [Finite A] [IsAddCyclic A] {S : Finset A} {a b c d : A}

omit [Finite A] [IsAddCyclic A] in
theorem of_orders {f : ℕ → ℕ → ℕ → ℕ → Bool} (h : Four S a b c d)
    (H : ∀ {a b c d}, Four S a b c d → f (ix a) (ix b) (ix c) (ix d) = true → Goal S)
    (t : orders f (ix a) (ix b) (ix c) (ix d) = true) : Goal S := by
  have key : ∀ {a b c d}, Four S a b c d → (f (ix a) (ix b) (ix c) (ix d) ||
      f (ix a) (ix c) (ix b) (ix d) || f (ix a) (ix d) (ix b) (ix c)) = true → Goal S := by
    intro a b c d h t
    simp only [Bool.or_eq_true] at t
    rcases t with (t | t) | t
    exacts [H h t, H h.swap' t, H h.swap''.swap' t]
  simp only [orders] at t
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at t
  rcases t with ((t | t) | t) | t
  exacts [key h t, key h.swap t, key h.swap'.swap t, key h.last t]

theorem of_more_true (h : Four S a b c d)
    (t : more (Nat.card A) (ix a) (ix b) (ix c) (ix d) = true) : Goal S := by
  have hm : Nat.card A / ix a = addOrderOf a := by
    rw [← ix_mul_order a, Nat.mul_div_cancel_left _ (ix_pos a)]
  have m0 : 0 < addOrderOf a := addOrderOf_pos a
  rw [more, hm] at t
  iterate 9 rw [Bool.or_eq_true] at t
  obtain ((((((((t | t) | t) | t) | t) | t) | t) | t) | t) | t := t
  · -- a multiple
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at t
    obtain ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩ := t
    have e := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero t1)
    exact h.of_multiple e.symm (by rw [mul_assoc, e]; exact t2) (not_dvd_of_off t3)
      (not_dvd_of_off t4)
  · exact h.of_fillsLong_true le_rfl t
  · -- many classes
    simp only [Bool.and_eq_true, Bool.or_eq_true (Bool.not _), Nat.ble_eq] at t
    obtain ⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩ := t
    have index := enough_of_true m0 t7
    have bc : ¬ SameClass a b c := fun s => ne_of_beq t4 s.gcd
    have bd : ¬ SameClass a b d := fun s => ne_of_beq t5 s.gcd
    by_cases s : SameClass a c d
    · obtain ⟨⟨t6, t8⟩, t9⟩ := t6.resolve_left fun h => ne_of_beq h s.gcd
      exact h.of_two index t6 t8 (not_dvd_of_off t1) (not_dvd_of_off t2) bc s (ne_of_beq t9)
    · exact h.of_many index (not_dvd_of_off t1) (not_dvd_of_off t2) (not_dvd_of_off t3) bc bd s
  · simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at t
    exact h.of_index_three t.1.1 (ne_of_beq t.1.2) t.2
  · simp only [small, Bool.and_eq_true, Nat.ble_eq] at t
    exact h.of_small rfl t.1.1 t.1.2 t.2
  · simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at t
    obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩ := t
    exact h.of_each (enough_of_true m0 t5) t1 t2 t3 t4
  · simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at t
    obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩ := t
    exact h.of_half t1 t2 t3 (not_dvd_of_off t4) (not_dvd_of_off t5)
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at t
    obtain ⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩ := t
    exact h.of_half_layers t1 (Nat.odd_iff.2 t2) t3 t4 (not_dvd_of_off t5) (not_dvd_of_off t6) t7 t8
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at t
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩, t9⟩, t10⟩ := t
    exact h.of_two_tours t1 (Nat.odd_iff.2 t2) t3 t4 (ne_of_beq t5) (ne_of_beq t6)
      (not_dvd_of_off t7) (not_dvd_of_off t8) t9 t10
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at t
    obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := t
    exact h.of_pow_two t2 t3 t1 (not_dvd_of_off t4) (not_dvd_of_off t5) (by
      simp only [Nat.odd_iff]; omega)

end

theorem divisors_succ (n : ℕ) (f : List ℕ → Bool) (k : ℕ) (D : List ℕ) :
    divisors n f (k + 1) D = ClockPatterns.force (Nat.add k 2) fun d =>
      bif Nat.beq (Nat.mod n d) 0 then divisors n f k (d :: D) else divisors n f k D := rfl

theorem of_divisors {n : ℕ} {f : List ℕ → Bool} : ∀ {k : ℕ} {D : List ℕ},
    divisors n f k D = true → ∃ D', f D' = true ∧ (∀ d ∈ D, d ∈ D') ∧
      ∀ d, 2 ≤ d → d ≤ k + 1 → d ∣ n → d ∈ D'
  | 0, D, h => ⟨D, h, fun _ h => h, fun d h1 h2 => by omega⟩
  | k + 1, D, h => by
    rw [divisors_succ, ClockPatterns.force_eq] at h
    have key : ∀ {D' : List ℕ}, (k + 2 ∣ n → k + 2 ∈ D') →
        (∀ d, 2 ≤ d → d ≤ k + 1 → d ∣ n → d ∈ D') →
        ∀ d, 2 ≤ d → d ≤ k + 1 + 1 → d ∣ n → d ∈ D' := by
      intro D' h1 h2 d h3 h4 h5
      rcases Nat.lt_or_ge d (k + 2) with h | h
      · exact h2 d h3 (by omega) h5
      · obtain rfl : d = k + 2 := by omega
        exact h1 h5
    cases e : Nat.beq (Nat.mod n (Nat.add k 2)) 0 <;> rw [e] at h
    · obtain ⟨D', h1, h2, h3⟩ := of_divisors h
      refine ⟨D', h1, h2, key (fun h => ?_) h3⟩
      exact absurd (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd h)) (Bool.eq_false_iff.1 e)
    · obtain ⟨D', h1, h2, h3⟩ := of_divisors h
      exact ⟨D', h1, fun d hd => h2 d (List.mem_cons_of_mem _ hd),
        key (fun _ => h2 _ List.mem_cons_self) h3⟩

theorem of_select {l h : ℕ} {f : List ℕ → Bool} : ∀ {Q R : List ℕ}, select l h f Q R = true →
    ∃ R', f R' = true ∧ ∀ q ∈ R', q ∈ Q ∨ q ∈ R
  | [], R, t => ⟨R, t, fun _ h => Or.inr h⟩
  | q :: Q, R, t => by
    rw [select] at t
    cases e : Nat.ble l (ClockPatterns.dig 1441 q 4) && Nat.blt (ClockPatterns.dig 1441 q 4) h <;>
      rw [e] at t <;> obtain ⟨R', h1, h2⟩ := of_select t <;> refine ⟨R', h1, fun x hx => ?_⟩ <;>
      have := h2 x hx <;> simp only [List.mem_cons] at this ⊢ <;> tauto

theorem dig_code {n a b c d : ℕ} (hn : n < 1441) (ha : a < 1441) (hb : b < 1441) (hc : c < 1441)
    (hd : d < 1441) : ClockPatterns.dig 1441 (code n a b c d) 0 = a ∧
      ClockPatterns.dig 1441 (code n a b c d) 1 = b ∧
      ClockPatterns.dig 1441 (code n a b c d) 2 = c ∧
      ClockPatterns.dig 1441 (code n a b c d) 3 = d ∧
      ClockPatterns.dig 1441 (code n a b c d) 4 = n := by
  have e : code n a b c d = ∑ i ∈ Finset.range 5, ([a, b, c, d, n].getD i 0) * 1441 ^ i := by
    simp only [code, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero,
      List.getD_cons_succ]
    ring
  have key := ClockPatterns.digits_sum (B := 1441) (n := 5) (a := fun i => [a, b, c, d, n].getD i 0)
    (fun i hi => by interval_cases i <;> assumption)
  rw [← e] at key
  exact ⟨key 0 (by decide), key 1 (by decide), key 2 (by decide), key 3 (by decide),
    key 4 (by decide)⟩

/-! ### Steps with given numbers of classes -/

section
variable {n : ℕ} [NeZero n]

theorem ix_eq_gcd (x : ZMod n) : ix x = Nat.gcd x.val n := by
  have h := ix_mul_order x
  have o := ZMod.addOrderOf_coe x.val (NeZero.ne n)
  rw [ZMod.natCast_zmod_val] at o
  rw [Nat.card_zmod, o, Nat.gcd_comm] at h
  have g0 := Nat.gcd_pos_of_pos_right x.val (NeZero.pos n)
  have gd := Nat.gcd_dvd_right x.val n
  refine Nat.eq_of_mul_eq_mul_right (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) gd) g0) ?_
  rw [h, Nat.mul_div_cancel' gd]

theorem of_covered {S : Finset (ZMod n)} {a b c d : ZMod n} (h : Four S a b c d)
    (C : ClockPatterns.Covered n (ix a) (ix b) (ix c) (ix d)) : Goal S := by
  let t : ZMod n → ℕ := fun x => ClockSquares.low n x.val
  have ht : ∀ x, ((t x : ℕ) : ZMod n) = x ∨ ((t x : ℕ) : ZMod n) = -x := fun x => by
    have := ClockSquares.low_cast (n := n) x.val
    rwa [ZMod.natCast_zmod_val] at this
  have gt : ∀ x, Nat.gcd (t x) n = ix x := fun x => by
    have := ClockSquares.gcd_low (n := n) (u := 1) (Nat.coprime_one_left n) x.val
    rw [one_mul] at this
    rw [ix_eq_gcd, ← this]
  let T : Finset ℕ := {t a, t b, t c, t d}
  have full : ClockSquares.Full n T = S := by
    ext x
    rw [ClockSquares.mem_full, h.mem_iff]
    simp only [T, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
    have key : ∀ y : ZMod n, (x = (t y : ZMod n) ∨ x = -(t y : ZMod n)) ↔ (x = y ∨ -x = y) := by
      intro y
      rcases ht y with e | e <;> rw [e, neg_eq_iff_eq_neg]
      rw [neg_neg, or_comm]
    rw [key, key, key, key]
    tauto
  have low : ClockSquares.Low n T := fun s hs => by
    have m : ((s : ℕ) : ZMod n) ∈ S := full ▸ ClockSquares.mem_full.2 ⟨s, hs, Or.inl rfl⟩
    have own := h.own _ m
    have le : 2 * s ≤ n := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hs
      have : ∀ x, 2 * ClockSquares.low n x ≤ n := fun x => by unfold ClockSquares.low; omega
      rcases hs with rfl | rfl | rfl | rfl <;> exact this _
    refine ⟨Nat.pos_of_ne_zero fun e => own (by rw [e]; simp), lt_of_le_of_ne le fun e => own ?_⟩
    rw [← Nat.cast_add, ← two_mul, e, ZMod.natCast_self]
  have four : T.card = 4 := by
    have := ClockSquares.card_full low
    rw [full, h.eight] at this
    omega
  obtain ⟨u, hu, e⟩ := ClockSquares.exists_unit_low low (t := t d) (by simp [T])
  have T' : ClockSquares.times n u T = {ClockSquares.low n (u * t a), ClockSquares.low n (u * t b),
      ClockSquares.low n (u * t c), ix d} := by
    rw [← gt d, ← e]
    simp only [ClockSquares.times, T, Finset.image_insert, Finset.image_singleton]
  have card := Finset.card_image_of_injOn (ClockSquares.injOn_times hu low)
  have ok := C _ _ _ ((ClockSquares.gcd_low hu _).trans (gt a)) ((ClockSquares.gcd_low hu _).trans
    (gt b)) ((ClockSquares.gcd_low hu _).trans (gt c)) (by rw [← T']; exact card.trans four)
    (by rw [← T']; exact ClockSquares.low_times hu low)
  rw [← T'] at ok
  have ok := ClockSquares.Ok.of_unit hu ok
  rw [ClockSquares.Ok, full] at ok
  exact ok

/-- **A row of the table.** -/
theorem of_row {Q : List ℕ} (t : row n Q = true) (hQ : ∀ q ∈ Q, ClockPatterns.CoveredCode q)
    (big : n ≤ 1440) {S : Finset (ZMod n)} {a b c d : ZMod n} (h : Four S a b c d)
    (d1 : ix d ≠ 1) (ab : ix b ≤ ix a) (bc : ix c ≤ ix b) (cd : ix d ≤ ix c) : Goal S := by
  have card := Nat.card_zmod n
  obtain ⟨D, t, -, mem⟩ := of_divisors t
  have hx : ∀ {x b c d}, Four S x b c d → 2 ≤ ix x → ix x ∈ D := fun {x _ _ _} h h2 => by
    have h3 := h.three_le
    have dv := ix_dvd x
    rw [card] at h3 dv
    exact mem _ h2 (by omega) dv
  have pd := ix_pos d
  have no : ∀ {x y}, x ≤ y → Nat.blt y x ≠ true := fun h h' => by
    have := Nat.blt_eq.mp h'; omega
  have t := List.all_eq_true.1 t _ (hx h (by omega))
  have t := ((Bool.or_eq_true _ _).mp (List.all_eq_true.1 t _ (hx h.swap (by omega)))).resolve_left
    (no ab)
  have t := ((Bool.or_eq_true _ _).mp (List.all_eq_true.1 t _
    (hx h.swap'.swap (by omega)))).resolve_left (no bc)
  have t := List.all_eq_true.1 t _ (hx h.last (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at t
  rcases t with ((((t | t) | t) | t) | t) | t
  · exact absurd t (no cd)
  · exact absurd (Nat.beq_eq.mpr h.gcd_eq) (Bool.eq_false_iff.1 t)
  · exact h.of_settled_true card.ge ab bc cd t
  · exact h.of_far_true (by omega) (by omega) (by rw [card]; exact t)
  · exact of_orders h of_more_true (by rw [card]; exact t)
  · obtain ⟨q, hq, e⟩ := List.any_eq_true.1 t
    obtain rfl := Nat.eq_of_beq_eq_true e
    have lt : ∀ x : ZMod n, ix x < 1441 := fun x => by
      have := Nat.le_of_dvd (NeZero.pos n) (card ▸ ix_dvd x); omega
    have C := hQ _ hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := dig_code (Nat.lt_succ_of_le big) (lt a) (lt b) (lt c) (lt d)
    rw [ClockPatterns.CoveredCode, h1, h2, h3, h4, h5] at C
    exact of_covered h C

end

/-- The rows of the table for `l` notes or more, and less than `l + k`. -/
theorem row_of_rows {Q : List ℕ} {l k : ℕ} (t : rows Q l k = true)
    (hQ : ∀ q ∈ Q, ClockPatterns.CoveredCode q) {n : ℕ} (hl : l ≤ n) (hk : n < l + k) :
    ∃ R, row n R = true ∧ ∀ q ∈ R, ClockPatterns.CoveredCode q := by
  obtain ⟨R, t, m⟩ := of_select t
  have t := List.all_eq_true.1 t (n - l) (List.mem_range.2 (by omega))
  rw [ClockPatterns.force_eq, show l + (n - l) = n by omega] at t
  exact ⟨R, t, fun q hq => hQ q ((m q hq).resolve_right List.not_mem_nil)⟩

end MiddleTable
end EightSteps
