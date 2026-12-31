module

public import MusicConjectures.Paths.DoubledRows

/-!
# Eight neighbours: two steps in one class modulo a third, in columns

Four steps `s`, `a`, `b`, `c`, where `b - c` is a multiple of `s`. Modulo `s`, the steps `b` and `c`
are one step, taken twice. `DoubledRows.lean` puts the classes in rows along `b`, and asks for many
rows. Here the classes are in `Q` columns along `a`: the classes of `a` modulo `s` make a ring of
`G` places, and `b` and `c` go from each column to the next. There may be few places in a column,
three or more, and many columns.

Each column gets a sign, `1` or `-1`, and its places are counted so that `b` goes one place on or
back, as the sign says. Three ways through all classes share out the steps:

* The first way (`LiftedTours.stepAcross`) goes on with `b`, from column to column. No strand of it
  enters a column at the place 0: the strand that would takes one step `a` first, so that it meets
  this place inside the column.
* The second way does the same for the place 1, with `c`.
* The third way (`LiftedTours.restColumn`) takes what is left: it enters each column at the places 0
  and 1. One of these strands goes on at once, the other goes round the column.

The first two ways have `G - 1` strands, which turn by one place in each column. So each is one
cycle if the sum `n` of the signs is prime to `G - 1`. The third has two strands, which change
places in each column: it is one cycle if the number of columns is odd.

* `LiftedTours.isHamiltonDecomposableInto_of_doubled_columns`, and
  `EightSteps.isHamiltonDecomposableInto_of_doubled_columns` for a set of eight steps: four Hamilton
  cycles, if `s` has order 3 or more and enough classes, `G` and `Q` are 3 or more, `Q` is odd,
  and `Q b` is `n a` up to a multiple of `s`, for some `n = Q - 2 u` with `u` from 0 to `Q` that is
  prime to `G - 1`.
* **`EightSteps.isHamiltonDecomposableInto_of_many_columns`**: if `Q` is odd and `2 Q` is at least
  `G (G - 1)`, there is such an `n`, unless `G` is even and `Q b` is an even multiple of `a`.
  On 372 notes, the steps 93, 62, 15 and 201 are such a set, with 93 as `s` and 62 as `a`: there
  are 31 columns of 3 classes.
-/

@[expose] public section

namespace LiftedTours
open SimpleGraph Layers ColourSwitch

namespace Rows

variable {A : Type*} [AddCommGroup A] {s a b c : A} {Q G : ℕ} {δ : ZMod Q → Bool}
  {col : A → ZMod Q} {pos : A → ZMod G}

/-! ### A way that goes from column to column -/

open Classical in
/-- The next place on the way that goes on with `b`, but never enters a column at the place `h`. -/
noncomputable def _root_.LiftedTours.stepAcross (a b : A) (δ : ZMod Q → Bool) (col : A → ZMod Q)
    (pos : A → ZMod G) (h : ZMod G) (x : A) : A :=
  if pos (x + b) = h then if δ (col x) then x - a else x + a else x + b

open Classical in
/-- The next place on the third way: it takes the steps `a`, `b` and `c` that the ways for the
places 0 (with `b`) and 1 (with `c`) leave. -/
noncomputable def _root_.LiftedTours.restColumn (a b c : A) (δ : ZMod Q → Bool) (col : A → ZMod Q)
    (pos : A → ZMod G) (x : A) : A :=
  if pos (x + b) = 0 then x + b else if pos (x + b) = 1 then x + c else
    if δ (col x) then x - a else x + a

/-- The columns: `b` and `c` go to the next one, `a` goes round in one. -/
structure _root_.LiftedTours.Columns (s a b c : A) (Q G : ℕ) (δ : ZMod Q → Bool)
    (col : A → ZMod Q) (pos : A → ZMod G) : Prop where
  rows : Rows s b a a Q G δ col pos
  same : b - c ∈ AddSubgroup.zmultiples s

end Rows

namespace Columns

variable {A : Type*} [AddCommGroup A] {s a b c : A} {Q G : ℕ} {δ : ZMod Q → Bool}
  {col : A → ZMod Q} {pos : A → ZMod G}

variable (C : Columns s a b c Q G δ col pos)
include C

theorem along (x : A) (z : ℤ) : col (x + z • s) = col x ∧ pos (x + z • s) = pos x := by
  have h : ∀ (n : ℕ) y, col (y + n • s) = col y ∧ pos (y + n • s) = pos y := fun n y => by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, ← add_assoc, C.rows.row_s, C.rows.col_s]; exact ih
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · simpa using h n x
  · have := h n (x + (-(n : ℤ)) • s)
    rw [neg_smul, natCast_zsmul, neg_add_cancel_right] at this
    rw [neg_smul, natCast_zsmul]
    exact ⟨this.1.symm, this.2.symm⟩

theorem place_c (x : A) : col (x + c) = col (x + b) ∧ pos (x + c) = pos (x + b) := by
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 C.same
  have h := C.along (x + c) z
  rw [hz, show x + c + (b - c) = x + b by abel] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- `b` and `c` in the other order. -/
theorem swap : Columns s a c b Q G δ col pos where
  rows :=
    { C.rows with
      row_a := fun x => by rw [(C.place_c x).1, C.rows.row_a]
      col_a := fun x => by rw [(C.place_c x).2, C.rows.col_a] }
  same := by
    have := neg_mem C.same
    rwa [neg_sub] at this

/-- A step `a`, on or back as the sign says, comes to the place where `b` comes in the next
column. -/
theorem turn (x : A) : col (if δ (col x) then x - a else x + a) = col x ∧
    pos (if δ (col x) then x - a else x + a) = pos (x + b) := by
  have R := C.rows
  rw [R.col_a]
  split_ifs
  · exact ⟨R.row_sub x, by rw [R.col_sub]; ring⟩
  · exact ⟨R.row_b x, R.col_b x⟩

theorem across_coords {h : ZMod G} (x : A) :
    (col (stepAcross a b δ col pos h x) = col x ∧ pos (stepAcross a b δ col pos h x) = h ∧
      stepAcross a b δ col pos h x = if δ (col x) then x - a else x + a) ∨
    (col (stepAcross a b δ col pos h x) = col x + 1 ∧ pos (stepAcross a b δ col pos h x) ≠ h ∧
      stepAcross a b δ col pos h x = x + b) := by
  by_cases k : pos (x + b) = h
  · have := C.turn x
    rw [stepAcross, ite_eq_left k]
    exact Or.inl ⟨this.1, this.2.trans k, rfl⟩
  · rw [stepAcross, ite_eq_right k]
    exact Or.inr ⟨C.rows.row_a x, k, rfl⟩

theorem across_injective (h : ZMod G) : Function.Injective (stepAcross a b δ col pos h) := by
  intro x y e
  rcases C.across_coords (h := h) x with ⟨r1, c1, e1⟩ | ⟨r1, c1, e1⟩ <;>
    rcases C.across_coords (h := h) y with ⟨r2, c2, e2⟩ | ⟨r2, c2, e2⟩
  · have : col x = col y := by rw [← r1, ← r2, e]
    rw [e1, e2, this] at e
    split_ifs at e
    exacts [sub_left_injective e, add_right_cancel e]
  · exact absurd (e ▸ c1) c2
  · exact absurd (e ▸ c2) c1
  · rw [e1, e2] at e; exact add_right_cancel e

theorem across_add (h : ZMod G) (x : A) :
    stepAcross a b δ col pos h (x + s) = stepAcross a b δ col pos h x + s := by
  unfold stepAcross
  rw [show x + s + b = x + b + s by abel, C.rows.row_s, C.rows.col_s]
  split_ifs <;> abel

theorem restColumn_coords (hG : 3 ≤ G) (x : A) :
    (col (restColumn a b c δ col pos x) = col x ∧ pos (restColumn a b c δ col pos x) ≠ 0 ∧
      pos (restColumn a b c δ col pos x) ≠ 1 ∧
      restColumn a b c δ col pos x = if δ (col x) then x - a else x + a) ∨
    (col (restColumn a b c δ col pos x) = col x + 1 ∧ pos (restColumn a b c δ col pos x) = 0 ∧
      restColumn a b c δ col pos x = x + b) ∨
    (col (restColumn a b c δ col pos x) = col x + 1 ∧ pos (restColumn a b c δ col pos x) = 1 ∧
      restColumn a b c δ col pos x = x + c) := by
  have : Fact (1 < G) := ⟨by omega⟩
  by_cases k : pos (x + b) = 0
  · have e : restColumn a b c δ col pos x = x + b := by rw [restColumn, ite_eq_left k]
    rw [e]; exact Or.inr (Or.inl ⟨C.rows.row_a x, k, rfl⟩)
  by_cases k' : pos (x + b) = 1
  · have e : restColumn a b c δ col pos x = x + c := by
      rw [restColumn, ite_eq_right k, ite_eq_left k']
    rw [e]; exact Or.inr (Or.inr ⟨C.swap.rows.row_a x, (C.place_c x).2.trans k', rfl⟩)
  · have e : restColumn a b c δ col pos x = if δ (col x) then x - a else x + a := by
      rw [restColumn, ite_eq_right k, ite_eq_right k']
    have := C.turn x
    rw [e]; exact Or.inl ⟨this.1, by rwa [this.2], by rwa [this.2], rfl⟩

theorem restColumn_injective (hG : 3 ≤ G) : Function.Injective (restColumn a b c δ col pos) := by
  have : Fact (1 < G) := ⟨by omega⟩
  intro x y e
  rcases C.restColumn_coords hG x with ⟨r1, c1, d1, e1⟩ | ⟨r1, c1, e1⟩ | ⟨r1, c1, e1⟩ <;>
    rcases C.restColumn_coords hG y with ⟨r2, c2, d2, e2⟩ | ⟨r2, c2, e2⟩ | ⟨r2, c2, e2⟩
  · have : col x = col y := by rw [← r1, ← r2, e]
    rw [e1, e2, this] at e
    split_ifs at e
    exacts [sub_left_injective e, add_right_cancel e]
  · exact absurd (e ▸ c2) c1
  · exact absurd (e ▸ c2) d1
  · exact absurd (e ▸ c1) c2
  · rw [e1, e2] at e; exact add_right_cancel e
  · rw [e, c2] at c1; exact absurd c1 one_ne_zero
  · exact absurd (e ▸ c1) d2
  · rw [e, c2] at c1; exact absurd c1 zero_ne_one
  · rw [e1, e2] at e; exact add_right_cancel e

theorem restColumn_add (x : A) :
    restColumn a b c δ col pos (x + s) = restColumn a b c δ col pos x + s := by
  unfold restColumn
  rw [show x + s + b = x + b + s by abel, C.rows.row_s, C.rows.col_s]
  split_ifs <;> abel

/-- The first way, and the second, meets every class, if the sum of the signs is prime to
`G - 1`. -/
theorem across_one [NeZero Q] (hG : 3 ≤ G) (h : ZMod G)
    (co : IsCoprime (∑ k ∈ Finset.range Q, if δ (k : ZMod Q) then (-1 : ℤ) else 1) ((G : ℤ) - 1))
    {E : A → A → Prop} (eq : Equivalence E) (hE : ∀ x y, cls s x = cls s y → E x y)
    (next : ∀ x, E x (stepAcross a b δ col pos h x)) : ∀ x y, E x y := by
  have : NeZero G := ⟨by omega⟩
  have R := C.rows
  have cast : ∀ z z' : ℤ, (z : ZMod G) = z' ↔ (G : ℤ) ∣ z' - z := fun z z' =>
    ZMod.intCast_eq_intCast_iff_dvd_sub z z' G
  -- the place where a strand enters
  let e : ℤ → ZMod G := fun n => h + ((1 + n % ((G : ℤ) - 1) : ℤ) : ZMod G)
  have off : ∀ x, pos x ≠ h → ∃ n, pos x = e n := by
    intro x hx
    have lt := ZMod.val_lt (pos x - h)
    have v0 : (pos x - h).val ≠ 0 := fun k => hx (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 k))
    refine ⟨(pos x - h).val - 1, ?_⟩
    simp only [e]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp
  have on : ∀ x, pos (x + b) ≠ h → E x (x + b) := fun x k => by
    have := next x
    rwa [stepAcross, ite_eq_right k] at this
  have side : ∀ x, pos (x + b) = h → E x (if δ (col x) then x - a else x + a) := fun x k => by
    have := next x
    rwa [stepAcross, ite_eq_left k] at this
  -- the strand that would enter at `h`
  have past : ∀ x, pos (x + b) = h → ∃ z, E x z ∧ col z = col x + 1 ∧
      pos z = h + if δ (col x) then -1 else 1 := by
    intro x k
    obtain ⟨t1, t2⟩ := C.turn x
    have k2 : pos ((if δ (col x) then x - a else x + a) + b) = h + if δ (col x) then -1 else 1 := by
      rw [R.col_a, t1, t2, k]
    refine ⟨_, eq.trans (side x k) (on _ ?_), by rw [R.row_a, t1], k2⟩
    rw [k2]
    have : Fact (1 < G) := ⟨by omega⟩
    split_ifs <;> simp
  refine R.one_of_strands (w := (G : ℤ) - 1) (by omega) e (fun n n' k => by simp only [e, k]) co eq
    hE (fun n x y hx hr hy => ?_) fun x => ?_
  · have m0 := Int.emod_nonneg n (show (G : ℤ) - 1 ≠ 0 by omega)
    have m1 := Int.emod_lt_of_pos n (show 0 < (G : ℤ) - 1 by omega)
    have hd := Int.emod_add_mul_ediv n ((G : ℤ) - 1)
    have pb := R.col_a x
    cases d : δ (col x) <;> rw [d] at hy pb
    · simp only [Bool.false_eq_true, ite_false] at hy pb
      by_cases l : n % ((G : ℤ) - 1) = G - 2
      · have l' : (n + 1) % ((G : ℤ) - 1) = 0 := Int.emod_eq_zero_of_dvd
          ⟨n / ((G : ℤ) - 1) + 1, by linear_combination -hd + l⟩
        have k : pos (x + b) = h := by rw [pb, hx]; simp only [e]; rw [l]; push_cast; simp; ring
        obtain ⟨z, z1, z2, z3⟩ := past x k
        refine eq.trans z1 (hE _ _ (R.sep _ _ (by rw [z2, hr]) ?_))
        rw [z3, d, hy]; simp only [e]; rw [l']; simp
      · have l' : (n + 1) % ((G : ℤ) - 1) = n % ((G : ℤ) - 1) + 1 := by
          rw [← Int.emod_add_emod, Int.emod_eq_of_lt (by omega) (by omega)]
        have k : pos (x + b) = e (n + 1) := by
          rw [pb, hx]; simp only [e]; rw [l']; push_cast; ring
        refine eq.trans (on x ?_) (hE _ _ (R.sep _ _ (by rw [R.row_a, hr]) (by rw [k, hy])))
        rw [k]; simp only [e]; rw [l']
        intro k2
        have k2 : ((1 + (n % ((G : ℤ) - 1) + 1) : ℤ) : ZMod G) = ((0 : ℤ) : ZMod G) := by
          rw [Int.cast_zero]; exact add_eq_left.1 k2
        have := Int.le_of_dvd (by omega) ((dvd_neg).2 ((cast _ _).1 k2))
        omega
    · simp only [ite_true] at hy pb
      by_cases l : n % ((G : ℤ) - 1) = 0
      · have l' : (n + -1) % ((G : ℤ) - 1) = G - 2 := by
          rw [← Int.emod_add_emod, l, zero_add, ← Int.add_emod_right,
            Int.emod_eq_of_lt (by omega) (by omega)]; ring
        have k : pos (x + b) = h := by rw [pb, hx]; simp only [e]; rw [l]; simp
        obtain ⟨z, z1, z2, z3⟩ := past x k
        refine eq.trans z1 (hE _ _ (R.sep _ _ (by rw [z2, hr]) ?_))
        rw [z3, d, hy]; simp only [e]; rw [l']; push_cast; simp; ring
      · have l' : (n + -1) % ((G : ℤ) - 1) = n % ((G : ℤ) - 1) - 1 := by
          rw [← Int.emod_add_emod, Int.emod_eq_of_lt (by omega) (by omega)]; ring
        have k : pos (x + b) = e (n + -1) := by
          rw [pb, hx]; simp only [e]; rw [l']; push_cast; ring
        refine eq.trans (on x ?_) (hE _ _ (R.sep _ _ (by rw [R.row_a, hr]) (by rw [k, hy])))
        rw [k]; simp only [e]; rw [l']
        intro k2
        have k2 : ((0 : ℤ) : ZMod G) = ((1 + (n % ((G : ℤ) - 1) - 1) : ℤ) : ZMod G) := by
          rw [Int.cast_zero]; exact (add_eq_left.1 k2).symm
        have := Int.le_of_dvd (by omega) ((cast _ _).1 k2)
        omega
  · by_cases k : pos (x + b) = h
    · obtain ⟨z, z1, -, z3⟩ := past x k
      have : Fact (1 < G) := ⟨by omega⟩
      obtain ⟨n, hn⟩ := off z (by rw [z3]; split_ifs <;> simp)
      exact ⟨z, n, hn, z1⟩
    · obtain ⟨n, hn⟩ := off _ k
      exact ⟨_, n, hn, on x k⟩

/-- The third way meets every class, if the number of columns is odd. -/
theorem restColumn_one [NeZero Q] (hG : 3 ≤ G)
    (co : IsCoprime (∑ k ∈ Finset.range Q, if δ (k : ZMod Q) then (-1 : ℤ) else 1) 2)
    {E : A → A → Prop} (eq : Equivalence E) (hE : ∀ x y, cls s x = cls s y → E x y)
    (next : ∀ x, E x (restColumn a b c δ col pos x)) : ∀ x y, E x y := by
  have : NeZero G := ⟨by omega⟩
  have : Fact (1 < G) := ⟨by omega⟩
  have R := C.rows
  have nz : ∀ n : ℕ, 0 < n → n < G → (n : ZMod G) ≠ 0 := fun n h h' k => by
    have := Nat.le_of_dvd h ((ZMod.natCast_eq_zero_iff _ _).1 k); omega
  -- the strand that leaves for the place 0, and the one that leaves for the place 1
  have to0 : ∀ x, pos (x + b) = 0 → E x (x + b) := fun x k => by
    have := next x
    rwa [restColumn, ite_eq_left k] at this
  have to1 : ∀ x, pos (x + b) = 1 → E x (x + c) := fun x k => by
    have := next x
    rwa [restColumn, ite_eq_right (by rw [k]; exact one_ne_zero), ite_eq_left k] at this
  have side : ∀ x, pos (x + b) ≠ 0 → pos (x + b) ≠ 1 →
      E x (if δ (col x) then x - a else x + a) := fun x k k' => by
    have := next x
    rwa [restColumn, ite_eq_right k, ite_eq_right k'] at this
  -- round a column: every place but one leads to the exit for the place 0 or 1
  have round : ∀ (n : ℕ) x, n + 2 ≤ G →
      (pos x = if δ (col x) then 2 + (n : ZMod G) else -1 - n) →
      ∃ z, E x z ∧ col z = col x ∧ pos (z + b) = if δ (col x) then 1 else 0 := by
    intro n
    induction n with
    | zero =>
      intro x _ hx
      refine ⟨x, eq.refl x, rfl, ?_⟩
      rw [R.col_a, hx]; split_ifs <;> push_cast <;> ring
    | succ n ih =>
      intro x hn hx
      obtain ⟨t1, t2⟩ := C.turn x
      have hb : pos (x + b) = if δ (col x) then 2 + (n : ZMod G) else -1 - n := by
        rw [R.col_a, hx]; split_ifs <;> push_cast <;> ring
      have n1 := nz (n + 1) (by omega) (by omega)
      have n2 := nz (n + 2) (by omega) (by omega)
      push_cast at n1 n2
      obtain ⟨z, z1, z2, z3⟩ := ih (if δ (col x) then x - a else x + a) (by omega) (by
        rw [t1, t2, hb])
      rw [t1] at z2 z3
      refine ⟨z, eq.trans (side x ?_ ?_) z1, z2, z3⟩ <;> rw [hb] <;> split_ifs <;> intro k
      · exact n2 (by linear_combination k)
      · exact n1 (by linear_combination -k)
      · exact n1 (by linear_combination k)
      · exact n2 (by linear_combination -k)
  -- the place where a strand enters
  let e : ℤ → ZMod G := fun n => ((n % 2 : ℤ) : ZMod G)
  refine R.one_of_strands (w := 2) two_pos e (fun n n' k => by simp only [e, k]) co eq hE
    (fun n x y hx hr hy => ?_) fun x => ?_
  · have flip : e (n + if δ (col x) then -1 else 1) = e (n + 1) := by
      simp only [e]; congr 1; split_ifs <;> omega
    rw [flip] at hy
    have done : ∀ z, E x z → col z = col x → pos (z + b) = 0 → pos y = 0 → E x y :=
      fun z z1 z2 z3 k => eq.trans z1 (eq.trans (to0 z z3)
        (hE _ _ (R.sep _ _ (by rw [R.row_a, z2, hr]) (by rw [z3, k]))))
    have done' : ∀ z, E x z → col z = col x → pos (z + b) = 1 → pos y = 1 → E x y :=
      fun z z1 z2 z3 k => eq.trans z1 (eq.trans (to1 z z3)
        (hE _ _ (R.sep _ _ (by rw [(C.place_c z).1, R.row_a, z2, hr])
          (by rw [(C.place_c z).2, z3, k]))))
    have two : (((G - 2 : ℕ) : ℕ) : ZMod G) = -2 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
    rcases Int.emod_two_eq_zero_or_one n with l | l
    · have hx : pos x = 0 := by rw [hx]; simp only [e]; rw [l]; simp
      have hy : pos y = 1 := by
        rw [hy]; simp only [e]; rw [show (n + 1) % 2 = 1 by omega]; simp
      cases d : δ (col x)
      · exact done' x (eq.refl x) rfl (by rw [R.col_a, hx, d]; simp) hy
      · obtain ⟨z, z1, z2, z3⟩ := round (G - 2) x (by omega) (by rw [d, two, hx]; simp)
        rw [d] at z3
        exact done' z z1 z2 (by simpa using z3) hy
    · have hx : pos x = 1 := by rw [hx]; simp only [e]; rw [l]; simp
      have hy : pos y = 0 := by
        rw [hy]; simp only [e]; rw [show (n + 1) % 2 = 0 by omega]; simp
      cases d : δ (col x)
      · obtain ⟨z, z1, z2, z3⟩ := round (G - 2) x (by omega) (by
          rw [d, two, hx]; simp; ring)
        rw [d] at z3
        exact done z z1 z2 (by simpa using z3) hy
      · exact done x (eq.refl x) rfl (by rw [R.col_a, hx, d]; simp) hy
  · -- every place leads to an entrance
    have leave : ∀ z, E x z → (pos (z + b) = 0 ∨ pos (z + b) = 1) →
        ∃ z n, pos z = e n ∧ E x z := by
      rintro z z1 (z3 | z3)
      · exact ⟨z + b, 0, by rw [z3]; simp [e], eq.trans z1 (to0 z z3)⟩
      · exact ⟨z + c, 1, by rw [(C.place_c z).2, z3]; simp [e], eq.trans z1 (to1 z z3)⟩
    by_cases k0 : pos (x + b) = 0
    · exact leave x (eq.refl x) (Or.inl k0)
    by_cases k1 : pos (x + b) = 1
    · exact leave x (eq.refl x) (Or.inr k1)
    have pb := R.col_a x
    cases d : δ (col x)
    · have lt := ZMod.val_lt (-1 - pos x)
      have v : (-1 - pos x).val + 2 ≤ G := by
        by_contra h
        refine k0 ?_
        have h : (-1 - pos x).val = G - 1 := by omega
        have h2 := ZMod.natCast_zmod_val (-1 - pos x)
        rw [h, Nat.cast_sub (by omega), ZMod.natCast_self] at h2
        rw [d] at pb
        refine absurd ?_ k1
        rw [pb]; push_cast at h2; simp only [Bool.false_eq_true, ite_false]
        linear_combination h2
      obtain ⟨z, z1, z2, z3⟩ := round _ x v (by rw [d, ZMod.natCast_zmod_val]; simp)
      rw [d] at z3
      exact leave z z1 (Or.inl (by simpa using z3))
    · have lt := ZMod.val_lt (pos x - 2)
      have v : (pos x - 2).val + 2 ≤ G := by
        by_contra h
        have h : (pos x - 2).val = G - 1 := by omega
        have h2 := ZMod.natCast_zmod_val (pos x - 2)
        rw [h, Nat.cast_sub (by omega), ZMod.natCast_self] at h2
        rw [d] at pb
        refine absurd ?_ k0
        rw [pb]; push_cast at h2; simp only [ite_true]
        linear_combination -h2
      obtain ⟨z, z1, z2, z3⟩ := round _ x v (by rw [d, ZMod.natCast_zmod_val]; simp)
      rw [d] at z3
      exact leave z z1 (Or.inr (by simpa using z3))

/-! ### The ways share the edges -/

/-- The next places on the three ways. -/
noncomputable def _root_.LiftedTours.acrossWays (a b c : A) (δ : ZMod Q → Bool) (col : A → ZMod Q)
    (pos : A → ZMod G) : Fin 3 → A → A :=
  ![stepAcross a b δ col pos 0, stepAcross a c δ col pos 1, restColumn a b c δ col pos]

/-- Each way takes one of three steps, which depend on the column only. -/
theorem acrossWays_step (hG : 3 ≤ G) (r : Fin 3) (x : A) :
    (col (acrossWays a b c δ col pos r x) = col x ∧
      acrossWays a b c δ col pos r x = if δ (col x) then x - a else x + a) ∨
    acrossWays a b c δ col pos r x = x + b ∨ acrossWays a b c δ col pos r x = x + c := by
  revert r
  refine forall_fin_three.2 ⟨?_, ?_, ?_⟩
  · rcases C.across_coords (h := 0) x with h | h
    exacts [Or.inl ⟨h.1, h.2.2⟩, Or.inr (Or.inl h.2.2)]
  · rcases C.swap.across_coords (h := 1) x with h | h
    exacts [Or.inl ⟨h.1, h.2.2⟩, Or.inr (Or.inr h.2.2)]
  · rcases C.restColumn_coords hG x with h | h | h
    exacts [Or.inl ⟨h.1, h.2.2.2⟩, Or.inr (Or.inl h.2.2), Or.inr (Or.inr h.2.2)]

/-- Two ways never leave a place together. -/
theorem acrossWays_ne (hQ : 2 ≤ Q) (hG : 3 ≤ G) (ne : b ≠ c) (x : A) : ∀ r r', r ≠ r' →
    acrossWays a b c δ col pos r x ≠ acrossWays a b c δ col pos r' x := by
  have : Fact (1 < G) := ⟨by omega⟩
  have : Fact (1 < Q) := ⟨by omega⟩
  have t := (C.turn x).1
  have tb : (if δ (col x) then x - a else x + a) ≠ x + b := fun h => by
    rw [h, C.rows.row_a] at t; simp at t
  have tc : (if δ (col x) then x - a else x + a) ≠ x + c := fun h => by
    rw [h, C.swap.rows.row_a] at t; simp at t
  have bc : x + b ≠ x + c := fun h => ne (add_left_cancel h)
  have h1 : (0 : ZMod G) ≠ 1 := zero_ne_one
  have key : acrossWays a b c δ col pos 0 x ≠ acrossWays a b c δ col pos 1 x ∧
      acrossWays a b c δ col pos 0 x ≠ acrossWays a b c δ col pos 2 x ∧
      acrossWays a b c δ col pos 1 x ≠ acrossWays a b c δ col pos 2 x := by
    change stepAcross a b δ col pos 0 x ≠ stepAcross a c δ col pos 1 x ∧
      stepAcross a b δ col pos 0 x ≠ restColumn a b c δ col pos x ∧
      stepAcross a c δ col pos 1 x ≠ restColumn a b c δ col pos x
    unfold stepAcross restColumn
    rw [(C.place_c x).2]
    generalize (if δ (col x) then x - a else x + a) = y at *
    by_cases k : pos (x + b) = 0
    · simp [k, h1, tb, tc, bc.symm]
    · by_cases k' : pos (x + b) = 1 <;> simp [k, k', bc, tb.symm, tc.symm, tc]
  refine forall_fin_three.2 ⟨forall_fin_three.2 ⟨fun h => absurd rfl h, fun _ => key.1,
    fun _ => key.2.1⟩, forall_fin_three.2 ⟨fun _ => key.1.symm, fun h => absurd rfl h,
    fun _ => key.2.2⟩, forall_fin_three.2 ⟨fun _ => key.2.1.symm, fun _ => key.2.2.symm,
    fun h => absurd rfl h⟩⟩

/-- No way goes back over an edge of a way. -/
theorem acrossWays_back (hQ : 3 ≤ Q) (hG : 3 ≤ G) (r r' : Fin 3) (x : A) :
    acrossWays a b c δ col pos r' (acrossWays a b c δ col pos r x) ≠ x := by
  have : Fact (1 < Q) := ⟨by omega⟩
  have q2 : (2 : ZMod Q) ≠ 0 := fun k => by
    have k : ((2 : ℕ) : ZMod Q) = 0 := by simpa using k
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 k); omega
  have g2 : (2 : ZMod G) ≠ 0 := fun k => by
    have k : ((2 : ℕ) : ZMod G) = 0 := by simpa using k
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 k); omega
  have kind : ∀ r x, (col (acrossWays a b c δ col pos r x) = col x ∧
      acrossWays a b c δ col pos r x = if δ (col x) then x - a else x + a) ∨
      col (acrossWays a b c δ col pos r x) = col x + 1 := fun r x => by
    rcases C.acrossWays_step hG r x with h | h | h
    · exact Or.inl h
    · right; rw [h, C.rows.row_a]
    · right; rw [h, C.swap.rows.row_a]
  intro h
  rcases kind r x with ⟨e, e'⟩ | e <;>
    rcases kind r' (acrossWays a b c δ col pos r x) with ⟨f, f'⟩ | f <;> rw [h] at f
  · -- two steps the same way in a column
    rw [h, e] at f'
    have k : pos (acrossWays a b c δ col pos r x) =
        if δ (col x) then pos x - 1 else pos x + 1 := by
      rw [e']; split_ifs <;> simp only [C.rows.col_b, C.rows.col_sub]
    have k' : pos x = if δ (col x) then pos (acrossWays a b c δ col pos r x) - 1 else
        pos (acrossWays a b c δ col pos r x) + 1 := by
      nth_rw 1 [f']; split_ifs <;> simp only [C.rows.col_b, C.rows.col_sub]
    split_ifs at k k'
    · exact g2 (by linear_combination k + k')
    · exact g2 (by linear_combination -k - k')
  · rw [e] at f; simp at f
  · rw [← f] at e; simp at e
  · rw [e] at f; exact q2 (by linear_combination -f)

/-- Every edge of the three steps is on a way. -/
theorem exists_acrossWay (hG : 3 ≤ G) (x : A) {y : A} (hy : y = a ∨ y = b ∨ y = c) :
    ∃ r, x + y = acrossWays a b c δ col pos r x ∨ x = acrossWays a b c δ col pos r (x + y) := by
  have : Fact (1 < G) := ⟨by omega⟩
  have h1 : (0 : ZMod G) ≠ 1 := zero_ne_one
  -- one of the ways turns in the column at each place
  have side : ∀ x, ∃ r, (if δ (col x) then x - a else x + a) = acrossWays a b c δ col pos r x := by
    intro x
    by_cases k : pos (x + b) = 0
    · exact ⟨0, by change _ = stepAcross a b δ col pos 0 x; rw [stepAcross, ite_eq_left k]⟩
    by_cases k' : pos (x + b) = 1
    · exact ⟨1, by
        change _ = stepAcross a c δ col pos 1 x
        rw [stepAcross, (C.place_c x).2, ite_eq_left k']⟩
    · exact ⟨2, by
        change _ = restColumn a b c δ col pos x
        rw [restColumn, ite_eq_right k, ite_eq_right k']⟩
  rcases hy with rfl | rfl | rfl
  · cases d : δ (col x)
    · obtain ⟨r, hr⟩ := side x
      rw [d] at hr
      exact ⟨r, Or.inl (by simpa using hr)⟩
    · obtain ⟨r, hr⟩ := side (x + y)
      rw [C.rows.row_b, d] at hr
      exact ⟨r, Or.inr (by simpa using hr)⟩
  · by_cases k : pos (x + y) = 0
    · exact ⟨2, Or.inl (by
        change _ = restColumn a y c δ col pos x
        rw [restColumn, ite_eq_left k])⟩
    · exact ⟨0, Or.inl (by
        change _ = stepAcross a y δ col pos 0 x
        rw [stepAcross, ite_eq_right k])⟩
  · by_cases k : pos (x + b) = 1
    · exact ⟨2, Or.inl (by
        change _ = restColumn a b y δ col pos x
        rw [restColumn, k, ite_eq_right h1.symm, ite_eq_left rfl])⟩
    · exact ⟨1, Or.inl (by
        change _ = stepAcross a y δ col pos 1 x
        rw [stepAcross, (C.place_c x).2, ite_eq_right k])⟩

end Columns

/-- **Two steps in one class, in an odd number of columns.** Four steps `s`, `a`, `b`, `c`: `s` has
order 3 or more and enough classes, and `b - c` is a multiple of `s`. The classes modulo `s`
make `Q` columns of `G` places along `a`, joined by the step `b`. With `u` columns of one sign and
`Q - u` of the other, `Q b` is `(Q - 2 u) a` up to a multiple of `s`, `Q - 2 u` is prime to `G - 1`,
and `Q` is odd. The graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_doubled_columns {A : Type*} [AddCommGroup A] [Finite A]
    {s a b c : A} {G Q u : ℕ} (three : 3 ≤ addOrderOf s)
    (index : LiftedTours.EnoughClasses (addOrderOf s) (AddSubgroup.zmultiples s).index)
    (gen : AddSubgroup.closure {s, a, b} = ⊤)
    (bc : b - c ∈ AddSubgroup.zmultiples s) (ne : b ≠ c) (Q3 : 3 ≤ Q) (G3 : 3 ≤ G) (odd : Odd Q)
    (hQ : ∀ n : ℤ, n • b ∈ AddSubgroup.closure {s, a} ↔ (Q : ℤ) ∣ n)
    (hG : ∀ n : ℤ, n • a ∈ AddSubgroup.zmultiples s ↔ (G : ℤ) ∣ n) (hu : u ≤ Q)
    (wrap : Q • b - ((Q : ℤ) - 2 * u) • a ∈ AddSubgroup.zmultiples s)
    (co : IsCoprime ((Q : ℤ) - 2 * u) ((G : ℤ) - 1)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b, c}) 4 := by
  have : NeZero Q := ⟨by omega⟩
  obtain ⟨δ, sum⟩ := exists_sum_signs hu
  obtain ⟨col, pos, R⟩ := exists_rows (c := a) δ (by rwa [Set.pair_comm]) (by simp) hQ hG
    (by rwa [sum])
  have C : Columns s a b c Q G δ col pos := ⟨R, bc⟩
  have co2 : IsCoprime ((Q : ℤ) - 2 * u) 2 := by
    obtain ⟨k, hk⟩ := odd
    exact ⟨1, u - k, by rw [hk]; push_cast; ring⟩
  have b2 : b + b ∉ AddSubgroup.closure {s, a} := fun h => by
    rw [← two_zsmul, hQ] at h
    have := Int.le_of_dvd two_pos h
    omega
  have a2 : a + a ∉ AddSubgroup.zmultiples s := fun h => by
    rw [← two_zsmul, hG] at h
    have := Int.le_of_dvd two_pos h
    omega
  obtain ⟨b2, ab, ab'⟩ := not_mem_of_outside (s := s) (b := a) (H := .closure {s, a})
    (AddSubgroup.subset_closure (by simp))
    (AddSubgroup.subset_closure (by simp)) b2
  exact isHamiltonDecomposableInto_of_ways three index (acrossWays a b c δ col pos)
    (forall_fin_three.2 ⟨C.across_injective 0, C.swap.across_injective 1,
      C.restColumn_injective G3⟩)
    (forall_fin_three.2 ⟨C.across_add 0, C.swap.across_add 1, C.restColumn_add⟩)
    (forall_fin_three.2 ⟨fun _ eq h h' => C.across_one G3 0 (by rwa [sum]) eq h h',
      fun _ eq h h' => C.swap.across_one G3 1 (by rwa [sum]) eq h h',
      fun _ eq h h' => C.restColumn_one G3 (by rwa [sum]) eq h h'⟩)
    (C.acrossWays_ne (by omega) G3 ne) (C.acrossWays_back Q3 G3)
    (fun r x => by
      rcases C.acrossWays_step G3 r x with ⟨-, h⟩ | h | h <;> rw [h] <;> (try split_ifs) <;> simp)
    (fun x _ hy => C.exists_acrossWay G3 x hy) a2 b2
    (fun h => ab (by rw [← neg_sub]; exact neg_mem h)) (by rwa [add_comm]) bc ne

end LiftedTours

namespace EightSteps
open SimpleGraph ColourSwitch LiftedTours

variable {A : Type*} [AddCommGroup A] {s a b c : A}

/-- **Eight neighbours, two steps in one class modulo a third, in columns.** `s` has order 3 or more
and enough classes, `b - c` is a multiple of `s`, `2 a` is not, and `s`, `a` and `b` generate
the group. The subgroup of `s` and `a` has `Q` classes, an odd number, 3 or more, and `a` has order
`G` modulo `s`. For some `u` from 0 to `Q`, `Q b` is `(Q - 2 u) a` up to a multiple of `s`, and
`Q - 2 u` is prime to `G - 1`. The graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_doubled_columns [Finite A] [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (hs : s ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (three : 3 ≤ addOrderOf s)
    (index : EnoughClasses (addOrderOf s) (AddSubgroup.zmultiples s).index)
    (gen : AddSubgroup.closure {s, a, b} = ⊤) (Q3 : 3 ≤ (AddSubgroup.closure {s, a}).index)
    (odd : Odd (AddSubgroup.closure {s, a}).index)
    (a2 : a + a ∉ AddSubgroup.zmultiples s) (bc : b - c ∈ AddSubgroup.zmultiples s) (ne : b ≠ c)
    {u : ℕ} (hu : u ≤ (AddSubgroup.closure {s, a}).index)
    (wrap : (AddSubgroup.closure {s, a}).index • b -
      (((AddSubgroup.closure {s, a}).index : ℤ) - 2 * u) • a ∈ AddSubgroup.zmultiples s)
    (co : IsCoprime (((AddSubgroup.closure {s, a}).index : ℤ) - 2 * u)
      ((addOrderOf (cls s a) : ℤ) - 1)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have gen' : AddSubgroup.closure {s, b, a} = ⊤ := by rwa [Set.pair_comm]
  have hQ := zsmul_mem_closure_pair_iff gen'
  have hG := zsmul_mem_zmultiples_iff (s := s) (b := a)
  have G3 := three_le_addOrderOf_cls a2
  have s1 := AddSubgroup.mem_zmultiples s
  have hsH : s ∈ AddSubgroup.closure {s, a} := AddSubgroup.subset_closure (by simp)
  have haH : a ∈ AddSubgroup.closure {s, a} := AddSubgroup.subset_closure (by simp)
  have le : AddSubgroup.zmultiples s ≤ AddSubgroup.closure {s, a} := by
    rwa [AddSubgroup.zmultiples_le]
  -- `b` and `c` are outside the column of 0
  have b2 : b + b ∉ AddSubgroup.closure {s, a} := fun h => by
    rw [← two_zsmul, hQ] at h
    have := Int.le_of_dvd two_pos h
    omega
  have c2 : c + c ∉ AddSubgroup.closure {s, a} := fun h => b2 (by
    have := add_mem (add_mem (le bc) (le bc)) h
    rwa [show b - c + (b - c) + (c + c) = b + b by abel] at this)
  have s2 : s + s ≠ 0 := fun h => by
    have := addOrderOf_le_of_nsmul_eq_zero two_pos (by rwa [two_nsmul] : 2 • s = 0)
    omega
  have a0 : a + a ≠ 0 := fun h => a2 (h ▸ zero_mem _)
  have out : ∀ {x y : A}, x + x ∉ AddSubgroup.closure {s, a} → y ∈ AddSubgroup.closure {s, a} →
      y + y ≠ 0 → Steps y x := fun {x y} hx hy h =>
    ⟨h, fun e => hx (e ▸ zero_mem _), fun e => hx (add_mem (e ▸ hy) (e ▸ hy)), fun e => hx (by
      rw [← neg_eq_iff_add_eq_zero.2 e]; exact add_mem (neg_mem hy) (neg_mem hy))⟩
  have sa : Steps s a := ⟨s2, a0, fun e => a2 (e ▸ add_mem s1 s1), fun e => a2 (by
    rw [← neg_eq_iff_add_eq_zero.2 e]; exact add_mem (neg_mem s1) (neg_mem s1))⟩
  have bc' : Steps b c := ⟨fun e => b2 (e ▸ zero_mem _), fun e => c2 (e ▸ zero_mem _), ne,
    fun e => b2 (by
      have := le bc
      rwa [← neg_eq_iff_add_eq_zero.2 e, sub_neg_eq_add] at this)⟩
  rw [EdgeColours.circulantGraph_eq eight neg hs ha hb hc sa bc' (out b2 hsH s2) (out c2 hsH s2)
    (out b2 haH a0) (out c2 haH a0)]
  exact LiftedTours.isHamiltonDecomposableInto_of_doubled_columns three index gen bc ne Q3 G3 odd hQ
    hG hu wrap co

/-- There are signs for an odd number `Q` of columns of `G` places, if `2 Q` is `G (G - 1)` or more:
their sum has a given remainder `e` modulo `G`, and is prime to `G - 1`. If `G` is even, `e` has to
be odd. -/
theorem exists_column_signs {Q G : ℕ} (odd : Odd Q) (hG : 2 ≤ G) (many : G * (G - 1) ≤ 2 * Q)
    (e : ℤ) (par : Odd G ∨ Odd e) :
    ∃ u ≤ Q, (G : ℤ) ∣ (Q : ℤ) - 2 * u - e ∧ IsCoprime ((Q : ℤ) - 2 * u) ((G : ℤ) - 1) := by
  obtain ⟨g, rfl⟩ : ∃ g, G = g + 1 := ⟨G - 1, by omega⟩
  rw [Nat.add_sub_cancel] at many
  obtain ⟨H, hH⟩ : 2 ∣ (g + 1) * g := by rw [mul_comm]; exact (Nat.even_mul_succ_self g).two_dvd
  have pos : 0 < (g + 1) * g := Nat.mul_pos (by omega) (by omega)
  -- a number with both remainders, then the least one that has them
  set x : ℤ := g + 1 - e * g with hx
  have hd := Int.emod_add_mul_ediv (x + H) (2 * H)
  have m0 := Int.emod_nonneg (x + H) (show (2 * H : ℤ) ≠ 0 by omega)
  have m1 := Int.emod_lt_of_pos (x + H) (show (0 : ℤ) < 2 * H by omega)
  set k := (x + H) / (2 * H)
  have odd' : Odd x := by
    rcases par with h | h
    · obtain ⟨j, hj⟩ := h
      exact ⟨j - e * j, by rw [hx, show (g : ℤ) = 2 * j by omega]; ring⟩
    · obtain ⟨j, rfl⟩ := h
      exact ⟨-j * g, by rw [hx]; ring⟩
  obtain ⟨j, hj⟩ := odd'
  obtain ⟨i, hi⟩ := odd
  have hH' : ((g : ℤ) + 1) * g = 2 * H := by exact_mod_cast hH
  have e2 : (2 * H : ℤ) * k = 2 * (H * k) := by ring
  refine ⟨(i - j + H * k : ℤ).toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg (by omega), show (Q : ℤ) - 2 * (i - j + H * k) = x - (g + 1) * g * k by
    rw [hH', hj, hi]; push_cast; ring]
  push_cast
  exact ⟨⟨1 - e - g * k, by rw [hx]; ring⟩, 1, -(1 - e - (g + 1) * k), by rw [hx]; ring⟩

/-- **Many columns.** As in `isHamiltonDecomposableInto_of_doubled_columns`, where `a` has order `G`
modulo `s`, and the subgroup of `s` and `a` has an odd number `Q` of classes, 3 or more, with
`2 Q` at least `G (G - 1)`: there is always a good `u`, but if `G` is even and `Q b` is an even
multiple of `a`, up to a multiple of `s`. -/
theorem isHamiltonDecomposableInto_of_many_columns [Finite A] [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (hs : s ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (three : 3 ≤ addOrderOf s)
    (index : EnoughClasses (addOrderOf s) (AddSubgroup.zmultiples s).index)
    (gen : AddSubgroup.closure {s, a, b} = ⊤) (Q3 : 3 ≤ (AddSubgroup.closure {s, a}).index)
    (odd : Odd (AddSubgroup.closure {s, a}).index)
    (many : addOrderOf (cls s a) * (addOrderOf (cls s a) - 1) ≤
      2 * (AddSubgroup.closure {s, a}).index)
    (a2 : a + a ∉ AddSubgroup.zmultiples s) (bc : b - c ∈ AddSubgroup.zmultiples s) (ne : b ≠ c)
    {e : ℤ} (wrap : (AddSubgroup.closure {s, a}).index • b - e • a ∈ AddSubgroup.zmultiples s)
    (par : Odd (addOrderOf (cls s a)) ∨ Odd e) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨u, hu, h1, h2⟩ := exists_column_signs odd (by have := three_le_addOrderOf_cls a2; omega)
    many e par
  refine isHamiltonDecomposableInto_of_doubled_columns eight neg hs ha hb hc three index gen Q3 odd
    a2 bc ne hu ?_ h2
  convert sub_mem wrap ((zsmul_mem_zmultiples_iff _).2 h1) using 1
  rw [sub_smul _ e]; abel

end EightSteps
