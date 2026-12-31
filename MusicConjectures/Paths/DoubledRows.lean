module

public import MusicConjectures.Paths.OrderThreeShared
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.Nat.ChineseRemainder

/-!
# Two steps in one class modulo a third, in rows

Four steps `s`, `a`, `b`, `c` of a finite commutative group, where `b - c` is a multiple of `s`, so
that `b` and `c` are in one class modulo `s`. If this class generates the quotient, see
`DoubledClass.lean`. Here it need not. The classes modulo `s` then make `g` *rows*, one for each
class modulo `s` and `b`, and each row is a circle of `q` classes, along `b`. The step `a` goes from
each row to the next one.

**The three ways.** Give each row a sign. Number the places of a row from 0 to `q - 1`, so that `a`
goes one place back from a row of sign `-1`, and one place on from a row of sign 1.

* The first way (`LiftedTours.alongRow`) enters each row at the place 0, goes along the whole row
  with `b`, backwards if the sign is `-1`, and leaves with `a`.
* The second way does the same from the place 1, with `c`.
* The third way (`LiftedTours.restRow`) takes the steps that are left. It enters each row at the
  `q - 2` other places. All its steps are `a`, but for one step `b` and one step `c` in each row.

The first two ways meet every class once. The third does if the sum `n` of the signs is prime to
`q - 2` (`Rows.restRow_one`): in each row the places where it enters turn by one, so by `n` after
all the rows. The rows must also close: `g a - n b` is a multiple of `s`.

* `LiftedTours.exists_tour_of_injective`: a map of the group that commutes with `s`, and whose
  classes modulo `s` make one cycle, gives a tour as in `LiftedTours.lean`.
* `LiftedTours.exists_rows`: the rows and the places, from the steps.
* `LiftedTours.isHamiltonDecomposableInto_of_ways`: three ways that share the edges give four
  Hamilton cycles.
* **`LiftedTours.isHamiltonDecomposableInto_of_doubled_rows`**, and
  `EightSteps.isHamiltonDecomposableInto_of_doubled_rows` for a set of eight steps: four Hamilton
  cycles, if `s` has order 3 or more and enough classes, there are 3 rows or more of 3 places or
  more, and `n = g - 2 u` is as above for some `u` from 0 to `g`.
* `EightSteps.isHamiltonDecomposableInto_of_many_rows`: if `q` is odd and there are `q (q - 2)` rows
  or more, there is always such a `u`.
  On 420 notes, the steps 105, 1, 3 and 108 are such a set, with 105 as `s` and 1 as `a`: there are
  3 rows of 35 classes. On 1200 notes, so are 300, 1, 60 and 360: 60 rows of 5 classes.

The three bundles above the ways have no common edge. They are joined to the multiples of `s` as in
`OrderFourStep.lean`, `OddOrderStep.lean` and `ManyClasses.lean`.
-/

@[expose] public section

namespace LiftedTours
open SimpleGraph Layers ColourSwitch

/-! ### A tour from a permutation -/

section perm

variable {A : Type*} [AddCommGroup A] {s : A} {f : A → A}

/-- **A tour from a permutation** `f` that keeps the step `s`, if the classes modulo `s` make one
cycle: any two classes are joined by a relation `R` that contains the pairs `x`, `f x`. -/
theorem exists_tour_of_injective [Finite A] (inj : Function.Injective f)
    (comm : ∀ x, f (x + s) = f x + s) (hd : 3 ≤ (AddSubgroup.zmultiples s).index)
    (one : ∀ R : A → A → Prop, Equivalence R → (∀ x y, cls s x = cls s y → R x y) →
      (∀ x, R x (f x)) → ∀ x y, R x y) :
    ∃ p c, Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index p c ∧
      ∀ v w, (graph s p).Adj v w ↔ w = f v ∨ v = f w := by
  classical
  have c0 : ∀ {x : A}, cls s x = 0 ↔ x ∈ AddSubgroup.zmultiples s := fun {x} =>
    QuotientAddGroup.eq_zero_iff x
  let ν : Equiv.Perm A := Equiv.ofBijective f (Finite.injective_iff_bijective.1 inj)
  have ν1 : ∀ x, ν x = f x := fun _ => rfl
  have goz : ∀ (x : A) (z : ℤ), f (x + z • s) = f x + z • s := by
    intro x z
    induction z with
    | zero => simp
    | succ n ih => rw [add_smul, one_smul, ← add_assoc, comm, ih, add_assoc]
    | pred n ih =>
      have h1 := comm (x + (-(n : ℤ) - 1) • s)
      rw [show x + (-(n : ℤ) - 1) • s + s = x + (-(n : ℤ)) • s by module, ih] at h1
      rw [← add_right_cancel_iff (a := s), ← h1]; module
  -- the permutation of the classes
  let μ₀ : A ⧸ AddSubgroup.zmultiples s → A ⧸ AddSubgroup.zmultiples s :=
    Quotient.lift (fun x => cls s (f x)) fun x y h => by
      obtain ⟨z, rfl⟩ := cls_eq.1 (Quotient.sound h : cls s x = cls s y)
      rw [goz]; exact cls_eq.2 ⟨z, rfl⟩
  have hμ₀ : ∀ x, μ₀ (cls s x) = cls s (f x) := fun _ => rfl
  let μ : Equiv.Perm (A ⧸ AddSubgroup.zmultiples s) := Equiv.ofBijective μ₀
    (Finite.surjective_iff_bijective.1 fun q => by
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨x, rfl⟩ := ν.surjective y
      exact ⟨cls s x, rfl⟩)
  have hμ : ∀ x, cls s (ν x) = μ (cls s x) := fun _ => rfl
  have pow : ∀ (i : ℤ) x, cls s ((ν ^ i) x) = (μ ^ i) (cls s x) := by
    intro i
    induction i with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [add_comm, zpow_add, zpow_add, zpow_one, zpow_one, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, hμ, ih]
    | pred n ih =>
      intro x
      apply μ.injective
      rw [← hμ, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_one_add, ← zpow_one_add,
        add_sub_cancel, ih]
  have cyc : ∀ x y, μ.SameCycle x y := by
    intro x y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine one (fun x y => μ.SameCycle (cls s x) (cls s y)) ⟨fun x => Equiv.Perm.SameCycle.refl _ _,
      fun h => h.symm, fun h h' => h.trans h'⟩ (fun x y h => ?_) (fun x => ?_) x y
    · rw [h]
    · rw [← ν1, hμ]
      exact (Equiv.Perm.sameCycle_apply_right).2 (Equiv.Perm.SameCycle.refl _ _)
  let _ : Fintype (A ⧸ AddSubgroup.zmultiples s) := Fintype.ofFinite _
  have on : μ.IsCycleOn (Finset.univ : Finset (A ⧸ AddSubgroup.zmultiples s)) :=
    ⟨by simp, fun x _ y _ => cyc x y⟩
  have per : ∀ (i : ℤ) q, (μ ^ i) q = q ↔ ((AddSubgroup.zmultiples s).index : ℤ) ∣ i := by
    intro i q
    rw [on.zpow_apply_eq (Finset.mem_univ q), Finset.card_univ, ← Nat.card_eq_fintype_card]; rfl
  have commz : ∀ (i : ℤ) (x : A) (z : ℤ), (ν ^ i) (x + z • s) = (ν ^ i) x + z • s := by
    intro i
    induction i with
    | zero => intro x z; rfl
    | succ n ih =>
      intro x z
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, ν1, ν1, goz]
    | pred n ih =>
      intro x z
      apply ν.injective
      rw [ν1 (_ + _), goz, ← ν1, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_one_add,
        add_sub_cancel, ih]
  obtain ⟨c, hc⟩ : ∃ c : ℤ, (ν ^ ((AddSubgroup.zmultiples s).index : ℤ)) 0 = c • s := by
    have h : cls s ((ν ^ ((AddSubgroup.zmultiples s).index : ℤ)) 0) = 0 := by
      rw [pow, (per _ _).2 (dvd_refl _)]; rfl
    obtain ⟨c, hc⟩ := c0.1 h
    exact ⟨c, hc.symm⟩
  have T : Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index (fun i => (ν ^ i) 0) c := by
    refine tour_of_classes (fun y => addOrderOf_dvd_iff_zsmul_eq_zero.symm) (fun i => ?_)
      (fun x => ?_) fun i i' h => ?_
    · have := commz i 0 c
      rw [zero_add] at this
      rw [zpow_add, Equiv.Perm.mul_apply, hc, this]
    · obtain ⟨i, hi⟩ := cyc (cls s 0) (cls s x)
      refine ⟨i, c0.1 ?_⟩
      rw [← pow] at hi
      exact sub_eq_zero.2 hi.symm
    · have h : cls s ((ν ^ i) 0) = cls s ((ν ^ i') 0) := sub_eq_zero.1 (c0.2 h)
      rw [pow, pow] at h
      rw [← per _ (cls s 0), sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, h,
        ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  refine ⟨_, c, T, fun v w => graph_adj_iff T hd goz (fun i => ?_) v w⟩
  change (ν ^ (i + 1)) 0 = ν ((ν ^ i) 0)
  rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]

end perm

/-! ### Rows and columns -/

/-- **Rows of notes**: `g` rows, each with `q` places in a ring modulo `s`. The steps `b` and `c` go
one place on in a row; `a` goes to the next row, and one place back or on, as `δ` says. -/
structure Rows {A : Type*} [AddCommGroup A] (s a b c : A) (g q : ℕ) (δ : ZMod g → Bool)
    (row : A → ZMod g) (col : A → ZMod q) : Prop where
  row_s : ∀ x, row (x + s) = row x
  row_b : ∀ x, row (x + b) = row x
  row_c : ∀ x, row (x + c) = row x
  row_a : ∀ x, row (x + a) = row x + 1
  col_s : ∀ x, col (x + s) = col x
  col_b : ∀ x, col (x + b) = col x + 1
  col_c : ∀ x, col (x + c) = col x + 1
  col_a : ∀ x, col (x + a) = col x + if δ (row x) then -1 else 1
  sep : ∀ x y, row x = row y → col x = col y → cls s x = cls s y

namespace Rows

variable {A : Type*} [AddCommGroup A] {s a b c : A} {g q : ℕ} {δ : ZMod g → Bool}
  {row : A → ZMod g} {col : A → ZMod q}

/-- `b` and `c` in the other order. -/
theorem swap (R : Rows s a b c g q δ row col) : Rows s a c b g q δ row col :=
  ⟨R.row_s, R.row_c, R.row_b, R.row_a, R.col_s, R.col_c, R.col_b, R.col_a, R.sep⟩

variable (R : Rows s a b c g q δ row col)
include R

theorem row_sub (x : A) : row (x - b) = row x := by rw [← R.row_b (x - b), sub_add_cancel]

theorem col_sub (x : A) : col (x - b) = col x - 1 := by
  rw [eq_sub_iff_add_eq, ← R.col_b, sub_add_cancel]

theorem add_nsmul (x : A) (n : ℕ) : row (x + n • b) = row x ∧ col (x + n • b) = col x + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc, R.row_b, R.col_b, ih.1, ih.2]
    exact ⟨rfl, by push_cast; ring⟩

/-- Every place of every row is there. -/
theorem exists_place [NeZero g] [NeZero q] (r : ZMod g) (j : ZMod q) :
    ∃ x, row x = r ∧ col x = j := by
  have h : ∀ n : ℕ, ∃ x, row x = row 0 + n := fun n => by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih
      exact ⟨x + a, by rw [R.row_a, hx]; push_cast; ring⟩
  obtain ⟨x, hx⟩ := h (r - row 0).val
  rw [ZMod.natCast_zmod_val, add_sub_cancel] at hx
  refine ⟨x + (j - col x).val • b, by rw [(R.add_nsmul x _).1, hx], ?_⟩
  rw [(R.add_nsmul x _).2, ZMod.natCast_zmod_val, add_sub_cancel]

/-! ### A way that goes along each row once -/

open Classical in
/-- The next place on the way that enters each row at the place `h`. It goes along the row with the
step `b`, away from the place where it leaves, which is next to `h`. -/
noncomputable def _root_.LiftedTours.alongRow (a b : A) (δ : ZMod g → Bool) (row : A → ZMod g)
    (col : A → ZMod q) (h : ZMod q) (x : A) : A :=
  if δ (row x) then if col x = h + 1 then x + a else x - b
  else if col x = h - 1 then x + a else x + b

theorem alongRow_coords {h : ZMod q} (x : A) :
    (row (alongRow a b δ row col h x) = row x + 1 ∧ col (alongRow a b δ row col h x) = h ∧
      alongRow a b δ row col h x = x + a) ∨
    (row (alongRow a b δ row col h x) = row x ∧ col (alongRow a b δ row col h x) ≠ h ∧
      alongRow a b δ row col h x = if δ (row x) then x - b else x + b) := by
  unfold alongRow
  cases e : δ (row x) <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · split_ifs with k
    · exact Or.inl ⟨R.row_a x, by rw [R.col_a, e, k]; simp, rfl⟩
    · exact Or.inr ⟨R.row_b x, by rw [R.col_b]; exact fun h' => k (eq_sub_of_add_eq h'), rfl⟩
  · split_ifs with k
    · exact Or.inl ⟨R.row_a x, by rw [R.col_a, e, k]; simp, rfl⟩
    · exact Or.inr ⟨R.row_sub x, by rw [R.col_sub]; exact fun h' => k (sub_eq_iff_eq_add.1 h'), rfl⟩

theorem alongRow_injective (h : ZMod q) : Function.Injective (alongRow a b δ row col h) := by
  intro x y e
  rcases R.alongRow_coords (h := h) x with ⟨r1, c1, e1⟩ | ⟨r1, c1, e1⟩ <;>
    rcases R.alongRow_coords (h := h) y with ⟨r2, c2, e2⟩ | ⟨r2, c2, e2⟩
  · rw [e1, e2] at e; exact add_right_cancel e
  · exact absurd (e ▸ c1) c2
  · exact absurd (e ▸ c2) c1
  · have : row x = row y := by rw [← r1, ← r2, e]
    rw [e1, e2, this] at e
    split_ifs at e
    exacts [sub_left_injective e, add_right_cancel e]

theorem alongRow_add (h : ZMod q) (x : A) :
    alongRow a b δ row col h (x + s) = alongRow a b δ row col h x + s := by
  unfold alongRow
  rw [R.row_s, R.col_s]
  split_ifs <;> abel

/-- The way meets every class. -/
theorem alongRow_one [NeZero g] (hq : 3 ≤ q) (h : ZMod q) {E : A → A → Prop} (eq : Equivalence E)
    (hE : ∀ x y, cls s x = cls s y → E x y) (next : ∀ x, E x (alongRow a b δ row col h x)) :
    ∀ x y, E x y := by
  have : NeZero q := ⟨by omega⟩
  have : Fact (1 < q) := ⟨by omega⟩
  -- every place of a row is joined to the entrance
  have enter : ∀ (n : ℕ), n < q → ∀ x, (col x = if δ (row x) then h - n else h + n) →
      ∀ e, row e = row x → col e = h → E e x := by
    intro n
    induction n with
    | zero =>
      intro _ x hx e he he'
      exact hE _ _ (R.sep _ _ he (by rw [he', hx]; simp))
    | succ n ih =>
      intro hn x hx e he he'
      have nz : ((n + 1 : ℕ) : ZMod q) ≠ 0 := fun k => by
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 k); omega
      cases d : δ (row x) <;> rw [d] at hx <;>
        simp only [Bool.false_eq_true, ite_false, ite_true] at hx
      · refine eq.trans (ih (by omega) (x - b) ?_ e (by rw [he, R.row_sub]) he') ?_
        · rw [R.row_sub, d, R.col_sub, hx]; push_cast
          ring
        · have := next (x - b)
          rwa [alongRow, R.row_sub, d, R.col_sub, hx, ite_eq_right (by simp), ite_eq_right (by
            intro k; apply nz
            have k := sub_left_injective k
            simpa using k), sub_add_cancel] at this
      · refine eq.trans (ih (by omega) (x + b) ?_ e (by rw [he, R.row_b]) he') ?_
        · rw [R.row_b, d, R.col_b, hx]; push_cast
          rw [ite_eq_left rfl]; ring
        · have := next (x + b)
          rwa [alongRow, R.row_b, d, R.col_b, hx, ite_eq_left rfl, ite_eq_right (by
            intro k; apply nz
            have k := add_right_cancel k
            simpa using k), add_sub_cancel_right] at this
  have enter : ∀ e x, row e = row x → col e = h → E e x := by
    intro e x he he'
    cases d : δ (row x)
    · refine enter (col x - h).val (ZMod.val_lt _) x ?_ e he he'
      rw [d, ZMod.natCast_zmod_val]; simp
    · refine enter (h - col x).val (ZMod.val_lt _) x ?_ e he he'
      rw [d, ZMod.natCast_zmod_val]; simp
  -- the entrance of a row is joined to that of the next one
  have up : ∀ e e', row e' = row e + 1 → col e = h → col e' = h → E e e' := by
    intro e e' he h1 h2
    obtain ⟨x, hx, hx'⟩ := R.exists_place (row e) (if δ (row e) then h + 1 else h - 1)
    refine eq.trans (enter e x hx.symm h1) (eq.trans (next x) (hE _ _ (R.sep _ _ ?_ ?_)))
    all_goals
      have k : alongRow a b δ row col h x = x + a := by
        unfold alongRow
        rw [hx, hx']
        split_ifs <;> simp_all
      rw [k]
    · rw [R.row_a, hx, he]
    · rw [R.col_a, hx, hx', h2]; split_ifs <;> ring
  have all : ∀ (n : ℕ) e e', row e' = row e + n → col e = h → col e' = h → E e e' := by
    intro n
    induction n with
    | zero =>
      intro e e' he h1 h2
      exact hE _ _ (R.sep _ _ (by simpa using he.symm) (by rw [h1, h2]))
    | succ n ih =>
      intro e e' he h1 h2
      obtain ⟨x, hx, hx'⟩ := R.exists_place (row e + n) h
      exact eq.trans (ih e x hx h1 hx') (up x e' (by rw [he, hx]; push_cast; ring) hx' h2)
  intro x y
  obtain ⟨e, he, he'⟩ := R.exists_place (row x) h
  obtain ⟨e₂, h2, h2'⟩ := R.exists_place (row y) h
  refine eq.trans (eq.symm (enter e x he he')) (eq.trans (all (row y - row x).val e e₂ ?_ he' h2')
    (enter e₂ y h2 h2'))
  rw [he, h2, ZMod.natCast_zmod_val, add_sub_cancel]

/-! ### The way through the places that are left -/

open Classical in
/-- The next place on the third way: it takes the steps `a`, `b` and `c` that the ways entering at
0 (with `b`) and at 1 (with `c`) leave. -/
noncomputable def _root_.LiftedTours.restRow (a b c : A) (δ : ZMod g → Bool) (row : A → ZMod g)
    (col : A → ZMod q) (x : A) : A :=
  if δ (row x) then if col x = 1 then x - b else if col x = 2 then x - c else x + a
  else if col x = -1 then x + b else if col x = 0 then x + c else x + a

theorem restRow_add (x : A) :
    restRow a b c δ row col (x + s) = restRow a b c δ row col x + s := by
  unfold restRow
  rw [R.row_s, R.col_s]
  split_ifs <;> abel

/-- The three kinds of steps of the third way. -/
theorem restRow_coords (hq : 3 ≤ q) (x : A) :
    (row (restRow a b c δ row col x) = row x + 1 ∧ col (restRow a b c δ row col x) ≠ 0 ∧
      col (restRow a b c δ row col x) ≠ 1 ∧ restRow a b c δ row col x = x + a) ∨
    (row (restRow a b c δ row col x) = row x ∧ col (restRow a b c δ row col x) = 0 ∧
      restRow a b c δ row col x = if δ (row x) then x - b else x + b) ∨
    (row (restRow a b c δ row col x) = row x ∧ col (restRow a b c δ row col x) = 1 ∧
      restRow a b c δ row col x = if δ (row x) then x - c else x + c) := by
  have : Fact (1 < q) := ⟨by omega⟩
  unfold restRow
  cases e : δ (row x) <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · split_ifs with k k'
    · exact Or.inr (Or.inl ⟨R.row_b x, by rw [R.col_b, k]; ring, rfl⟩)
    · exact Or.inr (Or.inr ⟨R.row_c x, by rw [R.col_c, k']; ring, rfl⟩)
    · refine Or.inl ⟨R.row_a x, ?_, ?_, rfl⟩ <;> rw [R.col_a, e, ite_eq_right (by simp)]
      · exact fun h => k (eq_neg_of_add_eq_zero_left h)
      · exact fun h => k' (by simpa using h)
  · split_ifs with k k'
    · exact Or.inr (Or.inl ⟨R.row_sub x, by rw [R.col_sub, k]; ring, rfl⟩)
    · exact Or.inr (Or.inr ⟨R.swap.row_sub x, by rw [R.swap.col_sub, k']; ring, rfl⟩)
    · refine Or.inl ⟨R.row_a x, ?_, ?_, rfl⟩ <;> rw [R.col_a, e, ite_eq_left rfl]
      · exact fun h => k (by linear_combination h)
      · exact fun h => k' (by linear_combination h)

theorem restRow_injective (hq : 3 ≤ q) : Function.Injective (restRow a b c δ row col) := by
  have : Fact (1 < q) := ⟨by omega⟩
  intro x y e
  rcases R.restRow_coords hq x with ⟨r1, c1, d1, e1⟩ | ⟨r1, c1, e1⟩ | ⟨r1, c1, e1⟩ <;>
    rcases R.restRow_coords hq y with ⟨r2, c2, d2, e2⟩ | ⟨r2, c2, e2⟩ | ⟨r2, c2, e2⟩
  · rw [e1, e2] at e; exact add_right_cancel e
  · exact absurd (e ▸ c2) c1
  · exact absurd (e ▸ c2) d1
  · exact absurd (e ▸ c1) c2
  · have : row x = row y := by rw [← r1, ← r2, e]
    rw [e1, e2, this] at e
    split_ifs at e
    exacts [sub_left_injective e, add_right_cancel e]
  · rw [e, c2] at c1; exact absurd c1 one_ne_zero
  · exact absurd (e ▸ c1) d2
  · rw [e, c2] at c1; exact absurd c1 zero_ne_one
  · have : row x = row y := by rw [← r1, ← r2, e]
    rw [e1, e2, this] at e
    split_ifs at e
    exacts [sub_left_injective e, add_right_cancel e]

/-- **Strands that turn.** A way enters each row at places `e n`, which depend on `n` modulo `w`
only, and `n` changes by the sign of the row from one row to the next. If the sum of the signs is
prime to `w`, and every place leads to such an entrance, the way meets every class. -/
theorem one_of_strands [NeZero g] [NeZero q] {w : ℤ} (w0 : 0 < w) (e : ℤ → ZMod q)
    (per : ∀ n n' : ℤ, n % w = n' % w → e n = e n')
    (co : IsCoprime (∑ k ∈ Finset.range g, if δ (k : ZMod g) then (-1 : ℤ) else 1) w)
    {E : A → A → Prop} (eq : Equivalence E) (hE : ∀ x y, cls s x = cls s y → E x y)
    (step : ∀ (n : ℤ) x y, col x = e n → row y = row x + 1 →
      col y = e (n + if δ (row x) then -1 else 1) → E x y)
    (enter : ∀ x, ∃ z n, col z = e n ∧ E x z) : ∀ x y, E x y := by
  -- from the first row to the row `i`
  have climb : ∀ (i : ℕ) (n : ℤ) x y, row x = 0 → col x = e n → row y = i →
      col y = e (n + ∑ k ∈ Finset.range i, if δ (k : ZMod g) then (-1 : ℤ) else 1) → E x y := by
    intro i
    induction i with
    | zero =>
      intro n x y h1 h2 h3 h4
      exact hE _ _ (R.sep _ _ (by rw [h1, h3]; simp) (by rw [h2, h4]; simp))
    | succ i ih =>
      intro n x y h1 h2 h3 h4
      obtain ⟨z, hz, hz'⟩ := R.exists_place (i : ZMod g)
        (e (n + ∑ k ∈ Finset.range i, if δ (k : ZMod g) then (-1 : ℤ) else 1))
      refine eq.trans (ih n x z h1 h2 hz hz') (step _ z y hz' (by rw [h3, hz]; push_cast; ring) ?_)
      rw [h4, hz, Finset.sum_range_succ, add_assoc]
  set D := ∑ k ∈ Finset.range g, if δ (k : ZMod g) then (-1 : ℤ) else 1 with hD
  have around : ∀ (t : ℕ) (n : ℤ) x y, row x = 0 → col x = e n → row y = 0 →
      col y = e (n + t * D) → E x y := by
    intro t
    induction t with
    | zero =>
      intro n x y h1 h2 h3 h4
      exact hE _ _ (R.sep _ _ (by rw [h1, h3]) (by rw [h2, h4]; simp))
    | succ t ih =>
      intro n x y h1 h2 h3 h4
      obtain ⟨z, hz, hz'⟩ := R.exists_place 0 (e (n + t * D))
      refine eq.trans (ih n x z h1 h2 hz hz') (climb g _ z y hz hz' (by rw [h3]; simp) ?_)
      rw [h4, ← hD]; push_cast; ring_nf
  have first : ∀ (n n' : ℤ) x y, row x = 0 → col x = e n → row y = 0 → col y = e n' → E x y := by
    intro n n' x y h1 h2 h3 h4
    obtain ⟨v, z, hvz⟩ := co
    have h := Int.emod_add_mul_ediv (v * (n' - n)) w
    refine around ((v * (n' - n)) % w).toNat n x y h1 h2 h3 ?_
    rw [h4, Int.toNat_of_nonneg (Int.emod_nonneg _ w0.ne')]
    exact per _ _ (Int.modEq_iff_dvd.2 ⟨-(n' - n) * z - v * (n' - n) / w * D, by
      linear_combination D * h + (n' - n) * hvz⟩)
  have base : ∀ x, ∃ z n, row z = 0 ∧ col z = e n ∧ E z x := by
    intro x
    obtain ⟨y, n, hy, h⟩ := enter x
    obtain ⟨z, hz, hz'⟩ := R.exists_place 0 (e (n - ∑ k ∈ Finset.range (row y).val,
      if δ (k : ZMod g) then (-1 : ℤ) else 1))
    exact ⟨z, _, hz, hz', eq.trans (climb (row y).val _ z y hz hz' (ZMod.natCast_zmod_val _).symm
      (by rw [hy, sub_add_cancel])) (eq.symm h)⟩
  intro x y
  obtain ⟨z, n, h1, h2, h3⟩ := base x
  obtain ⟨z', n', h1', h2', h3'⟩ := base y
  exact eq.trans (eq.symm h3) (eq.trans (first n n' z z' h1 h2 h1' h2') h3')

/-- The third way meets every class if the sum of the signs of the rows is prime to `q - 2`: it
enters each row at `q - 2` places, and its number among them changes by one in each row. -/
theorem restRow_one [NeZero g] (hq : 3 ≤ q)
    (co : IsCoprime (∑ k ∈ Finset.range g, if δ (k : ZMod g) then (-1 : ℤ) else 1) ((q : ℤ) - 2))
    {E : A → A → Prop} (eq : Equivalence E) (hE : ∀ x y, cls s x = cls s y → E x y)
    (next : ∀ x, E x (restRow a b c δ row col x)) : ∀ x y, E x y := by
  have : NeZero q := ⟨by omega⟩
  have nz : ∀ n : ℕ, 0 < n → n < q → (n : ZMod q) ≠ 0 := fun n h h' k => by
    have := Nat.le_of_dvd h ((ZMod.natCast_eq_zero_iff _ _).1 k); omega
  have n1 : (1 : ZMod q) ≠ 0 := by simpa using nz 1 (by omega) (by omega)
  have n2 : (2 : ZMod q) ≠ 0 := by simpa using nz 2 (by omega) (by omega)
  -- the place where a strand enters
  let e : ℤ → ZMod q := fun n => ((2 + n % ((q : ℤ) - 2) : ℤ) : ZMod q)
  have cast : ∀ z z' : ℤ, (z : ZMod q) = z' ↔ (q : ℤ) ∣ z' - z := fun z z' =>
    ZMod.intCast_eq_intCast_iff_dvd_sub z z' q
  have go : ∀ x, δ (row x) = true → col x ≠ 1 → col x ≠ 2 → E x (x + a) := fun x h h1 h2 => by
    have := next x
    rwa [restRow, ite_eq_left h, ite_eq_right h1, ite_eq_right h2] at this
  have go' : ∀ x, δ (row x) = false → col x ≠ -1 → col x ≠ 0 → E x (x + a) := fun x h h1 h2 => by
    have := next x
    rwa [restRow, ite_eq_right (by simp [h]), ite_eq_right h1, ite_eq_right h2] at this
  have dn1 : ∀ x, δ (row x) = true → col x = 2 → E x (x - c) := fun x h h1 => by
    have := next x
    rwa [restRow, ite_eq_left h, ite_eq_right (by rw [h1]; intro h; apply n1; linear_combination h),
      ite_eq_left h1] at this
  have dn2 : ∀ x, δ (row x) = true → col x = 1 → E x (x - b) := fun x h h1 => by
    have := next x
    rwa [restRow, ite_eq_left h, ite_eq_left h1] at this
  have up1 : ∀ x, δ (row x) = false → col x = -1 → E x (x + b) := fun x h h1 => by
    have := next x
    rwa [restRow, ite_eq_right (by simp [h]), ite_eq_left h1] at this
  have up2 : ∀ x, δ (row x) = false → col x = 0 → E x (x + c) := fun x h h1 => by
    have := next x
    rwa [restRow, ite_eq_right (by simp [h]), ite_eq_right (by
      rw [h1]; intro h; exact n1 (by linear_combination h)), ite_eq_left h1] at this
  have step : ∀ (n : ℤ) x y, col x = e n → row y = row x + 1 →
      col y = e (n + if δ (row x) then -1 else 1) → E x y := by
    intro n x y hx hr hy
    have m0 := Int.emod_nonneg n (show (q : ℤ) - 2 ≠ 0 by omega)
    have m1 := Int.emod_lt_of_pos n (show 0 < (q : ℤ) - 2 by omega)
    have hd := Int.emod_add_mul_ediv n ((q : ℤ) - 2)
    cases h : δ (row x) <;> rw [h] at hy
    · rw [ite_eq_right (by simp)] at hy
      by_cases l : n % ((q : ℤ) - 2) = q - 3
      · have l' : (n + 1) % ((q : ℤ) - 2) = 0 := Int.emod_eq_zero_of_dvd
          ⟨n / ((q : ℤ) - 2) + 1, by linear_combination -hd + l⟩
        have hx : col x = -1 := by rw [hx]; simp only [e]; rw [l]; push_cast; simp; ring
        have hy : col y = 2 := by rw [hy]; simp only [e]; rw [l']; simp
        have c1 : col (x + b) = 0 := by rw [R.col_b, hx]; ring
        have c2 : col (x + b + c) = 1 := by rw [R.col_c, c1]; ring
        have h1 : δ (row (x + b)) = false := by rw [R.row_b, h]
        have h2 : δ (row (x + b + c)) = false := by rw [R.row_c, h1]
        refine eq.trans (up1 x h hx) (eq.trans (up2 _ h1 c1) (eq.trans (go' _ h2 ?_ ?_)
          (hE _ _ (R.sep _ _ ?_ ?_))))
        · rw [c2]; intro h; apply n2; linear_combination h
        · rwa [c2]
        · rw [R.row_a, R.row_c, R.row_b, hr]
        · rw [R.col_a, h2, c2, hy, ite_eq_right (by simp)]; ring
      · have l' : (n + 1) % ((q : ℤ) - 2) = n % ((q : ℤ) - 2) + 1 := by
          rw [← Int.emod_add_emod, Int.emod_eq_of_lt (by omega) (by omega)]
        refine eq.trans (go' x h ?_ ?_) (hE _ _ (R.sep _ _ (by rw [R.row_a, hr]) ?_))
        · rw [hx]; intro k
          have k : ((2 + n % ((q : ℤ) - 2) : ℤ) : ZMod q) = ((-1 : ℤ) : ZMod q) := by
            simp only [e] at k; rw [k]; simp
          have := (cast _ _).1 k
          have := Int.le_of_dvd (by omega) ((dvd_neg).2 this)
          omega
        · rw [hx]; intro k
          have k : ((2 + n % ((q : ℤ) - 2) : ℤ) : ZMod q) = ((0 : ℤ) : ZMod q) := by
            simp only [e] at k; rw [k]; simp
          have := (cast _ _).1 k
          have := Int.le_of_dvd (by omega) ((dvd_neg).2 this)
          omega
        · rw [R.col_a, h, hx, hy]; simp only [e]; rw [l']; push_cast; ring
    · rw [ite_eq_left rfl] at hy
      by_cases l : n % ((q : ℤ) - 2) = 0
      · have l' : (n + -1) % ((q : ℤ) - 2) = q - 3 := by
          rw [← Int.emod_add_emod, l, zero_add, ← Int.add_emod_right,
            Int.emod_eq_of_lt (by omega) (by omega)]; ring
        have hx : col x = 2 := by rw [hx]; simp only [e]; rw [l]; simp
        have hy : col y = -1 := by rw [hy]; simp only [e]; rw [l']; push_cast; simp; ring
        have c1 : col (x - c) = 1 := by rw [R.swap.col_sub, hx]; ring
        have c2 : col (x - c - b) = 0 := by rw [R.col_sub, c1]; ring
        have h1 : δ (row (x - c)) = true := by rw [R.swap.row_sub, h]
        have h2 : δ (row (x - c - b)) = true := by rw [R.row_sub, h1]
        refine eq.trans (dn1 x h hx) (eq.trans (dn2 _ h1 c1) (eq.trans (go _ h2 ?_ ?_)
          (hE _ _ (R.sep _ _ ?_ ?_))))
        · rw [c2]; exact n1.symm
        · rw [c2]; exact n2.symm
        · rw [R.row_a, R.row_sub, R.swap.row_sub, hr]
        · rw [R.col_a, h2, c2, hy, ite_eq_left rfl]; ring
      · have l' : (n + -1) % ((q : ℤ) - 2) = n % ((q : ℤ) - 2) - 1 := by
          rw [← Int.emod_add_emod, Int.emod_eq_of_lt (by omega) (by omega)]; ring
        refine eq.trans (go x h ?_ ?_) (hE _ _ (R.sep _ _ (by rw [R.row_a, hr]) ?_))
        · rw [hx]; intro k
          have k : ((1 : ℤ) : ZMod q) = ((2 + n % ((q : ℤ) - 2) : ℤ) : ZMod q) := by
            rw [Int.cast_one]; exact k.symm
          have := Int.le_of_dvd (by omega) ((cast _ _).1 k)
          omega
        · rw [hx]; intro k
          have k : ((2 : ℤ) : ZMod q) = ((2 + n % ((q : ℤ) - 2) : ℤ) : ZMod q) := by
            rw [Int.cast_ofNat]; exact k.symm
          have := Int.le_of_dvd (by omega) ((cast _ _).1 k)
          omega
        · rw [R.col_a, h, hx, hy]; simp only [e]; rw [l']; push_cast; ring
  -- every place is on a strand
  have strand : ∀ x, col x ≠ 0 → col x ≠ 1 → ∃ n, col x = e n := by
    intro x h0 h1
    have lt := ZMod.val_lt (col x)
    have v0 : (col x).val ≠ 0 := fun h => h0 ((ZMod.val_eq_zero _).1 h)
    have v1 : (col x).val ≠ 1 := fun h => h1 (by rw [← ZMod.natCast_zmod_val (col x), h]; simp)
    refine ⟨(col x).val - 2, ?_⟩
    simp only [e]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp
  have enter : ∀ x, ∃ z n, col z = e n ∧ E x z := by
    intro x
    by_cases h0 : col x = 0
    · cases h : δ (row x)
      · have c1 : col (x + c) = 1 := by rw [R.col_c, h0, zero_add]
        have h1 : δ (row (x + c)) = false := by rw [R.row_c, h]
        have c2 : col (x + c + a) = 2 := by
          rw [R.col_a, h1, c1, ite_eq_right (by simp)]; ring
        obtain ⟨n, hn⟩ := strand (x + c + a) (by rwa [c2]) (by
          rw [c2]; intro h; apply n1; linear_combination h)
        exact ⟨_, n, hn, eq.trans (up2 x h h0) (go' _ h1 (by
          rw [c1]; intro h; apply n2; linear_combination h) (by rwa [c1]))⟩
      · have c2 : col (x + a) = -1 := by rw [R.col_a, h, h0, ite_eq_left rfl, zero_add]
        obtain ⟨n, hn⟩ := strand (x + a) (by rw [c2]; exact neg_ne_zero.2 n1) (by
          rw [c2]; intro h; apply n2; linear_combination -h)
        exact ⟨_, n, hn, go x h (by rw [h0]; exact n1.symm) (by rw [h0]; exact n2.symm)⟩
    by_cases h1 : col x = 1
    · cases h : δ (row x)
      · have c2 : col (x + a) = 2 := by rw [R.col_a, h, h1, ite_eq_right (by simp)]; ring
        obtain ⟨n, hn⟩ := strand (x + a) (by rwa [c2]) (by
          rw [c2]; intro h; apply n1; linear_combination h)
        exact ⟨_, n, hn, go' x h (by rw [h1]; intro h; apply n2; linear_combination h)
          (by rwa [h1])⟩
      · have c1 : col (x - b) = 0 := by rw [R.col_sub, h1, sub_self]
        have h2 : δ (row (x - b)) = true := by rw [R.row_sub, h]
        have c2 : col (x - b + a) = -1 := by rw [R.col_a, h2, c1, ite_eq_left rfl, zero_add]
        obtain ⟨n, hn⟩ := strand (x - b + a) (by rw [c2]; exact neg_ne_zero.2 n1) (by
          rw [c2]; intro h; apply n2; linear_combination -h)
        exact ⟨_, n, hn, eq.trans (dn2 x h h1) (go _ h2 (by rw [c1]; exact n1.symm)
          (by rw [c1]; exact n2.symm))⟩
    · obtain ⟨n, hn⟩ := strand x h0 h1
      exact ⟨x, n, hn, eq.refl _⟩
  exact R.one_of_strands (w := (q : ℤ) - 2) (by omega) e (fun n n' k => by simp only [e, k]) co
    eq hE step enter

end Rows

/-! ### The group as rows -/

/-- **Rows from the steps.** `s`, `a` and `b` generate the group, `b - c` is a multiple of `s`, the
multiples of `a` meet the subgroup of `s` and `b` once in `g` steps, those of `b` meet the multiples
of `s` once in `q` steps, and `g a` is `n b` up to a multiple of `s`, where `n` is the sum of the
signs of the rows. -/
theorem exists_rows {A : Type*} [AddCommGroup A] {s a b c : A} {g q : ℕ} [NeZero g]
    (δ : ZMod g → Bool) (gen : AddSubgroup.closure {s, a, b} = ⊤)
    (bc : b - c ∈ AddSubgroup.zmultiples s)
    (hg : ∀ n : ℤ, n • a ∈ AddSubgroup.closure {s, b} ↔ (g : ℤ) ∣ n)
    (hq : ∀ n : ℤ, n • b ∈ AddSubgroup.zmultiples s ↔ (q : ℤ) ∣ n)
    (wrap : g • a - (∑ k ∈ Finset.range g, if δ (k : ZMod g) then (-1 : ℤ) else 1) • b ∈
      AddSubgroup.zmultiples s) :
    ∃ (row : A → ZMod g) (col : A → ZMod q), Rows s a b c g q δ row col := by
  have sb : AddSubgroup.zmultiples s ≤ AddSubgroup.closure {s, b} := by
    rw [AddSubgroup.zmultiples_le]; exact AddSubgroup.subset_closure (by simp)
  have bb : b ∈ AddSubgroup.closure {s, b} := AddSubgroup.subset_closure (by simp)
  have hg0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  let H : ℕ → ℤ := fun i => ∑ k ∈ Finset.range i, if δ (k : ZMod g) then (-1 : ℤ) else 1
  let N : A → ℕ → ℤ → Prop := fun x i k => i < g ∧ x - (i • a + k • b) ∈ AddSubgroup.zmultiples s
  -- one place on with `a`
  have next : ∀ {x i k}, N x i k → (i + 1 < g ∧ N (x + a) (i + 1) k) ∨
      (i + 1 = g ∧ N (x + a) 0 (k + H g)) := by
    rintro x i k ⟨h1, h2⟩
    rcases Nat.lt_or_ge (i + 1) g with h | h
    · exact Or.inl ⟨h, h, by convert h2 using 1; rw [succ_nsmul]; abel⟩
    · have h : i + 1 = g := by omega
      refine Or.inr ⟨h, hg0, ?_⟩
      convert add_mem h2 wrap using 1
      nth_rw 2 [← h]
      rw [succ_nsmul, zero_nsmul, add_smul]; simp only [H]; abel
  have ex : ∀ x, ∃ i k, N x i k := by
    have all : ∀ (n : ℕ) (k l : ℤ), ∃ i k', N (n • a + k • b + l • s) i k' := by
      intro n
      induction n with
      | zero => exact fun k l => ⟨0, k, hg0, by simp⟩
      | succ n ih =>
        intro k l
        obtain ⟨i, k', h⟩ := ih k l
        have e : (n + 1) • a + k • b + l • s = n • a + k • b + l • s + a := by
          rw [succ_nsmul]; abel
        rw [e]
        rcases next h with h | h
        exacts [⟨_, _, h.2⟩, ⟨_, _, h.2⟩]
    intro x
    have hx : x ∈ AddSubgroup.closure {s, a, b} := gen ▸ AddSubgroup.mem_top x
    rw [Set.insert_eq, AddSubgroup.closure_union, AddSubgroup.mem_sup] at hx
    obtain ⟨_, hl, y, hy, rfl⟩ := hx
    obtain ⟨l, rfl⟩ := AddSubgroup.mem_closure_singleton.1 hl
    obtain ⟨n, k, rfl⟩ := AddSubgroup.mem_closure_pair.1 hy
    -- a multiple of `g a` makes the number of steps `a` positive
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 wrap
    obtain ⟨i, k', h⟩ := all (n % g).toNat (k + n / g * H g) (l + n / g * z)
    refine ⟨i, k', h.1, ?_⟩
    convert h.2 using 2
    have e : ((n % g).toNat) • a = (n % g) • a := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    have e2 : n • a = (n % g) • a + (n / g) • (g • a) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv n g]
      rw [add_smul, mul_comm, mul_smul, natCast_zsmul]
    have e3 : g • a = z • s + H g • b := by rw [hz]; simp only [H]; abel
    rw [e, e2, e3]; module
  have uni : ∀ {x i k i' k'}, N x i k → N x i' k' → i = i' ∧ (k : ZMod q) = k' := by
    rintro x i k i' k' ⟨h1, h2⟩ ⟨h3, h4⟩
    have h5 : ((i' : ℤ) - i) • a + (k' - k) • b ∈ AddSubgroup.zmultiples s := by
      convert sub_mem h2 h4 using 1
      rw [sub_smul, natCast_zsmul, natCast_zsmul, sub_smul]; abel
    have h6 := (hg _).1 ((add_mem_cancel_right (zsmul_mem bb (k' - k))).1 (sb h5))
    have h7 : i = i' := by
      have := Int.eq_zero_of_abs_lt_dvd h6 (by rw [abs_lt]; omega)
      omega
    subst h7
    rw [sub_self, zero_smul, zero_add, hq] at h5
    exact ⟨rfl, (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 h5⟩
  choose i k hN using ex
  have rd : ∀ {x j l}, N x j l → ((i x : ℕ) : ZMod g) = j ∧
      ((k x + H (i x) : ℤ) : ZMod q) = ((l + H j : ℤ) : ZMod q) := fun h => by
    obtain ⟨h1, h2⟩ := uni (hN _) h
    rw [h1]; push_cast; rw [h2]; exact ⟨rfl, rfl⟩
  have Ns : ∀ x, N (x + s) (i x) (k x) := fun x => ⟨(hN x).1, by
    convert add_mem (hN x).2 (AddSubgroup.mem_zmultiples s) using 1; abel⟩
  have Nb : ∀ x, N (x + b) (i x) (k x + 1) := fun x => ⟨(hN x).1, by
    convert (hN x).2 using 1; rw [add_smul, one_smul]; abel⟩
  have Nc : ∀ x, N (x + c) (i x) (k x + 1) := fun x => ⟨(hN x).1, by
    convert sub_mem (hN x).2 bc using 1; rw [add_smul, one_smul]; abel⟩
  refine ⟨fun x => i x, fun x => ((k x + H (i x) : ℤ) : ZMod q), fun x => (rd (Ns x)).1,
    fun x => (rd (Nb x)).1, fun x => (rd (Nc x)).1, fun x => ?_, fun x => (rd (Ns x)).2,
    fun x => ?_, fun x => ?_, fun x => ?_, fun x y h1 h2 => ?_⟩
  · rcases next (hN x) with h | h
    · rw [(rd h.2).1]; push_cast; rfl
    · rw [(rd h.2).1, ← Nat.cast_succ, Nat.succ_eq_add_one, h.1]; simp
  · rw [(rd (Nb x)).2]; push_cast; ring
  · rw [(rd (Nc x)).2]; push_cast; ring
  · have e : H (i x + 1) = H (i x) + if δ (i x : ZMod g) then (-1 : ℤ) else 1 :=
      Finset.sum_range_succ _ _
    have : ((k (x + a) + H (i (x + a)) : ℤ) : ZMod q) = ((k x + H (i x + 1) : ℤ) : ZMod q) := by
      rcases next (hN x) with h | h
      · exact (rd h.2).2
      · rw [(rd h.2).2, h.1]; simp [H]
    rw [this, e]; split_ifs <;> push_cast <;> ring
  · have h3 : i x = i y := by
      have := congrArg ZMod.val h1
      rwa [ZMod.val_natCast_of_lt (hN x).1, ZMod.val_natCast_of_lt (hN y).1] at this
    simp only [h3] at h2
    push_cast at h2
    have h4 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (add_right_cancel h2)
    have h5 := sub_mem (sub_mem (hN y).2 (hN x).2) (neg_mem ((hq _).2 h4))
    have h6 : y - x ∈ AddSubgroup.zmultiples s := by
      convert h5 using 1; rw [h3, sub_smul]; abel
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 h6
    exact cls_eq.2 ⟨z, by rw [hz]; abel⟩

/-! ### Three ways that share the edges -/

namespace Rows

variable {A : Type*} [AddCommGroup A] {s a b c : A} {g q : ℕ} {δ : ZMod g → Bool}
  {row : A → ZMod g} {col : A → ZMod q}

/-- The next places on the three ways. -/
noncomputable def _root_.LiftedTours.ways (a b c : A) (δ : ZMod g → Bool) (row : A → ZMod g)
    (col : A → ZMod q) : Fin 3 → A → A :=
  ![alongRow a b δ row col 0, alongRow a c δ row col 1, restRow a b c δ row col]

variable (R : Rows s a b c g q δ row col)
include R

/-- Each way takes one of three steps, which depend on the row only. -/
theorem ways_step (hq : 3 ≤ q) (r : Fin 3) (x : A) :
    ways a b c δ row col r x = x + a ∨
    (row (ways a b c δ row col r x) = row x ∧ (ways a b c δ row col r x =
        (if δ (row x) then x - b else x + b) ∨
      ways a b c δ row col r x = if δ (row x) then x - c else x + c)) := by
  revert r
  refine forall_fin_three.2 ⟨?_, ?_, ?_⟩
  · rcases R.alongRow_coords (h := 0) x with h | h
    exacts [Or.inl h.2.2, Or.inr ⟨h.1, Or.inl h.2.2⟩]
  · rcases R.swap.alongRow_coords (h := 1) x with h | h
    exacts [Or.inl h.2.2, Or.inr ⟨h.1, Or.inr h.2.2⟩]
  · rcases R.restRow_coords hq x with h | h | h
    exacts [Or.inl h.2.2.2, Or.inr ⟨h.1, Or.inl h.2.2⟩, Or.inr ⟨h.1, Or.inr h.2.2⟩]

/-- Two ways never leave a place together. -/
theorem ways_ne (hg : 2 ≤ g) (hq : 3 ≤ q) (ne : b ≠ c) (x : A) :
    ∀ r r', r ≠ r' → ways a b c δ row col r x ≠ ways a b c δ row col r' x := by
  have : Fact (1 < q) := ⟨by omega⟩
  have : Fact (1 < g) := ⟨by omega⟩
  have n2 : (2 : ZMod q) ≠ 0 := fun k => by
    have k : ((2 : ℕ) : ZMod q) = 0 := by simpa using k
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 k); omega
  have ra : row (x + a) ≠ row x := by rw [R.row_a]; simp
  have ab : x + a ≠ x + b := fun h => ra (by rw [h, R.row_b])
  have ac : x + a ≠ x + c := fun h => ra (by rw [h, R.row_c])
  have ab' : x + a ≠ x - b := fun h => ra (by rw [h, R.row_sub])
  have ac' : x + a ≠ x - c := fun h => ra (by rw [h, R.swap.row_sub])
  have bc : x + b ≠ x + c := fun h => ne (add_left_cancel h)
  have bc' : x - b ≠ x - c := fun h => ne (sub_right_injective h)
  have h1 : (0 : ZMod q) ≠ 1 := zero_ne_one
  have h2 : (2 : ZMod q) ≠ 1 := fun h => h1 (by linear_combination -h)
  have h3 : (-1 : ZMod q) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have key : ways a b c δ row col 0 x ≠ ways a b c δ row col 1 x ∧
      ways a b c δ row col 0 x ≠ ways a b c δ row col 2 x ∧
      ways a b c δ row col 1 x ≠ ways a b c δ row col 2 x := by
    change alongRow a b δ row col 0 x ≠ alongRow a c δ row col 1 x ∧
      alongRow a b δ row col 0 x ≠ restRow a b c δ row col x ∧
      alongRow a c δ row col 1 x ≠ restRow a b c δ row col x
    unfold alongRow restRow
    rw [zero_add, one_add_one_eq_two, zero_sub, sub_self]
    split_ifs <;> simp_all [Ne.symm]
  refine forall_fin_three.2 ⟨forall_fin_three.2 ⟨fun h => absurd rfl h, fun _ => key.1,
    fun _ => key.2.1⟩, forall_fin_three.2 ⟨fun _ => key.1.symm, fun h => absurd rfl h,
    fun _ => key.2.2⟩, forall_fin_three.2 ⟨fun _ => key.2.1.symm, fun _ => key.2.2.symm,
    fun h => absurd rfl h⟩⟩

/-- No way goes back over an edge of a way. -/
theorem ways_back (hg : 3 ≤ g) (hq : 3 ≤ q) (r r' : Fin 3) (x : A) :
    ways a b c δ row col r' (ways a b c δ row col r x) ≠ x := by
  have : Fact (1 < g) := ⟨by omega⟩
  have g2 : (2 : ZMod g) ≠ 0 := fun k => by
    have k : ((2 : ℕ) : ZMod g) = 0 := by simpa using k
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 k); omega
  have q2 : (2 : ZMod q) ≠ 0 := fun k => by
    have k : ((2 : ℕ) : ZMod q) = 0 := by simpa using k
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 k); omega
  intro h
  rcases R.ways_step hq r x with e | ⟨e, e'⟩ <;>
    rcases R.ways_step hq r' (ways a b c δ row col r x) with f | ⟨f, f'⟩ <;> rw [h] at f
  · have := congrArg row f
    rw [e, R.row_a, R.row_a] at this
    exact g2 (by linear_combination -this)
  · rw [e, R.row_a] at f; simp at f
  · have := congrArg row f
    rw [R.row_a, e] at this; simp at this
  · rw [h, e] at f'
    -- two steps the same way along a row
    have k : col (ways a b c δ row col r x) = if δ (row x) then col x - 1 else col x + 1 := by
      rcases e' with e' | e' <;> rw [e'] <;> split_ifs <;>
        simp only [R.col_b, R.col_c, R.col_sub, R.swap.col_sub]
    have k' : col x = if δ (row x) then col (ways a b c δ row col r x) - 1 else
        col (ways a b c δ row col r x) + 1 := by
      rcases f' with f' | f' <;> nth_rw 1 [f'] <;> split_ifs <;>
        simp only [R.col_b, R.col_c, R.col_sub, R.swap.col_sub]
    split_ifs at k k'
    · exact q2 (by linear_combination k + k')
    · exact q2 (by linear_combination -k - k')

/-- Every edge of the three steps is on a way. -/
theorem exists_way (hq : 3 ≤ q) (x : A) {y : A} (hy : y = a ∨ y = b ∨ y = c) :
    ∃ r, x + y = ways a b c δ row col r x ∨ x = ways a b c δ row col r (x + y) := by
  have : Fact (1 < q) := ⟨by omega⟩
  have h1 : (0 : ZMod q) ≠ 1 := zero_ne_one
  have key : (x + y = alongRow a b δ row col 0 x ∨ x = alongRow a b δ row col 0 (x + y)) ∨
      (x + y = alongRow a c δ row col 1 x ∨ x = alongRow a c δ row col 1 (x + y)) ∨
      (x + y = restRow a b c δ row col x ∨ x = restRow a b c δ row col (x + y)) := by
    rcases hy with rfl | rfl | rfl
    · suffices h : x + y = alongRow y b δ row col 0 x ∨ x + y = alongRow y c δ row col 1 x ∨
          x + y = restRow y b c δ row col x by tauto
      unfold alongRow restRow
      rw [zero_add, one_add_one_eq_two, zero_sub, sub_self]
      split_ifs <;> simp
    · cases h : δ (row x)
      · suffices h : x + y = alongRow a y δ row col 0 x ∨ x + y = restRow a y c δ row col x by tauto
        unfold alongRow restRow
        rw [h, zero_sub]
        split_ifs <;> simp_all
      · suffices h : x = alongRow a y δ row col 0 (x + y) ∨ x = restRow a y c δ row col (x + y) by
          tauto
        unfold alongRow restRow
        rw [R.row_b, h, zero_add]
        split_ifs <;> simp_all
    · cases h : δ (row x)
      · suffices h : x + y = alongRow a y δ row col 1 x ∨ x + y = restRow a b y δ row col x by tauto
        unfold alongRow restRow
        rw [h, sub_self]
        by_cases k : col x = 0 <;> simp [k]
      · suffices h : x = alongRow a y δ row col 1 (x + y) ∨ x = restRow a b y δ row col (x + y) by
          tauto
        unfold alongRow restRow
        rw [R.row_c, h, one_add_one_eq_two]
        by_cases k : col (x + y) = 2
        · have : (2 : ZMod q) ≠ 1 := fun h => h1 (by linear_combination -h)
          simp [k, this]
        · simp [k]
  rcases key with h | h | h
  exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

end Rows

/-- Signs for `g` rows, `u` of them `-1`. -/
theorem exists_sum_signs {g u : ℕ} [NeZero g] (hu : u ≤ g) : ∃ δ : ZMod g → Bool,
    ∑ k ∈ Finset.range g, (if δ (k : ZMod g) then (-1 : ℤ) else 1) = (g : ℤ) - 2 * u := by
  let δ : ZMod g → Bool := fun r => decide (r.val < u)
  refine ⟨δ, ?_⟩
  have e : ∀ k ∈ Finset.range g, (if δ (k : ZMod g) then (-1 : ℤ) else 1) =
      if k < u then -1 else 1 := fun k hk => by
    simp only [δ, ZMod.val_natCast_of_lt (Finset.mem_range.1 hk), decide_eq_true_eq]
  rw [Finset.sum_congr rfl e, ← Finset.sum_range_add_sum_Ico _ hu,
    Finset.sum_congr rfl (fun k hk => ite_eq_left (Finset.mem_range.1 hk)),
    Finset.sum_congr (s₁ := Finset.Ico u g) rfl
      (fun k hk => ite_eq_right (not_lt.2 (Finset.mem_Ico.1 hk).1))]
  simp only [Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul]
  push_cast [hu]; ring

/-- A step `a` outside of a subgroup that has `s` and `b`, with `2 a` outside too. -/
theorem not_mem_of_outside {A : Type*} [AddCommGroup A] {s a b : A} {H : AddSubgroup A}
    (hs : s ∈ H) (hb : b ∈ H) (a2 : a + a ∉ H) : a + a ∉ AddSubgroup.zmultiples s ∧
      a - b ∉ AddSubgroup.zmultiples s ∧ a + b ∉ AddSubgroup.zmultiples s := by
  have le : AddSubgroup.zmultiples s ≤ H := by rwa [AddSubgroup.zmultiples_le]
  have a1 : a ∉ H := fun h => a2 (add_mem h h)
  exact ⟨fun h => a2 (le h), fun h => a1 (by simpa using add_mem (le h) hb),
    fun h => a1 (by simpa using sub_mem (le h) hb)⟩

/-- **Three ways that share the edges** of `a`, `b` and `c`. Each way `W r` commutes with `s`, and
its classes modulo `s` make one cycle. If `s` has order 3 or more and enough classes, the graph
splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_ways {A : Type*} [AddCommGroup A] [Finite A] {s a b c : A}
    (three : 3 ≤ addOrderOf s)
    (index : LiftedTours.EnoughClasses (addOrderOf s) (AddSubgroup.zmultiples s).index)
    (W : Fin 3 → A → A)
    (inj : ∀ r, Function.Injective (W r)) (add : ∀ r x, W r (x + s) = W r x + s)
    (one : ∀ r, ∀ R : A → A → Prop, Equivalence R → (∀ x y, cls s x = cls s y → R x y) →
      (∀ x, R x (W r x)) → ∀ x y, R x y)
    (ne : ∀ x r r', r ≠ r' → W r x ≠ W r' x) (back : ∀ r r' x, W r' (W r x) ≠ x)
    (step : ∀ r x, W r x - x ∈ ({a, b, c} : Set A) ∨ x - W r x ∈ ({a, b, c} : Set A))
    (all : ∀ x y, y ∈ ({a, b, c} : Set A) → ∃ r, x + y = W r x ∨ x = W r (x + y))
    (a2 : a + a ∉ AddSubgroup.zmultiples s) (b2 : b + b ∉ AddSubgroup.zmultiples s)
    (ab : a - b ∉ AddSubgroup.zmultiples s) (ab' : a + b ∉ AddSubgroup.zmultiples s)
    (bc : b - c ∈ AddSubgroup.zmultiples s) (bc' : b ≠ c) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b, c}) 4 := by
  have h7 := index.le
  have tours : ∀ r, ∃ p k, Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index p k ∧
      ∀ v w, (graph s p).Adj v w ↔ w = W r v ∨ v = W r w :=
    fun r => exists_tour_of_injective (inj r) (add r) (by omega) (one r)
  choose p k T G using tours
  have dis : ∀ r r', r ≠ r' → Disjoint (graph s (p r)) (graph s (p r')) := by
    intro r r' h
    rw [disjoint_left]
    intro v w h1 h2
    rw [G] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ne v r r' h (h1.symm.trans h2)
    · exact back r r' v (by rw [← h1, ← h2])
    · exact back r' r v (by rw [← h2, ← h1])
    · exact ne w r r' h (h1.symm.trans h2)
  have hG : ∀ v w, (circulantGraph {s, a, b, c}).Adj v w ↔
      (∃ r, (graph s (p r)).Adj v w) ∨ (circulantGraph {s}).Adj v w := by
    intro v w
    simp only [G]
    rw [circulantGraph_adj, circulantGraph_adj]
    have split : ∀ x, x ∈ ({s, a, b, c} : Set A) ↔ x ∈ ({s} : Set A) ∨ x ∈ ({a, b, c} : Set A) :=
      fun x => by simp
    rw [split, split]
    constructor
    · rintro ⟨h, (h' | h') | (h' | h')⟩
      · exact Or.inr ⟨h, Or.inl h'⟩
      · obtain ⟨r, hr⟩ := all w _ h'
        rw [add_sub_cancel] at hr
        exact Or.inl ⟨r, hr.symm⟩
      · exact Or.inr ⟨h, Or.inr h'⟩
      · obtain ⟨r, hr⟩ := all v _ h'
        rw [add_sub_cancel] at hr
        exact Or.inl ⟨r, hr⟩
    · rintro (⟨r, h⟩ | ⟨h, h'⟩)
      · refine ⟨?_, ?_⟩
        · rintro rfl
          have h : W r v = v := by rcases h with h | h <;> exact h.symm
          exact back r r v (by rw [h, h])
        · rcases h with h | h
          · rcases step r v with k | k <;> rw [← h] at k
            exacts [Or.inr (Or.inr k), Or.inl (Or.inr k)]
          · rcases step r w with k | k <;> rw [← h] at k
            exacts [Or.inl (Or.inr k), Or.inr (Or.inr k)]
      · exact ⟨h, h'.imp Or.inl Or.inl⟩
  exact isHamiltonDecomposableInto_of_shared_bundles three index a2 b2 ab ab' bc bc' T dis hG

/-- **Two steps in one class whose rows do not make one circle.** Four steps `s`, `a`, `b`, `c`:
`s` has order 3 or more and enough classes, and `b - c` is a multiple of `s`. The classes modulo
`s` make `g` rows of `q` places, joined by the step `a`. With `u` rows of one sign and `g - u` of
the other, `g a` is `(g - 2 u) b` up to a multiple of `s`, and `g - 2 u` is prime to `q - 2`. The
graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_doubled_rows {A : Type*} [AddCommGroup A] [Finite A]
    {s a b c : A} {g q u : ℕ} (three : 3 ≤ addOrderOf s)
    (index : LiftedTours.EnoughClasses (addOrderOf s) (AddSubgroup.zmultiples s).index)
    (gen : AddSubgroup.closure {s, a, b} = ⊤)
    (bc : b - c ∈ AddSubgroup.zmultiples s) (ne : b ≠ c) (g3 : 3 ≤ g) (q3 : 3 ≤ q)
    (hg : ∀ n : ℤ, n • a ∈ AddSubgroup.closure {s, b} ↔ (g : ℤ) ∣ n)
    (hq : ∀ n : ℤ, n • b ∈ AddSubgroup.zmultiples s ↔ (q : ℤ) ∣ n) (hu : u ≤ g)
    (wrap : g • a - ((g : ℤ) - 2 * u) • b ∈ AddSubgroup.zmultiples s)
    (co : IsCoprime ((g : ℤ) - 2 * u) ((q : ℤ) - 2)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b, c}) 4 := by
  have : NeZero g := ⟨by omega⟩
  obtain ⟨δ, sum⟩ := exists_sum_signs hu
  obtain ⟨row, col, R⟩ := exists_rows δ gen bc hg hq (by rwa [sum])
  have a2 : a + a ∉ AddSubgroup.closure {s, b} := fun h => by
    rw [← two_zsmul, hg] at h
    have := Int.le_of_dvd two_pos h
    omega
  have b2 : b + b ∉ AddSubgroup.zmultiples s := fun h => by
    rw [← two_zsmul, hq] at h
    have := Int.le_of_dvd two_pos h
    omega
  obtain ⟨a2, ab, ab'⟩ := not_mem_of_outside (s := s) (b := b) (H := .closure {s, b})
    (AddSubgroup.subset_closure (by simp))
    (AddSubgroup.subset_closure (by simp)) a2
  exact isHamiltonDecomposableInto_of_ways three index (ways a b c δ row col)
    (forall_fin_three.2 ⟨R.alongRow_injective 0, R.swap.alongRow_injective 1,
      R.restRow_injective q3⟩)
    (forall_fin_three.2 ⟨R.alongRow_add 0, R.swap.alongRow_add 1, R.restRow_add⟩)
    (forall_fin_three.2 ⟨fun _ eq h h' => R.alongRow_one q3 0 eq h h',
      fun _ eq h h' => R.swap.alongRow_one q3 1 eq h h',
      fun _ eq h h' => R.restRow_one q3 (by rwa [sum]) eq h h'⟩)
    (R.ways_ne (by omega) q3 ne) (R.ways_back g3 q3)
    (fun r x => by
      rcases R.ways_step q3 r x with h | ⟨-, h | h⟩ <;> rw [h] <;> (try split_ifs) <;> simp)
    (fun x _ hy => R.exists_way q3 x hy) a2 b2 ab ab' bc ne

end LiftedTours

namespace EightSteps
open SimpleGraph ColourSwitch LiftedTours

variable {A : Type*} [AddCommGroup A] {s a b c : A}

/-- If `s`, `a` and `b` generate the group, the multiples of `a` meet the subgroup of `s` and `b`
once in as many steps as this subgroup has classes. -/
theorem zsmul_mem_closure_pair_iff [Finite A] (gen : AddSubgroup.closure {s, a, b} = ⊤) (n : ℤ) :
    n • a ∈ AddSubgroup.closure {s, b} ↔ ((AddSubgroup.closure {s, b}).index : ℤ) ∣ n := by
  have ord : addOrderOf (QuotientAddGroup.mk a : A ⧸ AddSubgroup.closure {s, b}) =
      (AddSubgroup.closure {s, b}).index := by
    refine addOrderOf_eq_card_of_forall_mem_zmultiples fun q => ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hx : x ∈ AddSubgroup.closure {s, a, b} := gen ▸ AddSubgroup.mem_top x
    rw [Set.insert_comm, Set.insert_eq, AddSubgroup.closure_union, AddSubgroup.mem_sup] at hx
    obtain ⟨_, hl, y, hy, rfl⟩ := hx
    obtain ⟨l, rfl⟩ := AddSubgroup.mem_closure_singleton.1 hl
    exact ⟨l, by simp [(QuotientAddGroup.eq_zero_iff y).2 hy]⟩
  rw [← ord, addOrderOf_dvd_iff_zsmul_eq_zero, ← QuotientAddGroup.mk_zsmul,
    QuotientAddGroup.eq_zero_iff]

/-- The multiples of `b` meet those of `s` once in `q` steps, if the class of `b` has order `q`. -/
theorem zsmul_mem_zmultiples_iff (n : ℤ) :
    n • b ∈ AddSubgroup.zmultiples s ↔ (addOrderOf (cls s b) : ℤ) ∣ n := by
  rw [addOrderOf_dvd_iff_zsmul_eq_zero, cls, ← QuotientAddGroup.mk_zsmul,
    QuotientAddGroup.eq_zero_iff]

/-- The class of `b` modulo `s` has order 3 or more if `2 b` is no multiple of `s`. -/
theorem three_le_addOrderOf_cls [Finite A] (b2 : b + b ∉ AddSubgroup.zmultiples s) :
    3 ≤ addOrderOf (cls s b) := by
  have h1 := (zsmul_mem_zmultiples_iff (s := s) (b := b) 1).not
  have h2 := (zsmul_mem_zmultiples_iff (s := s) (b := b) 2).not
  rw [one_smul] at h1
  rw [two_zsmul] at h2
  have h1 := h1.1 fun h => b2 (add_mem h h)
  have h2 := h2.1 b2
  have := addOrderOf_pos (cls s b)
  by_contra h
  rcases (by omega : addOrderOf (cls s b) = 1 ∨ addOrderOf (cls s b) = 2) with h | h
  · exact h1 (by rw [h]; exact one_dvd _)
  · exact h2 (by rw [h]; exact dvd_refl _)

/-- **Eight neighbours, two steps in one class modulo a third, in rows.** `s` has order 3 or more
and enough classes, `b - c` is a multiple of `s`, `2 b` is not, and `s`, `a` and `b` generate
the group. The subgroup of `s` and `b` has `g` classes, 3 or more, and `b` has order `q` modulo
`s`. For some `u` from 0 to `g`, `g a` is `(g - 2 u) b` up to a multiple of `s`,
and `g - 2 u` is prime to
`q - 2`. The graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_doubled_rows [Finite A] [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (hs : s ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (three : 3 ≤ addOrderOf s)
    (index : EnoughClasses (addOrderOf s) (AddSubgroup.zmultiples s).index)
    (gen : AddSubgroup.closure {s, a, b} = ⊤) (g3 : 3 ≤ (AddSubgroup.closure {s, b}).index)
    (b2 : b + b ∉ AddSubgroup.zmultiples s) (bc : b - c ∈ AddSubgroup.zmultiples s) (ne : b ≠ c)
    {u : ℕ} (hu : u ≤ (AddSubgroup.closure {s, b}).index)
    (wrap : (AddSubgroup.closure {s, b}).index • a -
      (((AddSubgroup.closure {s, b}).index : ℤ) - 2 * u) • b ∈ AddSubgroup.zmultiples s)
    (co : IsCoprime (((AddSubgroup.closure {s, b}).index : ℤ) - 2 * u)
      ((addOrderOf (cls s b) : ℤ) - 2)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have s1 := AddSubgroup.mem_zmultiples s
  have hsH : s ∈ AddSubgroup.closure {s, b} := AddSubgroup.subset_closure (by simp)
  have hbH : b ∈ AddSubgroup.closure {s, b} := AddSubgroup.subset_closure (by simp)
  have le : AddSubgroup.zmultiples s ≤ AddSubgroup.closure {s, b} := by
    rwa [AddSubgroup.zmultiples_le]
  have hg := zsmul_mem_closure_pair_iff gen
  have hq := zsmul_mem_zmultiples_iff (s := s) (b := b)
  have q3 := three_le_addOrderOf_cls b2
  -- `a` is outside the rows
  have a2 : a + a ∉ AddSubgroup.closure {s, b} := fun h => by
    rw [← two_zsmul, hg] at h
    have := Int.le_of_dvd two_pos h
    omega
  have a1 : a ∉ AddSubgroup.closure {s, b} := fun h => a2 (add_mem h h)
  have c2 : c + c ∉ AddSubgroup.zmultiples s := fun h => b2 (by
    have := add_mem (add_mem bc bc) h
    rwa [show b - c + (b - c) + (c + c) = b + b by abel] at this)
  have hcH : c ∈ AddSubgroup.closure {s, b} := by
    have := sub_mem hbH (le bc)
    rwa [sub_sub_cancel] at this
  have s2 : s + s ≠ 0 := fun h => by
    have := addOrderOf_le_of_nsmul_eq_zero two_pos (by rwa [two_nsmul] : 2 • s = 0)
    omega
  have z : ∀ {x : A}, x ∉ AddSubgroup.zmultiples s → x ≠ 0 := fun h h' => h (h' ▸ zero_mem _)
  have st : ∀ {x : A}, x + x ∉ AddSubgroup.zmultiples s → Steps s x := fun {x} h =>
    ⟨s2, z h, fun e => h (e ▸ add_mem s1 s1), fun e => h (by
      rw [← neg_eq_iff_add_eq_zero.2 e]; exact add_mem (neg_mem s1) (neg_mem s1))⟩
  have a2' : a + a ∉ AddSubgroup.zmultiples s := fun h => a2 (le h)
  have out : ∀ {x : A}, x ∈ AddSubgroup.closure {s, b} → x + x ∉ AddSubgroup.zmultiples s →
      Steps a x := fun hx h => ⟨z a2', z h, fun e => a1 (e ▸ hx), fun e => a1 (by
    rw [eq_neg_iff_add_eq_zero.2 e]; exact neg_mem hx)⟩
  have bc' : Steps b c := ⟨z b2, z c2, ne, fun e => b2 (by
    rwa [← neg_eq_iff_add_eq_zero.2 e, sub_neg_eq_add] at bc)⟩
  rw [EdgeColours.circulantGraph_eq eight neg hs ha hb hc (st a2') bc' (st b2) (st c2) (out hbH b2)
    (out hcH c2)]
  exact LiftedTours.isHamiltonDecomposableInto_of_doubled_rows three index gen bc ne g3 q3 hg hq hu
    wrap co

/-- There are signs for `g` rows of `q` places, if `q` is odd and `g` is `q (q - 2)` or more: their
sum has a given remainder modulo `q` and is prime to `q - 2`. -/
theorem exists_signs {g k : ℕ} (hk : (2 * k + 3) * (2 * k + 1) ≤ g) (e : ℤ) :
    ∃ u ≤ g, ((2 * k + 3 : ℕ) : ℤ) ∣ (g : ℤ) - 2 * u - e ∧
      IsCoprime ((g : ℤ) - 2 * u) (2 * k + 1) := by
  have co : Nat.Coprime (2 * k + 3) (2 * k + 1) := by
    rw [show 2 * k + 3 = 2 + (2 * k + 1) by ring, Nat.coprime_add_self_left, mul_comm]
    exact (Nat.coprime_mul_right_add_right 2 1 k).2 (by decide)
  -- half of a number modulo an odd one
  have half : ∀ (w : ℕ) (x : ℤ), ∃ y : ℕ, ((2 * w + 1 : ℕ) : ℤ) ∣ x - 2 * y := fun w x => by
    have p : (0 : ℤ) < ((2 * w + 1 : ℕ) : ℤ) := by omega
    refine ⟨((x * (w + 1)) % ((2 * w + 1 : ℕ) : ℤ)).toNat, ?_⟩
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ p.ne')]
    have h := Int.emod_add_mul_ediv (x * (w + 1)) ((2 * w + 1 : ℕ) : ℤ)
    refine ⟨2 * (x * (w + 1) / ((2 * w + 1 : ℕ) : ℤ)) - x, ?_⟩
    push_cast at h ⊢
    linear_combination -2 * h
  obtain ⟨y, hy⟩ := half (k + 1) (g - e)
  obtain ⟨y', hy'⟩ := half k (g - 1)
  obtain ⟨u, hu, hu'⟩ := Nat.chineseRemainder co y y'
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r ≤ g, r ≡ u [MOD 2 * k + 3] ∧ r ≡ u [MOD 2 * k + 1] :=
    ⟨u % ((2 * k + 3) * (2 * k + 1)), (Nat.mod_lt _ (by positivity)).le.trans hk,
      (Nat.mod_modEq _ _).of_mul_right _, (Nat.mod_modEq _ _).of_mul_left _⟩
  have h1 := Nat.modEq_iff_dvd.1 (hr1.trans hu)
  have h2 := Nat.modEq_iff_dvd.1 (hr2.trans hu')
  refine ⟨r, hr, ?_, ?_⟩
  · rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring] at hy
    have := dvd_add hy (h1.mul_left 2)
    rwa [show (g : ℤ) - e - 2 * y + 2 * (y - r) = g - 2 * r - e by ring] at this
  · obtain ⟨z, hz⟩ := dvd_add hy' (h2.mul_left 2)
    push_cast at hz
    exact ⟨1, -z, by linear_combination hz⟩

/-- **Many rows of odd length.** As in `isHamiltonDecomposableInto_of_doubled_rows`, where `b` has
odd order `q` modulo `s`, and the subgroup of `s` and `b` has `q (q - 2)` classes or more, and at
least 3: there is always a good `u`. -/
theorem isHamiltonDecomposableInto_of_many_rows [Finite A] [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (hs : s ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (three : 3 ≤ addOrderOf s)
    (index : EnoughClasses (addOrderOf s) (AddSubgroup.zmultiples s).index)
    (gen : AddSubgroup.closure {s, a, b} = ⊤) (b1 : b ∉ AddSubgroup.zmultiples s)
    (odd : Odd (addOrderOf (cls s b)))
    (many : addOrderOf (cls s b) * (addOrderOf (cls s b) - 2) ≤ (AddSubgroup.closure {s, b}).index)
    (bc : b - c ∈ AddSubgroup.zmultiples s) (ne : b ≠ c) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have hq := zsmul_mem_zmultiples_iff (s := s) (b := b)
  obtain ⟨k, hk⟩ : ∃ k, addOrderOf (cls s b) = 2 * k + 3 := by
    obtain ⟨k, hk⟩ := odd
    rcases k with _ | k
    · exact absurd ((hq 1).2 (by rw [hk]; exact one_dvd _)) (by rwa [one_smul])
    · exact ⟨k, by rw [hk]; ring⟩
  rw [hk, show 2 * k + 3 - 2 = 2 * k + 1 by omega] at many
  -- `g a` is in the subgroup of `s` and `b`
  obtain ⟨l, e, he⟩ := AddSubgroup.mem_closure_pair.1
    (AddSubgroup.nsmul_index_mem (AddSubgroup.closure {s, b}) a)
  obtain ⟨u, hu, h1, h2⟩ := exists_signs many e
  refine isHamiltonDecomposableInto_of_doubled_rows eight neg hs ha hb hc three index gen
    (le_trans (by nlinarith) many) (fun h => ?_) bc ne hu ?_ ?_
  · rw [← two_zsmul, hq, hk] at h
    have := Int.le_of_dvd two_pos h
    omega
  · rw [← hk] at h1
    have h3 := sub_mem (zsmul_mem (AddSubgroup.mem_zmultiples s) l) ((hq _).2 h1)
    convert h3 using 1
    rw [← he, sub_smul _ e]; abel
  · rw [hk]; push_cast
    rwa [show (2 * (k : ℤ) + 3 - 2) = 2 * k + 1 by ring]

end EightSteps
