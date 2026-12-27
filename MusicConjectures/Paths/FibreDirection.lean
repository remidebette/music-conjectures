module

public import MusicConjectures.Paths.FibreSquare

/-!
# The direction of a tour along one edge

`Link P x y`: `x` and `y` follow each other on the tour `P`, in one order or the other.
`Dir P e x y` says in which order. A tour keeps its direction from one edge to the next (`Dir.next`),
which is how `FibreStairs.lean` and `FibreDirect.lean` follow tours.

Two earlier theorems are stated again with these words: a tour that closes at `a` or `b`
(`isHamiltonDecomposableInto_of_odd_shift`), and an alternating square with its directions as
hypotheses (`isHamiltonDecomposableInto_of_dir`).
-/

@[expose] public section

namespace FibreSwitches

open SimpleGraph TurnBlocks TourDirection Wheel ColourSwitch

universe v

variable {A : Type v} [AddCommGroup A] {a b : A} {n : ℕ} {P P' : Equiv.Perm A}
  {f g : ℕ → Fin 4 → A} {h h' : Fin 4} {x y x' y' z r s : A} {e e₁ : Bool}

/-! ### Directions -/

/-- `x` and `y` are next to each other on the tour `P`. -/
def Link (P : Equiv.Perm A) (x y : A) : Prop := y = P x ∨ y = P.symm x

omit [AddCommGroup A] in
theorem Link.symm (l : Link P x y) : Link P y x := by
  rcases l with rfl | rfl
  exacts [Or.inr (P.symm_apply_apply x).symm, Or.inl (P.apply_symm_apply x).symm]

/-- The tour goes from `x` to `y` (`e` true) or from `y` to `x`. -/
def Dir (P : Equiv.Perm A) (e : Bool) (x y : A) : Prop := bif e then P x = y else P y = x

omit [AddCommGroup A] in
theorem Dir.flip (d : Dir P e x y) : Dir P (!e) y x := by cases e <;> exact d

omit [AddCommGroup A] in
theorem Link.exists_dir (l : Link P x y) : ∃ e, Dir P e x y := by
  rcases l with rfl | rfl
  exacts [⟨true, rfl⟩, ⟨false, P.apply_symm_apply x⟩]

omit [AddCommGroup A] in
/-- The tour keeps its direction from one edge to the next. -/
theorem Dir.next (d : Dir P e x y) (l : Link P y z) (ne : z ≠ x) : Dir P e y z := by
  cases e
  · change P y = x at d
    rcases l with rfl | rfl
    exacts [absurd d ne, P.apply_symm_apply y]
  · change P x = y at d
    rcases l with rfl | rfl
    exacts [rfl, absurd (by rw [← d, P.symm_apply_apply]) ne]

theorem Dir.side {u : A → Bool} (d : Dir P e x y) (s : Side a b P u) : u y = u x := by
  cases e
  exacts [(s.go y).symm.trans (congrArg u d), (congrArg u d).symm.trans (s.go x)]

theorem Dir.add (d : Dir P e x y) (W : Wheel a b n P f h) (v : Fin 4) :
    Dir P e (x + spot a b v) (y + spot a b v) := by
  cases e
  exacts [(W.comm y v).trans (congrArg (· + spot a b v) d),
    (W.comm x v).trans (congrArg (· + spot a b v) d)]

omit [AddCommGroup A] in
/-- The moves with the first two tours exchanged. -/
theorem exists_swap {Q : Equiv.Perm A} (x y : A) : (∃ m, y = move ![P, P', Q] x m) ↔
    ∃ m, y = move ![P', P, Q] x m := by
  constructor <;> rintro ⟨⟨i, d⟩, rfl⟩ <;> fin_cases i
  exacts [⟨(1, d), by cases d <;> rfl⟩, ⟨(0, d), by cases d <;> rfl⟩, ⟨(2, d), by cases d <;> rfl⟩,
    ⟨(1, d), by cases d <;> rfl⟩, ⟨(0, d), by cases d <;> rfl⟩, ⟨(2, d), by cases d <;> rfl⟩]

omit [AddCommGroup A] in
theorem injective_swap {Q : Equiv.Perm A} (inj : ∀ x, Function.Injective (move ![P, P', Q] x)) (x :
    A) :
    Function.Injective (move ![P', P, Q] x) := by
  let σ : Fin 3 × Bool → Fin 3 × Bool := fun m => (Equiv.swap 0 1 m.1, m.2)
  have h1 : move ![P', P, Q] x = move ![P, P', Q] x ∘ σ := by
    funext ⟨i, d⟩
    fin_cases i <;> cases d <;> rfl
  rw [h1]
  exact (inj x).comp fun m m' e => Prod.ext ((Equiv.swap 0 1).injective (Prod.ext_iff.1 e).1)
    (Prod.ext_iff.1 e).2

/-- **A tour that closes at `a` or `b`**: three tours, with the switches of `FibreEven.lean`. -/
theorem isHamiltonDecomposableInto_of_odd_shift [Finite A] {G : SimpleGraph A} {Q : Equiv.Perm A}
    (W : Wheel a b n P f h) (W' : Wheel a b n P' g h') (even : n % 2 = 0) (large : 6 ≤ n)
    (hh : (label true h ^^ label false h) = true) (ha : a + a = 0) (hb : b + b = 0) (ab : a ≠ b)
    (turn : ∀ y, (Q y = y + a ∧ Q.symm y = y + b) ∨ (Q y = y + b ∧ Q.symm y = y + a))
    (hG : ∀ x y, G.Adj x y ↔ ∃ m, y = move ![P, P', Q] x m)
    (inj : ∀ x, Function.Injective (move ![P, P', Q] x)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  by_cases c0 : h' = 0
  · obtain ⟨τ, D, B, -, second⟩ := exists_three W W' large c0
    exact B.isHamiltonDecomposableInto W W' (by omega) (by omega) ha hb ab W.comm W'.comm turn hG
        inj
      (fun F K => K.one_long_even (by omega) (by omega) (by omega) hh) second
  · obtain ⟨τ, D, B, -, second⟩ := exists_one W W' (by omega) c0
    exact B.isHamiltonDecomposableInto W W' (by omega) (by omega) ha hb ab W.comm W'.comm turn hG
        inj
      (fun F K => K.one_long_even (by omega) (by omega) (by omega) hh) second

/-- `isHamiltonDecomposableInto_of_square` with the directions as hypotheses: the edges `x — y` and
`x' — y'` of the first tour have the same direction exactly when their lifts are on the same side.
-/
theorem isHamiltonDecomposableInto_of_dir [Finite A] {G : SimpleGraph A} {Q : Equiv.Perm A}
    (W : Wheel a b n P f h) (W' : Wheel a b n P' g h') (even : n % 2 = 0) (large : 8 ≤ n)
    (hh' : h' = 0 ∨ h' = 3) (ha : a + a = 0) (hb : b + b = 0) (ab : a ≠ b)
    (turn : ∀ y, (Q y = y + a ∧ Q.symm y = y + b) ∨ (Q y = y + b ∧ Q.symm y = y + a))
    (hG : ∀ x y, G.Adj x y ↔ ∃ m, y = move ![P, P', Q] x m)
    (inj : ∀ x, Function.Injective (move ![P, P', Q] x)) {u u' : A → Bool} (s : Side a b P u)
    (s' : Side a b P' u') (d : Dir P e x y) (d' : Dir P e₁ x' y') (hx' : P' x' = x) (hy' : P' y' =
        y)
    (hw : e₁ = e ↔ u x' = u x) (ne : u' x ≠ u' y)
    (c1 : ∀ v, y' ≠ x + spot a b v) (c2 : ∀ v, x' ≠ y + spot a b v)
    (c3 : ∀ v, P' x ≠ y + spot a b v) (c4 : ∀ v, P' y ≠ x + spot a b v) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  have k1 := d.side s
  have k2 := d'.side s
  cases e <;> cases e₁
  · exact isHamiltonDecomposableInto_of_square W W' even large hh' ha hb ab turn hG inj s s' d hy'
        hx'
      (Or.inl ⟨d', by rw [k1, k2]; exact hw.1 rfl⟩) ne.symm c2 c1 c4 c3
  · exact isHamiltonDecomposableInto_of_square W W' even large hh' ha hb ab turn hG inj s s' d hy'
        hx'
      (Or.inr ⟨d', by rw [k1]; exact fun h => absurd (hw.2 h) (by decide)⟩) ne.symm c2 c1 c4 c3
  · exact isHamiltonDecomposableInto_of_square W W' even large hh' ha hb ab turn hG inj s s' d hx'
        hy'
      (Or.inr ⟨d', by rw [k2]; exact fun h => absurd (hw.2 h) (by decide)⟩) ne c1 c2 c3 c4
  · exact isHamiltonDecomposableInto_of_square W W' even large hh' ha hb ab turn hG inj s s' d hx'
        hy'
      (Or.inl ⟨d', hw.1 rfl⟩) ne c1 c2 c3 c4

/-! ### Small facts -/

/-- `0` and `a + b`, among the four places of a fibre. -/
theorem even_mem {K : AddSubgroup A} (hK : Fibre K a b) (v : Fin 4) :
    spot a b v ∈ AddSubgroup.zmultiples (a + b) ↔ (label true v ^^ label false v) = false := by
  have two : (a + b) + (a + b) = 0 := by rw [add_add_add_comm, hK.ha, hK.hb, add_zero]
  have key : ∀ v, spot a b v ∈ AddSubgroup.zmultiples (a + b) → v = 0 ∨ v = 3 := by
    rintro v ⟨q, hq⟩
    change q • (a + b) = _ at hq
    rcases Int.even_or_odd' q with ⟨p, rfl | rfl⟩
    · refine Or.inl (hK.inj (hq.symm.trans ?_))
      rw [mul_comm, mul_smul, two_smul, two, smul_zero]
      rfl
    · refine Or.inr (hK.inj (hq.symm.trans ?_))
      rw [add_smul, mul_comm, mul_smul, two_smul, two, smul_zero, zero_add, one_smul]
      rfl
  constructor
  · intro h1
    rcases key v h1 with rfl | rfl <;> decide
  · intro h1
    have h2 : v = 0 ∨ v = 3 := by revert h1; revert v; decide
    rcases h2 with rfl | rfl
    exacts [zero_mem _, AddSubgroup.mem_zmultiples _]

theorem not_dvd_between {L z : ℤ} (h1 : 1 ≤ z) (h2 : z < L) : ¬ L ∣ z := fun h3 => by
  have := Int.le_of_dvd (by omega) h3
  omega

/-- The two steps exchanged. -/
theorem _root_.TurnBlocks.Apart.symm (six : Apart ![r, s] a b) : Apart ![s, r] a b := by
  refine ⟨fun m m' h => ?_, fun i => ?_, fun i => ?_, fun i => ?_, six.a0, six.b0, six.ne⟩
  · have := @six.steps (Equiv.swap 0 1 m.1, m.2) (Equiv.swap 0 1 m'.1, m'.2) (by
      obtain ⟨i, d⟩ := m
      obtain ⟨j, d'⟩ := m'
      fin_cases i <;> fin_cases j <;> exact h)
    exact Prod.ext ((Equiv.swap 0 1).injective (Prod.ext_iff.1 this).1) (Prod.ext_iff.1 this).2
  all_goals fin_cases i
  exacts [six.zero 1, six.zero 0, six.left 1, six.left 0, six.right 1, six.right 0]

end FibreSwitches
