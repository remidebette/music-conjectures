module

public import MusicConjectures.Paths.BundleStrands
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.Module

/-!
# More squares in a bundle, two by two

A bundle of tours has been made one tour by switches (`BundleStrands.lean`). Here more switches are
put in, for a step `s` of any order `m ≥ 3`.

* `One.slide`: a switch can be moved along the tours, as long as it meets no other one.
* `One.triple`: switches at `x`, at `ν x + s` and at `ν (ν x)` do what the one at `x` does. This is
  the relation `e i * e (i + 1) * e i = e i` of the algebra of H. N. V. Temperley and E. H. Lieb,
  *Relations between the 'percolation' and 'colouring' problem and other graph-theoretical problems
  associated with regular planar lattices*, Proc. Roy. Soc. London Ser. A 322 (1971) 251–280.
* **`One.grow`**: so after a switch the next two free columns can get one each.
* **`Bundle.one_of_full`**: if the number `g` of tours is odd, `g` switches, one on each tour, make
  one tour, as `g - 1` do.
-/

@[expose] public section

namespace Strands

variable {A : Type*} [DecidableEq A]

section abstract

variable {π : Equiv.Perm A} {σ : A × Bool → A × Bool} {a b c : A}

omit [DecidableEq A] in
/-- A function changed to `v` on ends of whole strands is still constant along `σ` elsewhere. -/
theorem patch_off (hj : Joining σ) {T : Set A} (hT : ∀ t ∈ T, Whole σ t) {S : Set (A × Bool)}
    [DecidablePred (· ∈ S)] (hS : ∀ e ∈ S, e.1 ∈ T) {P : A × Bool → Bool} {v : Bool} {e : A × Bool}
    (he : e.1 ∉ T) (h : P (σ e) = P e) :
    (if σ e ∈ S then v else P (σ e)) = if e ∈ S then v else P e := by
  have h1 : e ∉ S := fun h => he (hS e h)
  have h2 : σ e ∉ S := fun h =>
    hj.fst_ne (hT _ (hS _ h)) (e := e) (fun h' => he (h' ▸ hS _ h)) rfl
  rw [ite_eq_right h1, ite_eq_right h2, h]

/-- **A switch moved to the next place.** -/
theorem One.slide_exch (hj : Joining σ) (wa : Whole σ a) (wb : Whole σ b) (wa' : Whole σ (π a))
    (wb' : Whole σ (π b)) (ab : a ≠ b) (n1 : π a ≠ a) (n2 : π a ≠ b) (n3 : π b ≠ a) (n4 : π b ≠ b)
    (h : One π (exch σ a b)) : One π (exch σ (π a) (π b)) := by
  classical
  have ab' : π a ≠ π b := π.injective.ne ab
  intro P hP
  have e1 := hP.2 (π a, false)
  have e2 := hP.2 (π a, true)
  rw [exch_left] at e1 e2
  have t1 := hP.1 (a, true)
  have t2 := hP.1 (b, true)
  simp only [tie, ite_true] at t1 t2
  let S : Set (A × Bool) := {(a, true), (b, true), (π a, false), (π b, false)}
  let R : A × Bool → Bool := fun e => if e ∈ S then P (π a, true) else P e
  have hR : Inv π (exch σ a b) R := by
    constructor
    · rintro ⟨x, _ | _⟩
      · have h := hP.1 (x, false)
        simp only [tie, Bool.false_eq_true, ite_false] at h
        simp [R, S, tie, Equiv.symm_apply_eq, h]
      · have h := hP.1 (x, true)
        simp only [tie, ite_true] at h
        simp [R, S, tie, h]
    · rintro ⟨x, β⟩
      by_cases x1 : x = a
      · subst x1
        rw [exch_left]
        have w := hP.2 (x, false)
        have w' := hP.2 (b, false)
        rw [exch_of_ne (e := (x, false)) n1.symm n3.symm, wa] at w
        rw [exch_of_ne (e := (b, false)) n2.symm n4.symm, wb] at w'
        cases β
        · simp [R, S, n1.symm, n2.symm, n3.symm, n4.symm]
          rw [← w, ← w', Bool.not_false, ← t1, ← t2, e1]
        · simp [R, S]
      by_cases x2 : x = b
      · subst x2
        rw [exch_right ab]
        have w := hP.2 (a, false)
        have w' := hP.2 (x, false)
        rw [exch_of_ne (e := (a, false)) n1.symm n3.symm, wa] at w
        rw [exch_of_ne (e := (x, false)) n2.symm n4.symm, wb] at w'
        cases β
        · simp [R, S, n1.symm, n2.symm, n3.symm, n4.symm]
          rw [← w, ← w', Bool.not_false, ← t1, ← t2, e1]
        · simp [R, S]
      rw [exch_of_ne (e := (x, β)) x1 x2]
      by_cases x3 : x = π a
      · subst x3
        rw [wa']
        cases β <;> simp [R, S, n1, n2]
      by_cases x4 : x = π b
      · subst x4
        rw [wb']
        cases β <;> simp [R, S, n3, n4, e2]
      have w := hP.2 (x, β)
      rw [exch_of_ne (e := (x, β)) x3 x4] at w
      exact patch_off hj (T := {a, b, π a, π b}) (by
        rintro t (rfl | rfl | rfl | rfl) <;> assumption) (S := S)
        (by rintro e (rfl | rfl | rfl | rfl) <;> simp) (by simp [x1, x2, x3, x4]) w
  have k := h R hR
  have out : ∀ e, e ∉ S → R e = P e := fun e he => by simp [R, he]
  have wv : P (a, true) = P (a, false) := by
    have := hP.2 (a, false)
    rwa [exch_of_ne (e := (a, false)) n1.symm n3.symm, wa] at this
  have o1 : (a, false) ∉ S := by simp [S, n1.symm, n3.symm]
  have all : ∀ e, P e = P (a, false) := by
    intro e
    by_cases he : e ∈ S
    · rcases he with rfl | rfl | rfl | rfl
      · exact wv
      · rw [← t2, e1, t1, wv]
      · rw [t1, wv]
      · rw [e1, t1, wv]
    · rw [← out e he, ← out _ o1]; exact k _ _
  exact fun e e' => (all e).trans (all e').symm

/-- **Three switches in a row** that do what the first one does. -/
theorem One.triple_exch (hj : Joining σ) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (wh : ∀ x, x = a ∨ x = b ∨ x = c → Whole σ x ∧ Whole σ (π x) ∧ Whole σ (π (π x)))
    (far : ∀ x y, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) → π x ≠ y ∧ π (π x) ≠ y)
    (h : One π (exch σ a b)) :
    One π (exch (exch (exch σ a b) (π b) (π c)) (π (π a)) (π (π b))) := by
  classical
  obtain ⟨wa, wa', wa''⟩ := wh a (by simp)
  obtain ⟨wb, wb', wb''⟩ := wh b (by simp)
  obtain ⟨-, wc', -⟩ := wh c (by simp)
  have f1 : ∀ x y, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) → π (π x) ≠ π y :=
    fun x y hx hy h' => (far x y hx hy).1 (π.injective h')
  obtain ⟨aa, aa'⟩ := far a a (by simp) (by simp)
  obtain ⟨ab1, ab2⟩ := far a b (by simp) (by simp)
  obtain ⟨ba1, ba2⟩ := far b a (by simp) (by simp)
  obtain ⟨bb1, bb2⟩ := far b b (by simp) (by simp)
  obtain ⟨ca1, -⟩ := far c a (by simp) (by simp)
  obtain ⟨cb1, -⟩ := far c b (by simp) (by simp)
  have g1 := f1 a a (by simp) (by simp)
  have g2 := f1 a b (by simp) (by simp)
  have g3 := f1 a c (by simp) (by simp)
  have g4 := f1 b a (by simp) (by simp)
  have g5 := f1 b b (by simp) (by simp)
  have g6 := f1 b c (by simp) (by simp)
  clear f1 far
  have pab : π a ≠ π b := π.injective.ne ab
  have pbc : π b ≠ π c := π.injective.ne bc
  have pac : π a ≠ π c := π.injective.ne ac
  have ppab : π (π a) ≠ π (π b) := π.injective.ne pab
  intro P hP
  have q : ∀ x β, x ≠ π (π a) → x ≠ π (π b) → P (exch (exch σ a b) (π b) (π c) (x, β)) = P (x, β) :=
    fun x β h1 h2 => by
      have := hP.2 (x, β)
      rwa [exch_of_ne (e := (x, β)) h1 h2] at this
  have q2 : ∀ x β, x ≠ π (π a) → x ≠ π (π b) → x ≠ π b → x ≠ π c →
      P (exch σ a b (x, β)) = P (x, β) := fun x β h1 h2 h3 h4 => by
    have := q x β h1 h2
    rwa [exch_of_ne (e := (x, β)) h3 h4] at this
  have e1 : ∀ β, P (π (π b), β) = P (π (π a), β) := fun β => by
    have := hP.2 (π (π a), β); rwa [exch_left] at this
  have e2 : ∀ β, P (π c, β) = P (π b, β) := fun β => by
    have := q (π b) β g2.symm g5.symm; rwa [exch_left] at this
  have e3 : ∀ β, P (b, β) = P (a, β) := fun β => by
    have := q2 a β aa'.symm ba2.symm ba1.symm ca1.symm; rwa [exch_left] at this
  have e4 : P (π a, true) = P (π a, false) := by
    have := q2 (π a) false g1.symm g4.symm pab pac
    rwa [exch_of_ne (e := (π a, false)) aa ab1, wa'] at this
  have t : ∀ x, P (π x, false) = P (x, true) := fun x => by
    have := hP.1 (x, true); simpa only [tie, ite_true] using this
  -- all inner ends have the value of `(a, true)`
  have i1 : P (π a, false) = P (a, true) := t a
  have i2 : P (π a, true) = P (a, true) := e4.trans i1
  have i3 : P (π (π a), false) = P (a, true) := (t _).trans i2
  have i4 : P (π (π b), false) = P (a, true) := (e1 _).trans i3
  have i5 : P (π b, true) = P (a, true) := (t (π b)).symm.trans i4
  have i6 : P (π b, false) = P (a, true) := (t b).trans (e3 _)
  let S : Set (A × Bool) := {(a, true), (b, true), (π a, false), (π b, false), (π a, true),
    (π b, true), (π (π a), false), (π (π b), false)}
  let R : A × Bool → Bool := fun e => if e ∈ S then P (π (π a), true) else P e
  have hR : Inv π (exch σ a b) R := by
    constructor
    · rintro ⟨x, _ | _⟩
      · have h := hP.1 (x, false)
        simp only [tie, Bool.false_eq_true, ite_false] at h
        simp [R, S, tie, Equiv.symm_apply_eq, h]
      · have h := hP.1 (x, true)
        simp only [tie, ite_true] at h
        simp [R, S, tie, h]
    · rintro ⟨x, β⟩
      by_cases x1 : x = a
      · subst x1
        rw [exch_left]
        cases β
        · simp [R, S, aa.symm, ab1.symm, ba1.symm, bb1.symm, aa'.symm, ab2.symm, ba2.symm,
            bb2.symm, e3]
        · simp [R, S]
      by_cases x2 : x = b
      · subst x2
        rw [exch_right ab]
        cases β
        · simp [R, S, aa.symm, ab1.symm, ba1.symm, bb1.symm, aa'.symm, ab2.symm, ba2.symm,
            bb2.symm, e3]
        · simp [R, S]
      rw [exch_of_ne (e := (x, β)) x1 x2]
      by_cases x3 : x = π a
      · subst x3
        rw [wa']
        cases β <;> simp [R, S]
      by_cases x4 : x = π b
      · subst x4
        rw [wb']
        cases β <;> simp [R, S]
      by_cases x5 : x = π (π a)
      · subst x5
        rw [wa'']
        cases β <;> simp [R, S, aa', ab2, g1, g2]
      by_cases x6 : x = π (π b)
      · subst x6
        rw [wb'']
        cases β <;> simp [R, S, ba2, bb2, g4, g5, e1]
      by_cases x7 : x = π c
      · subst x7
        rw [wc']
        cases β <;> simp [R, S, ca1, cb1, pac.symm, pbc.symm, g3.symm, g6.symm, e2, i5, i6]
      have w := q2 x β x5 x6 x4 x7
      rw [exch_of_ne (e := (x, β)) x1 x2] at w
      exact patch_off hj (T := {a, b, π a, π b, π (π a), π (π b)}) (by
        rintro t (rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption) (S := S)
        (by rintro e (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
        (by simp [x1, x2, x3, x4, x5, x6]) w
  have k := h R hR
  have out : ∀ e, e ∉ S → R e = P e := fun e he => by simp [R, he]
  have o1 : (π c, false) ∉ S := by
    simp [S, pac.symm, pbc.symm, g3.symm, g6.symm]
  have all : ∀ e, P e = P (a, true) := by
    intro e
    by_cases he : e ∈ S
    · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [rfl, e3 _, i1, i6, i2, i5, i3, i4]
    · rw [← i6, ← e2, ← out e he, ← out _ o1]; exact k _ _
  exact fun e e' => (all e).trans (all e').symm

end abstract

/-! ### Switches of a step, one in a column -/

section columns

variable [AddCommGroup A] {s : A} {ν : Equiv.Perm A} {B : Finset A}

/-- One place at most in each class modulo `s`. -/
def Sep (s : A) (B : Finset A) : Prop := ∀ b ∈ B, ∀ b' ∈ B, ∀ z : ℤ, b' = b + z • s → b = b'

/-- No place of `B` is in the class of `y`. -/
def Clear (s : A) (B : Finset A) (y : A) : Prop := ∀ b ∈ B, ∀ z : ℤ, b ≠ y + z • s

omit [DecidableEq A] in
theorem Sep.free (h : Sep s B) (s0 : s ≠ 0) : Free s B := fun x hx hx' =>
  s0 (by simpa using (h x hx _ hx' 1 (by rw [one_smul])).symm)

omit [DecidableEq A] in
theorem Clear.shift {y : A} (h : Clear s B y) (z : ℤ) : Clear s B (y + z • s) :=
  fun b hb z' => by rw [add_assoc, ← add_smul]; exact h b hb _

omit [DecidableEq A] in
theorem Clear.add {y : A} (h : Clear s B y) : Clear s B (y + s) := by simpa using h.shift 1

theorem Sep.insert {y : A} (h : Sep s B) (hy : Clear s B y) : Sep s (insert y B) := by
  intro b hb b' hb' z e
  rcases Finset.mem_insert.1 hb with rfl | k <;> rcases Finset.mem_insert.1 hb' with rfl | k'
  · rfl
  · exact absurd e (hy b' k' z)
  · refine absurd ?_ (hy b k (-z))
    rw [e, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
  · exact h b k b' k' z e

theorem Clear.insert {y y' : A} (h : Clear s B y) (n : ∀ z : ℤ, y' ≠ y + z • s) :
    Clear s (insert y' B) y := by
  intro b hb z
  rcases Finset.mem_insert.1 hb with rfl | hb
  exacts [n z, h b hb z]

theorem Clear.whole {y : A} (h : Clear s B y) : Whole (sw s B) y :=
  whole_of (fun h' => h y h' 0 (by simp)) fun h' => h _ h' (-1) (by simp [sub_eq_add_neg])

/-- A switch moved to the next column. -/
theorem One.slide (comm : ∀ x, ν (x + s) = ν x + s) (s0 : s ≠ 0) (sep : Sep s B) {x : A}
    (c0 : Clear s B x) (c1 : Clear s B (ν x)) (far : ∀ z : ℤ, ν x ≠ x + z • s)
    (h : One ν (sw s (insert x B))) : One ν (sw s (insert (ν x) B)) := by
  have f : ∀ y z : ℤ, ν x + y • s ≠ x + z • s := fun y z h' => far (z - y) (by
    rw [sub_smul, ← add_sub_assoc, ← h', add_sub_cancel_right])
  rw [sw_insert ((sep.insert c0).free s0)] at h
  rw [sw_insert ((sep.insert c1).free s0), ← comm]
  refine h.slide_exch (joining_sw (sep.free s0) s0) c0.whole c0.add.whole c1.whole
    (by rw [comm]; exact c1.add.whole) (by simpa using s0) ?_ ?_ ?_ ?_
  · simpa using far 0
  · simpa using far 1
  · rw [comm]; simpa using f 1 0
  · rw [comm]; simpa using f 1 1

/-- `One.slide` along several columns. -/
theorem One.slides (comm : ∀ x, ν (x + s) = ν x + s) (s0 : s ≠ 0) (sep : Sep s B) {x : A} (n : ℕ)
    (cl : ∀ i ≤ n, Clear s B (ν^[i] x)) (far : ∀ y, ∀ z : ℤ, ν y ≠ y + z • s)
    (h : One ν (sw s (insert x B))) : One ν (sw s (insert (ν^[n] x) B)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have h1 := ih fun i hi => cl i (by omega)
    rw [Function.iterate_succ_apply']
    have c1 := cl (n + 1) le_rfl
    rw [Function.iterate_succ_apply'] at c1
    exact h1.slide comm s0 sep (cl n (by omega)) c1 (far _)

omit [DecidableEq A] in
theorem iterate_add (comm : ∀ x, ν (x + s) = ν x + s) (n : ℕ) (x : A) :
    ν^[n] (x + s) = ν^[n] x + s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, comm, ← Function.iterate_succ_apply' ν]

/-- **Two more switches**, in two columns after the one of `x`, with whole strands in between. -/
theorem One.grow (comm : ∀ x, ν (x + s) = ν x + s) (s0 : s ≠ 0) (s2 : s + s ≠ 0) (sep : Sep s B)
    {x : A} {p n : ℕ} (hp : 0 < p) (hn : p < n) (cl : ∀ i ≤ n, Clear s B (ν^[i] x))
    (far : ∀ y, ∀ z : ℤ, ν y ≠ y + z • s)
    (dist : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → ∀ z : ℤ, ν^[i] x ≠ ν^[j] x + z • s)
    (h : One ν (sw s (insert x B))) :
    One ν (sw s (insert (ν^[p] x + s) (insert (ν^[n] x) (insert x B)))) := by
  have d1 : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → ∀ y z : ℤ, ν^[i] x + y • s ≠ ν^[j] x + z • s :=
    fun i hi j hj ij y z h' => dist i hi j hj ij (z - y) (by
      rw [sub_smul, ← add_sub_assoc, ← h', add_sub_cancel_right])
  have cl0 : Clear s B x := cl 0 (by omega)
  have sx := sep.insert cl0
  have cx : ∀ i ≤ n, 0 < i → Clear s (insert x B) (ν^[i] x) := fun i hi h0 =>
    (cl i hi).insert fun z => dist 0 (by omega) i hi (by omega) z
  -- the three switches next to each other
  have h1 : One ν (sw s (insert (ν^[2] x) (insert (ν^[1] x + s) (insert x B)))) := by
    have c1 := (cx 1 (by omega) one_pos).add
    have c2 : Clear s (insert (ν^[1] x + s) (insert x B)) (ν^[2] x) :=
      (cx 2 (by omega) (by omega)).insert fun z => by
        have := d1 1 (by omega) 2 (by omega) (by omega) 1 z
        rwa [one_smul] at this
    rw [sw_insert (sx.free s0)] at h
    rw [sw_insert (((sx.insert c1).insert c2).free s0), sw_insert ((sx.insert c1).free s0),
      sw_insert (sx.free s0)]
    have e1 : ν^[1] x + s = ν (x + s) := by rw [comm]; rfl
    have e2 : ν^[1] x + s + s = ν (x + s + s) := by rw [comm, comm]; rfl
    have e3 : ν^[2] x + s = ν (ν (x + s)) := by rw [comm, comm]; rfl
    rw [e2, e1, e3]
    have mult : ∀ y, (y = x ∨ y = x + s ∨ y = x + s + s) → ∃ z : ℤ, y = x + z • s := by
      rintro y (rfl | rfl | rfl)
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by rw [two_smul, add_assoc]⟩]
    have it : ∀ z : ℤ, ν (x + z • s) = ν^[1] x + z • s ∧ ν (ν (x + z • s)) = ν^[2] x + z • s := by
      have go : ∀ y (z : ℤ), ν (y + z • s) = ν y + z • s := by
        intro y z
        induction z with
        | zero => simp
        | succ n ih => rw [add_smul, one_smul, ← add_assoc, comm, ih, add_assoc]
        | pred n ih =>
          have := comm (y + (-(n : ℤ) - 1) • s)
          rw [show y + (-(n : ℤ) - 1) • s + s = y + (-(n : ℤ)) • s by module, ih] at this
          rw [← add_right_cancel_iff (a := s), ← this]; module
      exact fun z => ⟨go x z, by rw [go, go]; rfl⟩
    refine h.triple_exch (joining_sw (sep.free s0) s0) (c := x + s + s) (by simpa using s0)
      (by simpa using s0) (by simpa [add_assoc] using s2) (fun y hy => ?_)
      fun y y' hy hy' => ?_
    · obtain ⟨z, rfl⟩ := mult y hy
      rw [(it z).2, (it z).1]
      exact ⟨((cl 0 (by omega)).shift z).whole, ((cl 1 (by omega)).shift z).whole,
        ((cl 2 (by omega)).shift z).whole⟩
    · obtain ⟨z, rfl⟩ := mult y hy
      obtain ⟨z', rfl⟩ := mult y' hy'
      rw [(it z).2, (it z).1]
      exact ⟨d1 1 (by omega) 0 (by omega) (by omega) z z', d1 2 (by omega) 0 (by omega) (by omega)
        z z'⟩
  -- the last one goes on, then the one in the middle
  have h2 := h1.slides comm s0 (sx.insert (cx 1 (by omega) one_pos).add) (n - 2) (fun i hi => by
    rw [← Function.iterate_add_apply]
    refine (cx _ (by omega) (by omega)).insert fun z => ?_
    have := d1 1 (by omega) (i + 2) (by omega) (by omega) 1 z
    rwa [one_smul] at this) far
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), Finset.insert_comm] at h2
  have h3 := h2.slides comm s0 (sx.insert (cx n le_rfl (by omega))) (p - 1) (fun i hi => by
    rw [iterate_add comm, ← Function.iterate_add_apply]
    exact ((cx _ (by omega) (by omega)).insert fun z =>
      dist n le_rfl (i + 1) (by omega) (by omega) z).add) far
  rwa [iterate_add comm, ← Function.iterate_add_apply, Nat.sub_add_cancel hp] at h3

/-- If there is one tour, no switch starts where another one ends: the piece in between would be a
tour of its own. -/
theorem One.no_touch (comm : ∀ x, ν (x + s) = ν x + s) (free : Free s B)
    (far : ∀ y, ∀ z : ℤ, ν y ≠ y + z • s) (h : One ν (sw s B)) {b : A} (hb : b ∈ B)
    (hb' : ν b ∈ B) : False := by
  classical
  let S : Set (A × Bool) := {(b, true), (b + s, true), (ν b, false), (ν b + s, false)}
  have fb := free b hb
  have fb' := free _ hb'
  have hS : Inv ν (sw s B) fun e => decide (e ∈ S) := by
    constructor
    · rintro ⟨y, _ | _⟩
      · simp [S, tie, Equiv.symm_apply_eq, comm]
      · simp only [S, tie, ite_true, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
          Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, false_or, or_false,
          ν.injective.eq_iff, ← comm]
    · rintro ⟨y, β⟩
      refine decide_eq_decide.2 ?_
      by_cases a : y ∈ B
      · have fy := free y a
        have n1 : y + s ≠ b := fun e => fy (e ▸ hb)
        have n2 : y + s ≠ ν b := fun e => fy (e ▸ hb')
        have n3 : y ≠ b + s := fun e => fb (e ▸ a)
        have n4 : y ≠ ν b + s := fun e => fb' (e ▸ a)
        cases β <;> simp [S, sw, a, n1, n2, n3, n4]
      by_cases a' : y - s ∈ B
      · have n1 : y ≠ b := fun e => a (e ▸ hb)
        have n2 : y ≠ ν b := fun e => a (e ▸ hb')
        have n3 : y - s ≠ b + s := fun e => fb (e ▸ a')
        have n4 : y - s ≠ ν b + s := fun e => fb' (e ▸ a')
        cases β <;> simp [S, sw, a, a', n1, n2, n3, n4, sub_eq_iff_eq_add]
      · have n1 : y ≠ b := fun e => a (e ▸ hb)
        have n2 : y ≠ ν b := fun e => a (e ▸ hb')
        have n3 : y ≠ b + s := fun e => a' (by rw [e, add_sub_cancel_right]; exact hb)
        have n4 : y ≠ ν b + s := fun e => a' (by rw [e, add_sub_cancel_right]; exact hb')
        cases β <;> simp [S, sw, a, a', n1, n2, n3, n4]
  have h1 := decide_eq_decide.1 (h _ hS (b, true) (b, false))
  have h2 : (b, false) ∈ S := h1.1 (by simp [S])
  simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Bool.false_eq_true,
    and_false, and_true, false_or] at h2
  rcases h2 with h2 | h2
  · exact far b 0 (by simpa using h2.symm)
  · exact far b (-1) (by rw [neg_smul, one_smul]; exact eq_add_neg_of_add_eq h2.symm)

end columns

/-! ### One switch on each tour -/

variable [AddCommGroup A] {s : A} {ν : Equiv.Perm A} {B : Finset A}

/-- **One switch on each tour**, if the number of tours is odd: one tour is left. Without one of
the switches the tours are joined one after the other, passed up and down in turn, and the last
switch is between two that are passed the same way. -/
theorem Bundle.one_of_full [Finite A] {g : ℕ} [NeZero g] {L : A → ZMod g} (H : Bundle s ν g L)
    (s0 : s ≠ 0) (free : Free s B) (inj : Set.InjOn L B) (card : B.card = g) (odd : Odd g) :
    One ν (sw s B) := by
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (card ▸ odd.pos)
  obtain ⟨B', hB, rfl⟩ : ∃ B', x ∉ B' ∧ insert x B' = B :=
    ⟨B.erase x, by simp, Finset.insert_erase hx⟩
  rw [Finset.card_insert_of_notMem hB] at card
  have free' := free.mono (Finset.subset_insert x B')
  have h1 := H.one_of_injOn s0 free' (inj.mono (by simp)) card
  have x1 := free x (Finset.mem_insert_self x B')
  simp only [Finset.mem_insert, not_or] at x1
  have x2 : x - s ∉ B' := fun h => by
    have := free _ (Finset.mem_insert_of_mem h)
    rw [sub_add_cancel] at this
    exact this (Finset.mem_insert_self x B')
  have nL : ∀ y ∈ B', L y ≠ L x := fun y hy e => hB (by
    have := inj (Finset.mem_insert_of_mem hy) (Finset.mem_insert_self x B') e
    rwa [← this])
  -- a square goes from an even tour to an odd one, or back
  have next : ∀ y ∈ B', (L (y + s) - L x - 1).val = (L y - L x - 1).val + 1 := fun y hy => by
    have g1 : g ≠ 1 := by rintro rfl; exact nL y hy (Subsingleton.elim _ _)
    have h1 := ZMod.val_one'' g1
    rw [H.add, show L y + 1 - L x - 1 = (L y - L x - 1) + 1 by ring, ZMod.val_add_of_lt, h1]
    rw [h1]
    by_contra h
    have h2 := ZMod.val_lt (L y - L x - 1)
    have h3 : ((L y - L x - 1).val + 1 : ℕ) = g := by omega
    have h4 := congrArg (Nat.cast : ℕ → ZMod g) h3
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one, sub_add_cancel, ZMod.natCast_self,
      sub_eq_zero] at h4
    exact nL y hy h4
  let O : A × Bool → Bool := fun e => decide (Even (L e.1 - L x - 1).val) ^^ e.2
  have hO : Orient ν (sw s B') O := by
    constructor
    · rintro ⟨y, _ | _⟩
      · have := H.next (ν.symm y)
        rw [Equiv.apply_symm_apply] at this
        simp [O, tie, this]
      · simp [O, tie, H.next]
    · rintro ⟨y, β⟩
      by_cases a : y ∈ B'
      · simp only [O, sw, a, ite_true, next y a, Nat.even_add_one]
        cases β <;> simp [-Nat.not_even_iff_odd]
      by_cases b : y - s ∈ B'
      · have := next _ b
        rw [sub_add_cancel] at this
        simp only [O, sw, a, b, ite_true, ite_false, this, Nat.even_add_one]
        cases β <;> simp [-Nat.not_even_iff_odd]
      · simp [O, sw, a, b]
  intro P hP
  rw [sw_insert free] at hP
  refine h1 P (hP.of_same (joining_sw free' s0) hO (whole_of hB x2)
    (whole_of x1.2 (by simpa using hB)) (fun h => x1.1 h.symm) ?_)
  have e : (-1 : ZMod g).val + 1 = g := by
    obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by have := odd.pos; omega⟩
    rw [ZMod.val_neg_one]
  have ev : Even (-1 : ZMod g).val := by
    rw [← e, Nat.odd_add_one, Nat.not_odd_iff_even] at odd; exact odd
  simp [O, H.add, ev]

end Strands
