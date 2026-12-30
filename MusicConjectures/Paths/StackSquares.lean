module

public import MusicConjectures.Paths.PairOfSquares

/-!
# Stacks of squares

`a`, `b = ν r a` and `c = ν r b` are places in three classes modulo the step `s`. A stack is a set
of squares of the bundle `r` at `k` heights in a row, which start in turn in the class of `a` and
in that of `b`. The tours of the bundle where they start are all different, if there are more than
`k` of them.

* `StepOne.one_or_one`: one tour of `s`, and nothing touches the three classes at two heights. A
  stack of two squares that starts at `a`, or the one that starts at `b`, leaves one tour.
* **`StepOne.exists_stack`**: the same for any even number of squares.

The first is `Strands.one_or_one`, with the edges of `s` as strands; then two squares at a time are
added by the relation `e f e = e` of `AbsorbSquares.lean`. This is our own.
-/

@[expose] public section

namespace LiftedTours

open Strands

variable {A : Type*} [AddCommGroup A] {s : A} {ν : Fin 3 → Equiv.Perm A} {B B' : Fin 3 → Finset A}

/-- No square starts or ends at `y`. -/
def Off (ν : Fin 3 → Equiv.Perm A) (B : Fin 3 → Finset A) (y : A) : Prop :=
  ∀ r, y ∉ B r ∧ (ν r).symm y ∉ B r

section edges

open Classical in
/-- The edges of `s` as strands, from `a` to `a + s`; a square joins its two edges. -/
noncomputable def edgeEnds (ν : Fin 3 → Equiv.Perm A) (B : Fin 3 → Finset A) (e : A × Bool) :
    A × Bool :=
  if h : ∃ r, e.1 ∈ B r then (ν h.choose e.1, e.2) else
  if h : ∃ r, (ν r).symm e.1 ∈ B r then ((ν h.choose).symm e.1, e.2) else (e.1, !e.2)

omit [AddCommGroup A] in
theorem edgeEnds_start (ns : NoShared ν B) {r : Fin 3} {x : A} (hx : x ∈ B r) (β : Bool) :
    edgeEnds ν B (x, β) = (ν r x, β) := by
  have h : ∃ r, x ∈ B r := ⟨r, hx⟩
  have e : h.choose = r := (ns _ _ _ h.choose_spec _ hx).1 rfl
  simp only [edgeEnds]
  rw [dite_eq_left h, e]

omit [AddCommGroup A] in
theorem edgeEnds_end (ns : NoShared ν B) {r : Fin 3} {x : A} (hx : x ∈ B r) (β : Bool) :
    edgeEnds ν B (ν r x, β) = (x, β) := by
  have h' : ¬ ∃ r', ν r x ∈ B r' := fun ⟨r', h⟩ => (ns _ _ _ h _ hx).2.1 rfl
  have h : ∃ r', (ν r').symm (ν r x) ∈ B r' := ⟨r, by simpa using hx⟩
  have e : h.choose = r := (ns _ _ _ h.choose_spec _ hx).2.2 (by simp)
  simp only [edgeEnds]
  rw [dite_eq_right h', dite_eq_left h, e, Equiv.symm_apply_apply]

omit [AddCommGroup A] in
theorem edgeEnds_off {x : A} (hx : Off ν B x) (β : Bool) : edgeEnds ν B (x, β) = (x, !β) := by
  simp only [edgeEnds]
  rw [dite_eq_right fun ⟨r, h⟩ => (hx r).1 h, dite_eq_right fun ⟨r, h⟩ => (hx r).2 h]

omit [AddCommGroup A] in
/-- A place starts a square, ends one, or is off all. -/
theorem off_or (ν : Fin 3 → Equiv.Perm A) (B : Fin 3 → Finset A) (x : A) :
    (∃ r, x ∈ B r) ∨ (∃ r, ∃ y ∈ B r, x = ν r y) ∨ Off ν B x := by
  by_cases h1 : ∃ r, x ∈ B r
  · exact Or.inl h1
  by_cases h2 : ∃ r, (ν r).symm x ∈ B r
  · obtain ⟨r, h⟩ := h2
    exact Or.inr (Or.inl ⟨r, _, h, by simp⟩)
  · exact Or.inr (Or.inr fun r => ⟨fun h => h1 ⟨r, h⟩, fun h => h2 ⟨r, h⟩⟩)

omit [AddCommGroup A] in
theorem joining_edgeEnds (ns : NoShared ν B) : Joining (edgeEnds ν B) := by
  constructor <;> rintro ⟨x, β⟩ <;> rcases off_or ν B x with ⟨r, h⟩ | ⟨r, y, h, rfl⟩ | h
  · rw [edgeEnds_start ns h, edgeEnds_end ns h]
  · rw [edgeEnds_end ns h, edgeEnds_start ns h]
  · rw [edgeEnds_off h, edgeEnds_off h, Bool.not_not]
  · rw [edgeEnds_start ns h]; exact fun e => (ns _ _ _ h _ h).2.1 (congrArg Prod.fst e).symm
  · rw [edgeEnds_end ns h]; exact fun e => (ns _ _ _ h _ h).2.1 (congrArg Prod.fst e)
  · rw [edgeEnds_off h]; simp

theorem StepOne.one (h : StepOne s ν B) (ns : NoShared ν B) :
    One (Equiv.addRight s) (edgeEnds ν B) := by
  intro P hP
  have up : ∀ x, P (x, true) = P (x + s, false) := fun x => (hP.1 (x, true)).symm
  have key := h (fun x => P (x, false)) (fun r x hx => ?_) fun x hx => ?_
  · have all : ∀ e : A × Bool, P e = P (0, false) := by
      rintro ⟨x, _ | _⟩
      · exact key _ _
      · rw [up]; exact key _ _
    exact fun e e' => (all e).trans (all e').symm
  · have h1 := hP.2 (x, false)
    have h2 := hP.2 (x, true)
    rw [edgeEnds_start ns hx] at h1 h2
    rw [up, up] at h2
    exact ⟨h1.symm, h2.symm⟩
  · have h1 := hP.2 (x, false)
    rw [edgeEnds_off hx] at h1
    rw [← up]; exact h1

/-- **Two squares at two heights in a row**, one of the two orders. -/
theorem StepOne.one_or_one [Finite A] [DecidableEq A] (h : StepOne s ν B) (ns : NoShared ν B)
    (s0 : s ≠ 0) {a b c : A} (ab : cls s a ≠ cls s b) (ac : cls s a ≠ cls s c)
    (bc : cls s b ≠ cls s c) (off : ∀ y ∈ [a, b, c, a + s, b + s, c + s], Off ν B y) {r : Fin 3}
    (hb : ν r a = b) (hc : ν r b = c) (comm : ∀ x, ν r (x + s) = ν r x + s) :
    StepOne s ν (add (add B r a) r (b + s)) ∨ StepOne s ν (add (add B r b) r (a + s)) := by
  have ne : ∀ {x y : A}, cls s x ≠ cls s y → x ≠ y := fun h e => h (congrArg _ e)
  have cs : ∀ y : A, cls s (y + s) = cls s y := fun y => by simp
  have ne0 : ∀ x : A, x + s ≠ x := fun x h => s0 (by simpa using h)
  have wh : ∀ y ∈ [a, b, c, a + s, b + s, c + s], Whole (edgeEnds ν B) y := fun y hy β =>
    edgeEnds_off (off y hy) β
  -- what is constant after the squares
  have back : ∀ {u v w : A} {B' : Fin 3 → Finset A}, (∀ r, B r ⊆ B' r) →
      (∀ y, Off ν B y → y ∉ [u, v, v + s, w + s] → Off ν B' y) →
      (∀ β : A → Bool, (∀ r, ∀ x ∈ B' r, β x = β (ν r x) ∧ β (x + s) = β (ν r x + s)) →
        (β u = β v ∧ β (u + s) = β (v + s)) ∧
          β (v + s) = β (w + s) ∧ β (v + s + s) = β (w + s + s)) →
      One (Equiv.addRight s) (exch (exch (edgeEnds ν B) u v) (Equiv.addRight s v)
        (Equiv.addRight s w)) → StepOne s ν B' := by
    intro u v w B' sub new sq one β h1 h2
    obtain ⟨⟨e1, e2⟩, e3, e4⟩ := sq β h1
    have := one (fun e => β (if e.2 then e.1 + s else e.1)) ⟨?_, ?_⟩
    · exact fun x y => this (x, false) (y, false)
    · rintro ⟨x, _ | _⟩ <;> simp [tie]
    · rintro ⟨x, β'⟩
      simp only [Equiv.coe_addRight, exch]
      by_cases x1 : x = v + s
      · subst x1; cases β' <;> simp [e3, e4]
      by_cases x2 : x = w + s
      · subst x2; cases β' <;> simp [x1, e3, e4]
      by_cases x3 : x = u
      · subst x3; cases β' <;> simp [x1, x2, e1, e2]
      by_cases x4 : x = v
      · subst x4; cases β' <;> simp [s0, x2, x3, e1, e2]
      · simp only [x1, x2, x3, x4, ite_false]
        rcases off_or ν B x with ⟨r, h⟩ | ⟨r, y, h, rfl⟩ | h
        · have := h1 r x (sub r h)
          rw [edgeEnds_start ns h]; cases β' <;> simp [this.1, this.2]
        · have := h1 r y (sub r h)
          rw [edgeEnds_end ns h]; cases β' <;> simp [this.1, this.2]
        · have := h2 x (new x h (by simp [x1, x2, x3, x4]))
          rw [edgeEnds_off h]; cases β' <;> simp [this]
  have new : ∀ {x y z x' : A}, ν r x = y → ν r x' = z → ∀ w, Off ν B w →
      w ≠ x → w ≠ y → w ≠ x' → w ≠ z → Off ν (add (add B r x) r x') w := by
    intro x y z x' h1 h2 w hw n1 n2 n3 n4 r'
    simp only [mem_add, not_or, not_and, Equiv.symm_apply_eq]
    refine ⟨⟨⟨(hw r').1, fun _ => n1⟩, fun _ => n3⟩, ⟨(hw r').2, ?_⟩, ?_⟩
    · rintro rfl; rwa [h1]
    · rintro rfl; rwa [h2]
  have sub : ∀ x x' r', B r' ⊆ add (add B r x) r x' r' := fun x x' r' y hy =>
    mem_add.2 (Or.inl (mem_add.2 (Or.inl hy)))
  have m1 : ∀ x x', x ∈ add (add B r x) r x' r := fun x x' =>
    mem_add.2 (Or.inl (mem_add.2 (Or.inr ⟨rfl, rfl⟩)))
  have m2 : ∀ x x', x' ∈ add (add B r x) r x' r := fun x x' => mem_add.2 (Or.inr ⟨rfl, rfl⟩)
  rcases Strands.one_or_one (π := Equiv.addRight s) (joining_edgeEnds ns) (h.one ns) (ne ab)
    (ne ac) (ne bc) ⟨wh _ (by simp), wh _ (by simp)⟩ ⟨wh _ (by simp), wh _ (by simp)⟩
    ⟨wh _ (by simp), wh _ (by simp)⟩ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Equiv.coe_addRight]
      have n : ∀ {x y : A}, cls s x ≠ cls s y → x + s ≠ y := fun h e => h (by rw [← e, cs])
      exact ⟨⟨ne0 a, n ab, n ac⟩, ⟨n ab.symm, ne0 b, n bc⟩, n ac.symm, n bc.symm, ne0 c⟩)
    with h1 | h1
  · refine Or.inl (back (sub _ _) (fun y hy n => ?_) (fun β hβ => ?_) h1)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n
      exact new hb (z := c + s) (by rw [comm, hc]) y hy n.1 n.2.1 n.2.2.1 n.2.2.2
    · have h2 := hβ r _ (m1 a (b + s))
      have h3 := hβ r _ (m2 a (b + s))
      rw [hb] at h2; rw [comm, hc] at h3
      exact ⟨h2, h3⟩
  · refine Or.inr (back (sub _ _) (fun y hy n => ?_) (fun β hβ => ?_) h1)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n
      exact new hc (z := b + s) (by rw [comm, hb]) y hy n.2.1 n.1 n.2.2.2 n.2.2.1
    · have h2 := hβ r _ (m1 b (a + s))
      have h3 := hβ r _ (m2 b (a + s))
      rw [hc] at h2; rw [comm, hb] at h3
      exact ⟨⟨h2.1.symm, h2.2.symm⟩, h3.1.symm, h3.2.symm⟩

end edges

/-! ### Stacks -/

section stack

variable [DecidableEq A]

/-- The place at the height `i` of a stack, in the class of `a` and in that of `b` in turn. -/
def level (s a b : A) (ε i : ℕ) : A := (if Even (i + ε) then a else b) + i • s

/-- The places at `k` heights in a row, in the class of `a` and in that of `b` in turn. -/
def stack (s a b : A) (k ε : ℕ) : Finset A := (Finset.range k).image (level s a b ε)

/-- The squares `S` of the bundle `r` with those of `B`. -/
def put (B : Fin 3 → Finset A) (r : Fin 3) (S : Finset A) : Fin 3 → Finset A :=
  Function.update B r (B r ∪ S)

omit [AddCommGroup A] in
theorem mem_put {r r' : Fin 3} {S : Finset A} {x : A} :
    x ∈ put B r S r' ↔ x ∈ B r' ∨ r' = r ∧ x ∈ S := by
  by_cases h : r' = r
  · subst h; simp [put]
  · simp [put, h]

theorem mem_stack {a b x : A} {k ε : ℕ} :
    x ∈ stack s a b k ε ↔ ∃ i < k, level s a b ε i = x := by simp [stack]

/-- Three places in a row on the bundle `r`, in three classes, and above each of them `k` places
that no square touches. -/
structure Window (s : A) (ν : Fin 3 → Equiv.Perm A) (B : Fin 3 → Finset A) (r : Fin 3) (a b c : A)
    (k : ℕ) : Prop where
  comm : ∀ x, ν r (x + s) = ν r x + s
  ab : ν r a = b
  bc : ν r b = c
  nab : cls s a ≠ cls s b
  nac : cls s a ≠ cls s c
  nbc : cls s b ≠ cls s c
  lt : k < addOrderOf s
  off : ∀ i < k, Off ν B (a + i • s) ∧ Off ν B (b + i • s) ∧ Off ν B (c + i • s)

variable {r : Fin 3} {a b c : A} {k : ℕ}

omit [DecidableEq A] in
theorem Window.next (W : Window s ν B r a b c k) (x : A) (i : ℕ) :
    ν r (x + i • s) = ν r x + i • s := by
  induction i with
  | zero => simp
  | succ i ih => rw [succ_nsmul, ← add_assoc, W.comm, ih, add_assoc]

omit [DecidableEq A] in
theorem Window.next_level (W : Window s ν B r a b c k) (ε i : ℕ) :
    ν r (level s a b ε i) = level s b c ε i := by
  simp only [level, W.next]
  split_ifs <;> simp only [W.ab, W.bc]

omit [DecidableEq A] in
theorem cls_height (x : A) (i : ℕ) : cls s (x + i • s) = cls s x := by simp

omit [DecidableEq A] in
/-- Two places above `x` are the same only if the heights are. -/
theorem height_inj {x : A} {i j : ℕ}
    (hi : i < addOrderOf s) (hj : j < addOrderOf s) (h : x + i • s = x + j • s) : i = j :=
  nsmul_injOn_Iio_addOrderOf (Set.mem_Iio.2 hi) (Set.mem_Iio.2 hj) (add_left_cancel h)

omit [DecidableEq A] in
/-- A square of the stack does not start where one ends. -/
theorem Window.level_ne (W : Window s ν B r a b c k) (ε : ℕ) {i j : ℕ} (hi : i < addOrderOf s)
    (hj : j < addOrderOf s) : level s a b ε i ≠ level s b c ε j := by
  intro h
  have h' := congrArg (cls s) h
  simp only [level, cls_height] at h'
  by_cases e1 : Even (i + ε) <;> by_cases e2 : Even (j + ε) <;>
    simp only [e1, e2, ite_true, ite_false] at h'
  · exact W.nab h'
  · exact W.nac h'
  · simp only [level, e1, e2, ite_true, ite_false] at h
    exact e1 (height_inj hi hj h ▸ e2)
  · exact W.nbc h'

omit [DecidableEq A] in
theorem Window.off_level (W : Window s ν B r a b c k) (ε : ℕ) {i : ℕ} (hi : i < k) :
    Off ν B (level s a b ε i) ∧ Off ν B (level s b c ε i) := by
  obtain ⟨h1, h2, h3⟩ := W.off i hi
  simp only [level]
  split_ifs
  exacts [⟨h1, h2⟩, ⟨h2, h3⟩]

/-- The squares of a stack share no edge with others. -/
theorem Window.noShared (W : Window s ν B r a b c k) (ns : NoShared ν B) (ε : ℕ) :
    NoShared ν (put B r (stack s a b k ε)) := by
  intro r₁ r₂ x hx y hy
  rcases mem_put.1 hx with h1 | ⟨e1, h1⟩ <;> rcases mem_put.1 hy with h2 | ⟨e2, h2⟩
  · exact ns _ _ _ h1 _ h2
  · subst e2
    obtain ⟨i, hi, rfl⟩ := mem_stack.1 h2
    obtain ⟨o1, o2⟩ := W.off_level ε hi
    rw [W.next_level]
    exact ⟨by rintro rfl; exact ((o1 _).1 h1).elim, by rintro rfl; exact (o2 _).1 h1,
      fun h => ((o2 r₁).2 (by rw [← h]; simpa using h1)).elim⟩
  · subst e1
    obtain ⟨i, hi, rfl⟩ := mem_stack.1 h1
    obtain ⟨o1, o2⟩ := W.off_level ε hi
    rw [W.next_level]
    exact ⟨by rintro rfl; exact ((o1 _).1 h2).elim,
      fun h => (o1 r₂).2 (by rw [h]; simpa using h2),
      fun h => ((o2 r₂).2 (by rw [h]; simpa using h2)).elim⟩
  · subst e1 e2
    obtain ⟨i, hi, rfl⟩ := mem_stack.1 h1
    obtain ⟨j, hj, rfl⟩ := mem_stack.1 h2
    rw [W.next_level]
    exact ⟨fun _ => rfl, W.level_ne ε (hi.trans W.lt) (hj.trans W.lt), fun _ => rfl⟩

omit [DecidableEq A] in
theorem Window.mono (W : Window s ν B r a b c k) {k' : ℕ} (h : k' ≤ k) :
    Window s ν B r a b c k' :=
  { W with lt := h.trans_lt W.lt, off := fun i hi => W.off i (hi.trans_le h) }

/-- Above a stack nothing is touched. -/
theorem Window.off_above (W : Window s ν B r a b c k) (ε : ℕ) {k' i : ℕ} (h : k' ≤ i) (hi : i < k) :
    Off ν (put B r (stack s a b k' ε)) (a + i • s) ∧
      Off ν (put B r (stack s a b k' ε)) (b + i • s) ∧
      Off ν (put B r (stack s a b k' ε)) (c + i • s) := by
  have key : ∀ x, x = a ∨ x = b ∨ x = c → Off ν B (x + i • s) →
      Off ν (put B r (stack s a b k' ε)) (x + i • s) := by
    intro x hx o r'
    have no : ∀ y z : A, (y = a ∨ y = b ∨ y = c) → (z = a ∨ z = b ∨ z = c) → ∀ j < k',
        y + j • s ≠ z + i • s := by
      intro y z hy hz j hj e
      have e' := congrArg (cls s) e
      simp only [cls_height] at e'
      have : y = z := by
        rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
          first
            | rfl
            | exact absurd e' W.nab
            | exact absurd e' W.nac
            | exact absurd e' W.nbc
            | exact absurd e'.symm W.nab
            | exact absurd e'.symm W.nac
            | exact absurd e'.symm W.nbc
      subst this
      have := height_inj ((hj.trans_le h).trans (hi.trans W.lt)) (hi.trans W.lt) e
      omega
    refine ⟨fun h' => ?_, fun h' => ?_⟩ <;> rcases mem_put.1 h' with h5 | ⟨e5, h5⟩
    · exact (o r').1 h5
    · obtain ⟨j, hj, e⟩ := mem_stack.1 h5
      refine no (if Even (j + ε) then a else b) x ?_ hx j hj e
      split_ifs <;> simp
    · exact (o r').2 h5
    · obtain ⟨j, hj, e⟩ := mem_stack.1 h5
      rw [e5, Equiv.eq_symm_apply, W.next_level] at e
      refine no (if Even (j + ε) then b else c) x ?_ hx j hj e
      split_ifs <;> simp
  obtain ⟨h1, h2, h3⟩ := W.off i hi
  exact ⟨key a (by simp) h1, key b (by simp) h2, key c (by simp) h3⟩

/-- **Two more squares on a stack** leave one tour. -/
theorem Window.grow (W : Window s ν B r a b c (k + 3)) (ns : NoShared ν B) {ε : ℕ}
    (s2 : s ≠ 0 ∧ s + s ≠ 0) (h : StepOne s ν (put B r (stack s a b (k + 1) ε))) :
    StepOne s ν (put B r (stack s a b (k + 3) ε)) := by
  have up : ∀ (x : A) (i : ℕ), x + (i + 1) • s = x + i • s + s := fun x i => by
    rw [succ_nsmul, add_assoc]
  have ns' := (W.mono (by omega : k + 1 ≤ k + 3)).noShared ns ε
  obtain ⟨a1, b1, c1⟩ := W.off_above ε (le_refl (k + 1)) (by omega)
  obtain ⟨a2, b2, c2⟩ := W.off_above (i := k + 2) ε (by omega : k + 1 ≤ k + 2) (by omega)
  have sub : ∀ r', put B r (stack s a b (k + 1) ε) r' ⊆ put B r (stack s a b (k + 3) ε) r' :=
    fun r' x hx => by
      rcases mem_put.1 hx with h | ⟨e, h⟩
      · exact mem_put.2 (Or.inl h)
      · obtain ⟨i, hi, e'⟩ := mem_stack.1 h
        exact mem_put.2 (Or.inr ⟨e, mem_stack.2 ⟨i, by omega, e'⟩⟩)
  have mem : ∀ {k' i}, i < k' → level s a b ε i ∈ put B r (stack s a b k' ε) r := fun h =>
    mem_put.2 (Or.inr ⟨rfl, mem_stack.2 ⟨_, h, rfl⟩⟩)
  have m0 := mem (Nat.lt_succ_self k)
  have m1 : level s a b ε (k + 1) ∈ put B r (stack s a b (k + 3) ε) r := mem (by omega)
  have m2 : level s a b ε (k + 2) ∈ put B r (stack s a b (k + 3) ε) r := mem (by omega)
  have n0 := W.next_level ε k
  have n1 := W.next_level ε (k + 1)
  have n2 := W.next_level ε (k + 2)
  have new : ∀ y, Off ν (put B r (stack s a b (k + 1) ε)) y → y ≠ level s a b ε (k + 1) →
      y ≠ level s a b ε (k + 2) → y ≠ level s b c ε (k + 1) → y ≠ level s b c ε (k + 2) →
      Off ν (put B r (stack s a b (k + 3) ε)) y := by
    intro y hy h1 h2 h3 h4 r'
    refine ⟨fun h' => ?_, fun h' => ?_⟩ <;> rcases mem_put.1 h' with h5 | ⟨rfl, h5⟩
    · exact (hy r').1 (mem_put.2 (Or.inl h5))
    · obtain ⟨i, hi, rfl⟩ := mem_stack.1 h5
      by_cases e : i < k + 1
      · exact (hy r').1 (mem e)
      · obtain rfl | rfl : i = k + 1 ∨ i = k + 2 := by omega
        exacts [h1 rfl, h2 rfl]
    · exact (hy r').2 (mem_put.2 (Or.inl h5))
    · obtain ⟨i, hi, e'⟩ := mem_stack.1 h5
      by_cases e : i < k + 1
      · exact (hy r').2 (e' ▸ mem e)
      · rw [Equiv.eq_symm_apply, W.next_level] at e'
        obtain rfl | rfl : i = k + 1 ∨ i = k + 2 := by omega
        exacts [h3 e'.symm, h4 e'.symm]
  have cs : ∀ y : A, cls s (y + s) = cls s y := fun y => by simp
  by_cases ev : Even (k + ε)
  · have e1 : ¬ Even (k + 1 + ε) := by rw [Nat.even_iff] at *; omega
    have e2 : Even (k + 2 + ε) := by rw [Nat.even_iff] at *; omega
    simp only [level, ev, e1, e2, ite_true, ite_false, up, show k + 2 = k + 1 + 1 from rfl] at *
    exact h.absorb (a := a + k • s) (b := b + k • s) (c := c + k • s + s) ns' s2
      (by simpa using W.nab) (by simpa using W.nac.symm) (by simpa using W.nbc.symm)
      ⟨r, Or.inl ⟨m0, n0⟩⟩ ⟨r, Or.inl ⟨m2, n2⟩⟩ ⟨r, Or.inl ⟨m1, n1⟩⟩ sub
      (fun y hy h1 h2 h3 h4 => new y hy h3 h1 h4 h2)
      (by rintro y (rfl | rfl | rfl | rfl | rfl) <;> assumption)
  · have e1 : Even (k + 1 + ε) := by rw [Nat.even_iff] at *; omega
    have e2 : ¬ Even (k + 2 + ε) := by rw [Nat.even_iff] at *; omega
    simp only [level, ev, e1, e2, ite_true, ite_false, up, show k + 2 = k + 1 + 1 from rfl] at *
    exact h.absorb (a := c + k • s) (b := b + k • s) (c := a + k • s + s) ns' s2
      (by simpa using W.nbc.symm) (by simpa using W.nac) (by simpa using W.nab)
      ⟨r, Or.inr ⟨m0, n0⟩⟩ ⟨r, Or.inr ⟨m2, n2⟩⟩ ⟨r, Or.inr ⟨m1, n1⟩⟩ sub
      (fun y hy h1 h2 h3 h4 => new y hy h4 h2 h3 h1)
      (by rintro y (rfl | rfl | rfl | rfl | rfl) <;> assumption)

/-- **A stack with an even number of squares**, in one of the two orders, leaves one tour. -/
theorem StepOne.exists_stack [Finite A] (h : StepOne s ν B) (ns : NoShared ν B) (ev : Even k)
    (W : Window s ν B r a b c k) : ∃ ε, StepOne s ν (put B r (stack s a b k ε)) := by
  obtain ⟨p, hp⟩ := ev
  rw [← two_mul] at hp
  subst hp
  rcases p with _ | p
  · refine ⟨0, ?_⟩
    have : put B r (stack s a b (2 * 0) 0) = B := by
      funext r'; ext x; simp [mem_put, stack]
    rwa [this]
  have lt := W.lt
  have s2 : s ≠ 0 ∧ s + s ≠ 0 := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, addOrderOf_zero] at lt; omega
    · have := Nat.le_of_dvd two_pos (addOrderOf_dvd_of_nsmul_eq_zero (x := s) (n := 2)
        (by rw [two_nsmul]; exact h))
      omega
  have base : ∃ ε, StepOne s ν (put B r (stack s a b (2 * 0 + 2) ε)) := by
    have o0 := W.off 0 (by omega)
    have o1 := W.off 1 (by omega)
    simp only [zero_smul, add_zero, one_smul] at o0 o1
    rcases h.one_or_one ns s2.1 W.nab W.nac W.nbc (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨o0.1, o0.2.1, o0.2.2, o1.1, o1.2.1, o1.2.2⟩) W.ab W.bc W.comm with h | h
    · refine ⟨0, ?_⟩
      convert h using 1
      funext r'; ext x
      simp [mem_put, mem_add, stack, level, Finset.range_add_one]
      tauto
    · refine ⟨1, ?_⟩
      convert h using 1
      funext r'; ext x
      simp [mem_put, mem_add, stack, level, Finset.range_add_one]
      tauto
  obtain ⟨ε, h0⟩ := base
  refine ⟨ε, ?_⟩
  have : ∀ i ≤ p, StepOne s ν (put B r (stack s a b (2 * i + 2) ε)) := by
    intro i
    induction i with
    | zero => exact fun _ => h0
    | succ i ih =>
      intro hi
      exact (W.mono (by omega : 2 * i + 1 + 3 ≤ 2 * (p + 1))).grow ns s2 (ih (by omega))
  exact this p le_rfl

end stack

end LiftedTours
