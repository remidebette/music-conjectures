module

public import Init

/-!
# First differences, switching endpoints and legal paths

Coordinates here are digit strings indexed from zero. Depth h means indices
strictly below h. An edge uses a *specified exact* first difference and a
nonzero witness for some primitive substitution. The analytic hypotheses
(e.g. uniform cancellation, restrictions of character sums, adjacent
exclusion) are separate inputs. No field or positivity is implicit here.
-/

@[expose] public section

namespace A11.Axes

/-- The three possible states once the two same-axis exclusions and
two-sided absence of edges have been established. -/
theorem classify {rowP colP rowQ colQ : Prop}
    (p : rowP → ¬ colP) (q : rowQ → ¬ colQ)
    (both : (¬rowP ∧ ¬rowQ) ↔ (¬colP ∧ ¬colQ)) :
    (¬rowP ∧ ¬rowQ ∧ ¬colP ∧ ¬colQ) ∨
    (colP ∧ rowQ ∧ ¬rowP ∧ ¬colQ) ∨
    (rowP ∧ colQ ∧ ¬colP ∧ ¬rowQ) := by
  by_cases hp : rowP
  · have hn := p hp
    have hq : colQ := Classical.byContradiction fun h =>
      (both.mpr ⟨hn, h⟩).1 hp
    exact .inr (.inr ⟨hp, hq, hn, fun h => q h hq⟩)
  by_cases hq : rowQ
  · have hn := q hq
    have hc : colP := Classical.byContradiction fun h =>
      (both.mpr ⟨h, hn⟩).2 hq
    exact .inr (.inl ⟨hc, hq, hp, hn⟩)
  exact .inl ⟨hp, hq, both.mp ⟨hp, hq⟩⟩

section FirstDifference

variable {X Y : Type}

structure Digits (X : Type) where
  p : X → Nat → Nat
  q : X → Nat → Nat

def Low (d : X → Nat → Nat) (h : Nat) (x z : X) : Prop :=
  ∀ i, i < h → d x i = d z i

def First (d : X → Nat → Nat) (k : Nat) (x z : X) : Prop :=
  Low d k x z ∧ d x k ≠ d z k

/-- Moving inside a prefix cannot change a strictly earlier first difference. -/
theorem First.earlier {d : X → Nat → Nat} {x z w : X} {k h : Nat}
    (f : First d k x z) (hw : Low d h x w) (hk : k < h) :
    First d k w z := by
  refine ⟨fun i hi => (hw i (Nat.lt_trans hi hk)).symm.trans (f.1 i hi), ?_⟩
  exact fun e => f.2 ((hw k hk).trans e)

/-- A boundary witness can be replaced even if the new endpoint lies in the
old witness's child. Then the old endpoint itself is an opposite child.
The q prefix is retained in both cases. -/
theorem rebase {D : Digits X} {x z w : X} {k h u : Nat}
    (f : First D.p k x z) (qz : Low D.q u x z)
    (hw : Low D.p h x w) (qw : Low D.q u x w) (hk : k ≤ h) :
    ∃ z', First D.p k w z' ∧ Low D.q u w z' := by
  have hz : Low D.q u w z :=
    fun i hi => (qw i hi).symm.trans (qz i hi)
  by_cases he : D.p x k = D.p w k
  · exact ⟨z, ⟨fun i hi => (hw i (Nat.lt_of_lt_of_le hi hk)).symm.trans (f.1 i hi),
      fun e => f.2 (he.trans e)⟩, hz⟩
  exact ⟨x, ⟨fun i hi => (hw i (Nat.lt_of_lt_of_le hi hk)).symm,
    fun e => he e.symm⟩, fun i hi => (qw i hi).symm⟩

/-- N k h u y expresses that the p character sum at first difference k
on the class of y of p,q depths h,u has a nonzero primitive version.
Taking all substitutions is necessary to drop the unit from the arguments. -/
abbrev Witness (Y : Type) := Nat → Nat → Nat → Y → Prop

/-- At row depth (h,u) and column depth (t,v), an external row shares
the q prefix and has an earlier p difference. Swap the two sides for columns. -/
def Edge (D : Digits X) (N : Witness Y)
    (x : X) (y : Y) (h u t v : Nat) : Prop :=
  ∃ z k, Low D.q u x z ∧ First D.p k x z ∧ k < h ∧ N k t v y

/-- Nonzero on a class implies nonzero on some actual p child. -/
def Splits (D : Digits Y) (N : Witness Y) : Prop :=
  ∀ {k t v y}, N k t v y →
    ∃ w, Low D.p t y w ∧ Low D.q v y w ∧ N k (t+1) v w

/-- Local obstruction to a diagonal skip. At A the row p witness cannot be
a sibling (this is where a *column* table constant along p is used). At D
the column p witness may be a sibling. Refining the row sum changes the column
endpoint. Rebase at that endpoint to obtain a forbidden vertical adjacent pair. -/
theorem noDiagonal {DX : Digits X} {DY : Digits Y}
    {row : Witness Y} {col : Witness X} {x : X} {y : Y} {h u t v : Nat}
    (split : Splits DY row)
    (adjacent : ∀ w,
      Edge DX row x w h u (t+1) (v+1) →
      ¬ Edge DY col w x (t+1) v h (u+1))
    (cancel : ¬ row h t (v+1) y)
    (atA : Edge DX row x y (h+1) u t (v+1))
    (atD : Edge DY col y x (t+1) v h (u+1)) : False := by
  obtain ⟨x', i, qx, fx, hi, ni⟩ := atA
  have hne : i ≠ h := fun e => cancel (e ▸ ni)
  have hearly : i < h := by omega
  obtain ⟨w, pw, qw, nw⟩ := split ni
  obtain ⟨z, k, qz, fz, hk, nk⟩ := atD
  obtain ⟨z', fz', qz'⟩ := rebase (D := DY) fz qz pw
    (fun j hj => qw j (Nat.lt_succ_of_lt hj)) (Nat.le_of_lt_succ hk)
  exact adjacent w ⟨x', i, qx, fx, hearly, nw⟩ ⟨z', k, qz', fz', hk, nk⟩

end FirstDifference


section Lines

/-- A single axis at fixed opposite depth. L/R denote column/row edges
on the varying axis. All hypotheses have bounded quantifiers. -/
structure Line (n : Nat) (L R : Nat → Prop) : Prop where
  disjoint : ∀ i, i ≤ n → L i → ¬ R i
  left : ∀ {i j}, i ≤ j → j ≤ n → L j → L i
  right : ∀ {i j}, i ≤ j → j ≤ n → R i → R j
  start : ¬ R 0
  finish : ¬ L n
  adjacent : ∀ i, i < n → L i → ¬ R (i+1)

private theorem leastAtMost (P : Nat → Prop) {n : Nat} (hn : P n) :
    ∃ i, i ≤ n ∧ P i ∧ ∀ j, j < i → ¬ P j := by
  suffices ∀ m, (∃ j, j ≤ m ∧ P j) →
      ∃ i, i ≤ m ∧ P i ∧ ∀ j, j < i → ¬ P j from this n ⟨n, Nat.le_refl _, hn⟩
  intro m
  induction m with
  | zero =>
    rintro ⟨j, hj, pj⟩
    exact ⟨j, hj, pj, fun i hi => False.elim (by omega)⟩
  | succ m ih =>
    intro hex
    by_cases h : ∃ j, j ≤ m ∧ P j
    · obtain ⟨i, hi, pi, hm⟩ := ih h
      exact ⟨i, Nat.le_succ_of_le hi, pi, hm⟩
    obtain ⟨j, hj, pj⟩ := hex
    exact ⟨j, hj, pj, fun i hi pi => h ⟨i, by omega, pi⟩⟩

/-- A nonempty legal interval [lo,hi], allowing either endpoint and n=0. -/
theorem Line.interval {n : Nat} {L R : Nat → Prop} (d : Line n L R) :
    ∃ lo hi, lo ≤ hi ∧ hi ≤ n ∧
      ∀ i, i ≤ n → (L i ↔ i < lo) ∧ (R i ↔ hi < i) := by
  obtain ⟨lo, hlo, nlo, below⟩ := leastAtMost (fun i => ¬ L i) d.finish
  have left : ∀ i, i ≤ n → (L i ↔ i < lo) := by
    intro i hi
    exact ⟨fun li => Nat.lt_of_not_ge fun h => nlo (d.left h hi li),
      fun h => Classical.byContradiction (below i h)⟩
  have nr : ¬ R lo := by
    cases lo with
    | zero => exact d.start
    | succ i => exact d.adjacent i hlo ((left i (by omega)).mpr (by omega))
  obtain ⟨k, hk, nk, above⟩ := leastAtMost (n := n) (fun k => ¬ R (n-k))
    (by simpa using d.start)
  have right : ∀ i, i ≤ n → (R i ↔ n-k < i) := by
    intro i hi
    constructor
    · intro ri
      exact Nat.lt_of_not_ge fun h => nk (d.right h (by omega) ri)
    · intro h
      have h' : ¬ ¬ R (n - (n-i)) := above (n-i) (by omega)
      rw [show n - (n-i) = i by omega] at h'
      exact Classical.byContradiction h'
  have hle : lo ≤ n-k := Nat.le_of_not_gt fun h => nr ((right lo hlo).mpr h)
  exact ⟨lo, n-k, hle, by omega, fun i hi => ⟨left i hi, right i hi⟩⟩

end Lines


section Grid

/-- A two-axis grid. On vertical lines the left and right labels swap:
a column q edge is a row p edge, and dually. No diagonal hypothesis yet. -/
structure Grid (b a : Nat) (L R : Nat → Nat → Prop) : Prop where
  horiz : ∀ u, u ≤ a → Line b (fun h => L h u) (fun h => R h u)
  vert : ∀ h, h ≤ b → Line a (R h) (L h)

def Legal (L R : Nat → Nat → Prop) (h u : Nat) : Prop :=
  ¬ L h u ∧ ¬ R h u

/-- The only possible obstruction has two legal diagonal corners. -/
theorem Grid.corners {b a : Nat} {L R : Nat → Nat → Prop}
    (g : Grid b a L R) {h u : Nat} (hb : h < b) (ua : u < a)
    (s : R (h+1) u) (t : L h (u+1)) :
    Legal L R h u ∧ Legal L R (h+1) (u+1) := by
  exact ⟨⟨fun z => (g.horiz u (by omega)).adjacent h hb z s,
           fun z => (g.vert h (by omega)).adjacent u ua z t⟩,
         ⟨(g.vert (h+1) hb).adjacent u ua s,
          (g.horiz (u+1) ua).adjacent h hb t⟩⟩

/-- The diagonal obstruction with no conditions on the other corners. -/
def NoSkip (b a : Nat) (L R : Nat → Nat → Prop) : Prop :=
  ∀ h u, h < b → u < a → R (h+1) u → ¬ L h (u+1)

/-- One can move in a positive coordinate direction from each legal point
except the final corner. -/
theorem Grid.next {b a : Nat} {L R : Nat → Nat → Prop}
    (g : Grid b a L R) (d : NoSkip b a L R)
    {h u : Nat} (hb : h ≤ b) (ua : u ≤ a)
    (ok : Legal L R h u) (lt : h+u < b+a) :
    (h < b ∧ Legal L R (h+1) u) ∨ (u < a ∧ Legal L R h (u+1)) := by
  have east : h < b → ¬ L (h+1) u :=
    fun hh he => ok.1 ((g.horiz u ua).left (Nat.le_succ h) hh he)
  have north : u < a → ¬ R h (u+1) :=
    fun hu he => ok.2 ((g.vert h hb).left (Nat.le_succ u) hu he)
  by_cases hh : h < b
  · by_cases er : R (h+1) u
    · have hu : u < a := by
        apply Nat.lt_of_le_of_ne ua
        intro e
        subst u
        exact (g.vert (h+1) hh).finish er
      exact .inr ⟨hu, d h u hh hu er, north hu⟩
    exact .inl ⟨hh, east hh, er⟩
  have hu : u < a := by omega
  have e : h = b := by omega
  subst h
  exact .inr ⟨hu, (g.horiz (u+1) hu).finish, north hu⟩

/-- The predecessor version, using the same skip obstruction. -/
theorem Grid.prev {b a : Nat} {L R : Nat → Nat → Prop}
    (g : Grid b a L R) (d : NoSkip b a L R)
    {h u : Nat} (hb : h ≤ b) (ua : u ≤ a)
    (ok : Legal L R h u) (lt : 0 < h+u) :
    (∃ k, h = k+1 ∧ Legal L R k u) ∨ (∃ v, u = v+1 ∧ Legal L R h v) := by
  have west : ∀ k, h = k+1 → ¬ R k u := fun k e r =>
    ok.2 ((g.horiz u ua).right (by omega : k ≤ h) hb r)
  have south : ∀ v, u = v+1 → ¬ L h v := fun v e l =>
    ok.1 ((g.vert h hb).right (by omega : v ≤ u) ua l)
  cases h with
  | zero =>
    cases u with
    | zero => omega
    | succ v => exact .inr ⟨v, rfl, south v rfl, (g.horiz v (by omega)).start⟩
  | succ k =>
    by_cases wl : L k u
    · cases u with
      | zero => exact False.elim ((g.vert k (by omega)).start wl)
      | succ v =>
        exact .inr ⟨v, rfl, south v rfl, fun r => d k v hb ua r wl⟩
    exact .inl ⟨k, rfl, wl, west k rfl⟩

/-- A path records each visited lattice vertex as legal. -/
inductive Path (ok : Nat → Nat → Prop) : Nat → Nat → Nat → Nat → Prop where
  | same {h u} : ok h u → Path ok h u h u
  | east {h u k v} : ok h u → Path ok (h+1) u k v → Path ok h u k v
  | north {h u k v} : ok h u → Path ok h (u+1) k v → Path ok h u k v

theorem Path.append {ok : Nat → Nat → Prop} {h u i j k v : Nat}
    (p : Path ok h u i j) (q : Path ok i j k v) : Path ok h u k v := by
  induction p with
  | same => exact q
  | east e _ ih => exact .east e (ih q)
  | north e _ ih => exact .north e (ih q)

/-- The forward half of a path through an arbitrary given legal vertex. -/
theorem Grid.toEnd {b a : Nat} {L R : Nat → Nat → Prop}
    (g : Grid b a L R) (d : NoSkip b a L R)
    {h u : Nat} (hb : h ≤ b) (ua : u ≤ a) (ok : Legal L R h u) :
    Path (Legal L R) h u b a := by
  suffices ∀ n h u, h ≤ b → u ≤ a → Legal L R h u → b+a ≤ h+u+n →
      Path (Legal L R) h u b a from this (b+a) h u hb ua ok (by omega)
  intro n
  induction n with
  | zero =>
    intro i j ib ja e t
    have e1 : i = b := by omega
    have e2 : j = a := by omega
    subst i j
    exact .same e
  | succ n ih =>
    intro i j ib ja e t
    by_cases z : i+j < b+a
    · rcases g.next d ib ja e z with ⟨hi, east⟩ | ⟨hj, north⟩
      · exact .east e (ih (i+1) j hi ja east (by omega))
      · exact .north e (ih i (j+1) ib hj north (by omega))
    have e1 : i = b := by omega
    have e2 : j = a := by omega
    subst i j
    exact .same e

/-- The backward half of a path through an arbitrary given legal vertex. -/
theorem Grid.fromStart {b a : Nat} {L R : Nat → Nat → Prop}
    (g : Grid b a L R) (d : NoSkip b a L R)
    {h u : Nat} (hb : h ≤ b) (ua : u ≤ a) (ok : Legal L R h u) :
    Path (Legal L R) 0 0 h u := by
  suffices ∀ n h u, h ≤ b → u ≤ a → Legal L R h u → h+u ≤ n →
      Path (Legal L R) 0 0 h u from this (h+u) h u hb ua ok (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro i j _ _ e t
    have e1 : i = 0 := by omega
    have e2 : j = 0 := by omega
    subst i j
    exact .same e
  | succ n ih =>
    intro i j ib ja e t
    by_cases z : 0 < i+j
    · rcases g.prev d ib ja e z with ⟨k, rfl, west⟩ | ⟨v, rfl, south⟩
      · exact (ih k j (by omega) ja west (by omega)).append (.east west (.same e))
      · exact (ih i v ib (by omega) south (by omega)).append (.north south (.same e))
    have e1 : i = 0 := by omega
    have e2 : j = 0 := by omega
    subst i j
    exact .same e

theorem Grid.path {b a : Nat} {L R : Nat → Nat → Prop}
    (g : Grid b a L R) (d : NoSkip b a L R) :
    Path (Legal L R) 0 0 b a :=
  g.toEnd d (Nat.zero_le _) (Nat.zero_le _)
    ⟨(g.vert 0 (Nat.zero_le _)).start, (g.horiz 0 (Nat.zero_le _)).start⟩

end Grid

end A11.Axes
