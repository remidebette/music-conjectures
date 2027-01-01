module

public import Cui.A11.Axes
public import Cui.A11.Envelope

/-!
# Legal lattice paths and their horizontal digit schedules

Each legal step may be prescribed, even when the rest of the path varies.
A local cost law turns the resulting schedule into an Envelope.Path.
-/

@[expose] public section

namespace A11.Axes

variable {ok : Nat → Nat → Prop} {i u k v b a : Nat}

theorem Path.bounds (p : Path ok i u k v) : i ≤ k ∧ u ≤ v := by
  induction p with
  | same => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | east _ _ ih => omega
  | north _ _ ih => omega

theorem Path.last (p : Path ok i u k v) : ok k v := by
  induction p with
  | same e => exact e
  | east _ _ ih | north _ _ ih => exact ih

/-- Height at index i is the starting height. Height at j+1 records
the level at which the horizontal move from j to j+1 occurs,
with b+1 reserved for the final height. -/
private structure Trace (ok : Nat → Nat → Prop) (i u b a : Nat) (h : Nat → Nat) : Prop where
  bound : i ≤ b
  start : h i = u
  finish : h (b+1) = a
  up : ∀ j, i ≤ j → j ≤ b → h j ≤ h (j+1)
  legal : ∀ j, i ≤ j → j ≤ b → ∀ w, h j ≤ w → w ≤ h (j+1) → ok j w

private def put (i u : Nat) (h : Nat → Nat) (j : Nat) := if j = i then u else h j

private theorem Trace.prepend {h : Nat → Nat}
    (s : Trace ok k v b a h) (e : ok i u)
    (step : (k = i+1 ∧ v = u) ∨ (k = i ∧ v = u+1)) :
    Trace ok i u b a (put i u h) := by
  have kb := s.bound
  have hs := s.start
  have top : u ≤ h (i+1) := by
    rcases step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · have := s.up k (Nat.le_refl _) kb
      omega
  refine ⟨by omega, by simp [put], ?_, ?_, ?_⟩
  · simpa [put, show b+1 ≠ i by omega] using s.finish
  · intro j ij jb
    by_cases z : j = i
    · subst j
      simpa [put] using top
    simpa [put, z, show j+1 ≠ i by omega] using s.up j (by omega) jb
  · intro j ij jb w lo hi
    simp only [put, ite_eq_right (show j+1 ≠ i by omega)] at hi
    by_cases z : j = i
    · subst j
      simp [put] at lo
      by_cases wu : w = u
      · exact wu.symm ▸ e
      rcases step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · exact s.legal k (Nat.le_refl _) jb w (by omega) hi
    simp only [put, ite_eq_right z] at lo
    exact s.legal j (by omega) jb w lo hi

private theorem Trace.extend {h : Nat → Nat} (s : Trace ok k v b a h)
    (p : Path ok i u k v) :
    ∃ t, Trace ok i u b a t ∧ ∀ j, k < j → t j = h j := by
  induction p with
  | same => exact ⟨h, s, fun _ _ => rfl⟩
  | @east i u k v e tail ih =>
    obtain ⟨t, tr, same⟩ := ih s
    have := tail.bounds.1
    refine ⟨put i u t, tr.prepend e (.inl ⟨rfl, rfl⟩), ?_⟩
    intro j hj
    simpa [put, show j ≠ i by omega] using same j hj
  | @north i u k v e tail ih =>
    obtain ⟨t, tr, same⟩ := ih s
    have := tail.bounds.1
    refine ⟨put i u t, tr.prepend e (.inr ⟨rfl, rfl⟩), ?_⟩
    intro j hj
    simpa [put, show j ≠ i by omega] using same j hj

private theorem traceExists (p : Path ok i u b a) : ∃ h, Trace ok i u b a h := by
  have base : Trace ok b a b a (fun _ => a) := by
    refine ⟨Nat.le_refl _, rfl, rfl, fun _ _ _ => Nat.le_refl _, ?_⟩
    intro j bj jb w aw wa
    have : j = b := Nat.le_antisymm jb bj
    have : w = a := Nat.le_antisymm wa aw
    subst j w
    exact p.last
  obtain ⟨t, tr, _⟩ := base.extend p
  exact ⟨t, tr⟩

variable {c f : Nat → Nat → Nat}

/-- Cost on an individual vertical or horizontal unit step. -/
structure StepLaw (b a : Nat) (ok : Nat → Nat → Prop) (c f : Nat → Nat → Nat) : Prop where
  vertical : ∀ i j, i ≤ b → j < a → ok i j → ok i (j+1) → c i (j+1) = c i j
  east : ∀ i j, i < b → j ≤ a → ok i j → ok (i+1) j → c (i+1) j = c i j + f i j

def Follows (ok : Nat → Nat → Prop) (p : Envelope.Path b a c f) : Prop :=
  ∀ i, i ≤ b → ∀ j, p.h i ≤ j → j ≤ p.h (i+1) → ok i j

private theorem Trace.schedule {h : Nat → Nat} (s : Trace ok 0 0 b a h)
    (law : StepLaw b a ok c f) :
    ∃ p : Envelope.Path b a c f, p.h = h ∧ Follows ok p := by
  have up := fun i => s.up i (Nat.zero_le _)
  have legal := fun i => s.legal i (Nat.zero_le _)
  have bound : ∀ i, i ≤ b+1 → h i ≤ a := by
    suffices ∀ d i, i + d = b+1 → h i ≤ a from
      fun i ib => this (b+1-i) i (by omega)
    intro d
    induction d with
    | zero =>
      intro j e
      rw [show j = b+1 by omega, s.finish]
      exact Nat.le_refl _
    | succ d ih =>
      intro j e
      exact Nat.le_trans (up j (by omega)) (ih (j+1) (by omega))
  have vertical : ∀ i, i ≤ b → ∀ j, h i ≤ j → j ≤ h (i+1) → c i j = c i (h i) := by
    intro i ib j lo hi
    induction j with
    | zero => rw [show h i = 0 by omega]
    | succ j ih =>
      by_cases z : h i = j+1
      · rw [z]
      have ja := Nat.le_trans hi (bound (i+1) (by omega))
      rw [law.vertical i j ib ja (legal i ib j (by omega) (by omega))
        (legal i ib (j+1) lo hi), ih (by omega) (by omega)]
  have step : ∀ i, i < b → c (i+1) (h (i+1)) = c i (h i) + f i (h (i+1)) := by
    intro i ib
    have le : i ≤ b := by omega
    rw [law.east i (h (i+1)) ib (bound (i+1) (by omega))
      (legal i le _ (up i le) (Nat.le_refl _))
      (legal (i+1) ib _ (Nat.le_refl _) (up (i+1) ib)),
      vertical i le _ (up i le) (Nat.le_refl _)]
  exact ⟨⟨h, s.start, s.finish, up, vertical, step⟩, rfl, legal⟩

theorem Path.schedule (p : Path ok 0 0 b a) (law : StepLaw b a ok c f) :
    ∃ q : Envelope.Path b a c f, Follows ok q := by
  obtain ⟨h, tr⟩ := traceExists p
  obtain ⟨q, _, legal⟩ := tr.schedule law
  exact ⟨q, legal⟩

variable {L R : Nat → Nat → Prop}

theorem Grid.schedule (g : Grid b a L R) (d : NoSkip b a L R)
    (law : StepLaw b a (Legal L R) c f) :
    ∃ q : Envelope.Path b a c f, Follows (Legal L R) q :=
  (g.path d).schedule law

/-- The chosen legal horizontal step may be prescribed in advance. -/
theorem Grid.scheduleThrough (g : Grid b a L R) (d : NoSkip b a L R)
    (law : StepLaw b a (Legal L R) c f)
    (ib : i < b) (ua : u ≤ a)
    (e : Legal L R i u) (e' : Legal L R (i+1) u) :
    ∃ q : Envelope.Path b a c f, q.h (i+1) = u ∧ Follows (Legal L R) q := by
  obtain ⟨h, s⟩ := traceExists (g.toEnd d ib ua e')
  have t := s.prepend e (.inl ⟨rfl, rfl⟩)
  obtain ⟨z, tr, same⟩ := t.extend (g.fromStart d (by omega) ua e)
  obtain ⟨q, hq, legal⟩ := tr.schedule law
  refine ⟨q, ?_, legal⟩
  rw [hq, same (i+1) (by omega)]
  simpa [put] using s.start

/-- Even across two different grids (e.g. distinct column endpoints),
the mark at a given digit is fixed by the common cost and mark functions. -/
theorem sameLegalMark {L' R' : Nat → Nat → Prop}
    (g : Grid b a L R) (d : NoSkip b a L R) (law : StepLaw b a (Legal L R) c f)
    (g' : Grid b a L' R') (d' : NoSkip b a L' R') (law' : StepLaw b a (Legal L' R') c f)
    (anti : Envelope.Decreasing b a f) (ib : i < b) (ua : u ≤ a) (va : v ≤ a)
    (e : Legal L R i u) (e' : Legal L R (i+1) u)
    (z : Legal L' R' i v) (z' : Legal L' R' (i+1) v) :
    f i u = f i v := by
  obtain ⟨p, hp, _⟩ := g.scheduleThrough d law ib ua e e'
  obtain ⟨q, hq, _⟩ := g'.scheduleThrough d' law' ib va z z'
  rw [← hp, ← hq]
  exact Envelope.same_mark p q anti i ib

end A11.Axes
