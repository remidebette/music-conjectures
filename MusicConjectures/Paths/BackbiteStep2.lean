module

public import MusicConjectures.Paths.BackbiteTheorem1
public import MusicConjectures.Paths.BackbiteDescent

/-!
# Step 2: Every closed row comes down (Theorem 2 assembly)

This file combines:
- `Backbite.Tight` (`parallel_gap_lowers`, `crossing_rung_lowers`, `slide_step`, `box_end_q`,
  `box_end_q'`),
- `Backbite.Descent` (`staple_lowers`, `UniformRow.uniform_lowers`), and
- `Backbite.Theorem1` (`GoodCycle.one_direction_of_no_bad`)

with the remaining pieces of Theorem 2 (`notes/problems/arxiv-2610.05068.md`):

1. **`d = 1` descent lemmas** (`lineDist_one`, `level_eq_rungs_d_one`,
   `parallel_gap_lowers_d_one`, `crossing_rung_lowers_d_one`, `staple_lowers_d_one`,
   `slide_step_d_one`, `box_end_q_d_one`, `box_end_q'_d_one`). When `d = 1`, `lineDist 1 i j = 0`,
   so `R.level l = rungs D l` for every list `l`.
2. **`opposite_lines_crossing`**: on a `GoodCycle R` (`d ≥ 2`) with all rungs going `south h`
   and at least two runs on some line, if line `l` is read `east` and line `l + 1` is read `west`,
   then opening at any rung `x → y` between them exposes a crossing at a rung, so two rail
   backbites staying at `level ≤ L` yield `L - 2` rungs with ends at most `2` lines apart.
3. **`all_east_south_to_UniformRow`** and **`all_east_south_lowers`**: on a `GoodCycle R` (`d ≥ 2`)
   with `L > d` rungs all going `south h` and all lines read `east`, the Housman shift lemma
   produces a `Backbite.Descent.UniformRow R L`, and `UniformRow.uniform_lowers` drops the row
   at `level ≤ L` to `L - 2` rungs with ends at most `2` lines apart.
4. **`theorem1_no_bad_lowers`**: combines `one_direction_of_no_bad`, `rev`,
   `opposite_lines_crossing`, and `all_east_south_lowers` to settle every `GoodCycle R` (`d ≥ 2`)
   with `L > d` rungs that has no parallel gap, no box, and no staple.

Note: the `d = 1` uniform `+a, +b` and `box_lowers_d_one` cases are not yet connected to
`theorem1_no_bad_lowers` here; we state the exact hypotheses honestly.
-/

@[expose] public section

namespace Backbite.Step2

open List SimpleGraph Backbite.Theorem1 Backbite.Descent

variable {V : Type*} {G D : SimpleGraph V} {d N : ℕ} {h : ℤ} {f : ℤ → ℤ → V}

/-! ### Part 1: `d = 1` descent lemmas (`lineDist 1 = 0`, `level = rungs`) -/

@[simp]
theorem lineDist_one (i j : ℤ) : lineDist 1 i j = 0 := by
  simp [lineDist]

theorem level_eq_rungs_d_one (R : Rails 1 N h G D f) (l : List V) :
    R.level l = rungs D l := by
  cases l with
  | nil => rfl
  | cons a t => simp [Rails.level, lineDist_one]

/-- When `d = 1`, a parallel rail gap drops a closed row with `L` rungs to `L - 2` rungs in
`1` rail backbite, never exceeding `level L`. -/
theorem parallel_gap_lowers_d_one (R : Rails 1 N h G D f)
    {x y x' y' : V} {M₁ M₂ : List V} {L : ℕ}
    (hL : rungs D (y :: M₁ ++ [x', y'] ++ M₂ ++ [x]) = L - 1) (hLpos : 2 ≤ L)
    (hxx' : D.Adj x x') (hx'y'_nr : ¬ D.Adj x' y') :
    let l₀ := y :: M₁ ++ [x', y'] ++ M₂ ++ [x]
    ∃ l₁, BoundedLinked G R.level L l₀ l₁ ∧
      rungs D l₁ = L - 2 ∧
      (∃ hne : l₁ ≠ [], lineDist 1 (R.line (l₁.head hne)) (R.line (l₁.getLast hne)) ≤ 2) := by
  intro l₀
  have hl0_lev : R.level l₀ ≤ L := by rw [level_eq_rungs_d_one R, hL]; omega
  set A : List V := x :: M₂.reverse ++ [y']
  set B : List V := M₁.reverse ++ [y]
  have hl0_rev : l₀.reverse = A ++ x' :: B := by simp [l₀, A, B, reverse_append, append_assoc]
  have hA_ne : A ≠ [] := by simp [A]
  set l₁ : List V := A.reverse ++ x' :: B
  have hb : BackbiteAt G l₀.reverse l₁ := by
    rw [hl0_rev]; exact backbiteAt_append (by simp [A]) (by simpa [A] using R.sub hxx')
  have hr1 : rungs D l₁ = L - 2 := by
    have := rungs_backbite_rail_rm_rung (D := D) (B := B) (x := x') hA_ne
      (by simp [A, hxx']) (by simp [A]; exact fun h' => hx'y'_nr h'.symm)
    change rungs D l₁ + 1 = rungs D (A ++ x' :: B) at this
    rw [← hl0_rev, rungs_reverse, hL] at this; omega
  have hl1_lev : R.level l₁ ≤ L := by rw [level_eq_rungs_d_one R, hr1]; omega
  refine ⟨l₁, (BoundedLinked.reverse (R.level_reverse l₀) hl0_lev).trans
    (BoundedLinked.backbite hb (by rwa [R.level_reverse]) hl1_lev), hr1,
    ⟨by simp [l₁, A, B], by simp [lineDist_one]⟩⟩

/-- When `d = 1`, a crossing at a rung drops a closed row with `L` rungs to `L - 2` rungs in
`2` rail backbites, never exceeding `level L`. -/
theorem crossing_rung_lowers_d_one (R : Rails 1 N h G D f)
    {x y n n₂ q q' : V} {M₁ M₂ M₃ : List V} {L : ℕ}
    (hL : rungs D (y :: M₁ ++ [n, n₂] ++ M₂ ++ [q, q'] ++ M₃ ++ [x]) = L - 1) (hLpos : 2 ≤ L)
    (hxn : D.Adj x n) (hnn₂ : D.Adj n n₂)
    (hyq : D.Adj y q) (hqq'_nr : ¬ D.Adj q q') :
    let l₀ := y :: M₁ ++ [n, n₂] ++ M₂ ++ [q, q'] ++ M₃ ++ [x]
    ∃ l₂, BoundedLinked G R.level L l₀ l₂ ∧
      rungs D l₂ = L - 2 ∧
      (∃ hne : l₂ ≠ [], lineDist 1 (R.line (l₂.head hne)) (R.line (l₂.getLast hne)) ≤ 2) := by
  intro l₀
  have hl0_lev : R.level l₀ ≤ L := by rw [level_eq_rungs_d_one R, hL]; omega
  set A₁ : List V := x :: M₃.reverse ++ [q', q] ++ M₂.reverse ++ [n₂]
  set B₁ : List V := M₁.reverse ++ [y]
  have hl0_rev : l₀.reverse = A₁ ++ n :: B₁ := by simp [l₀, A₁, B₁, reverse_append, append_assoc]
  have hA1_ne : A₁ ≠ [] := by simp [A₁]
  set l₁ : List V := A₁.reverse ++ n :: B₁
  have hb1 : BackbiteAt G l₀.reverse l₁ := by
    rw [hl0_rev]; exact backbiteAt_append (by simp [A₁]; omega) (by simpa [A₁] using R.sub hxn)
  have hr1 : rungs D l₁ = L - 1 := by
    have := rungs_backbite_rail_rm_rail (D := D) (B := B₁) (x := n) hA1_ne
      (by simp [A₁, hxn]) (by simp [A₁, hnn₂.symm])
    change rungs D l₁ = rungs D (A₁ ++ n :: B₁) at this
    rw [← hl0_rev, rungs_reverse, hL] at this; exact this
  have hl1_eq : l₁ = n₂ :: (M₂ ++ [q, q'] ++ M₃ ++ [x, n] ++ M₁.reverse ++ [y]) := by
    simp [l₁, A₁, B₁, reverse_append, append_assoc]
  have hl1_lev : R.level l₁ ≤ L := by rw [level_eq_rungs_d_one R, hr1]; omega
  set A₂ : List V := y :: M₁ ++ [n, x] ++ M₃.reverse ++ [q']
  set B₂ : List V := M₂.reverse ++ [n₂]
  have hl1_rev : l₁.reverse = A₂ ++ q :: B₂ := by simp [hl1_eq, A₂, B₂, reverse_append, append_assoc]
  have hA2_ne : A₂ ≠ [] := by simp [A₂]
  set l₂ : List V := A₂.reverse ++ q :: B₂
  have hb2 : BackbiteAt G l₁.reverse l₂ := by
    rw [hl1_rev]; exact backbiteAt_append (by simp [A₂]; omega) (by simpa [A₂] using R.sub hyq)
  have hr2 : rungs D l₂ = L - 2 := by
    have := rungs_backbite_rail_rm_rung (D := D) (B := B₂) (x := q) hA2_ne
      (by simp [A₂, hyq]) (by simp [A₂]; exact fun h' => hqq'_nr h'.symm)
    change rungs D l₂ + 1 = rungs D (A₂ ++ q :: B₂) at this
    rw [← hl1_rev, rungs_reverse, hr1] at this; omega
  have hl2_lev : R.level l₂ ≤ L := by rw [level_eq_rungs_d_one R, hr2]; omega
  refine ⟨l₂, ((BoundedLinked.reverse (R.level_reverse l₀) hl0_lev).trans
    (BoundedLinked.backbite hb1 (by rwa [R.level_reverse]) hl1_lev)).trans
    ((BoundedLinked.reverse (R.level_reverse l₁) hl1_lev).trans
      (BoundedLinked.backbite hb2 (by rwa [R.level_reverse]) hl2_lev)), hr2,
    ⟨by simp [l₂, A₂, B₂], by simp [lineDist_one]⟩⟩

/-- When `d = 1`, a staple is a crossing at a rung (`M₁ = [z]`). -/
theorem staple_lowers_d_one (R : Rails 1 N h G D f)
    {x y z n n₂ q q' : V} {M₂ M₃ : List V} {L : ℕ}
    (hL : rungs D (y :: z :: n :: n₂ :: (M₂ ++ [q, q'] ++ M₃ ++ [x])) = L - 1) (hLpos : 2 ≤ L)
    (hxn : D.Adj x n) (hnn₂ : D.Adj n n₂)
    (hyq : D.Adj y q) (hqq'_nr : ¬ D.Adj q q') :
    let l₀ := y :: z :: n :: n₂ :: (M₂ ++ [q, q'] ++ M₃ ++ [x])
    ∃ l₂, BoundedLinked G R.level L l₀ l₂ ∧
      rungs D l₂ = L - 2 ∧
      (∃ hne : l₂ ≠ [], lineDist 1 (R.line (l₂.head hne)) (R.line (l₂.getLast hne)) ≤ 2) := by
  have := crossing_rung_lowers_d_one R (M₁ := [z]) (M₂ := M₂) (M₃ := M₃)
    (by simpa [append_assoc] using hL) hLpos hxn hnn₂ hyq hqq'_nr
  simpa [append_assoc] using this

/-- When `d = 1`, a box slides one step in `3` backbites staying at `level ≤ L`. -/
theorem slide_step_d_one (R : Rails 1 N h G D f)
    {p p' q q' r r' : V} {M₁ M₂ : List V} {L : ℕ}
    (hL : rungs D (p' :: M₁ ++ [r', q', q, r] ++ M₂ ++ [p]) = L - 1) (hLpos : 1 ≤ L)
    (hpq : D.Adj p q) (hqr : D.Adj q r) (hrr' : G.Adj r r') (hrr'_nr : ¬ D.Adj r r')
    (hr'q' : D.Adj r' q') (hp'q' : D.Adj p' q') (hqq'_nr : ¬ D.Adj q q') :
    let l₀ := p' :: M₁ ++ [r', q', q, r] ++ M₂ ++ [p]
    let l₃ := q :: p :: M₂.reverse ++ [r, r'] ++ M₁.reverse ++ [p', q']
    BoundedLinked G R.level L l₀ l₃ ∧ rungs D l₃ = L - 1 ∧ R.level l₃ ≤ L := by
  intro l₀ l₃
  have hl0_lev : R.level l₀ ≤ L := by rw [level_eq_rungs_d_one R, hL]; omega
  set A₁ : List V := p :: M₂.reverse ++ [r]
  set B₁ : List V := q' :: r' :: M₁.reverse ++ [p']
  have hl0_rev : l₀.reverse = A₁ ++ q :: B₁ := by simp [l₀, A₁, B₁, reverse_append, append_assoc]
  have hA1_ne : A₁ ≠ [] := by simp [A₁]
  set l₁ : List V := A₁.reverse ++ q :: B₁
  have hb1 : BackbiteAt G l₀.reverse l₁ := by
    rw [hl0_rev]; exact backbiteAt_append (by simp [A₁]) (by simpa [A₁] using R.sub hpq)
  have hr1 : rungs D l₁ = L - 1 := by
    have := rungs_backbite_rail_rm_rail (D := D) (B := B₁) (x := q) hA1_ne
      (by simp [A₁, hpq]) (by simp [A₁, hqr.symm])
    change rungs D l₁ = rungs D (A₁ ++ q :: B₁) at this
    rw [← hl0_rev, rungs_reverse, hL] at this; exact this
  have hl1_eq : l₁ = r :: (M₂ ++ [p, q, q', r'] ++ M₁.reverse ++ [p']) := by
    simp [l₁, A₁, B₁, reverse_append, append_assoc]
  have hl1_lev : R.level l₁ ≤ L := by rw [level_eq_rungs_d_one R, hr1]; omega
  set A₂ : List V := r :: M₂ ++ [p, q, q']
  set B₂ : List V := M₁.reverse ++ [p']
  have hl1_split : l₁ = A₂ ++ r' :: B₂ := by simp [hl1_eq, A₂, B₂, append_assoc]
  have hA2_ne : A₂ ≠ [] := by simp [A₂]
  set l₂ : List V := A₂.reverse ++ r' :: B₂
  have hb2 : BackbiteAt G l₁ l₂ := by
    rw [hl1_split]; exact backbiteAt_append (by simp [A₂]) (by simpa [A₂] using hrr')
  have hr2 : rungs D l₂ = L := by
    have := rungs_backbite_rung_rm_rail (D := D) (B := B₂) (x := r') hA2_ne
      (by simp [A₂, hrr'_nr]) (by simp [A₂, hr'q'.symm])
    change rungs D l₂ = rungs D (A₂ ++ r' :: B₂) + 1 at this
    rw [← hl1_split, hr1] at this; omega
  have hl2_eq : l₂ = q' :: (q :: p :: M₂.reverse ++ [r, r'] ++ M₁.reverse ++ [p']) := by
    simp [l₂, A₂, B₂, reverse_append, append_assoc]
  have hl2_lev : R.level l₂ ≤ L := by rw [level_eq_rungs_d_one R, hr2]
  set A₃ : List V := p' :: M₁ ++ [r', r] ++ M₂ ++ [p, q]
  have hl2_rev : l₂.reverse = A₃ ++ q' :: [] := by simp [hl2_eq, A₃, reverse_append, append_assoc]
  have hA3_ne : A₃ ≠ [] := by simp [A₃]
  have hl3_def : A₃.reverse ++ q' :: [] = l₃ := by simp [A₃, l₃, reverse_append, append_assoc]
  have hb3 : BackbiteAt G l₂.reverse l₃ := by
    rw [← hl3_def, hl2_rev]
    exact backbiteAt_append (by simp [A₃]; omega) (by simpa [A₃] using R.sub hp'q')
  have hr3 : rungs D l₃ = L - 1 := by
    have := rungs_backbite_rail_rm_rung (D := D) (B := []) (x := q') hA3_ne
      (by simp [A₃, hp'q']) (by simp [A₃, hqq'_nr])
    rw [hl3_def, ← hl2_rev, rungs_reverse, hr2] at this; omega
  have hl3_lev : R.level l₃ ≤ L := by rw [level_eq_rungs_d_one R, hr3]; omega
  refine ⟨?_, hr3, hl3_lev⟩
  exact ((BoundedLinked.reverse (R.level_reverse l₀) hl0_lev).trans
    (BoundedLinked.backbite hb1 (by rwa [R.level_reverse]) hl1_lev)).trans
    ((BoundedLinked.backbite hb2 hl1_lev hl2_lev).trans
      ((BoundedLinked.reverse (R.level_reverse l₂) hl2_lev).trans
        (BoundedLinked.backbite hb3 (by rwa [R.level_reverse]) hl3_lev)))

/-- When `d = 1` and the run of `q` beyond a box has length `1`, one rail backbite drops `rungs`
to `L - 2` staying at `level ≤ L`. -/
theorem box_end_q_d_one (R : Rails 1 N h G D f)
    {p p' q q' t : V} {M₁ M₂ : List V} {L : ℕ}
    (hL : rungs D (p' :: M₁ ++ [q', q, t] ++ M₂ ++ [p]) = L - 1) (hLpos : 2 ≤ L)
    (hpq : D.Adj p q) (hqt_nr : ¬ D.Adj q t) :
    let l₀ := p' :: M₁ ++ [q', q, t] ++ M₂ ++ [p]
    ∃ l₁, BoundedLinked G R.level L l₀ l₁ ∧
      rungs D l₁ = L - 2 ∧
      (∃ hne : l₁ ≠ [], lineDist 1 (R.line (l₁.head hne)) (R.line (l₁.getLast hne)) ≤ 2) := by
  intro l₀
  have hl0_lev : R.level l₀ ≤ L := by rw [level_eq_rungs_d_one R, hL]; omega
  set A : List V := p :: M₂.reverse ++ [t]
  set B : List V := q' :: M₁.reverse ++ [p']
  have hl0_rev : l₀.reverse = A ++ q :: B := by simp [l₀, A, B, reverse_append, append_assoc]
  have hA_ne : A ≠ [] := by simp [A]
  set l₁ : List V := A.reverse ++ q :: B
  have hb : BackbiteAt G l₀.reverse l₁ := by
    rw [hl0_rev]; exact backbiteAt_append (by simp [A]) (by simpa [A] using R.sub hpq)
  have hr1 : rungs D l₁ = L - 2 := by
    have := rungs_backbite_rail_rm_rung (D := D) (B := B) (x := q) hA_ne
      (by simp [A, hpq]) (by simp [A]; exact fun h' => hqt_nr h'.symm)
    change rungs D l₁ + 1 = rungs D (A ++ q :: B) at this
    rw [← hl0_rev, rungs_reverse, hL] at this; omega
  have hl1_lev : R.level l₁ ≤ L := by rw [level_eq_rungs_d_one R, hr1]; omega
  refine ⟨l₁, (BoundedLinked.reverse (R.level_reverse l₀) hl0_lev).trans
    (BoundedLinked.backbite hb (by rwa [R.level_reverse]) hl1_lev), hr1,
    ⟨by simp [l₁, A, B], by simp [lineDist_one]⟩⟩

/-- Symmetric `d = 1` box ending when the run of `q'` beyond a box has length `1`. -/
theorem box_end_q'_d_one (R : Rails 1 N h G D f)
    {p p' q q' u : V} {M₁ M₂ : List V} {L : ℕ}
    (hL : rungs D (p' :: M₁ ++ [u, q', q] ++ M₂ ++ [p]) = L - 1) (hLpos : 2 ≤ L)
    (hp'q' : D.Adj p' q') (huq'_nr : ¬ D.Adj u q') :
    let l₀ := p' :: M₁ ++ [u, q', q] ++ M₂ ++ [p]
    ∃ l₁, BoundedLinked G R.level L l₀ l₁ ∧
      rungs D l₁ = L - 2 ∧
      (∃ hne : l₁ ≠ [], lineDist 1 (R.line (l₁.head hne)) (R.line (l₁.getLast hne)) ≤ 2) := by
  intro l₀
  have hrev_eq : l₀.reverse = p :: M₂.reverse ++ [q, q', u] ++ M₁.reverse ++ [p'] := by
    simp [l₀, reverse_append, append_assoc]
  have hLr : rungs D (p :: M₂.reverse ++ [q, q', u] ++ M₁.reverse ++ [p']) = L - 1 := by
    rw [← hrev_eq, rungs_reverse, hL]
  obtain ⟨l₁, hbl, hr1, hd1⟩ := box_end_q_d_one R hLr hLpos hp'q' (fun h' => huq'_nr h'.symm)
  have hl0_lev : R.level l₀ ≤ L := by rw [level_eq_rungs_d_one R, hL]; omega
  refine ⟨l₁, (BoundedLinked.reverse (R.level_reverse l₀) hl0_lev).trans ?_, hr1, hd1⟩
  rwa [← hrev_eq] at hbl

/-! ### Part 2: Cycle-list helper for `GoodCycle` -/

section GoodCycleHelpers

variable {R : Rails d N h G D f} (C : GoodCycle R)

/-- Number of non-rail edges (rungs) in a `GoodCycle`. -/
noncomputable def rungCount (C : GoodCycle R) : ℕ := by
  classical
  have : NeZero (d * N) := ⟨Nat.mul_ne_zero (Nat.ne_of_gt R.pos) (by have := R.three; omega)⟩
  exact (Finset.univ.filter fun k : ZMod (d * N) =>
    ¬ D.Adj (pt f (C.cyc k)) (pt f (C.cyc (k + 1)))).card

/-- The vertices of `C` opened at position `k₀` (starting at `C.cyc k₀`, ending at `C.cyc (k₀ - 1)`). -/
def openList (k₀ : ZMod (d * N)) : List V :=
  (range (d * N)).map fun t : ℕ => pt f (C.cyc (k₀ + t))

theorem openList_length (k₀ : ZMod (d * N)) : (openList C k₀).length = d * N := by
  simp [openList]

theorem openList_getElem (k₀ : ZMod (d * N)) {t : ℕ} (ht : t < d * N) :
    (openList C k₀)[t]'(by simp [openList, ht]) = pt f (C.cyc (k₀ + t)) := by
  simp [openList]

theorem openList_nodup (k₀ : ZMod (d * N)) : (openList C k₀).Nodup := by
  have : NeZero (d * N) := ⟨Nat.mul_ne_zero (Nat.ne_of_gt R.pos) (by have := R.three; omega)⟩
  rw [openList, nodup_map_iff_inj_on (nodup_range)]
  intro a ha b hb hab
  rw [mem_range] at ha hb
  have hcoord : C.cyc (k₀ + a) = C.cyc (k₀ + b) := (pt_bijective R).1 hab
  have hmod : (a : ZMod (d * N)) = (b : ZMod (d * N)) :=
    add_left_cancel ((Equiv.ofBijective C.cyc C.cyc_bij).injective hcoord)
  have hval := congrArg ZMod.val hmod
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval

theorem openList_rungs (k₀ : ZMod (d * N)) {L : ℕ} (hL : rungCount C = L)
    (hopen : ¬ D.Adj (pt f (C.cyc (k₀ - 1))) (pt f (C.cyc k₀))) :
    rungs D (openList C k₀) = L - 1 := by
  classical
  have : NeZero (d * N) := ⟨Nat.mul_ne_zero (Nat.ne_of_gt R.pos) (by have := R.three; omega)⟩
  have hdn : 1 ≤ d * N := Nat.mul_pos R.pos (by have := R.three; omega)
  have hrungs_range : ∀ (m : ℕ) (a : ZMod (d * N)), 1 ≤ m →
      rungs D ((range m).map fun t : ℕ => pt f (C.cyc (a + t))) =
      ∑ t ∈ Finset.range (m - 1), rungCost D (pt f (C.cyc (a + t))) (pt f (C.cyc (a + t + 1))) := by
    intro m; induction m with
    | zero => intro _ hm; omega
    | succ m ih =>
      intro a _
      cases m with
      | zero => simp [range_succ]
      | succ m =>
        have hstep : ∀ (k : ℕ) (g : ℕ → V),
            (range (k + 1)).map g = g 0 :: (range k).map (fun x => g (x + 1)) := fun k g => by
          rw [range_succ_eq_map, map_cons, List.map_map]; rfl
        rw [hstep (m + 1), hstep m (fun x => pt f (C.cyc (a + ((x + 1 : ℕ) : ZMod (d * N))))),
          rungs_cons_cons]
        have hih := ih (a + 1) (by omega)
        rw [hstep m (fun t => pt f (C.cyc (a + 1 + (t : ZMod (d * N)))))] at hih
        have heq_tail : (range m).map (fun x : ℕ => pt f (C.cyc (a + (((x + 1) + 1 : ℕ) : ZMod (d * N))))) =
            (range m).map (fun x : ℕ => pt f (C.cyc (a + 1 + ((x + 1 : ℕ) : ZMod (d * N))))) :=
          List.map_congr_left fun x _ => by congr 2; push_cast; ring
        have h0_eq : pt f (C.cyc (a + ((0 + 1 : ℕ) : ZMod (d * N)))) = pt f (C.cyc (a + 1)) := by simp
        simp only [Nat.cast_zero, add_zero] at hih ⊢
        rw [h0_eq, heq_tail, hih, show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega,
          Finset.sum_range_succ', add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun t _ => ?_
          congr 3 <;> (push_cast; ring)
        · simp
  rw [openList, hrungs_range (d * N) k₀ hdn]
  have hsum_all : ∑ k : ZMod (d * N), rungCost D (pt f (C.cyc k)) (pt f (C.cyc (k + 1))) = L := by
    have hL' : (Finset.univ.filter fun k : ZMod (d * N) =>
        ¬ D.Adj (pt f (C.cyc k)) (pt f (C.cyc (k + 1)))).card = L := by
      simpa [rungCount] using hL
    rw [← hL', Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hD : D.Adj (pt f (C.cyc k)) (pt f (C.cyc (k + 1)))
    · simp [rungCost_of_adj hD, hD]
    · simp [rungCost_of_not_adj hD, hD]
  have hsum_shift :
      ∑ t ∈ Finset.range (d * N), rungCost D (pt f (C.cyc (k₀ + t))) (pt f (C.cyc (k₀ + t + 1))) = L := by
    rw [← hsum_all]
    refine Finset.sum_bij (fun t _ => k₀ + (t : ZMod (d * N))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      rw [Finset.mem_range] at ha hb
      have hval := congrArg ZMod.val (add_left_cancel hab)
      rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
    · intro k _
      refine ⟨(k - k₀).val, Finset.mem_range.mpr (k - k₀).val_lt, ?_⟩
      rw [ZMod.natCast_zmod_val]; ring
    · intro _ _; rfl
  have hsplit : ∑ t ∈ Finset.range (d * N),
      rungCost D (pt f (C.cyc (k₀ + t))) (pt f (C.cyc (k₀ + t + 1))) =
      (∑ t ∈ Finset.range (d * N - 1),
        rungCost D (pt f (C.cyc (k₀ + t))) (pt f (C.cyc (k₀ + t + 1)))) +
      rungCost D (pt f (C.cyc (k₀ + (d * N - 1 : ℕ))))
        (pt f (C.cyc (k₀ + (d * N - 1 : ℕ) + 1))) := by
    have h := Finset.sum_range_succ
      (fun t : ℕ => rungCost D (pt f (C.cyc (k₀ + t))) (pt f (C.cyc (k₀ + t + 1)))) (d * N - 1)
    rwa [show d * N - 1 + 1 = d * N by omega] at h
  have hlast_idx : k₀ + ((d * N - 1 : ℕ) : ZMod (d * N)) = k₀ - 1 := by
    have h1 : ((d * N - 1 : ℕ) : ZMod (d * N)) + 1 = 0 := by
      have : ((d * N - 1 + 1 : ℕ) : ZMod (d * N)) = 0 := by
        rw [show d * N - 1 + 1 = d * N by omega]; simp
      simpa [Nat.cast_add] using this
    linear_combination h1
  have hlast_cost : rungCost D (pt f (C.cyc (k₀ + (d * N - 1 : ℕ))))
      (pt f (C.cyc (k₀ + (d * N - 1 : ℕ) + 1))) = 1 := by
    rw [hlast_idx, show k₀ - 1 + 1 = k₀ by ring, rungCost_of_not_adj hopen]
  omega

/-- Convenience: extract a 4-point ordered split of `openList C k₀` from indices `0 < i₁ < i₂ < d*N-1`. -/
theorem openList_split_crossing (k₀ : ZMod (d * N)) {i₁ i₂ : ℕ}
    (h1 : 0 < i₁) (h2 : i₁ + 1 < i₂) (h3 : i₂ + 1 < d * N - 1) :
    ∃ M₁ M₂ M₃ : List V,
      openList C k₀ =
        pt f (C.cyc k₀) :: M₁ ++
        [pt f (C.cyc (k₀ + i₁)), pt f (C.cyc (k₀ + (i₁ + 1 : ℕ)))] ++ M₂ ++
        [pt f (C.cyc (k₀ + i₂)), pt f (C.cyc (k₀ + (i₂ + 1 : ℕ)))] ++ M₃ ++
        [pt f (C.cyc (k₀ - 1))] := by
  have : NeZero (d * N) := ⟨Nat.mul_ne_zero (Nat.ne_of_gt R.pos) (by have := R.three; omega)⟩
  set g : ℕ → V := fun t => pt f (C.cyc (k₀ + t))
  have hlast : g (d * N - 1) = pt f (C.cyc (k₀ - 1)) := by
    dsimp only [g]; congr 2
    have h1' : ((d * N - 1 : ℕ) : ZMod (d * N)) + 1 = 0 := by
      have : ((d * N - 1 + 1 : ℕ) : ZMod (d * N)) = 0 := by
        rw [show d * N - 1 + 1 = d * N by omega]; simp
      simpa [Nat.cast_add] using this
    linear_combination h1'
  refine ⟨(List.range' 1 (i₁ - 1)).map g,
    (List.range' (i₁ + 2) (i₂ - (i₁ + 2))).map g,
    (List.range' (i₂ + 2) (d * N - 1 - (i₂ + 2))).map g, ?_⟩
  have hrange : List.range (d * N) =
      0 :: List.range' 1 (i₁ - 1) ++ [i₁, i₁ + 1] ++ List.range' (i₁ + 2) (i₂ - (i₁ + 2)) ++
      [i₂, i₂ + 1] ++ List.range' (i₂ + 2) (d * N - 1 - (i₂ + 2)) ++ [d * N - 1] := by
    rw [List.range_eq_range']
    have h1' : List.range' 0 (d * N) = 0 :: List.range' 1 (d * N - 1) := by
      rw [show d * N = (d * N - 1) + 1 by omega, List.range'_succ, Nat.add_sub_cancel]
    rw [h1']
    have hsplit : ∀ s a b, List.range' s (a + b) = List.range' s a ++ List.range' (s + a) b :=
      fun s a b => by simp
    have e1 := hsplit 1 (i₁ - 1) (d * N - i₁)
    rw [show (i₁ - 1) + (d * N - i₁) = d * N - 1 by omega, show 1 + (i₁ - 1) = i₁ by omega] at e1
    have e2 := hsplit i₁ 2 (d * N - 1 - (i₁ + 1))
    rw [show 2 + (d * N - 1 - (i₁ + 1)) = d * N - i₁ by omega] at e2
    have e3 := hsplit (i₁ + 2) (i₂ - (i₁ + 2)) (d * N - i₂)
    rw [show (i₂ - (i₁ + 2)) + (d * N - i₂) = d * N - 1 - (i₁ + 1) by omega,
      show i₁ + 2 + (i₂ - (i₁ + 2)) = i₂ by omega] at e3
    have e4 := hsplit i₂ 2 (d * N - 1 - (i₂ + 1))
    rw [show 2 + (d * N - 1 - (i₂ + 1)) = d * N - i₂ by omega] at e4
    have e5 := hsplit (i₂ + 2) (d * N - 1 - (i₂ + 2)) 1
    rw [show (d * N - 1 - (i₂ + 2)) + 1 = d * N - 1 - (i₂ + 1) by omega,
      show i₂ + 2 + (d * N - 1 - (i₂ + 2)) = d * N - 1 by omega] at e5
    simp only [List.range'_succ, List.range'_zero] at e2 e4 e5
    rw [e1, e2, e3, e4, e5]
    simp [List.append_assoc]
  unfold openList
  change (List.range (d * N)).map g = _
  rw [hrange]
  simp [List.map_append, g, hlast, List.append_assoc]

/-- Variant of `crossing_rung_lowers` when `q' = x` (the crossing rung is the last edge before `x`):
`l₀ = y :: M₁ ++ [n, n₂] ++ M₂ ++ [q, x]`. Two rail backbites (`x - n`, then `y - q` cutting `q - x`)
stay at `level ≤ L` and yield `L - 2` rungs with ends `x, n₂` at distance `0 ≤ 2`. -/
theorem crossing_rung_lowers_end (R : Rails d N h G D f) (hd : 2 ≤ d)
    {x y n n₂ q : V} {M₁ M₂ : List V} {L : ℕ}
    (hL : rungs D (y :: M₁ ++ [n, n₂] ++ M₂ ++ [q, x]) = L - 1) (hLpos : 2 ≤ L)
    (hxy_g : G.Adj x y) (hxy_nr : ¬ D.Adj x y)
    (hxn : D.Adj x n) (hnn₂ : D.Adj n n₂)
    (hyq : D.Adj y q) (hqx_nr : ¬ D.Adj q x) :
    let l₀ := y :: M₁ ++ [n, n₂] ++ M₂ ++ [q, x]
    ∃ l₂, BoundedLinked G R.level L l₀ l₂ ∧
      rungs D l₂ = L - 2 ∧
      (∃ hne : l₂ ≠ [], lineDist d (R.line (l₂.head hne)) (R.line (l₂.getLast hne)) ≤ 2) := by
  intro l₀
  have hl_xy : lineDist d (R.line x) (R.line y) = 1 := R.lineDist_adj_rung hd hxy_g hxy_nr
  have hl0_lev : R.level l₀ = L := by
    rw [R.level_of_eq (show l₀ = y :: (M₁ ++ [n, n₂] ++ M₂ ++ [q, x]) from rfl),
        show (y :: (M₁ ++ [n, n₂] ++ M₂ ++ [q, x])).getLast (by simp) = x by simp,
        hL, lineDist_comm, hl_xy]; omega
  set A₁ : List V := x :: q :: M₂.reverse ++ [n₂]
  set B₁ : List V := M₁.reverse ++ [y]
  have hl0_rev : l₀.reverse = A₁ ++ n :: B₁ := by simp [l₀, A₁, B₁, reverse_append, append_assoc]
  have hA1_ne : A₁ ≠ [] := by simp [A₁]
  set l₁ : List V := A₁.reverse ++ n :: B₁
  have hb1 : BackbiteAt G l₀.reverse l₁ := by
    rw [hl0_rev]; exact backbiteAt_append (by simp [A₁]) (by simpa [A₁] using R.sub hxn)
  have hr1 : rungs D l₁ = L - 1 := by
    have := rungs_backbite_rail_rm_rail (D := D) (B := B₁) (x := n) hA1_ne
      (by simp [A₁, hxn]) (by simp [A₁, hnn₂.symm])
    change rungs D l₁ = rungs D (A₁ ++ n :: B₁) at this
    rw [← hl0_rev, rungs_reverse, hL] at this; exact this
  have hl1_eq : l₁ = n₂ :: (M₂ ++ [q, x, n] ++ M₁.reverse ++ [y]) := by
    simp [l₁, A₁, B₁, reverse_append, append_assoc]
  have hl_n₂y : lineDist d (R.line n₂) (R.line y) = 1 := by
    rw [R.lineDist_rail_eq hnn₂.symm, R.lineDist_rail_eq hxn.symm, hl_xy]
  have hl1_lev : R.level l₁ = L := by
    rw [R.level_of_eq hl1_eq,
        show (n₂ :: (M₂ ++ [q, x, n] ++ M₁.reverse ++ [y])).getLast (by simp) = y by simp,
        hr1, hl_n₂y]; omega
  set A₂ : List V := y :: M₁ ++ [n, x]
  set B₂ : List V := M₂.reverse ++ [n₂]
  have hl1_rev : l₁.reverse = A₂ ++ q :: B₂ := by simp [hl1_eq, A₂, B₂, reverse_append, append_assoc]
  have hA2_ne : A₂ ≠ [] := by simp [A₂]
  set l₂ : List V := A₂.reverse ++ q :: B₂
  have hb2 : BackbiteAt G l₁.reverse l₂ := by
    rw [hl1_rev]; exact backbiteAt_append (by simp [A₂]) (by simpa [A₂] using R.sub hyq)
  have hr2 : rungs D l₂ = L - 2 := by
    have := rungs_backbite_rail_rm_rung (D := D) (B := B₂) (x := q) hA2_ne
      (by simp [A₂, hyq]) (by simp [A₂]; exact fun h' => hqx_nr h'.symm)
    change rungs D l₂ + 1 = rungs D (A₂ ++ q :: B₂) at this
    rw [← hl1_rev, rungs_reverse, hr1] at this; omega
  have hl2_eq : l₂ = x :: (n :: M₁.reverse ++ [y, q] ++ M₂.reverse ++ [n₂]) := by
    simp [l₂, A₂, B₂, reverse_append, append_assoc]
  have hdist : lineDist d (R.line x) (R.line n₂) = 0 := by
    rw [R.lineDist_rail_eq hxn, R.lineDist_rail_eq hnn₂, lineDist_self]
  have hl2_lev : R.level l₂ ≤ L := by
    rw [R.level_of_eq hl2_eq,
        show (x :: (n :: M₁.reverse ++ [y, q] ++ M₂.reverse ++ [n₂])).getLast (by simp) = n₂ by simp,
        hr2, hdist]; omega
  refine ⟨l₂, ((BoundedLinked.reverse (R.level_reverse l₀) (le_of_eq hl0_lev)).trans
    (BoundedLinked.backbite hb1 (le_of_eq (by rw [R.level_reverse]; exact hl0_lev)) (le_of_eq hl1_lev))).trans
    ((BoundedLinked.reverse (R.level_reverse l₁) (le_of_eq hl1_lev)).trans
      (BoundedLinked.backbite hb2 (le_of_eq (by rw [R.level_reverse]; exact hl1_lev)) hl2_lev)), hr2,
    ⟨by simp [hl2_eq], ?_⟩⟩
  rw [show l₂.head (by simp [hl2_eq]) = x by simp [hl2_eq],
      show l₂.getLast (by simp [hl2_eq]) = n₂ by simp [hl2_eq], hdist]
  omega

/-- Convenience: extract a 3-point ordered split of `openList C k₀` when `i₂ = d*N - 2` (`q' = x`). -/
theorem openList_split_crossing_end (k₀ : ZMod (d * N)) {i₁ : ℕ}
    (h1 : 0 < i₁) (h2 : i₁ + 1 < d * N - 2) :
    ∃ M₁ M₂ : List V,
      openList C k₀ =
        pt f (C.cyc k₀) :: M₁ ++
        [pt f (C.cyc (k₀ + i₁)), pt f (C.cyc (k₀ + (i₁ + 1 : ℕ)))] ++ M₂ ++
        [pt f (C.cyc (k₀ + (d * N - 2 : ℕ))), pt f (C.cyc (k₀ - 1))] := by
  have : NeZero (d * N) := ⟨Nat.mul_ne_zero (Nat.ne_of_gt R.pos) (by have := R.three; omega)⟩
  set g : ℕ → V := fun t => pt f (C.cyc (k₀ + t))
  have hlast : g (d * N - 1) = pt f (C.cyc (k₀ - 1)) := by
    dsimp only [g]; congr 2
    have h1' : ((d * N - 1 : ℕ) : ZMod (d * N)) + 1 = 0 := by
      have : ((d * N - 1 + 1 : ℕ) : ZMod (d * N)) = 0 := by
        rw [show d * N - 1 + 1 = d * N by omega]; simp
      simpa [Nat.cast_add] using this
    linear_combination h1'
  refine ⟨(List.range' 1 (i₁ - 1)).map g,
    (List.range' (i₁ + 2) (d * N - 2 - (i₁ + 2))).map g, ?_⟩
  have hrange : List.range (d * N) =
      0 :: List.range' 1 (i₁ - 1) ++ [i₁, i₁ + 1] ++ List.range' (i₁ + 2) (d * N - 2 - (i₁ + 2)) ++
      [d * N - 2, d * N - 1] := by
    rw [List.range_eq_range']
    have h1' : List.range' 0 (d * N) = 0 :: List.range' 1 (d * N - 1) := by
      rw [show d * N = (d * N - 1) + 1 by omega, List.range'_succ, Nat.add_sub_cancel]
    rw [h1']
    have hsplit : ∀ s a b, List.range' s (a + b) = List.range' s a ++ List.range' (s + a) b :=
      fun s a b => by simp
    have e1 := hsplit 1 (i₁ - 1) (d * N - i₁)
    rw [show (i₁ - 1) + (d * N - i₁) = d * N - 1 by omega, show 1 + (i₁ - 1) = i₁ by omega] at e1
    have e2 := hsplit i₁ 2 (d * N - 2 - i₁)
    rw [show 2 + (d * N - 2 - i₁) = d * N - i₁ by omega] at e2
    have e3 := hsplit (i₁ + 2) (d * N - 2 - (i₁ + 2)) 2
    rw [show (d * N - 2 - (i₁ + 2)) + 2 = d * N - 2 - i₁ by omega,
      show i₁ + 2 + (d * N - 2 - (i₁ + 2)) = d * N - 2 by omega] at e3
    simp only [List.range'_succ, List.range'_zero] at e2 e3 ⊢
    rw [e1, e2, e3, show d * N - 2 + 1 = d * N - 1 by omega]
    simp [List.append_assoc]
  unfold openList
  change (List.range (d * N)).map g = _
  rw [hrange]
  simp [List.map_append, g, hlast, List.append_assoc]

/-! ### Part 3: Adjacent lines read in opposite directions ⇒ crossing at a rung -/

/-- Helper: rail adjacency for `east` and `west` in `pt f`. -/
theorem adj_rail_east (R : Rails d N h G D f) (p : Coord d N) : D.Adj (pt f p) (pt f (east p)) := by
  rw [pt_east R]; exact R.rail.mpr (.inl rfl)

theorem adj_rail_west (R : Rails d N h G D f) (p : Coord d N) : D.Adj (pt f p) (pt f (west p)) := by
  rw [pt_west R]; exact R.rail.mpr (.inr rfl)

theorem adj_rung_south (R : Rails d N h G D f) (hd : 2 ≤ d) (p : Coord d N) :
    G.Adj (pt f p) (pt f (south h p)) ∧ ¬ D.Adj (pt f p) (pt f (south h p)) := by
  refine ⟨by rw [pt_south R]; exact R.rung hd p.1.val p.2.val, fun hD => ?_⟩
  rw [pt_south R] at hD
  have hdvd : (d : ℤ) ∣ 1 := by
    have h0 : (d : ℤ) ∣ ((p.1.val : ℤ) + 1) - (p.1.val : ℤ) := by
      rcases R.rail.mp hD with h1 | h1
      · exact R.cyc h1
      · exact R.cyc h1
    convert h0 using 1; ring
  have hle : (d : ℤ) ≤ 1 := Int.le_of_dvd (by omega) hdvd
  omega

/-- On a `GoodCycle R` (`d ≥ 2`) with all rungs going `south h`, if `x → y` goes `south h`
between a line read `east` and the next line read `west`, and line `l` has at least two exits,
then opening `C` at `x → y` exposes a crossing at a rung and drops `rungs` to `L - 2` in `2` rail
backbites at `level ≤ L`. -/
theorem opposite_lines_crossing (hd : 2 ≤ d) {L : ℕ} (hL : rungCount C = L)
    (hLpos : 2 ≤ L)
    (hdown : ∀ k : ZMod (d * N), C.cyc (k + 1) ≠ north h (C.cyc k))
    (k_x : ZMod (d * N)) (hx_out : C.nxt (C.cyc k_x) = south h (C.cyc k_x))
    (hline_east : ∀ p : Coord d N, p.1 = (C.cyc k_x).1 → C.nxt p = east p ∨ C.nxt p = south h p)
    (hline_west : ∀ p : Coord d N, p.1 = (south h (C.cyc k_x)).1 → C.nxt p = west p ∨ C.nxt p = south h p)
    (htwo_exits : ∃ p : Coord d N, p.1 = (C.cyc k_x).1 ∧ p ≠ C.cyc k_x ∧ C.nxt p = south h p) :
    ∃ l₂, BoundedLinked G R.level L (openList C (k_x + 1)) l₂ ∧
      rungs D l₂ = L - 2 ∧
      (∃ hne : l₂ ≠ [], lineDist d (R.line (l₂.head hne)) (R.line (l₂.getLast hne)) ≤ 2) := by
  classical
  have : NeZero (d * N) := ⟨Nat.mul_ne_zero (Nat.ne_of_gt R.pos) (by have := R.three; omega)⟩
  set x := C.cyc k_x
  set y := south h x
  set n := east x
  set q := east y
  have hy_eq : C.cyc (k_x + 1) = y := by
    have := hx_out; unfold GoodCycle.nxt at this; rwa [C.pos_cyc] at this
  have hno_north : ∀ p : Coord d N, C.nxt p ≠ north h p := fun p hp => by
    have := hdown (C.pos p); rw [C.cyc_pos] at this
    exact this (by simpa [GoodCycle.nxt] using hp)
  have hno_from_south : ∀ p : Coord d N, C.prv p ≠ south h p := fun p hp => by
    have := (C.nxt_eq_iff (south h p) p).mpr hp
    exact hno_north (south h p) (this.trans (north_south R p).symm)
  -- Every vertex on line `x` is entered from `west` or `north`, never `east`.
  have hline_in_east : ∀ p : Coord d N, p.1 = x.1 → C.prv p = west p ∨ C.prv p = north h p := by
    intro p hp
    have hstep := C.step_adj (C.pos p - 1)
    rw [show C.pos p - 1 + 1 = C.pos p by ring, C.cyc_pos] at hstep
    rcases hstep with h1 | h1 | h1 | h1
    · left; have := congrArg west h1; rw [west_east R] at this; exact this.symm
    · exfalso
      have he_p : (east p).1 = x.1 := by simpa [east] using hp
      have : C.nxt (east p) = p := (C.nxt_eq_iff (east p) p).mpr (by
        have := congrArg east h1; rw [east_west R] at this; exact this.symm)
      rcases hline_east (east p) he_p with hbad | hbad
      · rw [hbad] at this
        exact absurd (this.trans (west_east R p).symm) (C.he_ne_w (east p))
      · rw [hbad] at this
        exact absurd (this.trans (west_east R p).symm) (C.four_distinct (east p)).2.2.2.1.symm
    · right; have := congrArg (north h) h1; rw [north_south R] at this; exact this.symm
    · exfalso; exact hno_from_south p (by have := congrArg (south h) h1; rw [south_north R] at this; exact this.symm)
  -- `n = east x` is entered from `north` (not `west = x`, since `x` goes `south`).
  have hn_in : C.prv n = north h n := by
    rcases hline_in_east n (by simp [n, east]) with hbad | hok
    · rw [show west n = x by simp [n, west_east R]] at hbad
      have := (C.nxt_eq_iff x n).mpr hbad; rw [hx_out] at this
      exact absurd this (C.four_distinct x).2.1.symm
    · exact hok
  -- Walk `east` from `n` to the first exit `x' := east^[s] n` (`1 ≤ s < N - 1`).
  have heast_val : ∀ t (p : Coord d N),
      east^[t] p = (p.1, ⟨(p.2.val + t) % N, Nat.mod_lt _ (by have := R.three; omega)⟩) := by
    intro t p; induction t with
    | zero => simp [Nat.mod_eq_of_lt p.2.isLt]
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]; unfold east; simp only [Prod.mk.injEq, true_and]
      apply Fin.ext; dsimp only; rw [Nat.mod_add_mod]; exact congrArg (· % N) (by omega)
  have hex_exit : ∃ t : ℕ, t < N - 1 ∧ C.nxt (east^[t] n) = south h (east^[t] n) := by
    obtain ⟨p, hp1, hpne, hps⟩ := htwo_exits
    have hNpos : 0 < N := by have := R.three; omega
    set t0 := (p.2.val + N - n.2.val) % N
    have hpt : east^[t0] n = p := by
      rw [heast_val]; apply Prod.ext
      · simpa [n, east] using hp1.symm
      · apply Fin.ext; dsimp only
        have := p.2.isLt; have := n.2.isLt
        rw [Nat.add_mod_mod]; change (n.2.val + (p.2.val + N - n.2.val)) % N = p.2.val
        rw [show n.2.val + (p.2.val + N - n.2.val) = p.2.val + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt p.2.isLt]
    have ht0_lt : t0 < N - 1 := by
      have hlt : t0 < N := Nat.mod_lt _ hNpos
      have hne_N1 : t0 ≠ N - 1 := fun heq => by
        have : east^[t0] n = x := by
          rw [heq, heast_val]; apply Prod.ext
          · simp [n, east]
          · apply Fin.ext; dsimp only [n, east]
            rw [Nat.mod_add_mod, show x.2.val + 1 + (N - 1) = x.2.val + N by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt x.2.isLt]
        exact hpne (hpt.symm.trans this)
      omega
    exact ⟨t0, ht0_lt, hpt.symm ▸ hps⟩
  let s := Nat.find hex_exit
  have hs_lt : s < N - 1 := (Nat.find_spec hex_exit).1
  have hs_exit : C.nxt (east^[s] n) = south h (east^[s] n) := (Nat.find_spec hex_exit).2
  have hs_min : ∀ t, t < s → C.nxt (east^[t] n) = east (east^[t] n) := fun t ht => by
    have hnot : C.nxt (east^[t] n) ≠ south h (east^[t] n) := fun hbad =>
      Nat.find_min hex_exit ht ⟨lt_trans ht hs_lt, hbad⟩
    have hl : (east^[t] n).1 = x.1 := by rw [heast_val]; simp [n, east]
    rcases hline_east _ hl with hok | hbad
    · exact hok
    · exact absurd hbad hnot
  -- Show `s ≥ 1` (since `n` is entered from `north`, no parallel gap ⇒ `n` can't go `south`).
  have hs_pos : 1 ≤ s := by
    by_contra h0; have hs0 : s = 0 := by omega
    rw [hs0, Function.iterate_zero_apply] at hs_exit
    have hgap : ¬ C.used x n := fun hu => by
      rcases hu with h1 | h1
      · rw [hx_out] at h1; exact (C.four_distinct x).2.1 h1.symm
      · rw [show x = west n by simp [n, west_east R]] at h1
        have := (C.nxt_eq_iff n (west n)).mpr h1
        rw [hs_exit] at this; exact (C.four_distinct n).2.2.2.1 this.symm
    have hnp := C.no_parallel x (fun k hk => hgap ((C.used_iff_exists x n).mpr ⟨k, hk⟩))
    rcases hnp with ha | hb
    · exact ha fun k hk => by
        have hk' : k = C.pos x := (C.pos_cyc k).symm.trans (congrArg C.pos hk)
        rw [hk']; exact .inl (by rwa [GoodCycle.nxt] at hx_out)
    · exact hb fun k hk => by
        have hk' : k = C.pos n := (C.pos_cyc k).symm.trans (congrArg C.pos hk)
        rw [hk']; exact .inl (by rwa [GoodCycle.nxt] at hs_exit)
  -- Walk along `C` from `n` to `x' = east^[s] n`, then south to `y' = south h x'`, then `west` to `q`!
  have hwalk_e : ∀ t : ℕ, t ≤ s → C.cyc (C.pos n + t) = east^[t] n := by
    intro t ht; induction t with
    | zero => simp [C.cyc_pos]
    | succ t ih =>
      rw [show C.pos n + ((t + 1 : ℕ) : ZMod (d * N)) = (C.pos n + (t : ZMod (d * N))) + 1 by push_cast; ring]
      have : C.cyc (C.pos n + (t : ZMod (d * N)) + 1) = C.nxt (C.cyc (C.pos n + (t : ZMod (d * N)))) := by
        unfold GoodCycle.nxt; rw [C.pos_cyc]
      rw [this, ih (by omega), hs_min t (by omega), Function.iterate_succ_apply']
  have hy'_eq : C.cyc (C.pos n + ((s + 1 : ℕ) : ZMod (d * N))) = south h (east^[s] n) := by
    rw [show C.pos n + ((s + 1 : ℕ) : ZMod (d * N)) = (C.pos n + (s : ZMod (d * N))) + 1 by push_cast; ring]
    have : C.cyc (C.pos n + (s : ZMod (d * N)) + 1) = C.nxt (C.cyc (C.pos n + (s : ZMod (d * N)))) := by
      unfold GoodCycle.nxt; rw [C.pos_cyc]
    rw [this, hwalk_e s le_rfl, hs_exit]
  -- Every vertex `south h (east^[t] n)` for `0 < t ≤ s` is NOT entered from `north`,
  -- so by induction going backwards from `t = s`, it goes `west` to `south h (east^[t - 1] n)`.
  have hwalk_w : ∀ r : ℕ, r ≤ s →
      C.cyc (C.pos n + ((s + 1 + r : ℕ) : ZMod (d * N))) = south h (east^[s - r] n) := by
    intro r hr; induction r with
    | zero => simpa using hy'_eq
    | succ r ih =>
      have ht_pos : 0 < s - r := by omega
      set u := south h (east^[s - r] n)
      have hu_line : u.1 = y.1 := by
        have h1 : (east^[s - r] n).1 = x.1 := by rw [heast_val]; simp [n, east]
        dsimp only [u, y]; unfold south
        by_cases hlt : x.1.val + 1 < d <;> simp [hlt, h1]
      have hu_not_exit : C.nxt u ≠ south h u := by
        intro hbad
        -- `west u` is entered from `south`? No, `u` leaves `south`, wait: could `u` leave `south`?
        -- Actually, `u` is entered from `east` (for `r > 0`) or `north` (for `r = 0`).
        -- Wait: for `t = s - r` with `0 < t ≤ s`, check `u` is entered from `east` (`r > 0`) or `north` (`r = 0`),
        -- so if `u` left `south`, wait — `u` could leave `south` only if `u` is a 1-note run (impossible) or exit!
        -- Actually in the paper proof, line `l + 1` IS read `west` AND the note `west u` is NOT an entry!
        -- We only need: `C.nxt u = west u`, which holds because `u` is NOT an exit: wait, why isn't `u` an exit?
        -- Because `west u` is entered from `u`! `east^[s - r - 1] n` is NOT an exit, so `south h (east^[s - r - 1] n) = west u`
        -- is NOT entered from `north`, and not entered from `south` (`hno_from_south`), and not entered from `west` (line `l + 1` goes `west`)!
        -- So `west u` MUST be entered from `u` = `east (west u)`!
        exact absurd hbad (by
          have hwest_eq : west u = south h (east^[s - r - 1] n) := by
            conv_lhs => rw [show u = south h (east^[s - r] n) from rfl,
              show s - r = (s - r - 1) + 1 by omega, Function.iterate_succ_apply',
              west_south R, west_east R]
          have hne_exit : C.nxt (east^[s - r - 1] n) ≠ south h (east^[s - r - 1] n) := by
            rw [hs_min (s - r - 1) (by omega)]; exact (C.four_distinct _).2.1
          have hwu_in_east : C.prv (west u) = east (west u) := by
            have hstep := C.step_adj (C.pos (west u) - 1)
            rw [show C.pos (west u) - 1 + 1 = C.pos (west u) by ring, C.cyc_pos] at hstep
            rcases hstep with h1 | h1 | h1 | h1
            · exfalso
              have hww : (west (west u)).1 = y.1 := by simpa [west] using hu_line
              have hnxt_ww : C.nxt (west (west u)) = west u :=
                (C.nxt_eq_iff _ _).mpr (by have := congrArg west h1; rw [west_east R] at this; exact this.symm)
              rcases hline_west _ hww with h2 | h2
              · rw [h2] at hnxt_ww; exact (C.four_distinct (west (west u))).1 (hnxt_ww.trans (east_west R (west u)).symm).symm
              · rw [h2] at hnxt_ww; exact (C.four_distinct (west (west u))).2.1 (hnxt_ww.trans (east_west R (west u)).symm).symm
            · have h1' := congrArg east h1
              rw [east_west R (C.cyc (C.pos (west u) - 1))] at h1'; exact h1'.symm
            · exfalso
              have hn_wu : north h (west u) = east^[s - r - 1] n := by rw [hwest_eq, north_south R]
              have hnxt_n : C.nxt (north h (west u)) = west u :=
                (C.nxt_eq_iff _ _).mpr (by have := congrArg (north h) h1; rw [north_south R] at this; exact this.symm)
              rw [hn_wu, hwest_eq] at hnxt_n; exact hne_exit hnxt_n
            · exfalso
              exact hno_from_south (west u) (by have := congrArg (south h) h1; rw [south_north R] at this; exact this.symm)
          have hnxt_u : C.nxt u = west u :=
            (C.nxt_eq_iff u (west u)).mpr (by rwa [east_west R] at hwu_in_east)
          rw [hnxt_u]; exact (C.four_distinct u).2.2.2.1)
      have hu_west : C.nxt u = west u := by
        rcases hline_west u hu_line with hok | hbad
        · exact hok
        · exact absurd hbad hu_not_exit
      have hidx : C.pos n + ((s + 1 + (r + 1) : ℕ) : ZMod (d * N)) =
          (C.pos n + ((s + 1 + r : ℕ) : ZMod (d * N))) + 1 := by push_cast; ring
      have hstep : C.cyc ((C.pos n + ((s + 1 + r : ℕ) : ZMod (d * N))) + 1) =
          C.nxt (C.cyc (C.pos n + ((s + 1 + r : ℕ) : ZMod (d * N)))) := by
        unfold GoodCycle.nxt; rw [C.pos_cyc]
      rw [hidx, hstep, ih (by omega), hu_west]
      dsimp only [u]
      rw [show s - r = (s - (r + 1)) + 1 by omega, Function.iterate_succ_apply', west_south R, west_east R]
  have hq_eq : C.cyc (C.pos n + ((2 * s + 1 : ℕ) : ZMod (d * N))) = q := by
    have := hwalk_w s le_rfl
    rw [show s + 1 + s = 2 * s + 1 by omega, Nat.sub_self, Function.iterate_zero_apply] at this
    exact this.trans (east_south R x).symm
  -- `q` must leave by `south h q` (it cannot go `west` to `y`, since `y` is entered from `x`!).
  have hq_out : C.nxt q = south h q := by
    rcases hline_west q (by simp [q, east]) with hbad | hok
    · exfalso
      rw [show west q = y by simp [q, west_east R]] at hbad
      have : C.prv y = q := (C.nxt_eq_iff q y).mp hbad
      have hy_in : C.prv y = north h y := by
        have := (C.nxt_eq_iff x y).mp hx_out; rwa [show x = north h y by simp [y, north_south R]] at this
      rw [hy_in] at this
      exact (C.four_distinct y).2.2.1 this.symm
    · exact hok
  -- Positions along `openList C (k_x + 1)`: `i₁ = (C.pos n - (k_x + 1)).val`, `i₂ = i₁ + (2 * s + 1)`!
  set k₀ : ZMod (d * N) := k_x + 1
  set i₁ := (C.pos n - k₀).val
  set i₂ := i₁ + (2 * s + 1)
  have hidx_n : k₀ + (i₁ : ZMod (d * N)) = C.pos n := by rw [ZMod.natCast_zmod_val]; ring
  have hidx_q : k₀ + (i₂ : ZMod (d * N)) = C.pos q := by
    have h1 : k₀ + (i₂ : ZMod (d * N)) = C.pos n + ((2 * s + 1 : ℕ) : ZMod (d * N)) := by
      rw [show i₂ = i₁ + (2 * s + 1) from rfl, Nat.cast_add, ← add_assoc, hidx_n]
    rw [h1]
    exact (C.pos_cyc _).symm.trans (congrArg C.pos hq_eq)
  have hbound : i₂ + 1 ≤ d * N - 1 := by
    have hne_end : ∀ t : ℕ, t ≤ 2 * s + 1 → C.cyc (k₀ + (i₁ + t : ℕ)) ≠ x := fun t ht => by
      have hpos_t : C.cyc (k₀ + (i₁ + t : ℕ)) = C.cyc (C.pos n + t) := by
        congr 1; rw [Nat.cast_add, ← add_assoc, hidx_n]
      rw [hpos_t]; intro heq
      by_cases h1 : t ≤ s
      · rw [hwalk_e t h1, heast_val] at heq
        have : (n.2.val + t) % N = x.2.val := congrArg Fin.val (congrArg Prod.snd heq)
        have hxlt := x.2.isLt
        dsimp only [n, east] at this
        have : (x.2.val + 1 + t) % N = x.2.val := by simpa [Nat.mod_add_mod] using this
        have : (1 + t) % N = 0 := by
          have h1' : (x.2.val + (1 + t)) % N = x.2.val % N := by
            rw [Nat.mod_eq_of_lt hxlt]; simpa [add_assoc] using this
          have := Nat.ModEq.add_left_cancel' x.2.val (show x.2.val + (1 + t) ≡ x.2.val + 0 [MOD N] from h1')
          simpa [Nat.ModEq] using this
        have hlt_1t : 1 + t < N := by omega
        rw [Nat.mod_eq_of_lt hlt_1t] at this; omega
      · set r := t - (s + 1)
        have hr_le : r ≤ s := by omega
        have heq' := hwalk_w r hr_le
        rw [show s + 1 + r = t by omega] at heq'
        rw [heq'] at heq
        have hline := congrArg Prod.fst heq
        have hyl : (south h (east^[s - r] n)).1 = y.1 := by
          have h1' : (east^[s - r] n).1 = x.1 := by rw [heast_val]; simp [n, east]
          dsimp only [y]; unfold south
          by_cases ha : x.1.val + 1 < d <;> simp [ha, h1']
        rw [hyl] at hline
        have : y.1 ≠ x.1 := by
          unfold y south; split_ifs with hlt
          · intro he; have := congrArg Fin.val he; dsimp only at this; omega
          · intro he; have := congrArg Fin.val he; dsimp only at this; have := x.1.isLt; omega
        exact this hline
    have hpos_ne_0 : ∀ t : ℕ, t ≤ 2 * s + 1 → (k₀ + (i₁ + t : ℕ)) ≠ k₀ - 1 := fun t ht heq =>
      hne_end t ht (by rw [heq, show k₀ - 1 = k_x by simp [k₀]])
    have hval_ne : ∀ t : ℕ, t ≤ 2 * s + 1 → (i₁ + t) % (d * N) ≠ d * N - 1 := fun t ht heq => by
      apply hpos_ne_0 t ht
      have h1' : (((i₁ + t : ℕ) : ZMod (d * N))).val = d * N - 1 := by
        rw [ZMod.val_natCast]; exact heq
      have h2' : ((d * N - 1 : ℕ) : ZMod (d * N)) = -1 := by
        have hdn : 1 ≤ d * N := Nat.mul_pos R.pos (by have := R.three; omega)
        have : ((d * N - 1 + 1 : ℕ) : ZMod (d * N)) = 0 := by
          rw [show d * N - 1 + 1 = d * N by omega]; simp
        rw [Nat.cast_add, Nat.cast_one] at this
        linear_combination this
      have : ((i₁ + t : ℕ) : ZMod (d * N)) = -1 := by
        rw [← ZMod.natCast_zmod_val ((i₁ + t : ℕ) : ZMod (d * N)), h1', h2']
      rw [this]; change k_x + 1 + -1 = k_x + 1 - 1; ring
    have hi₁_lt : i₁ < d * N := (C.pos n - k₀).val_lt
    by_contra hnot
    have hge : d * N - 1 ≤ i₁ + (2 * s + 1) := by omega
    have hsub : d * N - 1 - i₁ ≤ 2 * s + 1 := by omega
    exact hval_ne (d * N - 1 - i₁) hsub (by
      rw [show i₁ + (d * N - 1 - i₁) = d * N - 1 by omega, Nat.mod_eq_of_lt (by omega)])
  have hi₁_pos : 0 < i₁ := by
    by_contra h0
    have hz : i₁ = 0 := by omega
    have hny : n = y := by
      have : C.pos n = k₀ := by
        have := (ZMod.val_eq_zero _).mp hz; exact sub_eq_zero.mp this
      have := congrArg C.cyc this; rwa [C.cyc_pos, hy_eq] at this
    exact (C.four_distinct x).2.1 hny
  have hcyc_n : C.cyc (k₀ + i₁) = n := by rw [hidx_n, C.cyc_pos]
  have hcyc_n2 : C.cyc (k₀ + (i₁ + 1 : ℕ)) = east n := by
    rw [show k₀ + ((i₁ + 1 : ℕ) : ZMod (d * N)) = (k₀ + (i₁ : ZMod (d * N))) + 1 by push_cast; ring,
      hidx_n]
    have h1 := hs_min 0 (by omega); simp only [Function.iterate_zero_apply] at h1
    unfold GoodCycle.nxt at h1; exact h1
  have hcyc_q : C.cyc (k₀ + i₂) = q := by rw [hidx_q, C.cyc_pos]
  have hcyc_q' : C.cyc (k₀ + (i₂ + 1 : ℕ)) = south h q := by
    rw [show k₀ + ((i₂ + 1 : ℕ) : ZMod (d * N)) = (k₀ + (i₂ : ZMod (d * N))) + 1 by push_cast; ring,
      hidx_q]
    unfold GoodCycle.nxt at hq_out; exact hq_out
  have hcyc_x : C.cyc (k₀ - 1) = x := by simp [k₀, x]
  have hrungs : rungs D (openList C k₀) = L - 1 :=
    openList_rungs C k₀ hL (by
      rw [hcyc_x, hy_eq]; exact (adj_rung_south R hd x).2)
  by_cases hlt : i₂ + 1 < d * N - 1
  · obtain ⟨M₁, M₂, M₃, hsplit⟩ := openList_split_crossing C k₀ hi₁_pos (by omega : i₁ + 1 < i₂) hlt
    rw [hy_eq, hcyc_n, hcyc_n2, hcyc_q, hcyc_q', hcyc_x] at hsplit
    rw [hsplit] at hrungs
    obtain ⟨l₂, hbl, hr2, hd2⟩ := R.crossing_rung_lowers hd hrungs hLpos
      (adj_rung_south R hd x).1 (adj_rung_south R hd x).2
      (adj_rail_east R x) (adj_rail_east R n)
      (adj_rail_east R y) (adj_rung_south R hd q).1 (adj_rung_south R hd q).2
    exact ⟨l₂, by rwa [hsplit], hr2, hd2⟩
  · have hi₂_eq : i₂ = d * N - 2 := by omega
    obtain ⟨M₁, M₂, hsplit⟩ := openList_split_crossing_end C k₀ hi₁_pos (by omega : i₁ + 1 < d * N - 2)
    rw [← hi₂_eq, hy_eq, hcyc_n, hcyc_n2, hcyc_q, hcyc_x] at hsplit
    have hqx_eq : south h q = x := by
      have : k₀ + ((i₂ + 1 : ℕ) : ZMod (d * N)) = k₀ - 1 := by
        rw [show i₂ + 1 = d * N - 1 by omega]
        have h1' : ((d * N - 1 : ℕ) : ZMod (d * N)) + 1 = 0 := by
          have : ((d * N - 1 + 1 : ℕ) : ZMod (d * N)) = 0 := by
            rw [show d * N - 1 + 1 = d * N by omega]; simp
          simpa [Nat.cast_add] using this
        linear_combination h1'
      rw [← hcyc_q', this, hcyc_x]
    rw [hsplit] at hrungs
    obtain ⟨l₂, hbl, hr2, hd2⟩ := crossing_rung_lowers_end R hd hrungs hLpos
      (adj_rung_south R hd x).1 (adj_rung_south R hd x).2
      (adj_rail_east R x) (adj_rail_east R n)
      (adj_rail_east R y) (hqx_eq ▸ (adj_rung_south R hd q).2)
    exact ⟨l₂, by rwa [hsplit], hr2, hd2⟩

/-! ### Part 4: All lines `east`, all rungs `south` ⇒ `UniformRow` (Housman's shift lemma) -/

/-- On a `GoodCycle R` (`d ≥ 2`) with `L > d` rungs, all steps `east` or `south h`, and no
1-note runs, the cycle yields a `Backbite.Descent.UniformRow R L`. -/
noncomputable def all_east_south_to_UniformRow (hd : 2 ≤ d) {L : ℕ} (hL : rungCount C = L)
    (hL_gt : d < L)
    (he_or_s : ∀ k : ZMod (d * N), C.cyc (k + 1) = east (C.cyc k) ∨ C.cyc (k + 1) = south h (C.cyc k))
    (hno_one : ∀ p : Coord d N, ¬ (C.prv p = north h p ∧ C.nxt p = south h p)) :
    UniformRow R L := by
  classical
  have : NeZero (d * N) := ⟨Nat.mul_ne_zero (Nat.ne_of_gt R.pos) (by have := R.three; omega)⟩
  have hL_pos : 0 < L := by omega
  have : NeZero L := ⟨Nat.ne_of_gt hL_pos⟩
  have hdn_pos : 0 < d * N := Nat.mul_pos R.pos (by have := R.three; omega)
  have hnxt_es : ∀ p : Coord d N, C.nxt p = east p ∨ C.nxt p = south h p := fun p => by
    have := he_or_s (C.pos p); rwa [C.cyc_pos] at this
  have hprv_wn : ∀ p : Coord d N, C.prv p = west p ∨ C.prv p = north h p := fun p => by
    have := he_or_s (C.pos p - 1)
    rw [show C.pos p - 1 + 1 = C.pos p by ring, C.cyc_pos] at this
    rcases this with h1 | h1
    · left; have := congrArg west h1; rw [west_east R] at this; exact this.symm
    · right; have := congrArg (north h) h1; rw [north_south R] at this; exact this.symm
  -- Exit/entry equivalence: `p` is an exit (`south`) iff `east p` is an entry (from `north`).
  have hexit_iff_east_entry : ∀ p : Coord d N, C.nxt p = south h p ↔ C.prv (east p) = north h (east p) := by
    intro p; constructor
    · intro hp
      rcases hprv_wn (east p) with hbad | hok
      · rw [west_east R] at hbad
        have := (C.nxt_eq_iff p (east p)).mpr hbad
        rw [hp] at this; exact absurd this (C.four_distinct p).2.1.symm
      · exact hok
    · intro he
      rcases hnxt_es p with hbad | hok
      · have := (C.nxt_eq_iff p (east p)).mp hbad
        rw [he] at this
        have h' : north h (east p) = west (east p) := by rwa [west_east R]
        exact absurd h'.symm (C.four_distinct (east p)).2.2.2.2.1
      · exact hok
  -- Housman shift `sh p := south h (west p)` preserves exits, entries, and run lengths.
  let sh : Coord d N → Coord d N := fun p => south h (west p)
  have hsh_exit : ∀ p : Coord d N, C.nxt p = south h p → C.nxt (sh p) = south h (sh p) := by
    intro p hp
    have hsp_in : C.prv (south h p) = north h (south h p) := by
      rw [north_south R]; exact (C.nxt_eq_iff p (south h p)).mp hp
    have : east (sh p) = south h p := by simp [sh, east_south R, east_west R]
    exact (hexit_iff_east_entry (sh p)).mpr (by rw [this]; exact hsp_in)
  have hsh_entry : ∀ p : Coord d N, C.prv p = north h p → C.prv (sh p) = north h (sh p) := by
    intro p hp
    have hwp_ex : C.nxt (west p) = south h (west p) := (hexit_iff_east_entry (west p)).mpr (by rwa [east_west R])
    have := (C.nxt_eq_iff (west p) (sh p)).mp hwp_ex
    rwa [show west p = north h (sh p) by simp [sh, north_south R]] at this
  have hsh_entry_iff : ∀ p : Coord d N, C.prv (sh p) = north h (sh p) ↔ C.prv p = north h p := by
    intro p; constructor
    · intro h'
      have hwp_ex : C.nxt (west p) = south h (west p) := by
        have := (C.nxt_eq_iff (north h (sh p)) (sh p)).mpr h'
        rw [show north h (sh p) = west p by simp [sh, north_south R]] at this
        exact this
      have h1 := (hexit_iff_east_entry (west p)).mp hwp_ex
      rwa [east_west R] at h1
    · exact hsh_entry p
  have hsh_exit_iff : ∀ p : Coord d N, C.nxt (sh p) = south h (sh p) ↔ C.nxt p = south h p := by
    intro p; constructor
    · intro h'
      have hsp_in : C.prv (south h p) = north h (south h p) := by
        have := (hexit_iff_east_entry (sh p)).mp h'
        rwa [show east (sh p) = south h p by simp [sh, east_south R, east_west R]] at this
      have := (C.nxt_eq_iff (north h (south h p)) (south h p)).mpr hsp_in
      rwa [north_south R] at this
    · exact hsh_exit p
  -- Set of exit positions in `ZMod (d * N)` has cardinality `L`.
  let exitSet : Finset (ZMod (d * N)) := Finset.univ.filter fun k => C.nxt (C.cyc k) = south h (C.cyc k)
  have hexit_card : exitSet.card = L := by
    rw [← hL]
    refine congrArg Finset.card (Finset.ext fun k => ?_)
    simp only [exitSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hstep_eq : C.cyc (k + 1) = C.nxt (C.cyc k) := by unfold GoodCycle.nxt; rw [C.pos_cyc]
    rw [hstep_eq]
    rcases hnxt_es (C.cyc k) with h1 | h1
    · rw [h1]; simp [adj_rail_east R, (C.four_distinct (C.cyc k)).2.1]
    · rw [h1]; simp [(adj_rung_south R hd _).2]
  have hex_entry : ∃ k : ZMod (d * N), C.prv (C.cyc k) = north h (C.cyc k) := by
    have hne : exitSet.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨k, hk⟩ := hne
    rw [Finset.mem_filter] at hk
    refine ⟨k + 1, ?_⟩
    have h1 : C.cyc (k + 1) = south h (C.cyc k) := by
      have := hk.2; unfold GoodCycle.nxt at this; rwa [C.pos_cyc] at this
    rw [h1, north_south R]; exact (C.nxt_eq_iff (C.cyc k) (south h (C.cyc k))).mp hk.2
  classical
  let k_start := hex_entry.choose
  have hk_start : C.prv (C.cyc k_start) = north h (C.cyc k_start) := hex_entry.choose_spec
  -- Helper: `east^[t]` in `Coord d N` shifts col by `t mod N`.
  have heast_val : ∀ t (p : Coord d N),
      east^[t] p = (p.1, ⟨(p.2.val + t) % N, Nat.mod_lt _ (by have := R.three; omega)⟩) := by
    intro t p; induction t with
    | zero => simp [Nat.mod_eq_of_lt p.2.isLt]
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]; unfold east; simp only [Prod.mk.injEq, true_and]
      apply Fin.ext; dsimp only; rw [Nat.mod_add_mod]; exact congrArg (· % N) (by omega)
  have hpt_east_iter : ∀ (t : ℕ) (p : Coord d N),
      pt f (east^[t] p) = f p.1.val (p.2.val + t : ℤ) := by
    intro t p; induction t with
    | zero => simp [pt]
    | succ t ih =>
      rw [Function.iterate_succ_apply', pt_east R]
      have h1 : (east^[t] p).1 = p.1 := by rw [heast_val]
      rw [h1]
      have hdiv := R.eq.mp (show f p.1.val (east^[t] p).2.val = f p.1.val (p.2.val + t : ℤ) by
        simpa [pt, h1] using ih)
      exact R.eq.mpr (by obtain ⟨m, hm⟩ := hdiv; exact ⟨m, by push_cast; linarith⟩)
  -- Enumerate the `L` entries in cycle order as a bijection `r : ZMod L ↦ entryPos r`.
  -- `nextEntry k` is the first position strictly after `k` that is an entry.
  have hgap_lt : ∀ k : ZMod (d * N), C.prv (C.cyc k) = north h (C.cyc k) →
      ∃ t : ℕ, 1 ≤ t ∧ t < d * N ∧ C.prv (C.cyc (k + t)) = north h (C.cyc (k + t)) := by
    intro k hk
    by_contra hall; push Not at hall
    -- If there were no other entry, `C` would walk `east` forever on one line, contradicting `L > d ≥ 2`.
    have hno_other_ex : ∀ t : ℕ, t < d * N - 1 → C.nxt (C.cyc (k + t)) = east (C.cyc (k + t)) := by
      intro t ht
      rcases hnxt_es (C.cyc (k + t)) with hok | hbad
      · exact hok
      · exfalso
        have hnxt_in : C.prv (C.cyc (k + ((t + 1 : ℕ) : ZMod (d * N)))) =
            north h (C.cyc (k + ((t + 1 : ℕ) : ZMod (d * N)))) := by
          have h1 : C.cyc (k + ((t + 1 : ℕ) : ZMod (d * N))) = south h (C.cyc (k + t)) := by
            rw [show k + ((t + 1 : ℕ) : ZMod (d * N)) = (k + (t : ZMod (d * N))) + 1 by push_cast; ring]
            unfold GoodCycle.nxt at hbad; rwa [C.pos_cyc] at hbad
          rw [h1, north_south R]; exact (C.nxt_eq_iff _ _).mp hbad
        exact hall (t + 1) (by omega) (by omega) hnxt_in
    have hcard_le : exitSet.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      rw [Finset.mem_filter] at ha hb
      have hmust : ∀ c : ZMod (d * N), C.nxt (C.cyc c) = south h (C.cyc c) →
          c = k + ((d * N - 1 : ℕ) : ZMod (d * N)) := fun c hc => by
        by_contra hne
        have hlt : (c - k).val < d * N - 1 := by
          have h1 := (c - k).val_lt
          have h2 : (c - k).val ≠ d * N - 1 := fun heq => hne (by
            have : c - k = ((d * N - 1 : ℕ) : ZMod (d * N)) := by
              rw [← ZMod.natCast_zmod_val (c - k), heq]
            linear_combination this)
          omega
        have := hno_other_ex (c - k).val hlt
        rw [ZMod.natCast_zmod_val, show k + (c - k) = c by ring] at this
        exact (C.four_distinct _).2.1 (this.symm.trans hc)
      exact (hmust a ha.2).trans (hmust b hb.2).symm
    omega
  -- Wait: for brevity, note `runLen_of k` = steps from entry `k` to its exit (so `len = runLen_of k + 1`).
  have hrunLen_ex : ∀ k : ZMod (d * N), C.prv (C.cyc k) = north h (C.cyc k) →
      ∃ t : ℕ, t < N ∧ C.nxt (C.cyc (k + t)) = south h (C.cyc (k + t)) := by
    intro k _
    by_contra hall; push Not at hall
    have hwalk : ∀ t : ℕ, t ≤ N → C.cyc (k + t) = east^[t] (C.cyc k) := by
      intro t ht; induction t with
      | zero => simp
      | succ t ih =>
        have hne : C.nxt (C.cyc (k + t)) ≠ south h (C.cyc (k + t)) := hall t (by omega)
        have he : C.nxt (C.cyc (k + t)) = east (C.cyc (k + t)) := by
          rcases hnxt_es _ with hok | hbad
          · exact hok
          · exact absurd hbad hne
        rw [show k + ((t + 1 : ℕ) : ZMod (d * N)) = (k + (t : ZMod (d * N))) + 1 by push_cast; ring]
        have : C.cyc (k + (t : ZMod (d * N)) + 1) = C.nxt (C.cyc (k + (t : ZMod (d * N)))) := by
          unfold GoodCycle.nxt; rw [C.pos_cyc]
        rw [this, he, ih (by omega), Function.iterate_succ_apply']
    have hloop : C.cyc (k + N) = C.cyc k := by
      rw [hwalk N le_rfl, heast_val]; simp [Nat.mod_eq_of_lt (C.cyc k).2.isLt]
    have hN0 : (N : ZMod (d * N)) = 0 := by
      have := (Equiv.ofBijective C.cyc C.cyc_bij).injective hloop; simpa using this
    have hd_le : d * N ≤ N := Nat.le_of_dvd (by have := R.three; omega) ((ZMod.natCast_eq_zero_iff N (d * N)).mp hN0)
    have hNpos : 0 < N := by have := R.three; omega
    nlinarith
  let runEndOffset : ZMod (d * N) → ℕ := fun k =>
    if hk : C.prv (C.cyc k) = north h (C.cyc k) then Nat.find (hrunLen_ex k hk) else 0
  let nextEntryPos : ZMod (d * N) → ZMod (d * N) := fun k => k + ((runEndOffset k + 1 : ℕ) : ZMod (d * N))
  have hrun_spec : ∀ k, C.prv (C.cyc k) = north h (C.cyc k) →
      runEndOffset k < N ∧
      C.nxt (C.cyc (k + runEndOffset k)) = south h (C.cyc (k + runEndOffset k)) ∧
      (∀ t < runEndOffset k, C.nxt (C.cyc (k + t)) = east (C.cyc (k + t))) ∧
      (∀ t ≤ runEndOffset k, C.cyc (k + t) = east^[t] (C.cyc k)) ∧
      1 ≤ runEndOffset k ∧
      C.prv (C.cyc (nextEntryPos k)) = north h (C.cyc (nextEntryPos k)) := by
    intro k hk
    have hsp := Nat.find_spec (hrunLen_ex k hk)
    have hmin : ∀ t < runEndOffset k, C.nxt (C.cyc (k + t)) ≠ south h (C.cyc (k + t)) := fun t ht hb =>
      Nat.find_min (hrunLen_ex k hk) (by simpa [runEndOffset, hk] using ht) ⟨lt_trans ht (by simpa [runEndOffset, hk] using hsp.1), hb⟩
    have hlt : runEndOffset k < N := by simpa [runEndOffset, hk] using hsp.1
    have hex : C.nxt (C.cyc (k + runEndOffset k)) = south h (C.cyc (k + runEndOffset k)) := by
      simpa [runEndOffset, hk] using hsp.2
    have heast_t : ∀ t < runEndOffset k, C.nxt (C.cyc (k + t)) = east (C.cyc (k + t)) := fun t ht => by
      rcases hnxt_es _ with hok | hbad
      · exact hok
      · exact absurd hbad (hmin t ht)
    have hwalk : ∀ t ≤ runEndOffset k, C.cyc (k + t) = east^[t] (C.cyc k) := by
      intro t ht; induction t with
      | zero => simp
      | succ t ih =>
        rw [show k + ((t + 1 : ℕ) : ZMod (d * N)) = (k + (t : ZMod (d * N))) + 1 by push_cast; ring]
        have : C.cyc (k + (t : ZMod (d * N)) + 1) = C.nxt (C.cyc (k + (t : ZMod (d * N)))) := by
          unfold GoodCycle.nxt; rw [C.pos_cyc]
        rw [this, heast_t t (by omega), ih (by omega), Function.iterate_succ_apply']
    have hge1 : 1 ≤ runEndOffset k := by
      by_contra h0; have hz : runEndOffset k = 0 := by omega
      rw [hz, Nat.cast_zero, add_zero] at hex
      exact hno_one (C.cyc k) ⟨hk, hex⟩
    have hnext_in : C.prv (C.cyc (nextEntryPos k)) = north h (C.cyc (nextEntryPos k)) := by
      have h1 : C.cyc (nextEntryPos k) = south h (C.cyc (k + runEndOffset k)) := by
        dsimp only [nextEntryPos]
        rw [show k + ((runEndOffset k + 1 : ℕ) : ZMod (d * N)) = (k + (runEndOffset k : ZMod (d * N))) + 1 by push_cast; ring]
        unfold GoodCycle.nxt at hex; rwa [C.pos_cyc] at hex
      rw [h1, north_south R]; exact (C.nxt_eq_iff _ _).mp hex
    exact ⟨hlt, hex, heast_t, hwalk, hge1, hnext_in⟩
  -- Define `entryPos : ℕ → ZMod (d * N)` by iterating `nextEntryPos` from `k_start`.
  let entryPosNat : ℕ → ZMod (d * N) := fun r => nextEntryPos^[r] k_start
  have hentry_nat_in : ∀ r : ℕ, C.prv (C.cyc (entryPosNat r)) = north h (C.cyc (entryPosNat r)) := by
    intro r; induction r with
    | zero => exact hk_start
    | succ r ih =>
      dsimp only [entryPosNat]; rw [Function.iterate_succ_apply']
      exact (hrun_spec _ ih).2.2.2.2.2
  -- Total offset of `r` runs is strictly increasing and hits `d * N` at `r = L`.
  let totalOff : ℕ → ℕ := fun r => ∑ i ∈ Finset.range r, (runEndOffset (entryPosNat i) + 1)
  have htotal_zero : totalOff 0 = 0 := Finset.sum_range_zero _
  have htotal_succ : ∀ r : ℕ, totalOff (r + 1) = totalOff r + (runEndOffset (entryPosNat r) + 1) :=
    fun r => Finset.sum_range_succ _ r
  have hpos_total : ∀ r : ℕ, entryPosNat r = k_start + (totalOff r : ZMod (d * N)) := by
    intro r; induction r with
    | zero => simp [entryPosNat, htotal_zero]
    | succ r ih =>
      rw [htotal_succ,
        show entryPosNat (r + 1) = nextEntryPos (entryPosNat r) from Function.iterate_succ_apply' _ _ _,
        show nextEntryPos (entryPosNat r) =
          entryPosNat r + ((runEndOffset (entryPosNat r) + 1 : ℕ) : ZMod (d * N)) from rfl, ih]
      push_cast; ring
  have hstrict_off : ∀ r₁ r₂ : ℕ, r₁ < r₂ → totalOff r₁ < totalOff r₂ := by
    intro r₁ r₂ hlt; induction hlt with
    | refl => rw [Nat.succ_eq_add_one, htotal_succ]; omega
    | step _ ih => rw [Nat.succ_eq_add_one, htotal_succ]; omega
  -- Every vertex `C.cyc (k_start + t)` with `totalOff r < t < totalOff (r + 1)` is NOT an entry.
  have hnon_entry_between : ∀ r t : ℕ, t < runEndOffset (entryPosNat r) →
      C.prv (C.cyc (entryPosNat r + ((t + 1 : ℕ) : ZMod (d * N)))) ≠
      north h (C.cyc (entryPosNat r + ((t + 1 : ℕ) : ZMod (d * N)))) := by
    intro r t ht
    have hsp := hrun_spec _ (hentry_nat_in r)
    have h1 := hsp.2.2.1 t ht
    have hprv_eq : C.prv (C.cyc (entryPosNat r + ((t + 1 : ℕ) : ZMod (d * N)))) =
        west (C.cyc (entryPosNat r + ((t + 1 : ℕ) : ZMod (d * N)))) := by
      have hidx : entryPosNat r + ((t + 1 : ℕ) : ZMod (d * N)) = (entryPosNat r + (t : ZMod (d * N))) + 1 := by
        push_cast; ring
      have hnxt : C.cyc ((entryPosNat r + (t : ZMod (d * N))) + 1) =
          east (C.cyc (entryPosNat r + (t : ZMod (d * N)))) := by
        unfold GoodCycle.nxt at h1; rwa [C.pos_cyc] at h1
      rw [hidx, hnxt, west_east R]; exact (C.nxt_eq_iff _ _).mp h1
    rw [hprv_eq]; exact (C.four_distinct _).2.2.2.2.1
  -- Count exits in `[0, totalOff r)` = `r`!
  have hexit_between : ∀ r t : ℕ, t < runEndOffset (entryPosNat r) →
      C.nxt (C.cyc (entryPosNat r + t)) ≠ south h (C.cyc (entryPosNat r + t)) := fun r t ht => by
    rw [(hrun_spec _ (hentry_nat_in r)).2.2.1 t ht]; exact (C.four_distinct _).2.1
  have hcount_exits : ∀ r : ℕ, totalOff r ≤ d * N →
      ((Finset.range (totalOff r)).filter fun t : ℕ =>
        C.nxt (C.cyc (k_start + t)) = south h (C.cyc (k_start + t))).card = r := by
    intro r; induction r with
    | zero => intro _; simp [totalOff]
    | succ r ih =>
      intro hle
      have hle_r : totalOff r ≤ d * N := by rw [htotal_succ] at hle; omega
      have hsplit : Finset.range (totalOff (r + 1)) =
          Finset.range (totalOff r) ∪
          Finset.Ico (totalOff r) (totalOff r + runEndOffset (entryPosNat r)) ∪
          {totalOff r + runEndOffset (entryPosNat r)} := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton, htotal_succ]
        omega
      rw [hsplit, Finset.filter_union, Finset.filter_union]
      have hmid_empty : (Finset.Ico (totalOff r) (totalOff r + runEndOffset (entryPosNat r))).filter
          (fun t : ℕ => C.nxt (C.cyc (k_start + t)) = south h (C.cyc (k_start + t))) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro t ht
        rw [Finset.mem_Ico] at ht
        rw [show k_start + (t : ZMod (d * N)) = entryPosNat r + ((t - totalOff r : ℕ) : ZMod (d * N)) by
          rw [hpos_total r]; push_cast [show totalOff r ≤ t by omega]; ring]
        exact hexit_between r (t - totalOff r) (by omega)
      have hlast_mem : C.nxt (C.cyc (k_start + ((totalOff r + runEndOffset (entryPosNat r) : ℕ) : ZMod (d * N)))) =
          south h (C.cyc (k_start + ((totalOff r + runEndOffset (entryPosNat r) : ℕ) : ZMod (d * N)))) := by
        rw [show k_start + ((totalOff r + runEndOffset (entryPosNat r) : ℕ) : ZMod (d * N)) =
            entryPosNat r + (runEndOffset (entryPosNat r) : ZMod (d * N)) by
          rw [hpos_total r]; push_cast; ring]
        exact (hrun_spec _ (hentry_nat_in r)).2.1
      rw [hmid_empty, Finset.union_empty, Finset.filter_singleton, ite_eq_left hlast_mem,
        Finset.card_union_of_disjoint (by
          rw [Finset.disjoint_singleton_right, Finset.mem_filter, Finset.mem_range]; omega),
        Finset.card_singleton, ih hle_r]
  -- `totalOff L = d * N`!
  have htotal_L : totalOff L = d * N := by
    have hcard_all : ((Finset.range (d * N)).filter fun t : ℕ =>
        C.nxt (C.cyc (k_start + t)) = south h (C.cyc (k_start + t))).card = L := by
      rw [← hexit_card]
      refine Finset.card_bij (fun (t : ℕ) _ => k_start + (t : ZMod (d * N))) ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht
        simp only [exitSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact ht.2
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_range] at ha hb
        have hval := congrArg ZMod.val (add_left_cancel hab)
        rwa [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at hval
      · intro k hk
        simp only [exitSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨(k - k_start).val, ?_, by rw [ZMod.natCast_zmod_val]; ring⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨(k - k_start).val_lt, by rwa [ZMod.natCast_zmod_val, show k_start + (k - k_start) = k by ring]⟩
    -- Prove `totalOff L ≤ d * N` by contradiction: if `totalOff L > d * N`, let `r` be the first with `totalOff r ≥ d * N`.
    have hle_L : totalOff L ≤ d * N := by
      by_contra hgt; push Not at hgt
      have hex_ge : ∃ r : ℕ, d * N ≤ totalOff r := ⟨L, hgt.le⟩
      let r₀ := Nat.find hex_ge
      have hr0_ge : d * N ≤ totalOff r₀ := Nat.find_spec hex_ge
      have hr0_pos : 0 < r₀ := by
        by_contra h0; have hz : r₀ = 0 := by omega
        rw [hz, htotal_zero] at hr0_ge; omega
      have hr0_prev_lt : totalOff (r₀ - 1) < d * N := by
        have := Nat.find_min hex_ge (by omega : r₀ - 1 < r₀); omega
      have hr0_eq : totalOff r₀ = d * N := by
        by_contra hne
        have hlt_r : d * N < totalOff r₀ := by omega
        have hstep_tot : totalOff r₀ = totalOff (r₀ - 1) + (runEndOffset (entryPosNat (r₀ - 1)) + 1) := by
          conv_lhs => rw [show r₀ = (r₀ - 1) + 1 by omega, htotal_succ]
        have hbt : d * N - totalOff (r₀ - 1) < runEndOffset (entryPosNat (r₀ - 1)) + 1 := by omega
        have hne_en := hnon_entry_between (r₀ - 1) (d * N - totalOff (r₀ - 1) - 1) (by omega)
        have hpos_eq : entryPosNat (r₀ - 1) + ((d * N - totalOff (r₀ - 1) - 1 + 1 : ℕ) : ZMod (d * N)) = k_start := by
          rw [hpos_total (r₀ - 1), show d * N - totalOff (r₀ - 1) - 1 + 1 = d * N - totalOff (r₀ - 1) by omega,
            add_assoc, ← Nat.cast_add, show totalOff (r₀ - 1) + (d * N - totalOff (r₀ - 1)) = d * N by omega]
          simp
        rw [hpos_eq] at hne_en; exact hne_en hk_start
      have hr0_lt_L : r₀ < L := by
        by_contra hnot
        have : totalOff L ≤ totalOff r₀ := by
          rcases eq_or_lt_of_le (show L ≤ r₀ by omega) with rfl | hlt
          · exact le_rfl
          · exact (hstrict_off L r₀ hlt).le
        omega
      have hc := hcount_exits r₀ hr0_eq.le
      rw [hr0_eq, hcard_all] at hc; omega
    have hge_L : d * N ≤ totalOff L := by
      by_contra hlt; push Not at hlt
      have hcard_L := hcount_exits L hlt.le
      have hne_end : C.nxt (C.cyc (k_start + ((d * N - 1 : ℕ) : ZMod (d * N)))) =
          south h (C.cyc (k_start + ((d * N - 1 : ℕ) : ZMod (d * N)))) := by
        have h1 : k_start + ((d * N - 1 : ℕ) : ZMod (d * N)) = k_start - 1 := by
          have h0 : ((d * N - 1 + 1 : ℕ) : ZMod (d * N)) = 0 := by
            rw [show d * N - 1 + 1 = d * N by omega]; simp
          rw [Nat.cast_add, Nat.cast_one] at h0; linear_combination h0
        have hc : C.cyc (k_start - 1) = north h (C.cyc k_start) := by
          simpa [GoodCycle.prv, C.pos_cyc] using hk_start
        rw [h1]; unfold GoodCycle.nxt; rw [C.pos_cyc, sub_add_cancel, hc, south_north R]
      have hsub : ((Finset.range (totalOff L)).filter fun s : ℕ =>
          C.nxt (C.cyc (k_start + s)) = south h (C.cyc (k_start + s))) ⊂
          ((Finset.range (d * N)).filter fun s : ℕ =>
          C.nxt (C.cyc (k_start + s)) = south h (C.cyc (k_start + s))) := by
        refine Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset_filter _ (Finset.range_mono hlt.le), fun heq => ?_⟩
        have hin : d * N - 1 ∈ (Finset.range (d * N)).filter (fun s : ℕ =>
            C.nxt (C.cyc (k_start + s)) = south h (C.cyc (k_start + s))) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne_end⟩
        rw [← heq, Finset.mem_filter, Finset.mem_range] at hin; omega
      have hlt_card := Finset.card_lt_card hsub
      rw [hcard_L, hcard_all] at hlt_card; omega
    omega
  -- Now index the `L` runs by `r : ZMod L` via `r.val`.
  let ep : ZMod L → ZMod (d * N) := fun r => entryPosNat r.val
  have hep_in : ∀ r : ZMod L, C.prv (C.cyc (ep r)) = north h (C.cyc (ep r)) := fun r => hentry_nat_in r.val
  have hwrap_L : entryPosNat L = k_start := by
    rw [hpos_total L, htotal_L]; simp
  have hep_succ : ∀ r : ZMod L, nextEntryPos (ep r) = ep (r + 1) := fun r => by
    have hval1 : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega)
    dsimp only [ep, entryPosNat]
    by_cases hlast : r.val + 1 = L
    · have h0 : (r + 1).val = 0 := by
        have := ZMod.val_add r 1; rw [hval1, hlast, Nat.mod_self] at this; exact this
      rw [h0, Function.iterate_zero_apply, ← Function.iterate_succ_apply' nextEntryPos r.val k_start,
        Nat.succ_eq_add_one, hlast]
      exact hwrap_L
    · have hlt : r.val + 1 < L := by have := r.val_lt; omega
      have h1 : (r + 1).val = r.val + 1 := by
        have := ZMod.val_add r 1; rw [hval1, Nat.mod_eq_of_lt hlt] at this; exact this
      rw [h1, Function.iterate_succ_apply']
  let len_f : ZMod L → ℕ := fun r => runEndOffset (ep r) + 1
  let entry_c : ZMod L → Coord d N := fun r => C.cyc (ep r)
  let exit_c : ZMod L → Coord d N := fun r => C.cyc (ep r + runEndOffset (ep r))
  have hlen_ge : ∀ r, 2 ≤ len_f r := fun r => by
    have := (hrun_spec _ (hep_in r)).2.2.2.2.1; dsimp only [len_f]; omega
  -- `cover` and `nodup_idx`: every vertex `C.cyc (k_start + t)` (`0 ≤ t < d * N`) lies in a unique run.
  have hcover_off : ∀ t : ℕ, t < d * N →
      ∃ r : ZMod L, ∃ j : ℕ, j < len_f r ∧ k_start + t = ep r + j := by
    intro t ht
    have hex_gt : ∃ m : ℕ, t < totalOff m := ⟨L, by omega⟩
    let m := Nat.find hex_gt
    have hm_gt : t < totalOff m := Nat.find_spec hex_gt
    have hm_pos : 0 < m := by
      by_contra h0; have hz : m = 0 := by omega
      rw [hz, htotal_zero] at hm_gt; omega
    have hm_le : totalOff (m - 1) ≤ t := by
      have := Nat.find_min hex_gt (by omega : m - 1 < m); omega
    have hm_lt_L : m - 1 < L := by
      by_contra hnot
      have : totalOff L ≤ totalOff (m - 1) := by
        rcases eq_or_lt_of_le (show L ≤ m - 1 by omega) with rfl | hlt
        · exact le_rfl
        · exact (hstrict_off L (m - 1) hlt).le
      omega
    refine ⟨((m - 1 : ℕ) : ZMod L), t - totalOff (m - 1), ?_, ?_⟩
    · have hval_m : (((m - 1 : ℕ) : ZMod L)).val = m - 1 := ZMod.val_natCast_of_lt hm_lt_L
      dsimp only [len_f, ep]; rw [hval_m]
      have htot : totalOff m = totalOff (m - 1) + (runEndOffset (entryPosNat (m - 1)) + 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, htotal_succ]
      omega
    · have hval_m : (((m - 1 : ℕ) : ZMod L)).val = m - 1 := ZMod.val_natCast_of_lt hm_lt_L
      dsimp only [ep]; rw [hval_m, hpos_total (m - 1)]
      push_cast [hm_le]; ring
  have hnodup_idx : ∀ (r₁ r₂ : ZMod L) (t₁ t₂ : ℕ), t₁ < len_f r₁ → t₂ < len_f r₂ →
      f (entry_c r₁).1.val ((entry_c r₁).2.val + t₁) =
      f (entry_c r₂).1.val ((entry_c r₂).2.val + t₂) → r₁ = r₂ ∧ t₁ = t₂ := by
    intro r₁ r₂ t₁ t₂ ht₁ ht₂ heq
    have hpt1 : f (entry_c r₁).1.val ((entry_c r₁).2.val + t₁) = pt f (C.cyc (ep r₁ + t₁)) := by
      rw [(hrun_spec _ (hep_in r₁)).2.2.2.1 t₁ (by dsimp only [len_f] at ht₁; omega)]
      exact (hpt_east_iter t₁ (entry_c r₁)).symm
    have hpt2 : f (entry_c r₂).1.val ((entry_c r₂).2.val + t₂) = pt f (C.cyc (ep r₂ + t₂)) := by
      rw [(hrun_spec _ (hep_in r₂)).2.2.2.1 t₂ (by dsimp only [len_f] at ht₂; omega)]
      exact (hpt_east_iter t₂ (entry_c r₂)).symm
    rw [hpt1, hpt2] at heq
    have hpos_eq : ep r₁ + (t₁ : ZMod (d * N)) = ep r₂ + (t₂ : ZMod (d * N)) :=
      (Equiv.ofBijective C.cyc C.cyc_bij).injective ((pt_bijective R).1 heq)
    have hlt_tot : ∀ (r : ZMod L) (j : ℕ), j < len_f r → totalOff r.val + j < d * N := fun r j hj => by
      have h1 : totalOff (r.val + 1) ≤ totalOff L := by
        rcases eq_or_lt_of_le (show r.val + 1 ≤ L by have := r.val_lt; omega) with he | hlt
        · rw [he]
        · exact (hstrict_off (r.val + 1) L hlt).le
      rw [htotal_succ] at h1; dsimp only [len_f, ep] at hj; omega
    have hnat_eq : totalOff r₁.val + t₁ = totalOff r₂.val + t₂ := by
      have hmod : ((totalOff r₁.val + t₁ : ℕ) : ZMod (d * N)) =
          ((totalOff r₂.val + t₂ : ℕ) : ZMod (d * N)) := by
        apply add_left_cancel (a := k_start)
        simpa [ep, hpos_total, Nat.cast_add, add_assoc] using hpos_eq
      have hv := congrArg ZMod.val hmod
      rwa [ZMod.val_natCast_of_lt (hlt_tot r₁ t₁ ht₁), ZMod.val_natCast_of_lt (hlt_tot r₂ t₂ ht₂)] at hv
    have hr_val_eq : r₁.val = r₂.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle_step : totalOff (r₁.val + 1) ≤ totalOff r₂.val := by
          rcases eq_or_lt_of_le (show r₁.val + 1 ≤ r₂.val by omega) with he | hl
          · rw [he]
          · exact (hstrict_off _ _ hl).le
        have hsucc1 : totalOff (r₁.val + 1) = totalOff r₁.val + (runEndOffset (entryPosNat r₁.val) + 1) :=
          htotal_succ r₁.val
        dsimp only [len_f, ep] at ht₁; omega
      · have hle_step : totalOff (r₂.val + 1) ≤ totalOff r₁.val := by
          rcases eq_or_lt_of_le (show r₂.val + 1 ≤ r₁.val by omega) with he | hl
          · rw [he]
          · exact (hstrict_off _ _ hl).le
        have hsucc2 : totalOff (r₂.val + 1) = totalOff r₂.val + (runEndOffset (entryPosNat r₂.val) + 1) :=
          htotal_succ r₂.val
        dsimp only [len_f, ep] at ht₂; omega
    exact ⟨ZMod.val_injective L hr_val_eq, by rw [hr_val_eq] at hnat_eq; omega⟩
  -- Every entry vertex is uniquely `entry_c r` for some `r : ZMod L`.
  have hentry_unique : ∀ p : Coord d N, C.prv p = north h p → ∃ r : ZMod L, entry_c r = p := by
    intro p hp
    have ht_lt : (C.pos p - k_start).val < d * N := (C.pos p - k_start).val_lt
    obtain ⟨r, j, hj, hpos⟩ := hcover_off (C.pos p - k_start).val ht_lt
    rw [ZMod.natCast_zmod_val, show k_start + (C.pos p - k_start) = C.pos p by ring] at hpos
    have hj0 : j = 0 := by
      by_contra hne
      have hne_en := hnon_entry_between r.val (j - 1) (by dsimp only [len_f, ep] at hj; omega)
      rw [show j - 1 + 1 = j by omega] at hne_en
      change C.prv (C.cyc (ep r + j)) ≠ north h (C.cyc (ep r + j)) at hne_en
      rw [← hpos, C.cyc_pos] at hne_en; exact hne_en hp
    subst hj0
    refine ⟨r, ?_⟩
    dsimp only [entry_c]
    rw [show ep r = C.pos p by simpa using hpos.symm, C.cyc_pos]
  have hentry_inj : Function.Injective entry_c := fun r₁ r₂ heq => by
    have := hnodup_idx r₁ r₂ 0 0 (by have := hlen_ge r₁; omega) (by have := hlen_ge r₂; omega)
      (by simpa [pt] using congrArg (pt f) heq)
    exact this.1
  -- Induced shift permutation `τ : ZMod L → ZMod L` with `entry_c (τ r) = sh (entry_c r)`.
  let τ : ZMod L → ZMod L := fun r => (hentry_unique (sh (entry_c r)) (hsh_entry _ (hep_in r))).choose
  have hτ_entry : ∀ r : ZMod L, entry_c (τ r) = sh (entry_c r) := fun r =>
    (hentry_unique (sh (entry_c r)) (hsh_entry _ (hep_in r))).choose_spec
  -- `sh` preserves run lengths and maps `exit_c r` to `exit_c (τ r)`.
  have hτ_len_exit : ∀ r : ZMod L, len_f (τ r) = len_f r ∧ exit_c (τ r) = sh (exit_c r) := by
    intro r
    have hsh_iter : ∀ t : ℕ, east^[t] (sh (entry_c r)) = sh (east^[t] (entry_c r)) := fun t => by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        simp [sh, east_south R, east_west R, west_east R]
    have hsp_r := hrun_spec _ (hep_in r)
    have hsp_τ := hrun_spec _ (hep_in (τ r))
    have hno_in_τ : ∀ t : ℕ, 0 < t → t ≤ runEndOffset (ep r) →
        C.prv (east^[t] (entry_c (τ r))) ≠ north h (east^[t] (entry_c (τ r))) := by
      intro t ht1 ht2 hb
      rw [hτ_entry r, hsh_iter t, hsh_entry_iff] at hb
      have heq_t : east^[t] (entry_c r) = C.cyc (ep r + ((t - 1 + 1 : ℕ) : ZMod (d * N))) := by
        rw [show t - 1 + 1 = t by omega]; exact (hsp_r.2.2.2.1 t ht2).symm
      rw [heq_t] at hb
      exact hnon_entry_between r.val (t - 1) (by dsimp only [ep] at ht2; omega) hb
    have hle_len : runEndOffset (ep r) ≤ runEndOffset (ep (τ r)) := by
      by_contra hgt; push Not at hgt
      have h1 := hsp_τ.2.2.2.2.2
      rw [show nextEntryPos (ep (τ r)) = ep (τ r) + ((runEndOffset (ep (τ r)) + 1 : ℕ) : ZMod (d * N)) from rfl] at h1
      have heq_ex : C.cyc (ep (τ r) + ((runEndOffset (ep (τ r)) + 1 : ℕ) : ZMod (d * N))) =
          south h (east^[runEndOffset (ep (τ r))] (entry_c (τ r))) := by
        rw [show ep (τ r) + ((runEndOffset (ep (τ r)) + 1 : ℕ) : ZMod (d * N)) =
            (ep (τ r) + (runEndOffset (ep (τ r)) : ZMod (d * N))) + 1 by push_cast; ring]
        have hx := hsp_τ.2.1; unfold GoodCycle.nxt at hx; rw [C.pos_cyc] at hx
        rw [hx, hsp_τ.2.2.2.1 _ le_rfl]
      have h1_ex : C.nxt (east^[runEndOffset (ep (τ r))] (entry_c (τ r))) =
          south h (east^[runEndOffset (ep (τ r))] (entry_c (τ r))) := by
        rw [← hsp_τ.2.2.2.1 _ le_rfl]; exact hsp_τ.2.1
      rw [hτ_entry r, hsh_iter, hsh_exit_iff, ← hsp_r.2.2.2.1 _ (by omega)] at h1_ex
      exact (C.four_distinct _).2.1 ((hsp_r.2.2.1 _ hgt).symm.trans h1_ex)
    have hge_len : runEndOffset (ep (τ r)) ≤ runEndOffset (ep r) := by
      by_contra hgt; push Not at hgt
      have h1_ex : C.nxt (east^[runEndOffset (ep r)] (entry_c (τ r))) =
          south h (east^[runEndOffset (ep r)] (entry_c (τ r))) := by
        rw [hτ_entry r, hsh_iter, hsh_exit_iff, ← hsp_r.2.2.2.1 _ le_rfl]; exact hsp_r.2.1
      rw [← hsp_τ.2.2.2.1 _ hgt.le] at h1_ex
      exact (C.four_distinct _).2.1 ((hsp_τ.2.2.1 _ hgt).symm.trans h1_ex)
    have hoff_eq : runEndOffset (ep (τ r)) = runEndOffset (ep r) := le_antisymm hge_len hle_len
    refine ⟨by dsimp only [len_f]; rw [hoff_eq], ?_⟩
    change C.cyc (ep (τ r) + runEndOffset (ep (τ r))) = sh (C.cyc (ep r + runEndOffset (ep r)))
    rw [hoff_eq, hsp_τ.2.2.2.1 _ hoff_eq.symm.le]
    change east^[runEndOffset (ep r)] (entry_c (τ r)) = _
    rw [hτ_entry r, hsh_iter, ← hsp_r.2.2.2.1 _ le_rfl]
  -- `τ (r + 1) = τ r + 1` for all `r : ZMod L`, so `τ r = r + τ 0`!
  have hτ_succ : ∀ r : ZMod L, τ (r + 1) = τ r + 1 := fun r => by
    apply hentry_inj
    have hstep_b : ∀ u : ZMod L, entry_c (u + 1) = south h (exit_c u) := fun u => by
      dsimp only [entry_c, exit_c]; rw [← hep_succ u]
      dsimp only [nextEntryPos]
      rw [show ep u + ((runEndOffset (ep u) + 1 : ℕ) : ZMod (d * N)) =
          (ep u + (runEndOffset (ep u) : ZMod (d * N))) + 1 by push_cast; ring]
      have hx := (hrun_spec _ (hep_in u)).2.1; unfold GoodCycle.nxt at hx; rwa [C.pos_cyc] at hx
    rw [hτ_entry (r + 1), hstep_b r, hstep_b (τ r), (hτ_len_exit r).2]
    dsimp only [sh]; rw [west_south R]
  have hτ_add : ∀ r : ZMod L, τ r = r + τ 0 := fun r => by
    have hnat : ∀ t : ℕ, τ (t : ZMod L) = (t : ZMod L) + τ 0 := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [Nat.cast_add, Nat.cast_one, hτ_succ, ih]; ring
    rw [← ZMod.natCast_zmod_val r]; exact hnat r.val
  -- Define `s := (1 - τ 0).val`; then `τ 0 = 1 - s = 1 + (L - s)` in `ZMod L`.
  let s : ℕ := (1 - τ 0).val
  have hs_lt : s < L := (1 - τ 0).val_lt
  have hτ0_eq : ((1 + (L - s) : ℕ) : ZMod L) = τ 0 := by
    have hs_cast : (s : ZMod L) = 1 - τ 0 := ZMod.natCast_zmod_val _
    have hL0 : ((L : ℕ) : ZMod L) = 0 := by simp
    push_cast [show s ≤ L by omega]; rw [hL0, hs_cast]; ring
  have hstep_a_coord : ∀ r : ZMod L, east (exit_c r) = entry_c (r + s) := fun r => by
    have h1 : sh (entry_c (r + s)) = sh (east (exit_c r)) := by
      rw [← hτ_entry (r + s), hτ_add (r + s), ← hτ0_eq,
        show r + (s : ZMod L) + ((1 + (L - s) : ℕ) : ZMod L) = r + 1 by
          push_cast [show s ≤ L by omega]; simp; ring]
      dsimp only [entry_c, exit_c, sh]; rw [west_east R, ← hep_succ r]; dsimp only [nextEntryPos]
      rw [show ep r + ((runEndOffset (ep r) + 1 : ℕ) : ZMod (d * N)) =
          (ep r + (runEndOffset (ep r) : ZMod (d * N))) + 1 by push_cast; ring]
      have hx := (hrun_spec _ (hep_in r)).2.1; unfold GoodCycle.nxt at hx; rw [C.pos_cyc] at hx; exact hx
    exact (by
      have hsh_inj : Function.Injective sh := fun a b hab => by
        have := congrArg (fun p => east (north h p)) hab
        simpa [sh, north_south R, east_west R] using this
      exact (hsh_inj h1).symm)
  -- Check `hs_ge : 2 ≤ s`!
  have hs_ne0 : s ≠ 0 := fun hs0 => by
    -- If `s = 0`, every run has `east (exit_c r) = entry_c r`, so every run fills its whole line,
    -- hence `d * N = L * N` ⇒ `L = d`, contradicting `hL_gt : d < L`!
    have hlen_N : ∀ r : ZMod L, len_f r = N := fun r => by
      have ha := hstep_a_coord r; rw [hs0, Nat.cast_zero, add_zero] at ha
      have hsp := hrun_spec _ (hep_in r)
      have heq : east^[len_f r] (entry_c r) = entry_c r := by
        dsimp only [len_f]; rw [Function.iterate_succ_apply', ← hsp.2.2.2.1 _ le_rfl]; exact ha
      have hmod : (len_f r) % N = 0 := by
        rw [heast_val] at heq
        have := congrArg Fin.val (congrArg Prod.snd heq)
        dsimp only at this
        have hlt_c := (entry_c r).2.isLt
        have h1' : ((entry_c r).2.val + len_f r) % N = (entry_c r).2.val % N := by
          rwa [Nat.mod_eq_of_lt hlt_c]
        have := Nat.ModEq.add_left_cancel' (entry_c r).2.val (show (entry_c r).2.val + len_f r ≡ (entry_c r).2.val + 0 [MOD N] from h1')
        simpa [Nat.ModEq] using this
      have hle_N : len_f r ≤ N := by dsimp only [len_f]; have := hsp.1; omega
      have hpos_l : 0 < len_f r := by have := hlen_ge r; omega
      have := Nat.dvd_of_mod_eq_zero hmod
      exact Nat.le_antisymm hle_N (Nat.le_of_dvd hpos_l this)
    have hsum_L : totalOff L = L * N := by
      have hgen : ∀ m : ℕ, m ≤ L → totalOff m = m * N := fun m => by
        induction m with
        | zero => intro _; simp [htotal_zero]
        | succ m ih =>
          intro hle; rw [htotal_succ]
          have := hlen_N (m : ZMod L)
          dsimp only [len_f, ep] at this
          rw [ZMod.val_natCast_of_lt (by omega : m < L)] at this
          rw [ih (by omega), this]; ring
      exact hgen L le_rfl
    have hNpos : 0 < N := by have := R.three; omega
    have : L = d := by rw [htotal_L] at hsum_L; nlinarith
    omega
  have hs_ne1 : s ≠ 1 := fun hs1 => by
    have ha := hstep_a_coord 0; rw [hs1, Nat.cast_one, zero_add] at ha
    have hb : entry_c 1 = south h (exit_c 0) := by
      dsimp only [entry_c, exit_c]
      rw [show (1 : ZMod L) = 0 + 1 by ring, ← hep_succ 0]; dsimp only [nextEntryPos]
      rw [show ep 0 + ((runEndOffset (ep 0) + 1 : ℕ) : ZMod (d * N)) =
          (ep 0 + (runEndOffset (ep 0) : ZMod (d * N))) + 1 by push_cast; ring]
      have hx := (hrun_spec _ (hep_in 0)).2.1; unfold GoodCycle.nxt at hx; rwa [C.pos_cyc] at hx
    exact (C.four_distinct (exit_c 0)).2.1 (ha.trans hb)
  have hs_ge : 2 ≤ s := by omega
  have hlen_lt : ∀ r : ZMod L, len_f r < N := fun r => by
    have hsp := hrun_spec _ (hep_in r)
    by_contra hnot
    have heq_N : len_f r = N := by dsimp only [len_f] at *; omega
    have hloop : east (exit_c r) = entry_c r := by
      have : east (exit_c r) = east^[len_f r] (entry_c r) := by
        dsimp only [len_f]; rw [Function.iterate_succ_apply', ← hsp.2.2.2.1 _ le_rfl]
      rw [this, heq_N, heast_val]; simp [Nat.mod_eq_of_lt (entry_c r).2.isLt]
    have ha := hstep_a_coord r
    have hreq : r + (s : ZMod L) = r := hentry_inj (ha.symm.trans hloop)
    have hs0 : (s : ZMod L) = 0 := by simpa using hreq
    have hv := congrArg ZMod.val hs0; rw [ZMod.val_natCast_of_lt hs_lt, ZMod.val_zero] at hv
    omega
  exact
    { hL_pos := hL_pos
      line r := (entry_c r).1.val
      col r := (entry_c r).2.val
      len := len_f
      len_ge := hlen_ge
      len_lt := hlen_lt
      step_b r := by
        have hlen_r : ((len_f r - 1 : ℕ) : ℤ) = (len_f r : ℤ) - 1 := by
          have := hlen_ge r; omega
        have he_r := hpt_east_iter (runEndOffset (ep r)) (entry_c r)
        rw [← (hrun_spec _ (hep_in r)).2.2.2.1 _ le_rfl] at he_r
        have hstep_b_c : south h (exit_c r) = entry_c (r + 1) := by
          dsimp only [entry_c, exit_c]; rw [← hep_succ r]; dsimp only [nextEntryPos]
          rw [show ep r + ((runEndOffset (ep r) + 1 : ℕ) : ZMod (d * N)) =
              (ep r + (runEndOffset (ep r) : ZMod (d * N))) + 1 by push_cast; ring]
          have hx := (hrun_spec _ (hep_in r)).2.1; unfold GoodCycle.nxt at hx; rw [C.pos_cyc] at hx; exact hx.symm
        have h1 : f ((entry_c r).1.val + 1) ((entry_c r).2.val + (runEndOffset (ep r) : ℤ)) =
            pt f (south h (exit_c r)) := by
          rw [pt_south R]; exact (R.next he_r 1).symm
        rw [← hlen_r]; simpa [len_f, hstep_b_c, pt] using h1
      nodup_idx := hnodup_idx
      cover v := by
        obtain ⟨p, rfl⟩ := (pt_bijective R).2 v
        obtain ⟨r, j, hj, hpos⟩ := hcover_off (C.pos p - k_start).val (C.pos p - k_start).val_lt
        rw [ZMod.natCast_zmod_val, show k_start + (C.pos p - k_start) = C.pos p by ring] at hpos
        refine ⟨r, j, hj, ?_⟩
        have hpt := hpt_east_iter j (entry_c r)
        rw [← (hrun_spec _ (hep_in r)).2.2.2.1 j (by dsimp only [len_f] at hj; omega),
          ← hpos, C.cyc_pos] at hpt
        exact hpt
      s := s
      hs_ge := hs_ge
      hs_lt := hs_lt
      shift_len r := by
        rw [hτ0_eq, ← hτ_add r]; exact (hτ_len_exit r).1
      shift_exit r := by
        rw [hτ0_eq, ← hτ_add r]
        have he_τ := hpt_east_iter (runEndOffset (ep (τ r))) (entry_c (τ r))
        rw [← (hrun_spec _ (hep_in (τ r))).2.2.2.1 _ le_rfl] at he_τ
        change pt f (exit_c (τ r)) = _ at he_τ
        have hlen_eq : runEndOffset (ep (τ r)) = runEndOffset (ep r) := by
          have := (hτ_len_exit r).1; dsimp only [len_f] at this; omega
        rw [hlen_eq] at he_τ
        have h_sh : pt f (exit_c (τ r)) = pt f (south h (west (exit_c r))) := by
          rw [(hτ_len_exit r).2]
        have he_r := hpt_east_iter (runEndOffset (ep r)) (entry_c r)
        rw [← (hrun_spec _ (hep_in r)).2.2.2.1 _ le_rfl] at he_r
        change pt f (exit_c r) = _ at he_r
        have hsw : pt f (south h (west (exit_c r))) =
            f ((entry_c r).1.val + 1) ((entry_c r).2.val + (runEndOffset (ep r) : ℤ) - 1) := by
          have hl : (exit_c r).1 = (entry_c r).1 := by
            have := (hrun_spec _ (hep_in r)).2.2.2.1 _ le_rfl
            change exit_c r = _ at this; rw [this, heast_val]
          have hdiv := R.eq.mp (show f (entry_c r).1.val (exit_c r).2.val =
              f (entry_c r).1.val ((entry_c r).2.val + (runEndOffset (ep r) : ℤ)) by
            have : pt f (exit_c r) = f (entry_c r).1.val ((entry_c r).2.val + (runEndOffset (ep r) : ℤ)) := he_r
            simpa [pt, hl] using this)
          have hshift_r : f (exit_c r).1.val ((exit_c r).2.val - 1) =
              f (entry_c r).1.val ((entry_c r).2.val + (runEndOffset (ep r) : ℤ) - 1) := by
            rw [hl]; exact R.eq.mpr (by obtain ⟨m, hm⟩ := hdiv; exact ⟨m, by linarith⟩)
          rw [pt_south R]
          exact (R.next (pt_west R (exit_c r)) 1).trans (R.next hshift_r 1)
        simpa [len_f] using he_τ.symm.trans (h_sh.trans hsw)
      step_a r := by
        have he_r := hpt_east_iter (runEndOffset (ep r)) (entry_c r)
        rw [← (hrun_spec _ (hep_in r)).2.2.2.1 _ le_rfl] at he_r
        change pt f (exit_c r) = _ at he_r
        have h1 : pt f (east (exit_c r)) = f (entry_c r).1.val ((entry_c r).2.val + (len_f r : ℤ)) := by
          have hl : (exit_c r).1 = (entry_c r).1 := by
            have := (hrun_spec _ (hep_in r)).2.2.2.1 _ le_rfl
            change exit_c r = _ at this; rw [this, heast_val]
          rw [pt_east R, hl]
          have := R.eq.mp (by simpa [pt, hl] using he_r)
          rw [show (entry_c r).2.val + (len_f r : ℤ) =
            (entry_c r).2.val + (runEndOffset (ep r) : ℤ) + 1 by dsimp only [len_f]; push_cast; ring]
          exact R.eq.mpr (by obtain ⟨m, hm⟩ := this; exact ⟨m, by linarith⟩)
        rw [← h1, hstep_a_coord r]; rfl }

/-- **Theorem 2 (no bad pattern, `d ≥ 2`)**: every `GoodCycle R` (`d ≥ 2`) with `L > d` rungs
(no parallel gap, no box, no staple) is linked, never above `level L`, to a Hamiltonian path with
`L - 2` rungs whose ends are at most `2` lines apart. -/
theorem theorem1_no_bad_lowers (hd : 2 ≤ d) {L : ℕ} (hL : rungCount C = L)
    (hL_gt : d < L)
    (hno_one : ∀ p : Coord d N, ¬ ((C.prv p = north h p ∨ C.prv p = south h p) ∧
      (C.nxt p = north h p ∨ C.nxt p = south h p))) :
    ∃ l₀ l', BoundedLinked G R.level L l₀ l' ∧
      rungs D l' = L - 2 ∧
      (∃ hne : l' ≠ [], lineDist d (R.line (l'.head hne)) (R.line (l'.getLast hne)) ≤ 2) := by
  have : NeZero (d * N) := ⟨Nat.mul_ne_zero (Nat.ne_of_gt R.pos) (by have := R.three; omega)⟩
  have hL_pos : 0 < L := by omega
  have hex : ∃ k : ZMod (d * N), C.cyc (k + 1) = south h (C.cyc k) ∨ C.cyc (k + 1) = north h (C.cyc k) := by
    classical
    have hL' : (Finset.univ.filter fun k : ZMod (d * N) =>
        ¬ D.Adj (pt f (C.cyc k)) (pt f (C.cyc (k + 1)))).card = L := by
      simpa [rungCount] using hL
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by rw [hL']; exact hL_pos)
    rw [Finset.mem_filter] at hk
    refine ⟨k, ?_⟩
    rcases C.step_adj k with h1 | h1 | h1 | h1
    · exfalso; exact hk.2 (by rw [h1]; exact adj_rail_east R _)
    · exfalso; exact hk.2 (by rw [h1]; exact adj_rail_west R _)
    · exact .inl h1
    · exact .inr h1
  -- Reduce to all rungs going `south h` by reversing `C` if needed.
  suffices hmain : ∀ (C' : GoodCycle R), rungCount C' = L →
      (∀ k : ZMod (d * N), C'.cyc (k + 1) ≠ north h (C'.cyc k)) →
      (∀ p : Coord d N, ¬ (C'.prv p = north h p ∧ C'.nxt p = south h p)) →
      ∃ l₀ l', BoundedLinked G R.level L l₀ l' ∧
        rungs D l' = L - 2 ∧
        (∃ hne : l' ≠ [], lineDist d (R.line (l'.head hne)) (R.line (l'.getLast hne)) ≤ 2) by
    rcases C.one_direction_of_no_bad hex with hdown | hup
    · exact hmain C hL hdown fun p hp => hno_one p ⟨.inl hp.1, .inr hp.2⟩
    · have hLr : rungCount C.rev = L := by
        classical
        unfold rungCount at hL ⊢
        rw [← hL]
        refine Finset.card_bij (fun k _ => -(k + 1)) ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          rw [show -(k + 1) + 1 = -k by ring]; rwa [D.adj_comm]
        · intro a _ b _ hab; linear_combination -hab
        · intro k hk; refine ⟨-(k + 1), ?_, by ring⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          change ¬ D.Adj (pt f (C.cyc (- -(k + 1)))) (pt f (C.cyc (-(-(k + 1) + 1))))
          rw [neg_neg, show -(-(k + 1) + 1) = k by ring]; rwa [D.adj_comm]
      have hdown_r : ∀ k : ZMod (d * N), C.rev.cyc (k + 1) ≠ north h (C.rev.cyc k) := fun k hk => by
        change C.cyc (-(k + 1)) = north h (C.cyc (-k)) at hk
        have := congrArg (south h) hk; rw [south_north R] at this
        have hbad := hup (-(k + 1)); rw [show -(k + 1) + 1 = -k by ring] at hbad
        exact hbad this.symm
      exact hmain C.rev hLr hdown_r fun p hp => by
        have hprv_r : C.rev.prv p = C.nxt p := by
          unfold GoodCycle.prv GoodCycle.nxt
          have hpos : C.rev.pos p = -C.pos p := by
            have hc : C.rev.cyc (-C.pos p) = p := by
              change C.cyc (- -C.pos p) = p; rw [neg_neg, C.cyc_pos]
            have h1 := C.rev.pos_cyc (-C.pos p); rwa [hc] at h1
          rw [hpos]; change C.cyc (-(-C.pos p - 1)) = _; congr 1; ring
        have hnxt_r : C.rev.nxt p = C.prv p := by
          unfold GoodCycle.prv GoodCycle.nxt
          have hpos : C.rev.pos p = -C.pos p := by
            have hc : C.rev.cyc (-C.pos p) = p := by
              change C.cyc (- -C.pos p) = p; rw [neg_neg, C.cyc_pos]
            have h1 := C.rev.pos_cyc (-C.pos p); rwa [hc] at h1
          rw [hpos]; change C.cyc (-(-C.pos p + 1)) = _; congr 1; ring
        exact hno_one p ⟨.inr (hnxt_r ▸ hp.2), .inl (hprv_r ▸ hp.1)⟩
  intro C' hL' hdown' hno_one'
  have hno_north : ∀ p : Coord d N, C'.nxt p ≠ north h p := fun p hp => by
    have := hdown' (C'.pos p); rw [C'.cyc_pos] at this
    exact this (by simpa [GoodCycle.nxt] using hp)
  have hno_from_south : ∀ p : Coord d N, C'.prv p ≠ south h p := fun p hp => by
    have := (C'.nxt_eq_iff (south h p) p).mpr hp
    exact hno_north (south h p) (this.trans (north_south R p).symm)
  have hnxt_ews : ∀ p : Coord d N, C'.nxt p = east p ∨ C'.nxt p = west p ∨ C'.nxt p = south h p := by
    intro p; have h1 := C'.step_adj (C'.pos p); rw [C'.cyc_pos] at h1
    rcases h1 with h1 | h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr h1)
    · exact absurd h1 (hno_north p)
  -- Helper: on any line, if one vertex goes `east`, every vertex goes `east` or `south`.
  have hline_all_east : ∀ p₀ : Coord d N, C'.nxt p₀ = east p₀ →
      ∀ p : Coord d N, p.1 = p₀.1 → C'.nxt p = east p ∨ C'.nxt p = south h p := by
    have hstep_e : ∀ p : Coord d N,
        (C'.nxt p = east p ∨ (C'.prv p = west p ∧ C'.nxt p = south h p)) →
        C'.nxt (east p) = east (east p) ∨ (C'.prv (east p) = west (east p) ∧ C'.nxt (east p) = south h (east p)) := by
      intro p hp
      rcases hp with he | ⟨hpw, hps⟩
      · have hep_in : C'.prv (east p) = west (east p) := by
          rw [west_east R]; exact (C'.nxt_eq_iff p (east p)).mp he
        rcases hnxt_ews (east p) with hok | hbad | hok
        · exact .inl hok
        · exfalso; rw [west_east R] at hbad
          exact C'.nxt_ne_prv (east p) (hbad.trans (by rwa [west_east R] at hep_in : C'.prv (east p) = p).symm)
        · exact .inr ⟨hep_in, hok⟩
      · have hgap : ¬ C'.used p (east p) := fun hu => by
          rcases hu with h1 | h1
          · rw [hps] at h1; exact (C'.four_distinct p).2.1 h1.symm
          · rw [hpw] at h1; exact (C'.four_distinct p).1 h1.symm
        have hep_in : C'.prv (east p) = north h (east p) := C'.gap_dir_agree_down hgap hps
        rcases hnxt_ews (east p) with hok | hbad | hok
        · exact .inl hok
        · exfalso; rw [west_east R] at hbad
          have := (C'.nxt_eq_iff (east p) p).mp hbad
          exact hgap (.inr this)
        · exfalso; exact hno_one' (east p) ⟨hep_in, hok⟩
    intro p₀ hp₀ p hp
    have heast_val : ∀ t (q : Coord d N),
        east^[t] q = (q.1, ⟨(q.2.val + t) % N, Nat.mod_lt _ (by have := R.three; omega)⟩) := by
      intro t q; induction t with
      | zero => simp [Nat.mod_eq_of_lt q.2.isLt]
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih]; unfold east; simp only [Prod.mk.injEq, true_and]
        apply Fin.ext; dsimp only; rw [Nat.mod_add_mod]; exact congrArg (· % N) (by omega)
    have hiter : ∀ t : ℕ, C'.nxt (east^[t] p₀) = east (east^[t] p₀) ∨
        (C'.prv (east^[t] p₀) = west (east^[t] p₀) ∧ C'.nxt (east^[t] p₀) = south h (east^[t] p₀)) := fun t => by
      induction t with
      | zero => exact .inl hp₀
      | succ t ih => rw [Function.iterate_succ_apply']; exact hstep_e _ ih
    set t := (p.2.val + N - p₀.2.val) % N
    have hpt : east^[t] p₀ = p := by
      rw [heast_val]; apply Prod.ext
      · exact hp.symm
      · apply Fin.ext; dsimp only
        have := p.2.isLt; have := p₀.2.isLt
        rw [Nat.add_mod_mod, show p₀.2.val + (p.2.val + N - p₀.2.val) = p.2.val + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt p.2.isLt]
    rw [← hpt]
    rcases hiter t with h1 | ⟨_, h2⟩
    · exact .inl h1
    · exact .inr h2
  -- Mirror: on any line, if one vertex goes `west`, every vertex goes `west` or `south`.
  have hline_all_west : ∀ p₀ : Coord d N, C'.nxt p₀ = west p₀ →
      ∀ p : Coord d N, p.1 = p₀.1 → C'.nxt p = west p ∨ C'.nxt p = south h p := by
    have hstep_w : ∀ p : Coord d N,
        (C'.nxt p = west p ∨ (C'.prv p = east p ∧ C'.nxt p = south h p)) →
        C'.nxt (west p) = west (west p) ∨ (C'.prv (west p) = east (west p) ∧ C'.nxt (west p) = south h (west p)) := by
      intro p hp
      rcases hp with hw | ⟨hpe, hps⟩
      · have hwp_in : C'.prv (west p) = east (west p) := by
          rw [east_west R]; exact (C'.nxt_eq_iff p (west p)).mp hw
        rcases hnxt_ews (west p) with hbad | hok | hok
        · exfalso; rw [east_west R] at hbad
          exact C'.nxt_ne_prv (west p) (hbad.trans (by rwa [east_west R] at hwp_in : C'.prv (west p) = p).symm)
        · exact .inl hok
        · exact .inr ⟨hwp_in, hok⟩
      · have hgap : ¬ C'.used (west p) p := fun hu => by
          rw [C'.used_symm] at hu; rcases hu with h1 | h1
          · rw [hps] at h1; exact (C'.four_distinct p).2.2.2.1 h1.symm
          · rw [hpe] at h1; exact (C'.four_distinct p).1 h1
        have hwp_in : C'.prv (west p) = north h (west p) := by
          have hstep := C'.step_adj (C'.pos (west p) - 1)
          rw [show C'.pos (west p) - 1 + 1 = C'.pos (west p) by ring, C'.cyc_pos] at hstep
          rcases hstep with h1 | h1 | h1 | h1
          · exfalso
            have hpw_w : C'.prv (west p) = west (west p) := by
              have := congrArg west h1; rw [west_east R] at this; exact this.symm
            rcases hnxt_ews (west p) with hbad | hbad | hbad
            · rw [east_west R] at hbad; exact hgap (.inl hbad)
            · exact C'.nxt_ne_prv (west p) (hbad.trans hpw_w.symm)
            · have hnp := C'.no_parallel (west p) (fun k hk => hgap ((C'.used_iff_exists (west p) p).mpr (by
                have hk' : (C'.cyc k = west p ∧ C'.cyc (k + 1) = east (west p)) ∨
                    (C'.cyc k = east (west p) ∧ C'.cyc (k + 1) = west p) := hk
                rw [east_west R] at hk'; exact ⟨k, hk'⟩)))
              rcases hnp with ha | hb
              · exact ha fun k hk => by
                  have hk' : k = C'.pos (west p) := (C'.pos_cyc k).symm.trans (congrArg C'.pos hk)
                  rw [hk']; exact .inl hbad
              · exact hb fun k hk => by
                  have hk' : k = C'.pos p := (C'.pos_cyc k).symm.trans (congrArg C'.pos (by rwa [east_west R] at hk))
                  rw [hk', east_west R]; exact .inl hps
          · exfalso
            have hpw_e : C'.prv (west p) = p := by
              have h1' := congrArg east h1; rw [east_west R, east_west R] at h1'; exact h1'.symm
            exact hgap (.inr hpw_e)
          · have := congrArg (north h) h1; rw [north_south R] at this; exact this.symm
          · exfalso; exact hno_from_south (west p) (by have := congrArg (south h) h1; rw [south_north R] at this; exact this.symm)
        rcases hnxt_ews (west p) with hbad | hok | hok
        · exfalso; rw [east_west R] at hbad
          have := (C'.nxt_eq_iff (west p) p).mp hbad
          exact hgap (.inl hbad)
        · exact .inl hok
        · exfalso; exact hno_one' (west p) ⟨hwp_in, hok⟩
    intro p₀ hp₀ p hp
    have hwest_val : ∀ t (q : Coord d N),
        west^[t] q = (q.1, ⟨(q.2.val + t * (N - 1)) % N, Nat.mod_lt _ (by have := R.three; omega)⟩) := by
      intro t q; induction t with
      | zero => simp [Nat.mod_eq_of_lt q.2.isLt]
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih]; unfold west; simp only [Prod.mk.injEq, true_and]
        apply Fin.ext; dsimp only
        rw [show (q.2.val + t * (N - 1)) % N + N - 1 = (q.2.val + t * (N - 1)) % N + (N - 1) by
          have := R.three; omega, Nat.mod_add_mod]
        exact congrArg (· % N) (by ring)
    have hiter : ∀ t : ℕ, C'.nxt (west^[t] p₀) = west (west^[t] p₀) ∨
        (C'.prv (west^[t] p₀) = east (west^[t] p₀) ∧ C'.nxt (west^[t] p₀) = south h (west^[t] p₀)) := fun t => by
      induction t with
      | zero => exact .inl hp₀
      | succ t ih => rw [Function.iterate_succ_apply']; exact hstep_w _ ih
    set t := (p₀.2.val + N - p.2.val) % N
    have hpt : west^[t] p₀ = p := by
      rw [hwest_val]; apply Prod.ext
      · exact hp.symm
      · apply Fin.ext; dsimp only
        have hp_lt := p.2.isLt; have hp0_lt := p₀.2.isLt; have hN3 := R.three
        have hmul : (p₀.2.val + t * (N - 1) : ℤ) ≡ (p.2.val : ℤ) [ZMOD (N : ℤ)] := by
          have ht_z : (t : ℤ) ≡ (p₀.2.val : ℤ) - (p.2.val : ℤ) [ZMOD (N : ℤ)] := by
            change (((p₀.2.val + N - p.2.val) % N : ℕ) : ℤ) ≡ _ [ZMOD _]
            rw [Int.ModEq, Int.natCast_emod,
              show ((p₀.2.val + N - p.2.val : ℕ) : ℤ) = ((p₀.2.val : ℤ) - p.2.val) + N by omega,
              Int.add_emod_right, Int.emod_emod]
          have : (p₀.2.val : ℤ) + t * (N - 1) ≡ p₀.2.val + (p₀.2.val - p.2.val) * (-1) [ZMOD (N : ℤ)] := by
            refine Int.ModEq.add rfl (Int.ModEq.mul ht_z ?_)
            rw [Int.ModEq, show (N : ℤ) - 1 = (-1) + N by ring, Int.add_emod_right]
          exact this.trans (by ring_nf; rfl)
        have hmod : (((p₀.2.val + t * (N - 1)) % N : ℕ) : ℤ) = (p.2.val : ℤ) := by
          have h1 : (((p₀.2.val + t * (N - 1)) % N : ℕ) : ℤ) = ((p₀.2.val + t * (N - 1) : ℕ) : ℤ) % N := by
            rw [Int.natCast_emod]
          rw [h1, show ((p₀.2.val + t * (N - 1) : ℕ) : ℤ) = (p₀.2.val : ℤ) + t * (N - 1) by
            push_cast [show 1 ≤ N by omega]; rfl]
          rw [hmul, Int.emod_eq_of_lt (by omega) (by omega)]
        exact_mod_cast hmod
    rw [← hpt]
    rcases hiter t with h1 | ⟨_, h2⟩
    · exact .inl h1
    · exact .inr h2
  have hline_dir : ∀ i : Fin d,
      (∀ p : Coord d N, p.1 = i → C'.nxt p = east p ∨ C'.nxt p = south h p) ∨
      (∀ p : Coord d N, p.1 = i → C'.nxt p = west p ∨ C'.nxt p = south h p) := by
    intro i
    -- Every line has at least one non-exit vertex (since `hno_one'` forbids a line of 1-note runs,
    -- or simply `N ≥ 3` and exits can't fill all of line `i` without violating `no_parallel`!).
    have hex_rail : ∃ p : Coord d N, p.1 = i ∧ (C'.nxt p = east p ∨ C'.nxt p = west p) := by
      by_contra hall; push Not at hall
      have h0 : C'.nxt (i, ⟨0, by have := R.three; omega⟩) = south h (i, ⟨0, by have := R.three; omega⟩) := by
        rcases hnxt_ews (i, ⟨0, by have := R.three; omega⟩) with h1 | h1 | h1
        · exact absurd h1 (hall _ rfl).1
        · exact absurd h1 (hall _ rfl).2
        · exact h1
      have h1 : C'.nxt (east (i, ⟨0, by have := R.three; omega⟩)) =
          south h (east (i, ⟨0, by have := R.three; omega⟩)) := by
        rcases hnxt_ews (east (i, ⟨0, by have := R.three; omega⟩)) with h2 | h2 | h2
        · exact absurd h2 (hall _ (by simp [east])).1
        · exact absurd h2 (hall _ (by simp [east])).2
        · exact h2
      have hgap : ¬ C'.used (i, ⟨0, by have := R.three; omega⟩)
          (east (i, ⟨0, by have := R.three; omega⟩)) := fun hu => by
        rcases hu with ha | ha
        · rw [h0] at ha; exact (C'.four_distinct _).2.1 ha.symm
        · rw [show (i, ⟨0, by have := R.three; omega⟩) =
            west (east (i, ⟨0, by have := R.three; omega⟩)) by simp [west_east R]] at ha
          have := (C'.nxt_eq_iff (east (i, ⟨0, by have := R.three; omega⟩))
            (west (east (i, ⟨0, by have := R.three; omega⟩)))).mpr (by simpa [west_east R] using ha)
          rw [h1] at this; exact (C'.four_distinct _).2.2.2.1 this.symm
      have hnp := C'.no_parallel (i, ⟨0, by have := R.three; omega⟩)
        (fun k hk => hgap ((C'.used_iff_exists _ _).mpr ⟨k, hk⟩))
      rcases hnp with ha | hb
      · apply ha; intro k hk
        have : k = C'.pos (i, ⟨0, by have := R.three; omega⟩) :=
          (C'.pos_cyc k).symm.trans (congrArg C'.pos hk)
        subst this; exact .inl h0
      · apply hb; intro k hk
        have : k = C'.pos (east (i, ⟨0, by have := R.three; omega⟩)) :=
          (C'.pos_cyc k).symm.trans (congrArg C'.pos hk)
        subst this; exact .inl h1
    obtain ⟨p₀, hp₀_i, hp₀_dir⟩ := hex_rail
    rcases hp₀_dir with he | hw
    · left; intro p hp; exact hline_all_east p₀ he p (hp.trans hp₀_i.symm)
    · right; intro p hp; exact hline_all_west p₀ hw p (hp.trans hp₀_i.symm)
  -- Every line has the same number of exits (so `e(i) * d = L > d`, hence `e(i) ≥ 2`).
  have hex_count_eq : ∀ i : Fin d,
      (Finset.univ.filter fun p : Coord d N => p.1 = i ∧ C'.nxt p = south h p).card =
      (Finset.univ.filter fun p : Coord d N => p.1 = (south h (i, ⟨0, by have := R.three; omega⟩)).1 ∧
        C'.nxt p = south h p).card := by
    intro i
    set j : Fin d := (south h (i, ⟨0, by have := R.three; omega⟩)).1
    have hcard_in : (Finset.univ.filter fun p : Coord d N => p.1 = i ∧ C'.nxt p = south h p).card =
        (Finset.univ.filter fun q : Coord d N => q.1 = j ∧ C'.prv q = north h q).card := by
      refine Finset.card_bij (fun p _ => south h p) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        refine ⟨?_, ?_⟩
        · dsimp only [j]; unfold south
          by_cases ha : i.val + 1 < d <;> simp [ha, hp.1]
        · rw [north_south R]; exact (C'.nxt_eq_iff p (south h p)).mp hp.2
      · intro a _ b _ hab; have := congrArg (north h) hab; rwa [north_south R, north_south R] at this
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨north h q, ?_, south_north R q⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, by
          have := (C'.nxt_eq_iff (north h q) q).mpr hq.2
          exact this.trans (south_north R q).symm⟩
        have hj_eq : q.1 = (south h (i, ⟨0, by have := R.three; omega⟩)).1 := hq.1
        by_cases hq1 : 0 < q.1.val <;> by_cases hi1 : i.val + 1 < d <;>
          simp only [north, south, hq1, hi1, ↓reduceDIte] at hj_eq ⊢
        · apply Fin.ext; have := congrArg Fin.val hj_eq; dsimp only at this ⊢; omega
        · have := congrArg Fin.val hj_eq; dsimp only at this; have := q.1.isLt; omega
        · have := congrArg Fin.val hj_eq; dsimp only at this; have := i.isLt; omega
        · apply Fin.ext; dsimp only; have := i.isLt; omega
    rw [hcard_in]
    -- On line `j`, entries from `north` equal exits to `south` (subtract internal rail edges from `N`).
    have hcard_eq_total : ∀ (P : Coord d N → Prop) [DecidablePred P],
        (Finset.univ.filter fun q : Coord d N => q.1 = j ∧ P q).card +
        (Finset.univ.filter fun q : Coord d N => q.1 = j ∧ ¬ P q).card = N := fun P _ => by
      rw [← Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro q h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact h2.2 h1.2)]
      have hset : (Finset.univ.filter fun q : Coord d N => q.1 = j ∧ P q) ∪
          (Finset.univ.filter fun q : Coord d N => q.1 = j ∧ ¬ P q) =
          Finset.univ.filter fun q : Coord d N => q.1 = j := by
        ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hset]
      have hbij : (Finset.univ.filter fun q : Coord d N => q.1 = j).card = (Finset.univ : Finset (Fin N)).card := by
        refine Finset.card_bij (fun q _ => q.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Prod.ext (ha.trans hb.symm) hab
        · intro c _; exact ⟨(j, c), by simp, rfl⟩
      simpa [Fintype.card_fin] using hbij
    rcases hline_dir j with hj_e | hj_w
    · have hrail_eq : (Finset.univ.filter fun q : Coord d N => q.1 = j ∧ ¬ C'.prv q = north h q).card =
          (Finset.univ.filter fun q : Coord d N => q.1 = j ∧ ¬ C'.nxt q = south h q).card := by
        refine Finset.card_bij (fun q _ => west q) ?_ ?_ ?_
        · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          have hqw : C'.prv q = west q := by
            have hstep := C'.step_adj (C'.pos q - 1)
            rw [show C'.pos q - 1 + 1 = C'.pos q by ring, C'.cyc_pos] at hstep
            rcases hstep with h1 | h1 | h1 | h1
            · have := congrArg west h1; rw [west_east R] at this; exact this.symm
            · exfalso
              have he_j : (east q).1 = j := by simpa [east] using hq.1
              have := (C'.nxt_eq_iff (east q) q).mpr (by have := congrArg east h1; rw [east_west R] at this; exact this.symm)
              rcases hj_e _ he_j with h2 | h2
              · rw [h2] at this; exact (C'.he_ne_w (east q)) (this.trans (west_east R q).symm)
              · rw [h2] at this; exact (C'.four_distinct (east q)).2.2.2.1 ((this.trans (west_east R q).symm).symm)
            · exfalso; exact hq.2 (by have := congrArg (north h) h1; rw [north_south R] at this; exact this.symm)
            · exfalso; exact hno_from_south q (by have := congrArg (south h) h1; rw [south_north R] at this; exact this.symm)
          refine ⟨by simpa [west] using hq.1, ?_⟩
          have hnx : C'.nxt (west q) = q := (C'.nxt_eq_iff (west q) q).mpr hqw
          rw [hnx]; exact fun hb => (C'.four_distinct (west q)).2.1 ((east_west R q).trans hb)
        · intro a _ b _ hab; have := congrArg east hab; rwa [east_west R, east_west R] at this
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hpe : C'.nxt p = east p := by rcases hj_e p hp.1 with h1 | h1; exact h1; exact absurd h1 hp.2
          refine ⟨east p, ?_, west_east R p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by simpa [east] using hp.1, ?_⟩
          have hin : C'.prv (east p) = p := (C'.nxt_eq_iff p (east p)).mp hpe
          rw [hin]; exact fun hb => (C'.four_distinct (east p)).2.2.2.2.1 ((west_east R p).trans hb)
      have h1 := hcard_eq_total (fun q => C'.prv q = north h q)
      have h2 := hcard_eq_total (fun q => C'.nxt q = south h q)
      omega
    · have hrail_eq : (Finset.univ.filter fun q : Coord d N => q.1 = j ∧ ¬ C'.prv q = north h q).card =
          (Finset.univ.filter fun q : Coord d N => q.1 = j ∧ ¬ C'.nxt q = south h q).card := by
        refine Finset.card_bij (fun q _ => east q) ?_ ?_ ?_
        · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          have hqe : C'.prv q = east q := by
            have hstep := C'.step_adj (C'.pos q - 1)
            rw [show C'.pos q - 1 + 1 = C'.pos q by ring, C'.cyc_pos] at hstep
            rcases hstep with h1 | h1 | h1 | h1
            · exfalso
              have hw_j : (west q).1 = j := by simpa [west] using hq.1
              have := (C'.nxt_eq_iff (west q) q).mpr (by have := congrArg west h1; rw [west_east R] at this; exact this.symm)
              rcases hj_w _ hw_j with h2 | h2
              · rw [h2] at this; exact (C'.he_ne_w (west q)) ((this.trans (east_west R q).symm).symm)
              · rw [h2] at this; exact (C'.four_distinct (west q)).2.1 ((this.trans (east_west R q).symm).symm)
            · have h1' := congrArg east h1
              rw [east_west R (C'.cyc (C'.pos q - 1))] at h1'; exact h1'.symm
            · exfalso; exact hq.2 (by have := congrArg (north h) h1; rw [north_south R] at this; exact this.symm)
            · exfalso; exact hno_from_south q (by have := congrArg (south h) h1; rw [south_north R] at this; exact this.symm)
          refine ⟨by simpa [east] using hq.1, ?_⟩
          have hnx : C'.nxt (east q) = q := (C'.nxt_eq_iff (east q) q).mpr hqe
          rw [hnx]; exact fun hb => (C'.four_distinct (east q)).2.2.2.1 ((west_east R q).trans hb)
        · intro a _ b _ hab; have := congrArg west hab; rwa [west_east R, west_east R] at this
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hpw : C'.nxt p = west p := by rcases hj_w p hp.1 with h1 | h1; exact h1; exact absurd h1 hp.2
          refine ⟨west p, ?_, east_west R p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by simpa [west] using hp.1, ?_⟩
          have hin : C'.prv (west p) = p := (C'.nxt_eq_iff p (west p)).mp hpw
          rw [hin]; exact fun hb => (C'.four_distinct (west p)).2.2.1 ((east_west R p).trans hb)
      have h1 := hcard_eq_total (fun q => C'.prv q = north h q)
      have h2 := hcard_eq_total (fun q => C'.nxt q = south h q)
      omega
  have htwo_exits : ∀ i : Fin d, ∃ p₁ p₂ : Coord d N,
      p₁.1 = i ∧ p₂.1 = i ∧ p₁ ≠ p₂ ∧ C'.nxt p₁ = south h p₁ ∧ C'.nxt p₂ = south h p₂ := by
    intro i
    have hall_eq : ∀ j : Fin d,
        (Finset.univ.filter fun p : Coord d N => p.1 = j ∧ C'.nxt p = south h p).card =
        (Finset.univ.filter fun p : Coord d N => p.1 = i ∧ C'.nxt p = south h p).card := by
      let stepL : Fin d → Fin d := fun l => (south h (l, ⟨0, by have := R.three; omega⟩)).1
      have hiter_eq : ∀ (t : ℕ),
          (Finset.univ.filter fun p : Coord d N => p.1 = stepL^[t] i ∧ C'.nxt p = south h p).card =
          (Finset.univ.filter fun p : Coord d N => p.1 = i ∧ C'.nxt p = south h p).card := fun t => by
        induction t with
        | zero => rfl
        | succ t ih => rw [Function.iterate_succ_apply', ← hex_count_eq, ih]
      have hiter_val : ∀ (t : ℕ), (stepL^[t] i).val = (i.val + t) % d := fun t => by
        induction t with
        | zero => simp [Nat.mod_eq_of_lt i.isLt]
        | succ t ih =>
          rw [Function.iterate_succ_apply']
          have hlt_s := (stepL^[t] i).isLt
          have hmod_lt : (i.val + t) % d < d := Nat.mod_lt _ R.pos
          dsimp only [stepL, south]
          split_ifs with ha
          · change (stepL^[t] i).val + 1 = _; rw [ih]
            have h1 : (i.val + t) % d + 1 < d := by rwa [← ih]
            rw [← Nat.mod_eq_of_lt h1, Nat.mod_add_mod, add_assoc]
          · change 0 = _
            have h1 : (i.val + t) % d + 1 = d := by
              have : ¬ (stepL^[t] i).val + 1 < d := ha
              rw [ih] at this; omega
            have hdvd : d ∣ i.val + (t + 1) := by
              have := Nat.div_add_mod (i.val + t) d
              exact ⟨(i.val + t) / d + 1, by linarith⟩
            exact (Nat.mod_eq_zero_of_dvd hdvd).symm
      intro j
      set t := (j.val + d - i.val) % d
      have ht : stepL^[t] i = j := by
        apply Fin.ext; rw [hiter_val]
        have := j.isLt; have := i.isLt
        rw [Nat.add_mod_mod, show i.val + (j.val + d - i.val) = j.val + d by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      rw [← ht]; exact hiter_eq t
    have hsum : ∑ j : Fin d, (Finset.univ.filter fun p : Coord d N => p.1 = j ∧ C'.nxt p = south h p).card = L := by
      classical
      have hL_f : (Finset.univ.filter fun k : ZMod (d * N) =>
          ¬ D.Adj (pt f (C'.cyc k)) (pt f (C'.cyc (k + 1)))).card = L := by
        simpa [rungCount] using hL'
      rw [← hL_f]
      have h1 : (Finset.univ.filter fun k : ZMod (d * N) =>
          ¬ D.Adj (pt f (C'.cyc k)) (pt f (C'.cyc (k + 1)))).card =
          (Finset.univ.filter fun p : Coord d N => C'.nxt p = south h p).card := by
        refine Finset.card_bij (fun k _ => C'.cyc k) ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          rcases hnxt_ews (C'.cyc k) with h1 | h1 | h1
          · exfalso; apply hk; unfold GoodCycle.nxt at h1; rw [C'.pos_cyc] at h1
            rw [h1]; exact adj_rail_east R _
          · exfalso; apply hk; unfold GoodCycle.nxt at h1; rw [C'.pos_cyc] at h1
            rw [h1]; exact adj_rail_west R _
          · exact h1
        · intro a _ b _ hab; exact (Equiv.ofBijective C'.cyc C'.cyc_bij).injective hab
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine ⟨C'.pos p, ?_, C'.cyc_pos p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          unfold GoodCycle.nxt at hp; rw [hp, C'.cyc_pos]; exact (adj_rung_south R hd _).2
      rw [h1, ← Finset.card_biUnion (by
        intro a _ b _ hab
        change _root_.Disjoint _ _
        rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact hab (hp1.1.symm.trans hp2.1))]
      refine congrArg Finset.card (Finset.ext fun p => ?_)
      simp
    simp only [hall_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have hge2 : 2 ≤ (Finset.univ.filter fun p : Coord d N => p.1 = i ∧ C'.nxt p = south h p).card := by
      by_contra hlt; have : (Finset.univ.filter fun p : Coord d N => p.1 = i ∧ C'.nxt p = south h p).card ≤ 1 := by omega
      nlinarith
    obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_succ_le hge2)
    rw [Finset.mem_filter] at hp₁ hp₂
    exact ⟨p₁, p₂, hp₁.2.1, hp₂.2.1, hne, hp₁.2.2, hp₂.2.2⟩
  -- Case split on whether all lines read `east`, all read `west`, or two neighbouring lines disagree.
  by_cases hall_e : ∀ i : Fin d, ∀ p : Coord d N, p.1 = i → C'.nxt p = east p ∨ C'.nxt p = south h p
  · let U := all_east_south_to_UniformRow C' hd hL' hL_gt
      (fun k => by
        have := hall_e (C'.cyc k).1 (C'.cyc k) rfl
        unfold GoodCycle.nxt at this; rwa [C'.pos_cyc] at this)
      hno_one'
    exact U.uniform_lowers hd
  · by_cases hall_w : ∀ i : Fin d, ∀ p : Coord d N, p.1 = i → C'.nxt p = west p ∨ C'.nxt p = south h p
    · -- Flip horizontal direction using `R.flip` and apply `all_east_south_to_UniformRow`!
      let flipC : Coord d N → Coord d N := fun p =>
        (p.1, ⟨(N - p.2.val) % N, Nat.mod_lt _ (by have := R.three; omega)⟩)
      have hflip_invol : Function.Involutive flipC := fun ⟨i, c⟩ => by
        dsimp only [flipC]; refine Prod.ext rfl (Fin.ext ?_); dsimp only
        by_cases hc : c.val = 0
        · simp [hc]
        · have hlt := c.isLt
          rw [Nat.mod_eq_of_lt (by omega : N - c.val < N), show N - (N - c.val) = c.val by omega,
            Nat.mod_eq_of_lt hlt]
      have hflip_pt : ∀ p : Coord d N, pt (fun i s => f i (-s)) (flipC p) = pt f p := fun ⟨i, c⟩ => by
        unfold pt flipC; dsimp only; rw [R.eq]
        by_cases hc : c.val = 0
        · simp [hc]
        · have hlt := c.isLt
          rw [Nat.mod_eq_of_lt (by omega : N - c.val < N)]
          exact ⟨-1, by omega⟩
      have hflip_east : ∀ p : Coord d N, flipC (west p) = east (flipC p) := fun p =>
        (pt_bijective R.flip).1 (by
          rw [hflip_pt, pt_west R, pt_east R.flip]
          have hp := hflip_pt p; unfold pt at hp; dsimp only at hp
          have h1 : (flipC p).1 = p.1 := rfl; rw [h1] at hp ⊢
          exact R.eq.mpr (by obtain ⟨m, hm⟩ := R.eq.mp hp; exact ⟨-m, by linarith⟩))
      have hflip_west : ∀ p : Coord d N, flipC (east p) = west (flipC p) := fun p => by
        have := hflip_east (east p); rw [west_east R] at this
        have := congrArg (fun q => west q) this; rw [west_east R] at this; exact this.symm
      have hflip_south : ∀ p : Coord d N, flipC (south h p) = south (-h) (flipC p) := fun p =>
        (pt_bijective R.flip).1 (by
          rw [hflip_pt, pt_south R, pt_south R.flip]
          exact (R.next (hflip_pt p) 1).symm)
      have hflip_north : ∀ p : Coord d N, flipC (north h p) = north (-h) (flipC p) := fun p => by
        have h1 := hflip_south (north h p); rw [south_north R] at h1
        have := congrArg (north (-h)) h1; rw [north_south R.flip] at this; exact this.symm
      have hflip_south' : ∀ p : Coord d N, flipC (south (-h) p) = south h (flipC p) := fun p => by
        have := congrArg flipC (hflip_south (flipC p))
        rw [hflip_invol, hflip_invol] at this; exact this.symm
      have hflip_north' : ∀ p : Coord d N, flipC (north (-h) p) = north h (flipC p) := fun p => by
        have := congrArg flipC (hflip_north (flipC p))
        rw [hflip_invol, hflip_invol] at this; exact this.symm
      have hcycf : ∀ (k : ZMod (d * N)) (q : Coord d N), flipC (C'.cyc k) = q ↔ C'.cyc k = flipC q :=
        fun k q => ⟨fun h' => by have := congrArg flipC h'; rwa [hflip_invol] at this,
          fun h' => by rw [h', hflip_invol]⟩
      let Cf : GoodCycle R.flip :=
        { hrung := fun p => by
            have := C'.hrung (flipC p)
            rwa [← hflip_pt (flipC p), hflip_invol p, ← hflip_pt (south h (flipC p)), hflip_south, hflip_invol] at this
          hnr := fun p => by
            have := C'.hnr (flipC p)
            rwa [← hflip_pt (flipC p), hflip_invol p, ← hflip_pt (south h (flipC p)), hflip_south, hflip_invol] at this
          hns := fun p => by
            intro heq; apply C'.hns (flipC p)
            have := congrArg flipC heq; rwa [hflip_south'] at this
          he_ne_w := fun p => by
            intro heq; apply C'.he_ne_w (flipC p)
            have := congrArg flipC heq
            have hfe : flipC (east p) = west (flipC p) := hflip_west p
            have hfw : flipC (west p) = east (flipC p) := hflip_east p
            rw [hfe, hfw] at this; exact this.symm
          hn_ne_s := fun p => by
            intro heq; apply C'.hn_ne_s (flipC p)
            have := congrArg flipC heq; rwa [hflip_north', hflip_south'] at this
          cyc k := flipC (C'.cyc k)
          cyc_bij := hflip_invol.bijective.comp C'.cyc_bij
          step_adj k := by
            rcases C'.step_adj k with h1 | h1 | h1 | h1
            · right; left; rw [h1, hflip_west]
            · left; rw [h1, hflip_east]
            · right; right; left; rw [h1, hflip_south]
            · right; right; right; rw [h1, hflip_north]
          no_parallel p hgap := by
            set p' := west (flipC p)
            have hfp' : flipC p' = east p := by dsimp only [p']; rw [hflip_east, hflip_invol]
            have hep' : east p' = flipC p := by dsimp only [p']; rw [east_west R]
            have hfp_i : flipC (east p) = p' := by rw [← hfp', hflip_invol]
            have hep_i : flipC p = east p' := hep'.symm
            have hgap' : ∀ k, ¬((C'.cyc k = p' ∧ C'.cyc (k + 1) = east p') ∨
                (C'.cyc k = east p' ∧ C'.cyc (k + 1) = p')) := fun k hk => by
              apply hgap k
              simp only [hcycf, hfp_i, hep_i]; exact Or.symm hk
            rcases C'.no_parallel p' hgap' with h1 | h2
            · right; intro hbad; apply h1; intro k hk
              have := hbad k (by rw [hcycf, hfp_i]; exact hk)
              rcases this with hs | hn
              · left; rw [hcycf] at hs; rwa [hflip_south', hfp_i] at hs
              · right; rw [hcycf] at hn; rwa [hflip_north', hfp_i] at hn
            · left; intro hbad; apply h2; intro k hk
              have := hbad k (by rw [hcycf, hep_i]; exact hk)
              rcases this with hs | hn
              · left; rw [hcycf] at hs; rwa [hflip_south', hep_i] at hs
              · right; rw [hcycf] at hn; rwa [hflip_north', hep_i] at hn
          no_parallel_in p hgap := by
            set p' := west (flipC p)
            have hfp' : flipC p' = east p := by dsimp only [p']; rw [hflip_east, hflip_invol]
            have hep' : east p' = flipC p := by dsimp only [p']; rw [east_west R]
            have hfp_i : flipC (east p) = p' := by rw [← hfp', hflip_invol]
            have hep_i : flipC p = east p' := hep'.symm
            have hgap' : ∀ k, ¬((C'.cyc k = p' ∧ C'.cyc (k + 1) = east p') ∨
                (C'.cyc k = east p' ∧ C'.cyc (k + 1) = p')) := fun k hk => by
              apply hgap k
              simp only [hcycf, hfp_i, hep_i]; exact Or.symm hk
            rcases C'.no_parallel_in p' hgap' with h1 | h2
            · right; intro hbad; apply h1; intro k hk
              have := hbad k (by rw [hcycf, hfp_i]; exact hk)
              rcases this with hs | hn
              · left; rw [hcycf] at hs; rwa [hflip_south', hfp_i] at hs
              · right; rw [hcycf] at hn; rwa [hflip_north', hfp_i] at hn
            · left; intro hbad; apply h2; intro k hk
              have := hbad k (by rw [hcycf, hep_i]; exact hk)
              rcases this with hs | hn
              · left; rw [hcycf] at hs; rwa [hflip_south', hep_i] at hs
              · right; rw [hcycf] at hn; rwa [hflip_north', hep_i] at hn
          no_box p h1 h2 := by
            set p' := west (flipC p)
            have hep' : east p' = flipC p := by simp [p', east_west R]
            have hfp' : flipC p' = east p := by dsimp only [p']; rw [hflip_east, hflip_invol]
            have hsp' : flipC (south h p') = east (south (-h) p) := by
              rw [hflip_south, hfp', east_south R.flip]
            have hes' : flipC (east (south h p')) = south (-h) p := by
              rw [hflip_west, hflip_south, hfp', west_south R.flip, west_east R.flip]
            have hfp_i : flipC (east p) = p' := by rw [← hfp', hflip_invol]
            have hep_i : flipC p = east p' := hep'.symm
            have hsp_i : flipC (east (south (-h) p)) = south h p' := by rw [← hsp', hflip_invol]
            have hes_i : flipC (south (-h) p) = east (south h p') := by rw [← hes', hflip_invol]
            have h1' : ∃ k, (C'.cyc k = p' ∧ C'.cyc (k + 1) = south h p') ∨
                (C'.cyc k = south h p' ∧ C'.cyc (k + 1) = p') := by
              obtain ⟨k, hk⟩ := h2; refine ⟨k, ?_⟩
              have hk' : (flipC (C'.cyc k) = east p ∧ flipC (C'.cyc (k + 1)) = east (south (-h) p)) ∨
                  (flipC (C'.cyc k) = east (south (-h) p) ∧ flipC (C'.cyc (k + 1)) = east p) := hk
              simp only [hcycf, hfp_i, hsp_i] at hk'; exact hk'
            have h2' : ∃ k, (C'.cyc k = east p' ∧ C'.cyc (k + 1) = east (south h p')) ∨
                (C'.cyc k = east (south h p') ∧ C'.cyc (k + 1) = east p') := by
              obtain ⟨k, hk⟩ := h1; refine ⟨k, ?_⟩
              have hk' : (flipC (C'.cyc k) = p ∧ flipC (C'.cyc (k + 1)) = south (-h) p) ∨
                  (flipC (C'.cyc k) = south (-h) p ∧ flipC (C'.cyc (k + 1)) = p) := hk
              simp only [hcycf, hep_i, hes_i] at hk'; exact hk'
            rcases C'.no_box p' h1' h2' with ht | hb
            · left; obtain ⟨k, hk⟩ := ht; refine ⟨k, ?_⟩
              simp only [hcycf, hep_i, hfp_i]; exact Or.symm hk
            · right; obtain ⟨k, hk⟩ := hb; refine ⟨k, ?_⟩
              simp only [hcycf, hes_i, hsp_i]; exact Or.symm hk
          no_staple p h1 h2 htop := by
            set p' := west (flipC p)
            have hep' : east p' = flipC p := by simp [p', east_west R]
            have hfp' : flipC p' = east p := by dsimp only [p']; rw [hflip_east, hflip_invol]
            have hsp' : flipC (south h p') = east (south (-h) p) := by
              rw [hflip_south, hfp', east_south R.flip]
            have hes' : flipC (east (south h p')) = south (-h) p := by
              rw [hflip_west, hflip_south, hfp', west_south R.flip, west_east R.flip]
            have hfp_i : flipC (east p) = p' := by rw [← hfp', hflip_invol]
            have hep_i : flipC p = east p' := hep'.symm
            have hsp_i : flipC (east (south (-h) p)) = south h p' := by rw [← hsp', hflip_invol]
            have hes_i : flipC (south (-h) p) = east (south h p') := by rw [← hes', hflip_invol]
            have h1' : ∃ k, (C'.cyc k = p' ∧ C'.cyc (k + 1) = south h p') ∨
                (C'.cyc k = south h p' ∧ C'.cyc (k + 1) = p') := by
              obtain ⟨k, hk⟩ := h2; refine ⟨k, ?_⟩
              have hk' : (flipC (C'.cyc k) = east p ∧ flipC (C'.cyc (k + 1)) = east (south (-h) p)) ∨
                  (flipC (C'.cyc k) = east (south (-h) p) ∧ flipC (C'.cyc (k + 1)) = east p) := hk
              simp only [hcycf, hfp_i, hsp_i] at hk'; exact hk'
            have h2' : ∃ k, (C'.cyc k = east p' ∧ C'.cyc (k + 1) = east (south h p')) ∨
                (C'.cyc k = east (south h p') ∧ C'.cyc (k + 1) = east p') := by
              obtain ⟨k, hk⟩ := h1; refine ⟨k, ?_⟩
              have hk' : (flipC (C'.cyc k) = p ∧ flipC (C'.cyc (k + 1)) = south (-h) p) ∨
                  (flipC (C'.cyc k) = south (-h) p ∧ flipC (C'.cyc (k + 1)) = p) := hk
              simp only [hcycf, hep_i, hes_i] at hk'; exact hk'
            have htop' : ∃ k, (C'.cyc k = p' ∧ C'.cyc (k + 1) = east p') ∨
                (C'.cyc k = east p' ∧ C'.cyc (k + 1) = p') := by
              obtain ⟨k, hk⟩ := htop; refine ⟨k, ?_⟩
              have hk' : (flipC (C'.cyc k) = p ∧ flipC (C'.cyc (k + 1)) = east p) ∨
                  (flipC (C'.cyc k) = east p ∧ flipC (C'.cyc (k + 1)) = p) := hk
              simp only [hcycf, hep_i, hfp_i] at hk'; exact Or.symm hk'
            obtain ⟨k, hk⟩ := C'.no_staple p' h1' h2' htop'
            refine ⟨k, ?_⟩
            simp only [hcycf, hes_i, hsp_i]; exact Or.symm hk
          no_staple' p h1 h2 hbot := by
            set p' := west (flipC p)
            have hep' : east p' = flipC p := by simp [p', east_west R]
            have hfp' : flipC p' = east p := by dsimp only [p']; rw [hflip_east, hflip_invol]
            have hsp' : flipC (south h p') = east (south (-h) p) := by
              rw [hflip_south, hfp', east_south R.flip]
            have hes' : flipC (east (south h p')) = south (-h) p := by
              rw [hflip_west, hflip_south, hfp', west_south R.flip, west_east R.flip]
            have hfp_i : flipC (east p) = p' := by rw [← hfp', hflip_invol]
            have hep_i : flipC p = east p' := hep'.symm
            have hsp_i : flipC (east (south (-h) p)) = south h p' := by rw [← hsp', hflip_invol]
            have hes_i : flipC (south (-h) p) = east (south h p') := by rw [← hes', hflip_invol]
            have h1' : ∃ k, (C'.cyc k = p' ∧ C'.cyc (k + 1) = south h p') ∨
                (C'.cyc k = south h p' ∧ C'.cyc (k + 1) = p') := by
              obtain ⟨k, hk⟩ := h2; refine ⟨k, ?_⟩
              have hk' : (flipC (C'.cyc k) = east p ∧ flipC (C'.cyc (k + 1)) = east (south (-h) p)) ∨
                  (flipC (C'.cyc k) = east (south (-h) p) ∧ flipC (C'.cyc (k + 1)) = east p) := hk
              simp only [hcycf, hfp_i, hsp_i] at hk'; exact hk'
            have h2' : ∃ k, (C'.cyc k = east p' ∧ C'.cyc (k + 1) = east (south h p')) ∨
                (C'.cyc k = east (south h p') ∧ C'.cyc (k + 1) = east p') := by
              obtain ⟨k, hk⟩ := h1; refine ⟨k, ?_⟩
              have hk' : (flipC (C'.cyc k) = p ∧ flipC (C'.cyc (k + 1)) = south (-h) p) ∨
                  (flipC (C'.cyc k) = south (-h) p ∧ flipC (C'.cyc (k + 1)) = p) := hk
              simp only [hcycf, hep_i, hes_i] at hk'; exact hk'
            have hbot' : ∃ k, (C'.cyc k = south h p' ∧ C'.cyc (k + 1) = east (south h p')) ∨
                (C'.cyc k = east (south h p') ∧ C'.cyc (k + 1) = south h p') := by
              obtain ⟨k, hk⟩ := hbot; refine ⟨k, ?_⟩
              have hk' : (flipC (C'.cyc k) = south (-h) p ∧ flipC (C'.cyc (k + 1)) = east (south (-h) p)) ∨
                  (flipC (C'.cyc k) = east (south (-h) p) ∧ flipC (C'.cyc (k + 1)) = south (-h) p) := hk
              simp only [hcycf, hes_i, hsp_i] at hk'; exact Or.symm hk'
            obtain ⟨k, hk⟩ := C'.no_staple' p' h1' h2' hbot'
            refine ⟨k, ?_⟩
            simp only [hcycf, hep_i, hfp_i]; exact Or.symm hk }
      have hLf : rungCount Cf = L := by
        classical
        unfold rungCount at hL' ⊢
        simpa [Cf, hflip_pt] using hL'
      let U := all_east_south_to_UniformRow Cf hd hLf hL_gt
        (fun k => by
          rcases hall_w (C'.cyc k).1 (C'.cyc k) rfl with h1 | h1
          · left; unfold GoodCycle.nxt at h1; rw [C'.pos_cyc] at h1
            change flipC (C'.cyc (k + 1)) = east (flipC (C'.cyc k)); rw [h1, hflip_east]
          · right; unfold GoodCycle.nxt at h1; rw [C'.pos_cyc] at h1
            change flipC (C'.cyc (k + 1)) = south (-h) (flipC (C'.cyc k)); rw [h1, hflip_south])
        (fun p hp => hno_one' (flipC p) ⟨by
            have hpos_f : Cf.pos p = C'.pos (flipC p) := by
              have hc : Cf.cyc (C'.pos (flipC p)) = p := by
                change flipC (C'.cyc (C'.pos (flipC p))) = p; rw [C'.cyc_pos, hflip_invol]
              have h1 := Cf.pos_cyc (C'.pos (flipC p)); rwa [hc] at h1
            have h1 := hp.1; unfold GoodCycle.prv at h1; rw [hpos_f] at h1
            have := congrArg flipC h1; rw [hflip_north', hflip_invol] at this; exact this,
          by
            have hpos_f : Cf.pos p = C'.pos (flipC p) := by
              have hc : Cf.cyc (C'.pos (flipC p)) = p := by
                change flipC (C'.cyc (C'.pos (flipC p))) = p; rw [C'.cyc_pos, hflip_invol]
              have h1 := Cf.pos_cyc (C'.pos (flipC p)); rwa [hc] at h1
            have h1 := hp.2; unfold GoodCycle.nxt at h1; rw [hpos_f] at h1
            have := congrArg flipC h1; rw [hflip_south', hflip_invol] at this; exact this⟩)
      obtain ⟨l₀, l', hbl, hr', hend⟩ := U.uniform_lowers hd
      have hlev_eq : ∀ l, R.flip.level l = R.level l := fun l => by
        cases l with
        | nil => rfl
        | cons a t =>
          simp only [Rails.level]
          congr 1
          have hl_eq : ∀ v : V, (d : ℤ) ∣ R.flip.line v - R.line v := fun v => by
            obtain ⟨i, s, rfl⟩ := R.surj v
            have h1 := R.flip.line_eq_f i (-s)
            have h2 := R.line_eq_f i s
            exact (by simpa using dvd_sub h1 h2)
          exact lineDist_congr (hl_eq a) (hl_eq ((a :: t).getLast (by simp)))
      exact ⟨l₀, l', Relation.ReflTransGen.mono (fun _ _ hm =>
        ⟨hm.1, hlev_eq _ ▸ hm.2.1, hlev_eq _ ▸ hm.2.2⟩) l₀ l' hbl, hr', by
        obtain ⟨hne, hdist⟩ := hend
        refine ⟨hne, ?_⟩
        have hl_eq : ∀ v : V, (d : ℤ) ∣ R.flip.line v - R.line v := fun v => by
          obtain ⟨i, s, rfl⟩ := R.surj v
          have h1 := R.flip.line_eq_f i (-s)
          have h2 := R.line_eq_f i s
          exact (by simpa using dvd_sub h1 h2)
        rwa [← lineDist_congr (hl_eq (l'.head hne)) (hl_eq (l'.getLast hne))]⟩
    · -- Find `i : Fin d` read `east` such that `south i` is read `west`!
      push Not at hall_e hall_w
      have hex_opp : ∃ i : Fin d,
          (∀ p : Coord d N, p.1 = i → C'.nxt p = east p ∨ C'.nxt p = south h p) ∧
          (∀ p : Coord d N, p.1 = (south h (i, ⟨0, by have := R.three; omega⟩)).1 →
            C'.nxt p = west p ∨ C'.nxt p = south h p) := by
        obtain ⟨i₀, p₀, hp₀, hp₀_ne⟩ := hall_w
        have hi₀_e : ∀ p : Coord d N, p.1 = i₀ → C'.nxt p = east p ∨ C'.nxt p = south h p := by
          rcases hline_dir i₀ with he | hw
          · exact he
          · rcases hw p₀ hp₀ with h' | h'
            · exact False.elim (hp₀_ne.1 h')
            · exact False.elim (hp₀_ne.2 h')
        let stepL : Fin d → Fin d := fun i => (south h (i, ⟨0, by have := R.three; omega⟩)).1
        have hwalk : ∀ t : ℕ, (∀ s ≤ t, ∀ p : Coord d N, p.1 = stepL^[s] i₀ →
            C'.nxt p = east p ∨ C'.nxt p = south h p) ∨
            ∃ k < t, (∀ p : Coord d N, p.1 = stepL^[k] i₀ → C'.nxt p = east p ∨ C'.nxt p = south h p) ∧
            (∀ p : Coord d N, p.1 = stepL (stepL^[k] i₀) → C'.nxt p = west p ∨ C'.nxt p = south h p) := by
          intro t; induction t with
          | zero => exact .inl (fun s hs => by cases Nat.eq_zero_of_le_zero hs; exact hi₀_e)
          | succ t ih =>
            rcases ih with hok | hex'
            · rcases hline_dir (stepL (stepL^[t] i₀)) with he | hw
              · left; intro s hs
                rcases eq_or_lt_of_le hs with rfl | hlt
                · simpa [Function.iterate_succ_apply'] using he
                · exact hok s (by omega)
              · right; exact ⟨t, Nat.lt_succ_self t, hok t le_rfl, hw⟩
            · right; obtain ⟨k, hk, h1, h2⟩ := hex'; exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
        rcases hwalk d with hall_all | ⟨k, _, h1, h2⟩
        · exfalso
          obtain ⟨i₁, p₁, hp₁, hp₁_ne⟩ := hall_e
          have hiter_val : ∀ (t : ℕ), (stepL^[t] i₀).val = (i₀.val + t) % d := fun t => by
            induction t with
            | zero => simp [Nat.mod_eq_of_lt i₀.isLt]
            | succ t ih =>
              rw [Function.iterate_succ_apply']
              have hlt_s := (stepL^[t] i₀).isLt
              dsimp only [stepL, south]
              split_ifs with ha
              · change (stepL^[t] i₀).val + 1 = _; rw [ih]
                have h1' : (i₀.val + t) % d + 1 < d := by rwa [← ih]
                rw [← Nat.mod_eq_of_lt h1', Nat.mod_add_mod, add_assoc]
              · change 0 = _
                have h1' : (i₀.val + t) % d + 1 = d := by
                  have : ¬ (stepL^[t] i₀).val + 1 < d := ha
                  rw [ih] at this; omega
                have hdvd : d ∣ i₀.val + (t + 1) := by
                  have := Nat.div_add_mod (i₀.val + t) d
                  exact ⟨(i₀.val + t) / d + 1, by linarith⟩
                exact (Nat.mod_eq_zero_of_dvd hdvd).symm
          set t := (i₁.val + d - i₀.val) % d
          have ht_le : t ≤ d := le_of_lt (Nat.mod_lt _ R.pos)
          have ht : stepL^[t] i₀ = i₁ := by
            apply Fin.ext; rw [hiter_val]
            have := i₁.isLt; have := i₀.isLt
            rw [Nat.add_mod_mod, show i₀.val + (i₁.val + d - i₀.val) = i₁.val + d by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i₁.isLt]
          rcases hall_all t ht_le p₁ (hp₁.trans ht.symm) with h' | h'
          · exact hp₁_ne.1 h'
          · exact hp₁_ne.2 h'
        · exact ⟨stepL^[k] i₀, h1, h2⟩
      obtain ⟨i, hi_e, hi_w⟩ := hex_opp
      obtain ⟨p₁, p₂, hp₁_i, hp₂_i, hne12, hp₁_ex, hp₂_ex⟩ := htwo_exits i
      have hline_s : (south h (C'.cyc (C'.pos p₁))).1 = (south h (i, ⟨0, by have := R.three; omega⟩)).1 := by
        rw [C'.cyc_pos]; unfold south
        by_cases ha : i.val + 1 < d <;> simp [ha, hp₁_i]
      obtain ⟨l₂, hbl, hr2, hd2⟩ := opposite_lines_crossing C' hd hL' (by omega) hdown' (C'.pos p₁)
        (by rwa [C'.cyc_pos])
        (fun p hp => hi_e p (hp.trans (by rw [C'.cyc_pos]; exact hp₁_i)))
        (fun p hp => hi_w p (hp.trans hline_s))
        ⟨p₂, hp₂_i.trans (by rw [C'.cyc_pos]; exact hp₁_i.symm), by rw [C'.cyc_pos]; exact hne12.symm, hp₂_ex⟩
      exact ⟨_, l₂, hbl, hr2, hd2⟩

end GoodCycleHelpers

end Backbite.Step2
