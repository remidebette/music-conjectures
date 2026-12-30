module

public import MusicConjectures.Paths.BackbiteFewestRungs

/-!
# Tight closed rows on rail-and-rung graphs

In the setting of `Backbite.Rails d N h G D f` (`d ≥ 2` rail cycles of `N ≥ 3` notes, rungs
joining adjacent cycles `i` and `i ± 1`), a Hamiltonian path `l` has:

* `rungs D l`: the number of consecutive pairs of `l` that are not rails (i.e. rungs of `G`);
* `lineDist d i j`: the cyclic distance between lines `i` and `j` modulo `d`;
* `level R l`: `rungs D l + lineDist d (line l[0]) (line l.getLast)`.

Adding a rail edge in a backbite never raises `level`; removing a rung lowers `rungs` by `1`.
We formalize bounded-level reachability `BoundedLinked` (backbites and reversals staying at
`level ≤ B`) and prove the following reduction lemmas for closed rows with `L` rungs
(opened at a rung `p → p'`, where `rungs = L - 1`, `lineDist = 1`, `level = L`):

1. **`slide_step`**: a box (`p → p'`, `q' → q` on the same side with gaps `p - q` and `p' - q'`,
   each followed by a rail) slides one step in `3` backbites with `level ≤ L`.
2. **`box_end_q` / `box_end_q'`**: when either run beyond the box has length `1`, one backbite
   staying at `level ≤ L` yields `L - 2` rungs and ends at most `2` lines apart.
3. **`three_move_tight_no_box`**: after opening `p → p'` and adding gap `p - e` (cutting rail
   `e - e₂`), if `e₂` has a rung to `w` on `line(p')` strictly between `p'` and `q` whose next
   edge `w - w'` is a rung, then `3` backbites (`p - e`, `e₂ - w`, `p' - q`) staying at
   `level ≤ L` yield `L - 2` rungs and ends at most `2` lines apart.
4. **`four_move_rail_then_gap`**: in the same setting, if `w - w'` is a rail and `w'` has a rail
   gap `w' - w''` whose backbite cuts a rung after Move 3 (`p' - q`), then `4` backbites staying
   at `level ≤ L` yield `L - 2` rungs and ends at most `2` lines apart.
5. **`rail_flip_step`**: if `x` and `p'` are on adjacent lines (`level = L`), `p' - q` is a rail
   gap with `q` preceded by a rung `u - q`, and `x - y` is a rail with `y` strictly between `q`
   and `p'` (cutting rail `rm - y`), then `2` rail backbites (`x - y`, then `p' - q`) staying at
   `level ≤ L` yield `L - 2` rungs and ends at most `2` lines apart.

These formalize:

* **Non-tight closed rows:** a parallel rail gap drops a closed row with `L` rungs to `L - 2` rungs
  in `1` backbite (`parallel_gap_lowers`); a crossing at a rung drops it to `L - 2` rungs in `2`
  backbites (`crossing_rung_lowers`), both with ends at most `2` lines apart and `level ≤ L`.
* **Boxes and interlaced box pairs:** sliding a box one step in `3` backbites at `level ≤ L`
  (`slide_step`), ending in `1` backbite when either run beyond the box has length `1`
  (`box_end_q`, `box_end_q'`), and closing two interlaced boxes at a single-note run to a closed
  row with `L - 4` rungs in `3` backbites at `level ≤ L` (`box_pair_closes`).
* **Tight closed rows without a box and smooth-for-smooth prefixes:** three elementary escape
  lemmas (`three_move_tight_no_box`, `four_move_rail_then_gap`, `rail_flip_step`), together with
  `RailWalk` lemmas allowing an arbitrary sequence of smooth-for-smooth (rail-for-rail) backbites
  before the final step (`railWalk_preserves`, `railWalk_then_rm_rung`,
  `railWalk_then_rung_close_line`, `railWalk_then_flip`, `railWalk_then_rung_and_gap`,
  `railWalk_then_rung_rail_gap`), and the strictly stronger `ZipWalk` framework allowing
  rail-for-rail steps, end-distance-preserving rung-for-rung steps, and two-move bounces
  (`J → R` onto the opposite end's line followed by `R → J` at either end, staying at the same
  level while temporarily raising `rungs` by `1`) before the final step (`zipWalk_preserves`,
  `zipWalk_then_rm_rung`, `zipWalk_then_rung_close_line`).

These are steps toward lowering closed rows and linking all rows of a rail-and-rung graph; they do
not link all rows yet.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph

section ListSurgery

variable {V : Type*} {G D : SimpleGraph V}

/-- Backbite at the first vertex written as a list split `A ++ x :: B`. -/
theorem backbiteAt_append {A B : List V} {x : V}
    (hA : 2 ≤ A.length) (hadj : G.Adj (A[0]'(by omega)) x) :
    BackbiteAt G (A ++ x :: B) (A.reverse ++ x :: B) := by
  refine ⟨A.length, hA, by simp, ?_, ?_⟩
  · simpa [getElem_append_left (by omega : 0 < A.length),
      getElem_append_right (le_refl A.length)] using hadj
  · simp [take_left' (rfl : A.length = A.length), drop_left' (rfl : A.length = A.length)]

/-- Bounded-level reachability: linked by moves while keeping `lev ≤ B`. -/
def BoundedLinked (G : SimpleGraph V) (lev : List V → ℕ) (B : ℕ) : List V → List V → Prop :=
  Relation.ReflTransGen fun l l' => Move G l l' ∧ lev l ≤ B ∧ lev l' ≤ B

theorem BoundedLinked.refl (lev : List V → ℕ) (B : ℕ) (l : List V) :
    BoundedLinked G lev B l l := Relation.ReflTransGen.refl

theorem BoundedLinked.trans {lev : List V → ℕ} {B : ℕ} {l₁ l₂ l₃ : List V}
    (h₁ : BoundedLinked G lev B l₁ l₂) (h₂ : BoundedLinked G lev B l₂ l₃) :
    BoundedLinked G lev B l₁ l₃ := Relation.ReflTransGen.trans h₁ h₂

theorem BoundedLinked.step {lev : List V → ℕ} {B : ℕ} {l l' : List V}
    (hm : Move G l l') (hl : lev l ≤ B) (hl' : lev l' ≤ B) :
    BoundedLinked G lev B l l' :=
  Relation.ReflTransGen.single ⟨hm, hl, hl'⟩

theorem BoundedLinked.backbite {lev : List V → ℕ} {B : ℕ} {l l' : List V}
    (hb : BackbiteAt G l l') (hl : lev l ≤ B) (hl' : lev l' ≤ B) :
    BoundedLinked G lev B l l' :=
  BoundedLinked.step (.inl hb) hl hl'

theorem BoundedLinked.reverse {lev : List V → ℕ} {B : ℕ} {l : List V}
    (hrev : lev l.reverse = lev l) (hl : lev l ≤ B) :
    BoundedLinked G lev B l l.reverse :=
  BoundedLinked.step (.inr rfl) hl (hrev ▸ hl)

theorem BoundedLinked.toLinked {lev : List V → ℕ} {B : ℕ} {l l' : List V}
    (h : BoundedLinked G lev B l l') : Linked G l l' :=
  Relation.ReflTransGen.mono (fun _ _ hm => hm.1) l l' h

/-- Cost of a single edge toward `rungs`: `0` for a rail, `1` for a rung. -/
noncomputable def rungCost (D : SimpleGraph V) (a b : V) : ℕ := by
  classical exact if D.Adj a b then 0 else 1

theorem rungCost_of_adj {a b : V} (h : D.Adj a b) : rungCost D a b = 0 := by
  classical simp [rungCost, h]

theorem rungCost_of_not_adj {a b : V} (h : ¬ D.Adj a b) : rungCost D a b = 1 := by
  classical simp [rungCost, h]

theorem rungCost_symm (a b : V) : rungCost D a b = rungCost D b a := by
  classical simp [rungCost, D.adj_comm]

/-- Number of non-rail (i.e. rung) consecutive edges in a vertex list. -/
noncomputable def rungs (D : SimpleGraph V) : List V → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => rungCost D a b + rungs D (b :: t)

@[simp] theorem rungs_nil : rungs D [] = 0 := rfl
@[simp] theorem rungs_singleton (a : V) : rungs D [a] = 0 := rfl

theorem rungs_cons_cons (a b : V) (t : List V) :
    rungs D (a :: b :: t) = rungCost D a b + rungs D (b :: t) := rfl

theorem rungs_append_cost {A B : List V} {x : V} (hA : A ≠ []) :
    rungs D (A ++ x :: B) = rungs D A + rungCost D (A.getLast hA) x + rungs D (x :: B) := by
  induction A with
  | nil => exact absurd rfl hA
  | cons a t ih =>
    cases t with
    | nil => simp [rungs_cons_cons]
    | cons b t' =>
      simp only [cons_append, rungs_cons_cons, getLast_cons_cons]
      have hne : b :: t' ≠ [] := cons_ne_nil b t'
      have := ih hne
      simp only [cons_append] at this
      omega

theorem rungs_reverse (l : List V) : rungs D l.reverse = rungs D l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      have hne : (b :: t').reverse ≠ [] := by simp
      rw [reverse_cons, rungs_append_cost hne, getLast_reverse, head_cons,
          rungs_singleton, add_zero, ih, rungs_cons_cons, rungCost_symm b a]
      omega

/-- Exact rung change under a backbite `A ++ x :: B ↦ A.reverse ++ x :: B`. -/
theorem rungs_backbite_cost {A B : List V} {x : V} (hA : A ≠ []) :
    rungs D (A.reverse ++ x :: B) + rungCost D (A.getLast hA) x =
      rungs D (A ++ x :: B) + rungCost D (A.head hA) x := by
  have hAr : A.reverse ≠ [] := by simpa using hA
  rw [rungs_append_cost hAr, rungs_append_cost hA, rungs_reverse, getLast_reverse]
  omega

theorem rungs_backbite_rail_rm_rung {A B : List V} {x : V} (hA : A ≠ [])
    (hrail : D.Adj (A.head hA) x) (hrung : ¬ D.Adj (A.getLast hA) x) :
    rungs D (A.reverse ++ x :: B) + 1 = rungs D (A ++ x :: B) := by
  have hr := rungs_backbite_cost (D := D) (B := B) (x := x) hA
  rw [rungCost_of_adj hrail, rungCost_of_not_adj hrung] at hr
  omega

theorem rungs_backbite_rail_rm_rail {A B : List V} {x : V} (hA : A ≠ [])
    (hrail : D.Adj (A.head hA) x) (hrm : D.Adj (A.getLast hA) x) :
    rungs D (A.reverse ++ x :: B) = rungs D (A ++ x :: B) := by
  have hr := rungs_backbite_cost (D := D) (B := B) (x := x) hA
  rw [rungCost_of_adj hrail, rungCost_of_adj hrm] at hr
  omega

theorem rungs_backbite_rung_rm_rung {A B : List V} {x : V} (hA : A ≠ [])
    (hadd : ¬ D.Adj (A.head hA) x) (hrm : ¬ D.Adj (A.getLast hA) x) :
    rungs D (A.reverse ++ x :: B) = rungs D (A ++ x :: B) := by
  have hr := rungs_backbite_cost (D := D) (B := B) (x := x) hA
  rw [rungCost_of_not_adj hadd, rungCost_of_not_adj hrm] at hr
  omega

theorem rungs_backbite_rung_rm_rail {A B : List V} {x : V} (hA : A ≠ [])
    (hadd : ¬ D.Adj (A.head hA) x) (hrm : D.Adj (A.getLast hA) x) :
    rungs D (A.reverse ++ x :: B) = rungs D (A ++ x :: B) + 1 := by
  have hr := rungs_backbite_cost (D := D) (B := B) (x := x) hA
  rw [rungCost_of_not_adj hadd, rungCost_of_adj hrm] at hr
  omega

/-- Cyclic distance between lines `i` and `j` modulo `d`. -/
def lineDist (d : ℕ) (i j : ℤ) : ℕ :=
  min ((i - j) % (d : ℤ)).toNat ((j - i) % (d : ℤ)).toNat

theorem lineDist_self (d : ℕ) (i : ℤ) : lineDist d i i = 0 := by
  simp [lineDist]

theorem lineDist_comm (d : ℕ) (i j : ℤ) : lineDist d i j = lineDist d j i := by
  simp [lineDist, min_comm]

theorem lineDist_congr {d : ℕ} {i₁ i₂ j₁ j₂ : ℤ}
    (hi : (d : ℤ) ∣ i₁ - i₂) (hj : (d : ℤ) ∣ j₁ - j₂) :
    lineDist d i₁ j₁ = lineDist d i₂ j₂ := by
  have h1 : (i₁ - j₁) % (d : ℤ) = (i₂ - j₂) % (d : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
        show (i₁ - j₁) - (i₂ - j₂) = (i₁ - i₂) - (j₁ - j₂) by ring]
    exact Int.emod_eq_zero_of_dvd (dvd_sub hi hj)
  have h2 : (j₁ - i₁) % (d : ℤ) = (j₂ - i₂) % (d : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
        show (j₁ - i₁) - (j₂ - i₂) = (j₁ - j₂) - (i₁ - i₂) by ring]
    exact Int.emod_eq_zero_of_dvd (dvd_sub hj hi)
  simp [lineDist, h1, h2]

theorem lineDist_of_dvd {d : ℕ} {i j : ℤ} (h : (d : ℤ) ∣ i - j) : lineDist d i j = 0 := by
  rw [lineDist_congr h (show (d : ℤ) ∣ j - j by simp), lineDist_self]

theorem lineDist_add_int {d : ℕ} (i j c : ℤ) :
    lineDist d (i + c) (j + c) = lineDist d i j := by
  simp [lineDist]

theorem lineDist_step_one {d : ℕ} (hd : 2 ≤ d) (i : ℤ) : lineDist d i (i + 1) = 1 := by
  have h1 : (i - (i + 1)) % (d : ℤ) = (d : ℤ) - 1 := by
    rw [show i - (i + 1) = ((d : ℤ) - 1) + (-1) * (d : ℤ) by ring,
        Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  have h2 : ((i + 1) - i) % (d : ℤ) = 1 := by
    rw [show (i + 1) - i = (1 : ℤ) by ring, Int.emod_eq_of_lt (by omega) (by omega)]
  simp only [lineDist, h1, h2]
  omega

theorem lineDist_sub_one {d : ℕ} (hd : 2 ≤ d) (i : ℤ) : lineDist d i (i - 1) = 1 := by
  rw [lineDist_comm]
  simpa [sub_add_cancel] using lineDist_step_one hd (i - 1)

theorem lineDist_step_le {d : ℕ} (hd : 1 ≤ d) (i j : ℤ) :
    lineDist d i (j + 1) ≤ lineDist d i j + 1 := by
  by_cases hd1 : d = 1
  · subst hd1; simp [lineDist]
  have hd2 : 2 ≤ d := by omega
  have hd0 : (0 : ℤ) < d := by omega
  set a := (i - j) % (d : ℤ)
  set b := (j - i) % (d : ℤ)
  have ha0 : 0 ≤ a := Int.emod_nonneg _ (by omega)
  have ha1 : a < d := Int.emod_lt_of_pos _ hd0
  have hb0 : 0 ≤ b := Int.emod_nonneg _ (by omega)
  have hb1 : b < d := Int.emod_lt_of_pos _ hd0
  have ha_step : (i - (j + 1)) % (d : ℤ) = if a = 0 then (d : ℤ) - 1 else a - 1 := by
    split_ifs with h0
    · have hdvd : (d : ℤ) ∣ i - j := Int.dvd_of_emod_eq_zero h0
      have h1 : (i - (j + 1)) % (d : ℤ) = ((d : ℤ) - 1) % (d : ℤ) := by
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
            show (i - (j + 1)) - ((d : ℤ) - 1) = (i - j) - (d : ℤ) by ring]
        exact Int.emod_eq_zero_of_dvd (dvd_sub hdvd (dvd_refl _))
      rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
    · rw [show i - (j + 1) = (i - j) - 1 by ring, Int.sub_emod,
          Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < d),
          Int.emod_eq_of_lt (by omega : 0 ≤ a - 1) (by omega : a - 1 < d)]
  have hb_step : (j + 1 - i) % (d : ℤ) = if b = (d : ℤ) - 1 then 0 else b + 1 := by
    split_ifs with hb
    · rw [show j + 1 - i = (j - i) + 1 by ring, Int.add_emod,
          Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < d)]
      change (b + 1) % (d : ℤ) = 0
      rw [hb]; simp
    · rw [show j + 1 - i = (j - i) + 1 by ring, Int.add_emod,
          Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < d)]
      change (b + 1) % (d : ℤ) = b + 1
      exact Int.emod_eq_of_lt (by omega) (by omega)
  simp only [lineDist]
  by_cases h0 : a = 0
  · have hb0' : b = 0 := by
      have hdvd : (d : ℤ) ∣ i - j := Int.dvd_of_emod_eq_zero h0
      have : (d : ℤ) ∣ j - i := by simpa using dvd_neg.mpr hdvd
      exact Int.emod_eq_zero_of_dvd this
    rw [hb_step, ite_eq_right (by omega : b ≠ (d : ℤ) - 1), hb0']
    omega
  · have h1 : ((i - (j + 1)) % (d : ℤ)).toNat ≤ a.toNat := by
      rw [ha_step, ite_eq_right h0]; omega
    have h2 : ((j + 1 - i) % (d : ℤ)).toNat ≤ b.toNat + 1 := by
      rw [hb_step]; split_ifs <;> omega
    omega

private theorem bounded_backbite_rev {lev : List V → ℕ} {B : ℕ}
    (hrev : ∀ l, lev l.reverse = lev l) {l l' : List V}
    (hb : BackbiteAt G l.reverse l') (hl : lev l ≤ B) (hl' : lev l' ≤ B) :
    BoundedLinked G lev B l l' :=
  (BoundedLinked.reverse (hrev l) hl).trans
    (BoundedLinked.backbite hb (by rwa [hrev]) hl')

end ListSurgery

namespace Rails

variable {V : Type*} {G D : SimpleGraph V} {d N : ℕ} {h : ℤ} {f : ℤ → ℤ → V}
variable (R : Rails d N h G D f)

/-- A chosen line index for any vertex (well-defined modulo `d` by `R.cyc`). -/
noncomputable def line (v : V) : ℤ := (R.surj v).choose

theorem line_eq_f (i s : ℤ) : (d : ℤ) ∣ R.line (f i s) - i := by
  have spec := (R.surj (f i s)).choose_spec
  obtain ⟨u, hu⟩ := spec
  exact R.cyc hu.symm

theorem lineDist_f (i₁ s₁ i₂ s₂ : ℤ) :
    lineDist d (R.line (f i₁ s₁)) (R.line (f i₂ s₂)) = lineDist d i₁ i₂ :=
  lineDist_congr (R.line_eq_f i₁ s₁) (R.line_eq_f i₂ s₂)

theorem lineDist_adj_rail {u v : V} (hr : D.Adj u v) :
    lineDist d (R.line u) (R.line v) = 0 := by
  obtain ⟨i, s, rfl⟩ := R.surj u
  rcases R.rail.mp hr with rfl | rfl <;> rw [R.lineDist_f, lineDist_self]

theorem lineDist_adj_rung (hd : 2 ≤ d) {u v : V} (ha : G.Adj u v) (hr : ¬ D.Adj u v) :
    lineDist d (R.line u) (R.line v) = 1 := by
  obtain ⟨i, s, rfl⟩ := R.surj u
  rcases R.adj ha with hD | rfl | rfl
  · exact absurd hD hr
  · rw [R.lineDist_f]; exact lineDist_step_one hd i
  · rw [R.lineDist_f]; exact lineDist_sub_one hd i

theorem lineDist_rail_eq {u v : V} (hr : D.Adj u v) (w : V) :
    lineDist d (R.line u) (R.line w) = lineDist d (R.line v) (R.line w) := by
  obtain ⟨i, s, rfl⟩ := R.surj u
  obtain ⟨j, t, rfl⟩ := R.surj w
  rcases R.rail.mp hr with rfl | rfl <;> rw [R.lineDist_f, R.lineDist_f]

theorem lineDist_step_le_of_adj {u v : V} (ha : G.Adj u v) (w : V) :
    lineDist d (R.line w) (R.line v) ≤ lineDist d (R.line w) (R.line u) + 1 := by
  obtain ⟨i, s, rfl⟩ := R.surj u
  obtain ⟨j, t, rfl⟩ := R.surj w
  rcases R.adj ha with hD | rfl | rfl
  · rcases R.rail.mp hD with rfl | rfl <;> rw [R.lineDist_f, R.lineDist_f] <;> omega
  · rw [R.lineDist_f, R.lineDist_f]
    exact lineDist_step_le R.pos j i
  · rw [R.lineDist_f, R.lineDist_f]
    have hinv : lineDist d j (i - 1) = lineDist d i (j + 1) := by
      rw [← lineDist_add_int j (i - 1) 1, lineDist_comm]
      congr 1; ring
    rw [hinv, lineDist_comm d j i]
    exact lineDist_step_le R.pos i j

/-- The level function `G(l) = rungs D l + lineDist d (line l[0]) (line l.getLast)`. -/
noncomputable def level (l : List V) : ℕ :=
  match l with
  | [] => 0
  | a :: t => rungs D (a :: t) + lineDist d (R.line a) (R.line ((a :: t).getLast (by simp)))

theorem level_eq_head_last {l : List V} (hl : l ≠ []) :
    R.level l = rungs D l + lineDist d (R.line (l.head hl)) (R.line (l.getLast hl)) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => rfl

theorem level_reverse (l : List V) : R.level l.reverse = R.level l := by
  cases l with
  | nil => simp [level]
  | cons a t =>
    have hne : (a :: t).reverse ≠ [] := by simp
    rw [R.level_eq_head_last hne, R.level_eq_head_last (cons_ne_nil a t),
        rungs_reverse, head_reverse hne, getLast_reverse, lineDist_comm]

theorem level_of_ends {l : List V} (a b : V) (hl : l ≠ [])
    (ha : l.head hl = a) (hb : l.getLast hl = b) :
    R.level l = rungs D l + lineDist d (R.line a) (R.line b) := by
  rw [R.level_eq_head_last hl, ha, hb]

theorem level_of_eq {l : List V} {a : V} {t : List V} (heq : l = a :: t) :
    R.level l = rungs D l + lineDist d (R.line a) (R.line ((a :: t).getLast (by simp))) := by
  subst heq
  rfl

/-- Adding a rail in a backbite on a valid path never raises `level`. -/
theorem level_backbite_rail_le {A B : List V} {x : V} (hA : 2 ≤ A.length)
    (hrail : D.Adj (A[0]'(by omega)) x)
    (hcut : G.Adj (A.getLast (ne_nil_of_length_pos (by omega))) x) :
    R.level (A.reverse ++ x :: B) ≤ R.level (A ++ x :: B) := by
  have hAne : A ≠ [] := ne_nil_of_length_pos (by omega)
  have hAr : A.reverse ≠ [] := by simpa using hAne
  have hhead : A.head hAne = A[0]'(by omega) := head_eq_getElem hAne
  have hr := rungs_backbite_cost (D := D) (B := B) (x := x) hAne
  rw [hhead, rungCost_of_adj hrail, add_zero] at hr
  have hl1 : (A ++ x :: B).getLast (by simp [hAne]) = (x :: B).getLast (by simp) :=
    getLast_append_of_ne_nil _ (by simp)
  have hl2 : (A.reverse ++ x :: B).getLast (by simp [hAr]) = (x :: B).getLast (by simp) :=
    getLast_append_of_ne_nil _ (by simp)
  have hh1 : (A ++ x :: B).head (by simp [hAne]) = A[0]'(by omega) := by
    rw [head_append_of_ne_nil hAne, hhead]
  have hh2 : (A.reverse ++ x :: B).head (by simp [hAr]) = A.getLast hAne := by
    rw [head_append_of_ne_nil hAr, head_reverse]
  rw [R.level_of_ends _ _ (by simp [hAr]) hh2 hl2,
      R.level_of_ends _ _ (by simp [hAne]) hh1 hl1]
  have hstep : lineDist d (R.line (A.getLast hAne)) (R.line ((x :: B).getLast (by simp))) ≤
      lineDist d (R.line (A[0]'(by omega))) (R.line ((x :: B).getLast (by simp))) +
      rungCost D (A.getLast hAne) x := by
    rw [R.lineDist_rail_eq hrail]
    by_cases hD : D.Adj (A.getLast hAne) x
    · rw [rungCost_of_adj hD, R.lineDist_rail_eq hD]; omega
    · rw [rungCost_of_not_adj hD, lineDist_comm d (R.line (A.getLast hAne)),
          lineDist_comm d (R.line x)]
      exact R.lineDist_step_le_of_adj hcut.symm _
  omega

/-! ### Sliding a box -/

/-- **Box slide.**
Open a closed row with `L` rungs at the box rung `p → p'`:
`l₀ = p' :: M₁ ++ [r', q', q, r] ++ M₂ ++ [p]`, where `q - r` and `r' - q'` are rails,
`p - q` and `p' - q'` are rail gaps, and `r - r'` is a rung.
Three backbites staying at `level ≤ L` yield
`l₃ = q :: p :: M₂.reverse ++ [r, r'] ++ M₁.reverse ++ [p', q']` (still `L - 1` rungs, ends `q, q'`
joined by a rung, `level = L`). -/
theorem slide_step (hd : 2 ≤ d)
    {p p' q q' r r' : V} {M₁ M₂ : List V} {L : ℕ}
    (hL : rungs D (p' :: M₁ ++ [r', q', q, r] ++ M₂ ++ [p]) = L - 1) (hLpos : 1 ≤ L)
    (hpq : D.Adj p q) (hqr : D.Adj q r) (hrr' : G.Adj r r') (hrr'_nr : ¬ D.Adj r r')
    (hr'q' : D.Adj r' q') (hp'q' : D.Adj p' q')
    (hpp'_nr : ¬ D.Adj p p') (hqq'_nr : ¬ D.Adj q q')
    (hpp'_g : G.Adj p p') (hqq'_g : G.Adj q q') :
    let l₀ := p' :: M₁ ++ [r', q', q, r] ++ M₂ ++ [p]
    let l₃ := q :: p :: M₂.reverse ++ [r, r'] ++ M₁.reverse ++ [p', q']
    BoundedLinked G R.level L l₀ l₃ ∧ rungs D l₃ = L - 1 ∧ R.level l₃ = L := by
  intro l₀ l₃
  have hl_p : lineDist d (R.line p) (R.line p') = 1 := R.lineDist_adj_rung hd hpp'_g hpp'_nr
  have hl_q : lineDist d (R.line q) (R.line q') = 1 := R.lineDist_adj_rung hd hqq'_g hqq'_nr
  have hl0_lev : R.level l₀ = L := by
    rw [R.level_of_eq (show l₀ = p' :: (M₁ ++ [r', q', q, r] ++ M₂ ++ [p]) from rfl),
        show (p' :: (M₁ ++ [r', q', q, r] ++ M₂ ++ [p])).getLast (by simp) = p by simp,
        hL, lineDist_comm, hl_p]; omega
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
  have hl1_lev : R.level l₁ = L := by
    rw [R.level_of_eq hl1_eq,
        show (r :: (M₂ ++ [p, q, q', r'] ++ M₁.reverse ++ [p'])).getLast (by simp) = p' by simp, hr1]
    have hd1 : lineDist d (R.line r) (R.line p') = 1 := by
      rw [R.lineDist_rail_eq hqr.symm, lineDist_comm,
          R.lineDist_rail_eq hp'q', lineDist_comm, hl_q]
    rw [hd1]; omega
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
  have hl2_lev : R.level l₂ = L := by
    rw [R.level_of_eq hl2_eq,
        show (q' :: (q :: p :: M₂.reverse ++ [r, r'] ++ M₁.reverse ++ [p'])).getLast (by simp) = p' by simp,
        hr2, lineDist_comm, R.lineDist_adj_rail hp'q']; omega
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
  have hl3_eq : l₃ = q :: (p :: M₂.reverse ++ [r, r'] ++ M₁.reverse ++ [p', q']) := by
    simp [l₃, append_assoc]
  have hl3_lev : R.level l₃ = L := by
    rw [R.level_of_eq hl3_eq,
        show (q :: (p :: M₂.reverse ++ [r, r'] ++ M₁.reverse ++ [p', q'])).getLast (by simp) = q' by simp,
        hr3, hl_q]; omega
  refine ⟨?_, hr3, hl3_lev⟩
  exact (bounded_backbite_rev R.level_reverse hb1 (le_of_eq hl0_lev) (le_of_eq hl1_lev)).trans
    ((BoundedLinked.backbite hb2 (le_of_eq hl1_lev) (le_of_eq hl2_lev)).trans
      (bounded_backbite_rev R.level_reverse hb3 (le_of_eq hl2_lev) (le_of_eq hl3_lev)))

/-! ### Box ending cases -/

/-- When the run of `q` beyond a box has length `1` (`q → t` a rung), one backbite `p - q`
staying at `level ≤ L` yields `L - 2` rungs and ends at most `2` lines apart. -/
theorem box_end_q (hd : 2 ≤ d)
    {p p' q q' t : V} {M₁ M₂ : List V} {L : ℕ}
    (hL : rungs D (p' :: M₁ ++ [q', q, t] ++ M₂ ++ [p]) = L - 1) (hLpos : 2 ≤ L)
    (hpq : D.Adj p q)
    (hpp'_g : G.Adj p p') (hpp'_nr : ¬ D.Adj p p')
    (hqt_g : G.Adj q t) (hqt_nr : ¬ D.Adj q t) :
    let l₀ := p' :: M₁ ++ [q', q, t] ++ M₂ ++ [p]
    ∃ l₁, BoundedLinked G R.level L l₀ l₁ ∧
      rungs D l₁ = L - 2 ∧
      (∃ hne : l₁ ≠ [], lineDist d (R.line (l₁.head hne)) (R.line (l₁.getLast hne)) ≤ 2) := by
  intro l₀
  have hl_p : lineDist d (R.line p) (R.line p') = 1 := R.lineDist_adj_rung hd hpp'_g hpp'_nr
  have hl0_lev : R.level l₀ = L := by
    rw [R.level_of_eq (show l₀ = p' :: (M₁ ++ [q', q, t] ++ M₂ ++ [p]) from rfl),
        show (p' :: (M₁ ++ [q', q, t] ++ M₂ ++ [p])).getLast (by simp) = p by simp,
        hL, lineDist_comm, hl_p]; omega
  set A : List V := p :: M₂.reverse ++ [t]
  set B : List V := q' :: M₁.reverse ++ [p']
  have hl0_rev : l₀.reverse = A ++ q :: B := by simp [l₀, A, B, reverse_append, append_assoc]
  have hA_ne : A ≠ [] := by simp [A]
  set l₁ : List V := A.reverse ++ q :: B
  have hb : BackbiteAt G l₀.reverse l₁ := by
    rw [hl0_rev]; exact backbiteAt_append (by simp [A]) (by simpa [A] using R.sub hpq)
  have hr1 : rungs D l₁ = L - 2 := by
    have := rungs_backbite_rail_rm_rung (D := D) (B := B) (x := q) hA_ne
      (by simp [A, hpq]) (by simp [A]; exact fun h => hqt_nr h.symm)
    change rungs D l₁ + 1 = rungs D (A ++ q :: B) at this
    rw [← hl0_rev, rungs_reverse, hL] at this; omega
  have hl1_eq : l₁ = t :: (M₂ ++ [p, q, q'] ++ M₁.reverse ++ [p']) := by
    simp [l₁, A, B, reverse_append, append_assoc]
  have hdist : lineDist d (R.line t) (R.line p') ≤ 2 := by
    have ht := R.lineDist_step_le_of_adj hqt_g p'
    have hqp : lineDist d (R.line p') (R.line q) = 1 := by
      rw [lineDist_comm, R.lineDist_rail_eq hpq.symm p', hl_p]
    rw [hqp] at ht; rwa [lineDist_comm]
  have hl1_lev : R.level l₁ ≤ L := by
    rw [R.level_of_eq hl1_eq,
        show (t :: (M₂ ++ [p, q, q'] ++ M₁.reverse ++ [p'])).getLast (by simp) = p' by simp, hr1]
    omega
  refine ⟨l₁, bounded_backbite_rev R.level_reverse hb (le_of_eq hl0_lev) hl1_lev, hr1,
    ⟨by simp [hl1_eq], ?_⟩⟩
  rw [show l₁.head (by simp [hl1_eq]) = t by simp [hl1_eq],
      show l₁.getLast (by simp [hl1_eq]) = p' by simp [hl1_eq]]
  exact hdist

/-- Symmetric ending: when the run of `q'` beyond a box has length `1` (`u → q'` a rung). -/
theorem box_end_q' (hd : 2 ≤ d)
    {p p' q q' u : V} {M₁ M₂ : List V} {L : ℕ}
    (hL : rungs D (p' :: M₁ ++ [u, q', q] ++ M₂ ++ [p]) = L - 1) (hLpos : 2 ≤ L)
    (hp'q' : D.Adj p' q')
    (hpp'_g : G.Adj p p') (hpp'_nr : ¬ D.Adj p p')
    (huq'_g : G.Adj u q') (huq'_nr : ¬ D.Adj u q') :
    let l₀ := p' :: M₁ ++ [u, q', q] ++ M₂ ++ [p]
    ∃ l₁, BoundedLinked G R.level L l₀ l₁ ∧
      rungs D l₁ = L - 2 ∧
      (∃ hne : l₁ ≠ [], lineDist d (R.line (l₁.head hne)) (R.line (l₁.getLast hne)) ≤ 2) := by
  intro l₀
  have hrev_eq : l₀.reverse = p :: M₂.reverse ++ [q, q', u] ++ M₁.reverse ++ [p'] := by
    simp [l₀, reverse_append, append_assoc]
  have hLr : rungs D (p :: M₂.reverse ++ [q, q', u] ++ M₁.reverse ++ [p']) = L - 1 := by
    rw [← hrev_eq, rungs_reverse, hL]
  obtain ⟨l₁, hbl, hr1, hd1⟩ := box_end_q R hd hLr hLpos hp'q' hpp'_g.symm
    (fun h => hpp'_nr h.symm) huq'_g.symm (fun h => huq'_nr h.symm)
  have hl0_lev : R.level l₀ = L := by
    rw [R.level_of_eq (show l₀ = p' :: (M₁ ++ [u, q', q] ++ M₂ ++ [p]) from rfl),
        show (p' :: (M₁ ++ [u, q', q] ++ M₂ ++ [p])).getLast (by simp) = p by simp,
        hL, lineDist_comm, R.lineDist_adj_rung hd hpp'_g hpp'_nr]; omega
  refine ⟨l₁, (BoundedLinked.reverse (R.level_reverse l₀) (le_of_eq hl0_lev)).trans ?_, hr1, hd1⟩
  rwa [← hrev_eq] at hbl

/-! ### Tight-no-box escape lemmas -/

/-- **Three-move escape for tight-no-box rows.**
Open a closed row with `L` rungs at a rung `p → p'`, yielding
`l₀ = p' :: M₁ ++ [w, w'] ++ M₂ ++ [q₀, q, u] ++ M₃ ++ [e, e₂] ++ M₄ ++ [p]`, where `p - e` and
`e - e₂` are rails, `p' - q` is a rail gap, `q - u` is a rung, `e₂ - w` is a rung with `w` on the
same line as `p'`, and `w - w'` is a rung (on either side).
Three backbites (`p - e`, `e₂ - w`, `p' - q`) staying at `level ≤ L` yield `L - 2` rungs and ends
at most `2` lines apart. -/
theorem three_move_tight_no_box (hd : 2 ≤ d)
    {p p' q q₀ u e e₂ w w' : V} {M₁ M₂ M₃ M₄ : List V} {L : ℕ}
    (hL : rungs D (p' :: M₁ ++ [w, w'] ++ M₂ ++ [q₀, q, u] ++ M₃ ++ [e, e₂] ++ M₄ ++ [p]) = L - 1)
    (hLpos : 2 ≤ L)
    (hpp'_g : G.Adj p p') (hpp'_nr : ¬ D.Adj p p')
    (hpe : D.Adj p e) (hee₂ : D.Adj e e₂)
    (hp'q : D.Adj p' q) (hqu_g : G.Adj q u) (hqu_nr : ¬ D.Adj q u)
    (he₂w_g : G.Adj e₂ w) (he₂w_nr : ¬ D.Adj e₂ w)
    (hww'_g : G.Adj w w') (hww'_nr : ¬ D.Adj w w')
    (hw_line : (d : ℤ) ∣ R.line w - R.line p') :
    let l₀ := p' :: M₁ ++ [w, w'] ++ M₂ ++ [q₀, q, u] ++ M₃ ++ [e, e₂] ++ M₄ ++ [p]
    ∃ l₃, BoundedLinked G R.level L l₀ l₃ ∧
      rungs D l₃ = L - 2 ∧
      (∃ hne : l₃ ≠ [], lineDist d (R.line (l₃.head hne)) (R.line (l₃.getLast hne)) ≤ 2) := by
  intro l₀
  have hl_p : lineDist d (R.line p) (R.line p') = 1 := R.lineDist_adj_rung hd hpp'_g hpp'_nr
  have hl_p'w' : lineDist d (R.line p') (R.line w') = 1 := by
    have := R.lineDist_adj_rung hd hww'_g hww'_nr
    rw [← lineDist_congr hw_line (show (d : ℤ) ∣ R.line w' - R.line w' by simp)]
    exact this
  have hl0_lev : R.level l₀ = L := by
    rw [R.level_of_eq (show l₀ = p' :: (M₁ ++ [w, w'] ++ M₂ ++ [q₀, q, u] ++ M₃ ++ [e, e₂] ++ M₄ ++ [p]) from rfl),
        show (p' :: (M₁ ++ [w, w'] ++ M₂ ++ [q₀, q, u] ++ M₃ ++ [e, e₂] ++ M₄ ++ [p])).getLast (by simp) = p by simp,
        hL, lineDist_comm, hl_p]; omega
  set A₁ : List V := p :: M₄.reverse ++ [e₂]
  set B₁ : List V := M₃.reverse ++ [u, q, q₀] ++ M₂.reverse ++ [w', w] ++ M₁.reverse ++ [p']
  have hl0_rev : l₀.reverse = A₁ ++ e :: B₁ := by simp [l₀, A₁, B₁, reverse_append, append_assoc]
  have hA1_ne : A₁ ≠ [] := by simp [A₁]
  set l₁ : List V := A₁.reverse ++ e :: B₁
  have hb1 : BackbiteAt G l₀.reverse l₁ := by
    rw [hl0_rev]; exact backbiteAt_append (by simp [A₁]) (by simpa [A₁] using R.sub hpe)
  have hr1 : rungs D l₁ = L - 1 := by
    have := rungs_backbite_rail_rm_rail (D := D) (B := B₁) (x := e) hA1_ne
      (by simp [A₁, hpe]) (by simp [A₁, hee₂.symm])
    change rungs D l₁ = rungs D (A₁ ++ e :: B₁) at this
    rw [← hl0_rev, rungs_reverse, hL] at this; exact this
  have hl1_eq : l₁ = e₂ :: (M₄ ++ [p, e] ++ M₃.reverse ++ [u, q, q₀] ++ M₂.reverse ++ [w', w] ++ M₁.reverse ++ [p']) := by
    simp [l₁, A₁, B₁, reverse_append, append_assoc]
  have hl1_lev : R.level l₁ = L := by
    rw [R.level_of_eq hl1_eq,
        show (e₂ :: (M₄ ++ [p, e] ++ M₃.reverse ++ [u, q, q₀] ++ M₂.reverse ++ [w', w] ++ M₁.reverse ++ [p'])).getLast (by simp) = p' by simp,
        hr1, R.lineDist_rail_eq hee₂.symm, R.lineDist_rail_eq hpe.symm, hl_p]; omega
  set A₂ : List V := e₂ :: M₄ ++ [p, e] ++ M₃.reverse ++ [u, q, q₀] ++ M₂.reverse ++ [w']
  set B₂ : List V := M₁.reverse ++ [p']
  have hl1_split : l₁ = A₂ ++ w :: B₂ := by simp [hl1_eq, A₂, B₂, append_assoc]
  have hA2_ne : A₂ ≠ [] := by simp [A₂]
  set l₂ : List V := A₂.reverse ++ w :: B₂
  have hb2 : BackbiteAt G l₁ l₂ := by
    rw [hl1_split]; exact backbiteAt_append (by simp [A₂]; omega) (by simpa [A₂] using he₂w_g)
  have hr2 : rungs D l₂ = L - 1 := by
    have := rungs_backbite_rung_rm_rung (D := D) (B := B₂) (x := w) hA2_ne
      (by simp [A₂, he₂w_nr]) (by simp [A₂]; exact fun h => hww'_nr h.symm)
    change rungs D l₂ = rungs D (A₂ ++ w :: B₂) at this
    rw [← hl1_split, hr1] at this; exact this
  have hl2_eq : l₂ = w' :: (M₂ ++ [q₀, q, u] ++ M₃ ++ [e, p] ++ M₄.reverse ++ [e₂, w] ++ M₁.reverse ++ [p']) := by
    simp [l₂, A₂, B₂, reverse_append, append_assoc]
  have hl2_lev : R.level l₂ = L := by
    rw [R.level_of_eq hl2_eq,
        show (w' :: (M₂ ++ [q₀, q, u] ++ M₃ ++ [e, p] ++ M₄.reverse ++ [e₂, w] ++ M₁.reverse ++ [p'])).getLast (by simp) = p' by simp,
        hr2, lineDist_comm, hl_p'w']; omega
  set A₃ : List V := p' :: M₁ ++ [w, e₂] ++ M₄ ++ [p, e] ++ M₃.reverse ++ [u]
  set B₃ : List V := q₀ :: M₂.reverse ++ [w']
  have hl2_rev : l₂.reverse = A₃ ++ q :: B₃ := by simp [hl2_eq, A₃, B₃, reverse_append, append_assoc]
  have hA3_ne : A₃ ≠ [] := by simp [A₃]
  set l₃ : List V := A₃.reverse ++ q :: B₃
  have hb3 : BackbiteAt G l₂.reverse l₃ := by
    rw [hl2_rev]; exact backbiteAt_append (by simp [A₃]; omega) (by simpa [A₃] using R.sub hp'q)
  have hr3 : rungs D l₃ = L - 2 := by
    have := rungs_backbite_rail_rm_rung (D := D) (B := B₃) (x := q) hA3_ne
      (by simp [A₃, hp'q]) (by simp [A₃]; exact fun h => hqu_nr h.symm)
    change rungs D l₃ + 1 = rungs D (A₃ ++ q :: B₃) at this
    rw [← hl2_rev, rungs_reverse, hr2] at this; omega
  have hl3_eq : l₃ = u :: (M₃ ++ [e, p] ++ M₄.reverse ++ [e₂, w] ++ M₁.reverse ++ [p', q, q₀] ++ M₂.reverse ++ [w']) := by
    simp [l₃, A₃, B₃, reverse_append, append_assoc]
  have hdist : lineDist d (R.line u) (R.line w') ≤ 2 := by
    have h1 := R.lineDist_step_le_of_adj hqu_g w'
    have hqp' : lineDist d (R.line w') (R.line q) = 1 := by
      rw [lineDist_comm, R.lineDist_rail_eq hp'q.symm, hl_p'w']
    rw [hqp'] at h1
    rw [lineDist_comm]
    exact h1
  have hl3_lev : R.level l₃ ≤ L := by
    rw [R.level_of_eq hl3_eq,
        show (u :: (M₃ ++ [e, p] ++ M₄.reverse ++ [e₂, w] ++ M₁.reverse ++ [p', q, q₀] ++ M₂.reverse ++ [w'])).getLast (by simp) = w' by simp,
        hr3]; omega
  refine ⟨l₃, ?_, hr3, ⟨by simp [hl3_eq], ?_⟩⟩
  · exact (bounded_backbite_rev R.level_reverse hb1 (le_of_eq hl0_lev) (le_of_eq hl1_lev)).trans
      ((BoundedLinked.backbite hb2 (le_of_eq hl1_lev) (le_of_eq hl2_lev)).trans
        (bounded_backbite_rev R.level_reverse hb3 (le_of_eq hl2_lev) hl3_lev))
  · rw [show l₃.head (by simp [hl3_eq]) = u by simp [hl3_eq],
        show l₃.getLast (by simp [hl3_eq]) = w' by simp [hl3_eq]]
    exact hdist

/-- **Four-move escape for tight-no-box rows.**
Same setup as `three_move_tight_no_box`, except `w - w'` is a rail (so after Move 2 we have
`L` rungs on `line(p')`, `level = L`, and after Move 3 we have `L - 1` rungs, `level = L`). If
`w'` has a rail gap `w' - w''` sitting in the arc after `u` (before `p'`) with its `w'`-side
neighbour `z` joined to `w''` by a rung, then Move 4 (`w' - w''`, cutting `z - w''`) yields
`L - 2` rungs and ends at most `2` lines apart (`level ≤ L`). -/
theorem four_move_rail_then_gap (hd : 2 ≤ d)
    {p p' q q₀ u e e₂ w w' w'' z : V} {M₁ M₂ M₃ M₄ : List V} {L : ℕ}
    (hL : rungs D (p' :: M₁ ++ [w, w'] ++ M₂ ++ [q₀, q, u] ++ M₃ ++ [e, e₂] ++ M₄ ++ [p]) = L - 1)
    (hLpos : 2 ≤ L)
    (hpp'_g : G.Adj p p') (hpp'_nr : ¬ D.Adj p p')
    (hpe : D.Adj p e) (hee₂ : D.Adj e e₂)
    (hp'q : D.Adj p' q) (hqu_g : G.Adj q u) (hqu_nr : ¬ D.Adj q u)
    (he₂w_g : G.Adj e₂ w) (he₂w_nr : ¬ D.Adj e₂ w)
    (hww'_r : D.Adj w w')
    (hw_line : (d : ℤ) ∣ R.line w - R.line p')
    (hw'w'' : D.Adj w' w'') (hzw''_g : G.Adj z w'') (hzw''_nr : ¬ D.Adj z w'')
    (hsplit : ∃ X Y : List V,
      w' :: M₂ ++ [q₀, q, p'] ++ M₁ ++ [w, e₂] ++ M₄ ++ [p, e] ++ M₃.reverse ++ [u] =
        X ++ [z, w''] ++ Y) :
    let l₀ := p' :: M₁ ++ [w, w'] ++ M₂ ++ [q₀, q, u] ++ M₃ ++ [e, e₂] ++ M₄ ++ [p]
    ∃ l₄, BoundedLinked G R.level L l₀ l₄ ∧
      rungs D l₄ = L - 2 ∧
      (∃ hne : l₄ ≠ [], lineDist d (R.line (l₄.head hne)) (R.line (l₄.getLast hne)) ≤ 2) := by
  intro l₀
  have hl_p : lineDist d (R.line p) (R.line p') = 1 := R.lineDist_adj_rung hd hpp'_g hpp'_nr
  have hl_w'_p' : lineDist d (R.line w') (R.line p') = 0 := by
    rw [R.lineDist_rail_eq hww'_r.symm,
        lineDist_congr hw_line (show (d : ℤ) ∣ R.line p' - R.line p' by simp), lineDist_self]
  have hl0_lev : R.level l₀ = L := by
    rw [R.level_of_eq (show l₀ = p' :: (M₁ ++ [w, w'] ++ M₂ ++ [q₀, q, u] ++ M₃ ++ [e, e₂] ++ M₄ ++ [p]) from rfl),
        show (p' :: (M₁ ++ [w, w'] ++ M₂ ++ [q₀, q, u] ++ M₃ ++ [e, e₂] ++ M₄ ++ [p])).getLast (by simp) = p by simp,
        hL, lineDist_comm, hl_p]; omega
  set A₁ : List V := p :: M₄.reverse ++ [e₂]
  set B₁ : List V := M₃.reverse ++ [u, q, q₀] ++ M₂.reverse ++ [w', w] ++ M₁.reverse ++ [p']
  have hl0_rev : l₀.reverse = A₁ ++ e :: B₁ := by simp [l₀, A₁, B₁, reverse_append, append_assoc]
  have hA1_ne : A₁ ≠ [] := by simp [A₁]
  set l₁ : List V := A₁.reverse ++ e :: B₁
  have hb1 : BackbiteAt G l₀.reverse l₁ := by
    rw [hl0_rev]; exact backbiteAt_append (by simp [A₁]) (by simpa [A₁] using R.sub hpe)
  have hr1 : rungs D l₁ = L - 1 := by
    have := rungs_backbite_rail_rm_rail (D := D) (B := B₁) (x := e) hA1_ne
      (by simp [A₁, hpe]) (by simp [A₁, hee₂.symm])
    change rungs D l₁ = rungs D (A₁ ++ e :: B₁) at this
    rw [← hl0_rev, rungs_reverse, hL] at this; exact this
  have hl1_eq : l₁ = e₂ :: (M₄ ++ [p, e] ++ M₃.reverse ++ [u, q, q₀] ++ M₂.reverse ++ [w', w] ++ M₁.reverse ++ [p']) := by
    simp [l₁, A₁, B₁, reverse_append, append_assoc]
  have hl1_lev : R.level l₁ = L := by
    rw [R.level_of_eq hl1_eq,
        show (e₂ :: (M₄ ++ [p, e] ++ M₃.reverse ++ [u, q, q₀] ++ M₂.reverse ++ [w', w] ++ M₁.reverse ++ [p'])).getLast (by simp) = p' by simp,
        hr1, R.lineDist_rail_eq hee₂.symm, R.lineDist_rail_eq hpe.symm, hl_p]; omega
  set A₂ : List V := e₂ :: M₄ ++ [p, e] ++ M₃.reverse ++ [u, q, q₀] ++ M₂.reverse ++ [w']
  set B₂ : List V := M₁.reverse ++ [p']
  have hl1_split : l₁ = A₂ ++ w :: B₂ := by simp [hl1_eq, A₂, B₂, append_assoc]
  have hA2_ne : A₂ ≠ [] := by simp [A₂]
  set l₂ : List V := A₂.reverse ++ w :: B₂
  have hb2 : BackbiteAt G l₁ l₂ := by
    rw [hl1_split]; exact backbiteAt_append (by simp [A₂]; omega) (by simpa [A₂] using he₂w_g)
  have hr2 : rungs D l₂ = L := by
    have := rungs_backbite_rung_rm_rail (D := D) (B := B₂) (x := w) hA2_ne
      (by simp [A₂, he₂w_nr]) (by simp [A₂, hww'_r.symm])
    change rungs D l₂ = rungs D (A₂ ++ w :: B₂) + 1 at this
    rw [← hl1_split, hr1] at this; omega
  have hl2_eq : l₂ = w' :: (M₂ ++ [q₀, q, u] ++ M₃ ++ [e, p] ++ M₄.reverse ++ [e₂, w] ++ M₁.reverse ++ [p']) := by
    simp [l₂, A₂, B₂, reverse_append, append_assoc]
  have hl2_lev : R.level l₂ = L := by
    rw [R.level_of_eq hl2_eq,
        show (w' :: (M₂ ++ [q₀, q, u] ++ M₃ ++ [e, p] ++ M₄.reverse ++ [e₂, w] ++ M₁.reverse ++ [p'])).getLast (by simp) = p' by simp,
        hr2, hl_w'_p']; omega
  set A₃ : List V := p' :: M₁ ++ [w, e₂] ++ M₄ ++ [p, e] ++ M₃.reverse ++ [u]
  set B₃ : List V := q₀ :: M₂.reverse ++ [w']
  have hl2_rev : l₂.reverse = A₃ ++ q :: B₃ := by simp [hl2_eq, A₃, B₃, reverse_append, append_assoc]
  have hA3_ne : A₃ ≠ [] := by simp [A₃]
  set l₃ : List V := A₃.reverse ++ q :: B₃
  have hb3 : BackbiteAt G l₂.reverse l₃ := by
    rw [hl2_rev]; exact backbiteAt_append (by simp [A₃]; omega) (by simpa [A₃] using R.sub hp'q)
  have hr3 : rungs D l₃ = L - 1 := by
    have := rungs_backbite_rail_rm_rung (D := D) (B := B₃) (x := q) hA3_ne
      (by simp [A₃, hp'q]) (by simp [A₃]; exact fun h => hqu_nr h.symm)
    change rungs D l₃ + 1 = rungs D (A₃ ++ q :: B₃) at this
    rw [← hl2_rev, rungs_reverse, hr2] at this; omega
  have hl3_rev_eq : l₃.reverse =
      w' :: (M₂ ++ [q₀, q, p'] ++ M₁ ++ [w, e₂] ++ M₄ ++ [p, e] ++ M₃.reverse ++ [u]) := by
    simp [l₃, A₃, B₃, reverse_append, append_assoc]
  have hl_w'_u : lineDist d (R.line w') (R.line u) = 1 := by
    rw [R.lineDist_rail_eq hww'_r.symm,
        lineDist_congr hw_line (show (d : ℤ) ∣ R.line u - R.line u by simp),
        R.lineDist_rail_eq hp'q, R.lineDist_adj_rung hd hqu_g hqu_nr]
  have hl3_lev : R.level l₃ = L := by
    rw [← R.level_reverse, R.level_of_eq hl3_rev_eq,
        show (w' :: (M₂ ++ [q₀, q, p'] ++ M₁ ++ [w, e₂] ++ M₄ ++ [p, e] ++ M₃.reverse ++ [u])).getLast (by simp) = u by simp,
        rungs_reverse, hr3, hl_w'_u]; omega
  obtain ⟨X, Y, hXY⟩ := hsplit
  have hX_ne : X ≠ [] := by
    intro hX; subst hX
    simp only [nil_append] at hXY
    exact hzw''_nr (by injection hXY with h1; exact h1 ▸ hw'w'')
  have hX_head : X.head hX_ne = w' := by
    cases X with
    | nil => exact absurd rfl hX_ne
    | cons a t => simpa using (congrArg List.head? hXY).symm
  set A₄ : List V := X ++ [z]
  have hA4_ne : A₄ ≠ [] := by simp [A₄]
  have hA4_len : 2 ≤ A₄.length := by
    have : 1 ≤ X.length := length_pos_of_ne_nil hX_ne
    simp [A₄]; omega
  have hA4_head : A₄.head hA4_ne = w' := by
    rw [head_append_of_ne_nil hX_ne, hX_head]
  have hA4_last : A₄.getLast hA4_ne = z := by simp [A₄]
  have hl3_split : l₃.reverse = A₄ ++ w'' :: Y := by
    rw [hl3_rev_eq]; simpa [A₄, append_assoc] using hXY
  set l₄ : List V := A₄.reverse ++ w'' :: Y
  have hb4 : BackbiteAt G l₃.reverse l₄ := by
    rw [hl3_split]
    exact backbiteAt_append hA4_len (by
      rw [← head_eq_getElem hA4_ne, hA4_head]; exact R.sub hw'w'')
  have hr4 : rungs D l₄ = L - 2 := by
    have := rungs_backbite_rail_rm_rung (D := D) (B := Y) (x := w'') hA4_ne
      (by rwa [hA4_head]) (by rw [hA4_last]; exact hzw''_nr)
    change rungs D l₄ + 1 = rungs D (A₄ ++ w'' :: Y) at this
    rw [← hl3_split, rungs_reverse, hr3] at this; omega
  have hdist_end : ∃ hne : l₄ ≠ [], lineDist d (R.line (l₄.head hne)) (R.line (l₄.getLast hne)) ≤ 2 := by
    have hl4_eq : l₄ = z :: (X.reverse ++ w'' :: Y) := by simp [l₄, A₄, reverse_append]
    refine ⟨by simp [hl4_eq], ?_⟩
    rw [show l₄.head (by simp [hl4_eq]) = z by simp [hl4_eq]]
    cases Y with
    | nil =>
      have hl : l₄.getLast (by simp [hl4_eq]) = w'' := by simp [hl4_eq]
      rw [hl, R.lineDist_adj_rung hd hzw''_g hzw''_nr]; omega
    | cons y yt =>
      have hlast_y : (w'' :: y :: yt).getLast (by simp) = u := by
        have h1 : (X ++ [z, w''] ++ y :: yt).getLast? = some u := by
          rw [← hXY, getLast?_eq_some_getLast (by simp)]
          simp
        have h2 : (X ++ [z, w''] ++ y :: yt).getLast? = some ((w'' :: y :: yt).getLast (by simp)) := by
          rw [getLast?_append_of_ne_nil _ (cons_ne_nil y yt),
              getLast?_eq_some_getLast (cons_ne_nil y yt)]
          simp
        exact Option.some.inj (h2.symm.trans h1)
      have hl : l₄.getLast (by simp [hl4_eq]) = u := by
        have h1 : (A₄.reverse ++ w'' :: y :: yt).getLast? = some ((w'' :: y :: yt).getLast (by simp)) := by
          rw [getLast?_append_of_ne_nil _ (cons_ne_nil w'' _),
              getLast?_eq_some_getLast (cons_ne_nil w'' _)]
        have h2 : l₄.getLast? = some (l₄.getLast (by simp [hl4_eq])) :=
          getLast?_eq_some_getLast (by simp [hl4_eq])
        exact Option.some.inj (h2.symm.trans (h1.trans (congrArg some hlast_y)))
      rw [hl]
      have ht := R.lineDist_step_le_of_adj hzw''_g.symm u
      have hw''u : lineDist d (R.line u) (R.line w'') = 1 := by
        rw [lineDist_comm, R.lineDist_rail_eq hw'w''.symm, hl_w'_u]
      rw [hw''u, lineDist_comm d (R.line u) (R.line z)] at ht
      exact ht
  have hl4_lev : R.level l₄ ≤ L := by
    obtain ⟨hne, hd2⟩ := hdist_end
    rw [R.level_eq_head_last hne, hr4]; omega
  refine ⟨l₄, ?_, hr4, hdist_end⟩
  exact (bounded_backbite_rev R.level_reverse hb1 (le_of_eq hl0_lev) (le_of_eq hl1_lev)).trans
    ((BoundedLinked.backbite hb2 (le_of_eq hl1_lev) (le_of_eq hl2_lev)).trans
      ((bounded_backbite_rev R.level_reverse hb3 (le_of_eq hl2_lev) (le_of_eq hl3_lev)).trans
        (bounded_backbite_rev R.level_reverse hb4 (le_of_eq hl3_lev) hl4_lev)))

/-- **Pure-rail flip step.**
Suppose a path `l` with `L - 1` rungs has ends `x` and `p'` on adjacent lines (`level = L`),
`p' - q` is a rail gap with `q` preceded by its rung `u - q`, and `x - y` is a rail edge such that
`y` lies strictly between `q` and `p'` on `l` (`rm - y` a rail on the `q`-side of `y`).
Two rail backbites (`x - y` reversing `q` so `u - q` faces `p'`, then `p' - q` cutting `u - q`)
stay at `level ≤ L` and yield `L - 2` rungs with ends at most `2` lines apart. -/
theorem rail_flip_step
    {x y rm p' q u : V} {A M B : List V} {L : ℕ}
    (hL : rungs D (x :: A ++ [u, q] ++ M ++ [rm, y] ++ B ++ [p']) = L - 1)
    (hLpos : 2 ≤ L)
    (hxy : D.Adj x y) (hrmy : D.Adj rm y)
    (hp'q : D.Adj p' q) (huq_g : G.Adj u q) (huq_nr : ¬ D.Adj u q)
    (hdist0 : lineDist d (R.line x) (R.line p') = 1) :
    let l₀ := x :: A ++ [u, q] ++ M ++ [rm, y] ++ B ++ [p']
    ∃ l₂, BoundedLinked G R.level L l₀ l₂ ∧
      rungs D l₂ = L - 2 ∧
      (∃ hne : l₂ ≠ [], lineDist d (R.line (l₂.head hne)) (R.line (l₂.getLast hne)) ≤ 2) := by
  intro l₀
  have hl0_lev : R.level l₀ = L := by
    rw [R.level_of_eq (show l₀ = x :: (A ++ [u, q] ++ M ++ [rm, y] ++ B ++ [p']) from rfl),
        show (x :: (A ++ [u, q] ++ M ++ [rm, y] ++ B ++ [p'])).getLast (by simp) = p' by simp,
        hL, hdist0]; omega
  set A₁ : List V := x :: A ++ [u, q] ++ M ++ [rm]
  set B₁ : List V := B ++ [p']
  have hl0_split : l₀ = A₁ ++ y :: B₁ := by simp [l₀, A₁, B₁, append_assoc]
  have hA1_ne : A₁ ≠ [] := by simp [A₁]
  set l₁ : List V := A₁.reverse ++ y :: B₁
  have hb1 : BackbiteAt G l₀ l₁ := by
    rw [hl0_split]; exact backbiteAt_append (by simp [A₁]; omega) (by simpa [A₁] using R.sub hxy)
  have hr1 : rungs D l₁ = L - 1 := by
    have := rungs_backbite_rail_rm_rail (D := D) (B := B₁) (x := y) hA1_ne
      (by simp [A₁, hxy]) (by simp [A₁, hrmy])
    change rungs D l₁ = rungs D (A₁ ++ y :: B₁) at this
    rw [← hl0_split, hL] at this; exact this
  have hl1_eq : l₁ = rm :: (M.reverse ++ [q, u] ++ A.reverse ++ [x, y] ++ B ++ [p']) := by
    simp [l₁, A₁, B₁, reverse_append, append_assoc]
  have hl1_lev : R.level l₁ = L := by
    rw [R.level_of_eq hl1_eq,
        show (rm :: (M.reverse ++ [q, u] ++ A.reverse ++ [x, y] ++ B ++ [p'])).getLast (by simp) = p' by simp,
        hr1, R.lineDist_rail_eq hrmy, R.lineDist_rail_eq hxy.symm, hdist0]; omega
  set A₂ : List V := p' :: B.reverse ++ [y, x] ++ A ++ [u]
  set B₂ : List V := M ++ [rm]
  have hl1_rev : l₁.reverse = A₂ ++ q :: B₂ := by simp [hl1_eq, A₂, B₂, reverse_append, append_assoc]
  have hA2_ne : A₂ ≠ [] := by simp [A₂]
  have hA2_len : 2 ≤ A₂.length := by simp [A₂]; omega
  set l₂ : List V := A₂.reverse ++ q :: B₂
  have hb2 : BackbiteAt G l₁.reverse l₂ := by
    rw [hl1_rev]; exact backbiteAt_append hA2_len (by simpa [A₂] using R.sub hp'q)
  have hr2 : rungs D l₂ = L - 2 := by
    have := rungs_backbite_rail_rm_rung (D := D) (B := B₂) (x := q) hA2_ne
      (by simp [A₂, hp'q]) (by simp [A₂, huq_nr])
    change rungs D l₂ + 1 = rungs D (A₂ ++ q :: B₂) at this
    rw [← hl1_rev, rungs_reverse, hr1] at this; omega
  have hl2_eq : l₂ = u :: (A.reverse ++ [x, y] ++ B ++ [p', q] ++ M ++ [rm]) := by
    simp [l₂, A₂, B₂, reverse_append, append_assoc]
  have hdist : lineDist d (R.line u) (R.line rm) ≤ 2 := by
    have ht := R.lineDist_step_le_of_adj huq_g.symm rm
    have hq_rm : lineDist d (R.line rm) (R.line q) = 1 := by
      rw [R.lineDist_rail_eq hrmy, R.lineDist_rail_eq hxy.symm,
          lineDist_comm d (R.line x) (R.line q), R.lineDist_rail_eq hp'q.symm,
          lineDist_comm, hdist0]
    rw [hq_rm, lineDist_comm d (R.line rm) (R.line u)] at ht
    exact ht
  have hl2_lev : R.level l₂ ≤ L := by
    rw [R.level_of_eq hl2_eq,
        show (u :: (A.reverse ++ [x, y] ++ B ++ [p', q] ++ M ++ [rm])).getLast (by simp) = rm by simp,
        hr2]; omega
  refine ⟨l₂, ?_, hr2, ⟨by simp [hl2_eq], ?_⟩⟩
  · exact (BoundedLinked.backbite hb1 (le_of_eq hl0_lev) (le_of_eq hl1_lev)).trans
      (bounded_backbite_rev R.level_reverse hb2 (le_of_eq hl1_lev) hl2_lev)
  · rw [show l₂.head (by simp [hl2_eq]) = u by simp [hl2_eq],
        show l₂.getLast (by simp [hl2_eq]) = rm by simp [hl2_eq]]
    exact hdist

/-! ### Non-tight closed rows -/

/-- **Parallel gap.**
Open a closed row with `L` rungs at a rung `x → y`, where `x - x'` is a rail gap and `x' - y'`
is a rung: `l₀ = y :: M₁ ++ [x', y'] ++ M₂ ++ [x]`. One backbite (`x - x'`, cutting `x' - y'`)
stays at `level ≤ L` and yields `L - 2` rungs with ends `y', y` at most `2` lines apart. -/
theorem parallel_gap_lowers (hd : 2 ≤ d)
    {x y x' y' : V} {M₁ M₂ : List V} {L : ℕ}
    (hL : rungs D (y :: M₁ ++ [x', y'] ++ M₂ ++ [x]) = L - 1) (hLpos : 2 ≤ L)
    (hxy_g : G.Adj x y) (hxy_nr : ¬ D.Adj x y)
    (hxx' : D.Adj x x')
    (hx'y'_g : G.Adj x' y') (hx'y'_nr : ¬ D.Adj x' y') :
    let l₀ := y :: M₁ ++ [x', y'] ++ M₂ ++ [x]
    ∃ l₁, BoundedLinked G R.level L l₀ l₁ ∧
      rungs D l₁ = L - 2 ∧
      (∃ hne : l₁ ≠ [], lineDist d (R.line (l₁.head hne)) (R.line (l₁.getLast hne)) ≤ 2) := by
  intro l₀
  have hl_xy : lineDist d (R.line x) (R.line y) = 1 := R.lineDist_adj_rung hd hxy_g hxy_nr
  have hl0_lev : R.level l₀ = L := by
    rw [R.level_of_eq (show l₀ = y :: (M₁ ++ [x', y'] ++ M₂ ++ [x]) from rfl),
        show (y :: (M₁ ++ [x', y'] ++ M₂ ++ [x])).getLast (by simp) = x by simp,
        hL, lineDist_comm, hl_xy]; omega
  set A : List V := x :: M₂.reverse ++ [y']
  set B : List V := M₁.reverse ++ [y]
  have hl0_rev : l₀.reverse = A ++ x' :: B := by simp [l₀, A, B, reverse_append, append_assoc]
  have hA_ne : A ≠ [] := by simp [A]
  set l₁ : List V := A.reverse ++ x' :: B
  have hb : BackbiteAt G l₀.reverse l₁ := by
    rw [hl0_rev]; exact backbiteAt_append (by simp [A]) (by simpa [A] using R.sub hxx')
  have hr1 : rungs D l₁ = L - 2 := by
    have := rungs_backbite_rail_rm_rung (D := D) (B := B) (x := x') hA_ne
      (by simp [A, hxx']) (by simp [A]; exact fun h => hx'y'_nr h.symm)
    change rungs D l₁ + 1 = rungs D (A ++ x' :: B) at this
    rw [← hl0_rev, rungs_reverse, hL] at this; omega
  have hl1_eq : l₁ = y' :: (M₂ ++ [x, x'] ++ M₁.reverse ++ [y]) := by
    simp [l₁, A, B, reverse_append, append_assoc]
  have hdist : lineDist d (R.line y') (R.line y) ≤ 2 := by
    have ht := R.lineDist_step_le_of_adj hx'y'_g y
    have hxx'y : lineDist d (R.line y) (R.line x') = 1 := by
      rw [lineDist_comm, R.lineDist_rail_eq hxx'.symm, hl_xy]
    rw [hxx'y] at ht; rwa [lineDist_comm]
  have hl1_lev : R.level l₁ ≤ L := by
    rw [R.level_of_eq hl1_eq,
        show (y' :: (M₂ ++ [x, x'] ++ M₁.reverse ++ [y])).getLast (by simp) = y by simp, hr1]
    omega
  refine ⟨l₁, bounded_backbite_rev R.level_reverse hb (le_of_eq hl0_lev) hl1_lev, hr1,
    ⟨by simp [hl1_eq], ?_⟩⟩
  rw [show l₁.head (by simp [hl1_eq]) = y' by simp [hl1_eq],
      show l₁.getLast (by simp [hl1_eq]) = y by simp [hl1_eq]]
  exact hdist

/-- **Crossing at a rung.**
Open a closed row with `L` rungs at a rung `x → y`, yielding
`l₀ = y :: M₁ ++ [n, n₂] ++ M₂ ++ [q, q'] ++ M₃ ++ [x]`, where `x - n` and `y - q` are rail gaps,
`n - n₂` is a rail, and `q - q'` is a rung. Two rail backbites (`x - n`, then `y - q` cutting
`q - q'`) staying at `level ≤ L` yield `L - 2` rungs and ends `q', n₂` at most `2` lines apart. -/
theorem crossing_rung_lowers (hd : 2 ≤ d)
    {x y n n₂ q q' : V} {M₁ M₂ M₃ : List V} {L : ℕ}
    (hL : rungs D (y :: M₁ ++ [n, n₂] ++ M₂ ++ [q, q'] ++ M₃ ++ [x]) = L - 1) (hLpos : 2 ≤ L)
    (hxy_g : G.Adj x y) (hxy_nr : ¬ D.Adj x y)
    (hxn : D.Adj x n) (hnn₂ : D.Adj n n₂)
    (hyq : D.Adj y q) (hqq'_g : G.Adj q q') (hqq'_nr : ¬ D.Adj q q') :
    let l₀ := y :: M₁ ++ [n, n₂] ++ M₂ ++ [q, q'] ++ M₃ ++ [x]
    ∃ l₂, BoundedLinked G R.level L l₀ l₂ ∧
      rungs D l₂ = L - 2 ∧
      (∃ hne : l₂ ≠ [], lineDist d (R.line (l₂.head hne)) (R.line (l₂.getLast hne)) ≤ 2) := by
  intro l₀
  have hl_xy : lineDist d (R.line x) (R.line y) = 1 := R.lineDist_adj_rung hd hxy_g hxy_nr
  have hl0_lev : R.level l₀ = L := by
    rw [R.level_of_eq (show l₀ = y :: (M₁ ++ [n, n₂] ++ M₂ ++ [q, q'] ++ M₃ ++ [x]) from rfl),
        show (y :: (M₁ ++ [n, n₂] ++ M₂ ++ [q, q'] ++ M₃ ++ [x])).getLast (by simp) = x by simp,
        hL, lineDist_comm, hl_xy]; omega
  -- Move 1 (at x): add gap x-n, remove rail n₂-n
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
  have hl_n₂y : lineDist d (R.line n₂) (R.line y) = 1 := by
    rw [R.lineDist_rail_eq hnn₂.symm, R.lineDist_rail_eq hxn.symm, hl_xy]
  have hl1_lev : R.level l₁ = L := by
    rw [R.level_of_eq hl1_eq,
        show (n₂ :: (M₂ ++ [q, q'] ++ M₃ ++ [x, n] ++ M₁.reverse ++ [y])).getLast (by simp) = y by simp,
        hr1, hl_n₂y]; omega
  -- Move 2 (at y): add gap y-q, remove rung q'-q
  set A₂ : List V := y :: M₁ ++ [n, x] ++ M₃.reverse ++ [q']
  set B₂ : List V := M₂.reverse ++ [n₂]
  have hl1_rev : l₁.reverse = A₂ ++ q :: B₂ := by simp [hl1_eq, A₂, B₂, reverse_append, append_assoc]
  have hA2_ne : A₂ ≠ [] := by simp [A₂]
  set l₂ : List V := A₂.reverse ++ q :: B₂
  have hb2 : BackbiteAt G l₁.reverse l₂ := by
    rw [hl1_rev]; exact backbiteAt_append (by simp [A₂]; omega) (by simpa [A₂] using R.sub hyq)
  have hr2 : rungs D l₂ = L - 2 := by
    have := rungs_backbite_rail_rm_rung (D := D) (B := B₂) (x := q) hA2_ne
      (by simp [A₂, hyq]) (by simp [A₂]; exact fun h => hqq'_nr h.symm)
    change rungs D l₂ + 1 = rungs D (A₂ ++ q :: B₂) at this
    rw [← hl1_rev, rungs_reverse, hr1] at this; omega
  have hl2_eq : l₂ = q' :: (M₃ ++ [x, n] ++ M₁.reverse ++ [y, q] ++ M₂.reverse ++ [n₂]) := by
    simp [l₂, A₂, B₂, reverse_append, append_assoc]
  have hdist : lineDist d (R.line q') (R.line n₂) ≤ 2 := by
    have ht := R.lineDist_step_le_of_adj hqq'_g n₂
    have hqn₂ : lineDist d (R.line n₂) (R.line q) = 1 := by
      rw [lineDist_comm, R.lineDist_rail_eq hyq.symm, lineDist_comm, hl_n₂y]
    rw [hqn₂] at ht; rwa [lineDist_comm]
  have hl2_lev : R.level l₂ ≤ L := by
    rw [R.level_of_eq hl2_eq,
        show (q' :: (M₃ ++ [x, n] ++ M₁.reverse ++ [y, q] ++ M₂.reverse ++ [n₂])).getLast (by simp) = n₂ by simp,
        hr2]; omega
  refine ⟨l₂, ?_, hr2, ⟨by simp [hl2_eq], ?_⟩⟩
  · exact (bounded_backbite_rev R.level_reverse hb1 (le_of_eq hl0_lev) (le_of_eq hl1_lev)).trans
      (bounded_backbite_rev R.level_reverse hb2 (le_of_eq hl1_lev) hl2_lev)
  · rw [show l₂.head (by simp [hl2_eq]) = q' by simp [hl2_eq],
        show l₂.getLast (by simp [hl2_eq]) = n₂ by simp [hl2_eq]]
    exact hdist

/-! ### End of a slide: two interlaced boxes -/

/-- **Two interlaced boxes at a single-note run close to `L - 4` rungs.**
Open a closed row with `L` rungs at `p → p'`, yielding
`l₀ = p' :: M₁ ++ [r₂, r] ++ M₂ ++ [q', q, t] ++ M₃ ++ [p]`, where:
* `p - q`, `p' - q'`, `q - r`, `t - r₂` are rails, and
* `p - p'`, `q' - q`, `q - t`, `r₂ - r` are rungs.

Three backbites (`p - q`, `t - r₂`, `r - q`) staying at `level ≤ L` yield a **closed** row
with `L - 4` rungs (`level = L - 4`, ends `q'` and `p'` joined by the rail `p' - q'`). -/
theorem box_pair_closes (hd : 2 ≤ d)
    {p p' q q' t r r₂ : V} {M₁ M₂ M₃ : List V} {L : ℕ}
    (hL : rungs D (p' :: M₁ ++ [r₂, r] ++ M₂ ++ [q', q, t] ++ M₃ ++ [p]) = L - 1) (hLpos : 4 ≤ L)
    (hpp'_g : G.Adj p p') (hpp'_nr : ¬ D.Adj p p')
    (hpq : D.Adj p q) (hp'q' : D.Adj p' q') (hqr : D.Adj q r) (htr₂ : D.Adj t r₂)
    (hqt_g : G.Adj q t) (hqt_nr : ¬ D.Adj q t)
    (hr₂r_nr : ¬ D.Adj r₂ r)
    (hqq'_nr : ¬ D.Adj q q') :
    let l₀ := p' :: M₁ ++ [r₂, r] ++ M₂ ++ [q', q, t] ++ M₃ ++ [p]
    let l₃ := q' :: M₂.reverse ++ [r, q, p] ++ M₃.reverse ++ [t, r₂] ++ M₁.reverse ++ [p']
    BoundedLinked G R.level L l₀ l₃ ∧ rungs D l₃ = L - 4 ∧ R.level l₃ = L - 4 ∧
      D.Adj q' p' := by
  intro l₀ l₃
  have hl_p : lineDist d (R.line p) (R.line p') = 1 := R.lineDist_adj_rung hd hpp'_g hpp'_nr
  have hl0_lev : R.level l₀ = L := by
    rw [R.level_of_eq (show l₀ = p' :: (M₁ ++ [r₂, r] ++ M₂ ++ [q', q, t] ++ M₃ ++ [p]) from rfl),
        show (p' :: (M₁ ++ [r₂, r] ++ M₂ ++ [q', q, t] ++ M₃ ++ [p])).getLast (by simp) = p by simp,
        hL, lineDist_comm, hl_p]; omega
  -- Move 1 (at p): add rail p-q, remove rung t-q
  set A₁ : List V := p :: M₃.reverse ++ [t]
  set B₁ : List V := q' :: M₂.reverse ++ [r, r₂] ++ M₁.reverse ++ [p']
  have hl0_rev : l₀.reverse = A₁ ++ q :: B₁ := by simp [l₀, A₁, B₁, reverse_append, append_assoc]
  have hA1_ne : A₁ ≠ [] := by simp [A₁]
  set l₁ : List V := A₁.reverse ++ q :: B₁
  have hb1 : BackbiteAt G l₀.reverse l₁ := by
    rw [hl0_rev]; exact backbiteAt_append (by simp [A₁]) (by simpa [A₁] using R.sub hpq)
  have hr1 : rungs D l₁ = L - 2 := by
    have := rungs_backbite_rail_rm_rung (D := D) (B := B₁) (x := q) hA1_ne
      (by simp [A₁, hpq]) (by simp [A₁]; exact fun h => hqt_nr h.symm)
    change rungs D l₁ + 1 = rungs D (A₁ ++ q :: B₁) at this
    rw [← hl0_rev, rungs_reverse, hL] at this; omega
  have hl1_eq : l₁ = t :: (M₃ ++ [p, q, q'] ++ M₂.reverse ++ [r, r₂] ++ M₁.reverse ++ [p']) := by
    simp [l₁, A₁, B₁, reverse_append, append_assoc]
  have hl1_lev : R.level l₁ ≤ L := by
    rw [R.level_of_eq hl1_eq,
        show (t :: (M₃ ++ [p, q, q'] ++ M₂.reverse ++ [r, r₂] ++ M₁.reverse ++ [p'])).getLast (by simp) = p' by simp,
        hr1]
    have ht := R.lineDist_step_le_of_adj hqt_g p'
    have hqp' : lineDist d (R.line p') (R.line q) = 1 := by
      rw [lineDist_comm, R.lineDist_rail_eq hpq.symm, hl_p]
    rw [hqp', lineDist_comm d (R.line p') (R.line t)] at ht; omega
  -- Move 2 (at t): add rail t-r₂, remove rung r-r₂
  set A₂ : List V := t :: M₃ ++ [p, q, q'] ++ M₂.reverse ++ [r]
  set B₂ : List V := M₁.reverse ++ [p']
  have hl1_split : l₁ = A₂ ++ r₂ :: B₂ := by simp [hl1_eq, A₂, B₂, append_assoc]
  have hA2_ne : A₂ ≠ [] := by simp [A₂]
  set l₂ : List V := A₂.reverse ++ r₂ :: B₂
  have hb2 : BackbiteAt G l₁ l₂ := by
    rw [hl1_split]; exact backbiteAt_append (by simp [A₂]; omega) (by simpa [A₂] using R.sub htr₂)
  have hr2 : rungs D l₂ = L - 3 := by
    have := rungs_backbite_rail_rm_rung (D := D) (B := B₂) (x := r₂) hA2_ne
      (by simp [A₂, htr₂]) (by simp [A₂]; exact fun h => hr₂r_nr h.symm)
    change rungs D l₂ + 1 = rungs D (A₂ ++ r₂ :: B₂) at this
    rw [← hl1_split, hr1] at this; omega
  have hl2_eq : l₂ = r :: (M₂ ++ [q', q, p] ++ M₃.reverse ++ [t, r₂] ++ M₁.reverse ++ [p']) := by
    simp [l₂, A₂, B₂, reverse_append, append_assoc]
  have hl_rp' : lineDist d (R.line r) (R.line p') = 1 := by
    rw [R.lineDist_rail_eq hqr.symm, R.lineDist_rail_eq hpq.symm, hl_p]
  have hl2_lev : R.level l₂ ≤ L := by
    rw [R.level_of_eq hl2_eq,
        show (r :: (M₂ ++ [q', q, p] ++ M₃.reverse ++ [t, r₂] ++ M₁.reverse ++ [p'])).getLast (by simp) = p' by simp,
        hr2, hl_rp']; omega
  -- Move 3 (at r): add rail r-q, remove rung q'-q
  set A₃ : List V := r :: M₂ ++ [q']
  set B₃ : List V := p :: M₃.reverse ++ [t, r₂] ++ M₁.reverse ++ [p']
  have hl2_split : l₂ = A₃ ++ q :: B₃ := by simp [hl2_eq, A₃, B₃, append_assoc]
  have hA3_ne : A₃ ≠ [] := by simp [A₃]
  have hl3_def : A₃.reverse ++ q :: B₃ = l₃ := by simp [A₃, B₃, l₃, reverse_append, append_assoc]
  have hb3 : BackbiteAt G l₂ l₃ := by
    rw [← hl3_def, hl2_split]
    exact backbiteAt_append (by simp [A₃]) (by simpa [A₃] using R.sub hqr.symm)
  have hr3 : rungs D l₃ = L - 4 := by
    have := rungs_backbite_rail_rm_rung (D := D) (B := B₃) (x := q) hA3_ne
      (by simp [A₃, hqr.symm]) (by simp [A₃]; exact fun h => hqq'_nr h.symm)
    rw [hl3_def, ← hl2_split, hr2] at this; omega
  have hl3_eq : l₃ = q' :: (M₂.reverse ++ [r, q, p] ++ M₃.reverse ++ [t, r₂] ++ M₁.reverse ++ [p']) := by
    simp [l₃, append_assoc]
  have hl3_lev : R.level l₃ = L - 4 := by
    rw [R.level_of_eq hl3_eq,
        show (q' :: (M₂.reverse ++ [r, q, p] ++ M₃.reverse ++ [t, r₂] ++ M₁.reverse ++ [p'])).getLast (by simp) = p' by simp,
        hr3, R.lineDist_adj_rail hp'q'.symm]; omega
  refine ⟨?_, hr3, hl3_lev, hp'q'.symm⟩
  exact (bounded_backbite_rev R.level_reverse hb1 (le_of_eq hl0_lev) hl1_lev).trans
    ((BoundedLinked.backbite hb2 hl1_lev hl2_lev).trans
      (BoundedLinked.backbite hb3 hl2_lev (by omega)))

/-! ### Arbitrary smooth-for-smooth prefixes (`RailWalk`) -/

/-- One smooth-for-smooth step: either a backbite at the first vertex that adds a rail and removes
a rail, or reversing the path. -/
def RailStep (D : SimpleGraph V) (l l' : List V) : Prop :=
  (∃ A B : List V, ∃ x : V, ∃ hA : 2 ≤ A.length,
    l = A ++ x :: B ∧ l' = A.reverse ++ x :: B ∧
    D.Adj (A[0]'(by omega)) x ∧
    D.Adj (A.getLast (ne_nil_of_length_pos (by omega))) x) ∨
  l' = l.reverse

/-- Any finite sequence of smooth-for-smooth backbites and reversals. -/
def RailWalk (D : SimpleGraph V) : List V → List V → Prop :=
  Relation.ReflTransGen (RailStep D)

theorem RailStep.move (R : Rails d N h G D f) {l l' : List V} (h : RailStep D l l') :
    Move G l l' := by
  rcases h with ⟨A, B, x, hA, rfl, rfl, hadd, _⟩ | rfl
  · exact .inl (backbiteAt_append hA (R.sub hadd))
  · exact .inr rfl

theorem RailStep.rungs {l l' : List V} (h : RailStep D l l') :
    rungs D l' = rungs D l := by
  rcases h with ⟨A, B, x, hA, rfl, rfl, hadd, hrm⟩ | rfl
  · have hAne : A ≠ [] := ne_nil_of_length_pos (by omega)
    exact rungs_backbite_rail_rm_rail hAne (by rwa [head_eq_getElem hAne]) hrm
  · exact rungs_reverse l

theorem RailStep.endLineDist {l l' : List V} (h : RailStep D l l')
    (hl : l ≠ []) (hl' : l' ≠ []) :
    lineDist d (R.line (l'.head hl')) (R.line (l'.getLast hl')) =
      lineDist d (R.line (l.head hl)) (R.line (l.getLast hl)) := by
  rcases h with ⟨A, B, x, hA, rfl, rfl, hadd, hrm⟩ | rfl
  · have hAne : A ≠ [] := ne_nil_of_length_pos (by omega)
    have hAr : A.reverse ≠ [] := by simpa using hAne
    rw [head_append_of_ne_nil hAr, head_reverse, getLast_append_of_ne_nil _ (cons_ne_nil x B),
        head_append_of_ne_nil hAne, getLast_append_of_ne_nil _ (cons_ne_nil x B),
        head_eq_getElem hAne, R.lineDist_rail_eq hrm, R.lineDist_rail_eq hadd]
  · rw [head_reverse hl', getLast_reverse, lineDist_comm]

theorem RailStep.level {l l' : List V} (h : RailStep D l l') :
    R.level l' = R.level l := by
  by_cases hl : l = []
  · subst hl
    rcases h with ⟨A, B, x, hA, hnil, _, _, _⟩ | rfl
    · have : A.length + (B.length + 1) = 0 := by simpa using congrArg List.length hnil.symm
      omega
    · rfl
  · have hl' : l' ≠ [] := by
      rcases h with ⟨A, B, x, hA, _, rfl, _, _⟩ | rfl
      · simp
      · simpa using hl
    rw [R.level_eq_head_last hl', R.level_eq_head_last hl, h.rungs, h.endLineDist R hl hl']

theorem RailStep.ne_nil {l l' : List V} (h : RailStep D l l') (hl : l ≠ []) : l' ≠ [] := by
  rcases h with ⟨A, B, x, _, _, rfl, _, _⟩ | rfl
  · simp
  · simpa using hl

/-- A `RailWalk` preserves `rungs`, `level`, and end-line distance, and stays within
`BoundedLinked G R.level B` for any `B ≥ R.level l₀`. -/
theorem railWalk_preserves {l₀ l : List V} (hw : RailWalk D l₀ l) :
    rungs D l = rungs D l₀ ∧ R.level l = R.level l₀ ∧
    (∀ B, R.level l₀ ≤ B → BoundedLinked G R.level B l₀ l) ∧
    (∀ h0 : l₀ ≠ [], ∃ hl : l ≠ [],
      lineDist d (R.line (l.head hl)) (R.line (l.getLast hl)) =
        lineDist d (R.line (l₀.head h0)) (R.line (l₀.getLast h0))) := by
  induction hw with
  | refl =>
    exact ⟨rfl, rfl, fun B _ => BoundedLinked.refl _ B l₀, fun h0 => ⟨h0, rfl⟩⟩
  | @tail b c _ hstep ih =>
    obtain ⟨hr, hl, hbl, hdist⟩ := ih
    refine ⟨hstep.rungs.trans hr, (hstep.level R).trans hl, ?_, ?_⟩
    · intro B hB
      exact (hbl B hB).trans
        (BoundedLinked.step (hstep.move R) (hl ▸ hB) ((hstep.level R).trans hl ▸ hB))
    · intro h0
      obtain ⟨hb, hdb⟩ := hdist h0
      refine ⟨hstep.ne_nil hb, (hstep.endLineDist R hb (hstep.ne_nil hb)).trans hdb⟩

/-- **Ending E1 after an arbitrary `RailWalk` prefix:** one smooth-for-rung backbite reaches
`L - 2` rungs and ends at most `2` lines apart (`level ≤ L`). -/
theorem railWalk_then_rm_rung
    {l₀ l : List V} {A B : List V} {x : V} {L : ℕ}
    (hw : RailWalk D l₀ l)
    (hr₀ : rungs D l₀ = L - 1) (hl₀_lev : R.level l₀ = L) (hLpos : 2 ≤ L)
    (hsplit : l = A ++ x :: B ∨ l.reverse = A ++ x :: B)
    (hA : 2 ≤ A.length)
    (hrail : D.Adj (A[0]'(by omega)) x)
    (hrung_g : G.Adj (A.getLast (ne_nil_of_length_pos (by omega))) x)
    (hrung_nr : ¬ D.Adj (A.getLast (ne_nil_of_length_pos (by omega))) x) :
    ∃ l', BoundedLinked G R.level L l₀ l' ∧
      rungs D l' = L - 2 ∧
      (∃ hne : l' ≠ [], lineDist d (R.line (l'.head hne)) (R.line (l'.getLast hne)) ≤ 2) := by
  obtain ⟨hr, hl, hbl, _⟩ := railWalk_preserves R hw
  have hr_l : rungs D l = L - 1 := hr.trans hr₀
  have hlev_l : R.level l = L := hl.trans hl₀_lev
  have hl_ne : l ≠ [] := by
    rcases hsplit with h | h <;> intro hn <;> simp [hn] at h
  have hAne : A ≠ [] := ne_nil_of_length_pos (by omega)
  have hAr : A.reverse ≠ [] := by simpa using hAne
  have hdist_l : lineDist d (R.line (l.head hl_ne)) (R.line (l.getLast hl_ne)) = 1 := by
    have := hlev_l
    rw [R.level_eq_head_last hl_ne, hr_l] at this; omega
  set l' : List V := A.reverse ++ x :: B
  have hlink : BoundedLinked G R.level L l l' → BoundedLinked G R.level L l₀ l' :=
    (hbl L (le_of_eq hl₀_lev)).trans
  have hhead_A : A.head hAne = A[0]'(by omega) := head_eq_getElem hAne
  have hr' : rungs D l' = L - 2 := by
    have heq_r : rungs D (A ++ x :: B) = L - 1 := by
      rcases hsplit with h | h
      · rw [← h, hr_l]
      · rw [← h, rungs_reverse, hr_l]
    have := rungs_backbite_rail_rm_rung (D := D) (B := B) (x := x) hAne
      (by rwa [hhead_A]) hrung_nr
    change rungs D l' + 1 = rungs D (A ++ x :: B) at this
    omega
  have hd_last : lineDist d (R.line (A[0]'(by omega))) (R.line ((x :: B).getLast (cons_ne_nil x B))) = 1 := by
    have hsplit_d : lineDist d (R.line ((A ++ x :: B).head (by simp [hAne])))
        (R.line ((A ++ x :: B).getLast (by simp [hAne]))) = 1 := by
      rcases hsplit with h | h
      · subst h; exact hdist_l
      · have hnr : l.reverse ≠ [] := by simpa using hl_ne
        have h1 : lineDist d (R.line (l.reverse.head hnr)) (R.line (l.reverse.getLast hnr)) = 1 := by
          rw [head_reverse hnr, getLast_reverse, lineDist_comm]; exact hdist_l
        have heq_h : (A ++ x :: B).head (by simp [hAne]) = l.reverse.head hnr := by simp [h]
        have heq_l : (A ++ x :: B).getLast (by simp [hAne]) = l.reverse.getLast hnr := by simp [h]
        rw [heq_h, heq_l]; exact h1
    rw [head_append_of_ne_nil hAne, hhead_A, getLast_append_of_ne_nil _ (cons_ne_nil x B)] at hsplit_d
    exact hsplit_d
  have hdist' : lineDist d (R.line (l'.head (by simp [l', hAr])))
      (R.line (l'.getLast (by simp [l', hAr]))) ≤ 2 := by
    rw [head_append_of_ne_nil hAr, head_reverse, getLast_append_of_ne_nil _ (cons_ne_nil x B)]
    have ht := R.lineDist_step_le_of_adj hrung_g.symm ((x :: B).getLast (cons_ne_nil x B))
    have hxd : lineDist d (R.line ((x :: B).getLast (cons_ne_nil x B))) (R.line x) = 1 := by
      rw [lineDist_comm, R.lineDist_rail_eq hrail.symm, hd_last]
    rw [hxd, lineDist_comm] at ht; exact ht
  have hlev' : R.level l' ≤ L := by
    rw [R.level_eq_head_last (by simp [l', hAr]), hr']; omega
  refine ⟨l', hlink ?_, hr', ⟨by simp [l', hAr], hdist'⟩⟩
  rcases hsplit with h | h
  · have hb : BackbiteAt G l l' := by rw [h]; exact backbiteAt_append hA (R.sub hrail)
    exact BoundedLinked.backbite hb (le_of_eq hlev_l) hlev'
  · have hb : BackbiteAt G l.reverse l' := by rw [h]; exact backbiteAt_append hA (R.sub hrail)
    exact bounded_backbite_rev R.level_reverse hb (le_of_eq hlev_l) hlev'

/-- **Ending E0 after an arbitrary `RailWalk` prefix:** one rung-for-rung backbite whose new end
lands on the same line as the opposite end drops `lineDist` from `1` to `0`, reaching `level = L - 1`
(this covers the long-run `(24,3,3)` tight-no-box rows that fail pure-rail and 3-move escapes). -/
theorem railWalk_then_rung_close_line
    {l₀ l : List V} {A B : List V} {x : V} {L : ℕ}
    (hw : RailWalk D l₀ l)
    (hr₀ : rungs D l₀ = L - 1) (hl₀_lev : R.level l₀ = L) (hLpos : 1 ≤ L)
    (hsplit : l = A ++ x :: B ∨ l.reverse = A ++ x :: B)
    (hA : 2 ≤ A.length)
    (hadd_g : G.Adj (A[0]'(by omega)) x) (hadd_nr : ¬ D.Adj (A[0]'(by omega)) x)
    (hrm_nr : ¬ D.Adj (A.getLast (ne_nil_of_length_pos (by omega))) x)
    (hsame : (d : ℤ) ∣ R.line (A.getLast (ne_nil_of_length_pos (by omega))) -
      R.line ((x :: B).getLast (cons_ne_nil x B))) :
    ∃ l', BoundedLinked G R.level L l₀ l' ∧
      rungs D l' = L - 1 ∧ R.level l' = L - 1 := by
  obtain ⟨hr, hl, hbl, _⟩ := railWalk_preserves R hw
  have hr_l : rungs D l = L - 1 := hr.trans hr₀
  have hlev_l : R.level l = L := hl.trans hl₀_lev
  have hAne : A ≠ [] := ne_nil_of_length_pos (by omega)
  have hAr : A.reverse ≠ [] := by simpa using hAne
  set l' : List V := A.reverse ++ x :: B
  have hr' : rungs D l' = L - 1 := by
    have heq_r : rungs D (A ++ x :: B) = L - 1 := by
      rcases hsplit with h | h
      · rw [← h, hr_l]
      · rw [← h, rungs_reverse, hr_l]
    have := rungs_backbite_rung_rm_rung (D := D) (B := B) (x := x) hAne
      (by rwa [head_eq_getElem hAne]) hrm_nr
    change rungs D l' = rungs D (A ++ x :: B) at this
    omega
  have hlev' : R.level l' = L - 1 := by
    rw [R.level_eq_head_last (by simp [l', hAr]),
        head_append_of_ne_nil hAr, head_reverse,
        getLast_append_of_ne_nil _ (cons_ne_nil x B),
        hr', lineDist_of_dvd hsame, add_zero]
  refine ⟨l', (hbl L (le_of_eq hl₀_lev)).trans ?_, hr', hlev'⟩
  rcases hsplit with h | h
  · have hb : BackbiteAt G l l' := by rw [h]; exact backbiteAt_append hA hadd_g
    exact BoundedLinked.backbite hb (le_of_eq hlev_l) (by omega)
  · have hb : BackbiteAt G l.reverse l' := by rw [h]; exact backbiteAt_append hA hadd_g
    exact bounded_backbite_rev R.level_reverse hb (le_of_eq hlev_l) (by omega)

/-- **Arbitrary `RailWalk` prefix followed by `rail_flip_step`.** -/
theorem railWalk_then_flip
    {l₀ : List V} {x y rm p' q u : V} {A M B : List V} {L : ℕ}
    (hw : RailWalk D l₀ (x :: A ++ [u, q] ++ M ++ [rm, y] ++ B ++ [p']))
    (hr₀ : rungs D l₀ = L - 1) (hl₀_lev : R.level l₀ = L) (hLpos : 2 ≤ L)
    (hxy : D.Adj x y) (hrmy : D.Adj rm y)
    (hp'q : D.Adj p' q) (huq_g : G.Adj u q) (huq_nr : ¬ D.Adj u q) :
    ∃ l', BoundedLinked G R.level L l₀ l' ∧
      rungs D l' = L - 2 ∧
      (∃ hne : l' ≠ [], lineDist d (R.line (l'.head hne)) (R.line (l'.getLast hne)) ≤ 2) := by
  obtain ⟨hr, hl, hbl, _⟩ := railWalk_preserves R hw
  have hL : rungs D (x :: A ++ [u, q] ++ M ++ [rm, y] ++ B ++ [p']) = L - 1 := hr.trans hr₀
  have hlev : R.level (x :: A ++ [u, q] ++ M ++ [rm, y] ++ B ++ [p']) = L := hl.trans hl₀_lev
  have hdist0 : lineDist d (R.line x) (R.line p') = 1 := by
    rw [R.level_of_eq (show x :: A ++ [u, q] ++ M ++ [rm, y] ++ B ++ [p'] =
          x :: (A ++ [u, q] ++ M ++ [rm, y] ++ B ++ [p']) by simp [append_assoc]),
        show (x :: (A ++ [u, q] ++ M ++ [rm, y] ++ B ++ [p'])).getLast (by simp) = p' by simp,
        hL] at hlev
    omega
  obtain ⟨l', hfl, hr', hd'⟩ :=
    rail_flip_step R hL hLpos hxy hrmy hp'q huq_g huq_nr hdist0
  exact ⟨l', (hbl L (le_of_eq hl₀_lev)).trans hfl, hr', hd'⟩

/-- **Ending E2 after an arbitrary `RailWalk` prefix** (generalizing `three_move_tight_no_box`
to any length of smooth-for-smooth moves before the rung-step `e₂ - w` and gap `p' - q`). -/
theorem railWalk_then_rung_and_gap (hd : 2 ≤ d)
    {l₀ : List V} {e₂ w w' u q p' : V} {S₁ S₂ S₃ : List V} {L : ℕ}
    (hw : RailWalk D l₀ (e₂ :: S₁ ++ [u, q] ++ S₂ ++ [w', w] ++ S₃ ++ [p']))
    (hr₀ : rungs D l₀ = L - 1) (hl₀_lev : R.level l₀ = L) (hLpos : 2 ≤ L)
    (he₂w_g : G.Adj e₂ w) (he₂w_nr : ¬ D.Adj e₂ w)
    (hww'_g : G.Adj w w') (hww'_nr : ¬ D.Adj w w')
    (hw_line : (d : ℤ) ∣ R.line w - R.line p')
    (hp'q : D.Adj p' q) (hqu_g : G.Adj q u) (hqu_nr : ¬ D.Adj q u) :
    ∃ l', BoundedLinked G R.level L l₀ l' ∧
      rungs D l' = L - 2 ∧
      (∃ hne : l' ≠ [], lineDist d (R.line (l'.head hne)) (R.line (l'.getLast hne)) ≤ 2) := by
  obtain ⟨hr, hl, hbl, _⟩ := railWalk_preserves R hw
  set l₁ : List V := e₂ :: S₁ ++ [u, q] ++ S₂ ++ [w', w] ++ S₃ ++ [p']
  have hr1 : rungs D l₁ = L - 1 := hr.trans hr₀
  have hl1_lev : R.level l₁ = L := hl.trans hl₀_lev
  have hl_p'w' : lineDist d (R.line p') (R.line w') = 1 := by
    have := R.lineDist_adj_rung hd hww'_g hww'_nr
    rw [← lineDist_congr hw_line (show (d : ℤ) ∣ R.line w' - R.line w' by simp)]
    exact this
  -- Rung step at e₂: add e₂-w, remove w-w'
  set A₂ : List V := e₂ :: S₁ ++ [u, q] ++ S₂ ++ [w']
  set B₂ : List V := S₃ ++ [p']
  have hl1_split : l₁ = A₂ ++ w :: B₂ := by simp [l₁, A₂, B₂, append_assoc]
  have hA2_ne : A₂ ≠ [] := by simp [A₂]
  set l₂ : List V := A₂.reverse ++ w :: B₂
  have hb2 : BackbiteAt G l₁ l₂ := by
    rw [hl1_split]; exact backbiteAt_append (by simp [A₂]; omega) (by simpa [A₂] using he₂w_g)
  have hr2 : rungs D l₂ = L - 1 := by
    have := rungs_backbite_rung_rm_rung (D := D) (B := B₂) (x := w) hA2_ne
      (by simp [A₂, he₂w_nr]) (by simp [A₂]; exact fun h => hww'_nr h.symm)
    change rungs D l₂ = rungs D (A₂ ++ w :: B₂) at this
    rw [← hl1_split, hr1] at this; exact this
  have hl2_eq : l₂ = w' :: (S₂.reverse ++ [q, u] ++ S₁.reverse ++ [e₂, w] ++ S₃ ++ [p']) := by
    simp [l₂, A₂, B₂, reverse_append, append_assoc]
  have hl2_lev : R.level l₂ = L := by
    rw [R.level_of_eq hl2_eq,
        show (w' :: (S₂.reverse ++ [q, u] ++ S₁.reverse ++ [e₂, w] ++ S₃ ++ [p'])).getLast (by simp) = p' by simp,
        hr2, lineDist_comm, hl_p'w']; omega
  -- Gap step at p': add p'-q, remove q-u
  set A₃ : List V := p' :: S₃.reverse ++ [w, e₂] ++ S₁ ++ [u]
  set B₃ : List V := S₂ ++ [w']
  have hl2_rev : l₂.reverse = A₃ ++ q :: B₃ := by simp [hl2_eq, A₃, B₃, reverse_append, append_assoc]
  have hA3_ne : A₃ ≠ [] := by simp [A₃]
  set l₃ : List V := A₃.reverse ++ q :: B₃
  have hb3 : BackbiteAt G l₂.reverse l₃ := by
    rw [hl2_rev]; exact backbiteAt_append (by simp [A₃]; omega) (by simpa [A₃] using R.sub hp'q)
  have hr3 : rungs D l₃ = L - 2 := by
    have := rungs_backbite_rail_rm_rung (D := D) (B := B₃) (x := q) hA3_ne
      (by simp [A₃, hp'q]) (by simp [A₃]; exact fun h => hqu_nr h.symm)
    change rungs D l₃ + 1 = rungs D (A₃ ++ q :: B₃) at this
    rw [← hl2_rev, rungs_reverse, hr2] at this; omega
  have hl3_eq : l₃ = u :: (S₁.reverse ++ [e₂, w] ++ S₃ ++ [p', q] ++ S₂ ++ [w']) := by
    simp [l₃, A₃, B₃, reverse_append, append_assoc]
  have hdist : lineDist d (R.line u) (R.line w') ≤ 2 := by
    have h1 := R.lineDist_step_le_of_adj hqu_g w'
    have hqp' : lineDist d (R.line w') (R.line q) = 1 := by
      rw [lineDist_comm, R.lineDist_rail_eq hp'q.symm, hl_p'w']
    rw [hqp'] at h1; rw [lineDist_comm]; exact h1
  have hl3_lev : R.level l₃ ≤ L := by
    rw [R.level_of_eq hl3_eq,
        show (u :: (S₁.reverse ++ [e₂, w] ++ S₃ ++ [p', q] ++ S₂ ++ [w'])).getLast (by simp) = w' by simp,
        hr3]; omega
  refine ⟨l₃, (hbl L (le_of_eq hl₀_lev)).trans
      ((BoundedLinked.backbite hb2 (le_of_eq hl1_lev) (le_of_eq hl2_lev)).trans
        (bounded_backbite_rev R.level_reverse hb3 (le_of_eq hl2_lev) hl3_lev)),
    hr3, ⟨by simp [hl3_eq], ?_⟩⟩
  rw [show l₃.head (by simp [hl3_eq]) = u by simp [hl3_eq],
      show l₃.getLast (by simp [hl3_eq]) = w' by simp [hl3_eq]]
  exact hdist

/-- **Ending E3 after an arbitrary `RailWalk` prefix** (generalizing `four_move_rail_then_gap`
to any length of smooth-for-smooth moves before `e₂ - w`, `p' - q`, and `w' - w''`). -/
theorem railWalk_then_rung_rail_gap (hd : 2 ≤ d)
    {l₀ : List V} {e₂ w w' w'' z u q p' : V} {S₁ S₂ S₃ : List V} {L : ℕ}
    (hw : RailWalk D l₀ (e₂ :: S₁ ++ [u, q] ++ S₂ ++ [w', w] ++ S₃ ++ [p']))
    (hr₀ : rungs D l₀ = L - 1) (hl₀_lev : R.level l₀ = L) (hLpos : 2 ≤ L)
    (he₂w_g : G.Adj e₂ w) (he₂w_nr : ¬ D.Adj e₂ w)
    (hww'_r : D.Adj w w')
    (hw_line : (d : ℤ) ∣ R.line w - R.line p')
    (hp'q : D.Adj p' q) (hqu_g : G.Adj q u) (hqu_nr : ¬ D.Adj q u)
    (hw'w'' : D.Adj w' w'') (hzw''_g : G.Adj z w'') (hzw''_nr : ¬ D.Adj z w'')
    (hsplit : ∃ X Y : List V,
      w' :: S₂.reverse ++ [q, p'] ++ S₃.reverse ++ [w, e₂] ++ S₁ ++ [u] =
        X ++ [z, w''] ++ Y) :
    ∃ l', BoundedLinked G R.level L l₀ l' ∧
      rungs D l' = L - 2 ∧
      (∃ hne : l' ≠ [], lineDist d (R.line (l'.head hne)) (R.line (l'.getLast hne)) ≤ 2) := by
  obtain ⟨hr, hl, hbl, _⟩ := railWalk_preserves R hw
  set l₁ : List V := e₂ :: S₁ ++ [u, q] ++ S₂ ++ [w', w] ++ S₃ ++ [p']
  have hr1 : rungs D l₁ = L - 1 := hr.trans hr₀
  have hl1_lev : R.level l₁ = L := hl.trans hl₀_lev
  have hl_w'_p' : lineDist d (R.line w') (R.line p') = 0 := by
    rw [R.lineDist_rail_eq hww'_r.symm,
        lineDist_congr hw_line (show (d : ℤ) ∣ R.line p' - R.line p' by simp), lineDist_self]
  -- Move 1 (at e₂): add rung e₂-w, remove rail w-w'
  set A₂ : List V := e₂ :: S₁ ++ [u, q] ++ S₂ ++ [w']
  set B₂ : List V := S₃ ++ [p']
  have hl1_split : l₁ = A₂ ++ w :: B₂ := by simp [l₁, A₂, B₂, append_assoc]
  have hA2_ne : A₂ ≠ [] := by simp [A₂]
  set l₂ : List V := A₂.reverse ++ w :: B₂
  have hb2 : BackbiteAt G l₁ l₂ := by
    rw [hl1_split]; exact backbiteAt_append (by simp [A₂]; omega) (by simpa [A₂] using he₂w_g)
  have hr2 : rungs D l₂ = L := by
    have := rungs_backbite_rung_rm_rail (D := D) (B := B₂) (x := w) hA2_ne
      (by simp [A₂, he₂w_nr]) (by simp [A₂, hww'_r.symm])
    change rungs D l₂ = rungs D (A₂ ++ w :: B₂) + 1 at this
    rw [← hl1_split, hr1] at this; omega
  have hl2_eq : l₂ = w' :: (S₂.reverse ++ [q, u] ++ S₁.reverse ++ [e₂, w] ++ S₃ ++ [p']) := by
    simp [l₂, A₂, B₂, reverse_append, append_assoc]
  have hl2_lev : R.level l₂ = L := by
    rw [R.level_of_eq hl2_eq,
        show (w' :: (S₂.reverse ++ [q, u] ++ S₁.reverse ++ [e₂, w] ++ S₃ ++ [p'])).getLast (by simp) = p' by simp,
        hr2, hl_w'_p']; omega
  -- Move 2 (at p'): add gap p'-q, remove rung q-u
  set A₃ : List V := p' :: S₃.reverse ++ [w, e₂] ++ S₁ ++ [u]
  set B₃ : List V := S₂ ++ [w']
  have hl2_rev : l₂.reverse = A₃ ++ q :: B₃ := by simp [hl2_eq, A₃, B₃, reverse_append, append_assoc]
  have hA3_ne : A₃ ≠ [] := by simp [A₃]
  set l₃ : List V := A₃.reverse ++ q :: B₃
  have hb3 : BackbiteAt G l₂.reverse l₃ := by
    rw [hl2_rev]; exact backbiteAt_append (by simp [A₃]; omega) (by simpa [A₃] using R.sub hp'q)
  have hr3 : rungs D l₃ = L - 1 := by
    have := rungs_backbite_rail_rm_rung (D := D) (B := B₃) (x := q) hA3_ne
      (by simp [A₃, hp'q]) (by simp [A₃]; exact fun h => hqu_nr h.symm)
    change rungs D l₃ + 1 = rungs D (A₃ ++ q :: B₃) at this
    rw [← hl2_rev, rungs_reverse, hr2] at this; omega
  have hl3_rev_eq : l₃.reverse =
      w' :: (S₂.reverse ++ [q, p'] ++ S₃.reverse ++ [w, e₂] ++ S₁ ++ [u]) := by
    simp [l₃, A₃, B₃, reverse_append, append_assoc]
  have hl_w'_u : lineDist d (R.line w') (R.line u) = 1 := by
    rw [R.lineDist_rail_eq hww'_r.symm,
        lineDist_congr hw_line (show (d : ℤ) ∣ R.line u - R.line u by simp),
        R.lineDist_rail_eq hp'q, R.lineDist_adj_rung hd hqu_g hqu_nr]
  have hl3_lev : R.level l₃ = L := by
    rw [← R.level_reverse, R.level_of_eq hl3_rev_eq,
        show (w' :: (S₂.reverse ++ [q, p'] ++ S₃.reverse ++ [w, e₂] ++ S₁ ++ [u])).getLast (by simp) = u by simp,
        rungs_reverse, hr3, hl_w'_u]; omega
  -- Move 3 (at w'): add gap w'-w'', remove rung z-w''
  obtain ⟨X, Y, hXY⟩ := hsplit
  have hX_ne : X ≠ [] := by
    intro hX; subst hX
    simp only [nil_append] at hXY
    exact hzw''_nr (by injection hXY with h1; exact h1 ▸ hw'w'')
  have hX_head : X.head hX_ne = w' := by
    cases X with
    | nil => exact absurd rfl hX_ne
    | cons a t => simpa using (congrArg List.head? hXY).symm
  set A₄ : List V := X ++ [z]
  have hA4_ne : A₄ ≠ [] := by simp [A₄]
  have hA4_len : 2 ≤ A₄.length := by
    have : 1 ≤ X.length := length_pos_of_ne_nil hX_ne
    simp [A₄]; omega
  have hA4_head : A₄.head hA4_ne = w' := by
    rw [head_append_of_ne_nil hX_ne, hX_head]
  have hA4_last : A₄.getLast hA4_ne = z := by simp [A₄]
  have hl3_split : l₃.reverse = A₄ ++ w'' :: Y := by
    rw [hl3_rev_eq]; simpa [A₄, append_assoc] using hXY
  set l₄ : List V := A₄.reverse ++ w'' :: Y
  have hb4 : BackbiteAt G l₃.reverse l₄ := by
    rw [hl3_split]
    exact backbiteAt_append hA4_len (by
      rw [← head_eq_getElem hA4_ne, hA4_head]; exact R.sub hw'w'')
  have hr4 : rungs D l₄ = L - 2 := by
    have := rungs_backbite_rail_rm_rung (D := D) (B := Y) (x := w'') hA4_ne
      (by rwa [hA4_head]) (by rw [hA4_last]; exact hzw''_nr)
    change rungs D l₄ + 1 = rungs D (A₄ ++ w'' :: Y) at this
    rw [← hl3_split, rungs_reverse, hr3] at this; omega
  have hdist_end : ∃ hne : l₄ ≠ [], lineDist d (R.line (l₄.head hne)) (R.line (l₄.getLast hne)) ≤ 2 := by
    have hl4_eq : l₄ = z :: (X.reverse ++ w'' :: Y) := by simp [l₄, A₄, reverse_append]
    refine ⟨by simp [hl4_eq], ?_⟩
    rw [show l₄.head (by simp [hl4_eq]) = z by simp [hl4_eq]]
    cases Y with
    | nil =>
      have hl : l₄.getLast (by simp [hl4_eq]) = w'' := by simp [hl4_eq]
      rw [hl, R.lineDist_adj_rung hd hzw''_g hzw''_nr]; omega
    | cons y yt =>
      have hlast_y : (w'' :: y :: yt).getLast (by simp) = u := by
        have h1 : (X ++ [z, w''] ++ y :: yt).getLast? = some u := by
          rw [← hXY, getLast?_eq_some_getLast (by simp)]; simp
        have h2 : (X ++ [z, w''] ++ y :: yt).getLast? = some ((w'' :: y :: yt).getLast (by simp)) := by
          rw [getLast?_append_of_ne_nil _ (cons_ne_nil y yt),
              getLast?_eq_some_getLast (cons_ne_nil y yt)]; simp
        exact Option.some.inj (h2.symm.trans h1)
      have hl : l₄.getLast (by simp [hl4_eq]) = u := by
        have h1 : (A₄.reverse ++ w'' :: y :: yt).getLast? = some ((w'' :: y :: yt).getLast (by simp)) := by
          rw [getLast?_append_of_ne_nil _ (cons_ne_nil w'' _),
              getLast?_eq_some_getLast (cons_ne_nil w'' _)]
        have h2 : l₄.getLast? = some (l₄.getLast (by simp [hl4_eq])) :=
          getLast?_eq_some_getLast (by simp [hl4_eq])
        exact Option.some.inj (h2.symm.trans (h1.trans (congrArg some hlast_y)))
      rw [hl]
      have ht := R.lineDist_step_le_of_adj hzw''_g.symm u
      have hw''u : lineDist d (R.line u) (R.line w'') = 1 := by
        rw [lineDist_comm, R.lineDist_rail_eq hw'w''.symm, hl_w'_u]
      rw [hw''u, lineDist_comm d (R.line u) (R.line z)] at ht
      exact ht
  have hl4_lev : R.level l₄ ≤ L := by
    obtain ⟨hne, hd2⟩ := hdist_end
    rw [R.level_eq_head_last hne, hr4]; omega
  refine ⟨l₄, (hbl L (le_of_eq hl₀_lev)).trans
      ((BoundedLinked.backbite hb2 (le_of_eq hl1_lev) (le_of_eq hl2_lev)).trans
        ((bounded_backbite_rev R.level_reverse hb3 (le_of_eq hl2_lev) (le_of_eq hl3_lev)).trans
          (bounded_backbite_rev R.level_reverse hb4 (le_of_eq hl3_lev) hl4_lev))),
    hr4, hdist_end⟩

/-! ### Level-preserving `ZipWalk` prefixes (allowing `J → J` and two-move bounces) -/

/-- One level- and rung-preserving step on a rail-and-rung graph (`2 ≤ d`):
- a rail-for-rail backbite (`R → R`),
- a rung-for-rung backbite keeping the end-line distance unchanged (`J → J`),
- a two-move bounce from end-line distance `1` (`J → R` onto the opposite end's line, temporarily
  raising `rungs` by `1` and dropping `lineDist` to `0`, followed by `R → J` at either end,
  restoring `rungs` and `lineDist = 1`), or
- reversing the path. -/
inductive ZipStep (R : Rails d N h G D f) : List V → List V → Prop
  | rail {A B : List V} {x : V} (hA : 2 ≤ A.length)
      (hadd : D.Adj (A[0]'(by omega)) x)
      (hrm : D.Adj (A.getLast (ne_nil_of_length_pos (by omega))) x) :
      ZipStep R (A ++ x :: B) (A.reverse ++ x :: B)
  | rung {A B : List V} {x : V} (hA : 2 ≤ A.length)
      (hadd_g : G.Adj (A[0]'(by omega)) x)
      (hadd_nr : ¬ D.Adj (A[0]'(by omega)) x)
      (hrm_nr : ¬ D.Adj (A.getLast (ne_nil_of_length_pos (by omega))) x)
      (hdist : lineDist d (R.line (A.getLast (ne_nil_of_length_pos (by omega))))
        (R.line ((x :: B).getLast (cons_ne_nil x B))) =
        lineDist d (R.line (A[0]'(by omega)))
          (R.line ((x :: B).getLast (cons_ne_nil x B)))) :
      ZipStep R (A ++ x :: B) (A.reverse ++ x :: B)
  | bounce (hd : 2 ≤ d) {A₁ B₁ A₂ B₂ : List V} {w y : V}
      (hA₁ : 2 ≤ A₁.length)
      (hadd₁_g : G.Adj (A₁[0]'(by omega)) w)
      (hadd₁_nr : ¬ D.Adj (A₁[0]'(by omega)) w)
      (hrm₁ : D.Adj (A₁.getLast (ne_nil_of_length_pos (by omega))) w)
      (hdist₁ : lineDist d (R.line (A₁[0]'(by omega)))
        (R.line ((w :: B₁).getLast (cons_ne_nil w B₁))) = 1)
      (hsame₁ : (d : ℤ) ∣ R.line (A₁.getLast (ne_nil_of_length_pos (by omega))) -
        R.line ((w :: B₁).getLast (cons_ne_nil w B₁)))
      (hsplit₂ : A₁.reverse ++ w :: B₁ = A₂ ++ y :: B₂ ∨
        (A₁.reverse ++ w :: B₁).reverse = A₂ ++ y :: B₂)
      (hA₂ : 2 ≤ A₂.length)
      (hadd₂ : D.Adj (A₂[0]'(by omega)) y)
      (hrm₂_g : G.Adj (A₂.getLast (ne_nil_of_length_pos (by omega))) y)
      (hrm₂_nr : ¬ D.Adj (A₂.getLast (ne_nil_of_length_pos (by omega))) y) :
      ZipStep R (A₁ ++ w :: B₁) (A₂.reverse ++ y :: B₂)
  | rev (l : List V) : ZipStep R l l.reverse

/-- Any finite sequence of `ZipStep`s (rail-for-rail steps, end-distance-preserving rung-for-rung
steps, two-move `J → R; R → J` bounces, and reversals). -/
def ZipWalk (R : Rails d N h G D f) : List V → List V → Prop :=
  Relation.ReflTransGen (ZipStep R)

theorem RailStep.zipStep {l l' : List V} (h : RailStep D l l') : ZipStep R l l' := by
  rcases h with ⟨A, B, x, hA, rfl, rfl, hadd, hrm⟩ | rfl
  · exact .rail hA hadd hrm
  · exact .rev l

theorem railWalk_to_zipWalk {l₀ l : List V} (hw : RailWalk D l₀ l) : ZipWalk R l₀ l := by
  induction hw with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.zipStep R)

theorem dvd_of_lineDist_eq_zero {d : ℕ} (hd : 1 ≤ d) {i j : ℤ} (h : lineDist d i j = 0) :
    (d : ℤ) ∣ i - j := by
  have hd0 : (0 : ℤ) < d := by omega
  have ha0 : 0 ≤ (i - j) % (d : ℤ) := Int.emod_nonneg _ (by omega)
  have hb0 : 0 ≤ (j - i) % (d : ℤ) := Int.emod_nonneg _ (by omega)
  simp only [lineDist] at h
  rcases min_choice ((i - j) % (d : ℤ)).toNat ((j - i) % (d : ℤ)).toNat with hc | hc
  · rw [hc] at h; exact Int.dvd_of_emod_eq_zero (by omega)
  · rw [hc] at h
    have hji : (d : ℤ) ∣ j - i := Int.dvd_of_emod_eq_zero (by omega)
    simpa [neg_sub] using hji.neg_right

theorem ZipStep.ne_nil {l l' : List V} (h : ZipStep R l l') (hl : l ≠ []) : l' ≠ [] := by
  cases h <;> simp_all

theorem ZipStep.rungs_eq {l l' : List V} (h : ZipStep R l l') :
    Backbite.rungs D l' = Backbite.rungs D l := by
  cases h with
  | @rail A B x hA hadd hrm =>
    have hAne : A ≠ [] := ne_nil_of_length_pos (by omega)
    exact rungs_backbite_rail_rm_rail hAne (by rwa [head_eq_getElem hAne]) hrm
  | @rung A B x hA hadd_g hadd_nr hrm_nr _ =>
    have hAne : A ≠ [] := ne_nil_of_length_pos (by omega)
    exact rungs_backbite_rung_rm_rung hAne (by rwa [head_eq_getElem hAne]) hrm_nr
  | @bounce hd A₁ B₁ A₂ B₂ w y hA₁ hadd₁_g hadd₁_nr hrm₁ _ _ hsplit₂ hA₂ hadd₂ hrm₂_g hrm₂_nr =>
    have hA1ne : A₁ ≠ [] := ne_nil_of_length_pos (by omega)
    have hA2ne : A₂ ≠ [] := ne_nil_of_length_pos (by omega)
    have hr1 : Backbite.rungs D (A₁.reverse ++ w :: B₁) = Backbite.rungs D (A₁ ++ w :: B₁) + 1 :=
      rungs_backbite_rung_rm_rail hA1ne (by rwa [head_eq_getElem hA1ne]) hrm₁
    have hr_split : Backbite.rungs D (A₂ ++ y :: B₂) = Backbite.rungs D (A₁.reverse ++ w :: B₁) := by
      rcases hsplit₂ with hs | hs
      · rw [← hs]
      · rw [← hs, rungs_reverse]
    have hr2 : Backbite.rungs D (A₂.reverse ++ y :: B₂) + 1 = Backbite.rungs D (A₂ ++ y :: B₂) :=
      rungs_backbite_rail_rm_rung hA2ne (by rwa [head_eq_getElem hA2ne]) hrm₂_nr
    omega
  | rev l => exact rungs_reverse l

theorem ZipStep.endLineDist {l l' : List V} (h : ZipStep R l l')
    (hl : l ≠ []) (hl' : l' ≠ []) :
    lineDist d (R.line (l'.head hl')) (R.line (l'.getLast hl')) =
      lineDist d (R.line (l.head hl)) (R.line (l.getLast hl)) := by
  cases h with
  | @rail A B x hA hadd hrm =>
    have hAne : A ≠ [] := ne_nil_of_length_pos (by omega)
    have hAr : A.reverse ≠ [] := by simpa using hAne
    rw [head_append_of_ne_nil hAr, head_reverse, getLast_append_of_ne_nil _ (cons_ne_nil x B),
        head_append_of_ne_nil hAne, getLast_append_of_ne_nil _ (cons_ne_nil x B),
        head_eq_getElem hAne, R.lineDist_rail_eq hrm, R.lineDist_rail_eq hadd]
  | @rung A B x hA _ _ _ hdist =>
    have hAne : A ≠ [] := ne_nil_of_length_pos (by omega)
    have hAr : A.reverse ≠ [] := by simpa using hAne
    rw [head_append_of_ne_nil hAr, head_reverse, getLast_append_of_ne_nil _ (cons_ne_nil x B),
        head_append_of_ne_nil hAne, getLast_append_of_ne_nil _ (cons_ne_nil x B),
        head_eq_getElem hAne]
    exact hdist
  | @bounce hd A₁ B₁ A₂ B₂ w y hA₁ _ _ _ hdist₁ hsame₁ hsplit₂ hA₂ hadd₂ hrm₂_g hrm₂_nr =>
    have hA1ne : A₁ ≠ [] := ne_nil_of_length_pos (by omega)
    have hA1r : A₁.reverse ≠ [] := by simpa using hA1ne
    have hA2ne : A₂ ≠ [] := ne_nil_of_length_pos (by omega)
    have hA2r : A₂.reverse ≠ [] := by simpa using hA2ne
    have hmid_ne : A₁.reverse ++ w :: B₁ ≠ [] := by simp [hA1r]
    have hmid_d : lineDist d (R.line ((A₁.reverse ++ w :: B₁).head hmid_ne))
        (R.line ((A₁.reverse ++ w :: B₁).getLast hmid_ne)) = 0 := by
      rw [head_append_of_ne_nil hA1r, head_reverse, getLast_append_of_ne_nil _ (cons_ne_nil w B₁)]
      exact lineDist_of_dvd hsame₁
    have hsplit_d : lineDist d (R.line ((A₂ ++ y :: B₂).head (by simp [hA2ne])))
        (R.line ((A₂ ++ y :: B₂).getLast (by simp [hA2ne]))) = 0 := by
      rcases hsplit₂ with hs | hs
      · simpa [hs] using hmid_d
      · have hnr : (A₁.reverse ++ w :: B₁).reverse ≠ [] := by simp
        have h1 : lineDist d (R.line ((A₁.reverse ++ w :: B₁).reverse.head hnr))
            (R.line ((A₁.reverse ++ w :: B₁).reverse.getLast hnr)) = 0 := by
          rw [head_reverse hnr, getLast_reverse, lineDist_comm]; exact hmid_d
        have heq_h : (A₂ ++ y :: B₂).head (by simp [hA2ne]) =
            (A₁.reverse ++ w :: B₁).reverse.head hnr := by simp [hs]
        have heq_l : (A₂ ++ y :: B₂).getLast (by simp [hA2ne]) =
            (A₁.reverse ++ w :: B₁).reverse.getLast hnr := by simp [hs]
        rw [heq_h, heq_l]; exact h1
    rw [head_append_of_ne_nil hA2ne, head_eq_getElem hA2ne,
        getLast_append_of_ne_nil _ (cons_ne_nil y B₂)] at hsplit_d
    have hy_last : lineDist d (R.line y) (R.line ((y :: B₂).getLast (cons_ne_nil y B₂))) = 0 := by
      rw [R.lineDist_rail_eq hadd₂.symm, hsplit_d]
    have hlast_eq : (d : ℤ) ∣ R.line ((y :: B₂).getLast (cons_ne_nil y B₂)) - R.line y :=
      dvd_of_lineDist_eq_zero (by omega) (by rw [lineDist_comm]; exact hy_last)
    have hlhs : lineDist d (R.line ((A₂.reverse ++ y :: B₂).head (by simp [hA2r])))
        (R.line ((A₂.reverse ++ y :: B₂).getLast (by simp [hA2r]))) = 1 := by
      rw [head_append_of_ne_nil hA2r, head_reverse, getLast_append_of_ne_nil _ (cons_ne_nil y B₂),
          lineDist_congr (show (d : ℤ) ∣ R.line (A₂.getLast (ne_nil_of_length_pos (by omega))) -
            R.line (A₂.getLast (ne_nil_of_length_pos (by omega))) by simp) hlast_eq]
      exact R.lineDist_adj_rung hd hrm₂_g hrm₂_nr
    have hrhs : lineDist d (R.line ((A₁ ++ w :: B₁).head (by simp [hA1ne])))
        (R.line ((A₁ ++ w :: B₁).getLast (by simp [hA1ne]))) = 1 := by
      rw [head_append_of_ne_nil hA1ne, head_eq_getElem hA1ne,
          getLast_append_of_ne_nil _ (cons_ne_nil w B₁)]
      exact hdist₁
    exact hlhs.trans hrhs.symm
  | rev l => rw [head_reverse hl', getLast_reverse, lineDist_comm]

theorem ZipStep.level {l l' : List V} (h : ZipStep R l l') :
    R.level l' = R.level l := by
  by_cases hl : l = []
  · cases h with
    | rail _ _ _ => simp at hl
    | rung _ _ _ _ _ => simp at hl
    | bounce _ _ _ _ _ _ _ _ _ _ _ _ => simp at hl
    | rev _ => simp [hl]
  · have hl' : l' ≠ [] := h.ne_nil R hl
    rw [R.level_eq_head_last hl', R.level_eq_head_last hl, h.rungs_eq R, h.endLineDist R hl hl']

theorem ZipStep.boundedLinked {l l' : List V} {B : ℕ} (h : ZipStep R l l')
    (hB : R.level l ≤ B) : BoundedLinked G R.level B l l' := by
  have hB' : R.level l' ≤ B := by rwa [h.level R]
  cases h with
  | rail hA hadd _ =>
    exact BoundedLinked.backbite (backbiteAt_append hA (R.sub hadd)) hB hB'
  | rung hA hadd_g _ _ _ =>
    exact BoundedLinked.backbite (backbiteAt_append hA hadd_g) hB hB'
  | @bounce hd A₁ B₁ A₂ B₂ w y hA₁ hadd₁_g _ hrm₁ hdist₁ hsame₁ hsplit₂ hA₂ hadd₂ _ _ =>
    have hA1ne : A₁ ≠ [] := ne_nil_of_length_pos (by omega)
    have hA1r : A₁.reverse ≠ [] := by simpa using hA1ne
    set lmid : List V := A₁.reverse ++ w :: B₁
    have hmid_lev : R.level lmid = R.level (A₁ ++ w :: B₁) := by
      have hr1 : Backbite.rungs D lmid = Backbite.rungs D (A₁ ++ w :: B₁) + 1 :=
        rungs_backbite_rung_rm_rail hA1ne (by rwa [head_eq_getElem hA1ne]) hrm₁
      have hd1 : lineDist d (R.line (lmid.head (by simp [lmid, hA1r])))
          (R.line (lmid.getLast (by simp [lmid, hA1r]))) = 0 := by
        rw [head_append_of_ne_nil hA1r, head_reverse, getLast_append_of_ne_nil _ (cons_ne_nil w B₁)]
        exact lineDist_of_dvd hsame₁
      have hd0 : lineDist d (R.line ((A₁ ++ w :: B₁).head (by simp [hA1ne])))
          (R.line ((A₁ ++ w :: B₁).getLast (by simp [hA1ne]))) = 1 := by
        rw [head_append_of_ne_nil hA1ne, head_eq_getElem hA1ne,
            getLast_append_of_ne_nil _ (cons_ne_nil w B₁)]
        exact hdist₁
      rw [R.level_eq_head_last (by simp [lmid, hA1r]),
          R.level_eq_head_last (by simp [hA1ne]), hr1, hd1, hd0]
    have hmid_B : R.level lmid ≤ B := by omega
    have hb1 : BackbiteAt G (A₁ ++ w :: B₁) lmid := backbiteAt_append hA₁ hadd₁_g
    refine (BoundedLinked.backbite hb1 hB hmid_B).trans ?_
    rcases hsplit₂ with hs | hs
    · have hb2 : BackbiteAt G lmid (A₂.reverse ++ y :: B₂) := by
        rw [hs]; exact backbiteAt_append hA₂ (R.sub hadd₂)
      exact BoundedLinked.backbite hb2 hmid_B hB'
    · have hb2 : BackbiteAt G lmid.reverse (A₂.reverse ++ y :: B₂) := by
        rw [hs]; exact backbiteAt_append hA₂ (R.sub hadd₂)
      exact bounded_backbite_rev R.level_reverse hb2 hmid_B hB'
  | rev l => exact BoundedLinked.step (.inr rfl) hB hB'

/-- A `ZipWalk` preserves `rungs`, `level`, and end-line distance, and stays within
`BoundedLinked G R.level B` for any `B ≥ R.level l₀`. -/
theorem zipWalk_preserves {l₀ l : List V} (hw : ZipWalk R l₀ l) :
    rungs D l = rungs D l₀ ∧ R.level l = R.level l₀ ∧
    (∀ B, R.level l₀ ≤ B → BoundedLinked G R.level B l₀ l) ∧
    (∀ h0 : l₀ ≠ [], ∃ hl : l ≠ [],
      lineDist d (R.line (l.head hl)) (R.line (l.getLast hl)) =
        lineDist d (R.line (l₀.head h0)) (R.line (l₀.getLast h0))) := by
  induction hw with
  | refl =>
    exact ⟨rfl, rfl, fun B _ => BoundedLinked.refl _ B l₀, fun h0 => ⟨h0, rfl⟩⟩
  | @tail b c _ hstep ih =>
    obtain ⟨hr, hl, hbl, hdist⟩ := ih
    refine ⟨(hstep.rungs_eq R).trans hr, (hstep.level R).trans hl, ?_, ?_⟩
    · intro B hB
      exact (hbl B hB).trans (hstep.boundedLinked R (hl ▸ hB))
    · intro h0
      obtain ⟨hb, hdb⟩ := hdist h0
      refine ⟨hstep.ne_nil R hb, (hstep.endLineDist R hb (hstep.ne_nil R hb)).trans hdb⟩

/-- **Ending E1 after an arbitrary `ZipWalk` prefix:** one smooth-for-rung backbite reaches
`L - 2` rungs and ends at most `2` lines apart (`level ≤ L`). -/
theorem zipWalk_then_rm_rung
    {l₀ l : List V} {A B : List V} {x : V} {L : ℕ}
    (hw : ZipWalk R l₀ l)
    (hr₀ : rungs D l₀ = L - 1) (hl₀_lev : R.level l₀ = L) (hLpos : 2 ≤ L)
    (hsplit : l = A ++ x :: B ∨ l.reverse = A ++ x :: B)
    (hA : 2 ≤ A.length)
    (hrail : D.Adj (A[0]'(by omega)) x)
    (hrung_g : G.Adj (A.getLast (ne_nil_of_length_pos (by omega))) x)
    (hrung_nr : ¬ D.Adj (A.getLast (ne_nil_of_length_pos (by omega))) x) :
    ∃ l', BoundedLinked G R.level L l₀ l' ∧
      rungs D l' = L - 2 ∧
      (∃ hne : l' ≠ [], lineDist d (R.line (l'.head hne)) (R.line (l'.getLast hne)) ≤ 2) := by
  obtain ⟨hr, hl, hbl, _⟩ := zipWalk_preserves R hw
  have hr_l : rungs D l = L - 1 := hr.trans hr₀
  have hlev_l : R.level l = L := hl.trans hl₀_lev
  have hl_ne : l ≠ [] := by
    rcases hsplit with h | h <;> intro hn <;> simp [hn] at h
  have hAne : A ≠ [] := ne_nil_of_length_pos (by omega)
  have hAr : A.reverse ≠ [] := by simpa using hAne
  have hdist_l : lineDist d (R.line (l.head hl_ne)) (R.line (l.getLast hl_ne)) = 1 := by
    have := hlev_l
    rw [R.level_eq_head_last hl_ne, hr_l] at this; omega
  set l' : List V := A.reverse ++ x :: B
  have hhead_A : A.head hAne = A[0]'(by omega) := head_eq_getElem hAne
  have hr' : rungs D l' = L - 2 := by
    have heq_r : rungs D (A ++ x :: B) = L - 1 := by
      rcases hsplit with h | h
      · rw [← h, hr_l]
      · rw [← h, rungs_reverse, hr_l]
    have := rungs_backbite_rail_rm_rung (D := D) (B := B) (x := x) hAne
      (by rwa [hhead_A]) hrung_nr
    change rungs D l' + 1 = rungs D (A ++ x :: B) at this
    omega
  have hd_last : lineDist d (R.line (A[0]'(by omega)))
      (R.line ((x :: B).getLast (cons_ne_nil x B))) = 1 := by
    have hsplit_d : lineDist d (R.line ((A ++ x :: B).head (by simp [hAne])))
        (R.line ((A ++ x :: B).getLast (by simp [hAne]))) = 1 := by
      rcases hsplit with h | h
      · subst h; exact hdist_l
      · have hnr : l.reverse ≠ [] := by simpa using hl_ne
        have h1 : lineDist d (R.line (l.reverse.head hnr)) (R.line (l.reverse.getLast hnr)) = 1 := by
          rw [head_reverse hnr, getLast_reverse, lineDist_comm]; exact hdist_l
        have heq_h : (A ++ x :: B).head (by simp [hAne]) = l.reverse.head hnr := by simp [h]
        have heq_l : (A ++ x :: B).getLast (by simp [hAne]) = l.reverse.getLast hnr := by simp [h]
        rw [heq_h, heq_l]; exact h1
    rw [head_append_of_ne_nil hAne, hhead_A, getLast_append_of_ne_nil _ (cons_ne_nil x B)] at hsplit_d
    exact hsplit_d
  have hdist' : lineDist d (R.line (l'.head (by simp [l', hAr])))
      (R.line (l'.getLast (by simp [l', hAr]))) ≤ 2 := by
    rw [head_append_of_ne_nil hAr, head_reverse, getLast_append_of_ne_nil _ (cons_ne_nil x B)]
    have ht := R.lineDist_step_le_of_adj hrung_g.symm ((x :: B).getLast (cons_ne_nil x B))
    have hxd : lineDist d (R.line ((x :: B).getLast (cons_ne_nil x B))) (R.line x) = 1 := by
      rw [lineDist_comm, R.lineDist_rail_eq hrail.symm, hd_last]
    rw [hxd, lineDist_comm] at ht; exact ht
  have hlev' : R.level l' ≤ L := by
    rw [R.level_eq_head_last (by simp [l', hAr]), hr']; omega
  refine ⟨l', (hbl L (le_of_eq hl₀_lev)).trans ?_, hr', ⟨by simp [l', hAr], hdist'⟩⟩
  rcases hsplit with h | h
  · have hb : BackbiteAt G l l' := by rw [h]; exact backbiteAt_append hA (R.sub hrail)
    exact BoundedLinked.backbite hb (le_of_eq hlev_l) hlev'
  · have hb : BackbiteAt G l.reverse l' := by rw [h]; exact backbiteAt_append hA (R.sub hrail)
    exact bounded_backbite_rev R.level_reverse hb (le_of_eq hlev_l) hlev'

/-- **Ending E0 after an arbitrary `ZipWalk` prefix:** one rung-for-rung backbite whose new end
lands on the same line as the opposite end drops `lineDist` from `1` to `0`, reaching
`level = L - 1`. -/
theorem zipWalk_then_rung_close_line
    {l₀ l : List V} {A B : List V} {x : V} {L : ℕ}
    (hw : ZipWalk R l₀ l)
    (hr₀ : rungs D l₀ = L - 1) (hl₀_lev : R.level l₀ = L) (hLpos : 1 ≤ L)
    (hsplit : l = A ++ x :: B ∨ l.reverse = A ++ x :: B)
    (hA : 2 ≤ A.length)
    (hadd_g : G.Adj (A[0]'(by omega)) x) (hadd_nr : ¬ D.Adj (A[0]'(by omega)) x)
    (hrm_nr : ¬ D.Adj (A.getLast (ne_nil_of_length_pos (by omega))) x)
    (hsame : (d : ℤ) ∣ R.line (A.getLast (ne_nil_of_length_pos (by omega))) -
      R.line ((x :: B).getLast (cons_ne_nil x B))) :
    ∃ l', BoundedLinked G R.level L l₀ l' ∧
      rungs D l' = L - 1 ∧ R.level l' = L - 1 := by
  obtain ⟨hr, hl, hbl, _⟩ := zipWalk_preserves R hw
  have hr_l : rungs D l = L - 1 := hr.trans hr₀
  have hlev_l : R.level l = L := hl.trans hl₀_lev
  have hAne : A ≠ [] := ne_nil_of_length_pos (by omega)
  have hAr : A.reverse ≠ [] := by simpa using hAne
  set l' : List V := A.reverse ++ x :: B
  have hr' : rungs D l' = L - 1 := by
    have heq_r : rungs D (A ++ x :: B) = L - 1 := by
      rcases hsplit with h | h
      · rw [← h, hr_l]
      · rw [← h, rungs_reverse, hr_l]
    have := rungs_backbite_rung_rm_rung (D := D) (B := B) (x := x) hAne
      (by rwa [head_eq_getElem hAne]) hrm_nr
    change rungs D l' = rungs D (A ++ x :: B) at this
    omega
  have hlev' : R.level l' = L - 1 := by
    rw [R.level_eq_head_last (by simp [l', hAr]),
        head_append_of_ne_nil hAr, head_reverse,
        getLast_append_of_ne_nil _ (cons_ne_nil x B),
        hr', lineDist_of_dvd hsame, add_zero]
  refine ⟨l', (hbl L (le_of_eq hl₀_lev)).trans ?_, hr', hlev'⟩
  rcases hsplit with h | h
  · have hb : BackbiteAt G l l' := by rw [h]; exact backbiteAt_append hA hadd_g
    exact BoundedLinked.backbite hb (le_of_eq hlev_l) (by omega)
  · have hb : BackbiteAt G l.reverse l' := by rw [h]; exact backbiteAt_append hA hadd_g
    exact bounded_backbite_rev R.level_reverse hb (le_of_eq hlev_l) (by omega)

end Rails

end Backbite
