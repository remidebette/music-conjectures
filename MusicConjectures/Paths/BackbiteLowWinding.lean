module

public import MusicConjectures.Paths.BackbiteTight

/-!
# Low closed rows that wind once around the lines (`L = d + 2`)

On a rail-and-rung graph `Backbite.Rails d N h G D f` (`2 ≤ d`, `N ≥ 3`), a closed row that
winds once around the `d` lines has an odd number of rungs between every pair of neighbouring
lines. The smallest case above the minimum `L = d` is **`L = d + 2`**: one pair of neighbouring
lines is crossed `3` times (say rungs `a, b, c` between lines `0` and `1`) and every other pair is
crossed once.

This module proves the reduction moves and the cyclic-interval classification for `L = d + 2`:

* `same_dir_box_closes`: opening a closed row with `L` rungs at a rung `a₀ → a₁` of a
  same-direction box `(a, c)` (`l₀ = a₁ :: M₁ ++ [c₀, c₁] ++ M₂ ++ [a₀]`) closes in `1` backbite
  at `level ≤ L` to a closed row with `L - 2` rungs (ends `c₀, a₀` joined by rail `a₀ - c₀`).
* `same_dir_box_closes_to_min`: for `L = d + 2`, the resulting closed row has `d` rungs, and
  opening it at any rung yields `d - 1` rungs.
* `triple_crossing_unzip`: opening a closed row with `L` rungs at `a₀ → a₁` in the configuration
  `l₀ = a₁ :: M₁ ++ [b₁, b₀] ++ M₂ ++ [c₀, c₁] ++ M₃ ++ [p', p] ++ M₄ ++ [a₀]` (where `a₀ - a₁`,
  `b₁ - b₀`, `c₀ - c₁` are rungs and `a₁ - p`, `p' - p`, `a₀ - b₀`, `b₁ - c₁` are rails) reaches
  `L - 3` rungs in `3` backbites staying at `level ≤ L`. For `L = d + 2`, this reaches `d - 1`
  rungs directly (`triple_crossing_unzip_to_min`).
* `triple_crossing_unzip_short`, `triple_crossing_unzip_short_to_min`: the same three moves when
  `p' = c₁`, which is the case of lines of exactly four notes.
* `winding_d_add_two_cases`: on `N ≥ 3` columns, every cyclic-interval partition of the two lines
  of a triple crossing (with distinct columns `a, b, c` and `r = 0`) falls into either a
  same-direction box `(a, c)` (two subcases) or the unique triple-crossing unzip geometry
  `a = N - 3, b = N - 2, c = N - 1, p = N - 4` (`4 ≤ N`).

These are steps toward closing case `(C)` of the two-step backbite reduction (settling the local
moves and interval classification for `L = d + 2`, including all winding-once low closed rows for
`d = 4` and `d = 5`); they do not yet link all rows of a rail-and-rung graph.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph

namespace Rails

variable {V : Type*} {G D : SimpleGraph V} {d N : ℕ} {h : ℤ} {f : ℤ → ℤ → V}
variable (R : Rails d N h G D f)

private theorem bounded_backbite_rev {lev : List V → ℕ} {B : ℕ}
    (hrev : ∀ l, lev l.reverse = lev l) {l l' : List V}
    (hb : BackbiteAt G l.reverse l') (hl : lev l ≤ B) (hl' : lev l' ≤ B) :
    BoundedLinked G lev B l l' :=
  (BoundedLinked.reverse (hrev l) hl).trans
    (BoundedLinked.backbite hb (by rwa [hrev]) hl')

/-- **Same-direction box closes to `L - 2` rungs.**
Open a closed row with `L` rungs at a rung `a₀ → a₁` where `c₀ → c₁` is a rung read in the same
direction, `a₁ - c₁` is a rail gap, and `a₀ - c₀` is a rail gap:
`l₀ = a₁ :: M₁ ++ [c₀, c₁] ++ M₂ ++ [a₀]`.
One backbite (`a₁ - c₁`, cutting `c₀ - c₁`) stays at `level ≤ L` and yields a path `l₁` with
`L - 2` rungs whose ends `c₀, a₀` are joined by the rail `a₀ - c₀` (`R.level l₁ = L - 2`). -/
theorem same_dir_box_closes (hd : 2 ≤ d)
    {a₀ a₁ c₀ c₁ : V} {M₁ M₂ : List V} {L : ℕ}
    (hL : rungs D (a₁ :: M₁ ++ [c₀, c₁] ++ M₂ ++ [a₀]) = L - 1) (hLpos : 2 ≤ L)
    (ha_g : G.Adj a₀ a₁) (ha_nr : ¬ D.Adj a₀ a₁)
    (hc_nr : ¬ D.Adj c₀ c₁)
    (hr₁ : D.Adj a₁ c₁) (hr₀ : D.Adj a₀ c₀) :
    let l₀ := a₁ :: M₁ ++ [c₀, c₁] ++ M₂ ++ [a₀]
    ∃ l₁, BoundedLinked G R.level L l₀ l₁ ∧
      rungs D l₁ = L - 2 ∧
      R.level l₁ = L - 2 ∧
      (∃ hne : l₁ ≠ [], D.Adj (l₁.head hne) (l₁.getLast hne)) := by
  intro l₀
  have hl_a : lineDist d (R.line a₀) (R.line a₁) = 1 := R.lineDist_adj_rung hd ha_g ha_nr
  have hl0_lev : R.level l₀ = L := by
    rw [R.level_of_eq (show l₀ = a₁ :: (M₁ ++ [c₀, c₁] ++ M₂ ++ [a₀]) from rfl),
        show (a₁ :: (M₁ ++ [c₀, c₁] ++ M₂ ++ [a₀])).getLast (by simp) = a₀ by simp,
        hL, lineDist_comm, hl_a]; omega
  set A : List V := a₁ :: M₁ ++ [c₀]
  set B : List V := M₂ ++ [a₀]
  have hl0_split : l₀ = A ++ c₁ :: B := by simp [l₀, A, B, append_assoc]
  have hA_ne : A ≠ [] := by simp [A]
  set l₁ : List V := A.reverse ++ c₁ :: B
  have hb : BackbiteAt G l₀ l₁ := by
    rw [hl0_split]; exact backbiteAt_append (by simp [A]) (by simpa [A] using R.sub hr₁)
  have hr1 : rungs D l₁ = L - 2 := by
    have := rungs_backbite_rail_rm_rung (D := D) (B := B) (x := c₁) hA_ne
      (by simp [A, hr₁]) (by simp [A]; exact hc_nr)
    change rungs D l₁ + 1 = rungs D (A ++ c₁ :: B) at this
    rw [← hl0_split, hL] at this; omega
  have hl1_eq : l₁ = c₀ :: (M₁.reverse ++ [a₁, c₁] ++ M₂ ++ [a₀]) := by
    simp [l₁, A, B, reverse_append, append_assoc]
  have hl1_lev : R.level l₁ = L - 2 := by
    rw [R.level_of_eq hl1_eq,
        show (c₀ :: (M₁.reverse ++ [a₁, c₁] ++ M₂ ++ [a₀])).getLast (by simp) = a₀ by simp,
        hr1, R.lineDist_adj_rail hr₀.symm]; omega
  refine ⟨l₁, BoundedLinked.backbite hb (le_of_eq hl0_lev) (by omega), hr1, hl1_lev,
    ⟨by simp [hl1_eq], ?_⟩⟩
  rw [show l₁.head (by simp [hl1_eq]) = c₀ by simp [hl1_eq],
      show l₁.getLast (by simp [hl1_eq]) = a₀ by simp [hl1_eq]]
  exact hr₀.symm

/-- For `L = d + 2`, a same-direction box closes in `1` backbite at `level ≤ d + 2` to a closed
row with `d` rungs (whose ends are joined by a rail). -/
theorem same_dir_box_closes_to_min (hd : 2 ≤ d)
    {a₀ a₁ c₀ c₁ : V} {M₁ M₂ : List V}
    (hL : rungs D (a₁ :: M₁ ++ [c₀, c₁] ++ M₂ ++ [a₀]) = d + 1)
    (ha_g : G.Adj a₀ a₁) (ha_nr : ¬ D.Adj a₀ a₁)
    (hc_nr : ¬ D.Adj c₀ c₁)
    (hr₁ : D.Adj a₁ c₁) (hr₀ : D.Adj a₀ c₀) :
    let l₀ := a₁ :: M₁ ++ [c₀, c₁] ++ M₂ ++ [a₀]
    ∃ l₁, BoundedLinked G R.level (d + 2) l₀ l₁ ∧
      rungs D l₁ = d ∧
      R.level l₁ = d ∧
      (∃ hne : l₁ ≠ [], D.Adj (l₁.head hne) (l₁.getLast hne)) :=
  R.same_dir_box_closes hd (L := d + 2) (by omega) (by omega) ha_g ha_nr hc_nr hr₁ hr₀

/-- The three moves of `triple_crossing_unzip` and `triple_crossing_unzip_short`: the stretch of the
row from `c₁` to `p'` is `S = c₁ :: T = U ++ [p']`, so `p'` may be `c₁` itself. -/
private theorem triple_crossing_unzip_aux (hd : 2 ≤ d)
    {a₀ a₁ b₀ b₁ c₀ c₁ p' p : V} {M₁ M₂ M₄ T U : List V} {L : ℕ}
    (hS : U ++ [p'] = c₁ :: T)
    (hL : rungs D (a₁ :: M₁ ++ [b₁, b₀] ++ M₂ ++ [c₀] ++ U ++ [p', p] ++ M₄ ++ [a₀]) = L - 1)
    (hLpos : 3 ≤ L)
    (ha_g : G.Adj a₀ a₁) (ha_nr : ¬ D.Adj a₀ a₁)
    (hc_g : G.Adj c₀ c₁) (hc_nr : ¬ D.Adj c₀ c₁)
    (hb_nr : ¬ D.Adj b₁ b₀)
    (hap : D.Adj a₁ p) (hpp' : D.Adj p' p)
    (hab : D.Adj a₀ b₀) (hbc : D.Adj b₁ c₁)
    (hl_b₁ : (d : ℤ) ∣ R.line b₁ - R.line a₁) :
    let l₀ := a₁ :: M₁ ++ [b₁, b₀] ++ M₂ ++ [c₀] ++ U ++ [p', p] ++ M₄ ++ [a₀]
    ∃ l₃, BoundedLinked G R.level L l₀ l₃ ∧
      rungs D l₃ = L - 3 ∧
      R.level l₃ = L - 2 := by
  intro l₀
  have hl_a : lineDist d (R.line a₀) (R.line a₁) = 1 := R.lineDist_adj_rung hd ha_g ha_nr
  have hl0_lev : R.level l₀ = L := by
    rw [R.level_of_eq (show l₀ = a₁ :: (M₁ ++ [b₁, b₀] ++ M₂ ++ [c₀] ++ U ++ [p', p] ++ M₄ ++ [a₀]) from rfl),
        show (a₁ :: (M₁ ++ [b₁, b₀] ++ M₂ ++ [c₀] ++ U ++ [p', p] ++ M₄ ++ [a₀])).getLast (by simp) = a₀ by simp,
        hL, lineDist_comm, hl_a]; omega
  -- Move 1 (at a₁): add rail a₁-p, remove rail p'-p
  set A₁ : List V := a₁ :: M₁ ++ [b₁, b₀] ++ M₂ ++ [c₀] ++ U ++ [p']
  set B₁ : List V := M₄ ++ [a₀]
  have hl0_split : l₀ = A₁ ++ p :: B₁ := by simp [l₀, A₁, B₁, append_assoc]
  have hA1_ne : A₁ ≠ [] := by simp [A₁]
  set l₁ : List V := A₁.reverse ++ p :: B₁
  have hb1 : BackbiteAt G l₀ l₁ := by
    rw [hl0_split]; exact backbiteAt_append (by simp [A₁]; omega) (by simpa [A₁] using R.sub hap)
  have hr1 : rungs D l₁ = L - 1 := by
    have := rungs_backbite_rail_rm_rail (D := D) (B := B₁) (x := p) hA1_ne
      (by simp [A₁, hap]) (by simp [A₁, hpp'])
    change rungs D l₁ = rungs D (A₁ ++ p :: B₁) at this
    rw [this, ← hl0_split, hL]
  have hl1_eq : l₁ = p' :: (U.reverse ++ [c₀] ++ M₂.reverse ++ [b₀, b₁] ++ M₁.reverse ++ [a₁, p] ++ M₄ ++ [a₀]) := by
    simp [l₁, A₁, B₁, reverse_append, append_assoc]
  have hl_p'a₀ : lineDist d (R.line p') (R.line a₀) = 1 := by
    rw [R.lineDist_rail_eq hpp', R.lineDist_rail_eq hap.symm, lineDist_comm, hl_a]
  have hl1_lev : R.level l₁ = L := by
    rw [R.level_of_eq hl1_eq,
        show (p' :: (U.reverse ++ [c₀] ++ M₂.reverse ++ [b₀, b₁] ++ M₁.reverse ++ [a₁, p] ++ M₄ ++ [a₀])).getLast (by simp) = a₀ by simp,
        hr1, hl_p'a₀]; omega
  -- Move 2 (at a₀): add rail a₀-b₀, remove rung b₁-b₀
  set A₂ : List V := a₀ :: M₄.reverse ++ [p, a₁] ++ M₁ ++ [b₁]
  set B₂ : List V := M₂ ++ [c₀] ++ U ++ [p']
  have hl1_rev : l₁.reverse = A₂ ++ b₀ :: B₂ := by simp [hl1_eq, A₂, B₂, reverse_append, append_assoc]
  have hA2_ne : A₂ ≠ [] := by simp [A₂]
  set l₂ : List V := A₂.reverse ++ b₀ :: B₂
  have hb2 : BackbiteAt G l₁.reverse l₂ := by
    rw [hl1_rev]; exact backbiteAt_append (by simp [A₂]; omega) (by simpa [A₂] using R.sub hab)
  have hr2 : rungs D l₂ = L - 2 := by
    have := rungs_backbite_rail_rm_rung (D := D) (B := B₂) (x := b₀) hA2_ne
      (by simp [A₂, hab]) (by simp [A₂]; exact hb_nr)
    change rungs D l₂ + 1 = rungs D (A₂ ++ b₀ :: B₂) at this
    rw [← hl1_rev, rungs_reverse, hr1] at this; omega
  have hl2_eq : l₂ = b₁ :: (M₁.reverse ++ [a₁, p] ++ M₄ ++ [a₀, b₀] ++ M₂ ++ [c₀] ++ U ++ [p']) := by
    simp [l₂, A₂, B₂, reverse_append, append_assoc]
  have hl_b₁p' : lineDist d (R.line b₁) (R.line p') = 0 := by
    rw [lineDist_comm, R.lineDist_rail_eq hpp', R.lineDist_rail_eq hap.symm, lineDist_comm]
    exact lineDist_of_dvd hl_b₁
  have hl2_lev : R.level l₂ = L - 2 := by
    rw [R.level_of_eq hl2_eq,
        show (b₁ :: (M₁.reverse ++ [a₁, p] ++ M₄ ++ [a₀, b₀] ++ M₂ ++ [c₀] ++ U ++ [p'])).getLast (by simp) = p' by simp,
        hr2, hl_b₁p', add_zero]
  -- Move 3 (at b₁): add rail b₁-c₁, remove rung c₀-c₁
  set A₃ : List V := b₁ :: M₁.reverse ++ [a₁, p] ++ M₄ ++ [a₀, b₀] ++ M₂ ++ [c₀]
  set B₃ : List V := T
  have hl2_split : l₂ = A₃ ++ c₁ :: B₃ := by simp [hl2_eq, A₃, B₃, append_assoc, hS]
  have hA3_ne : A₃ ≠ [] := by simp [A₃]
  set l₃ : List V := A₃.reverse ++ c₁ :: B₃
  have hb3 : BackbiteAt G l₂ l₃ := by
    rw [hl2_split]; exact backbiteAt_append (by simp [A₃]; omega) (by simpa [A₃] using R.sub hbc)
  have hr3 : rungs D l₃ = L - 3 := by
    have := rungs_backbite_rail_rm_rung (D := D) (B := B₃) (x := c₁) hA3_ne
      (by simp [A₃, hbc]) (by simp [A₃]; exact hc_nr)
    change rungs D l₃ + 1 = rungs D (A₃ ++ c₁ :: B₃) at this
    rw [← hl2_split, hr2] at this; omega
  have hl3_eq : l₃ = c₀ :: (M₂.reverse ++ [b₀, a₀] ++ M₄.reverse ++ [p, a₁] ++ M₁ ++ [b₁] ++ U ++ [p']) := by
    simp [l₃, A₃, B₃, reverse_append, append_assoc, hS]
  have hl_c₀p' : lineDist d (R.line c₀) (R.line p') = 1 := by
    have hd1 : (d : ℤ) ∣ R.line p' - R.line p := dvd_of_lineDist_eq_zero (by omega)
      (by rw [R.lineDist_rail_eq hpp', lineDist_self])
    have hd2 : (d : ℤ) ∣ R.line p - R.line a₁ := dvd_of_lineDist_eq_zero (by omega)
      (by rw [R.lineDist_rail_eq hap.symm, lineDist_self])
    have hd3 : (d : ℤ) ∣ R.line a₁ - R.line b₁ := by simpa [neg_sub] using hl_b₁.neg_right
    have hd4 : (d : ℤ) ∣ R.line b₁ - R.line c₁ := dvd_of_lineDist_eq_zero (by omega)
      (by rw [R.lineDist_rail_eq hbc, lineDist_self])
    have hcp : (d : ℤ) ∣ R.line p' - R.line c₁ :=
      ((hd1.add hd2).add (hd3.add hd4)) |> fun hx => by
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hx
    rw [lineDist_congr (by rw [sub_self]; exact dvd_zero _) hcp]
    exact R.lineDist_adj_rung hd hc_g hc_nr
  have hl3_lev : R.level l₃ = L - 2 := by
    rw [R.level_of_eq hl3_eq,
        show (c₀ :: (M₂.reverse ++ [b₀, a₀] ++ M₄.reverse ++ [p, a₁] ++ M₁ ++ [b₁] ++ U ++ [p'])).getLast (by simp) = p' by simp,
        hr3, hl_c₀p']; omega
  refine ⟨l₃, ?_, hr3, hl3_lev⟩
  exact (BoundedLinked.backbite hb1 (le_of_eq hl0_lev) (le_of_eq hl1_lev)).trans
    ((bounded_backbite_rev R.level_reverse hb2 (le_of_eq hl1_lev) (by omega)).trans
      (BoundedLinked.backbite hb3 (by omega) (by omega)))

/-- **Three-move unzip of a triple crossing.**
Open a closed row with `L` rungs at a rung `a₀ → a₁`, yielding
`l₀ = a₁ :: M₁ ++ [b₁, b₀] ++ M₂ ++ [c₀, c₁] ++ M₃ ++ [p', p] ++ M₄ ++ [a₀]`,
where `a₀ - a₁`, `b₁ - b₀`, and `c₀ - c₁` are rungs, and `a₁ - p`, `p' - p`, `a₀ - b₀`, and
`b₁ - c₁` are rails. Three backbites staying at `level ≤ L` yield a path `l₃` with `L - 3` rungs
and `level = L - 2`:
1. at `a₁`: add rail `a₁ - p`, remove rail `p' - p` (`L - 1` rungs, `level = L`);
2. at `a₀`: add rail `a₀ - b₀`, remove rung `b₁ - b₀` (`L - 2` rungs, `level = L - 2`);
3. at `b₁`: add rail `b₁ - c₁`, remove rung `c₀ - c₁` (`L - 3` rungs, `level = L - 2`).
Here `p'` and `c₁` are two different notes of the row; `triple_crossing_unzip_short` is the case
`p' = c₁`. -/
theorem triple_crossing_unzip (hd : 2 ≤ d)
    {a₀ a₁ b₀ b₁ c₀ c₁ p' p : V} {M₁ M₂ M₃ M₄ : List V} {L : ℕ}
    (hL : rungs D (a₁ :: M₁ ++ [b₁, b₀] ++ M₂ ++ [c₀, c₁] ++ M₃ ++ [p', p] ++ M₄ ++ [a₀]) = L - 1)
    (hLpos : 3 ≤ L)
    (ha_g : G.Adj a₀ a₁) (ha_nr : ¬ D.Adj a₀ a₁)
    (hc_g : G.Adj c₀ c₁) (hc_nr : ¬ D.Adj c₀ c₁)
    (hb_nr : ¬ D.Adj b₁ b₀)
    (hap : D.Adj a₁ p) (hpp' : D.Adj p' p)
    (hab : D.Adj a₀ b₀) (hbc : D.Adj b₁ c₁)
    (hl_b₁ : (d : ℤ) ∣ R.line b₁ - R.line a₁) :
    let l₀ := a₁ :: M₁ ++ [b₁, b₀] ++ M₂ ++ [c₀, c₁] ++ M₃ ++ [p', p] ++ M₄ ++ [a₀]
    ∃ l₃, BoundedLinked G R.level L l₀ l₃ ∧
      rungs D l₃ = L - 3 ∧
      R.level l₃ = L - 2 := by
  have h := R.triple_crossing_unzip_aux hd (T := M₃ ++ [p']) (U := c₁ :: M₃) (M₁ := M₁) (M₂ := M₂)
    (M₄ := M₄) (L := L) rfl (by simpa [append_assoc] using hL) hLpos ha_g ha_nr hc_g hc_nr hb_nr
    hap hpp' hab hbc hl_b₁
  simpa [append_assoc] using h

/-- **The same three moves when the second stretch on the line of `a₁` has two notes only**, `c₁`
and `p`: the note `p'` before `p` is then `c₁`, and the row is
`l₀ = a₁ :: M₁ ++ [b₁, b₀] ++ M₂ ++ [c₀, c₁, p] ++ M₄ ++ [a₀]`. This is the case of lines of exactly
four notes, which `triple_crossing_unzip` leaves out. -/
theorem triple_crossing_unzip_short (hd : 2 ≤ d)
    {a₀ a₁ b₀ b₁ c₀ c₁ p : V} {M₁ M₂ M₄ : List V} {L : ℕ}
    (hL : rungs D (a₁ :: M₁ ++ [b₁, b₀] ++ M₂ ++ [c₀, c₁, p] ++ M₄ ++ [a₀]) = L - 1)
    (hLpos : 3 ≤ L)
    (ha_g : G.Adj a₀ a₁) (ha_nr : ¬ D.Adj a₀ a₁)
    (hc_g : G.Adj c₀ c₁) (hc_nr : ¬ D.Adj c₀ c₁)
    (hb_nr : ¬ D.Adj b₁ b₀)
    (hap : D.Adj a₁ p) (hcp : D.Adj c₁ p)
    (hab : D.Adj a₀ b₀) (hbc : D.Adj b₁ c₁)
    (hl_b₁ : (d : ℤ) ∣ R.line b₁ - R.line a₁) :
    let l₀ := a₁ :: M₁ ++ [b₁, b₀] ++ M₂ ++ [c₀, c₁, p] ++ M₄ ++ [a₀]
    ∃ l₃, BoundedLinked G R.level L l₀ l₃ ∧
      rungs D l₃ = L - 3 ∧
      R.level l₃ = L - 2 := by
  have h := R.triple_crossing_unzip_aux hd (T := []) (U := []) (M₁ := M₁) (M₂ := M₂) (M₄ := M₄)
    (L := L) rfl (by simpa [append_assoc] using hL) hLpos ha_g ha_nr hc_g hc_nr hb_nr hap hcp hab
    hbc hl_b₁
  simpa [append_assoc] using h

/-- For `L = d + 2`, the triple-crossing unzip reaches `d - 1` rungs directly in `3` backbites
staying at `level ≤ d + 2`. -/
theorem triple_crossing_unzip_to_min (hd : 2 ≤ d)
    {a₀ a₁ b₀ b₁ c₀ c₁ p' p : V} {M₁ M₂ M₃ M₄ : List V}
    (hL : rungs D (a₁ :: M₁ ++ [b₁, b₀] ++ M₂ ++ [c₀, c₁] ++ M₃ ++ [p', p] ++ M₄ ++ [a₀]) = d + 1)
    (ha_g : G.Adj a₀ a₁) (ha_nr : ¬ D.Adj a₀ a₁)
    (hc_g : G.Adj c₀ c₁) (hc_nr : ¬ D.Adj c₀ c₁)
    (hb_nr : ¬ D.Adj b₁ b₀)
    (hap : D.Adj a₁ p) (hpp' : D.Adj p' p)
    (hab : D.Adj a₀ b₀) (hbc : D.Adj b₁ c₁)
    (hl_b₁ : (d : ℤ) ∣ R.line b₁ - R.line a₁) :
    let l₀ := a₁ :: M₁ ++ [b₁, b₀] ++ M₂ ++ [c₀, c₁] ++ M₃ ++ [p', p] ++ M₄ ++ [a₀]
    ∃ l₃, BoundedLinked G R.level (d + 2) l₀ l₃ ∧
      rungs D l₃ = d - 1 ∧
      R.level l₃ = d :=
  R.triple_crossing_unzip hd (L := d + 2) (by omega) (by omega)
    ha_g ha_nr hc_g hc_nr hb_nr hap hpp' hab hbc hl_b₁

/-- For `L = d + 2`, `triple_crossing_unzip_short` reaches `d - 1` rungs directly in `3` backbites
staying at `level ≤ d + 2`. -/
theorem triple_crossing_unzip_short_to_min (hd : 2 ≤ d)
    {a₀ a₁ b₀ b₁ c₀ c₁ p : V} {M₁ M₂ M₄ : List V}
    (hL : rungs D (a₁ :: M₁ ++ [b₁, b₀] ++ M₂ ++ [c₀, c₁, p] ++ M₄ ++ [a₀]) = d + 1)
    (ha_g : G.Adj a₀ a₁) (ha_nr : ¬ D.Adj a₀ a₁)
    (hc_g : G.Adj c₀ c₁) (hc_nr : ¬ D.Adj c₀ c₁)
    (hb_nr : ¬ D.Adj b₁ b₀)
    (hap : D.Adj a₁ p) (hcp : D.Adj c₁ p)
    (hab : D.Adj a₀ b₀) (hbc : D.Adj b₁ c₁)
    (hl_b₁ : (d : ℤ) ∣ R.line b₁ - R.line a₁) :
    let l₀ := a₁ :: M₁ ++ [b₁, b₀] ++ M₂ ++ [c₀, c₁, p] ++ M₄ ++ [a₀]
    ∃ l₃, BoundedLinked G R.level (d + 2) l₀ l₃ ∧
      rungs D l₃ = d - 1 ∧
      R.level l₃ = d :=
  R.triple_crossing_unzip_short hd (L := d + 2) (by omega) (by omega)
    ha_g ha_nr hc_g hc_nr hb_nr hap hcp hab hbc hl_b₁

/-- **Cyclic-interval classification for `L = d + 2` winding once around the lines.**
On `N ≥ 3` columns (represented as `0, 1, …, N - 1`), after fixing `r = 0` and the first interval
of line `0` as `{0, …, a}` (`a + 2 < N`, leaving at least two distinct columns `b, c` for the
second interval `{a + 1, …, N - 1}`), suppose line `1` is partitioned into two nonempty cyclic
intervals: one from `a` to `b` (not containing `c`), and the complement from `c` to `p`.
Then necessarily one of three cases holds:
1. `(b, c) = (N - 1, a + 1)` and `a, c` are consecutive columns (same-direction box `(a, c)`);
2. `(a, b, c) = (0, 1, N - 1)` and `a, c` are consecutive modulo `N` (same-direction box `(a, c)`);
3. `4 ≤ N` and `(a, b, c, p) = (N - 3, N - 2, N - 1, N - 4)` (the triple-crossing unzip geometry,
   with second line-`1` interval `{N - 1, 0, …, N - 4}` of length `N - 2 ≥ 2`): for `N ≥ 5` its
   moves are `triple_crossing_unzip`; for `N = 4` that interval is `{c, p} = {3, 0}`, and they are
   `triple_crossing_unzip_short`. -/
theorem winding_d_add_two_cases {N a b c p : ℕ}
    (ha_lt : a + 2 < N)
    (hL0 : (b = a + 1 ∧ c = N - 1) ∨ (b = N - 1 ∧ c = a + 1))
    -- Direction `d1a` of the line-1 arc from `a` to `b` avoiding `c`, and resulting endpoint `p`:
    (hL1 :
      -- `d1a = +1`: arc is `[a, a+1, ..., b]` avoiding `c`, complement starts at `c`
      ((∀ x, a ≤ x → x ≤ b → x ≠ c) ∧ b ≥ a ∧
        ((c = (b + 1) % N ∧ p = (a + N - 1) % N ∧ (a ≠ 0 ∨ b + 2 ≤ N)) ∨
         (p = (b + 1) % N ∧ c = (a + N - 1) % N))) ∨
      -- `d1a = -1`: arc goes down from `a` through `0` to `b` avoiding `c`, complement starts at `c`
      ((∀ x, x ≤ a → x ≠ c) ∧ (∀ x, b ≤ x → x < N → x ≠ c) ∧ b > a ∧
        ((c = a + 1 ∧ p = b - 1) ∨
         (p = a + 1 ∧ c = b - 1)))) :
    (b = N - 1 ∧ c = a + 1) ∨
    (a = 0 ∧ b = 1 ∧ c = N - 1) ∨
    (4 ≤ N ∧ a = N - 3 ∧ b = N - 2 ∧ c = N - 1 ∧ p = N - 4) := by
  rcases hL0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Case 2: b = a + 1, c = N - 1
    by_cases ha0 : a = 0
    · exact Or.inr (Or.inl ⟨ha0, by omega, rfl⟩)
    · rcases hL1 with ⟨_, _, ⟨hc, hp, _⟩ | ⟨hp, hc⟩⟩ | ⟨_, hhi, _, _⟩
      · -- c = (a + 2) % N, p = (a + N - 1) % N
        have hc' : (a + 1 + 1) % N = a + 2 := Nat.mod_eq_of_lt (by omega)
        have hp' : (a + N - 1) % N = a - 1 := by
          rw [show a + N - 1 = (a - 1) + N by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
        rw [hc'] at hc
        rw [hp'] at hp
        have ha3 : a = N - 3 := by omega
        exact Or.inr (Or.inr ⟨by omega, ha3, by omega, rfl, by omega⟩)
      · -- c = (a + N - 1) % N = a - 1 contradicts c = N - 1
        have hc' : (a + N - 1) % N = a - 1 := by
          rw [show a + N - 1 = (a - 1) + N by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
        rw [hc'] at hc
        omega
      · -- d1a = -1 hits c = N - 1
        exact absurd rfl (hhi (N - 1) (by omega) (by omega))
  · -- Case 1: b = N - 1, c = a + 1
    exact Or.inl ⟨rfl, rfl⟩

end Rails

end Backbite
