module

public import MusicConjectures.Paths.BackbiteTight

/-!
# Closed row descent on rail-and-rung graphs

This file formalizes the constructive descent results from "Every closed row comes down"
(`notes/problems/arxiv-2610.05068.md`) on a rail-and-rung graph `Rails d N h G D f`:

1. **`staple_lowers`**: a staple `x → y – z → n – n₂` in a closed row with `L` rungs is a crossing
   at a rung (`BackbiteTight.crossing_rung_lowers`), so `2` rail backbites staying at `level ≤ L`
   yield `L - 2` rungs with ends at most `2` lines apart.
2. **`UniformRow`**: a closed Hamiltonian path using only `+a` (rail) and `+b` (rung) steps with
   `L = k * d` rungs (`k ≥ 2` runs per line, each run of length at least `2`). By Housman's lemma,
   the exits are preserved by `D : (i, s) ↦ (i + 1, s - 1)`, giving the shift parameters `s, δ`
   with `s + δ = L`, `2 ≤ s < L`, and `1 ≤ δ ≤ L - 2`.
3. **`uniform_len_two_lowers`** (Theorem 2(i)): when every run has length `2`, repeatedly adding
   the rail gap at the front descends at `level ≤ L` to `L - 2` rungs with ends at most `2` lines
   apart.
4. **`uniform_ge_three_lowers`** (Theorem 2(ii)): when some run has length `g ≥ 3`, the state
   machine `S_j` (moves 1, 2, 3) followed if needed by `S_i` (moves 4, 5: Hop, Flip, Zip) descends
   at `level ≤ L` to `L - 2` rungs with ends at most `2` lines apart.
5. **`uniform_lowers`**: combines (i) and (ii) for every `UniformRow`.

The question is A. Kazazi's, arXiv:2610.05068; the proofs follow
`notes/problems/arxiv-2610.05068.md`.
-/

@[expose] public section

namespace Backbite.Descent

open List SimpleGraph

variable {V : Type*} {G D : SimpleGraph V} {d N : ℕ} {h : ℤ} {f : ℤ → ℤ → V}

/-! ### Part 1: Staples -/

/-- **A staple is a crossing**: opening a closed row with `L` rungs at `x → y` where
`x → y – z → n – n₂` goes round a square (`x – n` a rail gap, `q – q'` the rung across `y`'s gap)
gives `2` rail backbites staying at `level ≤ L` reaching `L - 2` rungs with ends at most `2` lines
apart. This is `crossing_rung_lowers` with `M₁ = [z]`. -/
theorem staple_lowers (R : Rails d N h G D f) (hd : 2 ≤ d)
    {x y z n n₂ q q' : V} {M₂ M₃ : List V} {L : ℕ}
    (hL : rungs D (y :: z :: n :: n₂ :: (M₂ ++ [q, q'] ++ M₃ ++ [x])) = L - 1) (hLpos : 2 ≤ L)
    (hxy_g : G.Adj x y) (hxy_nr : ¬ D.Adj x y)
    (hxn : D.Adj x n) (hnn₂ : D.Adj n n₂)
    (hyq : D.Adj y q) (hqq'_g : G.Adj q q') (hqq'_nr : ¬ D.Adj q q') :
    let l₀ := y :: z :: n :: n₂ :: (M₂ ++ [q, q'] ++ M₃ ++ [x])
    ∃ l₂, BoundedLinked G R.level L l₀ l₂ ∧
      rungs D l₂ = L - 2 ∧
      (∃ hne : l₂ ≠ [], lineDist d (R.line (l₂.head hne)) (R.line (l₂.getLast hne)) ≤ 2) := by
  have h := R.crossing_rung_lowers hd (M₁ := [z]) (M₂ := M₂) (M₃ := M₃)
    (by simpa [append_assoc] using hL) hLpos hxy_g hxy_nr hxn hnn₂ hyq hqq'_g hqq'_nr
  simpa [append_assoc] using h

/-! ### Part 2: Small list-surgery helpers for uniform `+a, +b` rows -/

private theorem backbite_front {A B : List V} {x : V}
    (hA : 2 ≤ A.length) (hadj : G.Adj (A[0]'(by omega)) x) :
    BackbiteAt G (A ++ x :: B) (A.reverse ++ x :: B) :=
  backbiteAt_append hA hadj

private theorem backbite_back_rev {A B : List V} {x : V}
    (hB : 2 ≤ B.length) (hadj : G.Adj (B[B.length - 1]'(by omega)) x) :
    BackbiteAt G (A ++ x :: B).reverse (B ++ x :: A.reverse) := by
  have hrev : (A ++ x :: B).reverse = B.reverse ++ x :: A.reverse := by
    simp [reverse_append, append_assoc]
  rw [hrev]
  have hlen : B.reverse.length = B.length := length_reverse
  have h0 : B.reverse[0]'(by omega) = B[B.length - 1]'(by omega) := by
    rw [getElem_reverse]; congr 1
  simpa [reverse_reverse] using backbiteAt_append (A := B.reverse) (B := A.reverse) (x := x)
    (by omega) (by rw [h0]; exact hadj)

private theorem rungs_append_two (A B : List V) (hA : A ≠ []) (hB : B ≠ []) :
    rungs D (A ++ B) = rungs D A + rungCost D (A.getLast hA) (B.head hB) + rungs D B := by
  cases B with
  | nil => exact absurd rfl hB
  | cons b B' =>
    have := rungs_append_cost (D := D) (A := A) (B := B') (x := b) hA
    simpa [rungs_cons_cons, head_cons] using this

private theorem rungs_backbite_rung_rm_rung {A B : List V} {x : V} (hA : A ≠ [])
    (hadd : ¬ D.Adj (A.head hA) x) (hrm : ¬ D.Adj (A.getLast hA) x) :
    rungs D (A.reverse ++ x :: B) = rungs D (A ++ x :: B) := by
  have h1 := rungs_append_cost (D := D) (A := A) (B := B) (x := x) hA
  have h2 := rungs_append_cost (D := D) (A := A.reverse) (B := B) (x := x)
    (by rw [ne_eq, reverse_eq_nil_iff]; exact hA)
  rw [rungs_reverse, getLast_reverse, rungCost_of_not_adj hadd] at h2
  rw [rungCost_of_not_adj hrm] at h1
  omega

private theorem rungs_backbite_rung_rm_rail {A B : List V} {x : V} (hA : A ≠ [])
    (hadd : ¬ D.Adj (A.head hA) x) (hrm : D.Adj (A.getLast hA) x) :
    rungs D (A.reverse ++ x :: B) = rungs D (A ++ x :: B) + 1 := by
  have h1 := rungs_append_cost (D := D) (A := A) (B := B) (x := x) hA
  have h2 := rungs_append_cost (D := D) (A := A.reverse) (B := B) (x := x)
    (by rw [ne_eq, reverse_eq_nil_iff]; exact hA)
  rw [rungs_reverse, getLast_reverse, rungCost_of_not_adj hadd] at h2
  rw [rungCost_of_adj hrm] at h1
  omega

private theorem bounded_backbite_rev {lev : List V → ℕ} {B : ℕ}
    (hrev : ∀ l, lev l.reverse = lev l) {l₁ l₂ : List V}
    (hb : BackbiteAt G l₁.reverse l₂) (h₁ : lev l₁ ≤ B) (h₂ : lev l₂ ≤ B) :
    BoundedLinked G lev B l₁ l₂ :=
  (BoundedLinked.reverse (hrev l₁) h₁).trans
    (BoundedLinked.backbite hb (by rwa [hrev l₁]) h₂)

/-! ### Part 3: Uniform `+a, +b` closed rows and the shift parameters `(L, s, δ)` -/

/-- A closed row on `Rails d N h G D f` using only `+a` (rail) and `+b` (rung) steps, with `L`
runs indexed by `ZMod L`. Each run `r` starts at `(line r, col r)` and has `len r ≥ 2` consecutive
notes along its line; its exit `exit r` steps by `+b` to `entry (r + 1)`. -/
structure UniformRow (R : Rails d N h G D f) (L : ℕ) where
  hL_pos : 0 < L
  line : ZMod L → ℤ
  col : ZMod L → ℤ
  len : ZMod L → ℕ
  len_ge : ∀ r, 2 ≤ len r
  len_lt : ∀ r, len r < N
  step_b : ∀ r, f (line r + 1) (col r + (len r - 1 : ℤ)) = f (line (r + 1)) (col (r + 1))
  /-- Distinct `(r, t)` (`0 ≤ t < len r`) give distinct vertices. -/
  nodup_idx : ∀ (r₁ r₂ : ZMod L) (t₁ t₂ : ℕ), t₁ < len r₁ → t₂ < len r₂ →
    f (line r₁) (col r₁ + t₁) = f (line r₂) (col r₂ + t₂) → r₁ = r₂ ∧ t₁ = t₂
  /-- Every vertex belongs to some run. -/
  cover : ∀ v : V, ∃ (r : ZMod L) (t : ℕ), t < len r ∧ v = f (line r) (col r + t)
  /-- Shift parameter `s` such that the exit of `r + s` immediately follows `exit r` along `+a`. -/
  s : ℕ
  hs_ge : 2 ≤ s
  hs_lt : s < L
  /-- `D = T^(1 + δ)` shifts every run by `(line + 1, col - 1)` and preserves run length. -/
  shift_len : ∀ r, len (r + ((1 + (L - s)) : ℕ)) = len r
  shift_exit : ∀ r, f (line (r + ((1 + (L - s)) : ℕ))) (col (r + ((1 + (L - s)) : ℕ)) + (len r - 1 : ℤ)) =
    f (line r + 1) (col r + (len r - 1 : ℤ) - 1)
  step_a : ∀ r, f (line r) (col r + (len r : ℤ)) = f (line (r + s)) (col (r + s))

namespace UniformRow

variable {L : ℕ} {R : Rails d N h G D f} (U : UniformRow R L)

/-- `δ = L - s ≥ 1`, so `s + δ = L` and `r + (1 + δ) = r - s` in `ZMod L`. -/
def δ : ℕ := L - U.s

theorem hδ_pos : 1 ≤ U.δ := by unfold δ; have := U.hs_lt; omega
theorem hs_add_δ : U.s + U.δ = L := by unfold δ; have := U.hs_lt; omega

/-- Note `t` steps from the start of run `r` (`0 ≤ t < U.len r`). -/
def node (r : ZMod L) (t : ℕ) : V := f (U.line r) (U.col r + t)

/-- Entry (first note) of run `r`. -/
def entry (r : ZMod L) : V := U.node r 0

/-- Exit (last note) of run `r`. -/
def exit (r : ZMod L) : V := U.node r (U.len r - 1)

/-- The vertices of run `r` in forward (`+a`) order. -/
def run (r : ZMod L) : List V := (range (U.len r)).map (U.node r)

theorem run_length (r : ZMod L) : (U.run r).length = U.len r := by simp [run]
theorem run_ne_nil (r : ZMod L) : U.run r ≠ [] := by
  intro h; have := U.run_length r; rw [h] at this; simp only [length_nil] at this; have := U.len_ge r; omega

theorem run_head (r : ZMod L) : (U.run r).head (U.run_ne_nil r) = U.entry r := by
  rw [head_eq_getElem]; simp [run, entry]

theorem run_getLast (r : ZMod L) : (U.run r).getLast (U.run_ne_nil r) = U.exit r := by
  rw [getLast_eq_getElem]; simp [run, exit]

theorem run_rungs_zero (r : ZMod L) : rungs D (U.run r) = 0 := by
  have hch : (U.run r).IsChain D.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [run, length_map, length_range] at hi
    simp only [run, getElem_map, getElem_range, node]
    apply R.rail.mpr; left; congr 1; push_cast; ring
  have hzero : ∀ l : List V, l.IsChain D.Adj → rungs D l = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a t ih =>
      cases t with
      | nil => intro _; rfl
      | cons b t' =>
        intro hc
        rw [rungs_cons_cons, rungCost_of_adj (isChain_cons_cons.mp hc).1,
          ih (isChain_cons_cons.mp hc).2]
  exact hzero _ hch

theorem step_a_adj (r : ZMod L) : D.Adj (U.exit r) (U.entry (r + U.s)) := by
  unfold exit entry node
  rw [R.rail]; left
  have hcast : ((U.len r - 1 : ℕ) : ℤ) + 1 = (U.len r : ℤ) := by
    have := U.len_ge r; omega
  rw [show U.col r + ((U.len r - 1 : ℕ) : ℤ) + 1 = U.col r + (U.len r : ℤ) by linarith]
  simpa using (U.step_a r).symm

theorem step_b_adj (hd : 2 ≤ d) (r : ZMod L) : G.Adj (U.exit r) (U.entry (r + 1)) ∧ ¬D.Adj (U.exit r) (U.entry (r + 1)) := by
  unfold exit entry node
  have hcast : ((U.len r - 1 : ℕ) : ℤ) = (U.len r : ℤ) - 1 := by
    have := U.len_ge r; omega
  have heq : f (U.line r + 1) (U.col r + ((U.len r - 1 : ℕ) : ℤ)) = f (U.line (r + 1)) (U.col (r + 1)) := by
    rw [hcast]; exact U.step_b r
  have hg : G.Adj (f (U.line r) (U.col r + ((U.len r - 1 : ℕ) : ℤ))) (f (U.line (r + 1)) (U.col (r + 1))) := by
    rw [← heq]; exact R.rung hd _ _
  have hnr : ¬D.Adj (f (U.line r) (U.col r + ((U.len r - 1 : ℕ) : ℤ))) (f (U.line (r + 1)) (U.col (r + 1))) := by
    intro hr
    rw [← heq, R.rail] at hr
    rcases hr with hr | hr <;> (
      have hdvd := R.cyc hr
      rw [show U.line r + 1 - U.line r = 1 by ring] at hdvd
      have h1 := Int.le_of_dvd (by omega : (0 : ℤ) < 1) hdvd
      omega)
  exact ⟨by simpa using hg, by simpa using hnr⟩

/-- Slice of run `r` from index `a` to index `b` inclusive (empty if `a > b`). -/
def slice (r : ZMod L) (a b : ℕ) : List V :=
  ((range (b + 1 - a)).map fun t => U.node r (a + t))

theorem slice_length (r : ZMod L) {a b : ℕ} (_hab : a ≤ b) : (U.slice r a b).length = b + 1 - a := by
  simp [slice]

theorem slice_ne_nil (r : ZMod L) {a b : ℕ} (hab : a ≤ b) : U.slice r a b ≠ [] := by
  intro h; have := U.slice_length r hab; rw [h] at this; simp at this; omega

theorem slice_head (r : ZMod L) {a b : ℕ} (hab : a ≤ b) :
    (U.slice r a b).head (U.slice_ne_nil r hab) = U.node r a := by
  rw [head_eq_getElem]; simp [slice]

theorem slice_getLast (r : ZMod L) {a b : ℕ} (hab : a ≤ b) :
    (U.slice r a b).getLast (U.slice_ne_nil r hab) = U.node r b := by
  rw [getLast_eq_getElem]; simp [slice]; congr 1; omega

theorem slice_rungs_zero (r : ZMod L) (a b : ℕ) : rungs D (U.slice r a b) = 0 := by
  have hch : (U.slice r a b).IsChain D.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [slice, length_map, length_range] at hi
    simp only [slice, getElem_map, getElem_range, node]
    apply R.rail.mpr; left; congr 1; push_cast; ring
  have hzero : ∀ l : List V, l.IsChain D.Adj → rungs D l = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x t ih =>
      cases t with
      | nil => intro _; rfl
      | cons y t' =>
        intro hc
        rw [rungs_cons_cons, rungCost_of_adj (isChain_cons_cons.mp hc).1,
          ih (isChain_cons_cons.mp hc).2]
  exact hzero _ hch

theorem slice_split (r : ZMod L) {a c b : ℕ} (hac : a ≤ c) (hcb : c < b) :
    U.slice r a b = U.slice r a c ++ U.slice r (c + 1) b := by
  unfold slice
  have he : b + 1 - a = (c + 1 - a) + (b + 1 - (c + 1)) := by omega
  rw [he, range_add, map_append, List.map_map]
  congr 1; refine map_congr_left fun t _ => ?_
  simp only [Function.comp_def]; congr 1; omega

theorem slice_full (r : ZMod L) : U.slice r 0 (U.len r - 1) = U.run r := by
  unfold slice run
  have := U.len_ge r
  simp [show U.len r - 1 + 1 = U.len r by omega]

theorem node_adj_rail (r : ZMod L) (a : ℕ) : D.Adj (U.node r a) (U.node r (a + 1)) := by
  unfold node; apply R.rail.mpr; left; congr 1; push_cast; ring

theorem node_adj_rail_symm (r : ZMod L) (a : ℕ) : D.Adj (U.node r (a + 1)) (U.node r a) :=
  (U.node_adj_rail r a).symm

/-- Concatenation of consecutive runs `a, a + 1, ..., a + k - 1`. -/
def runs (a : ZMod L) : ℕ → List V
  | 0 => []
  | k + 1 => U.run a ++ runs (a + 1) k

theorem runs_ne_nil (a : ZMod L) {k : ℕ} (hk : 0 < k) : U.runs a k ≠ [] := by
  cases k with
  | zero => omega
  | succ k => simp [runs, U.run_ne_nil]

theorem runs_head (a : ZMod L) {k : ℕ} (hk : 0 < k) :
    (U.runs a k).head (U.runs_ne_nil a hk) = U.entry a := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [runs]
    rw [head_append_of_ne_nil (U.run_ne_nil a), U.run_head]

theorem runs_getLast (a : ZMod L) {k : ℕ} (hk : 0 < k) :
    (U.runs a k).getLast (U.runs_ne_nil a hk) = U.exit (a + (k - 1 : ℕ)) := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [runs, U.run_getLast]
    | succ k =>
      have hne : U.runs (a + 1) (k + 1) ≠ [] := U.runs_ne_nil _ (by omega)
      calc (U.runs a (k + 1 + 1)).getLast (U.runs_ne_nil a hk)
          = (U.run a ++ U.runs (a + 1) (k + 1)).getLast (append_ne_nil_of_right_ne_nil _ hne) := rfl
        _ = (U.runs (a + 1) (k + 1)).getLast hne := getLast_append_of_ne_nil _ hne
        _ = U.exit (a + 1 + ↑(k + 1 - 1)) := ih (a + 1) (by omega)
        _ = U.exit (a + ↑(k + 1 + 1 - 1)) := by
            congr 1
            rw [show k + 1 - 1 = k by omega, show k + 1 + 1 - 1 = k + 1 by omega]
            push_cast; ring

theorem runs_rungs (hd : 2 ≤ d) (a : ZMod L) {k : ℕ} (hk : 0 < k) :
    rungs D (U.runs a k) = k - 1 := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [runs, U.run_rungs_zero]
    | succ k =>
      have hne : U.runs (a + 1) (k + 1) ≠ [] := U.runs_ne_nil _ (by omega)
      rw [runs, rungs_append_two _ _ (U.run_ne_nil a) hne, U.run_rungs_zero,
        U.run_getLast, U.runs_head _ (by omega),
        rungCost_of_not_adj (U.step_b_adj hd a).2, ih (a + 1) (by omega)]
      omega

theorem runs_append (a : ZMod L) (k₁ k₂ : ℕ) :
    U.runs a (k₁ + k₂) = U.runs a k₁ ++ U.runs (a + k₁) k₂ := by
  induction k₁ generalizing a with
  | zero => simp [runs]
  | succ k₁ ih =>
    rw [show k₁ + 1 + k₂ = (k₁ + k₂) + 1 by omega, runs, ih (a + 1), runs, append_assoc]
    congr 2; push_cast; ring

/-- The rung `exit (r + 1 + δ) → entry (r + 1)` matches `D` applied to `exit r`. -/
theorem shift_len_eq (r : ZMod L) : U.len (r + ((1 + U.δ : ℕ) : ZMod L)) = U.len r := by
  have h := U.shift_len r
  simpa [δ] using h

/-- `m_r = exit (sr r)` where `sr` steps backwards by `1 + δ` in `ZMod L`. -/
def sr (i : ℕ) : ZMod L := ((U.s - 1 : ℕ) : ZMod L) - (i : ZMod L) * ((1 + U.δ : ℕ) : ZMod L)

theorem sr_zero : U.sr 0 = ((U.s - 1 : ℕ) : ZMod L) := by simp [sr]

theorem sr_succ (i : ℕ) : U.sr (i + 1) = U.sr i - ((1 + U.δ : ℕ) : ZMod L) := by
  simp only [sr]; push_cast; ring

theorem sr_succ_add (i : ℕ) : U.sr (i + 1) + ((1 + U.δ : ℕ) : ZMod L) = U.sr i := by
  rw [sr_succ]; ring

theorem sr_add_s (i : ℕ) : U.sr i + (U.s : ZMod L) = U.sr i - (U.δ : ZMod L) := by
  have hsδ : (U.s : ZMod L) + (U.δ : ZMod L) = 0 := by
    have := congrArg (fun n : ℕ => (n : ZMod L)) U.hs_add_δ
    push_cast at this; simpa using this
  linear_combination hsδ

theorem sr_zero_add : U.sr 0 + ((1 + U.δ : ℕ) : ZMod L) = 0 := by
  rw [sr_zero]
  have hsδ : ((U.s + U.δ : ℕ) : ZMod L) = 0 := by rw [U.hs_add_δ]; simp
  have hs := U.hs_lt
  push_cast at hsδ ⊢
  have h1 : ((U.s - 1 : ℕ) : ZMod L) + 1 = (U.s : ZMod L) := by
    rw [show ((U.s - 1 : ℕ) : ZMod L) + 1 = (((U.s - 1) + 1 : ℕ) : ZMod L) by push_cast; rfl]
    congr 1; have := U.hs_ge; omega
  linear_combination h1 + hsδ

theorem len_sr (i : ℕ) : U.len (U.sr i) = U.len 0 := by
  induction i with
  | zero =>
    have h := U.shift_len_eq (U.sr 0)
    rw [U.sr_zero_add] at h
    exact h.symm
  | succ i ih =>
    have h := U.shift_len_eq (U.sr (i + 1))
    rw [U.sr_succ_add] at h
    exact h.symm.trans ih

theorem line_exit_eq_entry (r : ZMod L) : (d : ℤ) ∣ R.line (U.exit r) - R.line (U.entry r) := by
  unfold exit entry node
  have h1 := R.line_eq_f (U.line r) (U.col r + (U.len r - 1 : ℕ))
  have h2 := R.line_eq_f (U.line r) (U.col r + (0 : ℕ))
  have := dvd_sub h1 h2
  convert this using 1; ring

theorem lineDist_exit_entry (r : ZMod L) : lineDist d (R.line (U.exit r)) (R.line (U.entry r)) = 0 :=
  lineDist_of_dvd (U.line_exit_eq_entry r)

theorem lineDist_exit_eq_next_entry_s (r : ZMod L) :
    ∀ w, lineDist d (R.line (U.exit r)) (R.line w) = lineDist d (R.line (U.entry (r + U.s))) (R.line w) :=
  fun w => R.lineDist_rail_eq (U.step_a_adj r) w

theorem lineDist_step_b (hd : 2 ≤ d) (r : ZMod L) :
    lineDist d (R.line (U.exit r)) (R.line (U.entry (r + 1))) = 1 :=
  R.lineDist_adj_rung hd (U.step_b_adj hd r).1 (U.step_b_adj hd r).2

theorem lineDist_entry_add_s_eq_exit (r : ZMod L) :
    ∀ w, lineDist d (R.line (U.entry (r + U.s))) (R.line w) = lineDist d (R.line (U.exit r)) (R.line w) :=
  fun w => R.lineDist_rail_eq (U.step_a_adj r).symm w

/-! ### Part 4: Theorem 2(i) — all runs have length `2` -/

/-- In a uniform `+a, +b` row where every run has length `2`, repeatedly adding the rail gap at
the front lowers `rungs` from `L - 1` to `L - 2` staying at `level ≤ L`, with ends at most `2`
lines apart. -/
theorem len_two_lowers (hd : 2 ≤ d) (h2 : ∀ r, U.len r = 2) :
    let l₀ := (U.runs 1 (U.s - 1)).reverse ++ [U.exit 0] ++ U.runs (U.s : ZMod L) U.δ ++
      [U.entry 0]
    ∃ l', BoundedLinked G R.level L l₀ l' ∧
      rungs D l' = L - 2 ∧
      (∃ hne : l' ≠ [], lineDist d (R.line (l'.head hne)) (R.line (l'.getLast hne)) ≤ 2) := by
  intro l₀
  have hs := U.hs_ge
  have hslt := U.hs_lt
  have hδ := U.hδ_pos
  have hsδ := U.hs_add_δ
  have hrun2 : ∀ r, U.run r = [U.entry r, U.exit r] := by
    intro r
    unfold run entry exit
    rw [h2 r]; simp [range_succ]
  have hstep : ∀ (k p : ℕ) (P : List V),
      1 ≤ p → p ≤ U.s - 1 → p ≤ k →
      lineDist d (R.line (U.exit (p : ZMod L))) (R.line (U.entry 0)) = 1 →
      rungs D (U.exit (p : ZMod L) :: P ++ (U.runs 1 (p - 1)).reverse ++ [U.exit 0] ++
        U.runs (U.s : ZMod L) U.δ ++ [U.entry 0]) = L - 1 →
      ∃ l', BoundedLinked G R.level L
        (U.exit (p : ZMod L) :: P ++ (U.runs 1 (p - 1)).reverse ++ [U.exit 0] ++
          U.runs (U.s : ZMod L) U.δ ++ [U.entry 0]) l' ∧
        rungs D l' = L - 2 ∧
        (∃ hne : l' ≠ [], lineDist d (R.line (l'.head hne)) (R.line (l'.getLast hne)) ≤ 2) := by
    intro k
    induction k with
    | zero => intro p _ hp1 _ hpk; omega
    | succ k ih =>
      intro p P hp1 hp_le hpk hdist_p hr_st
      set st := U.exit (p : ZMod L) :: P ++ (U.runs 1 (p - 1)).reverse ++ [U.exit 0] ++
        U.runs (U.s : ZMod L) U.δ ++ [U.entry 0]
      have hst_lev : R.level st = L := by
        rw [R.level_of_eq (show st = U.exit (p : ZMod L) :: (P ++ (U.runs 1 (p - 1)).reverse ++
            [U.exit 0] ++ U.runs (U.s : ZMod L) U.δ ++ [U.entry 0]) from rfl),
          show (U.exit (p : ZMod L) :: (P ++ (U.runs 1 (p - 1)).reverse ++
            [U.exit 0] ++ U.runs (U.s : ZMod L) U.δ ++ [U.entry 0])).getLast (by simp) = U.entry 0 by simp,
          hr_st, hdist_p]; omega
      by_cases hpd : U.δ < p
      · -- Case A: `q = p - δ ≥ 1`, so `entry q` lies inside `(U.runs 1 (p - 1)).reverse`.
        set q := p - U.δ
        have hq1 : 1 ≤ q := by omega
        have hq_eq : ((p : ZMod L) + (U.s : ZMod L)) = (q : ZMod L) := by
          have hsδz : (U.s : ZMod L) + (U.δ : ZMod L) = 0 := by
            have := congrArg (fun n : ℕ => (n : ZMod L)) hsδ; push_cast at this; simpa using this
          have hqcast : (q : ZMod L) + (U.δ : ZMod L) = (p : ZMod L) := by
            rw [← Nat.cast_add, show q + U.δ = p by omega]
          linear_combination hsδz - hqcast
        have hruns_split : U.runs 1 (p - 1) =
            U.runs 1 (q - 1) ++ U.run (q : ZMod L) ++ U.runs ((q + 1 : ℕ) : ZMod L) (p - 1 - q) := by
          have e1 : p - 1 = (q - 1) + (1 + (p - 1 - q)) := by omega
          conv_lhs => rw [e1, U.runs_append]
          rw [U.runs_append]
          have h1q : (1 : ZMod L) + ((q - 1 : ℕ) : ZMod L) = (q : ZMod L) := by
            rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (q - 1) = q by omega]
          have h2q : (q : ZMod L) + ((1 : ℕ) : ZMod L) = ((q + 1 : ℕ) : ZMod L) := by push_cast; ring
          simp only [h1q, h2q, runs, nil_append, append_assoc]
        set A : List V := U.exit (p : ZMod L) :: P ++
          (U.runs ((q + 1 : ℕ) : ZMod L) (p - 1 - q)).reverse ++ [U.exit (q : ZMod L)]
        set B : List V := (U.runs 1 (q - 1)).reverse ++ [U.exit 0] ++
          U.runs (U.s : ZMod L) U.δ ++ [U.entry 0]
        have hst_eq : st = A ++ U.entry (q : ZMod L) :: B := by
          simp only [st, hruns_split, hrun2, reverse_append, reverse_cons, nil_append,
            A, B, append_assoc, cons_append]
        have hA_len : 2 ≤ A.length := by simp [A]; omega
        have hA_ne : A ≠ [] := by simp [A]
        have hadj_pq : D.Adj (U.exit (p : ZMod L)) (U.entry (q : ZMod L)) := by
          rw [← hq_eq]; exact U.step_a_adj (p : ZMod L)
        set st' : List V := A.reverse ++ U.entry (q : ZMod L) :: B
        have hb : BackbiteAt G st st' := by
          rw [hst_eq]; exact backbite_front hA_len (by simpa [A] using R.sub hadj_pq)
        have hrail_q : D.Adj (U.exit (q : ZMod L)) (U.entry (q : ZMod L)) := by
          have := U.node_adj_rail (q : ZMod L) 0; simpa [entry, exit, h2] using this.symm
        have hr_st' : rungs D st' = L - 1 := by
          have := rungs_backbite_rail_rm_rail (D := D) (B := B) (x := U.entry (q : ZMod L)) hA_ne
            (by simpa [A] using hadj_pq) (by simp [A, hrail_q])
          change rungs D st' = rungs D (A ++ U.entry (q : ZMod L) :: B) at this
          rw [← hst_eq, hr_st] at this; exact this
        have hdist_q : lineDist d (R.line (U.exit (q : ZMod L))) (R.line (U.entry 0)) = 1 := by
          have h1 := U.lineDist_exit_eq_next_entry_s (p : ZMod L) (U.entry 0)
          rw [hq_eq] at h1
          have h2' := R.lineDist_rail_eq hrail_q (U.entry 0)
          rw [h2', ← h1, hdist_p]
        set P' : List V := U.runs ((q + 1 : ℕ) : ZMod L) (p - 1 - q) ++ P.reverse ++
          [U.exit (p : ZMod L), U.entry (q : ZMod L)]
        have hst'_eq : st' = U.exit (q : ZMod L) :: P' ++ (U.runs 1 (q - 1)).reverse ++
            [U.exit 0] ++ U.runs (U.s : ZMod L) U.δ ++ [U.entry 0] := by
          simp [st', A, B, P', reverse_append, append_assoc]
        have hst'_lev : R.level st' = L := by
          rw [R.level_of_eq (show st' = U.exit (q : ZMod L) :: (P' ++ (U.runs 1 (q - 1)).reverse ++
              [U.exit 0] ++ U.runs (U.s : ZMod L) U.δ ++ [U.entry 0]) by simpa [append_assoc] using hst'_eq),
            show (U.exit (q : ZMod L) :: (P' ++ (U.runs 1 (q - 1)).reverse ++
              [U.exit 0] ++ U.runs (U.s : ZMod L) U.δ ++ [U.entry 0])).getLast (by simp) = U.entry 0 by simp,
            hr_st', hdist_q]; omega
        obtain ⟨l', hLB, hr', hend⟩ := ih q P' hq1 (by omega) (by omega) hdist_q (hst'_eq ▸ hr_st')
        exact ⟨l', (BoundedLinked.backbite hb (le_of_eq hst_lev) (le_of_eq hst'_lev)).trans
          (hst'_eq ▸ hLB), hr', hend⟩
      · -- Case B: `p ≤ δ`, so `entry (p + s)` is either `entry 0` (`p = δ`) or inside `U.runs s δ`.
        by_cases hpeq : p = U.δ
        · have hq_eq : ((p : ZMod L) + (U.s : ZMod L)) = 0 := by
            rw [hpeq]
            have := congrArg (fun n : ℕ => (n : ZMod L)) hsδ; push_cast at this; rw [add_comm]; simpa using this
          set A : List V := U.exit (p : ZMod L) :: P ++ (U.runs 1 (p - 1)).reverse ++
            [U.exit 0] ++ U.runs (U.s : ZMod L) U.δ
          have hst_eq : st = A ++ U.entry 0 :: [] := by simp [st, A, append_assoc]
          have hA_ne : A ≠ [] := by simp [A]
          have hA_len : 2 ≤ A.length := by simp [A]; omega
          have hadj_p0 : D.Adj (U.exit (p : ZMod L)) (U.entry 0) := by
            rw [← hq_eq]; exact U.step_a_adj (p : ZMod L)
          have hA_last : A.getLast hA_ne = U.exit ((L - 1 : ℕ) : ZMod L) := by
            show (U.exit (p : ZMod L) :: P ++ (U.runs 1 (p - 1)).reverse ++
              [U.exit 0] ++ U.runs (U.s : ZMod L) U.δ).getLast _ = _
            rw [getLast_append_of_ne_nil _ (U.runs_ne_nil _ (by omega)), U.runs_getLast _ (by omega)]
            congr 1; rw [← Nat.cast_add, show U.s + (U.δ - 1) = L - 1 by omega]
          have hL1_succ : ((L - 1 : ℕ) : ZMod L) + 1 = 0 := by
            rw [show ((L - 1 : ℕ) : ZMod L) + 1 = ((L : ℕ) : ZMod L) by
              rw [show (L : ℕ) = (L - 1) + 1 by omega]; push_cast; rfl]
            simp
          set l' : List V := A.reverse ++ [U.entry 0]
          have hb : BackbiteAt G st l' := by
            rw [hst_eq]; exact backbite_front hA_len (by simpa [A] using R.sub hadj_p0)
          have hr' : rungs D l' = L - 2 := by
            have := rungs_backbite_rail_rm_rung (D := D) (B := []) (x := U.entry 0) hA_ne
              (by simpa [A] using hadj_p0)
              (by rw [hA_last, ← hL1_succ]; exact (U.step_b_adj hd _).2)
            change rungs D l' + 1 = rungs D (A ++ U.entry 0 :: []) at this
            rw [← hst_eq, hr_st] at this; omega
          have hl'_dist : lineDist d (R.line (U.exit ((L - 1 : ℕ) : ZMod L))) (R.line (U.entry 0)) = 1 := by
            rw [← hL1_succ]; exact U.lineDist_step_b hd _
          have hl'_hd : l'.head (by simp [l']) = U.exit ((L - 1 : ℕ) : ZMod L) := by
            simp only [l']; rw [head_append_of_ne_nil (by simp [hA_ne]), head_reverse, hA_last]
          have hl'_lst : l'.getLast (by simp [l']) = U.entry 0 := by simp [l']
          have hl'_lev : R.level l' ≤ L := by
            rw [R.level_eq_head_last (by simp [l']), hl'_hd, hl'_lst, hr', hl'_dist]; omega
          refine ⟨l', BoundedLinked.backbite hb (le_of_eq hst_lev) hl'_lev, hr',
            by simp [l'], ?_⟩
          rw [hl'_hd, hl'_lst, hl'_dist]; decide
        · have hp_lt_δ : p < U.δ := by omega
          have hruns_split : U.runs (U.s : ZMod L) U.δ =
              U.runs (U.s : ZMod L) p ++ U.runs ((U.s + p : ℕ) : ZMod L) (U.δ - p) := by
            have := U.runs_append (U.s : ZMod L) p (U.δ - p)
            rw [show p + (U.δ - p) = U.δ by omega] at this
            simpa [Nat.cast_add] using this
          have hne_l : U.runs (U.s : ZMod L) p ≠ [] := U.runs_ne_nil _ (by omega)
          have hne_r : U.runs ((U.s + p : ℕ) : ZMod L) (U.δ - p) ≠ [] := U.runs_ne_nil _ (by omega)
          obtain ⟨xr, hxr⟩ : ∃ xr, U.runs ((U.s + p : ℕ) : ZMod L) (U.δ - p) =
              U.entry ((U.s + p : ℕ) : ZMod L) :: xr := by
            cases hq : U.runs ((U.s + p : ℕ) : ZMod L) (U.δ - p) with
            | nil => exact absurd hq hne_r
            | cons a t =>
              refine ⟨t, ?_⟩
              have hh := U.runs_head ((U.s + p : ℕ) : ZMod L) (by omega : 0 < U.δ - p)
              have hcons := hh
              simp only [hq, head_cons] at hcons
              rw [hcons]
          set A : List V := U.exit (p : ZMod L) :: P ++ (U.runs 1 (p - 1)).reverse ++
            [U.exit 0] ++ U.runs (U.s : ZMod L) p
          set B : List V := xr ++ [U.entry 0]
          have hst_eq : st = A ++ U.entry ((U.s + p : ℕ) : ZMod L) :: B := by
            simp only [st, hruns_split, hxr, A, B, append_assoc, cons_append]
          have hA_ne : A ≠ [] := by simp [A]
          have hA_len : 2 ≤ A.length := by simp [A]; omega
          have hsp_eq : (p : ZMod L) + (U.s : ZMod L) = ((U.s + p : ℕ) : ZMod L) := by
            push_cast; ring
          have hadj_psp : D.Adj (U.exit (p : ZMod L)) (U.entry ((U.s + p : ℕ) : ZMod L)) := by
            rw [← hsp_eq]; exact U.step_a_adj (p : ZMod L)
          have hA_last : A.getLast hA_ne = U.exit ((U.s + p - 1 : ℕ) : ZMod L) := by
            show (U.exit (p : ZMod L) :: P ++ (U.runs 1 (p - 1)).reverse ++
              [U.exit 0] ++ U.runs (U.s : ZMod L) p).getLast _ = _
            rw [getLast_append_of_ne_nil _ hne_l, U.runs_getLast _ (by omega)]
            congr 1; rw [← Nat.cast_add, show U.s + (p - 1) = U.s + p - 1 by omega]
          have hsp_succ : ((U.s + p - 1 : ℕ) : ZMod L) + 1 = ((U.s + p : ℕ) : ZMod L) := by
            rw [show ((U.s + p - 1 : ℕ) : ZMod L) + 1 = (((U.s + p - 1) + 1 : ℕ) : ZMod L) by push_cast; rfl]
            congr 1; omega
          set l' : List V := A.reverse ++ U.entry ((U.s + p : ℕ) : ZMod L) :: B
          have hb : BackbiteAt G st l' := by
            rw [hst_eq]; exact backbite_front hA_len (by simpa [A] using R.sub hadj_psp)
          have hr' : rungs D l' = L - 2 := by
            have := rungs_backbite_rail_rm_rung (D := D) (B := B)
              (x := U.entry ((U.s + p : ℕ) : ZMod L)) hA_ne
              (by simpa [A] using hadj_psp)
              (by rw [hA_last, ← hsp_succ]; exact (U.step_b_adj hd _).2)
            change rungs D l' + 1 = rungs D (A ++ U.entry ((U.s + p : ℕ) : ZMod L) :: B) at this
            rw [← hst_eq, hr_st] at this; omega
          have hl'_hd : l'.head (by simp [l']) = U.exit ((U.s + p - 1 : ℕ) : ZMod L) := by
            simp only [l']; rw [head_append_of_ne_nil (by simp [hA_ne]), head_reverse, hA_last]
          have hl'_lst : l'.getLast (by simp [l']) = U.entry 0 := by simp [l', B]
          have hl'_dist : lineDist d (R.line (U.exit ((U.s + p - 1 : ℕ) : ZMod L))) (R.line (U.entry 0)) ≤ 2 := by
            have hstep1 := U.step_b_adj hd ((U.s + p - 1 : ℕ) : ZMod L)
            rw [hsp_succ] at hstep1
            have ht := R.lineDist_step_le_of_adj hstep1.1.symm (U.entry 0)
            have heq_l : lineDist d (R.line (U.entry 0)) (R.line (U.entry ((U.s + p : ℕ) : ZMod L))) = 1 := by
              rw [lineDist_comm, ← hsp_eq, U.lineDist_entry_add_s_eq_exit, hdist_p]
            rw [heq_l] at ht; rwa [lineDist_comm]
          have hl'_lev : R.level l' ≤ L := by
            rw [R.level_eq_head_last (by simp [l']), hl'_hd, hl'_lst, hr']; omega
          refine ⟨l', BoundedLinked.backbite hb (le_of_eq hst_lev) hl'_lev, hr',
            by simp [l'], ?_⟩
          rw [hl'_hd, hl'_lst]; exact hl'_dist
  have hp_eq : l₀ = U.exit ((U.s - 1 : ℕ) : ZMod L) :: [U.entry ((U.s - 1 : ℕ) : ZMod L)] ++
      (U.runs 1 (U.s - 1 - 1)).reverse ++ [U.exit 0] ++ U.runs (U.s : ZMod L) U.δ ++ [U.entry 0] := by
    simp only [l₀]
    have hsplit : U.runs 1 (U.s - 1) =
        U.runs 1 (U.s - 1 - 1) ++ U.run ((U.s - 1 : ℕ) : ZMod L) := by
      have e : U.s - 1 = (U.s - 1 - 1) + 1 := by omega
      conv_lhs => rw [e, U.runs_append]
      have hc : (1 : ZMod L) + ((U.s - 1 - 1 : ℕ) : ZMod L) = ((U.s - 1 : ℕ) : ZMod L) := by
        rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (U.s - 1 - 1) = U.s - 1 by omega]
      simp [runs, hc]
    rw [hsplit, hrun2]
    simp [reverse_append, append_assoc]
  have hdist0 : lineDist d (R.line (U.exit ((U.s - 1 : ℕ) : ZMod L))) (R.line (U.entry 0)) = 1 := by
    have h1 := U.lineDist_step_b hd ((U.s - 1 : ℕ) : ZMod L)
    have hss : ((U.s - 1 : ℕ) : ZMod L) + 1 = (U.s : ZMod L) := by
      rw [show ((U.s - 1 : ℕ) : ZMod L) + 1 = (((U.s - 1) + 1 : ℕ) : ZMod L) by push_cast; rfl]
      congr 1; omega
    rw [hss] at h1
    have h2' := U.lineDist_entry_add_s_eq_exit 0 (U.exit ((U.s - 1 : ℕ) : ZMod L))
    rw [zero_add, lineDist_comm, h1] at h2'
    have h4' := R.lineDist_rail_eq (show D.Adj (U.exit 0) (U.entry 0) from by
      have := U.node_adj_rail 0 0; simpa [entry, exit, h2] using this.symm) (U.exit ((U.s - 1 : ℕ) : ZMod L))
    rw [lineDist_comm, ← h4', ← h2']
  have hr0 : rungs D l₀ = L - 1 := by
    have hne1 : (U.runs 1 (U.s - 1)).reverse ≠ [] := by
      rw [ne_eq, reverse_eq_nil_iff]; exact U.runs_ne_nil 1 (by omega)
    have hne2 : U.runs (U.s : ZMod L) U.δ ≠ [] := U.runs_ne_nil _ (by omega)
    have h1 : rungs D ((U.runs 1 (U.s - 1)).reverse) = U.s - 2 := by
      rw [rungs_reverse, U.runs_rungs hd 1 (by omega)]; omega
    have h2' : rungs D (U.runs (U.s : ZMod L) U.δ) = U.δ - 1 := U.runs_rungs hd _ (by omega)
    have hlast1 : ((U.runs 1 (U.s - 1)).reverse).getLast hne1 = U.entry 1 := by
      rw [getLast_reverse, U.runs_head 1 (by omega)]
    have hL1_succ : ((L - 1 : ℕ) : ZMod L) + 1 = 0 := by
      rw [show ((L - 1 : ℕ) : ZMod L) + 1 = ((L : ℕ) : ZMod L) by
        rw [show (L : ℕ) = (L - 1) + 1 by omega]; push_cast; rfl]
      simp
    simp only [l₀, append_assoc]
    rw [rungs_append_two _ _ hne1 (by simp), h1, hlast1,
      show ([U.exit 0] ++ (U.runs (U.s : ZMod L) U.δ ++ [U.entry 0])).head (by simp) = U.exit 0 by rfl,
      rungCost_of_not_adj (fun hr => (U.step_b_adj hd 0).2 (by simpa using hr.symm)),
      rungs_append_two _ _ (by simp) (by simp [hne2]),
      getLast_singleton, head_append_of_ne_nil hne2, U.runs_head _ (by omega),
      rungCost_of_adj (by simpa using U.step_a_adj 0),
      rungs_append_two _ _ hne2 (by simp), h2',
      U.runs_getLast _ (by omega), show (U.s : ZMod L) + ((U.δ - 1 : ℕ) : ZMod L) = ((L - 1 : ℕ) : ZMod L) by
        rw [← Nat.cast_add, show U.s + (U.δ - 1) = L - 1 by omega],
      head_singleton, rungCost_of_not_adj (by rw [← hL1_succ]; exact (U.step_b_adj hd _).2)]
    simp [rungs]; omega
  rw [hp_eq] at hr0 ⊢
  exact hstep (U.s - 1) (U.s - 1) [U.entry ((U.s - 1 : ℕ) : ZMod L)] (by omega) le_rfl le_rfl hdist0 hr0

/-! ### Part 5: Theorem 2(ii) — some run has length `g ≥ 3` -/

/-- Index of the `r`-th run in the `D`-orbit of run `0` (`idx 0 = 0`, `idx (r + 1) = idx r - (1 + δ)`). -/
def idx (r : ℕ) : ZMod L :=
  -(r : ZMod L) * ((1 + U.δ : ℕ) : ZMod L)

theorem idx_zero : U.idx 0 = 0 := by simp [idx]

theorem idx_succ (r : ℕ) : U.idx (r + 1) = U.idx r - ((1 + U.δ : ℕ) : ZMod L) := by
  simp only [idx]; push_cast; ring

theorem idx_succ_add (r : ℕ) : U.idx (r + 1) + ((1 + U.δ : ℕ) : ZMod L) = U.idx r := by
  rw [idx_succ]; ring

theorem idx_add_s (r : ℕ) : U.idx r + (U.s : ZMod L) = U.idx (r + 1) + 1 := by
  have hsδ : (U.s : ZMod L) + (U.δ : ZMod L) = 0 := by
    have := congrArg (fun n : ℕ => (n : ZMod L)) U.hs_add_δ
    push_cast at this; simpa using this
  rw [idx_succ]; push_cast; linear_combination hsδ

theorem idx_add_s_eq_sub_δ (r : ℕ) : U.idx r + (U.s : ZMod L) = U.idx r - (U.δ : ZMod L) := by
  have hsδ : (U.s : ZMod L) + (U.δ : ZMod L) = 0 := by
    have := congrArg (fun n : ℕ => (n : ZMod L)) U.hs_add_δ
    push_cast at this; simpa using this
  linear_combination hsδ

theorem len_idx (r : ℕ) : U.len (U.idx r) = U.len 0 := by
  induction r with
  | zero => simp [idx]
  | succ r ih =>
    have h := U.shift_len_eq (U.idx (r + 1))
    rw [U.idx_succ_add] at h
    exact h.symm.trans ih

/-- Note `m_r = exit (idx r)` (`m 0 = x`). -/
def m (r : ℕ) : V := U.exit (U.idx r)

/-- Note `n_r = entry (idx r + s)`. -/
def n (r : ℕ) : V := U.entry (U.idx r + U.s)

/-- Note `u_r`, `2 * r` steps left of `m_r` (valid when `2 * r + 1 ≤ U.len 0`). -/
def u (r : ℕ) : V := U.node (U.idx r) (U.len 0 - 1 - 2 * r)

/-- Note `e_r`, `2 * r + 1` steps left of `m_r` (valid when `2 * r + 2 ≤ U.len 0`). -/
def e (r : ℕ) : V := U.node (U.idx r) (U.len 0 - 1 - (2 * r + 1))

theorem u_zero : U.u 0 = U.m 0 := by
  simp [u, m, exit, idx]

theorem line_node_eq (r : ZMod L) (t₁ t₂ : ℕ) :
    (d : ℤ) ∣ R.line (U.node r t₁) - R.line (U.node r t₂) := by
  unfold node
  have h1 := R.line_eq_f (U.line r) (U.col r + t₁)
  have h2 := R.line_eq_f (U.line r) (U.col r + t₂)
  have := dvd_sub h1 h2
  convert this using 1; ring

theorem lineDist_node_congr (r : ZMod L) (t₁ t₂ : ℕ) (w : V) :
    lineDist d (R.line (U.node r t₁)) (R.line w) = lineDist d (R.line (U.node r t₂)) (R.line w) :=
  lineDist_congr (U.line_node_eq r t₁ t₂) (by rw [sub_self]; exact dvd_zero (d : ℤ))

/-- Any node in `idx (r + 1)` and any node in `idx r` lie on adjacent lines (`lineDist = 1`). -/
theorem lineDist_idx_succ (hd : 2 ≤ d) (r : ℕ) (t₁ t₂ : ℕ) :
    lineDist d (R.line (U.node (U.idx (r + 1)) t₁)) (R.line (U.node (U.idx r) t₂)) = 1 := by
  have hsh := U.shift_exit (U.idx (r + 1))
  rw [show L - U.s = U.δ from rfl, U.idx_succ_add r] at hsh
  have hdvd := R.cyc hsh
  have h1 := R.line_eq_f (U.line (U.idx (r + 1))) (U.col (U.idx (r + 1)) + t₁)
  have h2 := R.line_eq_f (U.line (U.idx r)) (U.col (U.idx r) + t₂)
  have hc2 : (d : ℤ) ∣ R.line (U.node (U.idx r) t₂) - (U.line (U.idx (r + 1)) + 1) := by
    have := dvd_add h2 hdvd
    unfold node; convert this using 1; ring
  have hd_eq : lineDist d (R.line (U.node (U.idx (r + 1)) t₁)) (R.line (U.node (U.idx r) t₂)) =
      lineDist d (U.line (U.idx (r + 1))) (U.line (U.idx (r + 1)) + 1) :=
    lineDist_congr h1 hc2
  rw [hd_eq]
  have hnr : ¬D.Adj (f (U.line (U.idx (r + 1))) 0) (f (U.line (U.idx (r + 1)) + 1) 0) := by
    intro hr; rw [R.rail] at hr
    rcases hr with hr | hr <;> (
      have hd' := R.cyc hr
      rw [show U.line (U.idx (r + 1)) + 1 - U.line (U.idx (r + 1)) = 1 by ring] at hd'
      have hle := Int.le_of_dvd (by omega : (0 : ℤ) < 1) hd'
      omega)
  have := R.lineDist_adj_rung hd (R.rung hd (U.line (U.idx (r + 1))) 0) hnr
  rwa [lineDist_congr (R.line_eq_f _ 0) (R.line_eq_f _ 0)] at this

/-- Any node in `r + s` and any node in `r` lie on the same line (`lineDist = 0`). -/
theorem lineDist_add_s_eq_zero (r : ZMod L) (t₁ t₂ : ℕ) :
    lineDist d (R.line (U.node (r + U.s) t₁)) (R.line (U.node r t₂)) = 0 := by
  have hdvd := R.cyc (U.step_a r)
  have h1 := R.line_eq_f (U.line (r + U.s)) (U.col (r + U.s) + t₁)
  have h2 := R.line_eq_f (U.line r) (U.col r + t₂)
  have hc : (d : ℤ) ∣ R.line (U.node (r + U.s) t₁) - U.line r := by
    have := dvd_sub h1 hdvd; unfold node; convert this using 1; ring
  have h2' : (d : ℤ) ∣ R.line (U.node r t₂) - U.line r := h2
  rw [lineDist_congr hc h2', lineDist_self]

theorem line_u_m (r : ℕ) : (d : ℤ) ∣ R.line (U.m r) - R.line (U.u r) := by
  unfold m u exit; exact U.line_node_eq _ _ _

theorem line_e_m (r : ℕ) : (d : ℤ) ∣ R.line (U.m r) - R.line (U.e r) := by
  unfold m e exit; exact U.line_node_eq _ _ _

theorem step_a_mn (r : ℕ) : D.Adj (U.m r) (U.n r) := U.step_a_adj (U.idx r)

theorem step_b_mn (hd : 2 ≤ d) (r : ℕ) : G.Adj (U.m (r + 1)) (U.n r) ∧ ¬D.Adj (U.m (r + 1)) (U.n r) := by
  have := U.step_b_adj hd (U.idx (r + 1))
  rw [← U.idx_add_s] at this
  exact this

theorem step_a_ue (r : ℕ) (h : 2 * r + 2 ≤ U.len 0) : D.Adj (U.u r) (U.e r) := by
  unfold u e
  have := U.node_adj_rail_symm (U.idx r) (U.len 0 - 1 - (2 * r + 1))
  rwa [show U.len 0 - 1 - (2 * r + 1) + 1 = U.len 0 - 1 - 2 * r by omega] at this

theorem step_b_ue (hd : 2 ≤ d) (r : ℕ) (h : 2 * r + 3 ≤ U.len 0) :
    G.Adj (U.u (r + 1)) (U.e r) ∧ ¬D.Adj (U.u (r + 1)) (U.e r) := by
  have hsh := U.shift_exit (U.idx (r + 1))
  have hlen_eq : U.len (U.idx (r + 1)) = U.len 0 := U.len_idx (r + 1)
  have hidx_eq : U.idx (r + 1) + ((1 + (L - U.s) : ℕ) : ZMod L) = U.idx r := U.idx_succ_add r
  rw [hidx_eq, hlen_eq] at hsh
  have hcol : f (U.line (U.idx (r + 1)) + 1) (U.col (U.idx (r + 1)) + (U.len 0 - 1 - (2 * r + 2) : ℕ)) =
      f (U.line (U.idx r)) (U.col (U.idx r) + (U.len 0 - 1 - (2 * r + 1) : ℕ)) := by
    have hshift_col : ∀ (i₁ i₂ s₁ s₂ : ℤ) (k : ℤ),
        f i₁ s₁ = f i₂ s₂ → f i₁ (s₁ - k) = f i₂ (s₂ - k) := by
      intro i₁ i₂ s₁ s₂ k heq
      obtain ⟨q, hq⟩ := R.cyc heq
      have hi : i₁ = i₂ + q * d := by linear_combination hq
      rw [hi, R.wrap_mul, R.eq] at heq ⊢
      convert heq using 1; ring
    have heq' := hshift_col _ _ _ _ ((2 * r + 1 : ℕ) : ℤ) hsh
    have c1 : (U.col (U.idx (r + 1)) + ((U.len 0 : ℤ) - 1) - 1) - ((2 * r + 1 : ℕ) : ℤ) =
        U.col (U.idx (r + 1)) + ((U.len 0 - 1 - (2 * r + 2) : ℕ) : ℤ) := by
      have : ((U.len 0 - 1 - (2 * r + 2) : ℕ) : ℤ) = (U.len 0 : ℤ) - 1 - ((2 * r + 2 : ℕ) : ℤ) := by
        omega
      rw [this]; push_cast; ring
    have c2 : (U.col (U.idx r) + ((U.len 0 : ℤ) - 1)) - ((2 * r + 1 : ℕ) : ℤ) =
        U.col (U.idx r) + ((U.len 0 - 1 - (2 * r + 1) : ℕ) : ℤ) := by
      have : ((U.len 0 - 1 - (2 * r + 1) : ℕ) : ℤ) = (U.len 0 : ℤ) - 1 - ((2 * r + 1 : ℕ) : ℤ) := by
        omega
      rw [this]; ring
    rw [c1, c2] at heq'
    exact heq'.symm
  unfold u e node
  have hg : G.Adj (f (U.line (U.idx (r + 1))) (U.col (U.idx (r + 1)) + ↑(U.len 0 - 1 - 2 * (r + 1))))
      (f (U.line (U.idx r)) (U.col (U.idx r) + ↑(U.len 0 - 1 - (2 * r + 1)))) := by
    rw [show U.len 0 - 1 - 2 * (r + 1) = U.len 0 - 1 - (2 * r + 2) by omega, ← hcol]
    exact R.rung hd _ _
  have hnr : ¬D.Adj (f (U.line (U.idx (r + 1))) (U.col (U.idx (r + 1)) + ↑(U.len 0 - 1 - 2 * (r + 1))))
      (f (U.line (U.idx r)) (U.col (U.idx r) + ↑(U.len 0 - 1 - (2 * r + 1)))) := by
    intro hr
    rw [show U.len 0 - 1 - 2 * (r + 1) = U.len 0 - 1 - (2 * r + 2) by omega, ← hcol, R.rail] at hr
    rcases hr with hr | hr <;> (
      have hdvd := R.cyc hr
      rw [show U.line (U.idx (r + 1)) + 1 - U.line (U.idx (r + 1)) = 1 by ring] at hdvd
      have h1 := Int.le_of_dvd (by omega : (0 : ℤ) < 1) hdvd
      omega)
  exact ⟨hg, hnr⟩

/-- Forward block `[u_r ... m_r]` of length `2 * r + 1` inside run `idx r`. -/
def headBlock (r : ℕ) : List V :=
  U.slice (U.idx r) (U.len 0 - 1 - 2 * r) (U.len 0 - 1)

/-- Forward block `[n_r ... e_r]`: `δ` runs starting at `idx r + s`, then the front slice of run
`idx r` up to `e_r`. -/
def tailBlock (r : ℕ) : List V :=
  U.runs (U.idx r + U.s) U.δ ++ U.slice (U.idx r) 0 (U.len 0 - 1 - (2 * r + 1))

theorem headBlock_ne_nil (r : ℕ) : U.headBlock r ≠ [] :=
  U.slice_ne_nil _ (by omega)

theorem headBlock_head (r : ℕ) : (U.headBlock r).head (U.headBlock_ne_nil r) = U.u r :=
  U.slice_head _ (by omega)

theorem headBlock_getLast (r : ℕ) : (U.headBlock r).getLast (U.headBlock_ne_nil r) = U.m r := by
  unfold headBlock m exit
  rw [U.slice_getLast _ (by omega), U.len_idx]

theorem headBlock_rungs (r : ℕ) : rungs D (U.headBlock r) = 0 :=
  U.slice_rungs_zero _ _ _

theorem tailBlock_ne_nil (r : ℕ) : U.tailBlock r ≠ [] :=
  append_ne_nil_of_left_ne_nil (U.runs_ne_nil _ U.hδ_pos) _

theorem tailBlock_head (r : ℕ) : (U.tailBlock r).head (U.tailBlock_ne_nil r) = U.n r := by
  have hne := U.runs_ne_nil (U.idx r + U.s) U.hδ_pos
  calc (U.tailBlock r).head (U.tailBlock_ne_nil r)
      = (U.runs (U.idx r + U.s) U.δ ++ U.slice (U.idx r) 0 (U.len 0 - 1 - (2 * r + 1))).head
          (append_ne_nil_of_left_ne_nil hne _) := rfl
    _ = (U.runs (U.idx r + U.s) U.δ).head hne := head_append_of_ne_nil hne
    _ = U.n r := U.runs_head _ U.hδ_pos

theorem tailBlock_getLast (r : ℕ) (_ : 2 * r + 2 ≤ U.len 0) :
    (U.tailBlock r).getLast (U.tailBlock_ne_nil r) = U.e r := by
  have hne := U.slice_ne_nil (U.idx r) (a := 0) (b := U.len 0 - 1 - (2 * r + 1)) (by omega)
  calc (U.tailBlock r).getLast (U.tailBlock_ne_nil r)
      = (U.runs (U.idx r + U.s) U.δ ++ U.slice (U.idx r) 0 (U.len 0 - 1 - (2 * r + 1))).getLast
          (append_ne_nil_of_right_ne_nil _ hne) := rfl
    _ = (U.slice (U.idx r) 0 (U.len 0 - 1 - (2 * r + 1))).getLast hne :=
        getLast_append_of_ne_nil _ hne
    _ = U.e r := U.slice_getLast _ (by omega)

theorem tailBlock_rungs (hd : 2 ≤ d) (r : ℕ) (_ : 2 * r + 2 ≤ U.len 0) :
    rungs D (U.tailBlock r) = U.δ := by
  unfold tailBlock
  have hne1 : U.runs (U.idx r + U.s) U.δ ≠ [] := U.runs_ne_nil _ U.hδ_pos
  have hne2 : U.slice (U.idx r) 0 (U.len 0 - 1 - (2 * r + 1)) ≠ [] := U.slice_ne_nil _ (by omega)
  rw [rungs_append_two _ _ hne1 hne2, U.runs_rungs hd _ U.hδ_pos, U.slice_rungs_zero,
    U.runs_getLast _ U.hδ_pos, U.slice_head _ (by omega)]
  have hlast_succ : U.idx r + U.s + ((U.δ - 1 : ℕ) : ZMod L) + 1 = U.idx r := by
    have hsδ : (U.s : ZMod L) + (U.δ : ZMod L) = 0 := by
      have := congrArg (fun n : ℕ => (n : ZMod L)) U.hs_add_δ; push_cast at this; simpa using this
    have hδ1 : ((U.δ - 1 : ℕ) : ZMod L) + 1 = (U.δ : ZMod L) := by
      rw [show ((U.δ - 1 : ℕ) : ZMod L) + 1 = (((U.δ - 1) + 1 : ℕ) : ZMod L) by push_cast; rfl]
      congr 1; have := U.hδ_pos; omega
    linear_combination hδ1 + hsδ
  set prev := U.idx r + U.s + ((U.δ - 1 : ℕ) : ZMod L)
  have hnr : ¬D.Adj (U.exit prev) (U.node (U.idx r) 0) := by
    change ¬D.Adj (U.exit prev) (U.entry (U.idx r))
    rw [← hlast_succ]; exact (U.step_b_adj hd prev).2
  rw [rungCost_of_not_adj hnr]
  have := U.hδ_pos; omega

/-- Every `tailBlock r` contains the rung `exit (idx (r + 1) + δ) → entry (idx (r + 1) + δ + 1)`. -/
theorem tailBlock_has_q_rung (r : ℕ) :
    ∃ P Q, U.tailBlock r = P ++ [U.exit (U.idx (r + 1) + U.δ), U.entry (U.idx (r + 1) + U.δ + 1)] ++ Q := by
  unfold tailBlock
  have h1 : U.idx (r + 1) + (U.δ : ZMod L) = U.idx r + U.s + ((U.δ - 1 : ℕ) : ZMod L) := by
    have hsδ : (U.s : ZMod L) + (U.δ : ZMod L) = 0 := by
      have := congrArg (fun n : ℕ => (n : ZMod L)) U.hs_add_δ; push_cast at this; simpa using this
    have hδ1 : ((U.δ - 1 : ℕ) : ZMod L) + 1 = (U.δ : ZMod L) := by
      rw [show ((U.δ - 1 : ℕ) : ZMod L) + 1 = (((U.δ - 1) + 1 : ℕ) : ZMod L) by push_cast; rfl]
      congr 1; have := U.hδ_pos; omega
    rw [U.idx_succ]; push_cast; linear_combination -hδ1 - hsδ
  have h2 : U.idx (r + 1) + (U.δ : ZMod L) + 1 = U.idx r := by
    rw [U.idx_succ]; push_cast; ring
  have hne1 : U.runs (U.idx r + U.s) U.δ ≠ [] := U.runs_ne_nil _ U.hδ_pos
  have hne2 : U.slice (U.idx r) 0 (U.len 0 - 1 - (2 * r + 1)) ≠ [] :=
    U.slice_ne_nil _ (Nat.zero_le _)
  have hne1_eq : ∃ P, U.runs (U.idx r + U.s) U.δ = P ++ [U.exit (U.idx (r + 1) + U.δ)] := by
    refine ⟨(U.runs (U.idx r + U.s) U.δ).dropLast, ?_⟩
    have := dropLast_append_getLast hne1
    rw [U.runs_getLast _ U.hδ_pos, ← h1] at this
    exact this.symm
  have hne2_eq : ∃ Q, U.slice (U.idx r) 0 (U.len 0 - 1 - (2 * r + 1)) =
      U.entry (U.idx (r + 1) + U.δ + 1) :: Q := by
    cases hq : U.slice (U.idx r) 0 (U.len 0 - 1 - (2 * r + 1)) with
    | nil => exact absurd hq hne2
    | cons a t =>
      refine ⟨t, ?_⟩
      have hh : (U.slice (U.idx r) 0 (U.len 0 - 1 - (2 * r + 1))).head hne2 = U.node (U.idx r) 0 :=
        U.slice_head _ (by omega)
      simp only [hq, head_cons] at hh
      rw [hh]; unfold entry; rw [h2]
  obtain ⟨P, hP⟩ := hne1_eq
  obtain ⟨Q, hQ⟩ := hne2_eq
  exact ⟨P, Q, by simp [hP, hQ, append_assoc]⟩

/-- Concatenation of pairs `headBlock a ++ tailBlock a ++ ... ++ headBlock (a + k - 1) ++ tailBlock (a + k - 1)`. -/
def pairs (a : ℕ) : ℕ → List V
  | 0 => []
  | k + 1 => U.headBlock a ++ U.tailBlock a ++ pairs (a + 1) k

theorem pairs_ne_nil (a : ℕ) {k : ℕ} (hk : 0 < k) : U.pairs a k ≠ [] := by
  cases k with
  | zero => omega
  | succ k => simp [pairs, U.headBlock_ne_nil]

theorem pairs_head (a : ℕ) {k : ℕ} (hk : 0 < k) :
    (U.pairs a k).head (U.pairs_ne_nil a hk) = U.u a := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [pairs]
    rw [head_append_of_ne_nil (append_ne_nil_of_left_ne_nil (U.headBlock_ne_nil a) _),
      head_append_of_ne_nil (U.headBlock_ne_nil a), U.headBlock_head]

theorem pairs_getLast (a : ℕ) {k : ℕ} (hk : 0 < k) (hg : 2 * (a + k - 1) + 2 ≤ U.len 0) :
    (U.pairs a k).getLast (U.pairs_ne_nil a hk) = U.e (a + k - 1) := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hne := U.tailBlock_ne_nil a
      calc (U.pairs a 1).getLast (U.pairs_ne_nil a hk)
          = (U.headBlock a ++ U.tailBlock a).getLast (append_ne_nil_of_right_ne_nil _ hne) := by
              simp [pairs]
        _ = (U.tailBlock a).getLast hne := getLast_append_of_ne_nil _ hne
        _ = U.e a := U.tailBlock_getLast a (by omega)
    | succ k =>
      have hne : U.pairs (a + 1) (k + 1) ≠ [] := U.pairs_ne_nil _ (by omega)
      calc (U.pairs a (k + 1 + 1)).getLast (U.pairs_ne_nil a hk)
          = ((U.headBlock a ++ U.tailBlock a) ++ U.pairs (a + 1) (k + 1)).getLast
              (append_ne_nil_of_right_ne_nil _ hne) := rfl
        _ = (U.pairs (a + 1) (k + 1)).getLast hne := getLast_append_of_ne_nil _ hne
        _ = U.e (a + 1 + (k + 1) - 1) := ih (a + 1) (by omega) (by omega)
        _ = U.e (a + (k + 1 + 1) - 1) := by congr 1; omega

theorem pairs_append (a k₁ k₂ : ℕ) :
    U.pairs a (k₁ + k₂) = U.pairs a k₁ ++ U.pairs (a + k₁) k₂ := by
  induction k₁ generalizing a with
  | zero => simp [pairs]
  | succ k₁ ih =>
    rw [show k₁ + 1 + k₂ = (k₁ + k₂) + 1 by omega, pairs, ih (a + 1), pairs,
      show a + 1 + k₁ = a + (k₁ + 1) by omega]
    simp only [append_assoc]

theorem pairs_rungs (hd : 2 ≤ d) (a : ℕ) {k : ℕ} (hk : 0 < k) (hg : 2 * (a + k - 1) + 2 ≤ U.len 0) :
    rungs D (U.pairs a k) = k * (U.δ + 1) - 1 := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [pairs, append_nil]
      rw [rungs_append_two _ _ (U.headBlock_ne_nil a) (U.tailBlock_ne_nil a),
        U.headBlock_rungs, U.tailBlock_rungs hd a (by omega),
        U.headBlock_getLast, U.tailBlock_head, rungCost_of_adj (U.step_a_mn a)]
      have := U.hδ_pos; omega
    | succ k =>
      have hne_l : U.headBlock a ++ U.tailBlock a ≠ [] :=
        append_ne_nil_of_left_ne_nil (U.headBlock_ne_nil a) _
      have hne_r : U.pairs (a + 1) (k + 1) ≠ [] := U.pairs_ne_nil _ (by omega)
      have hl : rungs D (U.headBlock a ++ U.tailBlock a) = U.δ := by
        rw [rungs_append_two _ _ (U.headBlock_ne_nil a) (U.tailBlock_ne_nil a),
          U.headBlock_rungs, U.tailBlock_rungs hd a (by omega),
          U.headBlock_getLast, U.tailBlock_head, rungCost_of_adj (U.step_a_mn a)]
        omega
      have hlast_l : (U.headBlock a ++ U.tailBlock a).getLast hne_l = U.e a := by
        rw [getLast_append_of_ne_nil _ (U.tailBlock_ne_nil a), U.tailBlock_getLast a (by omega)]
      have hhead_r : (U.pairs (a + 1) (k + 1)).head hne_r = U.u (a + 1) :=
        U.pairs_head (a + 1) (by omega)
      calc rungs D (U.pairs a (k + 1 + 1))
          = rungs D ((U.headBlock a ++ U.tailBlock a) ++ U.pairs (a + 1) (k + 1)) := rfl
        _ = rungs D (U.headBlock a ++ U.tailBlock a) +
              rungCost D ((U.headBlock a ++ U.tailBlock a).getLast hne_l)
                ((U.pairs (a + 1) (k + 1)).head hne_r) +
              rungs D (U.pairs (a + 1) (k + 1)) := rungs_append_two _ _ hne_l hne_r
        _ = U.δ + 1 + ((k + 1) * (U.δ + 1) - 1) := by
            rw [hl, hlast_l, hhead_r,
              rungCost_of_not_adj (fun h => (U.step_b_ue hd a (by omega)).2 h.symm),
              ih (a + 1) (by omega) (by omega)]
        _ = (k + 1 + 1) * (U.δ + 1) - 1 := by
            have hδ := U.hδ_pos
            have : (k + 1) * (U.δ + 1) ≥ 1 := Nat.mul_pos (by omega) (by omega)
            calc U.δ + 1 + ((k + 1) * (U.δ + 1) - 1)
                = (k + 1) * (U.δ + 1) + (U.δ + 1) - 1 := by omega
              _ = (k + 1 + 1) * (U.δ + 1) - 1 := by congr 1; ring

/-! ### Part 5b: Modular decomposition of Theorem 2(ii) -/

private theorem idx_nat (r : ℕ) (hr : r * (U.δ + 1) ≤ U.s - 1) :
    U.idx (r + 1) = ((U.s - 1 - r * (U.δ + 1) : ℕ) : ZMod L) := by
  have hs := U.hs_ge
  have hsδz : (U.s : ZMod L) + (U.δ : ZMod L) = 0 := by
    have := congrArg (fun n : ℕ => (n : ZMod L)) U.hs_add_δ; push_cast at this; simpa using this
  have hc : ((U.s - 1 - r * (U.δ + 1) : ℕ) : ZMod L) + (r : ZMod L) * ((1 + U.δ : ℕ) : ZMod L) =
      ((U.s - 1 : ℕ) : ZMod L) := by
    have he : U.s - 1 - r * (U.δ + 1) + r * (1 + U.δ) = U.s - 1 := by
      rw [show 1 + U.δ = U.δ + 1 by omega]; omega
    rw [← Nat.cast_mul, ← Nat.cast_add, he]
  have h1 : ((U.s - 1 : ℕ) : ZMod L) + ((1 + U.δ : ℕ) : ZMod L) = 0 := by
    have hss : ((U.s - 1 : ℕ) : ZMod L) + 1 = (U.s : ZMod L) := by
      rw [show ((U.s - 1 : ℕ) : ZMod L) + 1 = (((U.s - 1) + 1 : ℕ) : ZMod L) by push_cast; rfl]
      congr 1; omega
    have h2 : ((1 + U.δ : ℕ) : ZMod L) = 1 + (U.δ : ZMod L) := by push_cast; rfl
    rw [h2]; linear_combination hss + hsδz
  unfold idx
  have hcast : ((r + 1 : ℕ) : ZMod L) = (r : ZMod L) + 1 := by push_cast; rfl
  rw [hcast]; linear_combination -h1 - hc

private theorem idx_add_s_pred_δ (r : ℕ) :
    U.idx r + (U.s : ZMod L) + ((U.δ - 1 : ℕ) : ZMod L) = U.idx (r + 1) + (U.δ : ZMod L) := by
  have hsδz : (U.s : ZMod L) + (U.δ : ZMod L) = 0 := by
    have := congrArg (fun n : ℕ => (n : ZMod L)) U.hs_add_δ; push_cast at this; simpa using this
  have hδ1 : ((U.δ - 1 : ℕ) : ZMod L) + 1 = (U.δ : ZMod L) := by
    rw [show ((U.δ - 1 : ℕ) : ZMod L) + 1 = (((U.δ - 1) + 1 : ℕ) : ZMod L) by push_cast; rfl]
    congr 1; have := U.hδ_pos; omega
  rw [U.idx_succ]; push_cast; linear_combination hsδz + hδ1

private theorem idx_succ_δ_succ (r : ℕ) :
    U.idx (r + 1) + (U.δ : ZMod L) + 1 = U.idx r := by
  rw [U.idx_succ]; push_cast; ring

private theorem idx_mod_eq {J : ℕ} (hJL : J * (U.δ + 1) = L) {a b : ℕ} (hab : a % J = b % J) :
    U.idx a = U.idx b := by
  have hmod : ∀ x, U.idx x = U.idx (x % J) := by
    intro x
    have hx : x = x / J * J + x % J := by linarith [Nat.div_add_mod x J]
    rw [hx]; unfold idx
    have h0 : ((x / J * J * (1 + U.δ) : ℕ) : ZMod L) = 0 := by
      rw [show x / J * J * (1 + U.δ) = x / J * (J * (U.δ + 1)) by ring, hJL]; simp
    have h1 : (((x / J * J + x % J : ℕ) : ZMod L)) * ((1 + U.δ : ℕ) : ZMod L) =
        ((x % J : ℕ) : ZMod L) * ((1 + U.δ : ℕ) : ZMod L) := by
      have : (((x / J * J + x % J : ℕ) : ZMod L)) * ((1 + U.δ : ℕ) : ZMod L) -
          ((x % J : ℕ) : ZMod L) * ((1 + U.δ : ℕ) : ZMod L) =
          ((x / J * J * (1 + U.δ) : ℕ) : ZMod L) := by push_cast; ring
      linear_combination this + h0
    have h2 : -(((x / J * J + x % J : ℕ) : ZMod L)) * ((1 + U.δ : ℕ) : ZMod L) =
        -((x % J : ℕ) : ZMod L) * ((1 + U.δ : ℕ) : ZMod L) := by linear_combination -h1
    have hmod_eq : (x / J * J + x % J) % J = x % J := by rw [Nat.mul_add_mod_self_right, Nat.mod_mod]
    rw [hmod_eq]; exact h2
  rw [hmod a, hmod b, hab]

private theorem lineDist_m_e (hd : 2 ≤ d) (r : ℕ) :
    lineDist d (R.line (U.m (r + 1))) (R.line (U.e r)) = 1 :=
  U.lineDist_idx_succ hd r _ _

private theorem lineDist_u_e_of_idx_eq (hd : 2 ≤ d) {a i : ℕ} (h : U.idx a = U.idx (i + 1)) :
    lineDist d (R.line (U.u a)) (R.line (U.e i)) = 1 := by
  unfold u e; rw [h]; exact U.lineDist_idx_succ hd i _ _

/-- **Move 1 (`1 ≤ sj ≤ δ`)**: `n (j + 1)` lies in `U.tailBlock 0`. -/
private theorem move1 (hd : 2 ≤ d) (hg3 : 3 ≤ U.len 0) (j sj : ℕ)
    (hsj1 : 1 ≤ sj) (hsjδ : sj ≤ U.δ) (hsj_eq : sj = U.s - 1 - j * (U.δ + 1))
    (hg_j : 2 * j + 2 ≤ U.len 0)
    (hr_st : rungs D ((U.runs 1 sj).reverse ++ U.pairs 0 (j + 1)) = L - 1) :
    ∃ l', BoundedLinked G R.level L ((U.runs 1 sj).reverse ++ U.pairs 0 (j + 1)) l' ∧
      rungs D l' = L - 2 ∧
      (∃ hne : l' ≠ [], lineDist d (R.line (l'.head hne)) (R.line (l'.getLast hne)) ≤ 2) := by
  have hs := U.hs_ge
  have hslt := U.hs_lt
  have hδ := U.hδ_pos
  have hsδ := U.hs_add_δ
  set st := (U.runs 1 sj).reverse ++ U.pairs 0 (j + 1)
  have hidx_j : U.idx (j + 1) = (sj : ZMod L) := by
    rw [hsj_eq]; exact U.idx_nat j (by by_contra hgt; omega)
  have hnj_idx : U.idx (j + 1) + (U.s : ZMod L) = ((U.s + sj : ℕ) : ZMod L) := by
    rw [hidx_j]; push_cast; ring
  have hst_ne : st ≠ [] := append_ne_nil_of_right_ne_nil _ (U.pairs_ne_nil 0 (by omega))
  have hst_hd : st.head hst_ne = U.m (j + 1) := by
    have hne_pre : (U.runs 1 sj).reverse ≠ [] := by
      rw [ne_eq, reverse_eq_nil_iff]; exact U.runs_ne_nil 1 (by omega)
    rw [head_append_of_ne_nil hne_pre, head_reverse, U.runs_getLast 1 (by omega)]
    unfold m; congr 1; rw [hidx_j, ← Nat.cast_one, ← Nat.cast_add, show 1 + (sj - 1) = sj by omega]
  have hst_lst : st.getLast hst_ne = U.e j := by
    rw [getLast_append_of_ne_nil _ (U.pairs_ne_nil 0 (by omega)), U.pairs_getLast 0 (by omega) (by omega)]
    congr 1; omega
  have hst_lev : R.level st = L := by
    rw [R.level_eq_head_last hst_ne, hst_hd, hst_lst, hr_st, U.lineDist_m_e hd j]; omega
  have hp0_eq : U.pairs 0 (j + 1) = U.headBlock 0 ++ U.tailBlock 0 ++ U.pairs 1 j := by
    have := U.pairs_append 0 1 j
    rw [show 1 + j = j + 1 by omega] at this
    rw [this]; simp [pairs]
  have htail0 : U.tailBlock 0 = U.runs (U.s : ZMod L) U.δ ++ U.slice 0 0 (U.len 0 - 2) := by
    unfold tailBlock; simp only [idx_zero, zero_add]
    rw [show U.len 0 - 1 - (2 * 0 + 1) = U.len 0 - 2 by omega]
  by_cases hlast_δ : sj = U.δ
  · have h0_eq : U.idx (j + 1) + (U.s : ZMod L) = 0 := by
      rw [hnj_idx, hlast_δ, hsδ]; simp
    have hslice_ne : U.slice 0 0 (U.len 0 - 2) ≠ [] := U.slice_ne_nil 0 (Nat.zero_le _)
    have hslice_cons : U.slice 0 0 (U.len 0 - 2) = U.n (j + 1) :: (U.slice 0 0 (U.len 0 - 2)).tail := by
      have hhd : (U.slice 0 0 (U.len 0 - 2)).head hslice_ne = U.n (j + 1) := by
        rw [U.slice_head 0 (Nat.zero_le _)]; unfold n entry; rw [h0_eq]
      rw [← hhd]; exact (cons_head_tail hslice_ne).symm
    set A : List V := (U.runs 1 sj).reverse ++ U.headBlock 0 ++ U.runs (U.s : ZMod L) U.δ
    set B : List V := (U.slice 0 0 (U.len 0 - 2)).tail ++ U.pairs 1 j
    have hst_eq : st = A ++ U.n (j + 1) :: B := by
      calc st = (U.runs 1 sj).reverse ++ (U.headBlock 0 ++ (U.runs (U.s : ZMod L) U.δ ++
              U.slice 0 0 (U.len 0 - 2)) ++ U.pairs 1 j) := by simp only [st, hp0_eq, htail0]
        _ = A ++ U.slice 0 0 (U.len 0 - 2) ++ U.pairs 1 j := by simp only [A, append_assoc]
        _ = A ++ U.n (j + 1) :: B := by rw [hslice_cons]; simp only [B, append_assoc, cons_append]
    have hA_ne : A ≠ [] := append_ne_nil_of_right_ne_nil _ (U.runs_ne_nil _ hδ)
    have hA_len : 2 ≤ A.length := by
      have h1 : 1 ≤ (U.headBlock 0).length := length_pos_of_ne_nil (U.headBlock_ne_nil 0)
      have h2 : 1 ≤ (U.runs (U.s : ZMod L) U.δ).length := length_pos_of_ne_nil (U.runs_ne_nil _ hδ)
      simp only [A, length_append]; omega
    have hA_hd : A.head hA_ne = U.m (j + 1) := by
      rw [← hst_hd]; simp only [hst_eq, head_append_of_ne_nil hA_ne]
    have hA_last : A.getLast hA_ne = U.exit ((L - 1 : ℕ) : ZMod L) := by
      show ((U.runs 1 sj).reverse ++ U.headBlock 0 ++ U.runs (U.s : ZMod L) U.δ).getLast _ = _
      rw [getLast_append_of_ne_nil _ (U.runs_ne_nil _ hδ), U.runs_getLast _ hδ]
      congr 1; rw [← Nat.cast_add, show U.s + (U.δ - 1) = L - 1 by omega]
    have hL1_succ : ((L - 1 : ℕ) : ZMod L) + 1 = 0 := by
      rw [show ((L - 1 : ℕ) : ZMod L) + 1 = ((L : ℕ) : ZMod L) by
        rw [show (L : ℕ) = (L - 1) + 1 by omega]; push_cast; rfl]
      simp
    set l' : List V := A.reverse ++ U.n (j + 1) :: B
    have hb : BackbiteAt G st l' := by
      rw [hst_eq]; exact backbite_front hA_len (by rw [← head_eq_getElem hA_ne, hA_hd]; exact R.sub (U.step_a_mn (j + 1)))
    have hr' : rungs D l' = L - 2 := by
      have hnr : ¬D.Adj (A.getLast hA_ne) (U.n (j + 1)) := by
        rw [hA_last]; unfold n; rw [h0_eq, ← hL1_succ]; exact (U.step_b_adj hd _).2
      have := rungs_backbite_rail_rm_rung (D := D) (B := B) (x := U.n (j + 1)) hA_ne
        (by rw [hA_hd]; exact U.step_a_mn (j + 1)) hnr
      change rungs D l' + 1 = rungs D (A ++ U.n (j + 1) :: B) at this
      rw [← hst_eq, hr_st] at this; omega
    have hl'_ne : l' ≠ [] := by simp [l']
    have hl'_hd : l'.head hl'_ne = U.exit ((L - 1 : ℕ) : ZMod L) := by
      rw [head_append_of_ne_nil (by rw [ne_eq, reverse_eq_nil_iff]; exact hA_ne), head_reverse, hA_last]
    have hl'_lst : l'.getLast hl'_ne = U.e j := by
      have h1 : l'.getLast hl'_ne = (A ++ U.n (j + 1) :: B).getLast (append_ne_nil_of_right_ne_nil _ (cons_ne_nil _ _)) :=
        (getLast_append_of_ne_nil _ (cons_ne_nil _ B)).trans
          (getLast_append_of_ne_nil _ (cons_ne_nil _ B)).symm
      exact h1.trans ((by simp only [hst_eq] : _ = st.getLast hst_ne).trans hst_lst)
    have hl'_dist : lineDist d (R.line (U.exit ((L - 1 : ℕ) : ZMod L))) (R.line (U.e j)) ≤ 2 := by
      have hstep := U.step_b_adj hd ((L - 1 : ℕ) : ZMod L)
      rw [hL1_succ] at hstep
      have ht := R.lineDist_step_le_of_adj hstep.1.symm (U.e j)
      have hm_eq : lineDist d (R.line (U.e j)) (R.line (U.entry 0)) = 1 := by
        have h1 := R.lineDist_rail_eq (U.step_a_mn (j + 1)) (U.e j)
        unfold n at h1; rw [h0_eq] at h1
        rw [lineDist_comm, ← h1, U.lineDist_m_e hd j]
      rw [hm_eq] at ht; rwa [lineDist_comm]
    have hl'_lev : R.level l' ≤ L := by
      rw [R.level_eq_head_last hl'_ne, hl'_hd, hl'_lst, hr']; omega
    exact ⟨l', BoundedLinked.backbite hb (le_of_eq hst_lev) hl'_lev, hr', hl'_ne, by rwa [hl'_hd, hl'_lst]⟩
  · have hsplit_δ : U.runs (U.s : ZMod L) U.δ =
        U.runs (U.s : ZMod L) sj ++ U.runs ((U.s + sj : ℕ) : ZMod L) (U.δ - sj) := by
      have := U.runs_append (U.s : ZMod L) sj (U.δ - sj)
      rw [show sj + (U.δ - sj) = U.δ by omega] at this
      simpa [Nat.cast_add] using this
    have hne_l : U.runs (U.s : ZMod L) sj ≠ [] := U.runs_ne_nil _ (by omega)
    have hne_r : U.runs ((U.s + sj : ℕ) : ZMod L) (U.δ - sj) ≠ [] := U.runs_ne_nil _ (by omega)
    have hright_cons : U.runs ((U.s + sj : ℕ) : ZMod L) (U.δ - sj) =
        U.n (j + 1) :: (U.runs ((U.s + sj : ℕ) : ZMod L) (U.δ - sj)).tail := by
      have hhd : (U.runs ((U.s + sj : ℕ) : ZMod L) (U.δ - sj)).head hne_r = U.n (j + 1) := by
        rw [U.runs_head _ (by omega)]; unfold n; rw [hnj_idx]
      rw [← hhd]; exact (cons_head_tail hne_r).symm
    set A : List V := (U.runs 1 sj).reverse ++ U.headBlock 0 ++ U.runs (U.s : ZMod L) sj
    set B : List V := (U.runs ((U.s + sj : ℕ) : ZMod L) (U.δ - sj)).tail ++
      U.slice 0 0 (U.len 0 - 2) ++ U.pairs 1 j
    have hst_eq : st = A ++ U.n (j + 1) :: B := by
      calc st = (U.runs 1 sj).reverse ++ (U.headBlock 0 ++
              ((U.runs (U.s : ZMod L) sj ++ U.runs ((U.s + sj : ℕ) : ZMod L) (U.δ - sj)) ++
                U.slice 0 0 (U.len 0 - 2)) ++ U.pairs 1 j) := by simp only [st, hp0_eq, htail0, hsplit_δ]
        _ = A ++ U.runs ((U.s + sj : ℕ) : ZMod L) (U.δ - sj) ++
              (U.slice 0 0 (U.len 0 - 2) ++ U.pairs 1 j) := by simp only [A, append_assoc]
        _ = A ++ U.n (j + 1) :: B := by rw [hright_cons]; simp only [B, append_assoc, cons_append]
    have hA_ne : A ≠ [] := append_ne_nil_of_right_ne_nil _ hne_l
    have hA_len : 2 ≤ A.length := by
      have h1 : 1 ≤ (U.headBlock 0).length := length_pos_of_ne_nil (U.headBlock_ne_nil 0)
      have h2 : 1 ≤ (U.runs (U.s : ZMod L) sj).length := length_pos_of_ne_nil hne_l
      simp only [A, length_append]; omega
    have hA_hd : A.head hA_ne = U.m (j + 1) := by
      rw [← hst_hd]; simp only [hst_eq, head_append_of_ne_nil hA_ne]
    have hA_last : A.getLast hA_ne = U.exit ((U.s + sj - 1 : ℕ) : ZMod L) := by
      show ((U.runs 1 sj).reverse ++ U.headBlock 0 ++ U.runs (U.s : ZMod L) sj).getLast _ = _
      rw [getLast_append_of_ne_nil _ hne_l, U.runs_getLast _ (by omega)]
      congr 1; rw [← Nat.cast_add, show U.s + (sj - 1) = U.s + sj - 1 by omega]
    have hsucc : ((U.s + sj - 1 : ℕ) : ZMod L) + 1 = ((U.s + sj : ℕ) : ZMod L) := by
      rw [show ((U.s + sj - 1 : ℕ) : ZMod L) + 1 = (((U.s + sj - 1) + 1 : ℕ) : ZMod L) by push_cast; rfl]
      congr 1; omega
    set l' : List V := A.reverse ++ U.n (j + 1) :: B
    have hb : BackbiteAt G st l' := by
      rw [hst_eq]; exact backbite_front hA_len (by rw [← head_eq_getElem hA_ne, hA_hd]; exact R.sub (U.step_a_mn (j + 1)))
    have hr' : rungs D l' = L - 2 := by
      have hnr : ¬D.Adj (A.getLast hA_ne) (U.n (j + 1)) := by
        rw [hA_last]; unfold n; rw [hnj_idx, ← hsucc]; exact (U.step_b_adj hd _).2
      have := rungs_backbite_rail_rm_rung (D := D) (B := B) (x := U.n (j + 1)) hA_ne
        (by rw [hA_hd]; exact U.step_a_mn (j + 1)) hnr
      change rungs D l' + 1 = rungs D (A ++ U.n (j + 1) :: B) at this
      rw [← hst_eq, hr_st] at this; omega
    have hl'_ne : l' ≠ [] := by simp [l']
    have hl'_hd : l'.head hl'_ne = U.exit ((U.s + sj - 1 : ℕ) : ZMod L) := by
      rw [head_append_of_ne_nil (by rw [ne_eq, reverse_eq_nil_iff]; exact hA_ne), head_reverse, hA_last]
    have hl'_lst : l'.getLast hl'_ne = U.e j := by
      have h1 : l'.getLast hl'_ne = (A ++ U.n (j + 1) :: B).getLast (append_ne_nil_of_right_ne_nil _ (cons_ne_nil _ _)) :=
        (getLast_append_of_ne_nil _ (cons_ne_nil _ B)).trans
          (getLast_append_of_ne_nil _ (cons_ne_nil _ B)).symm
      exact h1.trans ((by simp only [hst_eq] : _ = st.getLast hst_ne).trans hst_lst)
    have hl'_dist : lineDist d (R.line (U.exit ((U.s + sj - 1 : ℕ) : ZMod L))) (R.line (U.e j)) ≤ 2 := by
      have hstep := U.step_b_adj hd ((U.s + sj - 1 : ℕ) : ZMod L)
      rw [hsucc] at hstep
      have ht := R.lineDist_step_le_of_adj hstep.1.symm (U.e j)
      have hm_eq : lineDist d (R.line (U.e j)) (R.line (U.entry ((U.s + sj : ℕ) : ZMod L))) = 1 := by
        have h1 := R.lineDist_rail_eq (U.step_a_mn (j + 1)) (U.e j)
        unfold n at h1; rw [hnj_idx] at h1
        rw [lineDist_comm, ← h1, U.lineDist_m_e hd j]
      rw [hm_eq] at ht; rwa [lineDist_comm]
    have hl'_lev : R.level l' ≤ L := by
      rw [R.level_eq_head_last hl'_ne, hl'_hd, hl'_lst, hr']; omega
    exact ⟨l', BoundedLinked.backbite hb (le_of_eq hst_lev) hl'_lev, hr', hl'_ne, by rwa [hl'_hd, hl'_lst]⟩

/-- Unified **Move 2 & Move 4** (`U.len 0 = 2 * i + 2`): back `e i` adds rail to
`q = exit (idx i + δ)`, cutting the rung after `q`. -/
private theorem move24 (hd : 2 ≤ d) (i : ℕ) (st : List V) (hst_ne : st ≠ [])
    (hge : U.len 0 = 2 * i + 2) (hr_st : rungs D st = L - 1)
    (hst_lst : st.getLast hst_ne = U.e i)
    (hdist_st : lineDist d (R.line (st.head hst_ne)) (R.line (U.e i)) = 1)
    (hsplit_ex : ∃ P Q, st = P ++ [U.exit (U.idx i + U.δ), U.entry (U.idx i + U.δ + 1)] ++ Q ∧
      U.exit (U.idx i + U.δ) ≠ st.head hst_ne) :
    ∃ l', BoundedLinked G R.level L st l' ∧
      rungs D l' = L - 2 ∧
      (∃ hne : l' ≠ [], lineDist d (R.line (l'.head hne)) (R.line (l'.getLast hne)) ≤ 2) := by
  have hs := U.hs_ge
  have hslt := U.hs_lt
  have hδ := U.hδ_pos
  have hsδ := U.hs_add_δ
  obtain ⟨P, Q, hsplit, hq_ne⟩ := hsplit_ex
  have he_eq : U.e i = U.entry (U.idx i) := by unfold e entry node; congr 1; omega
  have hq_adj : D.Adj (U.e i) (U.exit (U.idx i + U.δ)) := by
    have h := (U.step_a_adj (U.idx i + U.δ)).symm
    have hsum : U.idx i + U.δ + U.s = U.idx i := by
      have hsδz : (U.s : ZMod L) + (U.δ : ZMod L) = 0 := by
        have := congrArg (fun n : ℕ => (n : ZMod L)) hsδ; push_cast at this; simpa using this
      linear_combination hsδz
    rw [hsum] at h; rwa [he_eq]
  have hrung := U.step_b_adj hd (U.idx i + U.δ)
  set B : List V := U.entry (U.idx i + U.δ + 1) :: Q
  have hst_eq : st = P ++ U.exit (U.idx i + U.δ) :: B := by simp [hsplit, B, append_assoc]
  have hB_ne : B ≠ [] := cons_ne_nil _ Q
  have hB_len : 2 ≤ B.length := by
    by_contra hlt
    have hQ0 : Q = [] := by
      simp only [B, length_cons] at hlt
      exact eq_nil_of_length_eq_zero (Nat.lt_one_iff.mp (by omega))
    subst hQ0
    have hlst : st.getLast hst_ne = U.entry (U.idx i + U.δ + 1) := by simp [hst_eq, B]
    rw [hst_lst, he_eq] at hlst
    have hnd := U.nodup_idx (U.idx i) (U.idx i + U.δ + 1) 0 0
      (by have := U.len_ge (U.idx i); omega) (by have := U.len_ge (U.idx i + U.δ + 1); omega)
      (by simpa [entry, node] using hlst)
    have h0 : ((U.δ + 1 : ℕ) : ZMod L) = 0 := by
      have h1 : (U.idx i : ZMod L) + (U.δ : ZMod L) + 1 = U.idx i := hnd.1.symm
      have h2 : ((U.δ + 1 : ℕ) : ZMod L) = (U.δ : ZMod L) + 1 := by push_cast; rfl
      rw [h2]; linear_combination h1
    have hdvd : L ∣ U.δ + 1 := (ZMod.natCast_eq_zero_iff (U.δ + 1) L).mp h0
    have hle : L ≤ U.δ + 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hB_last : B[B.length - 1]'(by omega) = U.e i := by
    have heq_st : P ++ [U.exit (U.idx i + U.δ)] ++ B = st := by simp [hst_eq, append_assoc]
    calc B[B.length - 1]'(by omega) = B.getLast hB_ne := (getLast_eq_getElem hB_ne).symm
      _ = (P ++ [U.exit (U.idx i + U.δ)] ++ B).getLast (append_ne_nil_of_right_ne_nil _ hB_ne) :=
          (getLast_append_of_ne_nil _ hB_ne).symm
      _ = st.getLast hst_ne := by simp only [heq_st]
      _ = U.e i := hst_lst
  set l' : List V := B ++ U.exit (U.idx i + U.δ) :: P.reverse
  have hb : BackbiteAt G st.reverse l' := by
    rw [hst_eq]; exact backbite_back_rev hB_len (by rw [hB_last]; exact R.sub hq_adj)
  have hst_lev : R.level st = L := by
    rw [R.level_eq_head_last hst_ne, hst_lst, hr_st, hdist_st]; omega
  have hr' : rungs D l' = L - 2 := by
    have hrev : st.reverse = B.reverse ++ U.exit (U.idx i + U.δ) :: P.reverse := by
      simp [hst_eq, reverse_append, append_assoc]
    have hBrev_ne : B.reverse ≠ [] := by rw [ne_eq, reverse_eq_nil_iff]; exact hB_ne
    have hBrev_hd : B.reverse.head hBrev_ne = U.e i := by
      rw [head_reverse, getLast_eq_getElem, hB_last]
    have hBrev_lst : B.reverse.getLast hBrev_ne = U.entry (U.idx i + U.δ + 1) := by
      rw [getLast_reverse]; rfl
    have := rungs_backbite_rail_rm_rung (D := D) (B := P.reverse) (x := U.exit (U.idx i + U.δ))
      hBrev_ne (by rw [hBrev_hd]; exact hq_adj)
      (by rw [hBrev_lst]; exact fun h => hrung.2 h.symm)
    have hl'_eq : (B.reverse).reverse ++ U.exit (U.idx i + U.δ) :: P.reverse = l' := by simp [l']
    rw [hl'_eq, ← hrev, rungs_reverse, hr_st] at this; omega
  have hl'_ne : l' ≠ [] := append_ne_nil_of_left_ne_nil hB_ne _
  have hl'_hd : l'.head hl'_ne = U.entry (U.idx i + U.δ + 1) := by
    rw [head_append_of_ne_nil hB_ne]; rfl
  have hl'_lst : l'.getLast hl'_ne = st.head hst_ne := by
    cases P with
    | nil =>
      have hhd : st.head hst_ne = U.exit (U.idx i + U.δ) := by simp [hst_eq]
      exact absurd hhd.symm hq_ne
    | cons a P' => simp [l', reverse_cons, hst_eq]
  have hl'_dist : lineDist d (R.line (U.entry (U.idx i + U.δ + 1))) (R.line (st.head hst_ne)) ≤ 2 := by
    have ht := R.lineDist_step_le_of_adj hrung.1 (st.head hst_ne)
    have hq_d : lineDist d (R.line (st.head hst_ne)) (R.line (U.exit (U.idx i + U.δ))) = 1 := by
      rw [lineDist_comm, R.lineDist_rail_eq hq_adj.symm, lineDist_comm, hdist_st]
    rw [lineDist_comm, hq_d] at ht
    exact ht
  have hl'_lev : R.level l' ≤ L := by
    rw [R.level_eq_head_last hl'_ne, hl'_hd, hl'_lst, hr']; omega
  exact ⟨l', bounded_backbite_rev R.level_reverse hb (le_of_eq hst_lev) hl'_lev, hr',
    hl'_ne, by rwa [hl'_hd, hl'_lst]⟩

/-- **Move 4 wrapper** for Phase 2 (`S_i` with `g = 2 * i + 2`). -/
private theorem move4 (hd : 2 ≤ d) {J : ℕ} (hJ2 : 2 ≤ J) (hJL : J * (U.δ + 1) = L)
    (i : ℕ) (hi_ge : J - 1 ≤ i) (hge : U.len 0 = 2 * i + 2)
    (hr_st : rungs D (U.pairs (i + 1 - J) J) = L - 1) :
    ∃ l', BoundedLinked G R.level L (U.pairs (i + 1 - J) J) l' ∧
      rungs D l' = L - 2 ∧
      (∃ hne : l' ≠ [], lineDist d (R.line (l'.head hne)) (R.line (l'.getLast hne)) ≤ 2) := by
  have hδ := U.hδ_pos
  set st := U.pairs (i + 1 - J) J
  have hst_ne : st ≠ [] := U.pairs_ne_nil _ (by omega)
  have hst_hd : st.head hst_ne = U.u (i + 1 - J) := U.pairs_head _ (by omega)
  have hst_lst : st.getLast hst_ne = U.e i := by
    have := U.pairs_getLast (i + 1 - J) (k := J) (by omega) (by omega)
    rw [show i + 1 - J + J - 1 = i by omega] at this
    exact this
  have ha_idx : U.idx (i + 1 - J) = U.idx (i + 1) :=
    U.idx_mod_eq hJL (by
      have heq : i + 1 = (i + 1 - J) + J := by omega
      calc (i + 1 - J) % J = ((i + 1 - J) + J) % J := (Nat.add_mod_right _ _).symm
        _ = (i + 1) % J := by rw [← heq])
  have hdist_st : lineDist d (R.line (st.head hst_ne)) (R.line (U.e i)) = 1 := by
    rw [hst_hd]; exact U.lineDist_u_e_of_idx_eq hd ha_idx
  have hsplit_i1 : st = U.pairs (i + 1 - J) (J - 2) ++ U.headBlock (i - 1) ++
      U.tailBlock (i - 1) ++ U.headBlock i ++ U.tailBlock i := by
    have hJ_eq : J = (J - 2) + (1 + 1) := by omega
    calc st = U.pairs (i + 1 - J) ((J - 2) + (1 + 1)) := by change U.pairs _ J = _; rw [← hJ_eq]
      _ = U.pairs (i + 1 - J) (J - 2) ++ U.pairs (i + 1 - J + (J - 2)) (1 + 1) := U.pairs_append _ _ _
      _ = U.pairs (i + 1 - J) (J - 2) ++ U.pairs (i - 1) 1 ++ U.pairs i 1 := by
          rw [show i + 1 - J + (J - 2) = i - 1 by omega, U.pairs_append,
            show i - 1 + 1 = i by omega, append_assoc]
      _ = _ := by simp [pairs, append_assoc]
  obtain ⟨Pt, Qt, hPt⟩ := U.tailBlock_has_q_rung (i - 1)
  rw [show i - 1 + 1 = i by omega] at hPt
  have hq_ne_hd : U.exit (U.idx i + U.δ) ≠ st.head hst_ne := by
    rw [hst_hd]; intro heq
    have hnd := U.nodup_idx (U.idx i + U.δ) (U.idx (i + 1 - J)) (U.len (U.idx i + U.δ) - 1)
      (U.len 0 - 1 - 2 * (i + 1 - J))
      (by have := U.len_ge (U.idx i + U.δ); omega)
      (by rw [U.len_idx]; omega)
      (by simpa [exit, u, node] using heq)
    have hbad : U.idx i + (U.δ : ZMod L) = U.idx (i + 1) := hnd.1.trans ha_idx
    have h0 : ((2 * U.δ + 1 : ℕ) : ZMod L) = 0 := by
      rw [U.idx_succ] at hbad; push_cast at hbad ⊢; linear_combination hbad
    have hdvd_L : L ∣ 2 * U.δ + 1 := (ZMod.natCast_eq_zero_iff (2 * U.δ + 1) L).mp h0
    have hdvd_δ1 : (U.δ + 1) ∣ 2 * U.δ + 1 := dvd_trans ⟨J, by linarith⟩ hdvd_L
    have hdvd_1 : (U.δ + 1) ∣ 1 := by
      have : 2 * (U.δ + 1) = 2 * U.δ + 1 + 1 := by omega
      exact (Nat.dvd_add_right hdvd_δ1).mp (by rw [← this]; exact dvd_mul_left _ _)
    have := Nat.le_of_dvd (by omega) hdvd_1
    omega
  refine U.move24 hd i st hst_ne hge hr_st hst_lst hdist_st
    ⟨U.pairs (i + 1 - J) (J - 2) ++ U.headBlock (i - 1) ++ Pt,
     Qt ++ U.headBlock i ++ U.tailBlock i, ?_, hq_ne_hd⟩
  simp only [hsplit_i1, hPt, append_assoc]

/-- **Move 5 (Hop + Flip + Zip)**: one step of Phase 2 when `g ≥ 2 * i + 3`.
Either finishes with `L - 2` rungs (`g = 2 * i + 3`) or reaches `U.pairs (i + 2 - J) J` (`g ≥ 2 * i + 4`). -/
private theorem phase2_step (hd : 2 ≤ d) {J : ℕ} (hJ2 : 2 ≤ J) (hJL : J * (U.δ + 1) = L)
    (i : ℕ) (hi_ge : J - 1 ≤ i) (hg_ge : 2 * i + 3 ≤ U.len 0)
    (hr_st : rungs D (U.pairs (i + 1 - J) J) = L - 1) :
    (U.len 0 = 2 * i + 3 →
      ∃ l', BoundedLinked G R.level L (U.pairs (i + 1 - J) J) l' ∧
        rungs D l' = L - 2 ∧
        (∃ hne : l' ≠ [], lineDist d (R.line (l'.head hne)) (R.line (l'.getLast hne)) ≤ 2)) ∧
    (2 * i + 4 ≤ U.len 0 →
      BoundedLinked G R.level L (U.pairs (i + 1 - J) J) (U.pairs (i + 2 - J) J) ∧
        rungs D (U.pairs (i + 2 - J) J) = L - 1) := by
  have hs := U.hs_ge
  have hslt := U.hs_lt
  have hδ := U.hδ_pos
  have hsδ := U.hs_add_δ
  set g := U.len 0
  set a := i + 1 - J
  set st := U.pairs a J
  have hst_ne : st ≠ [] := U.pairs_ne_nil _ (by omega)
  have hst_hd : st.head hst_ne = U.u a := U.pairs_head _ (by omega)
  have hst_lst : st.getLast hst_ne = U.e i := by
    have := U.pairs_getLast a (k := J) (by omega) (by omega)
    rwa [show a + J - 1 = i by omega] at this
  have ha_idx : U.idx a = U.idx (i + 1) :=
    U.idx_mod_eq hJL (by rw [show i + 1 = a + J by omega, Nat.add_mod_right])
  have hdist_st : lineDist d (R.line (U.u a)) (R.line (U.e i)) = 1 :=
    U.lineDist_u_e_of_idx_eq hd ha_idx
  have hst_lev : R.level st = L := by
    rw [R.level_eq_head_last hst_ne, hst_hd, hst_lst, hr_st, hdist_st]; omega
  -- **Move 5a (Hop)**: front `u a` adds rail `u a — e a`, removes rail `f — e a`.
  have hslice_a : U.slice (U.idx a) 0 (g - 1 - (2 * a + 1)) =
      U.slice (U.idx a) 0 (g - 1 - (2 * a + 2)) ++ [U.e a] := by
    have h1 := U.slice_split (U.idx a) (a := 0) (c := g - 1 - (2 * a + 2))
      (b := g - 1 - (2 * a + 1)) (Nat.zero_le _) (by omega)
    have hlast : U.slice (U.idx a) (g - 1 - (2 * a + 1)) (g - 1 - (2 * a + 1)) = [U.e a] := by
      unfold slice e; simp [g]
    rw [show g - 1 - (2 * a + 2) + 1 = g - 1 - (2 * a + 1) by omega, hlast] at h1
    exact h1
  set f_node : V := U.node (U.idx a) (g - 1 - (2 * a + 2))
  set S_all : List V := U.slice (U.idx a) 0 (g - 1 - (2 * a + 2))
  set A₁ : List V := U.headBlock a ++ U.runs (U.idx a + U.s) U.δ ++ S_all
  set st1 : List V := A₁.reverse ++ U.e a :: U.pairs (a + 1) (J - 1)
  have hst_eq1 : st = A₁ ++ U.e a :: U.pairs (a + 1) (J - 1) := by
    have hmid : st = U.headBlock a ++ U.tailBlock a ++ U.pairs (a + 1) (J - 1) := by
      change U.pairs a J = _
      conv_lhs => rw [show J = 1 + (J - 1) by omega, U.pairs_append]
      simp [pairs, append_assoc]
    rw [hmid]; unfold tailBlock; change _ = _
    rw [show U.len 0 = g from rfl, hslice_a]
    simp only [A₁, S_all, append_assoc, cons_append, nil_append]
  have hS_all_ne : S_all ≠ [] := U.slice_ne_nil _ (Nat.zero_le _)
  have hS_all_last : S_all.getLast hS_all_ne = f_node := U.slice_getLast _ (Nat.zero_le _)
  have hA1_ne : A₁ ≠ [] := append_ne_nil_of_right_ne_nil _ hS_all_ne
  have hA1_len : 2 ≤ A₁.length := by
    have h1 : 1 ≤ (U.headBlock a).length := length_pos_of_ne_nil (U.headBlock_ne_nil a)
    have h2 : 1 ≤ S_all.length := length_pos_of_ne_nil hS_all_ne
    simp only [A₁, length_append]; omega
  have hA1_hd : A₁.head hA1_ne = U.u a := by
    rw [← hst_hd]; simp only [hst_eq1, head_append_of_ne_nil hA1_ne]
  have hA1_last : A₁.getLast hA1_ne = f_node := by
    simp only [A₁]; rw [getLast_append_of_ne_nil _ hS_all_ne, hS_all_last]
  have hrail_fe : D.Adj f_node (U.e a) := by
    unfold f_node e
    have := U.node_adj_rail (U.idx a) (g - 1 - (2 * a + 2))
    rwa [show g - 1 - (2 * a + 2) + 1 = g - 1 - (2 * a + 1) by omega] at this
  have hb1 : BackbiteAt G st st1 := by
    rw [hst_eq1]; exact backbite_front hA1_len (by rw [← head_eq_getElem hA1_ne, hA1_hd]; exact R.sub (U.step_a_ue a (by omega)))
  have hr1 : rungs D st1 = L - 1 := by
    have := rungs_backbite_rail_rm_rail (D := D) (B := U.pairs (a + 1) (J - 1)) (x := U.e a) hA1_ne
      (by rw [hA1_hd]; exact U.step_a_ue a (by omega)) (by rw [hA1_last]; exact hrail_fe)
    change rungs D st1 = rungs D (A₁ ++ U.e a :: U.pairs (a + 1) (J - 1)) at this
    rw [← hst_eq1, hr_st] at this; exact this
  have hst1_ne : st1 ≠ [] := by simp [st1]
  have hst1_hd : st1.head hst1_ne = f_node := by
    rw [head_append_of_ne_nil (by rw [ne_eq, reverse_eq_nil_iff]; exact hA1_ne), head_reverse, hA1_last]
  have hst1_lst : st1.getLast hst1_ne = U.e i := by
    have h1 : st1.getLast hst1_ne = (A₁ ++ U.e a :: U.pairs (a + 1) (J - 1)).getLast
        (append_ne_nil_of_right_ne_nil _ (cons_ne_nil _ _)) :=
      (getLast_append_of_ne_nil _ (cons_ne_nil _ _)).trans
        (getLast_append_of_ne_nil _ (cons_ne_nil _ _)).symm
    exact h1.trans ((by simp only [hst_eq1] : _ = st.getLast hst_ne).trans hst_lst)
  have hst1_lev : R.level st1 = L := by
    rw [R.level_eq_head_last hst1_ne, hst1_hd, hst1_lst, hr1]
    have heq_f : lineDist d (R.line f_node) (R.line (U.e i)) = lineDist d (R.line (U.u a)) (R.line (U.e i)) :=
      U.lineDist_node_congr (U.idx a) _ _ _
    rw [heq_f, hdist_st]; omega
  have hLB1 : BoundedLinked G R.level L st st1 :=
    BoundedLinked.backbite hb1 (le_of_eq hst_lev) (le_of_eq hst1_lev)
  -- Split `S_all = S_l ++ U.u (i + 1) :: S_r`.
  set S_r : List V := U.slice (U.idx a) (g - 1 - (2 * i + 2) + 1) (g - 1 - (2 * a + 2))
  have hS_r_ne : S_r ≠ [] := U.slice_ne_nil _ (by omega)
  have hS_r_last : S_r.getLast hS_r_ne = f_node := U.slice_getLast _ (by omega)
  set S_l : List V := if g = 2 * i + 3 then [] else U.slice (U.idx a) 0 (g - 1 - (2 * i + 3))
  have hu_i1_eq : U.u (i + 1) = U.node (U.idx a) (g - 1 - (2 * i + 2)) := by
    unfold u; rw [ha_idx]; congr 1
  have hS_all_sp : S_all = S_l ++ U.u (i + 1) :: S_r := by
    by_cases hbase : g = 2 * i + 3
    · have h0 : g - 1 - (2 * i + 2) = 0 := by omega
      have h1 := U.slice_split (U.idx a) (a := 0) (c := 0) (b := g - 1 - (2 * a + 2)) (le_refl 0) (by omega)
      have hfirst : U.slice (U.idx a) 0 0 = [U.u (i + 1)] := by
        rw [hu_i1_eq, h0]; unfold slice; simp
      rw [hfirst] at h1
      simpa [S_all, S_l, S_r, hbase, h0] using h1
    · have h1 := U.slice_split (U.idx a) (a := 0) (c := g - 1 - (2 * i + 3))
        (b := g - 1 - (2 * a + 2)) (Nat.zero_le _) (by omega)
      have h2 := U.slice_split (U.idx a) (a := g - 1 - (2 * i + 2))
        (c := g - 1 - (2 * i + 2)) (b := g - 1 - (2 * a + 2)) (le_refl _) (by omega)
      have hmid : U.slice (U.idx a) (g - 1 - (2 * i + 2)) (g - 1 - (2 * i + 2)) = [U.u (i + 1)] := by
        rw [hu_i1_eq]; unfold slice; simp
      rw [hmid] at h2
      rw [show g - 1 - (2 * i + 3) + 1 = g - 1 - (2 * i + 2) by omega, h2] at h1
      simpa [S_all, S_l, S_r, hbase, append_assoc] using h1
  -- **Move 5b (Flip)**: back `e i` adds rung `e i — u (i + 1)`.
  set R₂ : List V := S_l.reverse ++ (U.runs (U.idx a + U.s) U.δ).reverse ++
    (U.headBlock a).reverse ++ U.e a :: U.pairs (a + 1) (J - 1)
  have hst1_eq : st1 = S_r.reverse ++ U.u (i + 1) :: R₂ := by
    calc st1 = (U.headBlock a ++ U.runs (U.idx a + U.s) U.δ ++ (S_l ++ U.u (i + 1) :: S_r)).reverse ++
            U.e a :: U.pairs (a + 1) (J - 1) := by simp only [st1, A₁, hS_all_sp]
      _ = S_r.reverse ++ U.u (i + 1) :: R₂ := by simp [R₂, reverse_append, reverse_cons, append_assoc]
  have hR₂_ne : R₂ ≠ [] := by simp [R₂]
  have hR₂_lst : R₂.getLast hR₂_ne = U.e i := by
    have hne_p : U.pairs (a + 1) (J - 1) ≠ [] := U.pairs_ne_nil _ (by omega)
    have h1 : R₂.getLast hR₂_ne = (U.e a :: U.pairs (a + 1) (J - 1)).getLast (cons_ne_nil _ _) := by
      show ((S_l.reverse ++ (U.runs (U.idx a + U.s) U.δ).reverse ++ (U.headBlock a).reverse) ++
        (U.e a :: U.pairs (a + 1) (J - 1))).getLast _ = _
      exact getLast_append_of_ne_nil _ (cons_ne_nil _ _)
    rw [h1, getLast_cons hne_p, U.pairs_getLast (a + 1) (k := J - 1) (by omega) (by omega)]
    congr 1; omega
  have hR₂_len : 2 ≤ R₂.length := by
    have h1 : 1 ≤ (U.runs (U.idx a + U.s) U.δ).length := length_pos_of_ne_nil (U.runs_ne_nil _ hδ)
    have h2 : 1 ≤ (U.headBlock a).length := length_pos_of_ne_nil (U.headBlock_ne_nil a)
    simp only [R₂, length_append, length_reverse, length_cons]; omega
  set st2 : List V := R₂ ++ U.u (i + 1) :: S_r
  have hst1_rev : st1.reverse = R₂.reverse ++ U.u (i + 1) :: S_r := by
    simp [hst1_eq, reverse_append, append_assoc]
  have hR₂rev_ne : R₂.reverse ≠ [] := by rw [ne_eq, reverse_eq_nil_iff]; exact hR₂_ne
  have hb2 : BackbiteAt G st1.reverse st2 := by
    rw [hst1_rev]
    have hhd : R₂.reverse.head hR₂rev_ne = U.e i := by rw [head_reverse, hR₂_lst]
    have hstep : BackbiteAt G (R₂.reverse ++ U.u (i + 1) :: S_r)
        (R₂.reverse.reverse ++ U.u (i + 1) :: S_r) :=
      backbite_front (by rw [length_reverse]; exact hR₂_len)
        (by rw [← head_eq_getElem hR₂rev_ne, hhd]; exact (U.step_b_ue hd i hg_ge).1.symm)
    simpa only [reverse_reverse, st2] using hstep
  have hst2_ne : st2 ≠ [] := append_ne_nil_of_left_ne_nil hR₂_ne _
  have hst2_lst : st2.getLast hst2_ne = f_node := by
    simp only [st2]
    rw [getLast_append_of_ne_nil _ (cons_ne_nil _ _), getLast_cons hS_r_ne, hS_r_last]
  -- **Move 5c (Zip)**: front `f_node` adds rail `f_node — e a`, removes rung `u (a + 1) — e a`.
  set A₃ : List V := S_r.reverse ++ U.u (i + 1) :: (U.pairs (a + 1) (J - 1)).reverse
  set B₃ : List V := U.headBlock a ++ U.runs (U.idx a + U.s) U.δ ++ S_l
  set st3 : List V := A₃.reverse ++ U.e a :: B₃
  have hst2_rev : st2.reverse = A₃ ++ U.e a :: B₃ := by
    simp [st2, R₂, A₃, B₃, reverse_append, reverse_cons, append_assoc]
  have hA₃_ne : A₃ ≠ [] := by simp [A₃]
  have hA₃_len : 2 ≤ A₃.length := by
    have h1 : 1 ≤ S_r.length := length_pos_of_ne_nil hS_r_ne
    simp only [A₃, length_append, length_reverse, length_cons]; omega
  have hA₃_hd : A₃.head hA₃_ne = f_node := by
    rw [head_append_of_ne_nil (by rw [ne_eq, reverse_eq_nil_iff]; exact hS_r_ne), head_reverse, hS_r_last]
  have hA₃_last : A₃.getLast hA₃_ne = U.u (a + 1) := by
    have hne_p : (U.pairs (a + 1) (J - 1)).reverse ≠ [] := by
      rw [ne_eq, reverse_eq_nil_iff]; exact U.pairs_ne_nil _ (by omega)
    simp only [A₃]
    rw [getLast_append_of_ne_nil _ (cons_ne_nil _ _), getLast_cons hne_p, getLast_reverse,
      U.pairs_head (a + 1) (by omega)]
  have hb3 : BackbiteAt G st2.reverse st3 := by
    rw [hst2_rev]
    exact backbite_front hA₃_len (by rw [← head_eq_getElem hA₃_ne, hA₃_hd]; exact R.sub hrail_fe)
  have hhead_i1 : U.u (i + 1) :: S_r ++ U.e a :: U.headBlock a = U.headBlock (i + 1) := by
    have h1 : U.u (i + 1) :: S_r = U.slice (U.idx a) (g - 1 - (2 * i + 2)) (g - 1 - (2 * a + 2)) := by
      have hs' := U.slice_split (U.idx a) (a := g - 1 - (2 * i + 2))
        (c := g - 1 - (2 * i + 2)) (b := g - 1 - (2 * a + 2)) (le_refl _) (by omega)
      have hmid : U.slice (U.idx a) (g - 1 - (2 * i + 2)) (g - 1 - (2 * i + 2)) = [U.u (i + 1)] := by
        rw [hu_i1_eq]; unfold slice; simp
      rw [hmid] at hs'; exact hs'.symm
    have h2 : U.slice (U.idx a) (g - 1 - (2 * i + 2)) (g - 1 - (2 * a + 2)) ++ [U.e a] =
        U.slice (U.idx a) (g - 1 - (2 * i + 2)) (g - 1 - (2 * a + 1)) := by
      have hs' := U.slice_split (U.idx a) (a := g - 1 - (2 * i + 2))
        (c := g - 1 - (2 * a + 2)) (b := g - 1 - (2 * a + 1)) (by omega) (by omega)
      have hlast : U.slice (U.idx a) (g - 1 - (2 * a + 1)) (g - 1 - (2 * a + 1)) = [U.e a] := by
        unfold slice e; simp [g]
      rw [show g - 1 - (2 * a + 2) + 1 = g - 1 - (2 * a + 1) by omega, hlast] at hs'
      exact hs'.symm
    have h3 : U.slice (U.idx a) (g - 1 - (2 * i + 2)) (g - 1 - (2 * a + 1)) ++ U.headBlock a =
        U.headBlock (i + 1) := by
      have hs' := U.slice_split (U.idx a) (a := g - 1 - (2 * i + 2))
        (c := g - 1 - (2 * a + 1)) (b := g - 1) (by omega) (by omega)
      have htail : U.slice (U.idx a) (g - 1 - 2 * a) (g - 1) = U.headBlock a := rfl
      rw [show g - 1 - (2 * a + 1) + 1 = g - 1 - 2 * a by omega, htail] at hs'
      rw [← hs']; unfold headBlock; rw [ha_idx]; congr 1
    rw [show U.u (i + 1) :: S_r ++ U.e a :: U.headBlock a =
        (U.u (i + 1) :: S_r ++ [U.e a]) ++ U.headBlock a by simp [append_assoc],
      h1, h2, h3]
  have hst3_eq : st3 = U.pairs (a + 1) (J - 1) ++ U.headBlock (i + 1) ++
      (U.runs (U.idx a + U.s) U.δ ++ S_l) := by
    have hraw : st3 = U.pairs (a + 1) (J - 1) ++
        (U.u (i + 1) :: S_r ++ U.e a :: U.headBlock a) ++
        (U.runs (U.idx a + U.s) U.δ ++ S_l) := by
      simp only [st3, A₃, B₃, reverse_append, reverse_cons, reverse_reverse, cons_append, append_assoc, nil_append]
    rw [hraw, hhead_i1]
  have hst3_ne : st3 ≠ [] := by simp [st3]
  have hst3_hd : st3.head hst3_ne = U.u (a + 1) := by
    have h1 : st3.head hst3_ne = (U.pairs (a + 1) (J - 1) ++ (U.headBlock (i + 1) ++
        (U.runs (U.idx a + U.s) U.δ ++ S_l))).head (append_ne_nil_of_left_ne_nil (U.pairs_ne_nil _ (by omega)) _) := by
      simp only [hst3_eq, append_assoc]
    rw [h1, head_append_of_ne_nil (U.pairs_ne_nil _ (by omega)), U.pairs_head (a + 1) (by omega)]
  constructor
  · intro hbase
    have hR₂_hd : R₂.head hR₂_ne = U.exit (U.idx (a + 1) + U.δ) := by
      have hne_r : (U.runs (U.idx a + U.s) U.δ).reverse ≠ [] := by
        rw [ne_eq, reverse_eq_nil_iff]; exact U.runs_ne_nil _ hδ
      simp only [R₂, S_l, hbase, ↓reduceIte, reverse_nil, nil_append, append_assoc]
      rw [head_append_of_ne_nil hne_r, head_reverse, U.runs_getLast _ hδ]
      congr 1; exact U.idx_add_s_pred_δ a
    have hr2 : rungs D st2 = L - 1 := by
      have hnr : ¬D.Adj (R₂.reverse.getLast hR₂rev_ne) (U.u (i + 1)) := by
        rw [getLast_reverse, hR₂_hd, hu_i1_eq, show g - 1 - (2 * i + 2) = 0 by omega]
        change ¬D.Adj (U.exit (U.idx (a + 1) + U.δ)) (U.entry (U.idx a))
        rw [← U.idx_succ_δ_succ a]; exact (U.step_b_adj hd _).2
      have := rungs_backbite_rung_rm_rung (D := D) (B := S_r) (x := U.u (i + 1)) hR₂rev_ne
        (by rw [head_reverse, hR₂_lst]; exact fun h => (U.step_b_ue hd i hg_ge).2 h.symm) hnr
      rw [reverse_reverse] at this
      change rungs D st2 = rungs D (R₂.reverse ++ U.u (i + 1) :: S_r) at this
      rw [← hst1_rev, rungs_reverse, hr1] at this; exact this
    have hst2_hd : st2.head hst2_ne = U.exit (U.idx (a + 1) + U.δ) := by
      rw [head_append_of_ne_nil hR₂_ne, hR₂_hd]
    have hst2_dist : lineDist d (R.line (U.exit (U.idx (a + 1) + U.δ))) (R.line f_node) = 1 := by
      unfold f_node; rw [lineDist_comm, U.lineDist_node_congr (U.idx a) _ 0 _, lineDist_comm]
      have := U.lineDist_step_b hd (U.idx (a + 1) + U.δ)
      rwa [U.idx_succ_δ_succ a] at this
    have hst2_lev : R.level st2 = L := by
      rw [R.level_eq_head_last hst2_ne, hst2_hd, hst2_lst, hr2, hst2_dist]; omega
    have hr3 : rungs D st3 = L - 2 := by
      have := rungs_backbite_rail_rm_rung (D := D) (B := B₃) (x := U.e a) hA₃_ne
        (by rw [hA₃_hd]; exact hrail_fe)
        (by rw [hA₃_last]; exact (U.step_b_ue hd a (by omega)).2)
      change rungs D st3 + 1 = rungs D (A₃ ++ U.e a :: B₃) at this
      rw [← hst2_rev, rungs_reverse, hr2] at this; omega
    have hst3_lst : st3.getLast hst3_ne = U.exit (U.idx (a + 1) + U.δ) := by
      simp only [hst3_eq, S_l, hbase, ↓reduceIte, append_nil]
      rw [getLast_append_of_ne_nil _ (U.runs_ne_nil _ hδ), U.runs_getLast _ hδ]
      congr 1; exact U.idx_add_s_pred_δ a
    have hst3_dist : lineDist d (R.line (U.u (a + 1))) (R.line (U.exit (U.idx (a + 1) + U.δ))) ≤ 2 := by
      have hstep := U.step_b_adj hd (U.idx (a + 1) + U.δ)
      rw [U.idx_succ_δ_succ a] at hstep
      have ht := R.lineDist_step_le_of_adj hstep.1.symm (U.u (a + 1))
      have h1 : lineDist d (R.line (U.u (a + 1))) (R.line (U.entry (U.idx a))) = 1 :=
        U.lineDist_idx_succ hd a _ _
      rw [h1] at ht; exact ht
    have hst3_lev : R.level st3 ≤ L := by
      rw [R.level_eq_head_last hst3_ne, hst3_hd, hst3_lst, hr3]; omega
    exact ⟨st3, (hLB1.trans (bounded_backbite_rev R.level_reverse hb2 (le_of_eq hst1_lev) (le_of_eq hst2_lev))).trans
        (bounded_backbite_rev R.level_reverse hb3 (le_of_eq hst2_lev) hst3_lev),
      hr3, hst3_ne, by rwa [hst3_hd, hst3_lst]⟩
  · intro hge4
    have hne_base : g ≠ 2 * i + 3 := by omega
    have hS_l_ne : S_l ≠ [] := by simp only [S_l, hne_base, ↓reduceIte]; exact U.slice_ne_nil _ (Nat.zero_le _)
    have hS_l_last : S_l.getLast hS_l_ne = U.e (i + 1) := by
      simp only [S_l, hne_base, ↓reduceIte]
      rw [U.slice_getLast _ (Nat.zero_le _)]; unfold e; rw [ha_idx]; congr 1
    have hR₂_hd : R₂.head hR₂_ne = U.e (i + 1) := by
      simp only [R₂, append_assoc]
      rw [head_append_of_ne_nil (by rw [ne_eq, reverse_eq_nil_iff]; exact hS_l_ne),
        head_reverse, hS_l_last]
    have hst2_hd : st2.head hst2_ne = U.e (i + 1) := by
      rw [head_append_of_ne_nil hR₂_ne, hR₂_hd]
    have hst2_dist : lineDist d (R.line (U.e (i + 1))) (R.line f_node) = 0 := by
      unfold e f_node; rw [ha_idx, U.lineDist_node_congr (U.idx (i + 1)) _ _ _]
      exact lineDist_self d _
    have hrail_ui1 : D.Adj (U.e (i + 1)) (U.u (i + 1)) := (U.step_a_ue (i + 1) (by omega)).symm
    have hr2 : rungs D st2 = L := by
      have := rungs_backbite_rung_rm_rail (D := D) (B := S_r) (x := U.u (i + 1)) hR₂rev_ne
        (by rw [head_reverse, hR₂_lst]; exact fun h => (U.step_b_ue hd i hg_ge).2 h.symm)
        (by rw [getLast_reverse, hR₂_hd]; exact hrail_ui1)
      rw [reverse_reverse] at this
      change rungs D st2 = rungs D (R₂.reverse ++ U.u (i + 1) :: S_r) + 1 at this
      rw [← hst1_rev, rungs_reverse, hr1] at this; omega
    have hst2_lev : R.level st2 = L := by
      rw [R.level_eq_head_last hst2_ne, hst2_hd, hst2_lst, hr2, hst2_dist]; omega
    have hst3_is_pairs : st3 = U.pairs (i + 2 - J) J := by
      have htail_i1 : U.runs (U.idx a + U.s) U.δ ++ S_l = U.tailBlock (i + 1) := by
        unfold tailBlock; simp only [S_l, hne_base, ↓reduceIte, ha_idx, g]
        rw [show 2 * (i + 1) + 1 = 2 * i + 3 by ring]
      rw [hst3_eq, htail_i1, show i + 2 - J = a + 1 by omega]
      conv_rhs => rw [show J = (J - 1) + 1 by omega, U.pairs_append]
      rw [show a + 1 + (J - 1) = i + 1 by omega]
      simp [pairs, append_assoc]
    have hr3 : rungs D (U.pairs (i + 2 - J) J) = L - 1 := by
      rw [U.pairs_rungs hd (i + 2 - J) (k := J) (by omega) (by omega), hJL]
    have hst3_lev : R.level st3 = L := by
      rw [R.level_eq_head_last hst3_ne, hst3_hd]
      have hlst : st3.getLast hst3_ne = U.e (i + 1) := by
        have := U.pairs_getLast (i + 2 - J) (k := J) (by omega) (by omega)
        rw [show i + 2 - J + J - 1 = i + 1 by omega] at this
        exact (show st3.getLast hst3_ne = (U.pairs (i + 2 - J) J).getLast (U.pairs_ne_nil _ (by omega)) by
          simp only [hst3_is_pairs]).trans this
      have ha1_idx : U.idx (a + 1) = U.idx (i + 2) :=
        U.idx_mod_eq hJL (by rw [show i + 2 = (a + 1) + J by omega, Nat.add_mod_right])
      rw [hlst, show rungs D st3 = L - 1 from hst3_is_pairs ▸ hr3,
        U.lineDist_u_e_of_idx_eq hd ha1_idx]; omega
    have hLB2 := bounded_backbite_rev R.level_reverse hb2 (le_of_eq hst1_lev) (le_of_eq hst2_lev)
    have hLB3 := bounded_backbite_rev R.level_reverse hb3 (le_of_eq hst2_lev) (le_of_eq hst3_lev)
    exact ⟨hst3_is_pairs ▸ ((hLB1.trans hLB2).trans hLB3), hr3⟩

/-- **Phase 2 loop** (`S_i`, `i ≥ J - 1`, `J ≥ 2`, `J * (δ + 1) = L`). -/
private theorem phase2 (hd : 2 ≤ d) {J : ℕ} (hJ2 : 2 ≤ J) (hJL : J * (U.δ + 1) = L)
    (rem : ℕ) : ∀ (i : ℕ), J - 1 ≤ i → 2 * i + 2 ≤ U.len 0 → U.len 0 - (2 * i + 2) ≤ rem →
      rungs D (U.pairs (i + 1 - J) J) = L - 1 →
      ∃ l', BoundedLinked G R.level L (U.pairs (i + 1 - J) J) l' ∧
        rungs D l' = L - 2 ∧
        (∃ hne : l' ≠ [], lineDist d (R.line (l'.head hne)) (R.line (l'.getLast hne)) ≤ 2) := by
  induction rem with
  | zero =>
    intro i hi_ge hg_i hrem hr_st
    exact U.move4 hd hJ2 hJL i hi_ge (by omega) hr_st
  | succ rem ih =>
    intro i hi_ge hg_i hrem hr_st
    by_cases hg_eq : U.len 0 = 2 * i + 2
    · exact U.move4 hd hJ2 hJL i hi_ge hg_eq hr_st
    have hstep := U.phase2_step hd hJ2 hJL i hi_ge (by omega) hr_st
    by_cases hbase : U.len 0 = 2 * i + 3
    · exact hstep.1 hbase
    · have h1 : 2 * i + 2 < U.len 0 := Nat.lt_of_le_of_ne hg_i (Ne.symm hg_eq)
      have h2 : 2 * i + 3 < U.len 0 := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt h1) (Ne.symm hbase)
      have hge4 : 2 * i + 4 ≤ U.len 0 := Nat.succ_le_of_lt h2
      obtain ⟨hLB, hr'⟩ := hstep.2 hge4
      have hrem' : U.len 0 - (2 * (i + 1) + 2) ≤ rem := by omega
      obtain ⟨l', hLB', hr'', hend'⟩ := ih (i + 1) (by omega) (by omega) hrem' hr'
      exact ⟨l', hLB.trans hLB', hr'', hend'⟩

/-- **Move 3** (Phase 1 step): `U.δ < sj` and `2 * j + 3 ≤ U.len 0`. -/
private theorem phase1_step (hd : 2 ≤ d) (j sj : ℕ)
    (hgt_δ : U.δ < sj) (hsj_eq : sj = U.s - 1 - j * (U.δ + 1))
    (hg_ge : 2 * j + 3 ≤ U.len 0)
    (hr_st : rungs D ((U.runs 1 sj).reverse ++ U.pairs 0 (j + 1)) = L - 1) :
    (U.len 0 = 2 * j + 3 →
      ∃ l', BoundedLinked G R.level L ((U.runs 1 sj).reverse ++ U.pairs 0 (j + 1)) l' ∧
        rungs D l' = L - 2 ∧
        (∃ hne : l' ≠ [], lineDist d (R.line (l'.head hne)) (R.line (l'.getLast hne)) ≤ 2)) ∧
    (2 * j + 4 ≤ U.len 0 →
      BoundedLinked G R.level L ((U.runs 1 sj).reverse ++ U.pairs 0 (j + 1))
          ((U.runs 1 (sj - U.δ - 1)).reverse ++ U.pairs 0 (j + 2)) ∧
        rungs D ((U.runs 1 (sj - U.δ - 1)).reverse ++ U.pairs 0 (j + 2)) = L - 1) := by
  have hs := U.hs_ge
  have hslt := U.hs_lt
  have hδ := U.hδ_pos
  have hsδ := U.hs_add_δ
  set g := U.len 0
  have hidx_j1 : U.idx (j + 1) = (sj : ZMod L) := by
    rw [hsj_eq]; exact U.idx_nat j (by by_contra hgt; omega)
  set st := (U.runs 1 sj).reverse ++ U.pairs 0 (j + 1)
  have hst_ne : st ≠ [] := append_ne_nil_of_right_ne_nil _ (U.pairs_ne_nil 0 (by omega))
  have hst_hd : st.head hst_ne = U.m (j + 1) := by
    have hne_pre : (U.runs 1 sj).reverse ≠ [] := by
      rw [ne_eq, reverse_eq_nil_iff]; exact U.runs_ne_nil 1 (by omega)
    rw [head_append_of_ne_nil hne_pre, head_reverse, U.runs_getLast 1 (by omega)]
    unfold m; congr 1; rw [hidx_j1, ← Nat.cast_one, ← Nat.cast_add, show 1 + (sj - 1) = sj by omega]
  have hst_lst : st.getLast hst_ne = U.e j := by
    rw [getLast_append_of_ne_nil _ (U.pairs_ne_nil 0 (by omega)), U.pairs_getLast 0 (by omega) (by omega)]
    congr 1; omega
  have hst_lev : R.level st = L := by
    rw [R.level_eq_head_last hst_ne, hst_hd, hst_lst, hr_st, U.lineDist_m_e hd j]; omega
  -- Split `U.runs 1 sj = U.runs 1 (sj - 1) ++ U.run sj`, and `U.run sj = S_l ++ U.headBlock (j + 1)`.
  have hruns_sj : U.runs 1 sj = U.runs 1 (sj - 1) ++ U.run (sj : ZMod L) := by
    conv_lhs => rw [show sj = (sj - 1) + 1 by omega, U.runs_append]
    have hc : (1 : ZMod L) + ((sj - 1 : ℕ) : ZMod L) = (sj : ZMod L) := by
      rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (sj - 1) = sj by omega]
    simp [runs, hc]
  set S_l : List V := if g = 2 * j + 3 then [] else U.slice (U.idx (j + 1)) 0 (g - 1 - (2 * j + 3))
  have hrun_sp : U.run (sj : ZMod L) = S_l ++ U.headBlock (j + 1) := by
    rw [← hidx_j1]
    by_cases hbase : g = 2 * j + 3
    · have h0 : g - 1 - 2 * (j + 1) = 0 := by omega
      have hhb : U.headBlock (j + 1) = U.run (U.idx (j + 1)) := by
        unfold headBlock; rw [show U.len 0 = g from rfl, h0, ← U.slice_full (U.idx (j + 1)), U.len_idx (j + 1)]
      simp [S_l, hbase, hhb]
    · have hsp := U.slice_split (U.idx (j + 1)) (a := 0) (c := g - 1 - (2 * j + 3))
        (b := g - 1) (Nat.zero_le _) (by omega)
      have hfull : U.slice (U.idx (j + 1)) 0 (g - 1) = U.run (U.idx (j + 1)) := by
        rw [← U.slice_full (U.idx (j + 1)), U.len_idx (j + 1)]
      rw [hfull, show g - 1 - (2 * j + 3) + 1 = g - 1 - 2 * (j + 1) by omega] at hsp
      simpa [S_l, hbase, headBlock, g] using hsp
  -- **Move 3a**: back `e j` adds rung `e j — u (j + 1)` (act on `st.reverse`).
  set A₁ : List V := (U.pairs 0 (j + 1)).reverse ++ U.runs 1 (sj - 1) ++ S_l
  set st1 : List V := S_l.reverse ++ (U.runs 1 (sj - 1)).reverse ++ U.pairs 0 (j + 1) ++ U.headBlock (j + 1)
  have hhb_cons : U.headBlock (j + 1) = U.u (j + 1) :: (U.headBlock (j + 1)).tail := by
    rw [← U.headBlock_head (j + 1)]; exact (cons_head_tail (U.headBlock_ne_nil (j + 1))).symm
  have hst_rev : st.reverse = A₁ ++ U.u (j + 1) :: (U.headBlock (j + 1)).tail := by
    calc st.reverse = A₁ ++ U.headBlock (j + 1) := by
          simp only [st, hruns_sj, hrun_sp, reverse_append, reverse_reverse, A₁, append_assoc]
      _ = A₁ ++ U.u (j + 1) :: (U.headBlock (j + 1)).tail := by rw [← hhb_cons]
  have hA1_ne : A₁ ≠ [] :=
    append_ne_nil_of_left_ne_nil
      (append_ne_nil_of_left_ne_nil
        (by rw [ne_eq, reverse_eq_nil_iff]; exact U.pairs_ne_nil 0 (by omega)) _) _
  have hA1_len : 2 ≤ A₁.length := by
    have h1 : 1 ≤ (U.pairs 0 (j + 1)).length := length_pos_of_ne_nil (U.pairs_ne_nil 0 (by omega))
    have h2 : 1 ≤ (U.runs 1 (sj - 1)).length := length_pos_of_ne_nil (U.runs_ne_nil 1 (by omega))
    simp only [A₁, length_append, length_reverse]; omega
  have hA1_hd : A₁.head hA1_ne = U.e j := by
    have hne_p : (U.pairs 0 (j + 1)).reverse ≠ [] := by
      rw [ne_eq, reverse_eq_nil_iff]; exact U.pairs_ne_nil 0 (by omega)
    simp only [A₁, append_assoc]
    rw [head_append_of_ne_nil hne_p, head_reverse, U.pairs_getLast 0 (by omega) (by omega)]
    congr 1; omega
  have hst1_eq_rev : A₁.reverse ++ U.u (j + 1) :: (U.headBlock (j + 1)).tail = st1 := by
    simp only [A₁, st1, reverse_append, reverse_reverse, append_assoc]
    rw [← hhb_cons]
  have hb1 : BackbiteAt G st.reverse st1 := by
    rw [hst_rev, ← hst1_eq_rev]
    exact backbite_front hA1_len (by rw [← head_eq_getElem hA1_ne, hA1_hd]; exact (U.step_b_ue hd j hg_ge).1.symm)
  have hst1_ne : st1 ≠ [] := by simp [st1, U.headBlock_ne_nil]
  have hst1_lst : st1.getLast hst1_ne = U.m (j + 1) := by
    simp only [st1]; rw [getLast_append_of_ne_nil _ (U.headBlock_ne_nil _), U.headBlock_getLast]
  -- **Move 3b**: front `m (j + 1)` (= `st1.getLast`) adds rail `m (j + 1) — n (j + 1)`.
  have hidx_nj1 : U.idx (j + 1) + (U.s : ZMod L) = ((sj - U.δ : ℕ) : ZMod L) := by
    have hsδz : (U.s : ZMod L) + (U.δ : ZMod L) = 0 := by
      have := congrArg (fun n : ℕ => (n : ZMod L)) hsδ; push_cast at this; simpa using this
    rw [hidx_j1]
    have hc : ((sj - U.δ : ℕ) : ZMod L) + (U.δ : ZMod L) = (sj : ZMod L) := by
      rw [← Nat.cast_add, show sj - U.δ + U.δ = sj by omega]
    linear_combination hsδz - hc
  have hruns_split : U.runs 1 (sj - 1) =
      U.runs 1 (sj - U.δ - 1) ++ U.runs (U.idx (j + 1) + U.s) U.δ := by
    conv_lhs => rw [show sj - 1 = (sj - U.δ - 1) + U.δ by omega, U.runs_append]
    rw [hidx_nj1]
    congr 2; rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (sj - U.δ - 1) = sj - U.δ by omega]
  set T₁ : List V := U.runs (U.idx (j + 1) + U.s) U.δ ++ S_l
  have hT₁_ne : T₁ ≠ [] := append_ne_nil_of_left_ne_nil (U.runs_ne_nil _ hδ) _
  have hT₁_cons : T₁ = U.n (j + 1) :: T₁.tail := by
    have hhd : T₁.head hT₁_ne = U.n (j + 1) := by
      unfold n
      rw [show T₁.head hT₁_ne = (U.runs (U.idx (j + 1) + U.s) U.δ ++ S_l).head _ from rfl,
        head_append_of_ne_nil (U.runs_ne_nil _ hδ), U.runs_head _ hδ]
    rw [← hhd]; exact (cons_head_tail hT₁_ne).symm
  set A₂ : List V := (U.headBlock (j + 1)).reverse ++ (U.pairs 0 (j + 1)).reverse ++ U.runs 1 (sj - U.δ - 1)
  have hst1_rev : st1.reverse = A₂ ++ U.n (j + 1) :: T₁.tail := by
    have h1 : st1.reverse = A₂ ++ T₁ := by
      simp only [st1, hruns_split, reverse_append, reverse_reverse, A₂, T₁, append_assoc]
    rw [h1]; exact congrArg (A₂ ++ ·) hT₁_cons
  have hA2_ne : A₂ ≠ [] :=
    append_ne_nil_of_left_ne_nil
      (append_ne_nil_of_left_ne_nil
        (by rw [ne_eq, reverse_eq_nil_iff]; exact U.headBlock_ne_nil _) _) _
  have hA2_len : 2 ≤ A₂.length := by
    have h1 : 1 ≤ (U.headBlock (j + 1)).length := length_pos_of_ne_nil (U.headBlock_ne_nil _)
    have h2 : 1 ≤ (U.pairs 0 (j + 1)).length := length_pos_of_ne_nil (U.pairs_ne_nil 0 (by omega))
    simp only [A₂, length_append, length_reverse]; omega
  have hA2_hd : A₂.head hA2_ne = U.m (j + 1) := by
    simp only [A₂, append_assoc]
    rw [head_append_of_ne_nil (by rw [ne_eq, reverse_eq_nil_iff]; exact U.headBlock_ne_nil _),
      head_reverse, U.headBlock_getLast]
  have hA2_last : A₂.getLast hA2_ne = U.m (j + 2) := by
    by_cases h0 : sj - U.δ - 1 = 0
    · have hidx2 : U.idx (j + 2) = 0 := by
        rw [U.idx_succ, hidx_j1, show sj = U.δ + 1 by omega]; push_cast; ring
      simp only [A₂, h0, runs, append_nil]
      rw [getLast_append_of_ne_nil _ (by rw [ne_eq, reverse_eq_nil_iff]; exact U.pairs_ne_nil 0 (by omega)),
        getLast_reverse, U.pairs_head 0 (by omega), U.u_zero]
      unfold m; rw [U.idx_zero, hidx2]
    · have hne_r : U.runs 1 (sj - U.δ - 1) ≠ [] := U.runs_ne_nil 1 (by omega)
      have hidx2 : U.idx (j + 2) = ((sj - U.δ - 1 : ℕ) : ZMod L) := by
        rw [U.idx_succ, hidx_j1]
        have hc : ((sj - U.δ - 1 : ℕ) : ZMod L) + ((1 + U.δ : ℕ) : ZMod L) = (sj : ZMod L) := by
          rw [← Nat.cast_add, show sj - U.δ - 1 + (1 + U.δ) = sj by omega]
        linear_combination -hc
      simp only [A₂]
      rw [getLast_append_of_ne_nil _ hne_r, U.runs_getLast 1 (by omega)]
      unfold m; rw [hidx2]; congr 1
      rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (sj - U.δ - 1 - 1) = sj - U.δ - 1 by omega]
  set st2_raw : List V := A₂.reverse ++ U.n (j + 1) :: T₁.tail
  have hb2 : BackbiteAt G st1.reverse st2_raw := by
    rw [hst1_rev]
    exact backbite_front hA2_len (by rw [← head_eq_getElem hA2_ne, hA2_hd]; exact R.sub (U.step_a_mn (j + 1)))
  have hst2_raw_eq : st2_raw = A₂.reverse ++ T₁ := by
    exact congrArg (A₂.reverse ++ ·) hT₁_cons.symm
  have hst2_raw_ne : st2_raw ≠ [] := append_ne_nil_of_right_ne_nil _ (cons_ne_nil _ _)
  have hst2_raw_hd : st2_raw.head hst2_raw_ne = U.m (j + 2) := by
    rw [head_append_of_ne_nil (by rw [ne_eq, reverse_eq_nil_iff]; exact hA2_ne), head_reverse, hA2_last]
  constructor
  · intro hbase
    have hA1_last : A₁.getLast hA1_ne = U.exit ((sj - 1 : ℕ) : ZMod L) := by
      simp only [A₁, S_l, hbase, ↓reduceIte, append_nil]
      rw [getLast_append_of_ne_nil _ (U.runs_ne_nil 1 (by omega)), U.runs_getLast 1 (by omega)]
      congr 1; rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (sj - 1 - 1) = sj - 1 by omega]
    have hsucc : ((sj - 1 : ℕ) : ZMod L) + 1 = U.idx (j + 1) := by
      rw [hidx_j1, show ((sj - 1 : ℕ) : ZMod L) + 1 = (((sj - 1) + 1 : ℕ) : ZMod L) by push_cast; rfl]
      congr 1; omega
    have hr1 : rungs D st1 = L - 1 := by
      have hnr : ¬D.Adj (A₁.getLast hA1_ne) (U.u (j + 1)) := by
        rw [hA1_last]; unfold u; rw [show g - 1 - 2 * (j + 1) = 0 by omega]
        change ¬D.Adj (U.exit ((sj - 1 : ℕ) : ZMod L)) (U.entry (U.idx (j + 1)))
        rw [← hsucc]; exact (U.step_b_adj hd _).2
      have := rungs_backbite_rung_rm_rung (D := D) (B := (U.headBlock (j + 1)).tail) (x := U.u (j + 1))
        hA1_ne (by rw [hA1_hd]; exact fun h => (U.step_b_ue hd j hg_ge).2 h.symm) hnr
      rw [hst1_eq_rev, ← hst_rev, rungs_reverse, hr_st] at this; exact this
    have hhd1 : st1.head hst1_ne = U.exit ((sj - 1 : ℕ) : ZMod L) := by
      simp only [st1, S_l, hbase, ↓reduceIte, reverse_nil, nil_append, append_assoc]
      rw [head_append_of_ne_nil (by rw [ne_eq, reverse_eq_nil_iff]; exact U.runs_ne_nil 1 (by omega)),
        head_reverse, U.runs_getLast 1 (by omega)]
      congr 1; rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (sj - 1 - 1) = sj - 1 by omega]
    have hlev1 : R.level st1 = L := by
      rw [R.level_eq_head_last hst1_ne, hhd1, hst1_lst, hr1]
      have hd1 : lineDist d (R.line (U.exit ((sj - 1 : ℕ) : ZMod L))) (R.line (U.m (j + 1))) = 1 := by
        unfold m; rw [lineDist_comm]
        change lineDist d (R.line (U.node (U.idx (j + 1)) _)) _ = 1
        rw [U.lineDist_node_congr (U.idx (j + 1)) _ 0 _, lineDist_comm]
        have := U.lineDist_step_b hd ((sj - 1 : ℕ) : ZMod L)
        rwa [hsucc] at this
      rw [hd1]; omega
    have hr2 : rungs D st2_raw = L - 2 := by
      have := rungs_backbite_rail_rm_rung (D := D) (B := T₁.tail) (x := U.n (j + 1)) hA2_ne
        (by rw [hA2_hd]; exact U.step_a_mn (j + 1))
        (by rw [hA2_last]; exact (U.step_b_mn hd (j + 1)).2)
      change rungs D st2_raw + 1 = rungs D (A₂ ++ U.n (j + 1) :: T₁.tail) at this
      rw [← hst1_rev, rungs_reverse, hr1] at this; omega
    have hst2_raw_lst : st2_raw.getLast hst2_raw_ne = U.exit ((sj - 1 : ℕ) : ZMod L) := by
      calc st2_raw.getLast hst2_raw_ne
          = (A₂.reverse ++ T₁).getLast (append_ne_nil_of_right_ne_nil _ hT₁_ne) := by simp only [hst2_raw_eq]
        _ = T₁.getLast hT₁_ne := getLast_append_of_ne_nil _ hT₁_ne
        _ = (U.runs (U.idx (j + 1) + U.s) U.δ).getLast (U.runs_ne_nil _ hδ) := by
            simp only [T₁, S_l, hbase, ↓reduceIte, append_nil]
        _ = U.exit ((sj - 1 : ℕ) : ZMod L) := by
            rw [U.runs_getLast _ hδ]; congr 1
            rw [hidx_nj1, ← Nat.cast_add, show sj - U.δ + (U.δ - 1) = sj - 1 by omega]
    have hdist2 : lineDist d (R.line (U.m (j + 2))) (R.line (U.exit ((sj - 1 : ℕ) : ZMod L))) = 0 := by
      have hs_rel : ((sj - 1 : ℕ) : ZMod L) + (U.s : ZMod L) = U.idx (j + 2) := by
        have hsδz : (U.s : ZMod L) + (U.δ : ZMod L) = 0 := by
          have := congrArg (fun n : ℕ => (n : ZMod L)) hsδ; push_cast at this; simpa using this
        rw [U.idx_succ, hidx_j1]
        have h1 : ((sj - 1 : ℕ) : ZMod L) + 1 = (sj : ZMod L) := by
          rw [show ((sj - 1 : ℕ) : ZMod L) + 1 = (((sj - 1) + 1 : ℕ) : ZMod L) by push_cast; rfl]
          congr 1; omega
        push_cast; linear_combination hsδz + h1
      unfold m exit; rw [← hs_rel]; exact U.lineDist_add_s_eq_zero _ _ _
    have hlev2 : R.level st2_raw ≤ L := by
      rw [R.level_eq_head_last hst2_raw_ne, hst2_raw_hd, hst2_raw_lst, hr2, hdist2]; omega
    exact ⟨st2_raw,
      (bounded_backbite_rev R.level_reverse hb1 (le_of_eq hst_lev) (le_of_eq hlev1)).trans
        (bounded_backbite_rev R.level_reverse hb2 (le_of_eq hlev1) hlev2),
      hr2, hst2_raw_ne, by rw [hst2_raw_hd, hst2_raw_lst, hdist2]; decide⟩
  · intro hge4
    have hne_base : g ≠ 2 * j + 3 := by omega
    have hSl_ne : S_l ≠ [] := by simp only [S_l, hne_base, ↓reduceIte]; exact U.slice_ne_nil _ (Nat.zero_le _)
    have hSl_last : S_l.getLast hSl_ne = U.e (j + 1) := by
      simp only [S_l, hne_base, ↓reduceIte]
      rw [U.slice_getLast _ (Nat.zero_le _)]; unfold e; congr 1
    have hA1_last : A₁.getLast hA1_ne = U.e (j + 1) := by
      simp only [A₁]; rw [getLast_append_of_ne_nil _ hSl_ne, hSl_last]
    have hr1 : rungs D st1 = L := by
      have := rungs_backbite_rung_rm_rail (D := D) (B := (U.headBlock (j + 1)).tail) (x := U.u (j + 1))
        hA1_ne (by rw [hA1_hd]; exact fun h => (U.step_b_ue hd j hg_ge).2 h.symm)
        (by rw [hA1_last]; exact (U.step_a_ue (j + 1) (by omega)).symm)
      rw [hst1_eq_rev, ← hst_rev, rungs_reverse, hr_st] at this; omega
    have hhd1 : st1.head hst1_ne = U.e (j + 1) := by
      simp only [st1, append_assoc]
      rw [head_append_of_ne_nil (by rw [ne_eq, reverse_eq_nil_iff]; exact hSl_ne), head_reverse, hSl_last]
    have hlev1 : R.level st1 = L := by
      rw [R.level_eq_head_last hst1_ne, hhd1, hst1_lst, hr1]
      have hd1 : lineDist d (R.line (U.e (j + 1))) (R.line (U.m (j + 1))) = 0 := by
        unfold e m; rw [U.lineDist_node_congr (U.idx (j + 1)) _ _ _]; exact lineDist_self d _
      rw [hd1]; omega
    set st2 : List V := (U.runs 1 (sj - U.δ - 1)).reverse ++ U.pairs 0 (j + 2)
    have hraw_eq : st2_raw = st2 := by
      have htail : T₁ = U.tailBlock (j + 1) := by
        unfold tailBlock; simp only [T₁, S_l, hne_base, ↓reduceIte, g]
        rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring]
      rw [hst2_raw_eq, htail]
      simp only [st2, A₂, reverse_append, reverse_reverse, append_assoc]
      rw [show U.pairs 0 (j + 2) = U.pairs 0 (j + 1) ++ U.headBlock (j + 1) ++ U.tailBlock (j + 1) by
        conv_lhs => rw [show j + 2 = (j + 1) + 1 by omega, U.pairs_append]
        simp [pairs, append_assoc]]
      simp [append_assoc]
    have hr2 : rungs D st2 = L - 1 := by
      have := rungs_backbite_rail_rm_rung (D := D) (B := T₁.tail) (x := U.n (j + 1)) hA2_ne
        (by rw [hA2_hd]; exact U.step_a_mn (j + 1))
        (by rw [hA2_last]; exact (U.step_b_mn hd (j + 1)).2)
      change rungs D st2_raw + 1 = rungs D (A₂ ++ U.n (j + 1) :: T₁.tail) at this
      rw [hraw_eq, ← hst1_rev, rungs_reverse, hr1] at this; omega
    have hst2_ne : st2 ≠ [] := hraw_eq ▸ hst2_raw_ne
    have hst2_hd : st2.head hst2_ne = U.m (j + 2) := by
      have : st2.head hst2_ne = st2_raw.head hst2_raw_ne := by simp only [hraw_eq]
      exact this.trans hst2_raw_hd
    have hst2_lst : st2.getLast hst2_ne = U.e (j + 1) := by
      have hg_ok : 2 * (0 + (j + 2) - 1) + 2 ≤ U.len 0 := by
        rw [zero_add, show j + 2 - 1 = j + 1 by omega]; omega
      have h1 : st2.getLast hst2_ne = (U.pairs 0 (j + 2)).getLast (U.pairs_ne_nil 0 (by omega)) :=
        getLast_append_of_ne_nil _ (U.pairs_ne_nil 0 (by omega))
      rw [h1, U.pairs_getLast 0 (by omega) hg_ok, zero_add, show j + 2 - 1 = j + 1 by omega]
    have hst2_lev : R.level st2 = L := by
      rw [R.level_eq_head_last hst2_ne, hst2_hd, hst2_lst, hr2, U.lineDist_m_e hd (j + 1)]; omega
    have hst2_raw_lev : R.level st2_raw ≤ L := by rw [hraw_eq]; exact le_of_eq hst2_lev
    have hLB12 : BoundedLinked G R.level L st st2_raw :=
      (bounded_backbite_rev R.level_reverse hb1 (le_of_eq hst_lev) (le_of_eq hlev1)).trans
        (bounded_backbite_rev R.level_reverse hb2 (le_of_eq hlev1) hst2_raw_lev)
    exact ⟨by rw [← hraw_eq]; exact hLB12, hr2⟩

/-- **Phase 1 loop** (`S_j`, `j ≥ 0`). -/
private theorem phase1 (hd : 2 ≤ d) (hg3 : 3 ≤ U.len 0) (rem : ℕ) :
    ∀ (j sj : ℕ), sj ≤ rem → 1 ≤ sj → sj = U.s - 1 - j * (U.δ + 1) →
      2 * j + 2 ≤ U.len 0 →
      rungs D ((U.runs 1 sj).reverse ++ U.pairs 0 (j + 1)) = L - 1 →
      ∃ l', BoundedLinked G R.level L ((U.runs 1 sj).reverse ++ U.pairs 0 (j + 1)) l' ∧
        rungs D l' = L - 2 ∧
        (∃ hne : l' ≠ [], lineDist d (R.line (l'.head hne)) (R.line (l'.getLast hne)) ≤ 2) := by
  have hs := U.hs_ge
  have hslt := U.hs_lt
  have hδ := U.hδ_pos
  have hsδ := U.hs_add_δ
  induction rem with
  | zero => intro j sj hrem hsj1 _ _ _; omega
  | succ rem ih =>
    intro j sj hrem hsj1 hsj_eq hg_j hr_st
    by_cases hle_δ : sj ≤ U.δ
    · exact U.move1 hd hg3 j sj hsj1 hle_δ hsj_eq hg_j hr_st
    have hgt_δ : U.δ < sj := by omega
    by_cases hge : U.len 0 = 2 * j + 2
    · have hj1 : 1 ≤ j := by omega
      have hidx_j1 : U.idx (j + 1) = (sj : ZMod L) := by
        rw [hsj_eq]; exact U.idx_nat j (by by_contra hgt; omega)
      set st := (U.runs 1 sj).reverse ++ U.pairs 0 (j + 1)
      have hst_ne : st ≠ [] := append_ne_nil_of_right_ne_nil _ (U.pairs_ne_nil 0 (by omega))
      have hst_hd : st.head hst_ne = U.m (j + 1) := by
        have hne_pre : (U.runs 1 sj).reverse ≠ [] := by
          rw [ne_eq, reverse_eq_nil_iff]; exact U.runs_ne_nil 1 (by omega)
        rw [head_append_of_ne_nil hne_pre, head_reverse, U.runs_getLast 1 (by omega)]
        unfold m; congr 1; rw [hidx_j1, ← Nat.cast_one, ← Nat.cast_add, show 1 + (sj - 1) = sj by omega]
      have hst_lst : st.getLast hst_ne = U.e j := by
        rw [getLast_append_of_ne_nil _ (U.pairs_ne_nil 0 (by omega)), U.pairs_getLast 0 (by omega) (by omega)]
        congr 1; omega
      have hdist_st : lineDist d (R.line (st.head hst_ne)) (R.line (U.e j)) = 1 := by
        rw [hst_hd]; exact U.lineDist_m_e hd j
      have hp_split : U.pairs 0 (j + 1) =
          U.pairs 0 (j - 1) ++ U.headBlock (j - 1) ++ U.tailBlock (j - 1) ++
            U.headBlock j ++ U.tailBlock j := by
        conv_lhs => rw [show j + 1 = (j - 1) + (1 + 1) by omega, U.pairs_append, U.pairs_append]
        rw [show 0 + (j - 1) = j - 1 by omega, show j - 1 + 1 = j by omega]
        simp [pairs, append_assoc]
      obtain ⟨Pt, Qt, hPt⟩ := U.tailBlock_has_q_rung (j - 1)
      rw [show j - 1 + 1 = j by omega] at hPt
      have hq_ne_hd : U.exit (U.idx j + U.δ) ≠ st.head hst_ne := by
        rw [hst_hd]; intro heq
        have hnd := U.nodup_idx (U.idx j + U.δ) (U.idx (j + 1)) (U.len (U.idx j + U.δ) - 1)
          (U.len (U.idx (j + 1)) - 1)
          (by have := U.len_ge (U.idx j + U.δ); omega) (by have := U.len_ge (U.idx (j + 1)); omega)
          (by simpa [exit, m, node] using heq)
        have hsum : U.idx j + (U.δ : ZMod L) = ((sj + 2 * U.δ + 1 : ℕ) : ZMod L) := by
          have hj_eq : U.idx j = U.idx (j + 1) + ((1 + U.δ : ℕ) : ZMod L) := by rw [U.idx_succ]; ring
          rw [hj_eq, hidx_j1]; push_cast; ring
        have hbad : ((sj + 2 * U.δ + 1 : ℕ) : ZMod L) = (sj : ZMod L) := by
          rw [← hsum, ← hidx_j1]; exact hnd.1
        have h0 : ((2 * U.δ + 1 : ℕ) : ZMod L) = 0 := by
          have : ((sj + 2 * U.δ + 1 : ℕ) : ZMod L) - (sj : ZMod L) = ((2 * U.δ + 1 : ℕ) : ZMod L) := by
            push_cast; ring
          rw [← this, hbad, sub_self]
        have hdvd : L ∣ 2 * U.δ + 1 := (ZMod.natCast_eq_zero_iff (2 * U.δ + 1) L).mp h0
        have hle_L : L ≤ 2 * U.δ + 1 := Nat.le_of_dvd (by omega) hdvd
        have hj_mul : 1 * (U.δ + 1) ≤ j * (U.δ + 1) := Nat.mul_le_mul_right _ hj1
        have hs_bound : j * (U.δ + 1) + sj = U.s - 1 := by omega
        omega
      refine U.move24 hd j st hst_ne hge hr_st hst_lst hdist_st
        ⟨(U.runs 1 sj).reverse ++ U.pairs 0 (j - 1) ++ U.headBlock (j - 1) ++ Pt,
         Qt ++ U.headBlock j ++ U.tailBlock j, ?_, hq_ne_hd⟩
      simp only [st, hp_split, hPt, append_assoc]
    · have hstep := U.phase1_step hd j sj hgt_δ hsj_eq (by omega) hr_st
      by_cases hbase : U.len 0 = 2 * j + 3
      · exact hstep.1 hbase
      · have h1 : 2 * j + 2 < U.len 0 := Nat.lt_of_le_of_ne hg_j (Ne.symm hge)
        have h2 : 2 * j + 3 < U.len 0 := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt h1) (Ne.symm hbase)
        have hge4 : 2 * j + 4 ≤ U.len 0 := Nat.succ_le_of_lt h2
        obtain ⟨hLB, hr'⟩ := hstep.2 hge4
        by_cases h0 : sj - U.δ - 1 = 0
        · have hJL : (j + 2) * (U.δ + 1) = L := by
            have h1' : sj = U.δ + 1 := by omega
            have hmul_le : j * (U.δ + 1) ≤ U.s - 1 := by
              by_contra hgt
              have hzero : U.s - 1 - j * (U.δ + 1) = 0 :=
                Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hgt))
              rw [← hsj_eq] at hzero; omega
            have h2' : j * (U.δ + 1) + (U.δ + 1) = U.s - 1 := by
              have hadd := Nat.add_sub_of_le hmul_le
              rwa [← hsj_eq, h1'] at hadd
            have h3' : (j + 1) * (U.δ + 1) = U.s - 1 := by rw [Nat.add_mul, Nat.one_mul]; exact h2'
            calc (j + 2) * (U.δ + 1) = (j + 1) * (U.δ + 1) + (U.δ + 1) := by ring
              _ = U.s - 1 + (U.δ + 1) := by rw [h3']
              _ = L := by omega
          have hst_eq : (U.runs 1 (sj - U.δ - 1)).reverse ++ U.pairs 0 (j + 2) = U.pairs 0 (j + 2) := by
            simp [h0, runs]
          rw [hst_eq] at hLB hr'
          have h0idx : (j + 1) + 1 - (j + 2) = 0 := by omega
          obtain ⟨l', hLB', hr'', hend'⟩ :=
            U.phase2 hd (J := j + 2) (by omega) hJL (U.len 0 - (2 * (j + 1) + 2)) (j + 1)
              (by omega) (by omega) le_rfl (by rw [h0idx]; exact hr')
          rw [h0idx] at hLB'
          exact ⟨l', hLB.trans hLB', hr'', hend'⟩
        · have hsj'_eq : sj - U.δ - 1 = U.s - 1 - (j + 1) * (U.δ + 1) := by
            rw [hsj_eq, Nat.sub_sub (U.s - 1 - j * (U.δ + 1)) U.δ 1,
              Nat.sub_sub (U.s - 1) (j * (U.δ + 1)) (U.δ + 1)]
            congr 1; ring
          obtain ⟨l', hLB', hr'', hend'⟩ :=
            ih (j + 1) (sj - U.δ - 1) (by omega) (by omega) hsj'_eq (by omega) hr'
          exact ⟨l', hLB.trans hLB', hr'', hend'⟩

/-- **Theorem 2(ii)**: in a uniform `+a, +b` row with `g = U.len 0 ≥ 3`, the state machine from
`S₀ = (U.runs 1 (U.s - 1)).reverse ++ U.pairs 0 1` stays at `level ≤ L` and reaches a Hamiltonian
path with `L - 2` rungs whose ends are at most `2` lines apart. -/
theorem ge_three_lowers (hd : 2 ≤ d) (hg3 : 3 ≤ U.len 0) :
    let l₀ := (U.runs 1 (U.s - 1)).reverse ++ U.pairs 0 1
    ∃ l', BoundedLinked G R.level L l₀ l' ∧
      rungs D l' = L - 2 ∧
      (∃ hne : l' ≠ [], lineDist d (R.line (l'.head hne)) (R.line (l'.getLast hne)) ≤ 2) := by
  intro l₀
  have hs := U.hs_ge
  have hδ := U.hδ_pos
  have hsδ := U.hs_add_δ
  have hr_init : rungs D l₀ = L - 1 := by
    have hne1 : (U.runs 1 (U.s - 1)).reverse ≠ [] := by
      rw [ne_eq, reverse_eq_nil_iff]; exact U.runs_ne_nil 1 (by omega)
    have hne2 : U.pairs 0 1 ≠ [] := U.pairs_ne_nil 0 (by omega)
    have h1 : rungs D ((U.runs 1 (U.s - 1)).reverse) = U.s - 2 := by
      rw [rungs_reverse, U.runs_rungs hd 1 (by omega)]; omega
    have h2 : rungs D (U.pairs 0 1) = U.δ := by
      simpa using U.pairs_rungs hd 0 (k := 1) (by omega) (by omega)
    have hlast1 : ((U.runs 1 (U.s - 1)).reverse).getLast hne1 = U.entry 1 := by
      rw [getLast_reverse, U.runs_head 1 (by omega)]
    have hhead2 : (U.pairs 0 1).head hne2 = U.exit 0 := by
      rw [U.pairs_head 0 (by omega), U.u_zero]; unfold m; rw [U.idx_zero]
    rw [show l₀ = (U.runs 1 (U.s - 1)).reverse ++ U.pairs 0 1 from rfl,
      rungs_append_two _ _ hne1 hne2, h1, h2, hlast1, hhead2,
      rungCost_of_not_adj (fun h => (U.step_b_adj hd 0).2 (by simpa using h.symm))]
    omega
  exact U.phase1 hd hg3 (U.s - 1) 0 (U.s - 1) le_rfl (by omega) (by simp) (by omega) hr_init

/-- Shift the origin run of a `UniformRow` by `r₀`. -/
def shift (r₀ : ZMod L) : UniformRow R L where
  hL_pos := U.hL_pos
  line r := U.line (r + r₀)
  col r := U.col (r + r₀)
  len r := U.len (r + r₀)
  len_ge r := U.len_ge (r + r₀)
  len_lt r := U.len_lt (r + r₀)
  step_b r := by simpa [add_assoc, add_left_comm, add_comm] using U.step_b (r + r₀)
  nodup_idx r₁ r₂ t₁ t₂ h₁ h₂ heq := by
    have := U.nodup_idx (r₁ + r₀) (r₂ + r₀) t₁ t₂ h₁ h₂ heq
    exact ⟨add_right_cancel this.1, this.2⟩
  cover v := by
    obtain ⟨r, t, ht, hv⟩ := U.cover v
    exact ⟨r - r₀, t, by simpa using ht, by simpa using hv⟩
  s := U.s
  hs_ge := U.hs_ge
  hs_lt := U.hs_lt
  shift_len r := by simpa [add_assoc, add_left_comm, add_comm] using U.shift_len (r + r₀)
  shift_exit r := by simpa [add_assoc, add_left_comm, add_comm] using U.shift_exit (r + r₀)
  step_a r := by simpa [add_assoc, add_left_comm, add_comm] using U.step_a (r + r₀)

/-- **Theorem 2 (uniform `+a, +b` case)**: every `UniformRow` with `d ≥ 2` and `L` rungs is
linked, never above `level L`, to a Hamiltonian path with `L - 2` rungs whose ends are at most
`2` lines apart. -/
theorem uniform_lowers (U : UniformRow R L) (hd : 2 ≤ d) :
    ∃ l₀ l', BoundedLinked G R.level L l₀ l' ∧
      rungs D l' = L - 2 ∧
      (∃ hne : l' ≠ [], lineDist d (R.line (l'.head hne)) (R.line (l'.getLast hne)) ≤ 2) := by
  by_cases h2 : U.len 0 = 2
  · by_cases hall : ∀ r, U.len r = 2
    · obtain ⟨l', hLB, hr', hend⟩ := U.len_two_lowers hd hall
      exact ⟨_, l', hLB, hr', hend⟩
    · push Not at hall
      obtain ⟨r₀, hr₀⟩ := hall
      have hg3 : 3 ≤ (U.shift r₀).len 0 := by
        show 3 ≤ U.len (0 + r₀); rw [zero_add]
        have := U.len_ge r₀; omega
      obtain ⟨l', hLB, hr', hend⟩ := (U.shift r₀).ge_three_lowers hd hg3
      exact ⟨_, l', hLB, hr', hend⟩
  · have hg3 : 3 ≤ U.len 0 := by have := U.len_ge 0; omega
    obtain ⟨l', hLB, hr', hend⟩ := U.ge_three_lowers hd hg3
    exact ⟨_, l', hLB, hr', hend⟩

end UniformRow

end Backbite.Descent
