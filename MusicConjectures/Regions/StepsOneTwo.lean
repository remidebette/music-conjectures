module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Order.Sub.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Relation
public import Mathlib.Order.Defs.Unbundled
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Tactic.Tauto

/-!
# Steps 1 and 2: the regions are counted by tribonacci numbers

Source: MathOverflow question 92966 (D. Feldman, 2012), https://mathoverflow.net/questions/92966;
the count and its proof on paper are this repository's own, in `notes/problems/mo-92966.md`,
section "Steps 1 and 2: the count is tribonacci", checked by enumeration in
`scripts/steps12_regions.py`.

## Stage 1: row lists

A *row list* of length `n` is a list `b 0, ..., b (n - 1)` of whole numbers (the rows of the
values `0, ..., n - 1` of a run). Its graph (`rowGraphF`) joins `v` and `v + 1` when
`b (v + 1) = b v`, and `v` and `v + 2` when `b (v + 2) = b v + 1`. The lists that start at `0`
and whose graph is connected are counted by `runCount` (1, 1, 1, 3, 5, 9, 17, 31, ...,
`I (n) = I (n - 1) + I (n - 2) + I (n - 3)`): `card_rowLists`.

The proof on paper adds one value at a time and splits on whether the shorter list was
connected. Here the same idea is cut into a three-state automaton read along the list
(`st`): after the values `0, ..., k + 1`, every value is joined to `k` or to `k + 1` (and these two
are joined: `conn`; or not: `split`), or some value is cut off from both for good (`dead`).
The new value `k + 2` can only touch `k + 1` (same row) or `k` (one row above), so the next state
depends on the current one and on these two edges only (`inv_step`). The connected lists are
those that end in `conn` (`connected_iff_st`); such a list only ever steps by `0` or `1`
(`binary_of_st`), so it is a word of bits, and counting the words by their state and last bit
gives three sequences that move by a linear rule (`cnt_succ_*`), whence the tribonacci rule.

This is the transfer-matrix method, as in (PDF pages):
- P. Raff, "Spanning trees in grid graphs", arXiv:0809.2551 (2008), Thm 6.1 and Cor 6.2, p. 10;
- M. Golin, Y. C. Leung, Y. Wang, X. Yong, "Counting structures in grid graphs, cylinders and
  tori using transfer matrices", ANALCO 2005, Thm 1.1, p. 2.
Those papers count spanning trees of a whole strip; the count of regions here is not in them.

Mathlib results relied on: `SimpleGraph.reachable_iff_reflTransGen`,
`Relation.ReflTransGen.symmetric`, `Finset.card_eq_sum_card_fiberwise`.
-/

@[expose] public section

namespace MusicConjectures.StepsOneTwo

/-! ### The count -/

/-- The number of runs of `n` notes: `1, 1, 1, 3, 5, 9, 17, 31, 57, ...`, each term the sum of
the three before it (`I` in the note, with `I 0 = 1`). -/
def runCount : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => runCount (n + 2) + runCount (n + 1) + runCount n

theorem runCount_add_three (n : ℕ) :
    runCount (n + 3) = runCount (n + 2) + runCount (n + 1) + runCount n := rfl

/-- `runCount` in Mathlib's words: a solution of the linear recurrence of order 3 whose
coefficients are all `1` (the tribonacci recurrence). -/
theorem runCount_isSolution : (⟨3, ![1, 1, 1]⟩ : LinearRecurrence ℕ).IsSolution runCount :=
  fun n => by simp [Fin.sum_univ_three, runCount_add_three]; ring

/-! ### Row lists and their graph -/

/-- The graph of a row list: `v` and `v + 1` touch when they are in the same row, `v` and
`v + 2` when `v + 2` is one row above `v`. -/
def rowGraphF {n : ℕ} (b : Fin n → ℤ) : SimpleGraph (Fin n) where
  Adj u v := (v.1 = u.1 + 1 ∧ b v = b u) ∨ (u.1 = v.1 + 1 ∧ b u = b v) ∨
    (v.1 = u.1 + 2 ∧ b v = b u + 1) ∨ (u.1 = v.1 + 2 ∧ b u = b v + 1)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun u h => by omega⟩

/-- The row lists of length `n` that start in row `0` and are connected: the runs of `n` notes
up to translation (`MusicConjectures.StepsOneTwo` stage 2). -/
def RowLists (n : ℕ) : Type :=
  {b : Fin (n + 1) → ℤ // b 0 = 0 ∧ (rowGraphF b).Connected}

/-! ### The same graph on `ℕ`, and reachability inside the first `n` values -/

/-- Adjacency of a row list given on all of `ℕ`. -/
def RAdj (b : ℕ → ℤ) (u v : ℕ) : Prop :=
  (v = u + 1 ∧ b v = b u) ∨ (u = v + 1 ∧ b u = b v) ∨
    (v = u + 2 ∧ b v = b u + 1) ∨ (u = v + 2 ∧ b u = b v + 1)

theorem RAdj.symm {b : ℕ → ℤ} {u v : ℕ} (h : RAdj b u v) : RAdj b v u := by
  unfold RAdj at *; tauto

/-- The graph of the first `n` values. -/
def rowGraph (b : ℕ → ℤ) (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := RAdj b u v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by unfold RAdj at h; omega⟩

/-- A row list given on `Fin n`, extended by `0`. -/
def extN {n : ℕ} (b : Fin n → ℤ) (i : ℕ) : ℤ :=
  if h : i < n then b ⟨i, h⟩ else 0

theorem rowGraphF_eq {n : ℕ} (b : Fin n → ℤ) : rowGraphF b = rowGraph (extN b) n := by
  ext u v
  simp only [rowGraphF, rowGraph, RAdj, extN, u.2, v.2, dite_true]

theorem rowGraph_congr {b b' : ℕ → ℤ} {n : ℕ} (h : ∀ i < n, b i = b' i) :
    rowGraph b n = rowGraph b' n := by
  ext u v
  simp only [rowGraph, RAdj, h u u.2, h v v.2]

/-- One step inside the first `n` values. -/
def Step (b : ℕ → ℤ) (n u v : ℕ) : Prop :=
  u < n ∧ v < n ∧ RAdj b u v

/-- Reachability inside the first `n` values. -/
def Reach (b : ℕ → ℤ) (n : ℕ) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen (Step b n)

section Reach

variable {b : ℕ → ℤ}

theorem Step.symm {n u v : ℕ} (h : Step b n u v) : Step b n v u :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem Reach.symm {n u v : ℕ} (h : Reach b n u v) : Reach b n v u :=
  have : Std.Symm (Step b n) := ⟨fun _ _ => Step.symm⟩
  Relation.ReflTransGen.stdSymm.symm _ _ h

theorem Reach.mono {n n' u v : ℕ} (hn : n ≤ n') (h : Reach b n u v) : Reach b n' u v :=
  Relation.ReflTransGen.mono
    (fun _ _ hst => ⟨by have := hst.1; omega, by have := hst.2.1; omega, hst.2.2⟩) _ _ h

/-- A set closed under the steps holds all that its points reach. -/
theorem Reach.closed {n u v : ℕ} (h : Reach b n u v) (S : ℕ → Prop) (hu : S u)
    (hS : ∀ x y, Step b n x y → S x → S y) : S v := by
  induction h with
  | refl => exact hu
  | tail _ hst ih => exact hS _ _ hst ih

/-- The neighbours of the new value `k + 2` among the values up to `k + 2`. -/
theorem step_top {k y : ℕ} (h : Step b (k + 3) (k + 2) y) :
    (y = k + 1 ∧ b (k + 2) = b (k + 1)) ∨ (y = k ∧ b (k + 2) = b k + 1) := by
  obtain ⟨-, hy, h⟩ := h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · omega
  · obtain rfl : y = k + 1 := by omega
    exact Or.inl ⟨rfl, h2⟩
  · omega
  · obtain rfl : y = k := by omega
    exact Or.inr ⟨rfl, h2⟩

theorem reachable_of_reach {n x y : ℕ} (h : Reach b n x y) (hx : x < n) (hy : y < n) :
    (rowGraph b n).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction h with
  | refl => rfl
  | @tail z w _ hst ih =>
    exact (ih hst.1).trans (SimpleGraph.Adj.reachable (G := rowGraph b n) hst.2.2)

theorem reach_of_reachable {n : ℕ} {x y : Fin n} (h : (rowGraph b n).Reachable x y) :
    Reach b n x y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  exact Relation.ReflTransGen.lift Fin.val (fun u v h => ⟨u.2, v.2, h⟩) _ _ h

/-- The graph of the values `0, ..., n` is connected when `n` reaches every value. -/
theorem connected_iff_reach (n : ℕ) :
    (rowGraph b (n + 1)).Connected ↔ ∀ u ≤ n, Reach b (n + 1) n u := by
  constructor
  · intro h u hu
    exact reach_of_reachable (h.preconnected ⟨n, by omega⟩ ⟨u, by omega⟩)
  · intro h
    refine ⟨fun u v => ?_⟩
    have hu := reachable_of_reach (h u (by omega)) (by omega) u.2
    have hv := reachable_of_reach (h v (by omega)) (by omega) v.2
    exact hu.symm.trans hv

end Reach

/-! ### The automaton -/

/-- After the values `0, ..., k + 1`: every value reaches `k + 1` (`conn`); or every value
reaches `k` or `k + 1` but these two do not reach each other (`split`); or some value reaches
neither (`dead`). -/
inductive St
  | conn
  | split
  | dead
  deriving DecidableEq

/-- The next state, from the current one, whether the new value is in the row of the last one
(`e`), and whether it is one row above the one before (`f`). -/
def δ : St → Bool → Bool → St
  | .conn, true, _ => .conn
  | .conn, false, true => .conn
  | .conn, false, false => .split
  | .split, true, true => .conn
  | .split, false, true => .split
  | .split, _, false => .dead
  | .dead, _, _ => .dead

/-- The state after the values `0, ..., k` of a row list. -/
def st (b : ℕ → ℤ) : ℕ → St
  | 0 => .conn
  | 1 => if b 1 = b 0 then .conn else .split
  | k + 2 => δ (st b (k + 1)) (decide (b (k + 2) = b (k + 1))) (decide (b (k + 2) = b k + 1))

/-- What each state says about the graph of the values `0, ..., k + 1`. -/
def Inv (b : ℕ → ℤ) (k : ℕ) : St → Prop
  | .conn => ∀ u ≤ k + 1, Reach b (k + 2) (k + 1) u
  | .split => (∀ u ≤ k + 1, Reach b (k + 2) (k + 1) u ∨ Reach b (k + 2) k u) ∧
      ¬ Reach b (k + 2) (k + 1) k
  | .dead => ∃ x ≤ k + 1, ¬ Reach b (k + 2) (k + 1) x ∧ ¬ Reach b (k + 2) k x

section Automaton

variable {b : ℕ → ℤ} {k : ℕ}

private theorem up {u v : ℕ} (h : Reach b (k + 2) u v) : Reach b (k + 3) u v :=
  h.mono (by omega)

private theorem eStep (h : b (k + 2) = b (k + 1)) : Step b (k + 3) (k + 2) (k + 1) :=
  ⟨by omega, by omega, Or.inr (Or.inl ⟨rfl, h⟩)⟩

private theorem fStep (h : b (k + 2) = b k + 1) : Step b (k + 3) (k + 2) k :=
  ⟨by omega, by omega, Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))⟩

private theorem low {x y : ℕ} (h : Step b (k + 3) x y) (hx : x ≤ k + 1) (hy : y ≤ k + 1) :
    Step b (k + 2) x y :=
  ⟨by omega, by omega, h.2.2⟩

/-- With neither edge, the new value is alone. -/
private theorem alone (he : b (k + 2) ≠ b (k + 1)) (hf : b (k + 2) ≠ b k + 1) {u : ℕ}
    (hu : u ≠ k + 2) : ¬ Reach b (k + 3) (k + 2) u := fun h =>
  hu (h.closed (· = k + 2) rfl fun x y hxy hx => by
    subst hx
    rcases step_top hxy with ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd h he
    · exact absurd h hf)

theorem inv_conn_e (hs : Inv b k .conn) (he : b (k + 2) = b (k + 1)) :
    Inv b (k + 1) .conn := by
  intro u hu
  by_cases h : u = k + 2
  · subst h; exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.head (eStep he) (up (hs u (by omega)))

theorem inv_conn_f (hs : Inv b k .conn) (hf : b (k + 2) = b k + 1) :
    Inv b (k + 1) .conn := by
  intro u hu
  by_cases h : u = k + 2
  · subst h; exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.head (fStep hf)
      (up ((hs k (by omega)).symm.trans (hs u (by omega))))

theorem inv_conn_none (hs : Inv b k .conn) (he : b (k + 2) ≠ b (k + 1))
    (hf : b (k + 2) ≠ b k + 1) : Inv b (k + 1) .split := by
  refine ⟨fun u hu => ?_, alone he hf (by omega)⟩
  by_cases h : u = k + 2
  · subst h; exact Or.inl Relation.ReflTransGen.refl
  · exact Or.inr (up (hs u (by omega)))

theorem inv_split_ef (hs : Inv b k .split) (he : b (k + 2) = b (k + 1))
    (hf : b (k + 2) = b k + 1) : Inv b (k + 1) .conn := by
  intro u hu
  by_cases h : u = k + 2
  · subst h; exact Relation.ReflTransGen.refl
  · rcases hs.1 u (by omega) with h1 | h1
    · exact Relation.ReflTransGen.head (eStep he) (up h1)
    · exact Relation.ReflTransGen.head (fStep hf) (up h1)

theorem inv_split_f (hs : Inv b k .split) (he : b (k + 2) ≠ b (k + 1))
    (hf : b (k + 2) = b k + 1) : Inv b (k + 1) .split := by
  refine ⟨fun u hu => ?_, fun h => ?_⟩
  · by_cases h : u = k + 2
    · subst h; exact Or.inl Relation.ReflTransGen.refl
    · rcases hs.1 u (by omega) with h1 | h1
      · exact Or.inr (up h1)
      · exact Or.inl (Relation.ReflTransGen.head (fStep hf) (up h1))
  · -- the values that `k` reaches, and the new value
    have := h.closed (fun y => (y ≤ k + 1 ∧ Reach b (k + 2) k y) ∨ y = k + 2) (Or.inr rfl)
      (by
        rintro x y hxy (⟨hx, hax⟩ | rfl)
        · by_cases hy : y ≤ k + 1
          · exact Or.inl ⟨hy, hax.tail (low hxy hx hy)⟩
          · exact Or.inr (by have := hxy.2.1; omega)
        · rcases step_top hxy with ⟨-, h⟩ | ⟨rfl, -⟩
          · exact absurd h he
          · exact Or.inl ⟨by omega, Relation.ReflTransGen.refl⟩)
    rcases this with ⟨-, h1⟩ | h1
    · exact hs.2 h1.symm
    · omega

theorem inv_split_e (hs : Inv b k .split) (_he : b (k + 2) = b (k + 1))
    (hf : b (k + 2) ≠ b k + 1) : Inv b (k + 1) .dead := by
  -- the values that `k + 1` reaches, and the new value: `k` is not among them
  have key : ∀ u, ((u ≤ k + 1 ∧ Reach b (k + 2) (k + 1) u) ∨ u = k + 2) →
      ¬ Reach b (k + 3) u k := by
    intro u hu h
    have := h.closed (fun y => (y ≤ k + 1 ∧ Reach b (k + 2) (k + 1) y) ∨ y = k + 2) hu (by
      rintro x y hxy (⟨hx, hax⟩ | rfl)
      · by_cases hy : y ≤ k + 1
        · exact Or.inl ⟨hy, hax.tail (low hxy hx hy)⟩
        · exact Or.inr (by have := hxy.2.1; omega)
      · rcases step_top hxy with ⟨rfl, -⟩ | ⟨-, h⟩
        · exact Or.inl ⟨le_rfl, Relation.ReflTransGen.refl⟩
        · exact absurd h hf)
    rcases this with ⟨-, h1⟩ | h1
    · exact hs.2 h1
    · omega
  exact ⟨k, by omega, key _ (Or.inr rfl), key _ (Or.inl ⟨le_rfl, Relation.ReflTransGen.refl⟩)⟩

theorem inv_split_none (hs : Inv b k .split) (he : b (k + 2) ≠ b (k + 1))
    (hf : b (k + 2) ≠ b k + 1) : Inv b (k + 1) .dead := by
  refine ⟨k, by omega, alone he hf (by omega), fun h => ?_⟩
  have := h.closed (fun y => y ≤ k + 1 ∧ Reach b (k + 2) (k + 1) y) ⟨le_rfl,
    Relation.ReflTransGen.refl⟩ (by
      rintro x y hxy ⟨hx, hax⟩
      by_cases hy : y ≤ k + 1
      · exact ⟨hy, hax.tail (low hxy hx hy)⟩
      · have : y = k + 2 := by have := hxy.2.1; omega
        subst this
        rcases step_top hxy.symm with ⟨-, h⟩ | ⟨-, h⟩
        · exact absurd h he
        · exact absurd h hf)
  exact hs.2 this.2

theorem inv_dead (hs : Inv b k .dead) : Inv b (k + 1) .dead := by
  obtain ⟨x, hx, h1, h2⟩ := hs
  -- the values up to `k + 1` that `x` reaches never meet `k`, `k + 1`, nor the new value
  have key : ∀ y, Reach b (k + 3) x y → y ≤ k + 1 ∧ Reach b (k + 2) x y := fun y h =>
    h.closed (fun y => y ≤ k + 1 ∧ Reach b (k + 2) x y) ⟨hx, Relation.ReflTransGen.refl⟩ (by
      rintro x' y hxy ⟨hx', hax⟩
      by_cases hy : y ≤ k + 1
      · exact ⟨hy, hax.tail (low hxy hx' hy)⟩
      · have : y = k + 2 := by have := hxy.2.1; omega
        subst this
        rcases step_top hxy.symm with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact absurd hax.symm h1
        · exact absurd hax.symm h2)
  refine ⟨x, by omega, fun h => ?_, fun h => ?_⟩
  · have := (key _ h.symm).1; omega
  · exact h1 (key _ h.symm).2.symm

theorem inv_step (s : St) (hs : Inv b k s) :
    Inv b (k + 1) (δ s (decide (b (k + 2) = b (k + 1))) (decide (b (k + 2) = b k + 1))) := by
  cases hE : decide (b (k + 2) = b (k + 1)) <;> cases hF : decide (b (k + 2) = b k + 1) <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hE hF <;> cases s <;> simp only [δ]
  · exact inv_conn_none hs hE hF
  · exact inv_split_none hs hE hF
  · exact inv_dead hs
  · exact inv_conn_f hs hF
  · exact inv_split_f hs hE hF
  · exact inv_dead hs
  · exact inv_conn_e hs hE
  · exact inv_split_e hs hE hF
  · exact inv_dead hs
  · exact inv_conn_e hs hE
  · exact inv_split_ef hs hE hF
  · exact inv_dead hs

theorem inv_st (b : ℕ → ℤ) (k : ℕ) : Inv b k (st b (k + 1)) := by
  induction k with
  | zero =>
    show Inv b 0 (if b 1 = b 0 then .conn else .split)
    split_ifs with h
    · intro u hu
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu with rfl | rfl
      · exact Relation.ReflTransGen.single ⟨by omega, by omega, Or.inr (Or.inl ⟨rfl, h⟩)⟩
      · exact Relation.ReflTransGen.refl
    · refine ⟨fun u hu => ?_, fun h' => ?_⟩
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu with rfl | rfl
        · exact Or.inr Relation.ReflTransGen.refl
        · exact Or.inl Relation.ReflTransGen.refl
      · have := h'.closed (· = 1) rfl (by
          rintro x y ⟨-, hy, hxy⟩ rfl
          rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · omega
          · obtain rfl : y = 0 := by omega
            exact absurd h2 h
          · omega
          · omega)
        omega
  | succ k ih => exact inv_step _ ih

/-- **The automaton decides connectivity**: the values `0, ..., n` form a connected graph
exactly when the automaton ends in `conn`. -/
theorem connected_iff_st (b : ℕ → ℤ) (n : ℕ) :
    (rowGraph b (n + 1)).Connected ↔ st b n = .conn := by
  rw [connected_iff_reach]
  cases n with
  | zero => exact ⟨fun _ => rfl, fun _ u hu => by
      obtain rfl : u = 0 := by omega
      exact Relation.ReflTransGen.refl⟩
  | succ k =>
    have h := inv_st b k
    revert h
    cases st b (k + 1) with
    | conn => exact fun h => ⟨fun _ => rfl, fun _ => h⟩
    | split => exact fun h => ⟨fun h' => absurd (h' k (by omega)) h.2, fun h' => by cases h'⟩
    | dead =>
      exact fun ⟨x, hx, h1, _⟩ => ⟨fun h' => absurd (h' x hx) h1, fun h' => by cases h'⟩

/-! ### A connected row list steps by `0` or `1` -/

/-- The steps of `b` up to `k + 1` are `0` or `1`. -/
def Binary (b : ℕ → ℤ) (k : ℕ) : Prop :=
  ∀ i ≤ k, b (i + 1) = b i ∨ b (i + 1) = b i + 1

/-- What each state says about the steps. -/
def BInv (b : ℕ → ℤ) (k : ℕ) : St → Prop
  | .conn => Binary b k
  | .split => (b (k + 1) = b k + 1 ∧ Binary b k) ∨ (b (k + 1) ≠ b k ∧ b (k + 1) ≠ b k + 1)
  | .dead => True

theorem binary_succ {b : ℕ → ℤ} {k : ℕ} (h : Binary b k)
    (h' : b (k + 2) = b (k + 1) ∨ b (k + 2) = b (k + 1) + 1) : Binary b (k + 1) := by
  intro i hi
  rcases Nat.lt_or_ge i (k + 1) with hi' | hi'
  · exact h i (by omega)
  · obtain rfl : i = k + 1 := by omega
    exact h'

theorem binv_st (b : ℕ → ℤ) (k : ℕ) : BInv b k (st b (k + 1)) := by
  induction k with
  | zero =>
    show BInv b 0 (if b 1 = b 0 then .conn else .split)
    have hb : ∀ i ≤ 0, i = 0 := fun i hi => by omega
    split_ifs with h
    · intro i hi; rw [hb i hi]; exact Or.inl h
    · by_cases h1 : b 1 = b 0 + 1
      · exact Or.inl ⟨h1, fun i hi => by rw [hb i hi]; exact Or.inr h1⟩
      · exact Or.inr ⟨h, h1⟩
  | succ k ih =>
    show BInv b (k + 1) (δ (st b (k + 1)) _ _)
    revert ih
    cases hE : decide (b (k + 2) = b (k + 1)) <;> cases hF : decide (b (k + 2) = b k + 1) <;>
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hE hF <;> cases st b (k + 1) <;>
      simp only [δ, BInv, show k + 1 + 1 = k + 2 from rfl] <;> intro ih
    · by_cases h1 : b (k + 2) = b (k + 1) + 1
      · exact Or.inl ⟨h1, binary_succ ih (Or.inr h1)⟩
      · exact Or.inr ⟨hE, h1⟩
    · trivial
    · trivial
    · exact binary_succ ih (by have := ih k le_rfl; omega)
    · rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso; omega
      · exact Or.inr ⟨hE, by omega⟩
    · trivial
    · exact binary_succ ih (Or.inl hE)
    · trivial
    · trivial
    · exact binary_succ ih (Or.inl hE)
    · rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact binary_succ h2 (Or.inl hE)
      · exfalso; omega
    · trivial

theorem binary_of_st {b : ℕ → ℤ} {n : ℕ} (h : st b n = .conn) :
    ∀ i < n, b (i + 1) = b i ∨ b (i + 1) = b i + 1 := by
  cases n with
  | zero => intro i hi; omega
  | succ k =>
    have := binv_st b k
    rw [h] at this
    exact fun i hi => this i (by omega)

end Automaton

/-! ### Counting the words of bits -/

/-- The row list of a word of bits: it starts at `0` and steps up by the bits in turn. -/
def bw (w : List Bool) : ℕ → ℤ
  | 0 => 0
  | i + 1 => bw w i + if w.getD i false then 1 else 0

/-- The words of `n` bits. -/
def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (words n).image (· ++ [false]) ∪ (words n).image (· ++ [true])

theorem mem_words {n : ℕ} {w : List Bool} : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    simp only [words, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> simp [hv]
    · intro h
      have hne : w ≠ [] := by rintro rfl; simp at h
      obtain ⟨v, d, rfl⟩ : ∃ v d, w = v ++ [d] :=
        ⟨w.dropLast, w.getLast hne, (List.dropLast_append_getLast hne).symm⟩
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at h
      cases d
      · exact Or.inl ⟨v, h, rfl⟩
      · exact Or.inr ⟨v, h, rfl⟩

theorem card_filter_words_succ (n : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    ((words (n + 1)).filter P).card =
      ((words n).filter (fun w => P (w ++ [false]))).card +
        ((words n).filter (fun w => P (w ++ [true]))).card := by
  rw [words, Finset.filter_union, Finset.card_union_of_disjoint, Finset.filter_image,
    Finset.filter_image, Finset.card_image_of_injective _ (List.append_left_injective _),
    Finset.card_image_of_injective _ (List.append_left_injective _)]
  rw [Finset.disjoint_left]
  simp only [Finset.mem_filter, Finset.mem_image]
  rintro _ ⟨⟨v, -, rfl⟩, -⟩ ⟨⟨u, -, h⟩, -⟩
  have := congrArg List.getLast? h
  simp at this

theorem bw_append (w : List Bool) (d : Bool) {i : ℕ} (hi : i ≤ w.length) :
    bw (w ++ [d]) i = bw w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [bw, ih (by omega), List.getD_append _ _ _ _ (by omega : i < w.length)]

theorem bw_append_last (w : List Bool) (d : Bool) :
    bw (w ++ [d]) (w.length + 1) = bw w w.length + if d then 1 else 0 := by
  simp only [bw, bw_append w d le_rfl]
  simp

theorem st_congr {b b' : ℕ → ℤ} : ∀ {n : ℕ}, (∀ i ≤ n, b i = b' i) → st b n = st b' n
  | 0, _ => rfl
  | 1, h => by simp only [st, h 0 (by omega), h 1 le_rfl]
  | k + 2, h => by
    simp only [st]
    rw [@st_congr b b' (k + 1) (fun i hi => h i (by omega)), h k (by omega),
      h (k + 1) (by omega), h (k + 2) le_rfl]

/-- The state of a word of bits, and its last bit. -/
def full (w : List Bool) : St × Bool :=
  (st (bw w) w.length, w.getD (w.length - 1) false)

/-- The move on states and last bits. -/
def Δ (x : St × Bool) (d : Bool) : St × Bool :=
  (δ x.1 (!d) (xor x.2 d), d)

theorem full_append (v : List Bool) (d' : Bool) (hv : v ≠ []) :
    full (v ++ [d']) = Δ (full v) d' := by
  obtain ⟨n, hn⟩ : ∃ n, v.length = n + 1 := ⟨v.length - 1, by
    have := List.length_pos_iff.mpr hv; omega⟩
  have h1 : st (bw (v ++ [d'])) (n + 1) = st (bw v) (n + 1) :=
    st_congr fun i hi => bw_append v d' (by omega)
  have h2 : bw (v ++ [d']) (n + 2) = bw v (n + 1) + if d' then 1 else 0 := by
    have := bw_append_last v d'; rw [hn] at this; exact this
  have h3 : bw (v ++ [d']) (n + 1) = bw v (n + 1) := bw_append v d' (by omega)
  have h4 : bw (v ++ [d']) n = bw v n := bw_append v d' (by omega)
  have h5 : bw v (n + 1) = bw v n + if v.getD n false then 1 else 0 := rfl
  have hl : (v ++ [d']).length = n + 2 := by simp [hn]
  simp only [full, Δ, hl, hn, Nat.add_sub_cancel]
  have hg : (v ++ [d']).getD (n + 1) false = d' := by
    rw [List.getD_append_right _ _ _ _ (by omega)]; simp [hn]
  rw [show n + 2 - 1 = n + 1 by omega, hg]
  show (δ (st (bw (v ++ [d'])) (n + 1)) _ _, d') = _
  rw [h1, h2, h3, h4, h5]
  generalize v.getD n false = x
  congr 2 <;> cases x <;> cases d' <;> simp

/-- The words of `n + 1` bits with a given state and last bit. -/
def cnt (n : ℕ) (a : St × Bool) : ℕ :=
  ((words (n + 1)).filter (fun w => full w = a)).card

theorem card_filter_mem_eq_sum {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β)
    (T : Finset β) :
    (s.filter (fun x => f x ∈ T)).card = ∑ a ∈ T, (s.filter (fun x => f x = a)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := s.filter (fun x => f x ∈ T)) (t := T)
    (fun x hx => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.filter_filter]
  exact congrArg Finset.card
    (Finset.filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨h ▸ ha, h⟩⟩)

theorem cnt_succ (n : ℕ) (a : St × Bool) :
    cnt (n + 1) a = ((words (n + 1)).filter (fun w => Δ (full w) false = a)).card +
      ((words (n + 1)).filter (fun w => Δ (full w) true = a)).card := by
  rw [cnt, card_filter_words_succ]
  have hne : ∀ w ∈ words (n + 1), w ≠ [] := fun w hw h => by
    rw [mem_words, h] at hw; simp at hw
  congr 1 <;> exact congrArg Finset.card
    (Finset.filter_congr fun w hw => by rw [full_append w _ (hne w hw)])

/-- A count through a set of states. -/
theorem card_filter_Δ (n : ℕ) (d : Bool) (a : St × Bool) (T : Finset (St × Bool))
    (hT : ∀ x, Δ x d = a ↔ x ∈ T) :
    ((words (n + 1)).filter (fun w => Δ (full w) d = a)).card = ∑ x ∈ T, cnt n x := by
  simp only [cnt]
  rw [← card_filter_mem_eq_sum]
  exact congrArg Finset.card (Finset.filter_congr fun w _ => hT _)

theorem cnt_succ_conn_false (n : ℕ) :
    cnt (n + 1) (.conn, false) =
      cnt n (.conn, false) + cnt n (.conn, true) + cnt n (.split, true) := by
  rw [cnt_succ, card_filter_Δ n false _ {(.conn, false), (.conn, true), (.split, true)}
    (by rintro ⟨s, d⟩; cases s <;> cases d <;> simp [Δ, δ]),
    card_filter_Δ n true _ ∅ (by rintro ⟨s, d⟩; simp [Δ])]
  simp [Finset.sum_insert, add_assoc]

theorem cnt_succ_conn_true (n : ℕ) : cnt (n + 1) (.conn, true) = cnt n (.conn, false) := by
  rw [cnt_succ, card_filter_Δ n false _ ∅ (by rintro ⟨s, d⟩; simp [Δ]),
    card_filter_Δ n true _ {(.conn, false)}
    (by rintro ⟨s, d⟩; cases s <;> cases d <;> simp [Δ, δ])]
  simp

theorem cnt_succ_split_true (n : ℕ) :
    cnt (n + 1) (.split, true) = cnt n (.conn, true) + cnt n (.split, false) := by
  rw [cnt_succ, card_filter_Δ n false _ ∅ (by rintro ⟨s, d⟩; simp [Δ]),
    card_filter_Δ n true _ {(.conn, true), (.split, false)}
    (by rintro ⟨s, d⟩; cases s <;> cases d <;> simp [Δ, δ])]
  simp [Finset.sum_insert]

theorem cnt_split_false (n : ℕ) : cnt n (.split, false) = 0 := by
  cases n with
  | zero => decide
  | succ n =>
    rw [cnt_succ, card_filter_Δ n false _ ∅ (by rintro ⟨s, d⟩; cases s <;> cases d <;> simp [Δ, δ]),
      card_filter_Δ n true _ ∅ (by rintro ⟨s, d⟩; simp [Δ])]
    simp

theorem cnt_zero_conn_false : cnt 0 (.conn, false) = 1 := by decide
theorem cnt_zero_conn_true : cnt 0 (.conn, true) = 0 := by decide
theorem cnt_zero_split_true : cnt 0 (.split, true) = 1 := by decide

theorem cnt_rec (n : ℕ) :
    cnt n (.conn, false) + cnt n (.conn, true) = runCount (n + 2) ∧
      cnt n (.conn, false) + cnt n (.split, true) = runCount (n + 1) + runCount n ∧
      cnt n (.conn, true) + cnt n (.split, true) = runCount (n + 1) := by
  induction n with
  | zero =>
    rw [cnt_zero_conn_false, cnt_zero_conn_true, cnt_zero_split_true]
    exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    rw [cnt_succ_conn_false, cnt_succ_conn_true, cnt_succ_split_true, cnt_split_false]
    have e1 : runCount (n + 1 + 2) = runCount (n + 2) + runCount (n + 1) + runCount n := rfl
    have e2 : runCount (n + 1 + 1) = runCount (n + 2) := rfl
    omega

/-- **The connected words of `n` bits number `runCount (n + 1)`.** -/
theorem card_words_conn (n : ℕ) :
    ((words n).filter (fun w => st (bw w) n = .conn)).card = runCount (n + 1) := by
  cases n with
  | zero => decide
  | succ n =>
    have : (words (n + 1)).filter (fun w => st (bw w) (n + 1) = .conn) =
        (words (n + 1)).filter (fun w => full w ∈ ({(.conn, false), (.conn, true)} :
          Finset (St × Bool))) := by
      refine Finset.filter_congr fun w hw => ?_
      rw [mem_words] at hw
      rcases hfull : full w with ⟨s, d⟩
      have h1 : st (bw w) (n + 1) = s := by
        have := congrArg Prod.fst hfull; simp only [full, hw] at this; exact this
      rw [h1]
      cases s <;> cases d <;> decide
    rw [this, card_filter_mem_eq_sum, Finset.sum_insert (by decide), Finset.sum_singleton]
    exact (cnt_rec n).1

/-! ### Row lists are words of bits -/

theorem extN_zero {n : ℕ} (b : Fin (n + 1) → ℤ) : extN b 0 = b 0 := by
  simp [extN]

theorem extN_of_lt {n : ℕ} (b : Fin n → ℤ) {i : ℕ} (hi : i < n) : extN b i = b ⟨i, hi⟩ := by
  simp [extN, hi]

/-- The word of bits of a row list. -/
def wordOf {n : ℕ} (b : Fin (n + 1) → ℤ) : List Bool :=
  List.ofFn fun i : Fin n => decide (extN b (i + 1) = extN b i + 1)

theorem bw_wordOf {n : ℕ} (b : Fin (n + 1) → ℤ) (h0 : b 0 = 0)
    (hb : ∀ i < n, extN b (i + 1) = extN b i ∨ extN b (i + 1) = extN b i + 1) :
    ∀ j ≤ n, bw (wordOf b) j = extN b j := by
  intro j hj
  induction j with
  | zero => rw [extN_zero, h0]; rfl
  | succ j ih =>
    have hg : (wordOf b).getD j false = decide (extN b (j + 1) = extN b j + 1) := by
      simp [wordOf, List.getD_eq_getElem?_getD, show j < n by omega]
    simp only [bw, ih (by omega), hg]
    rcases hb j (by omega) with h | h
    · rw [h]; simp
    · rw [h]; simp

theorem rowGraphF_connected_iff {n : ℕ} (b : Fin (n + 1) → ℤ) :
    (rowGraphF b).Connected ↔ st (extN b) n = .conn := by
  rw [rowGraphF_eq, connected_iff_st]

/-- **Row lists starting at `0` are words of bits**, the connected ones those ending in
`conn`. -/
def rowListsEquiv (n : ℕ) :
    RowLists n ≃ {w // w ∈ (words n).filter (fun w => st (bw w) n = .conn)} where
  toFun b := ⟨wordOf b.1, by
    have hc := (rowGraphF_connected_iff b.1).mp b.2.2
    have hb := binary_of_st hc
    rw [Finset.mem_filter, mem_words]
    refine ⟨by simp [wordOf], ?_⟩
    rw [st_congr fun i hi => bw_wordOf b.1 b.2.1 hb i hi]
    exact hc⟩
  invFun w := ⟨fun j => bw w.1 j, by
    refine ⟨rfl, ?_⟩
    rw [rowGraphF_connected_iff]
    exact (st_congr fun i hi => by rw [extN_of_lt _ (by omega)]).trans
      (Finset.mem_filter.mp w.2).2⟩
  left_inv b := by
    have hc := (rowGraphF_connected_iff b.1).mp b.2.2
    have hb := binary_of_st hc
    refine Subtype.ext (funext fun j => ?_)
    show bw (wordOf b.1) j = b.1 j
    rw [bw_wordOf b.1 b.2.1 hb j (by omega), extN_of_lt _ j.2]
  right_inv w := by
    have hl := mem_words.mp (Finset.mem_filter.mp w.2).1
    refine Subtype.ext ?_
    show wordOf (fun j : Fin (n + 1) => bw w.1 j) = w.1
    apply List.ext_getElem (by simp [wordOf, hl])
    intro i h1 h2
    simp only [wordOf, List.getElem_ofFn]
    rw [extN_of_lt _ (by simp [wordOf] at h1; omega), extN_of_lt _ (by simp [wordOf] at h1; omega)]
    simp only [bw, List.getD_eq_getElem _ _ h2]
    cases w.1[i] <;> simp

/-- **Stage 1.** The connected row lists of `n + 1` values starting in row `0` number
`runCount (n + 1)`: `1, 1, 3, 5, 9, 17, 31, ...`, each the sum of the three before. -/
theorem card_rowLists (n : ℕ) : Nat.card (RowLists n) = runCount (n + 1) := by
  rw [Nat.card_congr (rowListsEquiv n), Nat.card_eq_finsetCard]
  exact card_words_conn n

end MusicConjectures.StepsOneTwo
