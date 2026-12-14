module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Computability.Reduce
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.SuccPred.Int
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF
public import MusicConjectures.Regions.FundamentalDomains
public import MusicConjectures.Regions.StepsOneTwo
public import MusicConjectures.Regions.NoteGrid
public import MusicConjectures.Regions.WeightedCount

/-!
# Steps 1 and 2: the regions of the square grid, counted

Source: MathOverflow question 92966 (D. Feldman, 2012), https://mathoverflow.net/questions/92966;
the count and its proof on paper are this repository's own, in `notes/problems/mo-92966.md`,
section "Steps 1 and 2: the count is tribonacci", checked by enumeration in
`scripts/steps12_regions.py`.

The cell `(a, b)` of the square grid carries the note `a + 2b` on an `m`-note clock
(`noteLattice m 1 2`). Give it the whole number `val = a + 2b`: a step sideways moves it by `1`,
a step up by `2`. A cell is then its value `v` and its row `β v` (`cell`), and two cells touch
exactly when their values and rows do as in a row list (`grid_adj_cell`).

- **Stage 2** (`region`, `region_mem`): a connected row list of `m - 2k` values starting in
  row `0`, with a column of `k` cells under its lowest cell and `k` over its highest, is a
  region (a connected fundamental domain) of the `m`-note clock, moved so that its lowest
  value is the cell `0`. For `k = 0` these are the *runs*: the regions whose values are `m`
  numbers in a row.
- **Stage 3** (`exists_region`, Part 1 of the note): every region so moved is of this kind,
  for one `k` and one row list. With Stage 1 (`card_rowLists`) this counts the regions up to
  translation (`card_gDomClass`): `I m + I (m - 2) + I (m - 4) + ...`.

Mathlib results relied on: `SimpleGraph.Iso.connected_iff`, `SimpleGraph.Walk.IsPath.length_lt`,
`ZMod.intCast_eq_intCast_iff_dvd_sub`, `Nat.card_sigma`.
-/

@[expose] public section

namespace MusicConjectures.StepsOneTwo

open MusicConjectures MusicConjectures.NoteGrid Pointwise

/-! ### Values and rows -/

/-- The whole number of a cell `(a, b)`: `a + 2b`. Its note is this number on the note clock. -/
def val (x : Fin 2 → ℤ) : ℤ := x 0 + 2 * x 1

/-- The cell of value `v` in row `β v`. -/
def cell (β : ℤ → ℤ) (v : ℤ) : Fin 2 → ℤ := ![v - 2 * β v, β v]

@[simp] theorem cell_apply_zero (β : ℤ → ℤ) (v : ℤ) : cell β v 0 = v - 2 * β v := rfl
@[simp] theorem cell_apply_one (β : ℤ → ℤ) (v : ℤ) : cell β v 1 = β v := rfl

@[simp] theorem val_cell (β : ℤ → ℤ) (v : ℤ) : val (cell β v) = v := by
  simp only [val, cell_apply_zero, cell_apply_one]; ring

theorem cell_val (x : Fin 2 → ℤ) (β : ℤ → ℤ) (h : β (val x) = x 1) : cell β (val x) = x := by
  simp only [val] at h
  funext i; fin_cases i <;> simp [cell, val, h]

theorem grid_adj_iff (x y : Fin 2 → ℤ) : (grid 2).Adj x y ↔
    (y 0 = x 0 + 1 ∧ y 1 = x 1) ∨ (x 0 = y 0 + 1 ∧ x 1 = y 1) ∨
      (y 1 = x 1 + 1 ∧ y 0 = x 0) ∨ (x 1 = y 1 + 1 ∧ x 0 = y 0) := by
  simp only [grid, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩ <;> fin_cases i <;> simp
  · intro h
    refine ⟨fun hxy => by subst hxy; omega, ?_⟩
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl ⟨0, by funext j; fin_cases j <;> simp [h0, h1]⟩
    · exact Or.inr ⟨0, by funext j; fin_cases j <;> simp [h0, h1]⟩
    · exact Or.inl ⟨1, by funext j; fin_cases j <;> simp [h0, h1]⟩
    · exact Or.inr ⟨1, by funext j; fin_cases j <;> simp [h0, h1]⟩

/-- Two values touch: in the same row and next to each other, or the second one row above the
first and two further. -/
def ZAdj (β : ℤ → ℤ) (v w : ℤ) : Prop :=
  (w = v + 1 ∧ β w = β v) ∨ (v = w + 1 ∧ β v = β w) ∨
    (w = v + 2 ∧ β w = β v + 1) ∨ (v = w + 2 ∧ β v = β w + 1)

/-- **Cells touch as their values and rows do.** -/
theorem grid_adj_cell (β : ℤ → ℤ) (v w : ℤ) :
    (grid 2).Adj (cell β v) (cell β w) ↔ ZAdj β v w := by
  rw [grid_adj_iff]
  simp only [cell_apply_zero, cell_apply_one, ZAdj]
  omega

/-- The graph of values for the rows `β`. -/
def zGraph (β : ℤ → ℤ) : SimpleGraph ℤ where
  Adj := ZAdj β
  symm := ⟨fun _ _ h => by unfold ZAdj at *; tauto⟩
  loopless := ⟨fun _ h => by unfold ZAdj at h; omega⟩

/-- The cells of the values of `F`. -/
def cells (β : ℤ → ℤ) (F : Finset ℤ) : Finset (Fin 2 → ℤ) := F.image (cell β)

theorem mem_cells {β : ℤ → ℤ} {F : Finset ℤ} {x : Fin 2 → ℤ} :
    x ∈ cells β F ↔ ∃ v ∈ F, cell β v = x := by
  simp [cells]

/-- The cells of `F` and the values of `F` make the same graph. -/
noncomputable def cellsIso (β : ℤ → ℤ) (F : Finset ℤ) :
    (zGraph β).induce (F : Set ℤ) ≃g (grid 2).induce (cells β F : Set (Fin 2 → ℤ)) where
  toFun v := ⟨cell β v, Finset.mem_coe.mpr (mem_cells.mpr ⟨v, v.2, rfl⟩)⟩
  invFun x := ⟨val x, by
    obtain ⟨v, hv, h⟩ := mem_cells.mp (Finset.mem_coe.mp x.2)
    rw [← h, val_cell]; exact hv⟩
  left_inv v := by simp
  right_inv x := by
    obtain ⟨v, hv, h⟩ := mem_cells.mp (Finset.mem_coe.mp x.2)
    refine Subtype.ext ?_
    show cell β (val x.1) = x.1
    rw [← h, val_cell]
  map_rel_iff' {a b} := grid_adj_cell β a b

theorem connected_cells_iff (β : ℤ → ℤ) (F : Finset ℤ) :
    ((grid 2).induce (cells β F : Set (Fin 2 → ℤ))).Connected ↔
      ((zGraph β).induce (F : Set ℤ)).Connected :=
  (cellsIso β F).connected_iff.symm

/-! ### Connected induced graphs: closed sets, and building connections -/

/-- In a connected induced graph, a property passed along the edges holds everywhere. -/
theorem closed_of_connected {V : Type*} {G : SimpleGraph V} {S : Set V}
    (h : (G.induce S).Connected) (Q : V → Prop)
    (hQ : ∀ x y, x ∈ S → y ∈ S → G.Adj x y → Q x → Q y) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hq : Q x) : Q y := by
  have hr := h.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have : ∀ z : S, Relation.ReflTransGen (G.induce S).Adj ⟨x, hx⟩ z → Q z := by
    intro z hz
    induction hz with
    | refl => exact hq
    | tail _ hab ih => exact hQ _ _ (Subtype.prop _) (Subtype.prop _) hab ih
  exact this _ hr

/-- Steps inside `S`. -/
def SStep {V : Type*} (G : SimpleGraph V) (S : Set V) (a b : V) : Prop :=
  a ∈ S ∧ b ∈ S ∧ G.Adj a b

theorem connected_of_rtg {V : Type*} {G : SimpleGraph V} {S : Set V} {x0 : V} (hx0 : x0 ∈ S)
    (h : ∀ y ∈ S, Relation.ReflTransGen (SStep G S) x0 y) : (G.induce S).Connected := by
  have key : ∀ y, Relation.ReflTransGen (SStep G S) x0 y →
      ∀ hy : y ∈ S, (G.induce S).Reachable ⟨x0, hx0⟩ ⟨y, hy⟩ := by
    intro y hr
    induction hr with
    | refl => intro _; rfl
    | tail _ hst ih =>
      intro hy
      exact (ih hst.1).trans (SimpleGraph.Adj.reachable (G := G.induce S)
        (u := ⟨_, hst.1⟩) (v := ⟨_, hy⟩) hst.2.2)
  have : Nonempty S := ⟨⟨x0, hx0⟩⟩
  exact SimpleGraph.Connected.mk fun a b =>
    (key a.1 (h a.1 a.2) a.2).symm.trans (key b.1 (h b.1 b.2) b.2)

/-- Along a walk of the graph of values, the value grows by at most `2` a step. -/
theorem walk_bound {β : ℤ → ℤ} {S : Set ℤ} {a b : S} (p : ((zGraph β).induce S).Walk a b) :
    (b : ℤ) - a ≤ 2 * p.length := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    have h' : ZAdj β u.1 v.1 := h
    simp only [SimpleGraph.Walk.length_cons]
    unfold ZAdj at h'
    push_cast
    omega

/-- In a connected set of values, two values differ by at most twice the size less one. -/
theorem spread_le {β : ℤ → ℤ} {F : Finset ℤ} (hc : ((zGraph β).induce (F : Set ℤ)).Connected)
    {v w : ℤ} (hv : v ∈ F) (hw : w ∈ F) : w - v ≤ 2 * ((F.card : ℤ) - 1) := by
  obtain ⟨p⟩ := hc.preconnected ⟨v, hv⟩ ⟨w, hw⟩
  have h1 := walk_bound p.toPath.1
  have h2 := p.toPath.2.length_lt
  have h3 : Fintype.card (F : Set ℤ) = F.card := by simp
  simp only at h1
  omega

/-- A multiple of `m` between `-2m` and `2m`. -/
theorem eq_of_dvd_small {m : ℕ} (hm : 0 < m) {d : ℤ} (h : (m : ℤ) ∣ d)
    (h1 : -(2 * m : ℤ) < d) (h2 : d < 2 * m) : d = -m ∨ d = 0 ∨ d = m := by
  obtain ⟨q, rfl⟩ := h
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hq1 : -2 < q := by nlinarith
  have hq2 : q < 2 := by nlinarith
  interval_cases q <;> simp

/-! ### The shape of a region -/

/-- The values of a run of `m - 2k` notes with `k` cells under it and `k` over it, its lowest
value `0`: `0, 2, ..., 2k - 2`, then `2k, ..., m - 1`, then `m + 1, m + 3, ..., m + 2k - 1`. -/
def InShape (m k : ℕ) (v : ℤ) : Prop :=
  (0 ≤ v ∧ v < 2 * k ∧ v % 2 = 0) ∨ (2 * k ≤ v ∧ v < m) ∨
    (m < v ∧ v < m + 2 * k ∧ (v - m) % 2 = 1)

instance (m k : ℕ) : DecidablePred (InShape m k) := fun _ => by
  unfold InShape; infer_instance

/-- The values of the shape. -/
noncomputable def shape (m k : ℕ) : Finset ℤ := (Finset.Ico 0 ((m : ℤ) + 2 * k)).filter (InShape m k)

theorem mem_shape {m k : ℕ} {v : ℤ} : v ∈ shape m k ↔ InShape m k v := by
  simp only [shape, Finset.mem_filter, Finset.mem_Ico, InShape]
  omega

/-- The rows of the shape: the column under the run climbs to row `k`, the run's rows are `b`
moved up by `k`, the column over it climbs from the run's last row. -/
def rowsOf (m k : ℕ) (b : ℕ → ℤ) (v : ℤ) : ℤ :=
  if v < 2 * k then v / 2
  else if v < m then k + b (v - 2 * k).toNat
  else k + b (m - 1 - 2 * k) + (v - m + 1) / 2

theorem rowsOf_low {m k : ℕ} {b : ℕ → ℤ} {v : ℤ} (h : v < 2 * k) : rowsOf m k b v = v / 2 := by
  simp [rowsOf, h]

theorem rowsOf_run {m k : ℕ} {b : ℕ → ℤ} {i : ℕ} (h : 2 * k + i < m) :
    rowsOf m k b (2 * k + i) = k + b i := by
  have h1 : ¬ ((2 * k + i : ℕ) : ℤ) < 2 * k := by omega
  have h2 : ((2 * k + i : ℕ) : ℤ) < m := by omega
  simp only [rowsOf]
  rw [ite_eq_right (by push_cast at h1 ⊢; omega), ite_eq_left (by push_cast at h2 ⊢; omega)]
  congr
  omega

theorem rowsOf_high {m k : ℕ} {b : ℕ → ℤ} {v : ℤ} (hk : 2 * k < m) (h : m ≤ v) :
    rowsOf m k b v = k + b (m - 1 - 2 * k) + (v - m + 1) / 2 := by
  simp only [rowsOf]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **The region of a row list**: the cells of the shape with these rows. -/
noncomputable def region (m k : ℕ) (b : ℕ → ℤ) : Finset (Fin 2 → ℤ) := cells (rowsOf m k b) (shape m k)

theorem rowsOf_run' {m k : ℕ} {b : ℕ → ℤ} {v : ℤ} {i : ℕ} (hv : v = 2 * k + i) (h : v < m) :
    rowsOf m k b v = k + b i := by
  subst hv; exact rowsOf_run (by omega)

/-! ### Notes on the note clock -/

theorem noteHom_eq (m : ℕ) (x : Fin 2 → ℤ) : noteHom m 1 2 x = ((val x : ℤ) : ZMod m) := by
  simp [noteHom, val]

theorem noteHom_one_two_surjective (m : ℕ) [NeZero m] : Function.Surjective (noteHom m 1 2) := by
  intro z
  refine ⟨![(z.val : ℤ), 0], ?_⟩
  simp [noteHom]

/-- The values of the shape are different on the note clock. -/
theorem shape_inj {m k : ℕ} (hk : 2 * k < m) {v w : ℤ} (hv : v ∈ shape m k)
    (hw : w ∈ shape m k) (h : (v : ZMod m) = (w : ZMod m)) : v = w := by
  rw [mem_shape, InShape] at hv hw
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  rcases eq_of_dvd_small (by omega) h (by omega) (by omega) with h' | h' | h' <;> omega

/-- The values of the shape reach every note. -/
theorem shape_surj {m k : ℕ} [NeZero m] (_hk : 2 * k < m) (z : ZMod m) :
    ∃ v ∈ shape m k, (v : ZMod m) = z := by
  have hz := ZMod.val_lt z
  by_cases h : (z.val : ℤ) < 2 * k ∧ (z.val : ℤ) % 2 = 1
  · refine ⟨z.val + m, mem_shape.mpr (by unfold InShape; omega), ?_⟩
    simp
  · exact ⟨z.val, mem_shape.mpr (by unfold InShape; omega), by simp⟩

theorem cells_shape_notes {m k : ℕ} [NeZero m] (hk : 2 * k < m) (β : ℤ → ℤ) :
    (cells β (shape m k)).card = m ∧
      Set.InjOn (noteHom m 1 2) (cells β (shape m k) : Set (Fin 2 → ℤ)) := by
  have hinj : Set.InjOn (noteHom m 1 2) (cells β (shape m k) : Set (Fin 2 → ℤ)) := by
    intro x hx y hy hxy
    obtain ⟨v, hv, rfl⟩ := mem_cells.mp (Finset.mem_coe.mp hx)
    obtain ⟨w, hw, rfl⟩ := mem_cells.mp (Finset.mem_coe.mp hy)
    rw [noteHom_eq, noteHom_eq, val_cell, val_cell] at hxy
    rw [shape_inj hk hv hw hxy]
  refine ⟨?_, hinj⟩
  rw [← Finset.card_image_of_injOn hinj]
  have : (cells β (shape m k)).image (noteHom m 1 2) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro z
    obtain ⟨v, hv, hvz⟩ := shape_surj hk z
    exact Finset.mem_image.mpr ⟨cell β v, mem_cells.mpr ⟨v, hv, rfl⟩,
      by rw [noteHom_eq, val_cell, hvz]⟩
  rw [this, Finset.card_univ, ZMod.card]

/-! ### Stage 2: a connected row list with two columns is a region -/

/-- **The region of a connected row list is connected.** -/
theorem region_connected {m k : ℕ} (hk : 2 * k < m) {b : ℕ → ℤ} (hb0 : b 0 = 0)
    (hb : ∀ u ≤ m - 1 - 2 * k, Reach b (m - 1 - 2 * k + 1) (m - 1 - 2 * k) u) :
    ((zGraph (rowsOf m k b)).induce (shape m k : Set ℤ)).Connected := by
  set r := m - 1 - 2 * k with hr
  set β := rowsOf m k b with hβ
  have hS : ∀ v, v ∈ (shape m k : Set ℤ) ↔ InShape m k v := fun v => by
    rw [Finset.mem_coe, mem_shape]
  -- the run, from its lowest value
  have hrun : ∀ i ≤ r,
      Relation.ReflTransGen (SStep (zGraph β) (shape m k)) (2 * k) (2 * k + i) := by
    intro i hi
    have hreach : Reach b (r + 1) 0 i := (hb 0 (by omega)).symm.trans (hb i hi)
    have := Relation.ReflTransGen.lift (fun j : ℕ => (2 * k + j : ℤ))
      (p := SStep (zGraph β) (shape m k)) (fun u w (h : Step b (r + 1) u w) => by
        obtain ⟨hu, hw, h⟩ := h
        show SStep (zGraph β) (shape m k) (2 * k + u) (2 * k + w)
        refine ⟨(hS _).mpr (by unfold InShape; omega), (hS _).mpr (by unfold InShape; omega), ?_⟩
        show ZAdj β _ _
        have e1 : β (2 * k + u) = k + b u := rowsOf_run (by omega)
        have e2 : β (2 * k + w) = k + b w := rowsOf_run (by omega)
        unfold ZAdj; rw [e1, e2]; unfold RAdj at h; omega) _ _ hreach
    simpa [Function.onFun] using this
  -- the column under the run, from its top
  have hlow : ∀ i ≤ k, Relation.ReflTransGen (SStep (zGraph β) (shape m k)) (2 * k)
      (2 * ((k - i : ℕ) : ℤ)) := by
    intro i hi
    induction i with
    | zero => rw [Nat.sub_zero]
    | succ i ih =>
      refine (ih (by omega)).tail ⟨(hS (2 * ((k - i : ℕ) : ℤ))).mpr (by unfold InShape; omega),
        (hS (2 * ((k - (i + 1) : ℕ) : ℤ))).mpr (by unfold InShape; omega), ?_⟩
      show ZAdj β _ _
      have e1 : β (2 * ((k - (i + 1) : ℕ) : ℤ)) = ((k - (i + 1) : ℕ) : ℤ) := by
        rw [hβ, rowsOf_low (by omega)]; omega
      have e2 : β (2 * ((k - i : ℕ) : ℤ)) = ((k - i : ℕ) : ℤ) := by
        by_cases hi' : i = 0
        · subst hi'
          rw [hβ, rowsOf_run' (i := 0) (by push_cast; omega) (by omega), hb0]; simp
        · rw [hβ, rowsOf_low (by omega)]; omega
      unfold ZAdj; rw [e1, e2]; omega
  -- the column over the run, from its bottom
  have htop : ∀ j : ℕ, j < k →
      Relation.ReflTransGen (SStep (zGraph β) (shape m k)) (2 * k) ((m : ℤ) + 2 * j + 1) := by
    intro j hj
    induction j with
    | zero =>
      refine (hrun r le_rfl).tail ⟨(hS (2 * k + r)).mpr (by unfold InShape; omega),
        (hS ((m : ℤ) + 2 * ((0 : ℕ) : ℤ) + 1)).mpr (by unfold InShape; omega), ?_⟩
      show ZAdj β _ _
      have e1 : β (2 * k + r) = k + b r := rowsOf_run (by omega)
      have e2 : β ((m : ℤ) + 2 * ((0 : ℕ) : ℤ) + 1) = k + b r + 1 := by
        rw [hβ, rowsOf_high hk (by omega), ← hr]; omega
      unfold ZAdj; rw [e1, e2]; omega
    | succ j ih =>
      refine (ih (by omega)).tail ⟨(hS ((m : ℤ) + 2 * (j : ℤ) + 1)).mpr (by unfold InShape; omega),
        (hS ((m : ℤ) + 2 * ((j + 1 : ℕ) : ℤ) + 1)).mpr (by unfold InShape; omega), ?_⟩
      show ZAdj β _ _
      have e1 : β ((m : ℤ) + 2 * (j : ℤ) + 1) = k + b r + (j + 1) := by
        rw [hβ, rowsOf_high hk (by omega), ← hr]; omega
      have e2 : β ((m : ℤ) + 2 * ((j + 1 : ℕ) : ℤ) + 1) = k + b r + (j + 2) := by
        rw [hβ, rowsOf_high hk (by omega), ← hr]; omega
      unfold ZAdj; rw [e1, e2]; omega
  refine connected_of_rtg (x0 := 2 * k) ((hS _).mpr (by unfold InShape; omega)) fun y hy => ?_
  rw [hS] at hy
  unfold InShape at hy
  rcases hy with ⟨h0, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, y = 2 * j :=
      ⟨(y / 2).toNat, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩
    have := hlow (k - j) (by omega)
    rw [show k - (k - j) = j by omega] at this
    exact this
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, y = 2 * k + i :=
      ⟨(y - 2 * k).toNat, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩
    exact hrun i (by omega)
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, y = m + 2 * j + 1 :=
      ⟨((y - m - 1) / 2).toNat, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩
    exact htop j (by omega)

/-- The regions moved so that their lowest value is at the cell `0`: one in each class up to
translation (`card_gDomClass_eq`). -/
def NDom (m : ℕ) : Type :=
  {D : Finset (Fin 2 → ℤ) // IsConnectedDomain (noteLattice m 1 2) D ∧
    (0 : Fin 2 → ℤ) ∈ D ∧ ∀ x ∈ D, 0 ≤ val x}

/-- **Stage 2.** A connected row list of `m - 2k` values starting in row `0`, with `k` cells
under it and `k` over it, is a region of the `m`-note clock with its lowest value at `0`. -/
theorem region_mem {m k : ℕ} [NeZero m] (hk : 2 * k < m) (b : RowLists (m - 1 - 2 * k)) :
    IsConnectedDomain (noteLattice m 1 2) (region m k (extN b.1)) ∧
      (0 : Fin 2 → ℤ) ∈ region m k (extN b.1) ∧ ∀ x ∈ region m k (extN b.1), 0 ≤ val x := by
  have hb0 : extN b.1 0 = 0 := by rw [extN_zero, b.2.1]
  have hc := b.2.2
  rw [rowGraphF_eq, connected_iff_reach] at hc
  obtain ⟨hcard, hinj⟩ := cells_shape_notes (β := rowsOf m k (extN b.1)) hk
  refine ⟨(isConnectedDomain_iff_good (noteHom_one_two_surjective m) _).mpr
    ⟨hcard, (connected_cells_iff _ _).mpr (region_connected hk hb0 hc), hinj⟩, ?_, ?_⟩
  · refine mem_cells.mpr ⟨0, mem_shape.mpr (by unfold InShape; omega), ?_⟩
    have h0 : rowsOf m k (extN b.1) 0 = 0 := by
      by_cases hk0 : k = 0
      · rw [rowsOf_run' (i := 0) (by simp [hk0]) (by omega), hb0]; simp [hk0]
      · rw [rowsOf_low (by omega)]; rfl
    funext i; fin_cases i <;> simp [cell, h0]
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_cells.mp hx
    rw [val_cell]
    have := mem_shape.mp hv
    unfold InShape at this
    omega

/-! ### Stage 3, Part 1: every region has the shape -/

/-- What a region moved to `0` gives on its values `F` and rows `β`. -/
structure Hyp (m : ℕ) (β : ℤ → ℤ) (F : Finset ℤ) : Prop where
  pos : 0 < m
  conn : ((zGraph β).induce (F : Set ℤ)).Connected
  card : F.card = m
  zero : (0 : ℤ) ∈ F
  row0 : β 0 = 0
  nonneg : ∀ v ∈ F, 0 ≤ v
  inj : ∀ v ∈ F, ∀ w ∈ F, (v : ZMod m) = w → v = w
  surj : ∀ z : ZMod m, ∃ v ∈ F, (v : ZMod m) = z

namespace Hyp

variable {m : ℕ} {β : ℤ → ℤ} {F : Finset ℤ} (h : Hyp m β F)
include h

/-- The values spread over less than `2m`: a path from `0` has fewer than `m` steps. -/
theorem le {v : ℤ} (hv : v ∈ F) : v ≤ 2 * m - 2 := by
  have := spread_le h.conn h.zero hv
  rw [h.card] at this
  omega

/-- Two values `m` apart have the same note. -/
theorem excl {t : ℤ} (ht : t ∈ F) (htm : t + m ∈ F) : False := by
  have := h.inj _ ht _ htm (by push_cast; simp)
  have := h.pos
  omega

/-- Below `m`, each value or the value `m` above it is in the region. -/
theorem pair {t : ℤ} (h0 : 0 ≤ t) (h1 : t < m) : t ∈ F ∨ t + m ∈ F := by
  obtain ⟨v, hv, hvt⟩ := h.surj (t : ZMod m)
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hvt
  have := h.nonneg v hv
  have := h.le hv
  rcases eq_of_dvd_small h.pos hvt (by omega) (by omega) with e | e | e
  · right; convert hv using 1; omega
  · left; convert hv using 1; omega
  · omega

/-- **No two missing values in a row** between `0` and a value of the region: the values below
them could not reach the values above, a step moving the value by at most `2`. -/
theorem gap {t : ℤ} (ht : 0 < t) {w : ℤ} (hw : w ∈ F) (htw : t + 1 < w) :
    t ∈ F ∨ t + 1 ∈ F := by
  by_contra hc
  push Not at hc
  have := closed_of_connected h.conn (fun v => v < t) (fun x y _ hy hxy hxt => by
      have hadj : ZAdj β x y := hxy
      have hy1 : y ≠ t := fun e => hc.1 (Finset.mem_coe.mp (e ▸ hy))
      have hy2 : y ≠ t + 1 := fun e => hc.2 (Finset.mem_coe.mp (e ▸ hy))
      unfold ZAdj at hadj
      omega) (Finset.mem_coe.mpr h.zero) (Finset.mem_coe.mpr hw) ht
  omega

/-- **Part 1, the values.** The values of a region moved to `0` are those of the shape, for
some `k` with `2k < m`. -/
theorem exists_shape : ∃ k : ℕ, 2 * k < m ∧ ∀ v, v ∈ F ↔ InShape m k v := by
  have hm := h.pos
  by_cases hall : ∀ t : ℤ, 0 ≤ t → t < m → t ∈ F
  · refine ⟨0, by omega, fun v => ?_⟩
    unfold InShape
    constructor
    · intro hv
      have h0 := h.nonneg v hv
      have := h.le hv
      by_contra hc
      exact h.excl (hall (v - m) (by omega) (by omega)) (by rwa [sub_add_cancel])
    · intro hv
      exact hall v (by omega) (by omega)
  · push Not at hall
    set S := (Finset.Ico (0 : ℤ) m).filter (· ∉ F) with hSdef
    have hS : S.Nonempty := by
      obtain ⟨t, h0, h1, ht⟩ := hall
      exact ⟨t, by simp [S, h0, h1, ht]⟩
    set y := S.max' hS with hydef
    have hyS := S.max'_mem hS
    rw [← hydef] at hyS
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hyS
    have hmax : ∀ t, y < t → t < m → t ∈ F := by
      intro t hyt htm
      by_contra ht
      have : t ≤ y := S.le_max' t (by
        simp only [S, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, htm⟩, ht⟩)
      omega
    have hym : y + m ∈ F := (h.pair hyS.1.1 hyS.1.2).resolve_left hyS.2
    have hy1 : y < m - 1 := by have := h.le hym; omega
    -- from `0` to `y` the values alternate: in, out, in, ...
    have alt : ∀ n : ℕ, (n : ℤ) ≤ y → ((n : ℤ) ∈ F ↔ (n : ℤ) % 2 = 0) := by
      intro n
      induction n with
      | zero => intro _; simp [h.zero]
      | succ n ih =>
        intro hn
        have ih := ih (by omega)
        push_cast
        by_cases hnF : (n : ℤ) ∈ F
        · have hpar := ih.mp hnF
          have hn1 : (n : ℤ) + 1 ∉ F := by
            intro hn1
            by_cases hny : (n : ℤ) + 1 = y
            · exact hyS.2 (hny ▸ hn1)
            · rcases h.gap (t := n + m) (by omega) hym (by omega) with h1 | h1
              · exact h.excl hnF h1
              · exact h.excl hn1 (by convert h1 using 1; ring)
          exact ⟨fun h' => absurd h' hn1, fun h' => by omega⟩
        · have hpar : ¬ (n : ℤ) % 2 = 0 := fun h' => hnF (ih.mpr h')
          have hn0 : 0 < (n : ℤ) := by
            rcases Nat.eq_zero_or_pos n with e | e
            · subst e; exact absurd h.zero (by simpa using hnF)
            · exact_mod_cast e
          have := (h.gap hn0 hym (by omega)).resolve_left hnF
          exact ⟨fun _ => by omega, fun _ => this⟩
    have altZ : ∀ t : ℤ, 0 ≤ t → t ≤ y → (t ∈ F ↔ t % 2 = 0) := by
      intro t h0 h1
      have := alt t.toNat (by rw [Int.toNat_of_nonneg h0]; exact h1)
      rwa [Int.toNat_of_nonneg h0] at this
    have hyodd : y % 2 = 1 := by
      have := (altZ y hyS.1.1 le_rfl).not.mp hyS.2
      omega
    have hk : (((y + 1) / 2).toNat : ℤ) = (y + 1) / 2 := Int.toNat_of_nonneg (by omega)
    refine ⟨((y + 1) / 2).toNat, by omega, fun v => ?_⟩
    unfold InShape
    rw [hk]
    constructor
    · intro hv
      have h0 := h.nonneg v hv
      have hle := h.le hv
      by_cases h1 : v ≤ y
      · have := (altZ v h0 h1).mp hv; omega
      · by_cases h2 : v < m
        · omega
        · have htF : v - m ∉ F := fun ht => h.excl ht (by rwa [sub_add_cancel])
          have hty : v - m ≤ y := by
            by_contra hc
            exact htF (hmax _ (by omega) (by omega))
          have := (altZ (v - m) (by omega) hty).not.mp htF
          omega
    · rintro (⟨h0, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact (altZ v h0 (by omega)).mpr h2
      · exact hmax v (by omega) h2
      · have ht : v - m ∉ F := fun ht => by
          have := (altZ (v - m) (by omega) (by omega)).mp ht
          omega
        have := (h.pair (t := v - m) (by omega) (by omega)).resolve_left ht
        rwa [sub_add_cancel] at this

variable {k : ℕ} (hk : 2 * k < m) (hF : ∀ v, v ∈ F ↔ InShape m k v)
include hk hF

/-- **The column under the run**: each of its cells is one row above the one before, the only
way to join it to the rest. -/
theorem low_chain (j : ℕ) (hj : j < k) : β (2 * j + 2) = β (2 * j) + 1 := by
  by_contra hc
  have hm : (2 * k : ℤ) ∈ F := (hF _).mpr (by unfold InShape; omega)
  have := closed_of_connected h.conn (fun v => v ≤ 2 * j) (fun x y hx hy hxy hxv => by
      have hx' := (hF x).mp (Finset.mem_coe.mp hx)
      have hy' := (hF y).mp (Finset.mem_coe.mp hy)
      have hadj : ZAdj β x y := hxy
      unfold InShape at hx' hy'
      by_contra hyv
      have hd : y - x ≤ 2 := by unfold ZAdj at hadj; omega
      have hx2 : x = 2 * j := by omega
      have hy2 : y = 2 * j + 2 := by omega
      subst hx2 hy2
      unfold ZAdj at hadj
      omega) (Finset.mem_coe.mpr h.zero) (Finset.mem_coe.mpr hm) (by simp)
  omega

/-- **The column over the run**, the same way. -/
theorem high_chain (j : ℕ) (hj : j < k) : β (m + 2 * j + 1) = β (m + 2 * j - 1) + 1 := by
  by_contra hc
  have hm : ((m : ℤ) + 2 * j + 1) ∈ F := (hF _).mpr (by unfold InShape; omega)
  have := closed_of_connected h.conn (fun v => v < m + 2 * j + 1) (fun x y hx hy hxy hxv => by
      have hx' := (hF x).mp (Finset.mem_coe.mp hx)
      have hy' := (hF y).mp (Finset.mem_coe.mp hy)
      have hadj : ZAdj β x y := hxy
      unfold InShape at hx' hy'
      by_contra hyv
      have hd : y - x ≤ 2 := by unfold ZAdj at hadj; omega
      have hx2 : x = m + 2 * j - 1 := by omega
      have hy2 : y = m + 2 * j + 1 := by omega
      subst hx2 hy2
      unfold ZAdj at hadj
      omega) (Finset.mem_coe.mpr h.zero) (Finset.mem_coe.mpr hm) (by omega)
  omega

theorem low_rows (j : ℕ) (hj : j ≤ k) : β (2 * j) = j := by
  induction j with
  | zero => simpa using h.row0
  | succ j ih =>
    have := h.low_chain hk hF j (by omega)
    push_cast
    rw [show 2 * ((j : ℤ) + 1) = 2 * j + 2 by ring, this, ih (by omega)]

theorem high_rows (j : ℕ) (hj : j < k) : β (m + 2 * j + 1) = β (m - 1) + j + 1 := by
  induction j with
  | zero =>
    have := h.high_chain hk hF 0 (by omega)
    simpa using this
  | succ j ih =>
    have := h.high_chain hk hF (j + 1) (by omega)
    push_cast at this ⊢
    rw [show (m : ℤ) + 2 * ((j : ℤ) + 1) + 1 = m + 2 * j + 3 by ring] at ⊢
    rw [show (m : ℤ) + 2 * ((j : ℤ) + 1) + 1 = m + 2 * j + 3 by ring,
      show (m : ℤ) + 2 * ((j : ℤ) + 1) - 1 = m + 2 * j + 1 by ring] at this
    rw [this, ih (by omega)]
    ring

/-- **The run is connected**: a walk of the region between two values of the run can leave it
only into a column, and must come back the same way. -/
theorem run_reach (b : ℕ → ℤ) (hb : ∀ i : ℕ, 2 * k + i < m → b i = β (2 * k + i) - β (2 * k)) :
    ∀ u ≤ m - 1 - 2 * k, Reach b (m - 1 - 2 * k + 1) (m - 1 - 2 * k) u := by
  set r := m - 1 - 2 * k with hr
  let Q : ℤ → Prop := fun v =>
    (∀ i : ℕ, v = 2 * k + i → i ≤ r → Reach b (r + 1) r i) ∧ (v < 2 * k → Reach b (r + 1) r 0)
  have hQ : ∀ x y, x ∈ (F : Set ℤ) → y ∈ (F : Set ℤ) → (zGraph β).Adj x y → Q x → Q y := by
    intro x y hx hy hxy ⟨q1, q2⟩
    have hx' := (hF x).mp (Finset.mem_coe.mp hx)
    have hy' := (hF y).mp (Finset.mem_coe.mp hy)
    have hadj : ZAdj β x y := hxy
    refine ⟨fun i hi hir => ?_, fun hy2 => ?_⟩
    · subst hi
      by_cases hx2 : 2 * k ≤ x ∧ x < m
      · obtain ⟨i', rfl⟩ : ∃ i' : ℕ, x = 2 * k + i' :=
          ⟨(x - 2 * k).toNat, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩
        refine (q1 i' rfl (by omega)).tail ⟨by omega, by omega, ?_⟩
        have e1 := hb i' (by omega)
        have e2 := hb i (by omega)
        unfold RAdj
        unfold ZAdj at hadj
        rw [e1, e2]
        omega
      · unfold InShape at hx' hy'
        unfold ZAdj at hadj
        rcases hx' with hx' | hx' | hx'
        · obtain rfl : i = 0 := by omega
          exact q2 (by omega)
        · exact absurd hx' hx2
        · obtain rfl : i = r := by omega
          exact Relation.ReflTransGen.refl
    · unfold InShape at hx' hy'
      unfold ZAdj at hadj
      by_cases hx2 : x < 2 * k
      · exact q2 hx2
      · exact q1 0 (by omega) (by omega)
  have hstart : (2 * k + r : ℤ) ∈ F := (hF _).mpr (by unfold InShape; omega)
  have hQ0 : Q (2 * k + r) := ⟨fun i hi _ => by
      obtain rfl : i = r := by omega
      exact Relation.ReflTransGen.refl, fun h' => by omega⟩
  intro u hu
  have hv : (2 * k + u : ℤ) ∈ F := (hF _).mpr (by unfold InShape; omega)
  exact (closed_of_connected h.conn Q hQ (Finset.mem_coe.mpr hstart) (Finset.mem_coe.mpr hv)
    hQ0).1 u rfl hu

end Hyp

/-! ### Stage 3: from a region to its row list -/

theorem val_add (x y : Fin 2 → ℤ) : val (x + y) = val x + val y := by
  simp only [val, Pi.add_apply]; ring

theorem val_neg (x : Fin 2 → ℤ) : val (-x) = -val x := by
  simp only [val, Pi.neg_apply]; ring

theorem cell_congr {β β' : ℤ → ℤ} {v : ℤ} (h : β v = β' v) : cell β v = cell β' v := by
  simp [cell, h]

open Classical in
/-- The row of the cell of `D` with value `v`. -/
noncomputable def rowFn (D : Finset (Fin 2 → ℤ)) (v : ℤ) : ℤ :=
  if h : ∃ x ∈ D, val x = v then (Classical.choose h) 1 else 0

theorem rowFn_spec {D : Finset (Fin 2 → ℤ)} (hinj : Set.InjOn val (D : Set (Fin 2 → ℤ)))
    {x : Fin 2 → ℤ} (hx : x ∈ D) : rowFn D (val x) = x 1 := by
  have h : ∃ y ∈ D, val y = val x := ⟨x, hx, rfl⟩
  rw [rowFn, dite_eq_left h]
  have := Classical.choose_spec h
  rw [hinj this.1 hx this.2]

/-- A set of cells with different values is the cells of its values, in their rows. -/
theorem eq_cells {D : Finset (Fin 2 → ℤ)} (hinj : Set.InjOn val (D : Set (Fin 2 → ℤ))) :
    D = cells (rowFn D) (D.image val) := by
  ext x
  rw [mem_cells]
  constructor
  · intro hx
    exact ⟨val x, Finset.mem_image_of_mem _ hx, cell_val x _ (rowFn_spec hinj hx)⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    rw [cell_val y _ (rowFn_spec hinj hy)]
    exact hy

theorem val_injOn {m : ℕ} [NeZero m] (D : NDom m) : Set.InjOn val (D.1 : Set (Fin 2 → ℤ)) := by
  have := ((isConnectedDomain_iff_good (noteHom_one_two_surjective m) _).mp D.2.1).2.2
  exact fun x hx y hy hxy => this hx hy (by rw [noteHom_eq, noteHom_eq, hxy])

theorem hyp_of {m : ℕ} [NeZero m] (D : NDom m) : Hyp m (rowFn D.1) (D.1.image val) := by
  obtain ⟨hD, h0, hnn⟩ := D.2
  obtain ⟨hcard, hconn, hnote⟩ :=
    (isConnectedDomain_iff_good (noteHom_one_two_surjective m) _).mp hD
  have hval := val_injOn D
  have himg : D.1.image (noteHom m 1 2) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hnote, hcard, ZMod.card])
  refine ⟨Nat.pos_of_ne_zero (NeZero.ne m), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← connected_cells_iff, ← eq_cells hval]; exact hconn
  · rw [Finset.card_image_of_injOn hval, hcard]
  · exact Finset.mem_image.mpr ⟨0, h0, by simp [val]⟩
  · have := rowFn_spec hval h0
    simpa [val] using this
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact hnn x hx
  · intro v hv w hw hvw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    rw [hnote hx hy (by rw [noteHom_eq, noteHom_eq, hvw])]
  · intro z
    obtain ⟨x, hx, hxz⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ z)
    exact ⟨val x, Finset.mem_image_of_mem _ hx, by rw [← hxz, noteHom_eq]⟩

/-- **Stage 3, Part 1.** Every region of the `m`-note clock, moved so that its lowest
value is at `0`, is the region of a connected row list of `m - 2k` values with `k` cells under
it and `k` over it. -/
theorem exists_region {m : ℕ} [NeZero m] (D : NDom m) :
    ∃ k : ℕ, ∃ _ : 2 * k < m, ∃ b : RowLists (m - 1 - 2 * k), region m k (extN b.1) = D.1 := by
  have h := hyp_of D
  obtain ⟨k, hk, hF⟩ := h.exists_shape
  set β := rowFn D.1 with hβ
  set F := D.1.image val with hFdef
  set r := m - 1 - 2 * k with hr
  have hβk : β (2 * k) = k := by
    have := h.low_rows hk hF k le_rfl
    simpa using this
  let b : Fin (r + 1) → ℤ := fun i => β (2 * k + (i : ℕ)) - k
  have hbe : ∀ i : ℕ, 2 * k + i < m → extN b i = β (2 * k + i) - β (2 * k) := by
    intro i hi
    rw [extN_of_lt _ (by omega), hβk]
  have hb0 : b 0 = 0 := by simp [b, hβk]
  have hconn : (rowGraphF b).Connected := by
    rw [rowGraphF_eq, connected_iff_reach]
    exact h.run_reach hk hF (extN b) hbe
  refine ⟨k, hk, ⟨b, hb0, hconn⟩, ?_⟩
  have hrows : ∀ v ∈ shape m k, rowsOf m k (extN b) v = β v := by
    intro v hv
    have hv' := mem_shape.mp hv
    unfold InShape at hv'
    rcases hv' with ⟨h0, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, v = 2 * j :=
        ⟨(v / 2).toNat, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩
      rw [rowsOf_low h1, h.low_rows hk hF j (by omega)]
      omega
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, v = 2 * k + i :=
        ⟨(v - 2 * k).toNat, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩
      rw [rowsOf_run (by omega), hbe i (by omega), hβk]
      ring
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, v = m + 2 * j + 1 :=
        ⟨((v - m - 1) / 2).toNat, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩
      rw [rowsOf_high hk (by omega), h.high_rows hk hF j (by omega), ← hr, hbe r (by omega), hβk,
        show (2 * k + r : ℤ) = m - 1 by omega]
      omega
  have hFs : F = shape m k := by
    ext v
    rw [mem_shape, hF]
  calc region m k (extN b) = cells β (shape m k) :=
        Finset.image_congr fun v hv => cell_congr (hrows v hv)
    _ = cells β F := by rw [hFs]
    _ = D.1 := (eq_cells (val_injOn D)).symm

/-! ### The count -/

/-- The values of the region of a row list are its shape. -/
theorem image_val_region (m k : ℕ) (b : ℕ → ℤ) : (region m k b).image val = shape m k := by
  simp [region, cells, Finset.image_image, Function.comp_def]

/-- The shape tells `k`. -/
theorem shape_injective {m k k' : ℕ} (h : shape m k = shape m k') : k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : ((m : ℤ) + 2 * k + 1) ∈ shape m k' := mem_shape.mpr (by unfold InShape; omega)
    rw [← h, mem_shape] at h1
    unfold InShape at h1
    omega
  · have h1 : ((m : ℤ) + 2 * k' + 1) ∈ shape m k := mem_shape.mpr (by unfold InShape; omega)
    rw [h, mem_shape] at h1
    unfold InShape at h1
    omega

/-- The region tells the rows of its run. -/
theorem rows_of_region_eq {m k : ℕ} (_hk : 2 * k < m) {b b' : ℕ → ℤ}
    (h : region m k b = region m k b') {i : ℕ} (hi : 2 * k + i < m) : b i = b' i := by
  have hv : ((2 * k + i : ℕ) : ℤ) ∈ shape m k := mem_shape.mpr (by unfold InShape; omega)
  have hx : cell (rowsOf m k b) (2 * k + i) ∈ region m k b' := by
    rw [← h]; exact mem_cells.mpr ⟨_, by push_cast at hv; exact hv, rfl⟩
  obtain ⟨w, -, hw⟩ := mem_cells.mp hx
  have hval := congrArg val hw
  rw [val_cell, val_cell] at hval
  subst hval
  have := congrFun hw 1
  simp only [cell_apply_one] at this
  rw [rowsOf_run hi, rowsOf_run hi] at this
  omega

/-- From the size `k` of the columns and a row list, the region. -/
noncomputable def toNDom (m : ℕ) [NeZero m]
    (x : Σ k : Fin ((m + 1) / 2), RowLists (m - 1 - 2 * (k : ℕ))) : NDom m :=
  ⟨region m x.1 (extN x.2.1), region_mem (by have := x.1.2; omega) x.2⟩

theorem toNDom_bijective (m : ℕ) [NeZero m] : Function.Bijective (toNDom m) := by
  constructor
  · rintro ⟨k, b⟩ ⟨k', b'⟩ h
    have hreg : region m k (extN b.1) = region m k' (extN b'.1) := congrArg Subtype.val h
    have hk : k = k' := Fin.ext (shape_injective (by
      rw [← image_val_region m k (extN b.1), hreg, image_val_region]))
    subst hk
    have hkm : 2 * (k : ℕ) < m := by have := k.2; omega
    have : b = b' := Subtype.ext (funext fun i => by
      have := rows_of_region_eq hkm hreg (i := i) (by have := i.2; omega)
      rwa [extN_of_lt _ i.2, extN_of_lt _ i.2] at this)
    subst this
    rfl
  · intro D
    obtain ⟨k, hk, b, hb⟩ := exists_region D
    exact ⟨⟨⟨k, by omega⟩, b⟩, Subtype.ext hb⟩

instance (n : ℕ) : Finite (RowLists n) := Finite.of_equiv _ (rowListsEquiv n).symm

/-- **The regions moved to `0` number `I m + I (m - 2) + I (m - 4) + ...`.** -/
theorem card_nDom (m : ℕ) [NeZero m] :
    Nat.card (NDom m) = ∑ k ∈ Finset.range ((m + 1) / 2), runCount (m - 2 * k) := by
  rw [← Nat.card_eq_of_bijective _ (toNDom_bijective m), Nat.card_sigma,
    ← Fin.sum_univ_eq_sum_range (fun k => runCount (m - 2 * k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [card_rowLists]
  congr 1
  have := k.2
  omega

/-! ### Regions up to translation -/

open MusicConjectures.Periodic in
/-- **One region moved to `0` in each class up to translation.** -/
theorem card_gDomClass_eq (m : ℕ) [NeZero m] :
    Nat.card (GDomClass (noteLattice m 1 2)) = Nat.card (NDom m) := by
  set L := noteLattice m 1 2
  let ι : NDom m → GDomClass L := fun D =>
    Quotient.mk (transSetoid L) ⟨(D.1 : Set (Fin 2 → ℤ)), (isConnectedDomain_iff L D.1).mpr D.2.1⟩
  symm
  refine Nat.card_eq_of_bijective ι ⟨fun D D' h => ?_, fun x => ?_⟩
  · obtain ⟨p, hp⟩ := Quotient.exact h
    have hp : (D'.1 : Set (Fin 2 → ℤ)) = p +ᵥ (D.1 : Set (Fin 2 → ℤ)) := hp
    have hpD' : p ∈ D'.1 := by
      have : p ∈ p +ᵥ (D.1 : Set (Fin 2 → ℤ)) := ⟨0, D.2.2.1, add_zero p⟩
      rwa [← hp] at this
    have hnD : -p ∈ D.1 := by
      have : (0 : Fin 2 → ℤ) ∈ p +ᵥ (D.1 : Set (Fin 2 → ℤ)) := by
        rw [← hp]; exact D'.2.2.1
      simpa using Set.mem_vadd_set_iff_neg_vadd_mem.mp this
    have h1 := D'.2.2.2 p hpD'
    have h2 := D.2.2.2 _ hnD
    rw [val_neg] at h2
    have hp0 : p = 0 := val_injOn D' hpD' D'.2.2.1 (by simp [val] at h1 h2 ⊢; omega)
    subst hp0
    rw [zero_vadd, Finset.coe_inj] at hp
    exact Subtype.ext hp.symm
  · induction x using Quotient.inductionOn with
    | h E =>
      have hinj : Set.InjOn (noteHom m 1 2) E.1 := by
        intro x hx y hy hxy
        obtain ⟨d, -, hu⟩ := E.2.1 y
        have h1 := hu x ⟨hx, (exists_smul_eq_iff L x y).mpr (by
          show noteHom m 1 2 (y - x) = 0
          rw [map_sub, hxy, sub_self])⟩
        have h2 := hu y ⟨hy, ⟨1, one_smul _ _⟩⟩
        exact h1.trans h2.symm
      have hfin : E.1.Finite := Set.Finite.of_finite_image (Set.toFinite _) hinj
      obtain ⟨e, he, -⟩ := E.2.1 0
      obtain ⟨c, hc, hcmin⟩ := Finset.exists_min_image hfin.toFinset val
        ⟨e, hfin.mem_toFinset.mpr he.1⟩
      let D := -c +ᵥ hfin.toFinset
      have hDc : (D : Set (Fin 2 → ℤ)) = -c +ᵥ E.1 := by
        simp only [D, Finset.coe_vadd_finset, Set.Finite.coe_toFinset]
      have hD : IsConnectedDomain L D :=
        (isConnectedDomain_iff L D).mp (by rw [hDc]; exact isConnectedDomain_vadd E.2 (-c))
      refine ⟨⟨D, hD, Finset.mem_vadd_finset.mpr ⟨c, hc, neg_add_cancel c⟩, fun x hx => ?_⟩, ?_⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.mp hx
        rw [vadd_eq_add, add_comm, val_add, val_neg]
        have := hcmin y hy
        omega
      · apply Quotient.sound
        refine ⟨c, ?_⟩
        show E.1 = c +ᵥ (D : Set (Fin 2 → ℤ))
        rw [hDc, vadd_neg_vadd]

/-- **Steps 1 and 2: the regions are counted by tribonacci numbers.** On the square grid
whose cell `(a, b)` carries the note `a + 2b` of an `m`-note clock, the connected
fundamental domains up to translation number `I m + I (m - 2) + I (m - 4) + ...`, where
`I = runCount` (`1, 1, 1, 3, 5, 9, 17, 31, ...`, each term the sum of the three before). -/
theorem card_gDomClass (m : ℕ) [NeZero m] :
    Nat.card (Periodic.GDomClass (noteLattice m 1 2)) =
      ∑ k ∈ Finset.range ((m + 1) / 2), runCount (m - 2 * k) := by
  rw [card_gDomClass_eq, card_nDom]

/-- The values of the note, recomputed: 13 regions on 5 notes, 44 on 7, 926 on 12. -/
example : ∑ k ∈ Finset.range ((5 + 1) / 2), runCount (5 - 2 * k) = 13 := by decide
example : ∑ k ∈ Finset.range ((7 + 1) / 2), runCount (7 - 2 * k) = 44 := by decide
example : ∑ k ∈ Finset.range ((12 + 1) / 2), runCount (12 - 2 * k) = 926 := by decide

end MusicConjectures.StepsOneTwo
