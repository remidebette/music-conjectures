module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import MusicConjectures.Regions.HexWinding
public import MusicConjectures.Regions.StepsOneTwoGrid

/-!
# Hexagonal pads, steps 1 and 2: cells, values and the key lemma

The hexagonal pads (`Regions.Periodic.hexGrid`: the square steps and `±(1, 1)`) whose cell
`(a, b)` carries the note `a + 2b` (`noteLattice m 1 2`). As in `StepsOneTwoGrid`, a cell is its
value `v = a + 2b` and its row `β v` (`StepsOneTwo.cell`); two cells touch when their values are
`1`, `2` or `3` apart and their rows differ by `rise` of that (`hexGrid_adj_cell`). So a region
is a set of values with rows, connected in the graph of values `hGraph β`.

- **The key lemma** (`turn_le`, step 2 of the note `notes/problems/mo-92966.md`, section
  "Hexagonal pads, steps 1 and 2"): in a connected set, two cells whose values are `1`, `2` or
  `3` apart are where touching cells would be, or one turn of `(2, -1)` away. It follows from
  `csum_path` (`HexWinding`) along a path inside the set.
- **Cuts** (`exists_mem_cut`): a connected set of values has a value in every three consecutive
  values between two of its own; so a region of `m` cells whose lowest value is `0` has its
  values below `3 m` (`lt_three_mul`).
-/

@[expose] public section

namespace HexOneTwo

open StepsOneTwo FundamentalDomains NoteGrid Regions.Periodic

/-! ### Values that touch -/

/-- Two values touch, with rows `β`: one step apart, and their rows differ by its `rise`. -/
def HAdj (β : ℤ → ℤ) (v w : ℤ) : Prop := Step v w ∧ β w - β v = rise (w - v)

theorem HAdj.symm {β : ℤ → ℤ} {v w : ℤ} (h : HAdj β v w) : HAdj β w v := by
  refine ⟨by have := h.1; unfold Step at this ⊢; omega, ?_⟩
  rw [show v - w = -(w - v) by ring, rise_neg]
  linarith [h.2]

/-- The graph of values for the rows `β`. -/
def hGraph (β : ℤ → ℤ) : SimpleGraph ℤ where
  Adj := HAdj β
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.1.1 rfl⟩

theorem cell_ne_cell {β : ℤ → ℤ} {v w : ℤ} : cell β v ≠ cell β w ↔ v ≠ w := by
  constructor
  · rintro h rfl; exact h rfl
  · intro h e; exact h (by simpa using congrArg val e)

theorem hexGrid_adj_iff (x y : Fin 2 → ℤ) : hexGrid.Adj x y ↔
    ((y 0 = x 0 + 1 ∧ y 1 = x 1) ∨ (x 0 = y 0 + 1 ∧ x 1 = y 1) ∨
      (y 1 = x 1 + 1 ∧ y 0 = x 0) ∨ (x 1 = y 1 + 1 ∧ x 0 = y 0)) ∨
    (y 0 = x 0 + 1 ∧ y 1 = x 1 + 1) ∨ (x 0 = y 0 + 1 ∧ x 1 = y 1 + 1) := by
  have key : ∀ x y : Fin 2 → ℤ, y = x + ![1, 1] ↔ y 0 = x 0 + 1 ∧ y 1 = x 1 + 1 := by
    intro x y
    constructor
    · rintro rfl; simp
    · intro h; funext i; fin_cases i <;> simp [h.1, h.2]
  rw [hexGrid, SimpleGraph.sup_adj, grid_adj_iff, SimpleGraph.fromRel_adj, key, key]
  constructor
  · rintro (h | ⟨-, h | h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr ⟨fun e => by subst e; omega, Or.inl h⟩
    · exact Or.inr ⟨fun e => by subst e; omega, Or.inr h⟩

/-- **Cells touch as their values and rows do.** -/
theorem hexGrid_adj_cell (β : ℤ → ℤ) (v w : ℤ) :
    hexGrid.Adj (cell β v) (cell β w) ↔ HAdj β v w := by
  rw [hexGrid_adj_iff]
  simp only [cell_apply_zero, cell_apply_one, HAdj, Step, rise]
  constructor
  · intro h; split_ifs <;> omega
  · intro h; split_ifs at h <;> omega

/-- The cells of `F` and the values of `F` make the same graph. -/
noncomputable def hexCellsIso (β : ℤ → ℤ) (F : Finset ℤ) :
    (hGraph β).induce (F : Set ℤ) ≃g hexGrid.induce (cells β F : Set (Fin 2 → ℤ)) where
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
  map_rel_iff' {a b} := hexGrid_adj_cell β a b

theorem hex_connected_cells_iff (β : ℤ → ℤ) (F : Finset ℤ) :
    (hexGrid.induce (cells β F : Set (Fin 2 → ℤ))).Connected ↔
      ((hGraph β).induce (F : Set ℤ)).Connected :=
  (hexCellsIso β F).connected_iff.symm

/-! ### Sums of rises along touching values -/

theorem csum_eq_of_chain {β : ℤ → ℤ} : ∀ {l : List ℤ} {a b : ℤ},
    List.IsChain (HAdj β) l → l.head? = some a → l.getLast? = some b → csum l = β b - β a
  | [], _, _, _, ha, _ => by simp at ha
  | [x], a, b, _, ha, hb => by simp at ha hb; subst ha hb; simp
  | x :: y :: t, a, b, h, ha, hb => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    rw [List.isChain_cons_cons] at h
    have hb' : (y :: t).getLast? = some b := by
      rw [List.getLast?_cons_cons] at hb; exact hb
    rw [csum_cons_cons, csum_eq_of_chain h.2 rfl hb', ← h.1.2]
    ring

theorem eq_cons_append_of {l : List ℤ} {u w : ℤ} (hu : l.head? = some u)
    (hw : l.getLast? = some w) (h3 : 3 ≤ l.length) : ∃ L, L ≠ [] ∧ l = u :: L ++ [w] := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hu
  have ht : t ≠ [] := by rintro rfl; simp at h3
  rw [List.getLast?_cons, List.getLast?_eq_some_getLast ht] at hw
  simp only [Option.getD_some, Option.some.injEq] at hw
  obtain ⟨L, hL⟩ := List.getLast?_eq_some_iff.1 (hw ▸ List.getLast?_eq_some_getLast ht)
  refine ⟨L, ?_, by rw [hL]; rfl⟩
  rintro rfl
  simp [hL] at h3

/-- **The key lemma.** In a connected set of values, two values one step apart have rows that
differ as for touching cells, or by one turn more or less. -/
theorem turn_le {β : ℤ → ℤ} {F : Set ℤ} (hc : ((hGraph β).induce F).Connected) {u w : ℤ}
    (hu : u ∈ F) (hw : w ∈ F) (hs : Step u w) : |β w - β u - rise (w - u)| ≤ 1 := by
  obtain ⟨p⟩ := hc.preconnected ⟨u, hu⟩ ⟨w, hw⟩
  set q := p.toPath with hq
  set l : List ℤ := q.1.support.map Subtype.val with hl
  have hnd : l.Nodup := q.2.support_nodup.map Subtype.val_injective
  have hch : List.IsChain (HAdj β) l := by
    rw [hl, List.isChain_map]
    exact q.1.isChain_adj_support
  have hhead : l.head? = some u := by
    rw [hl, List.head?_map, List.head?_eq_some_head (SimpleGraph.Walk.support_ne_nil _),
      SimpleGraph.Walk.head_support]; rfl
  have hlast : l.getLast? = some w := by
    have hne : q.1.support ≠ [] := SimpleGraph.Walk.support_ne_nil _
    rw [hl, List.getLast?_map, List.getLast?_eq_some_getLast hne,
      SimpleGraph.Walk.getLast_support]
    rfl
  have hsum := csum_eq_of_chain hch hhead hlast
  have hlen : 2 ≤ l.length := by
    rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hhead
    · simp at hhead hlast; subst hhead hlast; exact absurd rfl hs.1
    · simp
  rcases Nat.lt_or_ge l.length 3 with h3 | h3
  · obtain ⟨a, b, hab⟩ : ∃ a b, l = [a, b] := by
      match l, hlen, h3 with
      | [a, b], _, _ => exact ⟨a, b, rfl⟩
    rw [hab] at hhead hlast hsum
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
      List.getLast?_singleton] at hhead hlast
    subst hhead hlast
    rw [csum_cons_cons, csum_singleton, add_zero] at hsum
    rw [← hsum]; simp
  · obtain ⟨L, hL, hl'⟩ := eq_cons_append_of hhead hlast h3
    rw [hl'] at hnd hch hsum
    have := csum_path u w L hL hnd (hch.imp fun _ _ h => h.1) (by unfold Step at hs ⊢; omega)
    rw [hsum] at this
    rw [abs_le]; constructor <;> linarith [this.1, this.2]

/-! ### Cuts -/

/-- A connected set of values with values `a < t ≤ b` has a value in `t, t + 1, t + 2`. -/
theorem exists_mem_cut {β : ℤ → ℤ} {F : Set ℤ} (hc : ((hGraph β).induce F).Connected)
    {a b t : ℤ} (ha : a ∈ F) (hb : b ∈ F) (hat : a < t) (htb : t ≤ b) :
    ∃ v ∈ F, t ≤ v ∧ v ≤ t + 2 := by
  have := closed_of_connected hc (fun x => x < t ∨ ∃ v ∈ F, t ≤ v ∧ v ≤ t + 2)
    (fun x y _ hy hxy hx => by
      rcases hx with hx | hx
      · by_cases hyt : y < t
        · exact Or.inl hyt
        · have : y ≤ x + 3 := hxy.1.2.2
          exact Or.inr ⟨y, hy, by omega, by omega⟩
      · exact Or.inr hx) ha hb (Or.inl hat)
  rcases this with h | h
  · omega
  · exact h

/-- A connected set of `m` values, the lowest `0`, has its values below `3 m`. -/
theorem lt_three_mul {β : ℤ → ℤ} {F : Finset ℤ} (hc : ((hGraph β).induce (F : Set ℤ)).Connected)
    (h0 : (0 : ℤ) ∈ F) {b : ℤ} (hb : b ∈ F) : b < 3 * F.card := by
  by_contra hlt
  push Not at hlt
  have hv : ∀ j : ℕ, j ≤ F.card → ∃ v ∈ F, 3 * (j : ℤ) ≤ v ∧ v ≤ 3 * j + 2 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨0, h0, by simp, by simp⟩
    · exact exists_mem_cut hc (Finset.mem_coe.2 h0) (Finset.mem_coe.2 hb) (by omega) (by omega)
  choose! f hf using hv
  have hinj : Set.InjOn f (Finset.range (F.card + 1) : Set ℕ) := by
    intro i hi j hj hij
    have hi' := hf i (by simp at hi; omega)
    have hj' := hf j (by simp at hj; omega)
    rw [hij] at hi'
    omega
  have := Finset.card_le_card_of_injOn f (fun j hj => (hf j (by simp at hj; omega)).1) hinj
  simp at this

/-- A part `K` of a set `S`, not empty, not all of `S`, that no edge leaves inside `S`: `S` is not
connected. -/
theorem not_connected_of_closed {V : Type*} {G : SimpleGraph V} {S K : Set V}
    (hKS : K ⊆ S) {x y : V} (hx : x ∈ K) (hy : y ∈ S) (hyK : y ∉ K)
    (hK : ∀ a b, a ∈ K → b ∈ S → G.Adj a b → b ∈ K) : ¬(G.induce S).Connected := fun hc =>
  hyK (closed_of_connected hc (· ∈ K) (fun a b _ hb hab ha => hK a b ha hb hab) (hKS hx) hy hx)

end HexOneTwo
