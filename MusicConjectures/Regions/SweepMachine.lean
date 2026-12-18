module

public import MusicConjectures.Regions.HexOneTwoWords
public import MusicConjectures.Regions.JoinStep

/-!
# Regions read along the values: words, a window machine and what its moves must do

A general form of the sweep of `HexOneTwo`, for one fixed number of notes. Give each cell of a
note grid a whole number, its *value*. Cells of one value differ by a fixed vector `t`; the
*turn* of a cell counts its moves by `t`. Two cells touch only when their values are at most
`n + 1` apart, and then exactly when the difference of their turns is a fixed one for that gap
(`κ`). A set of cells with different values is then a set of values with a turn for each
(`tGraph`).

* **Words** (`Letter`, `cellSet`, `turnF`). A word reads the values `1, 2, ...`; the value `0`
  always has a cell, at turn `0`. Each letter says: no cell, or a cell whose turn is `j - o` from
  the last cell. The turn of the cell of value `v` is the sum of the letters up to `v`.
* **The window machine** (`St`, `Spec`). It keeps the last `n + 1` values: which have a cell, the
  turn of each counted from the last cell, and which are already joined. `Spec` says what each
  move must do; a numbered machine for one grid is checked against it by the kernel, and
  `SweepTrack` proves from `Spec` alone that the machine accepts exactly the connected words.
  The machine may also stop when a new cell is at a turn that `ok` forbids: `ok` must allow
  every turn difference that a connected set of at most `B` cells can have
  (`OkSound`).

This is the method of `HexOneTwo` with exact turns in the window, so that for one fixed number
of notes no winding lemma is needed (`notes/problems/mo-92966.md`, "Steps 4 and 3 by a sweep,
12 notes").
-/

@[expose] public section

namespace Regions.Sweep

open StepsOneTwo HexOneTwo

/-! ### The graph of values -/

/-- Values `v` and `w` with turns `β` touch: their gap is `1` to `n + 1`, and the difference of
their turns is the one of that gap (`κ`). -/
def TAdj (κ : ℕ → Option ℤ) (β : ℤ → ℤ) (v w : ℤ) : Prop :=
  (v < w ∧ κ (w - v).toNat = some (β w - β v)) ∨ (w < v ∧ κ (v - w).toNat = some (β v - β w))

/-- The graph of values for the turns `β`. -/
def tGraph (κ : ℕ → Option ℤ) (β : ℤ → ℤ) : SimpleGraph ℤ where
  Adj := TAdj κ β
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact lt_irrefl _ h.1⟩

/-! ### Words -/

/-- A letter: no cell, or a cell whose turn is `j - o` from the last cell. -/
abbrev Letter (L : ℕ) : Type := Option (Fin L)

variable {L : ℕ}

/-- The change of turn of a letter. -/
def off (o : ℤ) : Letter L → ℤ
  | none => 0
  | some j => (j : ℤ) - o

/-- The turn of the last cell up to value `v`: the sum of the first `v` letters. -/
def turnF (o : ℤ) (w : List (Letter L)) (v : ℕ) : ℤ := ((w.take v).map (off o)).sum

/-- The turns of a word, on whole numbers. -/
def turnZ (o : ℤ) (w : List (Letter L)) (z : ℤ) : ℤ := turnF o w z.toNat

/-- The value `v + 1` has a cell. -/
def IsCellS (w : List (Letter L)) (v : ℕ) : Prop := ∃ j : Fin L, w[v]? = some (some j)

instance (w : List (Letter L)) (v : ℕ) : Decidable (IsCellS w v) :=
  match h : w[v]? with
  | some (some j) => isTrue ⟨j, h⟩
  | some none => isFalse fun ⟨_, h'⟩ => by rw [h] at h'; cases h'
  | none => isFalse fun ⟨_, h'⟩ => by rw [h] at h'; cases h'

theorem IsCellS.lt {w : List (Letter L)} {v : ℕ} (h : IsCellS w v) : v < w.length := by
  obtain ⟨j, hj⟩ := h
  by_contra hle
  rw [List.getElem?_eq_none (by omega)] at hj
  cases hj

/-- The values of the cells of a word: `0`, and `v + 1` for each letter `v` that is a cell. -/
def cellSet (w : List (Letter L)) : Finset ℤ :=
  insert 0 (((Finset.range w.length).filter (IsCellS w)).image fun v : ℕ => ((v + 1 : ℕ) : ℤ))

theorem mem_cellSet {w : List (Letter L)} {z : ℤ} :
    z ∈ cellSet w ↔ z = 0 ∨ (1 ≤ z ∧ IsCellS w (z.toNat - 1)) := by
  simp only [cellSet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro (h | ⟨v, ⟨-, hv⟩, rfl⟩)
    · exact Or.inl h
    · right; refine ⟨by omega, ?_⟩
      simpa using hv
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · right; exact ⟨z.toNat - 1, ⟨h2.lt, h2⟩, by omega⟩

theorem natCast_succ_mem_cellSet {w : List (Letter L)} {v : ℕ} :
    ((v + 1 : ℕ) : ℤ) ∈ cellSet w ↔ IsCellS w v := by
  rw [mem_cellSet]; simp only [Nat.cast_add, Nat.cast_one]
  constructor
  · rintro (h | ⟨-, h⟩)
    · omega
    · simpa using h
  · intro h; right; exact ⟨by omega, by simpa using h⟩

theorem zero_mem_cellSet (w : List (Letter L)) : (0 : ℤ) ∈ cellSet w :=
  Finset.mem_insert_self _ _

theorem nonneg_of_mem_cellSet {w : List (Letter L)} {z : ℤ} (h : z ∈ cellSet w) : 0 ≤ z := by
  rcases mem_cellSet.1 h with h | h <;> omega

theorem turnF_zero (o : ℤ) (w : List (Letter L)) : turnF o w 0 = 0 := by simp [turnF]

theorem turnF_succ (o : ℤ) (w : List (Letter L)) {v : ℕ} (hv : v < w.length) :
    turnF o w (v + 1) = turnF o w v + off o w[v] := by
  unfold turnF
  rw [List.take_add_one, List.getElem?_eq_getElem hv, Option.toList_some, List.map_append,
    List.sum_append]
  simp

/-! ### The window machine -/

/-- A state: a window of `n + 1` values (for each, no cell, or the turn of its cell counted from
the last cell and a label of its piece), or `done` once every cell has left the window, all
joined. The dead state is `none`. -/
inductive St where
  | win (l : List (Option (ℤ × ℕ)))
  | done
  deriving DecidableEq

/-- The window slot `k` has a cell. -/
def pres (s : Option St) (k : ℕ) : Bool :=
  match s with
  | some (.win l) => (l.getD k none).isSome
  | _ => false

/-- The turn of the cell of slot `k`, counted from the last cell. -/
def rowS (s : Option St) (k : ℕ) : ℤ :=
  match s with
  | some (.win l) => ((l.getD k none).map Prod.fst).getD 0
  | _ => 0

/-- The label of the piece of slot `k`. -/
def labS (s : Option St) (k : ℕ) : ℕ :=
  match s with
  | some (.win l) => ((l.getD k none).map Prod.snd).getD 0
  | _ => 0

/-- Slots `k` and `k'` have cells of one piece. -/
def sameS (s : Option St) (k k' : ℕ) : Bool := pres s k && pres s k' && labS s k == labS s k'

/-- The state is a window. -/
def isWin : Option St → Bool
  | some (.win _) => true
  | _ => false

variable (n : ℕ) (o : ℤ) (κ : ℕ → Option ℤ) (ok : ℕ → ℤ → Bool)

/-- A new cell of turn `j - o` (from the last cell) touches the cell of slot `k`. -/
def touchS (s : Option St) (j : Fin L) (k : Fin (n + 1)) : Bool :=
  pres s k && κ (n + 1 - k) == some ((j : ℤ) - o - rowS s k)

/-- The new cell is at an allowed turn from the cell of slot `k`. -/
def okS (s : Option St) (j : Fin L) (k : Fin (n + 1)) : Bool :=
  !pres s k || ok (n + 1 - k) ((j : ℤ) - o - rowS s k)

/-- The piece of slot `k` touches the new cell. -/
def joinedS (s : Option St) (j : Fin L) (k : Fin (n + 1)) : Bool :=
  decide (∃ k' : Fin (n + 1), sameS s k k' = true ∧ touchS n o κ s j k' = true)

/-- The piece of slot `0` has a cell in another slot. -/
def keptS (s : Option St) : Bool :=
  decide (∃ a : Fin n, sameS s 0 a.succ = true)

/-- The new window after one more value, without the slot `0`: the slots `a.succ` move to
`a.castSucc`, with the same cells, turns `d` less and the same pieces. -/
def Shifted (s s' : Option St) (d : ℤ) : Prop :=
  isWin s' = true ∧
  (∀ a : Fin n, pres s' a.castSucc = pres s a.succ) ∧
  (∀ a : Fin n, pres s a.succ = true → rowS s' a.castSucc = rowS s a.succ - d)

/-- What a value with no cell does to a window. -/
def SpecNone (s s' : Option St) : Prop :=
  ((∀ a : Fin n, pres s a.succ = false) → s' = some .done) ∧
  ((∃ a : Fin n, pres s a.succ = true) → (pres s 0 = true → keptS n s = true) →
    Shifted n s s' 0 ∧ pres s' (Fin.last n) = false ∧
    ∀ a b : Fin n, sameS s' a.castSucc b.castSucc = sameS s a.succ b.succ) ∧
  ((∃ a : Fin n, pres s a.succ = true) → pres s 0 = true → keptS n s = false → s' = none)

/-- What a cell of letter `j` does to a window. -/
def SpecSome (s : Option St) (j : Fin L) (s' : Option St) : Prop :=
  ((∃ k : Fin (n + 1), okS n o ok s j k = false) → s' = none) ∧
  ((∀ k : Fin (n + 1), okS n o ok s j k = true) → pres s 0 = true → keptS n s = false →
    joinedS n o κ s j 0 = false → s' = none) ∧
  ((∀ k : Fin (n + 1), okS n o ok s j k = true) →
    (pres s 0 = true → keptS n s = false → joinedS n o κ s j 0 = true) →
    Shifted n s s' ((j : ℤ) - o) ∧ pres s' (Fin.last n) = true ∧ rowS s' (Fin.last n) = 0 ∧
    (∀ a b : Fin n, pres s a.succ = true → pres s b.succ = true →
      sameS s' a.castSucc b.castSucc =
        (sameS s a.succ b.succ || (joinedS n o κ s j a.succ && joinedS n o κ s j b.succ))) ∧
    (∀ a : Fin n, pres s a.succ = true →
      sameS s' a.castSucc (Fin.last n) = joinedS n o κ s j a.succ) ∧
    sameS s' (Fin.last n) (Fin.last n) = true)

/-- **What each move must do.** -/
def Spec (s : Option St) (x : Letter L) (s' : Option St) : Prop :=
  match s, x with
  | none, _ => s' = none
  | some .done, none => s' = some .done
  | some .done, some _ => s' = none
  | some (.win _), none => SpecNone n s s'
  | some (.win l), some j => SpecSome n o κ ok (some (.win l)) j s'

/-- The accepting states: `done`, or a window whose cells are all of one piece. -/
def Accepting (s : Option St) : Prop :=
  s = some .done ∨ (isWin s = true ∧
    ∀ k k' : Fin (n + 1), pres s k = true → pres s k' = true → sameS s k k' = true)

end Regions.Sweep
