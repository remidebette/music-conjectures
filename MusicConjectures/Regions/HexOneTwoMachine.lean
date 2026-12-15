module

public import MusicConjectures.Regions.HexOneTwoWords

/-!
# Hexagonal pads, steps 1 and 2: what the machine's moves do

The moves of the machine of `HexOneTwo`, said in terms a proof can use (`Spec`, checked on the
thirty numbered states by the kernel: `spec_qstep`). A window keeps the last three values; for
each, whether it has a cell, the cell's row (`rowS`, counted from the last cell) and its piece
(`labS`). A new cell touches a cell of the window when it is where a cell touching it would be
(`turnsS` is `0`); it joins the pieces it touches (`joinedS`). The machine stops (the dead state)
when a cell of the window is more than one turn away (`turnsS` beyond `±1`), or when a piece
leaves the window without being joined (`keptS`).
-/

@[expose] public section

namespace HexOneTwo

/-! ### Windows -/

/-- The cell of slot `k` of a state (none unless the state is a window). -/
def slotS : Option St → Fin 3 → Option Cell
  | some (.win c₀ c₁ c₂), k => ![c₀, c₁, c₂] k
  | _, _ => none

/-- The state is a window. -/
def isWin : Option St → Bool
  | some (.win _ _ _) => true
  | _ => false

/-- Slot `k` has a cell. -/
def pres (s : Option St) (k : Fin 3) : Bool := (slotS s k).isSome

/-- The row of the cell of slot `k`. -/
def rowS (s : Option St) (k : Fin 3) : ℤ := ((slotS s k).map Prod.fst).getD 0

/-- The piece of the cell of slot `k`. -/
def labS (s : Option St) (k : Fin 3) : ℕ := ((slotS s k).map Prod.snd).getD 0

/-- Slots `k` and `k'` have cells of one piece. -/
def sameS (s : Option St) (k k' : Fin 3) : Bool := pres s k && pres s k' && labS s k == labS s k'

/-- The slot of the last cell. -/
def lastK (s : Option St) : Fin 3 := if pres s 2 then 2 else if pres s 1 then 1 else 0

/-- The row of a new cell with letter `p`. -/
def rnS (s : Option St) (p : Fin 3) : ℤ :=
  rowS s (lastK s) + rowsApart (3 - (lastK s : ℕ)) + ((p : ℤ) - 1)

/-- How many turns the new cell is from where a cell touching slot `k` would be. -/
def turnsS (s : Option St) (p : Fin 3) (k : Fin 3) : ℤ :=
  rnS s p - rowS s k - rowsApart (3 - (k : ℕ))

/-- The piece of slot `k` touches the new cell. -/
def joinedS (s : Option St) (p : Fin 3) (k : Fin 3) : Bool :=
  decide (∃ t : Fin 3, pres s t = true ∧ turnsS s p t = 0 ∧ sameS s t k = true)

/-- The piece of slot `k` is still in the window without the new value. -/
def keptS (s : Option St) (k : Fin 3) : Bool := sameS s k 1 || sameS s k 2

/-! ### The moves -/

/-- What a move from a window by `none` does. -/
def SpecNone (s s' : Option St) : Prop :=
  (pres s 1 = false ∧ pres s 2 = false → s' = some .done) ∧
  ((pres s 1 = true ∨ pres s 2 = true) → (∀ k, pres s k = true → keptS s k = true) →
    isWin s' = true ∧ (∀ a : Fin 2, pres s' a.castSucc = pres s a.succ) ∧ pres s' 2 = false ∧
    (∀ a b : Fin 2, pres s' a.castSucc = true → pres s' b.castSucc = true →
      rowS s' a.castSucc - rowS s' b.castSucc = rowS s a.succ - rowS s b.succ) ∧
    (∀ a b : Fin 2, sameS s' a.castSucc b.castSucc = sameS s a.succ b.succ)) ∧
  ((pres s 1 = true ∨ pres s 2 = true) → (∃ k, pres s k = true ∧ keptS s k = false) →
    s' = none)

/-- What a move from a window by a cell with letter `p` does. -/
def SpecSome (s : Option St) (p : Fin 3) (s' : Option St) : Prop :=
  ((∃ k, pres s k = true ∧ 1 < |turnsS s p k|) → s' = none) ∧
  ((∀ k, pres s k = true → |turnsS s p k| ≤ 1) →
    (∃ k, pres s k = true ∧ keptS s k = false ∧ joinedS s p k = false) → s' = none) ∧
  ((∀ k, pres s k = true → |turnsS s p k| ≤ 1) →
    (∀ k, pres s k = true → keptS s k = true ∨ joinedS s p k = true) →
    isWin s' = true ∧ (∀ a : Fin 2, pres s' a.castSucc = pres s a.succ) ∧ pres s' 2 = true ∧
    (∀ a : Fin 2, pres s' a.castSucc = true →
      rowS s' a.castSucc - rowS s' 2 = rowS s a.succ - rnS s p) ∧
    (∀ a b : Fin 2, sameS s' a.castSucc b.castSucc =
      (sameS s a.succ b.succ || (pres s a.succ && pres s b.succ && joinedS s p a.succ &&
        joinedS s p b.succ))) ∧
    (∀ a : Fin 2, sameS s' a.castSucc 2 = (pres s a.succ && joinedS s p a.succ)) ∧
    sameS s' 2 2 = true)

/-- What every move does. -/
def Spec (s : Option St) (x : Letter) (s' : Option St) : Prop :=
  match s, x with
  | some .start, none => s' = some .start
  | some .start, some p => (p = 1 → isWin s' = true ∧ pres s' 0 = false ∧ pres s' 1 = false ∧
      pres s' 2 = true) ∧ (p ≠ 1 → s' = none)
  | some .done, none => s' = some .done
  | some .done, some _ => s' = none
  | some (.win _ _ _), none => (∃ k, pres s k = true) ∧ SpecNone s s'
  | some (.win _ _ _), some p => (∃ k, pres s k = true) ∧ SpecSome s p s'
  | none, _ => s' = none

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 200000 in
instance (s s' : Option St) : Decidable (SpecNone s s') := by
  unfold SpecNone; infer_instance

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 200000 in
instance (s : Option St) (p : Fin 3) (s' : Option St) : Decidable (SpecSome s p s') := by
  unfold SpecSome; infer_instance

instance (s : Option St) (x : Letter) (s' : Option St) : Decidable (Spec s x s') := by
  unfold Spec
  split <;> infer_instance

/-- **The moves of the numbered machine do what `Spec` says.** -/
theorem spec_qstep : ∀ (i : Fin 30) (x : Letter), Spec (code i) x (code (qstep i x)) := by
  decide +kernel

end HexOneTwo
