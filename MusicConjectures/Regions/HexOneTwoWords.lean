module

public import MusicConjectures.Regions.HexOneTwo
public import MusicConjectures.Regions.HexOneTwoCells

/-!
# Hexagonal pads, steps 1 and 2: the cells a word describes

A word of `HexOneTwo` reads the values `0, 1, 2, ...` in turn: `none` for a value with no cell,
`some p` for a cell at place `p - 1` from where it would touch the last cell (`rowsApart`). The
first cell is in row `0`. This file reads the cells back from a word: the values that carry one
(`cellSet`) and their rows (`rowFnW`), with the last cell before each value (`lastCell`).
-/

@[expose] public section

namespace HexOneTwo

/-! ### The last cell read -/

/-- The row of a new cell at value `c` with letter `p`, after the last cell `last`. -/
def nextRow (last : Option (ℕ × ℤ)) (c : ℕ) (p : Fin 3) : ℤ :=
  match last with
  | none => 0
  | some (L, r) => r + rowsApart (c - L) + ((p : ℤ) - 1)

/-- The last cell (value and row) after the letter `x` at value `c`. -/
def upd (last : Option (ℕ × ℤ)) (c : ℕ) : Letter → Option (ℕ × ℤ)
  | none => last
  | some p => some (c, nextRow last c p)

/-- Reading a word from value `c` on, with the last cell `acc`. -/
def lastCellFrom : List Letter → ℕ → Option (ℕ × ℤ) → Option (ℕ × ℤ)
  | [], _, acc => acc
  | x :: t, c, acc => lastCellFrom t (c + 1) (upd acc c x)

/-- The last cell after reading a word. -/
def lastCell (l : List Letter) : Option (ℕ × ℤ) := lastCellFrom l 0 none

theorem lastCellFrom_append (l : List Letter) (x : Letter) :
    ∀ (c : ℕ) (acc : Option (ℕ × ℤ)),
      lastCellFrom (l ++ [x]) c acc = upd (lastCellFrom l c acc) (c + l.length) x := by
  induction l with
  | nil => intro c acc; rfl
  | cons y t ih =>
    intro c acc
    simp only [List.cons_append, lastCellFrom, ih, List.length_cons]
    congr 1; omega

theorem lastCell_append (l : List Letter) (x : Letter) :
    lastCell (l ++ [x]) = upd (lastCell l) l.length x := by
  simp [lastCell, lastCellFrom_append]

/-! ### The cells of a word -/

/-- The value `v` of the word `w` carries a cell. -/
def IsCell (w : List Letter) (v : ℕ) : Prop := ∃ p : Fin 3, w[v]? = some (some p)

instance (w : List Letter) (v : ℕ) : Decidable (IsCell w v) :=
  match h : w[v]? with
  | some (some p) => isTrue ⟨p, h⟩
  | some none => isFalse fun ⟨_, h'⟩ => by rw [h] at h'; cases h'
  | none => isFalse fun ⟨_, h'⟩ => by rw [h] at h'; cases h'

theorem IsCell.lt {w : List Letter} {v : ℕ} (h : IsCell w v) : v < w.length := by
  obtain ⟨p, hp⟩ := h
  by_contra hv
  rw [List.getElem?_eq_none (by omega)] at hp
  cases hp

/-- The row of the cell at value `v`: the row of the last cell after reading up to `v`. -/
def rowAt (w : List Letter) (v : ℕ) : ℤ :=
  ((lastCell (w.take (v + 1))).map Prod.snd).getD 0

/-- The rows of a word, on whole numbers. -/
def rowFnW (w : List Letter) (z : ℤ) : ℤ := rowAt w z.toNat

/-- The values of the cells of a word. -/
def cellSet (w : List Letter) : Finset ℤ :=
  ((Finset.range w.length).filter (IsCell w)).image (Nat.cast : ℕ → ℤ)

theorem mem_cellSet {w : List Letter} {z : ℤ} :
    z ∈ cellSet w ↔ 0 ≤ z ∧ IsCell w z.toNat := by
  simp only [cellSet, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨v, ⟨-, hv⟩, rfl⟩; simpa using hv
  · rintro ⟨h0, hc⟩
    exact ⟨z.toNat, ⟨hc.lt, hc⟩, Int.toNat_of_nonneg h0⟩

theorem natCast_mem_cellSet {w : List Letter} {v : ℕ} : (v : ℤ) ∈ cellSet w ↔ IsCell w v := by
  rw [mem_cellSet]; simp

theorem take_getElem? {w : List Letter} {c v : ℕ} (h : v < c) : (w.take c)[v]? = w[v]? := by
  rw [List.getElem?_take]; simp [h]

theorem isCell_take {w : List Letter} {c v : ℕ} : IsCell (w.take c) v ↔ v < c ∧ IsCell w v := by
  constructor
  · intro h
    have hlt := h.lt
    simp only [List.length_take] at hlt
    obtain ⟨p, hp⟩ := h
    exact ⟨by omega, p, by rwa [take_getElem? (by omega)] at hp⟩
  · rintro ⟨hv, p, hp⟩
    exact ⟨p, by rwa [take_getElem? hv]⟩

/-- **What the last cell is.** After reading `c` letters of `w`, the last cell is the cell of
highest value below `c`, with its row. -/
theorem lastCell_take (w : List Letter) : ∀ c : ℕ, c ≤ w.length →
    (lastCell (w.take c) = none ↔ ∀ v < c, ¬IsCell w v) ∧
    ∀ L r, lastCell (w.take c) = some (L, r) →
      L < c ∧ IsCell w L ∧ (∀ v, L < v → v < c → ¬IsCell w v) ∧ r = rowAt w L := by
  intro c
  induction c with
  | zero => intro _; simp [lastCell, lastCellFrom]
  | succ c ih =>
    intro hc
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have htake : w.take (c + 1) = w.take c ++ [w[c]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    have hlen : (w.take c).length = c := by simp; omega
    rw [htake, lastCell_append, hlen]
    cases hx : w[c] with
    | none =>
      have hnc : ¬IsCell w c := by
        rintro ⟨p, hp⟩; rw [List.getElem?_eq_getElem (by omega), hx] at hp; cases hp
      simp only [upd]
      refine ⟨?_, ?_⟩
      · rw [ih1]
        constructor
        · intro h v hv
          rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
          · exact h v hv
          · exact hnc
        · intro h v hv; exact h v (by omega)
      intro L r hLr
      obtain ⟨h1, h2, h3, h4⟩ := ih2 L r hLr
      refine ⟨by omega, h2, fun v hv1 hv2 => ?_, h4⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv2 with hv2 | rfl
      · exact h3 v hv1 hv2
      · exact hnc
    | some p =>
      have hcc : IsCell w c := ⟨p, by rw [List.getElem?_eq_getElem (by omega), hx]⟩
      simp only [upd, reduceCtorEq, false_iff, not_forall, not_not,
        Option.some.injEq, Prod.mk.injEq]
      refine ⟨⟨c, by omega, hcc⟩, ?_⟩
      rintro L r ⟨rfl, rfl⟩
      refine ⟨by omega, hcc, fun v hv1 hv2 => by omega, ?_⟩
      simp only [rowAt, htake, lastCell_append, hlen, upd, hx]
      rfl

/-- The row of a cell, from the last cell before it. -/
theorem rowAt_cell {w : List Letter} {c : ℕ} {p : Fin 3} (hc : w[c]? = some (some p)) :
    rowAt w c = nextRow (lastCell (w.take c)) c p := by
  have hlt : c < w.length := IsCell.lt (w := w) ⟨p, hc⟩
  have htake : w.take (c + 1) = w.take c ++ [some p] := by
    rw [List.take_add_one, hc]; rfl
  have hlen : (w.take c).length = c := by simp; omega
  simp only [rowAt, htake, lastCell_append, hlen, upd]
  rfl

/-! ### The rows a word gives -/

theorem lastCell_eq_of {l : List Letter} {v L : ℕ} (hv : v ≤ l.length) (hL : L < v)
    (hLc : IsCell l L) (hgap : ∀ u, L < u → u < v → ¬IsCell l u) :
    lastCell (l.take v) = some (L, rowAt l L) := by
  obtain ⟨h1, h2⟩ := lastCell_take l v hv
  cases h : lastCell (l.take v) with
  | none => exact absurd hLc (h1.1 h L hL)
  | some Lr =>
    obtain ⟨L', r'⟩ := Lr
    obtain ⟨hL'v, hL'c, hgap', rfl⟩ := h2 L' r' h
    have : L' = L := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hgap' L hlt hL hLc
      · exact hgap L' hgt hL'v hL'c
    subst this; rfl

theorem rowAt_first {l : List Letter} {v : ℕ} {p : Fin 3} (hv : l[v]? = some (some p))
    (hfirst : ∀ u < v, ¬IsCell l u) : rowAt l v = 0 := by
  have hvl : v < l.length := IsCell.lt (w := l) ⟨p, hv⟩
  rw [rowAt_cell hv, ((lastCell_take l v hvl.le).1).2 hfirst]
  rfl

theorem rowAt_next {l : List Letter} {v : ℕ} {p : Fin 3} (hv : l[v]? = some (some p)) {L : ℕ}
    (hL : L < v) (hLc : IsCell l L) (hgap : ∀ u, L < u → u < v → ¬IsCell l u) :
    rowAt l v = rowAt l L + rowsApart (v - L) + ((p : ℤ) - 1) := by
  have hvl : v < l.length := IsCell.lt (w := l) ⟨p, hv⟩
  rw [rowAt_cell hv, lastCell_eq_of hvl.le hL hLc hgap]
  rfl

end HexOneTwo
