module

public import MusicConjectures.Regions.SweepStep

/-!
# Hexagonal pads, steps 1 and 2: the machine accepts exactly the connected words

For a word `w`, its cells (`cellSet w`, rows `rowFnW w`) are connected exactly when the machine
of `HexOneTwo` accepts it, its first cell having the letter of place `0` (`accepts_iff_good`).

The proof is the one of `SweepTrack`, for every window machine: the thirty-state machine of
`HexOneTwo` is such a machine. Its states are windows of the sweep (`sCode`), on the values
with gaps `1`, `2`, `3`: cells touch when their rows differ by the `rise` of their gap
(`tGraph_hexKappa`), and a new cell more than one turn away from a cell of the window stops the
machine, as the key lemma `turn_le` allows (`okSound_hex`). The sweep's letter is the turn from
the last cell, ours the place from where the new cell would touch it: the machine reads the
sweep's letters through `hexLetter`, which knows the gap from its window, and the kernel checks
its thirty states against the sweep's move (`sStep_ok`). A word of `HexOneTwo` read from its
first cell on is a word of the sweep with the same cells, moved by the value of that cell, and
the same rows (`sWord`, `turnF_sWord`, `mem_cellSet_sWord`).

Ours (no source).
-/

@[expose] public section

namespace HexOneTwo

open StepsOneTwo

/-! ### Words that describe a region -/

variable (w : List Letter)

/-- The first cell of `w` has the letter of place `0`. -/
def FirstOK : Prop :=
  ∀ (v : ℕ) (p : Fin 3), w[v]? = some (some p) → (∀ u < v, ¬IsCell w u) → p = 1

/-- The word describes a region: it has a cell, its cells are connected, and its first cell has
the letter of place `0`. -/
def Good : Prop :=
  (cellSet w).Nonempty ∧ ((hGraph (rowFnW w)).induce (cellSet w : Set ℤ)).Connected ∧ FirstOK w

variable {w}

theorem nonneg_of_mem {z : ℤ} (h : z ∈ cellSet w) : 0 ≤ z := (mem_cellSet.1 h).1

/-! ### The hexagonal pads as a sweep -/

/-- Cells `d` values apart touch when their rows differ by `rise d`, for `d` = 1, 2, 3. -/
def hexKappa (d : ℕ) : Option ℤ := if 1 ≤ d ∧ d ≤ 3 then some (rise d) else none

/-- A new cell may be at most one turn from where a cell `d` values before would touch it. -/
def hexOk (d : ℕ) (t : ℤ) : Bool := decide (|t - rise d| ≤ 1)

theorem tGraph_hexKappa (β : ℤ → ℤ) : Regions.Sweep.tGraph hexKappa β = hGraph β := by
  ext v u
  show Regions.Sweep.TAdj hexKappa β v u ↔ HAdj β v u
  unfold Regions.Sweep.TAdj HAdj Step hexKappa
  rcases lt_trichotomy v u with h | rfl | h
  · have e : (((u - v).toNat : ℕ) : ℤ) = u - v := Int.toNat_of_nonneg (by omega)
    constructor
    · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
      · split_ifs at h2 with h3
        · simp only [Option.some.injEq] at h2
          rw [e] at h2
          exact ⟨⟨by omega, by omega, by omega⟩, h2.symm⟩
      · omega
    · rintro ⟨⟨-, -, h3⟩, h4⟩
      left
      refine ⟨h, ?_⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), e, h4]
  · simp
  · have e : (((v - u).toNat : ℕ) : ℤ) = v - u := Int.toNat_of_nonneg (by omega)
    constructor
    · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
      · omega
      · split_ifs at h2 with h3
        · simp only [Option.some.injEq] at h2
          rw [e] at h2
          refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
          rw [show u - v = -(v - u) by ring, rise_neg]
          linarith
    · rintro ⟨⟨-, h2, -⟩, h4⟩
      right
      refine ⟨h, ?_⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), e]
      rw [show u - v = -(v - u) by ring, rise_neg] at h4
      congr 1
      linarith

theorem kappaNear_hex : Regions.Sweep.KappaNear 2 hexKappa := by
  intro d hd
  simp only [hexKappa]
  exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))

theorem okSound_hex (B : ℕ) : Regions.Sweep.OkSound 2 hexKappa hexOk B := by
  intro β F hc _ u hu v hv huv hvu
  rw [tGraph_hexKappa] at hc
  have := turn_le hc hu hv ⟨by omega, by omega, by omega⟩
  simp only [hexOk, decide_eq_true_eq]
  rwa [Int.toNat_of_nonneg (by omega)]

/-! ### The machine as a sweep machine -/

/-- The numbered states as windows of the sweep: the cells of the last three values, with
their rows counted from the last cell and their pieces numbered in order (`none` for the start
and for the dead state). -/
def sCodes : List (Option Regions.Sweep.St) := [
  none,
  some (.win [some (-1, 0), some (-1, 0), some (0, 0)]),
  some (.win [some (-1, 0), some (0, 0), some (0, 0)]),
  some (.win [some (-1, 0), some (0, 0), none]),
  some (.win [some (-1, 0), some (0, 1), none]),
  some (.win [some (-1, 0), none, some (0, 0)]),
  some (.win [some (-2, 0), some (-1, 0), some (0, 1)]),
  some (.win [some (-2, 0), some (-1, 1), some (0, 1)]),
  some (.win [some (-2, 0), some (-1, 1), some (0, 2)]),
  some (.win [some (-2, 0), none, some (0, 1)]),
  some (.win [some (0, 0), some (-1, 1), some (0, 0)]),
  some (.win [some (0, 0), some (-1, 1), some (0, 1)]),
  some (.win [some (0, 0), some (-1, 1), some (0, 2)]),
  some (.win [some (0, 0), some (0, 0), some (0, 0)]),
  some (.win [some (0, 0), some (0, 0), none]),
  some (.win [some (0, 0), some (1, 0), some (0, 1)]),
  some (.win [some (0, 0), some (1, 1), some (0, 0)]),
  some (.win [some (0, 0), some (1, 1), some (0, 2)]),
  some (.win [some (0, 0), none, some (0, 0)]),
  some (.win [some (0, 0), none, some (0, 1)]),
  some (.win [some (0, 0), none, none]),
  some (.win [some (1, 0), some (0, 1), none]),
  some (.win [none, some (-1, 0), some (0, 0)]),
  some (.win [none, some (-1, 0), some (0, 1)]),
  some (.win [none, some (0, 0), some (0, 0)]),
  some (.win [none, some (0, 0), none]),
  some (.win [none, some (1, 0), some (0, 1)]),
  some (.win [none, none, some (0, 0)]),
  some .done,
  none]

/-- The state numbered `i`, as a state of the sweep. -/
def sCode (i : Fin 30) : Option Regions.Sweep.St := sCodes.getD i none

/-- Values from the last cell of a window to the next value (`3` stands for `3` or more). -/
def gapW (i : Fin 30) : ℕ :=
  if Regions.Sweep.pres (sCode i) 2 then 1 else if Regions.Sweep.pres (sCode i) 1 then 2 else 3

/-- The letter of the machine for the sweep's letter `x` (a turn `x - 1` from the last cell),
from the state `i`; `none` when no letter of the machine has that turn. -/
def hexLetter (i : Fin 30) : Regions.Sweep.Letter 4 → Option Letter
  | none => some none
  | some j =>
    let p : ℤ := (j : ℤ) - rowsApart (gapW i)
    if h : 0 ≤ p ∧ p ≤ 2 then some (some ⟨p.toNat, by omega⟩) else none

/-- The machine reading the sweep's letters. -/
def sStep (i : Fin 30) (x : Regions.Sweep.Letter 4) : Fin 30 :=
  if i = 0 then 29 else match hexLetter i x with
    | some y => qstep i y
    | none => 29

/-- **Every move of the machine is the sweep's move** (checked by the kernel). -/
theorem sStep_ok : ∀ (i : Fin 30) (x : Regions.Sweep.Letter 4),
    Regions.Sweep.EquivB 2 (Regions.Sweep.stepS 2 1 hexKappa hexOk (sCode i) x)
      (sCode (sStep i x)) = true := by
  decide +kernel

theorem spec_sStep (i : Fin 30) (x : Regions.Sweep.Letter 4) :
    Regions.Sweep.Spec 2 1 hexKappa hexOk (sCode i) x (sCode (sStep i x)) :=
  Regions.Sweep.spec_of_equiv (Regions.Sweep.spec_stepS _ x) (sStep_ok i x)

theorem sStep_ne_zero : ∀ (i : Fin 30) (x : Regions.Sweep.Letter 4), sStep i x ≠ 0 := by
  decide

/-- Out of the windows, a move does not depend on the letter, only on whether it is a cell. -/
theorem sStep_of_not_win : ∀ i : Fin 30, i ≠ 0 → Regions.Sweep.isWin (sCode i) = false →
    sStep i none = qstep i none ∧ ∀ (j : Fin 4) (p : Fin 3), sStep i (some j) = qstep i (some p) := by
  decide

theorem accepting_iff : ∀ i : Fin 30, i ≠ 0 →
    (acceptQ i = true ↔ Regions.Sweep.Accepting 2 (sCode i)) := by
  unfold Regions.Sweep.Accepting
  decide

theorem qstep_start_none : qstep 0 none = 0 := by decide
theorem qstep_start_one : qstep 0 (some 1) = 27 := by decide
theorem qstep_start_other : ∀ p : Fin 3, p ≠ 1 → qstep 0 (some p) = 29 := by decide
theorem qstep_dead : ∀ x : Letter, qstep 29 x = 29 := by decide

theorem inv_start {B : ℕ} (ws : List (Regions.Sweep.Letter 4)) :
    Regions.Sweep.Inv 2 1 hexKappa B ws 0 (sCode 27) :=
  Regions.Sweep.inv_zero (by decide) (by decide) (by decide)

/-! ### Rows -/

theorem rowAt_succ_of_not {u : ℕ} (h : ¬IsCell w (u + 1)) : rowAt w (u + 1) = rowAt w u := by
  unfold rowAt
  rcases Nat.lt_or_ge (u + 1) w.length with hl | hl
  · have hx : w[u + 1] = none := by
      cases hx : w[u + 1] with
      | none => rfl
      | some p => exact absurd ⟨p, by rw [List.getElem?_eq_getElem hl, hx]⟩ h
    have hlen : (w.take (u + 1)).length = u + 1 := by simp; omega
    have ht : w.take (u + 1 + 1) = w.take (u + 1) ++ [none] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hl, hx]; rfl
    rw [ht, lastCell_append, hlen]
    rfl
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

/-- A cell after the first: its row is the last row, moved by `rowsApart` of the gap and its
place. -/
theorem rowAt_step {k u : ℕ} (hk : IsCell w k) (hku : k ≤ u) {p : Fin 3}
    (hp : w[u + 1]? = some (some p)) :
    ∃ L, k ≤ L ∧ L ≤ u ∧ IsCell w L ∧ (∀ v, L < v → v < u + 1 → ¬IsCell w v) ∧
      rowAt w u = rowAt w L ∧
      rowAt w (u + 1) - rowAt w u = rowsApart (u + 1 - L) + ((p : ℤ) - 1) := by
  have hlt : u + 1 < w.length := IsCell.lt (w := w) ⟨p, hp⟩
  obtain ⟨h1, h2⟩ := lastCell_take w (u + 1) (by omega)
  cases h : lastCell (w.take (u + 1)) with
  | none => exact absurd hk ((h1.1 h) k (by omega))
  | some Lr =>
    obtain ⟨L, r⟩ := Lr
    obtain ⟨hLu, hLc, hgap, rfl⟩ := h2 L r h
    have hkL : k ≤ L := by
      by_contra hc
      exact hgap k (by omega) (by omega) hk
    have hrow : rowAt w u = rowAt w L := by
      have := lastCell_eq_of (l := w) (v := u + 1) (by omega) hLu hLc hgap
      simp only [rowAt, this]; rfl
    refine ⟨L, hkL, by omega, hLc, hgap, hrow, ?_⟩
    rw [rowAt_next hp (by omega) hLc (fun v h1 h2 => hgap v h1 (by omega)), hrow]
    ring

/-! ### The word of the sweep -/

/-- The sweep's letter of the value `k + 1 + v`: none, or its turn from the last cell, plus one. -/
def sLetter (w : List Letter) (k v : ℕ) : Regions.Sweep.Letter 4 :=
  if IsCell w (k + 1 + v) then
    some ⟨(min 3 (max 0 (rowAt w (k + 1 + v) - rowAt w (k + v) + 1))).toNat, by omega⟩
  else none

/-- The word of the sweep for `w` read from its cell `k` on. -/
def sWord (w : List Letter) (k : ℕ) : List (Regions.Sweep.Letter 4) :=
  (List.range (w.length - (k + 1))).map (sLetter w k)

theorem length_sWord (k : ℕ) : (sWord w k).length = w.length - (k + 1) := by simp [sWord]

theorem getElem_sWord {k v : ℕ} (hv : v < (sWord w k).length) :
    (sWord w k)[v] = sLetter w k v := by
  simp [sWord]

theorem isCellS_sWord {k v : ℕ} :
    Regions.Sweep.IsCellS (sWord w k) v ↔ IsCell w (k + 1 + v) := by
  constructor
  · rintro ⟨j, hj⟩
    have hv : v < (sWord w k).length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hj; cases hj
    rw [List.getElem?_eq_getElem hv, getElem_sWord hv, sLetter] at hj
    split_ifs at hj with h
    · exact h
    · cases hj
  · intro h
    have hv : v < (sWord w k).length := by
      have := h.lt; rw [length_sWord]; omega
    simp only [Regions.Sweep.IsCellS, List.getElem?_eq_getElem hv, getElem_sWord hv, sLetter, h,
      ↓reduceIte, Option.some.injEq, exists_eq']

/-- The letters of the sweep have no clamping: the turn from the last cell is `-1` to `2`. -/
theorem off_sLetter {k v : ℕ} (hk : IsCell w k) :
    Regions.Sweep.off 1 (sLetter w k v) = rowAt w (k + 1 + v) - rowAt w (k + v) := by
  unfold sLetter
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    obtain ⟨L, -, hLu, -, -, -, hd⟩ := rowAt_step (u := k + v) hk (by omega)
      (by rw [show k + v + 1 = k + 1 + v by ring]; exact hp)
    rw [show k + v + 1 = k + 1 + v by ring] at hd
    have hr : 0 ≤ rowsApart (k + 1 + v - L) ∧ rowsApart (k + 1 + v - L) ≤ 1 := by
      unfold rowsApart; split_ifs <;> omega
    have hp3 := p.isLt
    simp only [Regions.Sweep.off]
    omega
  · simp only [Regions.Sweep.off]
    have := rowAt_succ_of_not (w := w) (u := k + v)
      (by rw [show k + v + 1 = k + 1 + v by ring]; exact h)
    rw [show k + v + 1 = k + 1 + v by ring] at this
    omega

/-- **The turns of the sweep are the rows**, from the first cell on. -/
theorem turnF_sWord {k : ℕ} (hk : IsCell w k) (h0 : rowAt w k = 0) :
    ∀ v ≤ (sWord w k).length, Regions.Sweep.turnF 1 (sWord w k) v = rowAt w (k + v) := by
  intro v
  induction v with
  | zero => intro _; simp [Regions.Sweep.turnF_zero, h0]
  | succ v ih =>
    intro hv
    rw [Regions.Sweep.turnF_succ _ _ (by omega), ih (by omega), getElem_sWord (by omega),
      off_sLetter hk]
    rw [show k + (v + 1) = k + 1 + v by ring]
    ring

/-- **The cells of the sweep are the cells of `w`, moved by `k`.** -/
theorem mem_cellSet_sWord {k : ℕ} (hk : IsCell w k) (hmin : ∀ u < k, ¬IsCell w u) {z : ℤ} :
    z ∈ Regions.Sweep.cellSet (sWord w k) ↔ z + k ∈ cellSet w := by
  rw [Regions.Sweep.mem_cellSet, mem_cellSet]
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨by omega, by simpa using hk⟩
    · rw [isCellS_sWord] at h2
      refine ⟨by omega, ?_⟩
      convert h2 using 1
      omega
  · rintro ⟨h1, h2⟩
    by_cases hz : z = 0
    · exact Or.inl hz
    · right
      have hkz : k ≤ (z + k).toNat := by
        by_contra hc; exact hmin _ (by omega) h2
      refine ⟨by omega, ?_⟩
      rw [isCellS_sWord]
      convert h2 using 1
      omega

theorem le_length_of_mem {k : ℕ} {z : ℤ} (h : z ∈ Regions.Sweep.cellSet (sWord w k)) :
    z.toNat ≤ (sWord w k).length := by
  rcases Regions.Sweep.mem_cellSet.1 h with rfl | ⟨h1, h2⟩
  · simp
  · have := h2.lt; omega

/-- **The cells of `w` are connected exactly when those of its sweep are.** -/
theorem connected_sWord_iff {k : ℕ} (hk : IsCell w k) (hmin : ∀ u < k, ¬IsCell w u)
    (h0 : rowAt w k = 0) :
    ((Regions.Sweep.tGraph hexKappa (Regions.Sweep.turnZ 1 (sWord w k))).induce
      (Regions.Sweep.cellSet (sWord w k) : Set ℤ)).Connected ↔
      ((hGraph (rowFnW w)).induce (cellSet w : Set ℤ)).Connected := by
  rw [tGraph_hexKappa]
  have hrow : ∀ z ∈ Regions.Sweep.cellSet (sWord w k),
      Regions.Sweep.turnZ 1 (sWord w k) z = rowFnW w (z + k) := by
    intro z hz
    have hz0 := Regions.Sweep.nonneg_of_mem_cellSet hz
    rw [Regions.Sweep.turnZ, turnF_sWord hk h0 _ (le_length_of_mem hz), rowFnW]
    congr 1; omega
  let e : (Regions.Sweep.cellSet (sWord w k) : Set ℤ) ≃ (cellSet w : Set ℤ) :=
    { toFun := fun z => ⟨z.1 + k, (mem_cellSet_sWord hk hmin).1 z.2⟩
      invFun := fun z => ⟨z.1 - k, (mem_cellSet_sWord hk hmin).2 (by simp)⟩
      left_inv := fun z => Subtype.ext (by simp)
      right_inv := fun z => Subtype.ext (by simp) }
  let iso : (hGraph (Regions.Sweep.turnZ 1 (sWord w k))).induce
      (Regions.Sweep.cellSet (sWord w k) : Set ℤ) ≃g
      (hGraph (rowFnW w)).induce (cellSet w : Set ℤ) :=
    { e with
      map_rel_iff' := by
        intro a b
        show HAdj (rowFnW w) (a.1 + k) (b.1 + k) ↔ HAdj (Regions.Sweep.turnZ 1 (sWord w k)) a.1 b.1
        unfold HAdj Step
        rw [← hrow _ a.2, ← hrow _ b.2]
        constructor
        · rintro ⟨⟨h1, h2, h3⟩, h4⟩
          exact ⟨⟨by omega, by omega, by omega⟩, by rw [h4]; congr 1; ring⟩
        · rintro ⟨⟨h1, h2, h3⟩, h4⟩
          exact ⟨⟨by omega, by omega, by omega⟩, by rw [h4]; congr 1; ring⟩ }
  exact iso.connected_iff

/-! ### Following the word -/

theorem evalQ_append_singleton (i : Fin 30) (l : List (Regions.Sweep.Letter 4))
    (x : Regions.Sweep.Letter 4) :
    Regions.Sweep.evalQ sStep i (l ++ [x]) = sStep (Regions.Sweep.evalQ sStep i l) x := by
  simp [Regions.Sweep.evalQ, List.foldl_append]

/-- **The machine reads `w` from its first cell as it reads the sweep's word.** -/
theorem evalQ_sWord {k : ℕ} (hk : IsCell w k) (hmin : ∀ u < k, ¬IsCell w u) :
    ∀ c ≤ (sWord w k).length, Regions.Sweep.evalQ sStep 27 ((sWord w k).take c) =
      qDFA.evalFrom 27 ((w.drop (k + 1)).take c) := by
  set ws := sWord w k
  have hspec := spec_sStep
  have hI := Regions.Sweep.inv_take (B := (Regions.Sweep.cellSet ws).card) (w := ws) spec_sStep
    kappaNear_hex (okSound_hex _) (inv_start ws)
  intro c
  induction c with
  | zero => intro _; rfl
  | succ c ih =>
    intro hc
    have hcl : c < ws.length := by omega
    have hwl : k + 1 + c < w.length := by rw [length_sWord] at hcl; omega
    have htw : ws.take (c + 1) = ws.take c ++ [ws[c]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hcl]; rfl
    have htd : (w.drop (k + 1)).take (c + 1) = (w.drop (k + 1)).take c ++ [w[k + 1 + c]] := by
      rw [List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem (by omega)]; rfl
    rw [htw, htd, evalQ_append_singleton, ih (by omega), DFA.evalFrom_append_singleton]
    show sStep _ ws[c] = qstep _ w[k + 1 + c]
    have hI' := hI c hcl.le
    rw [ih (by omega)] at hI'
    set i := qDFA.evalFrom 27 ((w.drop (k + 1)).take c) with hi
    have hi0 : i ≠ 0 := by
      rw [← ih (by omega)]
      cases c with
      | zero => simp only [List.take_zero, Regions.Sweep.evalQ, List.foldl_nil]; decide
      | succ c =>
        have htw : ws.take (c + 1) = ws.take c ++ [ws[c]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
        rw [htw, evalQ_append_singleton]
        exact sStep_ne_zero _ _
    rw [getElem_sWord hcl]
    by_cases hwin : Regions.Sweep.isWin (sCode i) = true
    · -- a window: the gap of the state is the gap of the word
      rw [Regions.Sweep.inv_of_isWin hwin] at hI'
      obtain ⟨-, hpres, -⟩ := hI'
      have hpres' : ∀ d : ℕ, d ≤ 2 → d ≤ c →
          (Regions.Sweep.pres (sCode i) (2 - d) = true ↔ IsCell w (k + c - d)) := by
        intro d hd hdc
        have := hpres ⟨2 - d, by omega⟩
        simp only [Regions.Sweep.slotVal] at this
        rw [this, Regions.Sweep.mem_Fc, mem_cellSet_sWord hk hmin, mem_cellSet]
        constructor
        · rintro ⟨⟨-, h⟩, -⟩; convert h using 2; omega
        · intro h; exact ⟨⟨by omega, by convert h using 2; omega⟩, by omega⟩
      simp only [sStep, hi0, ↓reduceIte]
      unfold sLetter
      split_ifs with hcell
      · obtain ⟨p, hp⟩ := hcell
        obtain ⟨L, hkL, hLu, hLc, hgap, -, hd⟩ := rowAt_step (u := k + c) hk (by omega)
          (by rw [show k + c + 1 = k + 1 + c by ring]; exact hp)
        rw [show k + c + 1 = k + 1 + c by ring] at hd
        have hrs : rowsApart (gapW i) = rowsApart (k + 1 + c - L) := by
          unfold gapW
          by_cases h2 : L = k + c
          · have hc0 : IsCell w (k + c - 0) := by rw [show k + c - 0 = L by omega]; exact hLc
            rw [ite_eq_left_of_eq_true _ _ (eq_true ((hpres' 0 (by omega) (by omega)).2 hc0))]
            congr 1; omega
          · have hn0 : Regions.Sweep.pres (sCode i) (2 - 0) ≠ true := fun h =>
              hgap (k + c - 0) (by omega) (by omega) ((hpres' 0 (by omega) (by omega)).1 h)
            rw [ite_eq_right_of_eq_false _ _ (eq_false hn0)]
            by_cases h1 : L = k + c - 1 ∧ 1 ≤ c
            · have hc1 : IsCell w (k + c - 1) := by rw [show k + c - 1 = L by omega]; exact hLc
              rw [ite_eq_left_of_eq_true _ _ (eq_true ((hpres' 1 (by omega) h1.2).2 hc1))]
              unfold rowsApart; split_ifs <;> omega
            · rw [ite_eq_right_of_eq_false]
              · unfold rowsApart; split_ifs <;> omega
              · apply eq_false
                intro h
                by_cases hc1 : 1 ≤ c
                · exact hgap (k + c - 1) (by omega) (by omega)
                    ((hpres' 1 (by omega) hc1).1 h)
                · have := hpres ⟨1, by omega⟩
                  simp only at this
                  rw [this, Regions.Sweep.mem_Fc, Regions.Sweep.slotVal] at h
                  have := Regions.Sweep.nonneg_of_mem_cellSet h.1
                  omega
        have hr : 0 ≤ rowsApart (k + 1 + c - L) ∧ rowsApart (k + 1 + c - L) ≤ 1 := by
          unfold rowsApart; split_ifs <;> omega
        have hp3 := p.isLt
        have hwc : w[k + 1 + c] = some p := by
          rw [List.getElem?_eq_getElem hwl] at hp; exact Option.some.inj hp
        rw [hwc]
        simp only [hexLetter, hrs]
        split_ifs with hh
        · dsimp only
          congr 2
          ext
          simp only
          omega
        · exfalso; apply hh; omega
      · have hwc : w[k + 1 + c] = none := by
          cases hx : w[k + 1 + c] with
          | none => rfl
          | some p => exact absurd ⟨p, by rw [List.getElem?_eq_getElem hwl, hx]⟩ hcell
        rw [hwc]
        rfl
    · -- done or dead: only whether there is a cell matters
      obtain ⟨hn, hs⟩ := sStep_of_not_win i hi0 (by simpa using hwin)
      unfold sLetter
      split_ifs with hcell
      · obtain ⟨p, hp⟩ := hcell
        have hwc : w[k + 1 + c] = some p := by
          rw [List.getElem?_eq_getElem hwl] at hp; exact Option.some.inj hp
        rw [hwc]; exact hs _ _
      · have hwc : w[k + 1 + c] = none := by
          cases hx : w[k + 1 + c] with
          | none => rfl
          | some p => exact absurd ⟨p, by rw [List.getElem?_eq_getElem hwl, hx]⟩ hcell
        rw [hwc]; exact hn

theorem evalFrom_start_none : ∀ l : List Letter, (∀ x ∈ l, x = none) → qDFA.evalFrom 0 l = 0
  | [], _ => rfl
  | x :: l, h => by
    rw [DFA.evalFrom_cons, h x List.mem_cons_self]
    exact (congrArg (qDFA.evalFrom · l) qstep_start_none).trans
      (evalFrom_start_none l fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem evalFrom_dead : ∀ l : List Letter, qDFA.evalFrom 29 l = 29
  | [] => rfl
  | x :: l => by
    rw [DFA.evalFrom_cons]
    exact (congrArg (qDFA.evalFrom · l) (qstep_dead x)).trans (evalFrom_dead l)

/-- The machine reads the letters before the first cell, then that cell. -/
theorem eval_split {k : ℕ} (hmin : ∀ u < k, ¬IsCell w u) {p : Fin 3}
    (hp : w[k]? = some (some p)) :
    qDFA.eval w = qDFA.evalFrom (qstep 0 (some p)) (w.drop (k + 1)) := by
  have hkl : k < w.length := IsCell.lt (w := w) ⟨p, hp⟩
  have hw : w = w.take k ++ some p :: w.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k w]
    rw [List.drop_eq_getElem_cons hkl]
    rw [List.getElem?_eq_getElem hkl] at hp
    rw [Option.some.inj hp]
  have hnone : ∀ x ∈ w.take k, x = none := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_take] at hu
    rw [List.getElem_take]
    cases hx : w[u] with
    | none => rfl
    | some q => exact (hmin u (by omega) ⟨q, by rw [List.getElem?_eq_getElem (by omega), hx]⟩).elim
  show qDFA.evalFrom 0 w = _
  conv_lhs => rw [hw]
  rw [DFA.evalFrom_of_append, evalFrom_start_none _ hnone, DFA.evalFrom_cons]
  rfl

/-! ### The machine accepts the regions -/

/-- **The machine accepts exactly the words that describe a region**: a cell, all cells
connected, the first cell with the letter of place `0`. -/
theorem accepts_iff_good (w : List Letter) : qDFA.eval w ∈ qDFA.accept ↔ Good w := by
  show acceptQ (qDFA.eval w) = true ↔ Good w
  by_cases hne : ∃ v, IsCell w v
  · classical
    set k := Nat.find hne
    have hk : IsCell w k := Nat.find_spec hne
    have hmin : ∀ u < k, ¬IsCell w u := fun u hu => Nat.find_min hne hu
    obtain ⟨p, hp⟩ := hk
    have hfirst : ∀ (v : ℕ) (q : Fin 3), w[v]? = some (some q) → (∀ u < v, ¬IsCell w u) →
        v = k ∧ q = p := by
      intro v q hq hv
      have hkv : k ≤ v := by
        by_contra hc; exact hmin v (by omega) ⟨q, hq⟩
      have : v = k := by
        by_contra hc; exact hv k (by omega) ⟨p, hp⟩
      subst this
      rw [hp] at hq
      exact ⟨rfl, (Option.some.inj (Option.some.inj hq)).symm⟩
    rw [eval_split hmin hp]
    by_cases hp1 : p = 1
    · subst hp1
      have h0 : rowAt w k = 0 := rowAt_first hp hmin
      rw [qstep_start_one]
      have hlen : (w.drop (k + 1)).length = (sWord w k).length := by
        rw [length_sWord, List.length_drop]
      have hrun := evalQ_sWord ⟨1, hp⟩ hmin _ le_rfl
      rw [List.take_length, ← hlen, List.take_length] at hrun
      rw [← hrun]
      have hi0 : Regions.Sweep.evalQ sStep 27 (sWord w k) ≠ 0 := by
        cases hws : sWord w k using List.reverseRecOn with
        | nil => decide
        | append_singleton l x _ =>
          rw [Regions.Sweep.evalQ, List.foldl_append]; exact sStep_ne_zero _ _
      rw [accepting_iff _ hi0, Regions.Sweep.accepting_iff_connected spec_sStep kappaNear_hex
        (okSound_hex _) (inv_start _) le_rfl, connected_sWord_iff ⟨1, hp⟩ hmin h0]
      refine ⟨fun h => ⟨⟨k, natCast_mem_cellSet.2 ⟨1, hp⟩⟩, h, fun v q hq hv => ?_⟩,
        fun h => h.2.1⟩
      exact (hfirst v q hq hv).2
    · rw [qstep_start_other p hp1, evalFrom_dead]
      have h29 : acceptQ 29 = false := by decide
      rw [h29]
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨-, -, hf⟩
      exact hp1 (hf k p hp hmin)
  · have hnone : ∀ x ∈ w, x = none := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hx
      cases hx : w[u] with
      | none => rfl
      | some q => exact (hne ⟨u, q, by rw [List.getElem?_eq_getElem hu, hx]⟩).elim
    show acceptQ (qDFA.evalFrom 0 w) = true ↔ _
    rw [evalFrom_start_none w hnone]
    have h0 : acceptQ 0 = false := by decide
    rw [h0]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨⟨z, hz⟩, -⟩
    exact hne ⟨_, (mem_cellSet.1 hz).2⟩

end HexOneTwo
