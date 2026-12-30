module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Range
public import Mathlib.Tactic.IntervalCases

/-!
# A 4 × 5 board where a loop can always be switched

A finite lemma of the note `notes/problems/gillibert-fair-traversal.md` ("Many steps in N: every p,
with one class on the line"). A *board* is a grid of `4 × 5` places at two neighbouring levels. A
loop crosses it in `5` rows at the first level and in `4` columns at the second. A *switching* is a
set of places that cuts each row and each column into pairs of neighbours. It drops the edge of each
pair and joins the two levels at each place of the set.

**Theorem** (`exists_closes`). In whatever order and directions the loop runs through the `9` lines,
one of `46` switchings leaves one loop, as counted by `closes`.

The orders are `8! * 2 ^ 8 = 10321920`, up to the start and the direction of the loop. They are not
gone through one by one. Whether a switching leaves one loop depends only on the lines it touches,
and on the order in which the loop meets those. So the lines are put in one at a time, in the order
row, column, row, …, and a partial order is dropped as soon as a switching of the table works for it.
At most `448` partial orders are left at each step and none at the last, after `13562` tests.

The lines are numbered `0, …, 8`: the row `y` is `2 y`, the column `x` is `2 x + 1`. The place
`(x, y)` has the number `c = x + 4 y`, with the end `2 c` in its row and `2 c + 1` in its column.

The table is made by `scripts/fair_pq_board_tree.py`. Ours (no source): the statement and the proof.
-/

@[expose] public section

namespace BoardSwitching

/-- The ends of dropped edges, in the order in which the loop meets them. A switching `W` lists the
ends on each line; `o` lists the lines with their directions. -/
def ends (W : List (List ℕ)) (o : List (ℕ × Bool)) : List ℕ :=
  o.flatMap fun a => if a.2 then W.getD a.1 [] else (W.getD a.1 []).reverse

/-- The other end of the edge between the levels at the same place. -/
def cross (a : ℕ) : ℕ := bif Nat.beq (a % 2) 0 then a + 1 else a - 1

/-- The end to which the loop goes on from `a`. The list `e` of ends is cut in pairs, the dropped
edges. From the first of a pair the loop goes back to the end before it, `z` at the start of the
list; from the second it goes on to the end after it, `h` at the end of the list. -/
def follow (h a : ℕ) : ℕ → List ℕ → ℕ
  | z, b :: c :: l => bif Nat.beq a b then z else bif Nat.beq a c then l.headD h else follow h a c l
  | _, _ => h

/-- Walk the switched loop from the end `a`: cross to the other level, then follow the loop to the
next dropped edge. True if the end `h` comes back after exactly as many crossings as `n`. -/
def walk (e : List ℕ) (h z : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | n + 1, a => match follow h (cross a) z e with
    | b => bif Nat.beq b h then Nat.beq n 0 else walk e h z n b

/-- The switching leaves one loop: the walk makes every crossing before it closes. -/
def closes (W : List (List ℕ)) (o : List (ℕ × Bool)) : Bool :=
  match ends W o with
  | [] => false
  | h :: e => walk (h :: e) h (e.getLastD h) ((e.length + 1) / 2) h

/-- The switchings used when the line `t` is put in. -/
def table : ℕ → List (List (List ℕ))
  | 3 => [
      [[0, 2], [1, 9], [8, 10], [3, 11], [], [], [], [], []]]
  | 4 => [
      [[], [9, 17], [8, 10], [11, 19], [16, 18], [], [], [], []]]
  | 5 => [
      [[], [], [10, 12], [11, 19], [18, 20], [13, 21], [], [], []],
      [[2, 4], [], [10, 12], [3, 11], [], [5, 13], [], [], []]]
  | 6 => [
      [[], [17, 25], [], [19, 27], [16, 18], [], [24, 26], [], []],
      [[], [], [], [19, 27], [18, 20], [21, 29], [26, 28], [], []],
      [[0, 2], [1, 9, 17, 25], [8, 10], [3, 11, 19, 27], [16, 18], [], [24, 26], [], []],
      [[2, 4], [], [10, 12], [3, 11, 19, 27], [18, 20], [5, 13, 21, 29], [26, 28], [], []],
      [[0, 2], [1, 9], [8, 10], [3, 11, 19, 27], [18, 20], [21, 29], [26, 28], [], []],
      [[2, 4], [17, 25], [10, 12], [3, 11, 19, 27], [16, 18], [5, 13], [24, 26], [], []]]
  | 7 => [
      [[], [], [12, 14], [], [20, 22], [13, 21], [], [15, 23], []],
      [[], [], [], [], [20, 22], [21, 29], [28, 30], [23, 31], []],
      [[4, 6], [], [12, 14], [], [], [5, 13], [], [7, 15], []],
      [[], [9, 17], [8, 10], [11, 19], [16, 18, 20, 22], [21, 29], [28, 30], [23, 31], []],
      [[4, 6], [9, 17], [8, 10, 12, 14], [11, 19], [16, 18], [5, 13], [], [7, 15], []],
      [[], [17, 25], [], [19, 27], [16, 18, 20, 22], [21, 29], [24, 26, 28, 30], [23, 31], []],
      [[0, 2, 4, 6], [1, 9], [8, 10, 12, 14], [3, 11], [], [5, 13], [], [7, 15], []],
      [[2, 4], [], [10, 12], [3, 11], [20, 22], [5, 13, 21, 29], [28, 30], [23, 31], []],
      [[4, 6], [], [12, 14], [], [20, 22], [5, 13, 21, 29], [28, 30], [7, 15, 23, 31], []],
      [[4, 6], [], [12, 14], [19, 27], [18, 20], [5, 13, 21, 29], [26, 28], [7, 15], []],
      [[], [17, 25], [12, 14], [19, 27], [16, 18, 20, 22], [13, 21], [24, 26], [15, 23], []],
      [[0, 2], [1, 9], [8, 10, 12, 14], [3, 11], [20, 22], [13, 21], [], [15, 23], []],
      [[0, 2], [1, 9, 17, 25], [8, 10], [3, 11, 19, 27], [16, 18, 20, 22], [21, 29], [24, 26,
        28, 30], [23, 31], []],
      [[4, 6], [17, 25], [12, 14], [19, 27], [16, 18, 20, 22], [5, 13, 21, 29], [24, 26, 28,
        30], [7, 15, 23, 31], []],
      [[0, 2, 4, 6], [1, 9, 17, 25], [8, 10, 12, 14], [3, 11, 19, 27], [16, 18], [5, 13], [24,
        26], [7, 15], []],
      [[0, 2, 4, 6], [1, 9], [8, 10, 12, 14], [3, 11], [20, 22], [5, 13, 21, 29], [28, 30], [7,
        15, 23, 31], []],
      [[], [9, 17], [8, 10, 12, 14], [11, 19], [16, 18, 20, 22], [13, 21], [], [15, 23], []],
      [[0, 2], [1, 9, 17, 25], [8, 10, 12, 14], [3, 11, 19, 27], [16, 18, 20, 22], [13, 21],
        [24, 26], [15, 23], []],
      [[4, 6], [9, 17], [8, 10, 12, 14], [11, 19], [16, 18, 20, 22], [5, 13, 21, 29], [28, 30],
        [7, 15, 23, 31], []],
      [[0, 2], [1, 9], [8, 10], [3, 11], [20, 22], [21, 29], [28, 30], [23, 31], []],
      [[2, 4], [17, 25], [10, 12], [3, 11, 19, 27], [16, 18, 20, 22], [5, 13, 21, 29], [24, 26,
        28, 30], [23, 31], []],
      [[0, 2, 4, 6], [1, 9], [8, 10, 12, 14], [3, 11, 19, 27], [18, 20], [5, 13, 21, 29], [26,
        28], [7, 15], []]]
  | 8 => [
      [[], [25, 33], [], [27, 35], [], [], [24, 26], [], [32, 34]],
      [[], [], [], [], [], [29, 37], [28, 30], [31, 39], [36, 38]],
      [[], [], [], [27, 35], [], [29, 37], [26, 28], [], [34, 36]],
      [[], [25, 33], [10, 12], [11, 19, 27, 35], [18, 20], [13, 21], [24, 26], [], [32, 34]],
      [[], [], [10, 12], [11, 19], [18, 20], [13, 21, 29, 37], [28, 30], [31, 39], [36, 38]],
      [[2, 4], [], [10, 12], [3, 11, 27, 35], [], [5, 13, 29, 37], [26, 28], [], [34, 36]],
      [[0, 2], [1, 9, 25, 33], [8, 10], [3, 11, 27, 35], [], [], [24, 26], [], [32, 34]],
      [[4, 6], [], [12, 14], [], [], [5, 13, 29, 37], [28, 30], [7, 15, 31, 39], [36, 38]],
      [[], [], [10, 12], [11, 19, 27, 35], [18, 20], [13, 21, 29, 37], [26, 28], [], [34, 36]],
      [[], [25, 33], [], [27, 35], [], [29, 37], [24, 26, 28, 30], [31, 39], [32, 34, 36, 38]],
      [[], [17, 25], [], [19, 27], [16, 18], [29, 37], [24, 26, 28, 30], [31, 39], [36, 38]],
      [[], [25, 33], [], [27, 35], [20, 22], [21, 29], [24, 26, 28, 30], [23, 31], [32, 34]],
      [[], [9, 17], [8, 10], [11, 19, 27, 35], [16, 18], [29, 37], [26, 28], [], [34, 36]],
      [[], [], [12, 14], [27, 35], [20, 22], [13, 21, 29, 37], [26, 28], [15, 23], [34, 36]]]
  | _ => []

/-- The ways to put `a` in a list. -/
def inserts {α : Type*} (a : α) : List α → List (List α)
  | [] => [[a]]
  | b :: l => (a :: b :: l) :: (inserts a l).map (b :: ·)

theorem mem_inserts {α : Type*} (a : α) : ∀ u v : List α, u ++ a :: v ∈ inserts a (u ++ v)
  | [], [] => by simp [inserts]
  | [], b :: v => by simp [inserts]
  | b :: u, v => by
    rw [List.cons_append, List.cons_append, inserts]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (mem_inserts a u v))

/-- The orders of the lines after the first in which no switching of the table works, once the lines
`1, …, t` are put in. The first line, in its own direction, is left out. -/
def left : ℕ → List (List (ℕ × Bool))
  | 0 => [[]]
  | t + 1 => (left t).flatMap fun o =>
      (inserts (t + 1, true) o ++ inserts (t + 1, false) o).filter fun o' =>
        !(table (t + 1)).any fun W => closes W ((0, true) :: o')

theorem left_eight : left 8 = [] := by decide +kernel

/-- The list is cut in pairs `a, a + d`. -/
def Pairs (d : ℕ) : List ℕ → Prop
  | [] => True
  | [_] => False
  | a :: b :: l => b = a + d ∧ Pairs d l

instance decidablePairs (d : ℕ) : ∀ l, Decidable (Pairs d l)
  | [] => isTrue trivial
  | [_] => isFalse id
  | a :: b :: l =>
    have := decidablePairs d l
    inferInstanceAs (Decidable (b = a + d ∧ Pairs d l))

/-- A switching of the board: on the row `y` its ends are those of places of this row, cut in pairs of
neighbours, on the column `x` the same, and both levels have the same places, at least `4`. -/
def IsSwitching (W : List (List ℕ)) : Prop :=
  (∀ y < 5, Pairs 2 (W.getD (2 * y) []) ∧ (W.getD (2 * y) []).Nodup ∧
    ∀ a ∈ W.getD (2 * y) [], a % 2 = 0 ∧ a / 2 / 4 = y) ∧
  (∀ x < 4, Pairs 8 (W.getD (2 * x + 1) []) ∧ (W.getD (2 * x + 1) []).Nodup ∧
    ∀ a ∈ W.getD (2 * x + 1) [], a % 2 = 1 ∧ a / 2 % 4 = x ∧ a < 40) ∧
  (∀ c < 20, 2 * c ∈ W.getD (2 * (c / 4)) [] ↔ 2 * c + 1 ∈ W.getD (2 * (c % 4) + 1) []) ∧
    8 ≤ ((List.range 9).map fun l => (W.getD l []).length).sum

instance (W : List (List ℕ)) : Decidable (IsSwitching W) := by
  unfold IsSwitching; infer_instance

theorem isSwitching_of_mem_table : ∀ t < 9, ∀ W ∈ table t, IsSwitching W := by decide +kernel

theorem table_support : ∀ t < 9, ∀ W ∈ table t, ∀ l < 9, t < l → W.getD l [] = [] := by
  decide +kernel

/-- Lines that a switching does not touch do not matter. -/
theorem ends_filter {W : List (List ℕ)} {t : ℕ} : ∀ o : List (ℕ × Bool),
    (∀ a ∈ o, t < a.1 → W.getD a.1 [] = []) → ends W (o.filter fun a => a.1 ≤ t) = ends W o
  | [], _ => rfl
  | a :: o, h => by
    have ih := ends_filter o fun b hb => h b (List.mem_cons_of_mem _ hb)
    unfold ends at ih ⊢
    by_cases h1 : a.1 ≤ t
    · rw [List.filter_cons_of_pos (by simpa using h1), List.flatMap_cons, List.flatMap_cons, ih]
    · rw [List.filter_cons_of_neg (by simpa using h1), List.flatMap_cons, ih,
        h a List.mem_cons_self (by omega)]
      simp

/-- The partial orders of `o`: either a switching of the table works for `o`, or its lines up to `t`
are in a partial order that is left. -/
theorem closes_or_mem_left {o : List (ℕ × Bool)} (hnd : (o.map Prod.fst).Nodup)
    (hmem : ∀ l, l ∈ o.map Prod.fst ↔ 0 < l ∧ l < 9) : ∀ t < 9,
    (∃ s < 9, ∃ W ∈ table s, closes W ((0, true) :: o) = true) ∨
      (o.filter fun a => a.1 ≤ t) ∈ left t
  | 0, _ => by
    right
    rw [List.filter_eq_nil_iff.2 fun a ha => ?_]
    · simp [left]
    · have := (hmem a.1).1 (List.mem_map_of_mem ha)
      simp only [decide_eq_true_eq]; omega
  | t + 1, ht => by
    refine (closes_or_mem_left hnd hmem t (by omega)).elim Or.inl fun ih => ?_
    by_cases hex : ∃ W ∈ table (t + 1), closes W ((0, true) :: o) = true
    · obtain ⟨W, hW, h⟩ := hex
      exact Or.inl ⟨t + 1, ht, W, hW, h⟩
    right
    -- the line `t + 1` in `o`
    obtain ⟨⟨l, s⟩, ha, hl⟩ := List.mem_map.1 ((hmem (t + 1)).2 ⟨by omega, ht⟩)
    obtain rfl : l = t + 1 := hl
    obtain ⟨u, v, rfl⟩ := List.append_of_mem ha
    rw [List.map_append, List.map_cons, List.perm_middle.nodup_iff, List.nodup_cons,
      List.mem_append] at hnd
    have hsame : ∀ w : List (ℕ × Bool), t + 1 ∉ w.map Prod.fst →
        (w.filter fun a => a.1 ≤ t + 1) = w.filter fun a => a.1 ≤ t := fun w hw =>
      List.filter_congr fun a ha => by
        have : a.1 ≠ t + 1 := fun h => hw (h ▸ List.mem_map_of_mem ha)
        simp only [decide_eq_decide]; omega
    have hu := hsame u fun h => hnd.1 (Or.inl h)
    have hv := hsame v fun h => hnd.1 (Or.inr h)
    have hins : ((u ++ (t + 1, s) :: v).filter fun a => a.1 ≤ t + 1) ∈
        inserts (t + 1, s) ((u ++ (t + 1, s) :: v).filter fun a => a.1 ≤ t) := by
      have h1 : ((t + 1, s) :: v).filter (fun a => a.1 ≤ t + 1) =
          (t + 1, s) :: v.filter fun a => a.1 ≤ t := by
        rw [List.filter_cons_of_pos (by simp), hv]
      have h2 : ((t + 1, s) :: v).filter (fun a => a.1 ≤ t) = v.filter fun a => a.1 ≤ t :=
        List.filter_cons_of_neg (by simp)
      rw [List.filter_append, List.filter_append, h1, h2, hu]
      exact mem_inserts _ _ _
    refine List.mem_flatMap.2 ⟨_, ih, List.mem_filter.2 ⟨List.mem_append.2 ?_, ?_⟩⟩
    · cases s
      · exact Or.inr hins
      · exact Or.inl hins
    · rw [Bool.not_eq_true', List.any_eq_false]
      intro W hW h
      refine hex ⟨W, hW, ?_⟩
      have h1 := ends_filter (W := W) (t := t + 1) ((0, true) :: (u ++ (t + 1, s) :: v))
        fun a ha h2 => table_support _ ht W hW a.1 (by
          rcases List.mem_cons.1 ha with rfl | ha
          · omega
          · exact ((hmem a.1).1 (List.mem_map_of_mem ha)).2) h2
      rw [List.filter_cons_of_pos (by simp)] at h1
      unfold closes at h ⊢
      rwa [h1] at h

/-- **A loop through a `4 × 5` board can be switched.** Let a loop run through the row `0` and then
through the `8` other lines of the board, once each, in any order and directions. Then some switching
leaves one loop. -/
theorem exists_closes {o : List (ℕ × Bool)} (hnd : (o.map Prod.fst).Nodup)
    (hmem : ∀ l, l ∈ o.map Prod.fst ↔ 0 < l ∧ l < 9) :
    ∃ W, IsSwitching W ∧ closes W ((0, true) :: o) = true := by
  rcases closes_or_mem_left hnd hmem 8 (by omega) with ⟨t, ht, W, hW, h⟩ | h
  · exact ⟨W, isSwitching_of_mem_table t ht W hW, h⟩
  · rw [left_eight] at h
    exact absurd h List.not_mem_nil

end BoardSwitching
