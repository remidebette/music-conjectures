module

public import MusicConjectures.Paths.BoardLoop

/-!
# Iterating `4 × 5` board switches on a Hamiltonian loop

`BoardLoop.lean` switches a single `4 × 5` board inside a loop (given the cyclic order `o` of its
9 lines and the pieces `Q 0, ..., Q (N - 1)` left when cutting at the switching `W`). This file
provides the clean iteration layer needed for `notes/problems/gillibert-fair-traversal.md`
("Many steps in N: every p, with one class on the line"):

1. `table_sorted`: every switching in `BoardSwitching.table` lists the ends on each line in
   strictly increasing order (checked by `decide +kernel`).
2. `loopEdgeSum w L`: symmetric edge sum over the cyclic edges of a loop `L` (consecutive pairs
   plus `(L.getLast, L.head)`).
3. `inCycle L x y`: `{x, y}` is a cyclic edge of `L`.
4. `switch_many_boards`: given a `Nodup` loop `L` and a list of pairwise vertex-disjoint `4 × 5`
   boards whose 9 lines are all traversed as cyclic edges of `L`, we can switch all of them one
   after another, gaining at least `4` cross edges per board while keeping every edge outside the
   boards intact and preserving the exact vertex multiplicities.

Ours (no source): the statements and the proofs.
-/

@[expose] public section

namespace ManyStepsBoards

open Finset LoopSwitch BoardSwitching

/-- Every switching in `BoardSwitching.table` has strictly increasing ends on each line. -/
def IsSorted (W : List (List ℕ)) : Prop :=
  ∀ l < 9, (W.getD l []).Pairwise (· < ·)

instance (W : List (List ℕ)) : Decidable (IsSorted W) := by
  unfold IsSorted; infer_instance

theorem table_sorted : ∀ t < 9, ∀ W ∈ BoardSwitching.table t, IsSorted W := by
  decide +kernel

/-- The symmetric indicator weight of an unordered pair `{u, v}`. -/
def indEdge {V : Type*} [DecidableEq V] (u v x y : V) : ℕ :=
  if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then 1 else 0

theorem indEdge_symm {V : Type*} [DecidableEq V] (u v x y : V) :
    indEdge u v x y = indEdge u v y x := by
  unfold indEdge
  by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  · rw [ite_eq_left h, ite_eq_left (h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)
      (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩))]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (h'.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)
      (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)))]

/-- Cyclic edge sum of a list `L` with head `a` and last `b`. -/
def loopEdgeSum {V : Type*} (w : V → V → ℕ) (L : List V) (a b : V) : ℕ :=
  edgeSum w L + w b a

/-- `L` contains `{x, y}` as a consecutive (or wrap-around) pair. -/
def inCycle {V : Type*} [DecidableEq V] (L : List V) (x y : V) : Prop :=
  ∃ i : ℕ, ∃ hi : i < L.length,
    let j := (i + 1) % L.length
    let hj : j < L.length := Nat.mod_lt _ (by omega)
    (L[i] = x ∧ L[j] = y) ∨ (L[i] = y ∧ L[j] = x)

/-- Rotating a list left by `k` places (for `k ≤ L.length`). -/
def rotList {V : Type*} (L : List V) (k : ℕ) : List V :=
  L.drop k ++ L.take k

lemma rotList_length {V : Type*} (L : List V) (k : ℕ) : (rotList L k).length = L.length := by
  simp [rotList]; omega

lemma rotList_perm {V : Type*} (L : List V) (k : ℕ) : (rotList L k).Perm L := by
  simpa [rotList] using List.perm_append_comm.trans (by rw [List.take_append_drop])

lemma rotList_nodup {V : Type*} {L : List V} (h : L.Nodup) (k : ℕ) : (rotList L k).Nodup :=
  (rotList_perm L k).nodup_iff.2 h

lemma edgeSum_append {V : Type*} (w : V → V → ℕ) :
    ∀ (l₁ l₂ : List V) (x y : V),
      l₁.getLast? = some x → l₂.head? = some y →
        edgeSum w (l₁ ++ l₂) = edgeSum w l₁ + w x y + edgeSum w l₂
  | [], _, _, _, h1, _ => by simp at h1
  | [a], [], _, _, _, h2 => by simp at h2
  | [a], b :: l₂, x, y, h1, h2 => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h1
    simp only [List.head?_cons, Option.some.injEq] at h2
    subst h1; subst h2
    simp [edgeSum]
  | a :: b :: l₁, l₂, x, y, h1, h2 => by
    have h1' : (b :: l₁).getLast? = some x := by simpa using h1
    have ih := edgeSum_append w (b :: l₁) l₂ x y h1' h2
    simp only [List.cons_append] at ih ⊢
    simp only [edgeSum]
    rw [ih]
    ring

lemma edgeSum_rotList {V : Type*} (w : V → V → ℕ) {L : List V} {k : ℕ}
    (hk0 : 0 < k) (hkL : k < L.length) {a b a' b' : V}
    (ha : L.head? = some a) (hb : L.getLast? = some b)
    (ha' : (rotList L k).head? = some a') (hb' : (rotList L k).getLast? = some b') :
    loopEdgeSum w (rotList L k) a' b' = loopEdgeSum w L a b := by
  have hdrop_ne : L.drop k ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have htake_ne : L.take k ≠ [] := by
    intro h; have := congrArg List.length h
    rw [List.length_take, List.length_nil] at this
    omega
  have hdrop_last : (L.drop k).getLast? = L.getLast? := by
    have hsplit : L = L.take k ++ L.drop k := (List.take_append_drop k L).symm
    conv_rhs => rw [hsplit, List.getLast?_append_of_ne_nil _ hdrop_ne]
  have ha_eq : (L.take k).head? = some a := by
    cases L with
    | nil => simp at hkL
    | cons x xs =>
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simpa using ha
  have hb_eq : (L.drop k).getLast? = some b := by rw [hdrop_last, hb]
  have ha'_eq : (L.drop k).head? = some a' := by
    rw [rotList, List.head?_append_of_ne_nil _ hdrop_ne] at ha'; exact ha'
  have hb'_eq : (L.take k).getLast? = some b' := by
    rw [rotList, List.getLast?_append_of_ne_nil _ htake_ne] at hb'; exact hb'
  have hsplit : L = L.take k ++ L.drop k := (List.take_append_drop k L).symm
  have h1 : edgeSum w L = edgeSum w (L.take k) + w b' a' + edgeSum w (L.drop k) := by
    conv_lhs => rw [hsplit]
    exact edgeSum_append w (L.take k) (L.drop k) b' a' hb'_eq ha'_eq
  have h2 : edgeSum w (rotList L k) = edgeSum w (L.drop k) + w b a + edgeSum w (L.take k) :=
    edgeSum_append w (L.drop k) (L.take k) b a hb_eq ha_eq
  unfold loopEdgeSum
  rw [h1, h2]
  ring

lemma loopEdgeSum_reverse {V : Type*} {w : V → V → ℕ} (hw : ∀ x y, w x y = w y x)
    (L : List V) (a b : V) :
    loopEdgeSum w L.reverse b a = loopEdgeSum w L a b := by
  unfold loopEdgeSum
  rw [edgeSum_reverse hw, hw a b]

lemma isChain_append {V : Type*} {R : V → V → Prop} :
    ∀ {l₁ l₂ : List V} {x y : V},
      l₁.IsChain R → l₂.IsChain R → l₁.getLast? = some x → l₂.head? = some y → R x y →
        (l₁ ++ l₂).IsChain R
  | [], _, _, _, _, _, h1, _, _ => by simp at h1
  | [a], [], _, _, _, _, _, h2, _ => by simp at h2
  | [a], b :: l₂, x, y, _, hc2, h1, h2, hxy => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h1
    simp only [List.head?_cons, Option.some.injEq] at h2
    subst h1; subst h2
    exact List.IsChain.cons_cons hxy hc2
  | a :: b :: l₁, l₂, x, y, hc1, hc2, h1, h2, hxy => by
    rw [List.isChain_cons_cons] at hc1
    rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
    exact ⟨hc1.1, isChain_append hc1.2 hc2 (by simpa using h1) h2 hxy⟩

lemma isChain_rotList {V : Type*} {R : V → V → Prop} {L : List V} {k : ℕ}
    (hk0 : 0 < k) (hkL : k < L.length) {a b : V}
    (hc : L.IsChain R) (ha : L.head? = some a) (hb : L.getLast? = some b) (hba : R b a) :
    (rotList L k).IsChain R := by
  have h1 : (L.drop k).IsChain R := hc.drop k
  have h2 : (L.take k).IsChain R := hc.take k
  have ha_eq : (L.take k).head? = some a := by
    cases L with
    | nil => simp at hkL
    | cons x xs =>
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simpa using ha
  have hdrop_ne : L.drop k ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hb_eq : (L.drop k).getLast? = some b := by
    have hsplit : L = L.take k ++ L.drop k := (List.take_append_drop k L).symm
    have hlast : (L.drop k).getLast? = L.getLast? := by
      conv_rhs => rw [hsplit, List.getLast?_append_of_ne_nil _ hdrop_ne]
    rw [hlast, hb]
  exact isChain_append h1 h2 hb_eq ha_eq hba

/-- The `9` lines of a `4 × 5` board embedded by `v : ℕ → V`. -/
def boardLine {V : Type*} (v : ℕ → V) (l : ℕ) : List V :=
  if l % 2 = 0 then
    let y := l / 2
    [v (8 * y), v (8 * y + 2), v (8 * y + 4), v (8 * y + 6)]
  else
    let x := l / 2
    [v (2 * x + 1), v (2 * x + 9), v (2 * x + 17), v (2 * x + 25), v (2 * x + 33)]

lemma boardLine_ends {l : ℕ} (hl : l < 9) :
    if l % 2 = 0 then
      (∀ a ∈ [8 * (l / 2), 8 * (l / 2) + 2, 8 * (l / 2) + 4, 8 * (l / 2) + 6], a < 40)
    else
      (∀ a ∈ [2 * (l / 2) + 1, 2 * (l / 2) + 9, 2 * (l / 2) + 17,
        2 * (l / 2) + 25, 2 * (l / 2) + 33], a < 40) := by
  split_ifs <;> intro a ha <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha <;> omega

/-- The ends index list of line `l < 9` of a `4 × 5` board. -/
def lineEnds (l : ℕ) : List ℕ :=
  if l % 2 = 0 then
    let y := l / 2
    [8 * y, 8 * y + 2, 8 * y + 4, 8 * y + 6]
  else
    let x := l / 2
    [2 * x + 1, 2 * x + 9, 2 * x + 17, 2 * x + 25, 2 * x + 33]

lemma boardLine_eq_map {V : Type*} (v : ℕ → V) (l : ℕ) :
    boardLine v l = (lineEnds l).map v := by
  unfold boardLine lineEnds; split_ifs <;> rfl

/-- The symmetric relation of the `20` cross edges of board `v`. -/
def isBoardCross {V : Type*} (v : ℕ → V) (x y : V) : Prop :=
  ∃ c < 20, (x = v (2 * c) ∧ y = v (2 * c + 1)) ∨ (x = v (2 * c + 1) ∧ y = v (2 * c))

lemma isBoardCross_symm {V : Type*} (v : ℕ → V) (x y : V) :
    isBoardCross v x y → isBoardCross v y x := by
  rintro ⟨c, hc, h | h⟩
  · exact ⟨c, hc, Or.inr ⟨h.2, h.1⟩⟩
  · exact ⟨c, hc, Or.inl ⟨h.2, h.1⟩⟩

/-- Every consecutive pair in a `4 × 5` board's line `l`. -/
def isBoardLineEdge {V : Type*} (v : ℕ → V) (x y : V) : Prop :=
  ∃ l < 9, ∃ i, ∃ hi : i + 1 < (lineEnds l).length,
    let a := (lineEnds l)[i]
    let b := (lineEnds l)[i + 1]
    (x = v a ∧ y = v b) ∨ (x = v b ∧ y = v a)

lemma isBoardLineEdge_symm {V : Type*} (v : ℕ → V) (x y : V) :
    isBoardLineEdge v x y → isBoardLineEdge v y x := by
  rintro ⟨l, hl, i, hi, h | h⟩
  · exact ⟨l, hl, i, hi, Or.inr ⟨h.2, h.1⟩⟩
  · exact ⟨l, hl, i, hi, Or.inl ⟨h.2, h.1⟩⟩

/-- The `40` vertices of a board `v` as a `Finset`. -/
def boardVerts {V : Type*} [DecidableEq V] (v : ℕ → V) : Finset V :=
  (Finset.range 40).image v

/-- A board `v : ℕ → V` is *intact* in a loop `(L, a, b)` if its `40` vertices are distinct and
every line edge of `v` appears in `L`. -/
structure BoardIntact {V : Type*} [DecidableEq V] (v : ℕ → V) (L : List V) : Prop where
  inj : ∀ i < 40, ∀ j < 40, v i = v j → i = j
  lines : ∀ l < 9, ∀ i, ∀ (hi : i + 1 < (lineEnds l).length),
    inCycle L (v (lineEnds l)[i]) (v (lineEnds l)[i + 1])

/-- **A loop edge-count formula** for a `Nodup` list `L`: `edgeSum (indEdge x y) L` counts how
many consecutive pairs of `L` equal `(x, y)` or `(y, x)`. -/
lemma edgeSum_indEdge_eq_zero {V : Type*} [DecidableEq V] {x y : V} :
    ∀ {L : List V},
      (∀ i (hi : i + 1 < L.length), ¬ ((L[i] = x ∧ L[i + 1] = y) ∨ (L[i] = y ∧ L[i + 1] = x))) →
        edgeSum (indEdge x y) L = 0
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: L, h => by
    have h0 : ¬ ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) := h 0 (by simp)
    have hrest : edgeSum (indEdge x y) (b :: L) = 0 :=
      edgeSum_indEdge_eq_zero fun i hi => h (i + 1) (by simpa using hi)
    simp only [edgeSum, indEdge, ite_eq_right h0, hrest, zero_add]

lemma edgeSum_indEdge_pos_of_adj {V : Type*} [DecidableEq V] {x y : V} :
    ∀ {L : List V} {i : ℕ} (hi : i + 1 < L.length),
      ((L[i] = x ∧ L[i + 1] = y) ∨ (L[i] = y ∧ L[i + 1] = x)) →
        1 ≤ edgeSum (indEdge x y) L
  | [], _, hi, _ => by simp at hi
  | [_], _, hi, _ => by simp at hi
  | a :: b :: L, 0, _, h => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h
    simp only [edgeSum, indEdge, ite_eq_left h]
    omega
  | a :: b :: L, i + 1, hi, h => by
    have ih := edgeSum_indEdge_pos_of_adj (L := b :: L) (i := i) (by simpa using hi) h
    simp only [edgeSum]
    omega

lemma inCycle_iff_loopEdgeSum_pos {V : Type*} [DecidableEq V] {L : List V} {a b x y : V}
    (ha : L.head? = some a) (hb : L.getLast? = some b) :
    inCycle L x y ↔ 1 ≤ loopEdgeSum (indEdge x y) L a b := by
  constructor
  · rintro ⟨i, hi, h⟩
    unfold loopEdgeSum
    by_cases hlast : i + 1 < L.length
    · have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hlast
      simp only [hmod] at h
      have := edgeSum_indEdge_pos_of_adj hlast h
      omega
    · have hi_eq : i = L.length - 1 := by omega
      have hmod : (i + 1) % L.length = 0 := by
        rw [show i + 1 = L.length by omega, Nat.mod_self]
      have hL0 : L[0]'(by omega) = a := by
        cases L with
        | nil => simp at hi
        | cons u us => simp only [List.head?_cons, Option.some.injEq] at ha; simpa using ha
      have hLi : L[i] = b := by
        rw [List.getLast?_eq_some_getLast (by intro h0; simp [h0] at hi)] at hb
        simp only [Option.some.injEq, List.getLast_eq_getElem] at hb
        simpa [hi_eq] using hb
      simp only [hmod, hL0, hLi] at h
      have hba : indEdge x y b a = 1 := by
        unfold indEdge
        rw [ite_eq_left (h.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1, h2⟩) (fun ⟨h1, h2⟩ => Or.inr ⟨h1, h2⟩))]
      omega
  · intro hpos
    unfold loopEdgeSum at hpos
    by_cases hba : indEdge x y b a = 1
    · have hLlen : 0 < L.length := by
        cases L with
        | nil => simp at ha
        | cons _ _ => simp
      refine ⟨L.length - 1, by omega, ?_⟩
      have hmod : (L.length - 1 + 1) % L.length = 0 := by
        rw [show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
      have hL0 : L[0]'hLlen = a := by
        cases L with
        | nil => simp at hLlen
        | cons u us => simp only [List.head?_cons, Option.some.injEq] at ha; simpa using ha
      have hLi : L[L.length - 1]'(by omega) = b := by
        rw [List.getLast?_eq_some_getLast (by intro h0; simp [h0] at hLlen)] at hb
        simp only [Option.some.injEq, List.getLast_eq_getElem] at hb
        exact hb
      unfold indEdge at hba
      split_ifs at hba with hcond
      · simpa only [hmod, hL0, hLi] using hcond
    · have hba0 : indEdge x y b a = 0 := by
        unfold indEdge at hba ⊢; split_ifs at hba ⊢ <;> omega
      have hsum_pos : 1 ≤ edgeSum (indEdge x y) L := by omega
      by_contra hno
      have h0 : edgeSum (indEdge x y) L = 0 := edgeSum_indEdge_eq_zero fun i hi h => by
        exact hno ⟨i, by omega, by simpa [Nat.mod_eq_of_lt hi] using h⟩
      omega

/-- A contiguous slice of `L` from index `i` to index `j` inclusive (`i ≤ j < L.length`). -/
def slice {V : Type*} (L : List V) (i j : ℕ) : List V :=
  (L.drop i).take (j - i + 1)

lemma slice_length {V : Type*} {L : List V} {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) :
    (slice L i j).length = j - i + 1 := by
  simp only [slice, List.length_take, List.length_drop]
  omega

lemma slice_ne_nil {V : Type*} {L : List V} {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) :
    slice L i j ≠ [] := by
  intro h; have := congrArg List.length h; rw [slice_length hij hj] at this; simp at this

lemma slice_head? {V : Type*} {L : List V} {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) :
    (slice L i j).head? = some (L[i]'(by omega)) := by
  rw [List.head?_eq_some_head (slice_ne_nil hij hj), List.head_eq_getElem]
  simp only [slice, List.getElem_take, List.getElem_drop, add_zero]

lemma slice_getLast? {V : Type*} {L : List V} {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) :
    (slice L i j).getLast? = some (L[j]'hj) := by
  rw [List.getLast?_eq_some_getLast (slice_ne_nil hij hj), List.getLast_eq_getElem]
  have hlen : (slice L i j).length = j - i + 1 := slice_length hij hj
  simp only [slice, List.getElem_take, List.getElem_drop]
  congr 2; rw [show (List.take (j - i + 1) (List.drop i L)).length = j - i + 1 from hlen]; omega

lemma slice_isChain {V : Type*} {R : V → V → Prop} {L : List V} (h : L.IsChain R) (i j : ℕ) :
    (slice L i j).IsChain R :=
  (h.drop i).take (j - i + 1)

lemma slice_append_slice {V : Type*} {L : List V} {i m j : ℕ} (him : i ≤ m) (hmj : m < j) :
    slice L i m ++ slice L (m + 1) j = slice L i j := by
  simp only [slice]
  have h1 : L.drop (m + 1) = (L.drop i).drop (m - i + 1) := by
    rw [List.drop_drop]; congr 1; omega
  rw [h1]
  have h2 : j - (m + 1) + 1 = (j - i + 1) - (m - i + 1) := by omega
  rw [h2, ← List.take_add]
  congr 1; omega

/-- Splitting a list `L` into `N` contiguous slices `Q k = slice L (lo k) (hi k)` where
`lo 0 = 0`, `hi k + 1 = lo (k + 1)`, `hi (N - 1) + 1 = L.length`. -/
lemma sum_count_slices {V : Type*} [DecidableEq V] {L : List V} :
    ∀ (N : ℕ) (lo hi : ℕ → ℕ),
      0 < N →
      lo 0 = 0 →
      (∀ k < N, lo k ≤ hi k) →
      (∀ k, k + 1 < N → hi k + 1 = lo (k + 1)) →
      hi (N - 1) + 1 = L.length →
      ∀ x : V, ∑ k ∈ range N, (slice L (lo k) (hi k)).count x = L.count x
  | 0, _, _, hN, _, _, _, _, _ => by omega
  | 1, lo, hi, _, h0, hle, _, hlast, x => by
    simp only [range_one, sum_singleton]
    have heq : slice L (lo 0) (hi 0) = L := by
      simp only [slice, h0, List.drop_zero, show hi 0 - 0 + 1 = L.length by simpa using hlast,
        List.take_length]
    rw [heq]
  | n + 2, lo, hi, _, h0, hle, hstep, hlast, x => by
    -- Collapse the first two slices into `slice L 0 (hi 1)` by induction.
    let lo' : ℕ → ℕ := fun k => if k = 0 then 0 else lo (k + 1)
    let hi' : ℕ → ℕ := fun k => hi (k + 1)
    have hmerge : slice L (lo 0) (hi 0) ++ slice L (lo 1) (hi 1) = slice L (lo' 0) (hi' 0) := by
      have hs : lo 1 = hi 0 + 1 := (hstep 0 (by omega)).symm
      rw [h0, hs, show lo' 0 = 0 by simp [lo'], show hi' 0 = hi 1 by simp [hi']]
      exact slice_append_slice (by have := hle 0 (by omega); omega)
        (by have := hle 1 (by omega); omega)
    have ih := sum_count_slices (n + 1) lo' hi' (by omega) (by simp [lo'])
      (fun k hk => by
        cases k with
        | zero => simp [lo', hi']
        | succ k => simp [lo', hi']; exact hle (k + 2) (by omega))
      (fun k hk => by simp [lo', hi']; exact hstep (k + 1) (by omega))
      (by simpa [hi'] using hlast) x
    rw [sum_range_succ', sum_range_succ']
    have hrest : ∑ k ∈ range n, (slice L (lo (k + 1 + 1)) (hi (k + 1 + 1))).count x =
        ∑ k ∈ range n, (slice L (lo' (k + 1)) (hi' (k + 1))).count x :=
      sum_congr rfl fun k _ => by simp [lo', hi']
    rw [sum_range_succ'] at ih
    have hcnt : (slice L (lo 0) (hi 0)).count x + (slice L (lo (0 + 1)) (hi (0 + 1))).count x =
        (slice L (lo' 0) (hi' 0)).count x := by
      rw [← List.count_append, hmerge]
    omega

/-- Monotonicity helper: if `lo k ≤ hi k`, `hi k + 1 = lo (k + 1)`, and `hi (N - 1) + 1 = len`,
then every `hi k < len`. -/
lemma slices_hi_lt {N len : ℕ} {lo hi : ℕ → ℕ}
    (hle : ∀ k < N, lo k ≤ hi k)
    (hstep : ∀ k, k + 1 < N → hi k + 1 = lo (k + 1))
    (hlast : hi (N - 1) + 1 = len) :
    ∀ k < N, hi k < len := by
  have hmono : ∀ d k, k + d < N → hi k ≤ hi (k + d) := by
    intro d
    induction d with
    | zero => intro k _; simp
    | succ d ih =>
      intro k hk
      have h1 := ih k (by omega)
      have h2 := hstep (k + d) (by omega)
      have h3 := hle (k + d + 1) (by omega)
      have h4 : k + (d + 1) = k + d + 1 := by omega
      rw [h4]; omega
  intro k hk
  have := hmono (N - 1 - k) k (by omega)
  rw [show k + (N - 1 - k) = N - 1 by omega] at this
  omega

/-- Edge sum over `N` contiguous slices plus the `N - 1` cut edges equals `edgeSum w L`. -/
lemma sum_edgeSum_slices {V : Type*} (w : V → V → ℕ) (dflt : V) {L : List V} :
    ∀ (N : ℕ) (lo hi : ℕ → ℕ),
      0 < N →
      lo 0 = 0 →
      (∀ k < N, lo k ≤ hi k) →
      (∀ k, k + 1 < N → hi k + 1 = lo (k + 1)) →
      hi (N - 1) + 1 = L.length →
      (∑ k ∈ range N, edgeSum w (slice L (lo k) (hi k))) +
        ∑ k ∈ range (N - 1), w (L.getD (hi k) dflt) (L.getD (lo (k + 1)) dflt)
        = edgeSum w L
  | 0, _, _, hN, _, _, _, _ => by omega
  | 1, lo, hi, _, h0, _, _, hlast => by
    have heq : slice L (lo 0) (hi 0) = L := by
      simp only [slice, h0, List.drop_zero, show hi 0 - 0 + 1 = L.length by simpa using hlast,
        List.take_length]
    simp [heq]
  | n + 2, lo, hi, _, h0, hle, hstep, hlast => by
    have hhi := slices_hi_lt hle hstep hlast
    have hs : lo 1 = hi 0 + 1 := (hstep 0 (by omega)).symm
    let lo' : ℕ → ℕ := fun k => if k = 0 then 0 else lo (k + 1)
    let hi' : ℕ → ℕ := fun k => hi (k + 1)
    have hmerge : slice L (lo 0) (hi 0) ++ slice L (lo 1) (hi 1) = slice L (lo' 0) (hi' 0) := by
      rw [h0, hs, show lo' 0 = 0 by simp [lo'], show hi' 0 = hi 1 by simp [hi']]
      exact slice_append_slice (by have := hle 0 (by omega); omega)
        (by have := hle 1 (by omega); omega)
    have hsplit_e : edgeSum w (slice L (lo' 0) (hi' 0)) =
        edgeSum w (slice L (lo 0) (hi 0)) + w (L.getD (hi 0) dflt) (L.getD (lo 1) dflt) +
        edgeSum w (slice L (lo 1) (hi 1)) := by
      rw [← hmerge]
      have h1 : (slice L (lo 0) (hi 0)).getLast? = some (L.getD (hi 0) dflt) := by
        rw [slice_getLast? (hle 0 (by omega)) (hhi 0 (by omega)),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hhi 0 (by omega))]; rfl
      have h2 : (slice L (lo 1) (hi 1)).head? = some (L.getD (lo 1) dflt) := by
        have hlo1 : lo 1 < L.length := by have := hle 1 (by omega); have := hhi 1 (by omega); omega
        rw [slice_head? (hle 1 (by omega)) (hhi 1 (by omega)),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlo1]; rfl
      exact edgeSum_append w _ _ _ _ h1 h2
    have ih := sum_edgeSum_slices w dflt (n + 1) lo' hi' (by omega) (by simp [lo'])
      (fun k hk => by
        cases k with
        | zero =>
          simp only [lo', hi', ↓reduceIte]
          have := hle 0 (by omega); have := hle 1 (by omega); omega
        | succ k => simp [lo', hi']; exact hle (k + 2) (by omega))
      (fun k hk => by simp [lo', hi']; exact hstep (k + 1) (by omega))
      (by simpa [hi'] using hlast)
    rw [sum_range_succ' (fun k => edgeSum w (slice L (lo k) (hi k))) (n + 1),
        sum_range_succ' (fun k => edgeSum w (slice L (lo (k + 1)) (hi (k + 1)))) n]
    have hsum1 : ∑ k ∈ range (n + 1), edgeSum w (slice L (lo' k) (hi' k)) =
        edgeSum w (slice L (lo' 0) (hi' 0)) +
        ∑ k ∈ range n, edgeSum w (slice L (lo (k + 1 + 1)) (hi (k + 1 + 1))) := by
      rw [sum_range_succ']
      simp only [lo', hi', Nat.succ_ne_zero, ↓reduceIte, add_comm]
    have hsum2 : ∑ k ∈ range (n + 1), w (L.getD (hi k) dflt) (L.getD (lo (k + 1)) dflt) =
        w (L.getD (hi 0) dflt) (L.getD (lo 1) dflt) +
        ∑ k ∈ range n, w (L.getD (hi' k) dflt) (L.getD (lo' (k + 1)) dflt) := by
      rw [sum_range_succ']
      simp only [lo', hi', Nat.succ_ne_zero, ↓reduceIte, add_comm]
    rw [hsum1, show n + 1 - 1 = n by rfl] at ih
    rw [show n + 2 - 1 = n + 1 by rfl, hsum2]
    change (∑ k ∈ range n, edgeSum w (slice L (lo (k + 1 + 1)) (hi (k + 1 + 1)))) +
        edgeSum w (slice L (lo 1) (hi 1)) + edgeSum w (slice L (lo 0) (hi 0)) +
        (w (L.getD (hi 0) dflt) (L.getD (lo 1) dflt) +
          ∑ k ∈ range n, w (L.getD (hi' k) dflt) (L.getD (lo' (k + 1)) dflt)) = edgeSum w L
    omega

/-- In a `Nodup` list `L` with `L.length ≥ 3`, if `i < L.length` and `inCycle L L[i] y`, then
`y` is either the next element or the previous element cyclically. -/
lemma inCycle_eq_next_or_prev {V : Type*} [DecidableEq V] {L : List V} (hnd : L.Nodup)
    (hlen : 3 ≤ L.length) {i : ℕ} (hi : i < L.length) {y : V} (h : inCycle L L[i] y) :
    y = L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) ∨
    y = L[(i + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
  obtain ⟨k, hk, hpair⟩ := h
  have hmod_inj : ∀ a b (ha : a < L.length) (hb : b < L.length), L[a]'ha = L[b]'hb → a = b :=
    fun a b ha hb heq => (hnd.getElem_inj_iff (hi := ha) (hj := hb)).1 heq
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hki : k = i := hmod_inj k i hk hi h1
    subst hki; exact Or.inl h2.symm
  · have hki : (k + 1) % L.length = i := hmod_inj _ i (Nat.mod_lt _ (by omega)) hi h2
    have hkeq : k = (i + L.length - 1) % L.length := by
      by_cases hk0 : k + 1 < L.length
      · rw [Nat.mod_eq_of_lt hk0] at hki
        have : i + L.length - 1 = k + L.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      · have hkl : k = L.length - 1 := by omega
        have hi0 : i = 0 := by rw [← hki, show k + 1 = L.length by omega, Nat.mod_self]
        rw [hi0, hkl, zero_add, Nat.mod_eq_of_lt (by omega)]
    subst hkeq; exact Or.inr h1.symm

/-- A chain of `inCycle` edges of distinct vertices in a `Nodup` list `L` (`L.length ≥ 3`),
starting at index `p` and moving in direction `+1` (`fwd = true`) or `-1` (`fwd = false`). -/
lemma line_fwd_indices {V : Type*} [DecidableEq V] {L : List V} (hnd : L.Nodup)
    (hlen : 3 ≤ L.length) {u : List V} (hu_nd : u.Nodup)
    (hu_cyc : ∀ i (hi : i + 1 < u.length), inCycle L u[i] u[i + 1])
    {p : ℕ} (hp : p < L.length) (hu_len : 2 ≤ u.length)
    (h0 : u[0] = L[p])
    (h1 : u[1] = L[(p + 1) % L.length]'(Nat.mod_lt _ (by omega))) :
    ∀ k (hk : k < u.length), u[k] = L[(p + k) % L.length]'(Nat.mod_lt _ (by omega)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    match k with
    | 0 => simpa [Nat.mod_eq_of_lt hp] using h0
    | 1 => simpa using h1
    | k + 2 =>
      have hk1 := ih (k + 1) (by omega) (by omega)
      have hk0 := ih k (by omega) (by omega)
      have hm : (p + (k + 1)) % L.length < L.length := Nat.mod_lt _ (by omega)
      have hadj : inCycle L (L[(p + (k + 1)) % L.length]'hm) u[k + 2] := by
        rw [← hk1]; exact hu_cyc (k + 1) hk
      have hnp := inCycle_eq_next_or_prev hnd hlen hm hadj
      rcases hnp with hnext | hprev
      · rw [hnext]; congr 1
        rw [Nat.mod_add_mod, show p + (k + 1) + 1 = p + (k + 2) by omega]
      · exfalso
        have hprev_eq : ((p + (k + 1)) % L.length + L.length - 1) % L.length =
            (p + k) % L.length := by
          have hsub : (p + (k + 1)) % L.length + L.length - 1 =
              (p + (k + 1)) % L.length + (L.length - 1) := by omega
          rw [hsub, Nat.mod_add_mod,
            show p + (k + 1) + (L.length - 1) = p + k + L.length by omega,
            Nat.add_mod_right]
        have heq_k : u[k + 2] = u[k] := by
          rw [hprev, hk0]; congr 1
        have := (hu_nd.getElem_inj_iff (hi := hk) (hj := by omega)).1 heq_k
        omega

/-- Same lemma going backward in `L`. -/
lemma line_bwd_indices {V : Type*} [DecidableEq V] {L : List V} (hnd : L.Nodup)
    (hlen : 3 ≤ L.length) {u : List V} (hu_nd : u.Nodup)
    (hu_cyc : ∀ i (hi : i + 1 < u.length), inCycle L u[i] u[i + 1])
    {p : ℕ} (hp : p < L.length) (hu_len : 2 ≤ u.length)
    (h0 : u[0] = L[p])
    (h1 : u[1] = L[(p + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega))) :
    ∀ k (hk : k < u.length),
      u[k] = L[(p + k * (L.length - 1)) % L.length]'(Nat.mod_lt _ (by omega)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    match k with
    | 0 => simpa [Nat.mod_eq_of_lt hp] using h0
    | 1 => simpa [show p + (L.length - 1) = p + L.length - 1 by omega] using h1
    | k + 2 =>
      have hk1 := ih (k + 1) (by omega) (by omega)
      have hk0 := ih k (by omega) (by omega)
      have hm : (p + (k + 1) * (L.length - 1)) % L.length < L.length := Nat.mod_lt _ (by omega)
      have hadj : inCycle L (L[(p + (k + 1) * (L.length - 1)) % L.length]'hm) u[k + 2] := by
        rw [← hk1]; exact hu_cyc (k + 1) hk
      have hnp := inCycle_eq_next_or_prev hnd hlen hm hadj
      rcases hnp with hnext | hprev
      · exfalso
        have hnext_eq : ((p + (k + 1) * (L.length - 1)) % L.length + 1) % L.length =
            (p + k * (L.length - 1)) % L.length := by
          rw [Nat.mod_add_mod,
            show p + (k + 1) * (L.length - 1) + 1 = p + k * (L.length - 1) + L.length by
              rw [Nat.succ_mul]; omega,
            Nat.add_mod_right]
        have heq_k : u[k + 2] = u[k] := by
          rw [hnext, hk0]; congr 1
        have := (hu_nd.getElem_inj_iff (hi := hk) (hj := by omega)).1 heq_k
        omega
      · rw [hprev]; congr 1
        have hm : (p + (k + 1) * (L.length - 1)) % L.length < L.length := Nat.mod_lt _ (by omega)
        have hsub : ((p + (k + 1) * (L.length - 1)) % L.length + L.length - 1) % L.length =
            (p + (k + 1) * (L.length - 1) + (L.length - 1)) % L.length := by
          have : (p + (k + 1) * (L.length - 1)) % L.length + L.length - 1 =
              (p + (k + 1) * (L.length - 1)) % L.length + (L.length - 1) := by omega
          rw [this, Nat.mod_add_mod]
        rw [hsub, show p + (k + 1) * (L.length - 1) + (L.length - 1) =
            p + (k + 2) * (L.length - 1) by ring]

/-- Reversing `u` in `line_bwd_indices` gives a forward contiguous run of length `u.length`! -/
lemma line_contiguous_in_cycle {V : Type*} [DecidableEq V] {L : List V} (hnd : L.Nodup)
    (hlen : 3 ≤ L.length) {u : List V} (hu_nd : u.Nodup)
    (hu_cyc : ∀ i (hi : i + 1 < u.length), inCycle L u[i] u[i + 1])
    (hu_len : 2 ≤ u.length) :
    ∃ (dir : Bool) (start : ℕ), start < L.length ∧
      ∀ k (hk : k < u.length),
        (if dir then u[k] else u[u.length - 1 - k]'(by omega)) =
          L[(start + k) % L.length]'(Nat.mod_lt _ (by omega)) := by
  have hu0_mem : u[0] ∈ L := by
    obtain ⟨i, hi, hpair⟩ := hu_cyc 0 hu_len
    rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1 ▸ List.getElem_mem hi
    · exact h2 ▸ List.getElem_mem (Nat.mod_lt _ (by omega))
  let p := L.idxOf u[0]
  have hp : p < L.length := List.idxOf_lt_length_iff.2 hu0_mem
  have hL0 : u[0] = L[p] := (List.getElem_idxOf hp).symm
  have hadj : inCycle L L[p] u[1] := by rw [← hL0]; exact hu_cyc 0 hu_len
  rcases inCycle_eq_next_or_prev hnd hlen hp hadj with hnext | hprev
  · exact ⟨true, p, hp, fun k hk => by
      simpa using line_fwd_indices hnd hlen hu_nd hu_cyc hp hu_len hL0 hnext k hk⟩
  · have hbwd := line_bwd_indices hnd hlen hu_nd hu_cyc hp hu_len hL0 hprev
    let s := (p + (u.length - 1) * (L.length - 1)) % L.length
    refine ⟨false, s, Nat.mod_lt _ (by omega), fun k hk => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hbwd (u.length - 1 - k) (by omega)]
    congr 1
    dsimp only [s]
    rw [Nat.mod_add_mod,
      show p + (u.length - 1) * (L.length - 1) + k =
        p + (u.length - 1 - k) * (L.length - 1) + k * L.length by
          have : (u.length - 1) * (L.length - 1) =
              (u.length - 1 - k) * (L.length - 1) + k * (L.length - 1) := by
            rw [← Nat.add_mul, show u.length - 1 - k + k = u.length - 1 by omega]
          rw [this]
          have : k * (L.length - 1) + k = k * L.length := by
            calc k * (L.length - 1) + k = k * ((L.length - 1) + 1) := by ring
              _ = k * L.length := by rw [show L.length - 1 + 1 = L.length by omega]
          omega,
      Nat.add_mul_mod_self_right]

lemma lineEnds_nodup {l : ℕ} : (lineEnds l).Nodup := by
  unfold lineEnds; split_ifs <;> simp

lemma lineEnds_length_ge_4 {l : ℕ} : 4 ≤ (lineEnds l).length := by
  unfold lineEnds; split_ifs <;> simp

lemma lineEnds_lt {l : ℕ} (hl : l < 9) : ∀ a ∈ lineEnds l, a < 40 := by
  unfold lineEnds at *
  split_ifs <;> intro a ha <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha <;> omega

lemma boardLine_nodup {V : Type*} [DecidableEq V] {v : ℕ → V}
    (hinj : ∀ i < 40, ∀ j < 40, v i = v j → i = j) {l : ℕ} (hl : l < 9) :
    (boardLine v l).Nodup := by
  rw [boardLine_eq_map]
  exact lineEnds_nodup.map_on fun a ha b hb heq =>
    hinj a (lineEnds_lt hl a ha) b (lineEnds_lt hl b hb) heq

lemma lineEnds_disjoint {l₁ l₂ : ℕ} (hl₁ : l₁ < 9) (hl₂ : l₂ < 9) (hne : l₁ ≠ l₂)
    {a : ℕ} (ha₁ : a ∈ lineEnds l₁) (ha₂ : a ∈ lineEnds l₂) : False := by
  unfold lineEnds at ha₁ ha₂
  split_ifs at ha₁ ha₂ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha₁ ha₂ <;>
    omega

lemma getElem_rotList {V : Type*} {L : List V} {k i : ℕ} (hk : k < L.length)
    (hi : i < (rotList L k).length) :
    (rotList L k)[i]'hi = L[(k + i) % L.length]'(Nat.mod_lt _ (by omega)) := by
  have hlen : (rotList L k).length = L.length := rotList_length L k
  have hiL : i < L.length := hlen ▸ hi
  unfold rotList at hi ⊢
  by_cases h : i < (L.drop k).length
  · rw [List.getElem_append_left h, List.getElem_drop]
    have hd : (L.drop k).length = L.length - k := List.length_drop
    congr 1; rw [Nat.mod_eq_of_lt (by omega)]
  · rw [List.getElem_append_right (by omega), List.getElem_take]
    have hd : (L.drop k).length = L.length - k := List.length_drop
    congr 1
    have : k + i = (i - (L.drop k).length) + L.length := by rw [hd]; omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `inCycle` is preserved by `rotList L k` for `k < L.length`. -/
lemma inCycle_rotList {V : Type*} [DecidableEq V] {L : List V} {k : ℕ} (hk : k < L.length)
    {x y : V} (h : inCycle L x y) : inCycle (rotList L k) x y := by
  obtain ⟨i, hi, hpair⟩ := h
  have hlen : (rotList L k).length = L.length := rotList_length L k
  let i' := (i + L.length - k) % L.length
  have hi' : i' < (rotList L k).length := by rw [hlen]; exact Nat.mod_lt _ (by omega)
  have hj' : (i' + 1) % (rotList L k).length < (rotList L k).length := Nat.mod_lt _ (by omega)
  have heq1 : (rotList L k)[i']'hi' = L[i]'hi := by
    rw [getElem_rotList hk hi']; congr 1
    dsimp only [i']
    rw [Nat.add_mod_mod]
    have : k + (i + L.length - k) = i + L.length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have heq2 : (rotList L k)[(i' + 1) % (rotList L k).length]'hj' =
      L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
    rw [getElem_rotList hk hj']; congr 1
    rw [hlen]
    dsimp only [i']
    calc (k + ((i + L.length - k) % L.length + 1) % L.length) % L.length
        = (k + ((i + L.length - k) % L.length + 1)) % L.length := Nat.add_mod_mod _ _ _
      _ = ((i + L.length - k) % L.length + (k + 1)) % L.length := by ring_nf
      _ = (i + L.length - k + (k + 1)) % L.length := Nat.mod_add_mod _ _ _
      _ = ((i + 1) + L.length) % L.length := by congr 1; omega
      _ = (i + 1) % L.length := Nat.add_mod_right _ _
  refine ⟨i', hi', ?_⟩
  simpa only [heq1, heq2] using hpair

/-- `inCycle` is preserved by reversing `L`. -/
lemma inCycle_reverse {V : Type*} [DecidableEq V] {L : List V} {x y : V}
    (h : inCycle L x y) : inCycle L.reverse x y := by
  obtain ⟨i, hi, hpair⟩ := h
  have hlen : L.reverse.length = L.length := List.length_reverse
  let j := (i + 1) % L.length
  have hj : j < L.length := Nat.mod_lt _ (by omega)
  let i' := L.length - 1 - j
  have hi' : i' < L.reverse.length := by rw [hlen]; omega
  have hj' : (i' + 1) % L.reverse.length < L.reverse.length := Nat.mod_lt _ (by omega)
  have heq1 : L.reverse[i']'hi' = L[j]'hj := by
    rw [List.getElem_reverse]; congr 1; omega
  have heq2 : L.reverse[(i' + 1) % L.reverse.length]'hj' = L[i]'hi := by
    rw [List.getElem_reverse]; congr 1
    rw [hlen]
    by_cases hlast : i + 1 < L.length
    · have hj_eq : j = i + 1 := Nat.mod_eq_of_lt hlast
      have h1 : i' + 1 < L.length := by omega
      rw [Nat.mod_eq_of_lt h1]; omega
    · have hi_eq : i = L.length - 1 := by omega
      have hj_eq : j = 0 := by
        dsimp only [j]; rw [show i + 1 = L.length by omega, Nat.mod_self]
      have h1 : i' + 1 = L.length := by omega
      rw [h1, Nat.mod_self]; omega
  refine ⟨i', hi', ?_⟩
  dsimp only
  rw [heq1, heq2]
  exact hpair.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)

end ManyStepsBoards
