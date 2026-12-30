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

/-- A list `L` rotated so that `v 0, v 2, v 4, v 6` sit at indices `0, 1, 2, 3`, preserving
`Nodup`, `Perm`, `inCycle`, and every symmetric `loopEdgeSum`. -/
lemma orient_board_line0 {V : Type*} [DecidableEq V] {v : ℕ → V} {L : List V}
    (hnd : L.Nodup) (hlen : 40 ≤ L.length) {a b : V}
    (ha : L.head? = some a) (hb : L.getLast? = some b)
    (hbi : BoardIntact v L) :
    ∃ (L₁ : List V) (a₁ b₁ : V),
      L₁.Perm L ∧ L₁.Nodup ∧ L₁.length = L.length ∧
      L₁.head? = some a₁ ∧ L₁.getLast? = some b₁ ∧
      (∀ x y, inCycle L x y → inCycle L₁ x y) ∧
      (∀ w : V → V → ℕ, (∀ x y, w x y = w y x) →
        loopEdgeSum w L₁ a₁ b₁ = loopEdgeSum w L a b) ∧
      (∀ R : V → V → Prop, (∀ x y, R x y → R y x) →
        L.IsChain R → R b a → L₁.IsChain R ∧ R b₁ a₁) ∧
      (∀ k (hk : k < (lineEnds 0).length),
        v (lineEnds 0)[k] = L₁.getD k a₁) := by
  have hcyc0 : ∀ i (hi : i + 1 < (boardLine v 0).length),
      inCycle L (boardLine v 0)[i] (boardLine v 0)[i + 1] := by
    intro i hi
    have hmap := boardLine_eq_map v 0
    have hlen_eq : (boardLine v 0).length = (lineEnds 0).length := by rw [hmap, List.length_map]
    have hi' : i + 1 < (lineEnds 0).length := hlen_eq ▸ hi
    have h := hbi.lines 0 (by decide) i hi'
    have hg : ∀ j (hj : j < (lineEnds 0).length),
        (boardLine v 0)[j]'(by rw [hlen_eq]; exact hj) = v (lineEnds 0)[j] := fun j hj => by
      simp [hmap]
    rw [hg i (by omega), hg (i + 1) hi']
    exact h
  have hnd0 : (boardLine v 0).Nodup := boardLine_nodup hbi.inj (by decide)
  have hlen0 : (boardLine v 0).length = 4 := by rw [boardLine_eq_map, List.length_map]; decide
  obtain ⟨dir, start, hstart, hrun⟩ :=
    line_contiguous_in_cycle hnd (by omega) hnd0 hcyc0 (by omega)
  have hL_ne : L ≠ [] := by intro h; simp [h] at hlen
  have hrot_props : ∀ (M : List V) (aM bM : V) (s : ℕ),
      M.head? = some aM → M.getLast? = some bM → s < M.length →
      ∃ a₁ b₁ : V, (rotList M s).head? = some a₁ ∧ (rotList M s).getLast? = some b₁ ∧
        (∀ w : V → V → ℕ, loopEdgeSum w (rotList M s) a₁ b₁ = loopEdgeSum w M aM bM) ∧
        (∀ R : V → V → Prop, M.IsChain R → R bM aM → (rotList M s).IsChain R ∧ R b₁ a₁) := by
    intro M aM bM s haM hbM hs
    have hne : rotList M s ≠ [] := by
      intro h; have := congrArg List.length h
      rw [rotList_length, List.length_nil] at this; omega
    let a₁ := (rotList M s).head hne
    let b₁ := (rotList M s).getLast hne
    have ha₁ : (rotList M s).head? = some a₁ := List.head?_eq_some_head hne
    have hb₁ : (rotList M s).getLast? = some b₁ := List.getLast?_eq_some_getLast hne
    refine ⟨a₁, b₁, ha₁, hb₁, ?_, ?_⟩
    · intro w
      by_cases hs0 : s = 0
      · subst hs0
        have hr : rotList M 0 = M := by simp [rotList]
        rw [hr] at ha₁ hb₁ ⊢
        have : a₁ = aM := Option.some.inj (ha₁.symm.trans haM)
        have : b₁ = bM := Option.some.inj (hb₁.symm.trans hbM)
        subst_vars; rfl
      · exact edgeSum_rotList w (Nat.pos_of_ne_zero hs0) hs haM hbM ha₁ hb₁
    · intro R hch hba
      by_cases hs0 : s = 0
      · subst hs0
        have hr : rotList M 0 = M := by simp [rotList]
        rw [hr] at ha₁ hb₁ ⊢
        have : a₁ = aM := Option.some.inj (ha₁.symm.trans haM)
        have : b₁ = bM := Option.some.inj (hb₁.symm.trans hbM)
        subst_vars; exact ⟨hch, hba⟩
      · refine ⟨isChain_rotList (Nat.pos_of_ne_zero hs0) hs hch haM hbM hba, ?_⟩
        -- `(b₁, a₁)` is the consecutive pair `(M[s - 1], M[s])` in `M`!
        have hs1 : s - 1 + 1 < M.length := by omega
        have htake_ne : M.take s ≠ [] := by
          intro h; have := congrArg List.length h
          rw [List.length_take, List.length_nil] at this; omega
        have hdrop_ne : M.drop s ≠ [] := by
          intro h; have := congrArg List.length h
          rw [List.length_drop, List.length_nil] at this; omega
        have hb₁_eq : b₁ = M[s - 1]'(by omega) := by
          have : (rotList M s).getLast? = some ((M.take s).getLast htake_ne) := by
            unfold rotList
            rw [List.getLast?_append_of_ne_nil _ htake_ne,
              List.getLast?_eq_some_getLast htake_ne]
          have := Option.some.inj (hb₁.symm.trans this)
          rw [this, List.getLast_eq_getElem, List.getElem_take]
          congr 1; rw [List.length_take]; omega
        have ha₁_eq : a₁ = M[s]'hs := by
          have : (rotList M s).head? = some ((M.drop s).head hdrop_ne) := by
            unfold rotList
            rw [List.head?_append_of_ne_nil _ hdrop_ne,
              List.head?_eq_some_head hdrop_ne]
          have := Option.some.inj (ha₁.symm.trans this)
          rw [this, List.head_eq_getElem]
          simp [List.getElem_drop]
        rw [hb₁_eq, ha₁_eq]
        simpa [show s - 1 + 1 = s by omega] using List.isChain_iff_getElem.1 hch (s - 1) hs1
  cases dir
  · -- `dir = false`: use `L.reverse` rotated to start at `v 0`.
    let rpos := (L.length - 1 - (start + 3) % L.length)
    have hrlen : L.reverse.length = L.length := List.length_reverse
    have hrpos : rpos < L.reverse.length := by rw [hrlen]; omega
    have hrev_head : L.reverse.head? = some b := by rw [List.head?_reverse, hb]
    have hrev_last : L.reverse.getLast? = some a := by rw [List.getLast?_reverse, ha]
    obtain ⟨a₁, b₁, ha₁, hb₁, hsum, hchain⟩ := hrot_props L.reverse b a rpos hrev_head hrev_last hrpos
    refine ⟨rotList L.reverse rpos, a₁, b₁,
      (rotList_perm _ _).trans (List.reverse_perm L),
      rotList_nodup (List.nodup_reverse.2 hnd) _,
      by rw [rotList_length, hrlen], ha₁, hb₁,
      fun x y h => inCycle_rotList hrpos (inCycle_reverse h),
      fun w hw => by rw [hsum w, loopEdgeSum_reverse hw],
      fun R hR hch hba => hchain R (List.isChain_reverse.2 (hch.imp fun x y h => hR _ _ h)) (hR _ _ hba),
      ?_⟩
    intro k hk
    have hk4 : k < 4 := by
      have : (lineEnds 0).length = 4 := by decide
      omega
    have hget := hrun (3 - k) (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte, hlen0, show 4 - 1 - (3 - k) = k by omega] at hget
    have hlk : (boardLine v 0)[k]'(by omega) = v (lineEnds 0)[k] := by
      simp [boardLine_eq_map]; rfl
    calc v (lineEnds 0)[k]
        = (boardLine v 0)[k]'(by omega) := hlk.symm
      _ = L[(start + (3 - k)) % L.length]'(Nat.mod_lt _ (by omega)) := hget
      _ = (rotList L.reverse rpos).getD k a₁ := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [rotList_length, hrlen]; omega), Option.getD_some,
            getElem_rotList hrpos (by rw [rotList_length, hrlen]; omega), List.getElem_reverse]
          congr 1
          rw [hrlen]
          dsimp only [rpos]
          have hm3 : (start + 3) % L.length < L.length := Nat.mod_lt _ (by omega)
          have hidx : ((L.length - 1 - (start + 3) % L.length) + k) % L.length =
              L.length - 1 - (start + (3 - k)) % L.length := by
            by_cases hw : (start + 3) % L.length ≥ k
            · have h1 : L.length - 1 - (start + 3) % L.length + k < L.length := by omega
              rw [Nat.mod_eq_of_lt h1]
              have h2 : (start + (3 - k)) % L.length = (start + 3) % L.length - k := by
                have : start + 3 = start + (3 - k) + k := by omega
                have hm : (start + (3 - k)) % L.length < L.length := Nat.mod_lt _ (by omega)
                have hadd : ((start + (3 - k)) % L.length + k) % L.length = (start + 3) % L.length := by
                  rw [Nat.mod_add_mod, ← this]
                by_cases hlt : (start + (3 - k)) % L.length + k < L.length
                · rw [Nat.mod_eq_of_lt hlt] at hadd; omega
                · rw [show (start + (3 - k)) % L.length + k =
                      ((start + (3 - k)) % L.length + k - L.length) + L.length by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hadd
                  omega
              omega
            · have h1 : L.length - 1 - (start + 3) % L.length + k =
                  (k - (start + 3) % L.length - 1) + L.length := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have h2 : (start + (3 - k)) % L.length = L.length - (k - (start + 3) % L.length) := by
                have : start + 3 = start + (3 - k) + k := by omega
                have hm : (start + (3 - k)) % L.length < L.length := Nat.mod_lt _ (by omega)
                have hadd : ((start + (3 - k)) % L.length + k) % L.length = (start + 3) % L.length := by
                  rw [Nat.mod_add_mod, ← this]
                by_cases hlt : (start + (3 - k)) % L.length + k < L.length
                · rw [Nat.mod_eq_of_lt hlt] at hadd; omega
                · rw [show (start + (3 - k)) % L.length + k =
                      ((start + (3 - k)) % L.length + k - L.length) + L.length by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hadd
                  omega
              omega
          have hm_sk : (start + (3 - k)) % L.length < L.length := Nat.mod_lt _ (by omega)
          rw [hidx]; omega
  · -- `dir = true`: just rotate `L` left by `start`.
    obtain ⟨a₁, b₁, ha₁, hb₁, hsum, hchain⟩ := hrot_props L a b start ha hb hstart
    refine ⟨rotList L start, a₁, b₁, rotList_perm _ _, rotList_nodup hnd _,
      rotList_length _ _, ha₁, hb₁,
      fun x y h => inCycle_rotList hstart h,
      fun w _ => hsum w,
      fun R _ hch hba => hchain R hch hba,
      ?_⟩
    intro k hk
    have hk4 : k < 4 := by
      have : (lineEnds 0).length = 4 := by decide
      omega
    have hget := hrun k (by omega)
    simp only [↓reduceIte] at hget
    have hlk : (boardLine v 0)[k]'(by omega) = v (lineEnds 0)[k] := by
      simp [boardLine_eq_map]; rfl
    calc v (lineEnds 0)[k]
        = (boardLine v 0)[k]'(by omega) := hlk.symm
      _ = L[(start + k) % L.length]'(Nat.mod_lt _ (by omega)) := hget
      _ = (rotList L start).getD k a₁ := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [rotList_length]; omega), Option.getD_some,
            getElem_rotList hstart (by rw [rotList_length]; omega)]

/-- If `a` sits in `boardLine v l` at offset `k` (direction `dir`), its position in `L₁` is
`start + (if dir then k else len - 1 - k)`. -/
def linePosIn (dir : Bool) (start len k : ℕ) : ℕ :=
  if dir then start + k else start + (len - 1 - k)

/-- **Extracting the cyclic order `o` of the `9` lines of a `4 × 5` board** inside a `Nodup`
loop `L`: after rotating (and possibly reversing) `L` to `L₁`, line `0` sits forward at
`[0, 1, 2, 3]`, and the other `8` lines sit contiguously and pairwise disjointly in
`[4, L₁.length)` in the order and directions given by `o`. -/
theorem extract_line_order {V : Type*} [DecidableEq V] {v : ℕ → V} {L : List V}
    (hnd : L.Nodup) (hlen : 40 ≤ L.length) {a b : V}
    (ha : L.head? = some a) (hb : L.getLast? = some b)
    (hbi : BoardIntact v L) :
    ∃ (L₁ : List V) (a₁ b₁ : V) (o : List (ℕ × Bool)) (start : ℕ → ℕ),
      L₁.Perm L ∧ L₁.Nodup ∧ L₁.length = L.length ∧
      L₁.head? = some a₁ ∧ L₁.getLast? = some b₁ ∧
      (∀ x y, inCycle L x y → inCycle L₁ x y) ∧
      (∀ w : V → V → ℕ, (∀ x y, w x y = w y x) →
        loopEdgeSum w L₁ a₁ b₁ = loopEdgeSum w L a b) ∧
      (∀ R : V → V → Prop, (∀ x y, R x y → R y x) →
        L.IsChain R → R b a → L₁.IsChain R ∧ R b₁ a₁) ∧
      (((0, true) :: o).map Prod.fst).Perm (List.range 9) ∧
      (∀ (i : ℕ) (hi : i + 1 < ((0, true) :: o).length),
        start ((0, true) :: o)[i].1 + (lineEnds ((0, true) :: o)[i].1).length ≤
          start ((0, true) :: o)[i + 1].1) ∧
      (∀ p ∈ (0, true) :: o,
        start p.1 + (lineEnds p.1).length ≤ L₁.length ∧
        ∀ k (hk : k < (lineEnds p.1).length),
          v (lineEnds p.1)[k] = L₁.getD (linePosIn p.2 (start p.1) (lineEnds p.1).length k) a₁) := by
  classical
  obtain ⟨L₁, a₁, b₁, hperm, hnd₁, hlen₁, ha₁, hb₁, hcyc₁, hsum₁, hch₁, hline0⟩ :=
    orient_board_line0 hnd hlen ha hb hbi
  have hlen₁_40 : 40 ≤ L₁.length := hlen₁.symm ▸ hlen
  -- For each line `l < 9`, find `(dir l, start l)` inside `L₁`.
  have hex : ∀ l : ℕ, l < 9 → ∃ (dir : Bool) (s : ℕ), s < L₁.length ∧
      ∀ k (hk : k < (lineEnds l).length),
        (if dir then v (lineEnds l)[k] else v ((lineEnds l)[(lineEnds l).length - 1 - k]'(by omega))) =
          L₁[(s + k) % L₁.length]'(Nat.mod_lt _ (by omega)) := by
    intro l hl
    have hmap := boardLine_eq_map v l
    have hbl_len : (boardLine v l).length = (lineEnds l).length := by rw [hmap, List.length_map]
    have hbl_ge : 4 ≤ (boardLine v l).length := hbl_len ▸ lineEnds_length_ge_4
    have hbl_nd : (boardLine v l).Nodup := boardLine_nodup hbi.inj hl
    have hbl_cyc : ∀ i (hi : i + 1 < (boardLine v l).length),
        inCycle L₁ (boardLine v l)[i] (boardLine v l)[i + 1] := by
      intro i hi
      have hi' : i + 1 < (lineEnds l).length := hbl_len ▸ hi
      have hg1 : (boardLine v l)[i]'(by omega) = v (lineEnds l)[i] := by simp [hmap]
      have hg2 : (boardLine v l)[i + 1]'hi = v (lineEnds l)[i + 1] := by simp [hmap]
      rw [hg1, hg2]
      exact hcyc₁ _ _ (hbi.lines l hl i hi')
    obtain ⟨dir, s, hs, hrun⟩ := line_contiguous_in_cycle hnd₁ (by omega) hbl_nd hbl_cyc (by omega)
    refine ⟨dir, s, hs, fun k hk => ?_⟩
    have hr := hrun k (by rw [hbl_len]; exact hk)
    have h1 : (boardLine v l)[k]'(by rw [hbl_len]; exact hk) = v (lineEnds l)[k] := by
      simp [hmap]
    have h2 : (boardLine v l)[(boardLine v l).length - 1 - k]'(by rw [hbl_len]; omega) =
        v ((lineEnds l)[(lineEnds l).length - 1 - k]'(by omega)) := by
      simp [hmap]
    rw [h1, h2] at hr
    exact hr
  let dir : ℕ → Bool := fun l =>
    if l = 0 then true else if hl : l < 9 then (hex l hl).choose else true
  let start : ℕ → ℕ := fun l =>
    if l = 0 then 0 else if hl : l < 9 then (hex l hl).choose_spec.choose else 0
  have hstart_lt : ∀ l < 9, start l < L₁.length := by
    intro l hl
    by_cases hl0 : l = 0
    · subst hl0; simp [start]; omega
    · simp only [start, hl0, ↓reduceIte, dite_eq_left hl]
      exact (hex l hl).choose_spec.choose_spec.1
  -- For `l ≠ 0`, `L₁[0..3]` are line `0`, so line `l` cannot hit `[0..3]`: no wrap-around!
  have hno_wrap : ∀ l < 9, l ≠ 0 →
      4 ≤ start l ∧ start l + (lineEnds l).length ≤ L₁.length := by
    intro l hl hl0
    have hspec := (hex l hl).choose_spec.choose_spec.2
    have hstart_eq : start l = (hex l hl).choose_spec.choose := by
      simp only [start, hl0, ↓reduceIte, dite_eq_left hl]
    have havoid : ∀ k < (lineEnds l).length, 4 ≤ (start l + k) % L₁.length := by
      intro k hk
      by_contra hlt4
      have hidx_lt : (start l + k) % L₁.length < 4 := by omega
      have hlen0 : (lineEnds 0).length = 4 := by decide
      have hv0 := hline0 ((start l + k) % L₁.length) (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hv0
      have hv_l := hspec k hk
      rw [← hstart_eq] at hv_l
      have heq : (if (hex l hl).choose then v (lineEnds l)[k]
          else v ((lineEnds l)[(lineEnds l).length - 1 - k]'(by omega))) =
          v ((lineEnds 0)[(start l + k) % L₁.length]'(by omega)) := by
        exact hv_l.trans hv0.symm
      split_ifs at heq
      · have := hbi.inj _ (lineEnds_lt hl _ (List.getElem_mem hk))
            _ (lineEnds_lt (by decide) _ (List.getElem_mem (by omega))) heq
        exact lineEnds_disjoint hl (by decide) hl0 (List.getElem_mem hk)
          (this.symm ▸ List.getElem_mem (by omega))
      · have := hbi.inj _ (lineEnds_lt hl _ (List.getElem_mem (by omega)))
            _ (lineEnds_lt (by decide) _ (List.getElem_mem (by omega))) heq
        exact lineEnds_disjoint hl (by decide) hl0 (List.getElem_mem (by omega))
          (this.symm ▸ List.getElem_mem (by omega))
    have hge4 : 4 ≤ start l := by
      have := havoid 0 (by have := lineEnds_length_ge_4 (l := l); omega)
      simpa [Nat.mod_eq_of_lt (hstart_lt l hl)] using this
    have hleL : start l + (lineEnds l).length ≤ L₁.length := by
      by_contra hgt
      have hlen_l := lineEnds_length_ge_4 (l := l)
      have hs := hstart_lt l hl
      have := havoid (L₁.length - start l) (by omega)
      rw [show start l + (L₁.length - start l) = L₁.length by omega, Nat.mod_self] at this
      omega
    exact ⟨hge4, hleL⟩
  -- For any `l < 9` and `k < (lineEnds l).length`, `v (lineEnds l)[k]` sits at `linePosIn`.
  have hpos : ∀ l < 9, ∀ k (hk : k < (lineEnds l).length),
      v (lineEnds l)[k] = L₁.getD (linePosIn (dir l) (start l) (lineEnds l).length k) a₁ := by
    intro l hl k hk
    by_cases hl0 : l = 0
    · subst hl0
      simpa [dir, start, linePosIn] using hline0 k hk
    · have ⟨_, hleL⟩ := hno_wrap l hl hl0
      have hspec := (hex l hl).choose_spec.choose_spec.2
      have hdir_eq : dir l = (hex l hl).choose := by simp only [dir, hl0, ↓reduceIte, dite_eq_left hl]
      have hstart_eq : start l = (hex l hl).choose_spec.choose := by
        simp only [start, hl0, ↓reduceIte, dite_eq_left hl]
      rw [hdir_eq]
      rw [hstart_eq] at hleL ⊢
      have hpos_aux : ∀ (d : Bool) (s : ℕ), s + (lineEnds l).length ≤ L₁.length →
          (∀ k (hk : k < (lineEnds l).length),
            (if d = true then v (lineEnds l)[k]
             else v ((lineEnds l)[(lineEnds l).length - 1 - k]'(by omega))) =
              L₁[(s + k) % L₁.length]'(Nat.mod_lt _ (by omega))) →
          v (lineEnds l)[k] = L₁.getD (linePosIn d s (lineEnds l).length k) a₁ := by
        intro d s hs hsp
        cases d
        · have hr := hsp ((lineEnds l).length - 1 - k) (by omega)
          simp only [Bool.false_eq_true, ↓reduceIte,
            show (lineEnds l).length - 1 - ((lineEnds l).length - 1 - k) = k by omega] at hr
          rw [hr, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by
              simp only [linePosIn, Bool.false_eq_true, ↓reduceIte]; omega),
            Option.getD_some]
          congr 1; simp only [linePosIn, Bool.false_eq_true, ↓reduceIte]
          rw [Nat.mod_eq_of_lt (by omega)]
        · have hr := hsp k hk
          simp only [↓reduceIte] at hr
          rw [hr, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp only [linePosIn, ↓reduceIte]; omega),
            Option.getD_some]
          congr 1; simp only [linePosIn, ↓reduceIte]
          rw [Nat.mod_eq_of_lt (by omega)]
      exact hpos_aux (hex l hl).choose (hex l hl).choose_spec.choose hleL hspec
  -- Disjointness: if `l₁ ≠ l₂` (< 9) and `start l₁ ≤ start l₂`, then `start l₁ + len l₁ ≤ start l₂`.
  have hdisj_int : ∀ l₁ < 9, ∀ l₂ < 9, l₁ ≠ l₂ → start l₁ ≤ start l₂ →
      start l₁ + (lineEnds l₁).length ≤ start l₂ := by
    intro l₁ hl₁ l₂ hl₂ hne hle
    by_cases h10 : l₁ = 0
    · subst h10
      have h20 : l₂ ≠ 0 := hne.symm
      have := (hno_wrap l₂ hl₂ h20).1
      have hlen0' : (lineEnds 0).length = 4 := by decide
      have hs0 : start 0 = 0 := by simp [start]
      rw [hs0, hlen0']; omega
    · have h20 : l₂ ≠ 0 := by
        intro he; subst he
        have hs0 : start 0 = 0 := by simp [start]
        rw [hs0] at hle
        have := (hno_wrap l₁ hl₁ h10).1; omega
      by_contra hov
      let k₁ := start l₂ - start l₁
      have hk₁ : k₁ < (lineEnds l₁).length := by omega
      have hle1 := (hno_wrap l₁ hl₁ h10).2
      have hle2 := (hno_wrap l₂ hl₂ h20).2
      have hlen2 : 0 < (lineEnds l₂).length := by have := lineEnds_length_ge_4 (l := l₂); omega
      let a_idx := if dir l₁ then k₁ else (lineEnds l₁).length - 1 - k₁
      let b_idx := if dir l₂ then 0 else (lineEnds l₂).length - 1
      have ha_lt : a_idx < (lineEnds l₁).length := by dsimp [a_idx]; split_ifs <;> omega
      have hb_lt : b_idx < (lineEnds l₂).length := by dsimp [b_idx]; split_ifs <;> omega
      have hpa := hpos l₁ hl₁ a_idx ha_lt
      have hpb := hpos l₂ hl₂ b_idx hb_lt
      have hidx_eq : linePosIn (dir l₁) (start l₁) (lineEnds l₁).length a_idx =
          linePosIn (dir l₂) (start l₂) (lineEnds l₂).length b_idx := by
        dsimp [linePosIn, a_idx, b_idx, k₁]
        cases dir l₁ <;> cases dir l₂ <;> simp <;> omega
      have hveq : v (lineEnds l₁)[a_idx] = v (lineEnds l₂)[b_idx] := by
        rw [hpa, hpb, hidx_eq]
      have heq_end := hbi.inj _ (lineEnds_lt hl₁ _ (List.getElem_mem ha_lt))
        _ (lineEnds_lt hl₂ _ (List.getElem_mem hb_lt)) hveq
      exact lineEnds_disjoint hl₁ hl₂ hne (List.getElem_mem ha_lt)
        (heq_end ▸ List.getElem_mem hb_lt)
  -- Sort `List.range' 1 8` by `start`.
  let sorted : List ℕ := (List.range' 1 8).mergeSort (fun x y => decide (start x ≤ start y))
  let o : List (ℕ × Bool) := sorted.map fun l => (l, dir l)
  have hsorted_perm : sorted.Perm (List.range' 1 8) := List.mergeSort_perm _ _
  have hsorted_pw : sorted.Pairwise (fun x y => start x ≤ start y) := by
    have h := List.pairwise_mergeSort
      (le := fun x y => decide (start x ≤ start y))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b => by
        by_cases hab : start a ≤ start b
        · simp [hab]
        · have : start b ≤ start a := by omega
          simp [this])
      (List.range' 1 8)
    exact h.imp fun {x y} hxy => by simpa only [decide_eq_true_eq] using hxy
  have hsorted_mem : ∀ l, l ∈ sorted ↔ 1 ≤ l ∧ l < 9 := fun l => by
    rw [hsorted_perm.mem_iff, List.mem_range']
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · intro ⟨h1, h2⟩; exact ⟨l - 1, by omega, by omega⟩
  have hsorted_nd : sorted.Nodup := hsorted_perm.nodup_iff.2 List.nodup_range'
  refine ⟨L₁, a₁, b₁, o, start, hperm, hnd₁, hlen₁, ha₁, hb₁, hcyc₁, hsum₁, hch₁, ?_, ?_, ?_⟩
  · have heq_map : ((0, true) :: o).map Prod.fst = 0 :: sorted := by
      simp [o, List.map_map, Function.comp_def]
    rw [heq_map]
    have hr9 : List.range 9 = 0 :: List.range' 1 8 := by decide
    rw [hr9]
    exact hsorted_perm.cons 0
  · intro i hi
    have hlen_o : ((0, true) :: o).length = sorted.length + 1 := by simp [o]
    cases i with
    | zero =>
      have hi' : 0 < sorted.length := by omega
      have hget1 : ((0, true) :: o)[1] = (sorted[0]'hi', dir (sorted[0]'hi')) := by simp [o]
      simp only [List.getElem_cons_zero, hget1]
      have hm := (hsorted_mem (sorted[0]'hi')).1 (List.getElem_mem hi')
      have hnw := (hno_wrap (sorted[0]'hi') hm.2 (by omega)).1
      have hlen0' : (lineEnds 0).length = 4 := by decide
      have hs0 : start 0 = 0 := by simp [start]
      rw [hs0, hlen0']; omega
    | succ i =>
      have hi1 : i + 1 < sorted.length := by omega
      have hget0 : ((0, true) :: o)[i + 1] = (sorted[i]'(by omega), dir (sorted[i]'(by omega))) := by
        simp [o]
      have hget1 : ((0, true) :: o)[i + 2] = (sorted[i + 1]'hi1, dir (sorted[i + 1]'hi1)) := by
        simp [o]
      simp only [hget0, hget1]
      have hm0 := (hsorted_mem (sorted[i]'(by omega))).1 (List.getElem_mem (by omega))
      have hm1 := (hsorted_mem (sorted[i + 1]'hi1)).1 (List.getElem_mem hi1)
      have hle := List.pairwise_iff_getElem.1 hsorted_pw i (i + 1) (by omega) hi1 (by omega)
      have hne : sorted[i]'(by omega) ≠ sorted[i + 1]'hi1 := fun heq => by
        have := (hsorted_nd.getElem_inj_iff (hi := by omega) (hj := hi1)).1 heq
        omega
      exact hdisj_int _ hm0.2 _ hm1.2 hne hle
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp'
    · have : (lineEnds 0).length = 4 := by decide
      refine ⟨by simp [start]; omega, fun k hk => ?_⟩
      simpa [linePosIn, start] using hline0 k hk
    · obtain ⟨l, hl_mem, rfl⟩ := List.mem_map.1 hp'
      have ⟨h1, h9⟩ := (hsorted_mem l).1 hl_mem
      exact ⟨(hno_wrap l h9 (by omega)).2, fun k hk => hpos l h9 k hk⟩

end ManyStepsBoards
