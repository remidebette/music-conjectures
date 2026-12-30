module

public import Mathlib.Data.List.Chain
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Set.Insert
public import Mathlib.Tactic.Ring

/-!
# Paths through an interval by steps `1` and `i`, with a given end

**Theorem** (`exists_interval_path`). Let `2 ≤ i ≤ j + 1` and `j ≤ M` with `M - j` even. The numbers
`0, …, M` have an order that begins with `0`, ends with `j`, and whose steps are `± 1` and `± i`; at
least `j` of them are `± 1`.

Proof. Begin with `0, 1, …, j` and put in the numbers after `j` two at a time by *detours*
(`State.detour`): neighbours `a`, `b` of the path become `a, c, d, b`, where `c`, `d` are new. A
detour over `a`, `a + 1` goes through `a + i`, `a + 1 + i`.

* For `i` even the new numbers `M + 1`, `M + 2` always go over `M + 1 - i`, `M + 2 - i`.
* For `i` odd write the numbers in rows of `i`. Two rows are put in at once: the columns are taken in
  pairs, except one, whose two new numbers go beside a step `± i` of the column next to it. A first
  part of less than two rows gives the remainder.

It is used for the cosets of a cyclic group in `FairOrderPQLine.lean`. Ours (no source): the
statement and the proof; that any two points of such a circulant graph of odd order are the ends of
a Hamiltonian path is known (C. C. Chen, N. F. Quimpo, *On strongly hamiltonian abelian group
graphs*, Combinatorial Mathematics VIII, LNM 884 (1981) 23–34, Theorem 4, p. 33).
-/

@[expose] public section

namespace IntervalDetours

/-- `u` and `v` are neighbours in the list. -/
def Nb : List ℕ → ℕ → ℕ → Prop
  | x :: y :: t, u, v => (u = x ∧ v = y) ∨ (u = y ∧ v = x) ∨ Nb (y :: t) u v
  | _, _, _ => False

/-- The number of steps `± 1` of the list. -/
def units : List ℕ → ℕ
  | x :: y :: t => (if y = x + 1 ∨ x = y + 1 then 1 else 0) + units (y :: t)
  | _ => 0

/-- A step `± 1` or `± i`. -/
def Step (i x y : ℕ) : Prop := y = x + 1 ∨ x = y + 1 ∨ y = x + i ∨ x = y + i

theorem nb_append (s : List ℕ) (a : ℕ) (r : List ℕ) (u v : ℕ) :
    Nb (s ++ a :: r) u v ↔ Nb (s ++ [a]) u v ∨ Nb (a :: r) u v := by
  induction s with
  | nil => simp [Nb]
  | cons x s ih =>
    cases s with
    | nil => simp [Nb, or_assoc]
    | cons y s => simp only [List.cons_append, Nb] at ih ⊢; rw [ih]; tauto

theorem units_append (s : List ℕ) (a : ℕ) (r : List ℕ) :
    units (s ++ a :: r) = units (s ++ [a]) + units (a :: r) := by
  induction s with
  | nil => simp [units]
  | cons x s ih =>
    cases s with
    | nil => simp [units]
    | cons y s => simp only [List.cons_append, units] at ih ⊢; rw [ih]; ring

theorem nb_symm {l : List ℕ} {u v : ℕ} (h : Nb l u v) : Nb l v u := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    cases l with
    | nil => exact h
    | cons y l => simp only [Nb] at h ih ⊢; tauto

theorem nb_mem {l : List ℕ} {u v : ℕ} (h : Nb l u v) : u ∈ l ∧ v ∈ l := by
  induction l with
  | nil => exact h.elim
  | cons x l ih =>
    cases l with
    | nil => exact h.elim
    | cons y l =>
      simp only [Nb] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
      · simp
      · simp
      · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

theorem nb_split {l : List ℕ} {u v : ℕ} (h : Nb l u v) :
    ∃ s t, l = s ++ u :: v :: t ∨ l = s ++ v :: u :: t := by
  induction l with
  | nil => exact h.elim
  | cons x l ih =>
    cases l with
    | nil => exact h.elim
    | cons y l =>
      simp only [Nb] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
      · exact ⟨[], l, Or.inl rfl⟩
      · exact ⟨[], l, Or.inr rfl⟩
      · obtain ⟨s, t, h1 | h1⟩ := ih h
        · exact ⟨x :: s, t, Or.inl (by rw [h1]; rfl)⟩
        · exact ⟨x :: s, t, Or.inr (by rw [h1]; rfl)⟩

/-- A path from `0` to `j` through the numbers of `D`, each once, by steps `± 1` and `± i`, with at
least `j` steps `± 1`. -/
structure State (i j : ℕ) (D : Set ℕ) (l : List ℕ) : Prop where
  nodup : l.Nodup
  mem : ∀ x, x ∈ l ↔ x ∈ D
  chain : l.IsChain (Step i)
  head : l.head? = some 0
  last : l.getLast? = some j
  units_le : j ≤ units l

variable {i j : ℕ} {D : Set ℕ} {l : List ℕ}

/-- One detour, for neighbours in the order of the list. -/
private theorem State.detour_aux {s t : List ℕ} {a b c d : ℕ}
    (h : State i j D (s ++ a :: b :: t)) (hc : c ∉ D) (hd : d ∉ D) (hcd : c ≠ d) (h1 : Step i a c)
    (h2 : Step i c d) (h3 : Step i d b)
    (hu : (c = a + 1 ∨ a = c + 1) ∨ (d = c + 1 ∨ c = d + 1)) :
    State i j (insert c (insert d D)) (s ++ a :: c :: d :: b :: t) := by
  obtain ⟨h4, h5, h6, h7, h8, h9⟩ := h
  have hc' : c ∉ s ++ a :: b :: t := fun h => hc ((h5 c).1 h)
  have hd' : d ∉ s ++ a :: b :: t := fun h => hd ((h5 d).1 h)
  have hperm : (s ++ a :: c :: d :: b :: t).Perm (c :: d :: (s ++ a :: b :: t)) := by
    have e1 : s ++ a :: c :: d :: b :: t = (s ++ [a]) ++ ([c, d] ++ (b :: t)) := by simp
    have e2 : c :: d :: (s ++ a :: b :: t) = [c, d] ++ ((s ++ [a]) ++ (b :: t)) := by simp
    rw [e1, e2, ← List.append_assoc, ← List.append_assoc]
    exact (List.perm_append_comm).append_right _
  refine ⟨hperm.nodup_iff.2 ?_, fun x => ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_cons, List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨hcd, hc'⟩, hd', h4⟩
  · rw [hperm.mem_iff, List.mem_cons, List.mem_cons, h5, Set.mem_insert_iff, Set.mem_insert_iff]
  · rw [List.isChain_split] at h6 ⊢
    simp only [List.isChain_cons_cons] at h6 ⊢
    exact ⟨h6.1, h1, h2, h3, h6.2.2⟩
  · cases s <;> simpa using h7
  · rw [← h8]; simp [List.getLast?_append, List.getLast?_cons_cons]
  · refine h9.trans ?_
    rw [units_append s a (b :: t), units_append s a (c :: d :: b :: t)]
    simp only [units]
    have : (if b = a + 1 ∨ a = b + 1 then 1 else 0) ≤ 1 := by split_ifs <;> simp
    rcases hu with hu | hu <;> simp only [hu, ite_true] <;> omega

/-- **One detour.** Neighbours `a`, `b` become `a, c, d, b`. The other pairs of neighbours stay. -/
theorem State.detour {a b c d : ℕ} (h : State i j D l) (hab : Nb l a b) (hc : c ∉ D) (hd : d ∉ D)
    (hcd : c ≠ d) (h1 : Step i a c) (h2 : Step i c d) (h3 : Step i d b)
    (hu : ((c = a + 1 ∨ a = c + 1) ∧ (b = d + 1 ∨ d = b + 1)) ∨ (d = c + 1 ∨ c = d + 1)) :
    ∃ l', State i j (insert c (insert d D)) l' ∧ Nb l' a c ∧ Nb l' c d ∧ Nb l' d b ∧
      ∀ u v, Nb l u v → ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) → Nb l' u v := by
  have hsymm : ∀ x y, Step i x y → Step i y x := fun x y h => by unfold Step at *; omega
  obtain ⟨s, t, rfl | rfl⟩ := nb_split hab
  · refine ⟨_, h.detour_aux hc hd hcd h1 h2 h3 (by omega), ?_, ?_, ?_, fun u v h4 h5 h6 => ?_⟩
    · rw [nb_append]; simp [Nb]
    · rw [nb_append]; simp [Nb]
    · rw [nb_append]; simp [Nb]
    · rw [nb_append] at h4 ⊢
      rcases h4 with h4 | h4 | h4 | h4
      · exact Or.inl h4
      · exact absurd h4 h5
      · exact absurd h4 h6
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h4))))))
  · refine ⟨_, Set.insert_comm d c D ▸ h.detour_aux hd hc hcd.symm (hsymm _ _ h3) (hsymm _ _ h2)
      (hsymm _ _ h1) (by omega), ?_, ?_, ?_, fun u v h4 h5 h6 => ?_⟩
    · rw [nb_append]; simp [Nb]
    · rw [nb_append]; simp [Nb]
    · rw [nb_append]; simp [Nb]
    · rw [nb_append] at h4 ⊢
      rcases h4 with h4 | h4 | h4 | h4
      · exact Or.inl h4
      · exact absurd h4 h6
      · exact absurd h4 h5
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h4))))))

/-- **Detours over several pairs `a`, `a + 1`**, each through `a + i`, `a + 1 + i`. -/
theorem State.detours (h : State i j D l) (hi : 2 ≤ i) (T : ℕ) (a : ℕ → ℕ)
    (ha : ∀ t < T, Nb l (a t) (a t + 1)) (hD : ∀ t < T, a t + i ∉ D ∧ a t + 1 + i ∉ D)
    (hsep : ∀ t < T, ∀ t' < T, t < t' → a t + 2 ≤ a t') :
    ∃ l', State i j (D ∪ {x | ∃ t < T, x = a t + i ∨ x = a t + 1 + i}) l' ∧
      (∀ t < T, Nb l' (a t) (a t + i) ∧ Nb l' (a t + i) (a t + 1 + i) ∧
        Nb l' (a t + 1) (a t + 1 + i)) ∧
      ∀ u v, u < v → Nb l u v → (∀ t < T, u = a t → v ≠ a t + 1) → Nb l' u v := by
  induction T with
  | zero => exact ⟨l, by simpa using h, by simp, fun u v _ h1 _ => h1⟩
  | succ T ih =>
    obtain ⟨l1, g1, g2, g3⟩ := ih (fun t ht => ha t (by omega)) (fun t ht => hD t (by omega))
      fun t ht t' ht' => hsep t (by omega) t' (by omega)
    have hlt : ∀ t < T, a t + 2 ≤ a T := fun t ht => hsep t (by omega) T (by omega) ht
    have hmem := nb_mem (ha T (by omega))
    rw [h.mem, h.mem] at hmem
    have hne : ∀ t < T + 1, ∀ x ∈ D, x ≠ a t + i ∧ x ≠ a t + 1 + i := fun t ht x hx =>
      ⟨fun h1 => (hD t ht).1 (h1 ▸ hx), fun h1 => (hD t ht).2 (h1 ▸ hx)⟩
    obtain ⟨l2, k1, k2, k3, k4, k5⟩ := g1.detour (c := a T + i) (d := a T + 1 + i)
      (g3 _ _ (by omega) (ha T (by omega)) fun t ht h1 => by have := hlt t ht; omega)
      (by
        rintro (h1 | ⟨t, ht, h1⟩)
        · exact (hD T (by omega)).1 h1
        · have := hlt t ht; omega)
      (by
        rintro (h1 | ⟨t, ht, h1⟩)
        · exact (hD T (by omega)).2 h1
        · have := hlt t ht; omega)
      (by omega) (by unfold Step; omega) (by unfold Step; omega) (by unfold Step; omega) (by omega)
    refine ⟨l2, ?_, fun t ht => ?_, fun u v huv h1 h2 => ?_⟩
    · convert k1 using 1
      ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff]
      constructor
      · rintro (h1 | ⟨t, ht, h1⟩)
        · tauto
        · rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h2 | rfl
          · exact Or.inr (Or.inr (Or.inr ⟨t, h2, h1⟩))
          · tauto
      · rintro (h1 | h1 | h1 | ⟨t, ht, h1⟩)
        · exact Or.inr ⟨T, by omega, Or.inl h1⟩
        · exact Or.inr ⟨T, by omega, Or.inr h1⟩
        · exact Or.inl h1
        · exact Or.inr ⟨t, by omega, h1⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h2 | rfl
      · obtain ⟨m1, m2, m3⟩ := g2 t h2
        have n1 := hne t (by omega) _ hmem.1
        have n2 := hne t (by omega) _ hmem.2
        exact ⟨k5 _ _ m1 (by omega) (by omega), k5 _ _ m2 (by omega) (by omega),
          k5 _ _ m3 (by omega) (by omega)⟩
      · exact ⟨k2, k3, nb_symm k4⟩
    · have h3 := h2 T (by omega)
      exact k5 _ _ (g3 u v huv h1 fun t ht => h2 t (by omega)) (by tauto) (by omega)

/-- The start: `0, 1, …, j`. -/
theorem state_range (i j : ℕ) :
    State i j {x | x ≤ j} (List.range (j + 1)) ∧
      ∀ x < j, Nb (List.range (j + 1)) x (x + 1) := by
  have key : ∀ j, (List.range (j + 1)).IsChain (Step i) ∧ units (List.range (j + 1)) = j ∧
      ∀ x < j, Nb (List.range (j + 1)) x (x + 1) := by
    intro j
    induction j with
    | zero => simp [units]
    | succ j ih =>
      have e : List.range (j + 1 + 1) = List.range j ++ j :: [j + 1] := by
        rw [List.range_succ, List.range_succ]; simp
      rw [List.range_succ] at ih
      rw [e]
      refine ⟨?_, ?_, fun x hx => ?_⟩
      · rw [List.isChain_split]
        exact ⟨ih.1, by simp [Step]⟩
      · rw [units_append, ih.2.1]; simp [units]
      · rw [nb_append]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h1 | rfl
        · exact Or.inl (ih.2.2 x h1)
        · right; simp [Nb]
  obtain ⟨h1, h2, h3⟩ := key j
  exact ⟨⟨List.nodup_range, fun x => by simp, h1, by simp [List.head?_range],
    by simp [List.range_succ], h2.ge⟩, h3⟩

/-- The state `{0, …, M}` where the last `i` numbers are neighbours in pairs, except the one at the
even place `s`. -/
structure Rows (i j M s : ℕ) (l : List ℕ) : Prop where
  state : State i j {x | x ≤ M} l
  even : s % 2 = 0
  lt : s < i
  left : ∀ t, 2 * t < s → Nb l (M + 1 - i + 2 * t) (M + 1 - i + 2 * t + 1)
  right : ∀ t, s ≤ 2 * t → 2 * t + 2 < i → Nb l (M + 1 - i + (2 * t + 1)) (M + 1 - i + (2 * t + 1) + 1)

theorem State.congr {D' : Set ℕ} (h : State i j D l) (hD : ∀ x, x ∈ D ↔ x ∈ D') : State i j D' l :=
  (Set.ext hD : D = D') ▸ h

/-- **Two rows more**, for `i` odd. -/
theorem Rows.add {M s : ℕ} (h : Rows i j M s l) (hi : 2 ≤ i) (hodd : i % 2 = 1) (hM : i ≤ M + 1) :
    ∃ l', Rows i j (M + 2 * i) s l' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, i = 2 * m + 1 := ⟨i / 2, by omega⟩
  obtain ⟨B, hB⟩ : ∃ B, M + 1 = B + (2 * m + 1) := ⟨M + 1 - (2 * m + 1), by omega⟩
  rw [show M + 1 - (2 * m + 1) = B by omega] at h4 h5
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, ∀ t, a t = if 2 * t < s then B + 2 * t else B + (2 * t + 1) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨l1, g1, g2, g3⟩ := h1.detours hi m a
    (fun t ht => by
      rw [ha]; split_ifs with hs
      · exact h4 t hs
      · exact h5 t (by omega) (by omega))
    (fun t ht => by simp only [Set.mem_ofPred_eq, ha]; split_ifs <;> omega)
    (fun t ht t' ht' htt => by simp only [ha]; split_ifs <;> omega)
  obtain ⟨l2, k1, k2, k3⟩ := g1.detours hi m (fun t => a t + (2 * m + 1))
    (fun t ht => by
      have := (g2 t ht).2.1
      rwa [show a t + 1 + (2 * m + 1) = a t + (2 * m + 1) + 1 by omega] at this)
    (fun t ht => by
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, ha]
      refine ⟨⟨by split_ifs <;> omega, fun t' ht' => ?_⟩, by split_ifs <;> omega, fun t' ht' => ?_⟩ <;>
        split_ifs <;> omega)
    (fun t ht t' ht' htt => by simp only [ha]; split_ifs <;> omega)
  -- the column left out goes beside the column before it, or after it if it is the first
  obtain ⟨e, he, hv⟩ : ∃ e, (e = B + s + 1 ∨ e + 1 = B + s) ∧
      Nb l2 (e + (2 * m + 1)) (e + (2 * m + 1) + (2 * m + 1)) := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · refine ⟨B + 0 + 1, Or.inl rfl, ?_⟩
      have := (k2 0 (by omega)).1
      simp only [ha] at this
      simpa using this
    · refine ⟨B + s - 1, Or.inr (by omega), ?_⟩
      have := (k2 (s / 2 - 1) (by omega)).2.2
      simp only [ha] at this
      rw [ite_eq_left (by omega)] at this
      convert this using 1 <;> omega
  obtain ⟨l3, m1, m2, m3, m4, m5⟩ := k1.detour (c := B + s + (2 * m + 1))
    (d := B + s + (2 * m + 1) + (2 * m + 1)) hv
    (by
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, ha]
      refine ⟨⟨by omega, fun t' ht' => ?_⟩, fun t' ht' => ?_⟩ <;> split_ifs <;> omega)
    (by
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, ha]
      refine ⟨⟨by omega, fun t' ht' => ?_⟩, fun t' ht' => ?_⟩ <;> split_ifs <;> omega)
    (by omega) (by unfold Step; omega) (by unfold Step; omega) (by unfold Step; omega) (by omega)
  refine ⟨l3, m1.congr fun x => ?_, h2, h3, fun t ht => ?_, fun t ht ht' => ?_⟩
  · simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro (h | h | (h | ⟨t, ht, h⟩) | ⟨t, ht, h⟩)
      · omega
      · omega
      · omega
      · rw [ha] at h; split_ifs at h <;> omega
      · rw [ha] at h; split_ifs at h <;> omega
    · intro hx
      by_cases c1 : x ≤ M
      · exact Or.inr (Or.inr (Or.inl (Or.inl c1)))
      · -- the row and the column of `x`
        obtain ⟨r, y, hy, hr, hxy⟩ : ∃ r y, y < 2 * m + 1 ∧ (r = 1 ∨ r = 2) ∧
            x = B + y + r * (2 * m + 1) := by
          by_cases c2 : x < B + 2 * (2 * m + 1)
          · exact ⟨1, x - B - (2 * m + 1), by omega, Or.inl rfl, by omega⟩
          · exact ⟨2, x - B - 2 * (2 * m + 1), by omega, Or.inr rfl, by omega⟩
        rcases Nat.lt_trichotomy y s with c3 | c3 | c3
        · have hat : a (y / 2) = B + 2 * (y / 2) := by rw [ha, ite_eq_left (by omega)]
          rcases hr with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨y / 2, by omega, by omega⟩)))
          · exact Or.inr (Or.inr (Or.inr ⟨y / 2, by omega, by omega⟩))
        · rcases hr with rfl | rfl
          · left; omega
          · right; left; omega
        · have hat : a ((y - 1) / 2) = B + (2 * ((y - 1) / 2) + 1) := by
            rw [ha, ite_eq_right (by omega)]
          rcases hr with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨(y - 1) / 2, by omega, by omega⟩)))
          · exact Or.inr (Or.inr (Or.inr ⟨(y - 1) / 2, by omega, by omega⟩))
  · have := (k2 t (by omega)).2.1
    simp only [ha] at this
    rw [ite_eq_left ht] at this
    refine m5 _ _ ?_ (by omega) (by omega)
    convert this using 1 <;> omega
  · have := (k2 t (by omega)).2.1
    simp only [ha] at this
    rw [ite_eq_right (by omega)] at this
    refine m5 _ _ ?_ (by omega) (by omega)
    convert this using 1 <;> omega

/-- A remainder of less than one row, for `i` odd. -/
theorem rows_short {m f : ℕ} (hm : 1 ≤ m) (hf : f ≤ m) (hj : 2 * m + 1 ≤ j + 1) :
    ∃ l, Rows (2 * m + 1) j (j + 2 * f) (2 * m - 2 * f) l := by
  obtain ⟨h1, h2⟩ := state_range (2 * m + 1) j
  obtain ⟨B, hB⟩ : ∃ B, j + 1 = B + (2 * m + 1) := ⟨j + 1 - (2 * m + 1), by omega⟩
  obtain ⟨l1, g1, g2, g3⟩ := h1.detours (by omega) f (fun t => B + 2 * t)
    (fun t ht => h2 _ (by omega)) (fun t ht => by simp only [Set.mem_ofPred_eq]; omega)
    (fun t ht t' ht' htt => by omega)
  refine ⟨l1, g1.congr fun x => ?_, by omega, by omega, fun t ht => ?_, fun t ht ht' => ?_⟩
  · simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (h | ⟨t, ht, h⟩) <;> omega
    · intro hx
      by_cases c1 : x ≤ j
      · exact Or.inl c1
      · exact Or.inr ⟨(x - j - 1) / 2, by omega, by omega⟩
  · exact g3 _ _ (by omega) (h2 _ (by omega)) fun t' ht' h3 => by omega
  · have := (g2 (t - (m - f)) (by omega)).2.1
    convert this using 1 <;> omega

/-- A remainder of more than one row, for `i` odd. -/
theorem rows_long {m g : ℕ} (hg : g < m) (hj : 2 * m + 1 ≤ j + 1) :
    ∃ l, Rows (2 * m + 1) j (j + (2 * m + 1) + (2 * g + 1)) (2 * m) l := by
  obtain ⟨h1, h2⟩ := state_range (2 * m + 1) j
  obtain ⟨B, hB⟩ : ∃ B, j + 1 = B + (2 * m + 1) := ⟨j + 1 - (2 * m + 1), by omega⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, ∀ t, a t = if t < g then B + 2 * t else B + (2 * t + 1) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨l1, g1, g2, g3⟩ := h1.detours (by omega) m a
    (fun t ht => h2 _ (by rw [ha]; split_ifs <;> omega))
    (fun t ht => by simp only [Set.mem_ofPred_eq, ha]; split_ifs <;> omega)
    (fun t ht t' ht' htt => by simp only [ha]; split_ifs <;> omega)
  obtain ⟨l2, k1, k2, k3⟩ := g1.detours (by omega) g (fun t => a t + (2 * m + 1))
    (fun t ht => by
      have := (g2 t (by omega)).2.1
      rwa [show a t + 1 + (2 * m + 1) = a t + (2 * m + 1) + 1 by omega] at this)
    (fun t ht => by
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, ha]
      refine ⟨⟨by split_ifs ; omega, fun t' ht' => ?_⟩, by split_ifs ; omega, fun t' ht' => ?_⟩ <;>
        split_ifs <;> omega)
    (fun t ht t' ht' htt => by simp only [ha]; split_ifs ; omega)
  -- the last two numbers go beside the column before them
  have hv : Nb l2 (j + 2 * g) (j + 2 * g + (2 * m + 1)) := by
    rcases Nat.eq_zero_or_pos g with rfl | hs
    · refine k3 _ _ (by omega) ?_ fun t ht => absurd ht (Nat.not_lt_zero t)
      have := (g2 (m - 1) (by omega)).2.2
      simp only [ha] at this
      rw [ite_eq_right (by omega)] at this
      convert this using 1 <;> omega
    · have := (k2 (g - 1) (by omega)).2.2
      simp only [ha] at this
      rw [ite_eq_left (by omega)] at this
      convert this using 1 <;> omega
  obtain ⟨l3, m1, m2, m3, m4, m5⟩ := k1.detour (c := j + 2 * g + 1)
    (d := j + 2 * g + 1 + (2 * m + 1)) hv
    (by
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, ha]
      refine ⟨⟨by omega, fun t' ht' => ?_⟩, fun t' ht' => ?_⟩ <;> split_ifs <;> omega)
    (by
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, ha]
      refine ⟨⟨by omega, fun t' ht' => ?_⟩, fun t' ht' => ?_⟩ <;> split_ifs <;> omega)
    (by omega) (by unfold Step; omega) (by unfold Step; omega) (by unfold Step; omega) (by omega)
  refine ⟨l3, m1.congr fun x => ?_, by omega, by omega, fun t ht => ?_, fun t ht ht' => by omega⟩
  · simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro (h | h | (h | ⟨t, ht, h⟩) | ⟨t, ht, h⟩)
      · omega
      · omega
      · omega
      · rw [ha] at h; split_ifs at h <;> omega
      · rw [ha] at h; split_ifs at h ; omega
    · intro hx
      by_cases c1 : x ≤ j
      · exact Or.inr (Or.inr (Or.inl (Or.inl c1)))
      by_cases c2 : x = j + 2 * g + 1
      · exact Or.inl c2
      by_cases c3 : x = j + 2 * g + 1 + (2 * m + 1)
      · exact Or.inr (Or.inl c3)
      by_cases c4 : x < j + 2 * g + 1
      · refine Or.inr (Or.inr (Or.inl (Or.inr ⟨(x - j - 1) / 2, by omega, ?_⟩)))
        rw [ha, ite_eq_left (by omega)]; omega
      by_cases c5 : x < j + 1 + (2 * m + 1)
      · refine Or.inr (Or.inr (Or.inl (Or.inr ⟨(x - j - 2) / 2, by omega, ?_⟩)))
        rw [ha, ite_eq_right (by omega)]; omega
      · refine Or.inr (Or.inr (Or.inr ⟨(x - j - 1 - (2 * m + 1)) / 2, by omega, ?_⟩))
        rw [ha, ite_eq_left (by omega)]; omega
  · refine m5 _ _ ?_ (by omega) (by omega)
    by_cases c1 : g + t < m
    · refine k3 _ _ (by omega) ?_ fun t' ht' h3 => ?_
      · have := (g2 (g + t) c1).2.1
        rw [ha, ite_eq_right (by omega)] at this
        convert this using 1 <;> omega
      · rw [ha, ite_eq_left ht'] at h3; omega
    · have := (k2 (g + t - m) (by omega)).2.1
      simp only [ha] at this
      rw [ite_eq_left (by omega)] at this
      convert this using 1 <;> omega

/-- **Two numbers more**, for `i` even. -/
theorem state_even (hi : 2 ≤ i) (heven : i % 2 = 0) (hj : i ≤ j + 1) (f : ℕ) :
    ∃ l, State i j {x | x ≤ j + 2 * f} l ∧
      ∀ t, 2 * t + 2 ≤ i → Nb l (j + 2 * f + 1 - i + 2 * t) (j + 2 * f + 1 - i + 2 * t + 1) := by
  induction f with
  | zero =>
    obtain ⟨h1, h2⟩ := state_range i j
    exact ⟨_, h1, fun t ht => h2 _ (by omega)⟩
  | succ f ih =>
    obtain ⟨l, h1, h2⟩ := ih
    obtain ⟨l', k1, -, k2, -, k3⟩ := h1.detour (c := j + 2 * f + 1) (d := j + 2 * f + 1 + 1)
      (h2 0 (by omega)) (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) (by omega) (by unfold Step; omega)
      (by unfold Step; omega) (by unfold Step; omega) (by omega)
    refine ⟨l', k1.congr fun x => ?_, fun t ht => ?_⟩
    · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]; omega
    · by_cases c1 : 2 * t + 4 ≤ i
      · refine k3 _ _ ?_ (by omega) (by omega)
        have := h2 (t + 1) (by omega)
        convert this using 1 <;> omega
      · convert k2 using 1 <;> omega

/-- The path as a list, for every `i`. -/
theorem exists_state (hi : 2 ≤ i) (hj : i ≤ j + 1) {M : ℕ} (hM : j ≤ M) (he : (M - j) % 2 = 0) :
    ∃ l, State i j {x | x ≤ M} l := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · obtain ⟨l, h1, -⟩ := state_even hi h hj ((M - j) / 2)
    exact ⟨l, h1.congr fun x => by simp only [Set.mem_ofPred_eq]; omega⟩
  · obtain ⟨m, rfl⟩ : ∃ m, i = 2 * m + 1 := ⟨i / 2, by omega⟩
    have key : ∀ h r, r < 2 * (2 * m + 1) → r % 2 = 0 →
        ∃ s l, Rows (2 * m + 1) j (j + r + h * (2 * (2 * m + 1))) s l := by
      intro h r hr hr2
      induction h with
      | zero =>
        rw [Nat.zero_mul, Nat.add_zero]
        by_cases c1 : r < 2 * m + 1
        · obtain ⟨f, rfl⟩ : ∃ f, r = 2 * f := ⟨r / 2, by omega⟩
          exact ⟨_, rows_short (by omega) (by omega) hj⟩
        · obtain ⟨g, hg⟩ : ∃ g, r = 2 * m + 1 + (2 * g + 1) :=
            ⟨(r - (2 * m + 1)) / 2, by omega⟩
          rw [hg, ← Nat.add_assoc]
          exact ⟨_, rows_long (by omega) hj⟩
      | succ h ih =>
        obtain ⟨s, l, hl⟩ := ih
        obtain ⟨l', hl'⟩ := hl.add hi (by omega) (by omega)
        exact ⟨s, l', by
          rw [show j + r + (h + 1) * (2 * (2 * m + 1)) =
            j + r + h * (2 * (2 * m + 1)) + 2 * (2 * m + 1) by ring]
          exact hl'⟩
    obtain ⟨s, l, hl⟩ := key ((M - j) / (2 * (2 * m + 1))) ((M - j) % (2 * (2 * m + 1)))
      (Nat.mod_lt _ (by omega)) (by rw [Nat.mod_mul_right_mod]; exact he)
    have := Nat.mod_add_div' (M - j) (2 * (2 * m + 1))
    exact ⟨l, hl.state.congr fun x => by simp only [Set.mem_ofPred_eq]; omega⟩

private theorem units_eq (l : List ℕ) : units l = ∑ k ∈ Finset.range (l.length - 1),
    if l.getD (k + 1) 0 = l.getD k 0 + 1 ∨ l.getD k 0 = l.getD (k + 1) 0 + 1 then 1 else 0 := by
  induction l with
  | nil => simp [units]
  | cons x l ih =>
    cases l with
    | nil => simp [units]
    | cons y l =>
      simp only [units, ih, List.length_cons, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ']
      exact Nat.add_comm _ _

/-- **Paths through an interval by steps `1` and `i`, with a given end.** For `2 ≤ i ≤ j + 1` and
`j ≤ M` with `M - j` even, the numbers `0, …, M` have an order `v 0, …, v M` with `v 0 = 0`,
`v M = j`, whose steps are `± 1` and `± i`, at least `j` of them `± 1`. -/
theorem exists_interval_path (hi : 2 ≤ i) (hj : i ≤ j + 1) {M : ℕ} (hM : j ≤ M)
    (he : (M - j) % 2 = 0) :
    ∃ v : ℕ → ℕ, v 0 = 0 ∧ v M = j ∧ (∀ k ≤ M, v k ≤ M) ∧
      (∀ k ≤ M, ∀ k' ≤ M, v k = v k' → k = k') ∧ (∀ k < M, Step i (v k) (v (k + 1))) ∧
        j ≤ ∑ k ∈ Finset.range M, if v (k + 1) = v k + 1 ∨ v k = v (k + 1) + 1 then 1 else 0 := by
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := exists_state hi hj hM he
  have hlen : l.length = M + 1 := by
    rw [← List.toFinset_card_of_nodup h1, ← Finset.card_range (M + 1)]
    congr 1
    ext x
    rw [List.mem_toFinset, h2, Set.mem_ofPred_eq, Finset.mem_range, Nat.lt_succ_iff]
  have hget : ∀ k ≤ M, ∃ hk : k < l.length, l.getD k 0 = l[k] := fun k hk => by
    have hk' : k < l.length := by omega
    exact ⟨hk', by simp [List.getD, hk']⟩
  refine ⟨fun k => l.getD k 0, ?_, ?_, fun k hk => ?_, fun k hk k' hk' h => ?_, fun k hk => ?_, ?_⟩
  · cases l with
    | nil => simp at hlen
    | cons x l => simpa using h4
  · obtain ⟨hk, h⟩ := hget M le_rfl
    rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel, List.getElem?_eq_getElem hk] at h5
    simp only [h]
    exact Option.some.inj h5
  · obtain ⟨hk, h⟩ := hget k hk
    simp only [h]
    exact (h2 _).1 (List.getElem_mem hk)
  · obtain ⟨hk, e⟩ := hget k hk
    obtain ⟨hk', e'⟩ := hget k' hk'
    simp only [e, e'] at h
    exact (h1.getElem_inj_iff).1 h
  · obtain ⟨hk1, e⟩ := hget k hk.le
    obtain ⟨hk2, e'⟩ := hget (k + 1) hk
    simp only [e, e']
    exact List.isChain_iff_getElem.1 h3 k hk2
  · rw [units_eq, hlen, Nat.add_sub_cancel] at h6
    exact h6

end IntervalDetours
