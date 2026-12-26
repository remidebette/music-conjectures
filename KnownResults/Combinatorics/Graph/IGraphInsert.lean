module

public import KnownResults.Combinatorics.Graph.IGraphPattern

/-!
# Patterns with more rows or columns

A good pattern stays good when rows are inserted in it, if every line that crosses the cut is still linked through the
new rows, and every new place is linked to an old one. Two blocks of new rows are used:

* **`SimpleGraph.GridPattern.Good.four`**: four rows, where the cut leaves out the inner edges of columns `x` and `x +
  1` only.
* **`SimpleGraph.GridPattern.Good.two`**: two rows, on three columns, where the cut leaves out the inner edge of column
  1 only.
* **`SimpleGraph.GridPattern.Good.transpose`**: rows and columns, and the outer and inner copies, exchanged.

The condition on the cut holds again in the new pattern, so that a small pattern gives one for every size in its class.

**Source.** Ours.
-/

@[expose] public section

namespace SimpleGraph.GridPattern

variable {P : GridPattern}

/-! ### Inserting rows -/

/-- The place of an old row. -/
def lift (q m j : ℕ) : ℕ := if j ≤ q then j else j + m

/-- `m` rows inserted after row `q`. -/
def insert (P : GridPattern) (q m : ℕ) (O I : ℕ → ℕ → Bool) : GridPattern where
  W := P.W
  T := P.T + m
  ρ := P.ρ
  ρ' := P.ρ'
  τ l := if l ≤ q then lift q m (P.τ l) else if l ≤ q + m then l else lift q m (P.τ (l - m))
  τ' l := if l ≤ q then lift q m (P.τ' l) else if l ≤ q + m then l else lift q m (P.τ' (l - m))
  O c l := if l ≤ q then P.O c l else if l ≤ q + m then O c (l - (q + 1)) else P.O c (l - m)
  I c l := if l ≤ q then P.I c l else if l ≤ q + m then I c (l - (q + 1)) else P.I c (l - m)

section

variable {q m : ℕ} {O I : ℕ → ℕ → Bool}

theorem lift_of_le {j : ℕ} (h : j ≤ q) : lift q m j = j := ite_eq_left h

theorem lift_of_lt {j : ℕ} (h : q < j) : lift q m j = j + m := ite_eq_right (by omega)

theorem insert_O_lift (c l : ℕ) : (P.insert q m O I).O c (lift q m l) = P.O c l := by
  rcases le_or_gt l q with h | h
  · simp [insert, lift_of_le h, h]
  · simp [insert, lift_of_lt h, show ¬ l + m ≤ q by omega, show ¬ l ≤ q by omega]

theorem insert_I_lift (c l : ℕ) : (P.insert q m O I).I c (lift q m l) = P.I c l := by
  rcases le_or_gt l q with h | h
  · simp [insert, lift_of_le h, h]
  · simp [insert, lift_of_lt h, show ¬ l + m ≤ q by omega, show ¬ l ≤ q by omega]

theorem insert_τ_lift (l : ℕ) : (P.insert q m O I).τ (lift q m l) = lift q m (P.τ l) := by
  rcases le_or_gt l q with h | h
  · simp [insert, lift_of_le h, h]
  · simp [insert, lift_of_lt h, show ¬ l + m ≤ q by omega, show ¬ l ≤ q by omega]

theorem insert_τ'_lift (l : ℕ) : (P.insert q m O I).τ' (lift q m l) = lift q m (P.τ' l) := by
  rcases le_or_gt l q with h | h
  · simp [insert, lift_of_le h, h]
  · simp [insert, lift_of_lt h, show ¬ l + m ≤ q by omega, show ¬ l ≤ q by omega]

theorem insert_O_new (c : ℕ) {i : ℕ} (hi : i < m) : (P.insert q m O I).O c (q + 1 + i) = O c i := by
  simp [insert, show ¬ q + 1 + i ≤ q by omega, show q + 1 + i ≤ q + m by omega]

theorem insert_I_new (c : ℕ) {i : ℕ} (hi : i < m) : (P.insert q m O I).I c (q + 1 + i) = I c i := by
  simp [insert, show ¬ q + 1 + i ≤ q by omega, show q + 1 + i ≤ q + m by omega]

theorem insert_τ_new {i : ℕ} (hi : i < m) : (P.insert q m O I).τ (q + 1 + i) = q + 1 + i := by
  simp [insert, show ¬ q + 1 + i ≤ q by omega, show q + 1 + i ≤ q + m by omega]

theorem insert_τ'_new {i : ℕ} (hi : i < m) : (P.insert q m O I).τ' (q + 1 + i) = q + 1 + i := by
  simp [insert, show ¬ q + 1 + i ≤ q by omega, show q + 1 + i ≤ q + m by omega]

theorem insert_Ol_lift (c l : ℕ) : (P.insert q m O I).Ol c (lift q m l) = P.Ol c l := by
  unfold Ol
  split_ifs with h
  · rw [insert_τ'_lift, insert_O_lift]; rfl
  · exact insert_O_lift _ _

/-- Every row is an old one or a new one. -/
theorem row_cases {l : ℕ} (hl : l < P.T + m) (hq : q < P.T) :
    (∃ j < P.T, l = lift q m j) ∨ ∃ i < m, l = q + 1 + i := by
  rcases le_or_gt l q with h | h
  · exact .inl ⟨l, by omega, (lift_of_le h).symm⟩
  rcases le_or_gt l (q + m) with h' | h'
  · exact .inr ⟨l - (q + 1), by omega, by omega⟩
  · exact .inl ⟨l - m, by omega, by rw [lift_of_lt (by omega)]; omega⟩

theorem lift_lt {j : ℕ} (hj : j < P.T) : lift q m j < P.T + m := by unfold lift; split_ifs <;> omega

theorem insert_Id_lift (hm : 0 < m) (hq : q + 1 < P.T) (htop : ∀ c < P.W,
    I c (m - 1) = P.I c q) {c l : ℕ} (hc : c < P.W) :
    (P.insert q m O I).Id c (lift q m l) = P.Id c l := by
  rcases Nat.eq_zero_or_pos l with rfl | h0
  · rw [lift_of_le (Nat.zero_le q)]
    simp only [Id, ite_true]
    have : (P.insert q m O I).T - 1 = lift q m (P.T - 1) := by
      rw [lift_of_lt (by omega)]; change P.T + m - 1 = _; omega
    rw [this]
    exact insert_I_lift _ _
  rcases lt_trichotomy l (q + 1) with h | rfl | h
  · rw [lift_of_le (by omega), Id, Id, ite_eq_right h0.ne', ite_eq_right h0.ne', ← lift_of_le (m := m) (by
      omega : l - 1 ≤ q),
      insert_I_lift, lift_of_le (by omega)]
  · rw [lift_of_lt (by omega), Id, Id, ite_eq_right (by omega), ite_eq_right (by omega),
      show q + 1 + m - 1 = q + 1 + (m - 1) by omega, insert_I_new _ (by omega), htop c hc, Nat.add_sub_cancel]
  · rw [lift_of_lt (by omega), Id, Id, ite_eq_right (by omega), ite_eq_right (by omega),
      show l + m - 1 = lift q m (l - 1) by rw [lift_of_lt (by omega)]; omega, insert_I_lift]

/-- **Inserting rows in a good pattern.** -/
theorem Good.insert (hP : P.Good) (hm : 0 < m) (hq : q + 1 < P.T) (htop : ∀ c < P.W, I c (m - 1) = P.I c q)
    (htwo : ∀ c < P.W, ∀ i < m,
      (O c i && (if c = 0 then O (P.W - 1) i else O (c - 1) i)) = false ∧
      (I c i && (if i = 0 then P.I c q else I c (i - 1))) = false ∧
      (O c i || (if c = 0 then O (P.W - 1) i else O (c - 1) i)) = (I c i || (if i = 0 then P.I c q else I c (i - 1))))
    (hthrough : ∀ c < P.W, P.I c q = false → (P.insert q m O I).Linked (true, c, q) (true, c, q + 1 + m))
    (hnew : ∀ e, ∀ c < P.W, ∀ i < m, ∃ e', ∃ c' < P.W, ∃ l < P.T,
      (P.insert q m O I).Linked (e, c, q + 1 + i) (e', c', lift q m l)) :
    (P.insert q m O I).Good := by
  have hT : (P.insert q m O I).T = P.T + m := rfl
  have hW : (P.insert q m O I).W = P.W := rfl
  have hlink : ∀ x y, P.Linked x y → (P.insert q m O I).Linked (x.1, x.2.1, lift q m x.2.2) (y.1, y.2.1,
      lift q m y.2.2) := by
    intro x y h
    induction h with
    | refl x => exact .refl _
    | symm x y _ h => exact Linked.symm h
    | trans x y z _ _ h h' => exact Linked.trans h h'
    | rel x y h =>
      rcases h with @⟨c, l, hc, hl, h⟩ | @⟨c, l, hc, hl, h⟩ | @⟨c, l, hc, hl, h⟩
      · have := Link.outer (P := P.insert q m O I) hc (lift_lt hl) (by rw [insert_O_lift]; exact h)
        unfold right at this ⊢
        rw [hW, insert_τ_lift] at this
        split_ifs at this ⊢ <;> exact .rel _ _ this
      · rcases eq_or_ne l q with rfl | hlq
        · have h1 := hthrough c hc h
          unfold up
          rw [ite_eq_left hq]
          change (P.insert l m O I).Linked (true, c, lift l m l) (true, c, lift l m (l + 1))
          rwa [lift_of_le le_rfl, lift_of_lt (by omega)]
        · have := Link.inner (P := P.insert q m O I) hc (lift_lt hl) (by rw [insert_I_lift]; exact h)
          unfold up at this ⊢
          rw [hT] at this
          have h2 : lift q m l + 1 < P.T + m ↔ l + 1 < P.T := by unfold lift; split_ifs <;> omega
          have h3 : lift q m l + 1 = lift q m (l + 1) := by unfold lift; split_ifs <;> omega
          have h4 : lift q m 0 = 0 := lift_of_le (Nat.zero_le q)
          by_cases h5 : l + 1 < P.T
          · rw [ite_eq_left (h2.2 h5), h3] at this
            rw [ite_eq_left h5]
            exact .rel _ _ this
          · rw [ite_eq_right (mt h2.1 h5)] at this
            rw [ite_eq_right h5]
            change (P.insert q m O I).Linked (true, c, lift q m l) (true, P.ρ c, lift q m 0)
            rw [h4]
            exact .rel _ _ this
      · exact .rel _ _ (.spoke hc (lift_lt hl) (by rw [insert_O_lift, insert_Ol_lift]; exact h))
  refine ⟨hP.posW, by rw [hT]; omega, hP.ρ_lt, fun l hl => ?_, fun c hc l hl => ?_, fun e c hc l hl => ?_⟩
  · rcases row_cases (by rwa [hT] at hl) (by omega : q < P.T) with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [insert_τ_lift]; exact lift_lt (hP.τ_lt j hj)
    · rw [insert_τ_new hi]; exact hl
  · rcases row_cases (by rwa [hT] at hl) (by omega : q < P.T) with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [insert_O_lift, insert_Ol_lift, insert_I_lift, insert_Id_lift hm hq htop hc]
      exact hP.two c hc j hj
    · have h1 : (P.insert q m O I).Ol c (q + 1 + i) = if c = 0 then O (P.W - 1) i else O (c - 1) i := by
        unfold Ol
        rw [insert_τ'_new hi, insert_O_new _ hi, insert_O_new _ hi]; rfl
      have h2 : (P.insert q m O I).Id c (q + 1 + i) = if i = 0 then P.I c q else I c (i - 1) := by
        unfold Id
        rw [ite_eq_right (by omega)]
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · rw [ite_eq_left rfl, show q + 1 + 0 - 1 = lift q m q by rw [lift_of_le le_rfl]; omega, insert_I_lift]
        · rw [ite_eq_right h0.ne', show q + 1 + i - 1 = q + 1 + (i - 1) by omega, insert_I_new _ (by omega)]
      rw [insert_O_new _ hi, insert_I_new _ hi, h1, h2]
      exact htwo c hc i hi
  · have old : ∀ e, ∀ c < P.W, ∀ j < P.T, (P.insert q m O I).Linked (e, c, lift q m j) (false, 0, 0) :=
      fun e c hc j hj => by
        have := hlink _ _ (hP.linked e c hc j hj)
        rwa [show lift q m 0 = 0 from lift_of_le (Nat.zero_le q)] at this
    rcases row_cases (by rwa [hT] at hl) (by omega : q < P.T) with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · exact old e c hc j hj
    · obtain ⟨e', c', hc', l', hl', h⟩ := hnew e c hc i hi
      exact h.trans (old e' c' hc' l' hl')

end

/-! ### Four rows -/

/-- The outer edges left out on the four new rows. -/
def fourO (x c i : ℕ) : Bool := if i = 0 ∨ i = 3 then c = x else c + 1 = x

/-- The inner edges left out above the four new rows. -/
def fourI (x c i : ℕ) : Bool := if i = 1 then c + 1 = x ∨ c = x else if i = 3 then c = x ∨ c = x + 1 else false

/-- **Four more rows.** -/
theorem Good.four (hP : P.Good) {q x : ℕ} (hx : 1 ≤ x) (hxW : x + 1 < P.W) (hq : q + 1 < P.T)
    (h : ∀ c < P.W, P.I c q = decide (c = x ∨ c = x + 1)) : (P.insert q 4 (fourO x) (fourI x)).Good := by
  obtain ⟨x, rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
  set Q := P.insert q 4 (fourO (x + 1)) (fourI (x + 1)) with hQ
  have hT : Q.T = P.T + 4 := rfl
  have hW : Q.W = P.W := rfl
  -- the outer cycle of a new row
  have row : ∀ i < 4, ∀ c < P.W, ∀ c' < P.W, Q.Linked (false, c, q + 1 + i) (false, c', q + 1 + i) :=
    fun i hi c hc c' hc' => by
      refine linked_row (z := if i = 0 ∨ i = 3 then x + 1 else x) (show q + 1 + i < P.T + 4 by omega) (insert_τ_new hi)
        (fun c _ h1 => ?_) hc hc'
      rw [insert_O_new _ hi, fourO] at h1
      split_ifs at h1 ⊢ <;> simpa using h1
  have spoke : ∀ i < 4, ∀ c < P.W, (c = (if i = 0 ∨ i = 3 then x + 1 else x) ∨ c =
      (if i = 0 ∨ i = 3 then x + 1 else x) + 1) →
      Q.Linked (false, c, q + 1 + i) (true, c, q + 1 + i) := fun i hi c hc h1 => by
    refine linked_spoke hc (by omega) ?_
    unfold Ol
    rw [insert_τ'_new hi, insert_O_new _ hi, insert_O_new _ hi, insert_O_new _ hi]
    unfold fourO
    split_ifs at h1 ⊢ <;> simp <;> omega
  have line : ∀ i < 4, ∀ c < P.W, fourI (x + 1) c i = false → Q.Linked (true, c, q + 1 + i) (true, c, q + 1 + i + 1) :=
    fun i hi c hc h1 => linked_inner hc (by omega) (by rw [insert_I_new _ hi]; exact h1)
  have foot : ∀ c < P.W, P.I c q = false → Q.Linked (true, c, q) (true, c, q + 1) := fun c hc h1 =>
    linked_inner hc (by omega) (by
      have h2 := insert_I_lift (P := P) (q := q) (m := 4) (O := fourO (x + 1)) (I := fourI (x + 1)) c q
      rw [lift_of_le le_rfl] at h2; exact h2.trans h1)
  -- the four rows are linked
  have s00 := spoke 0 (by omega) (x + 1) (by omega) (by simp)
  have s01 := spoke 0 (by omega) (x + 2) (by omega) (by simp)
  have s10 := spoke 1 (by omega) x (by omega) (by simp)
  have s11 := spoke 1 (by omega) (x + 1) (by omega) (by simp)
  have s20 := spoke 2 (by omega) x (by omega) (by simp)
  have s21 := spoke 2 (by omega) (x + 1) (by omega) (by simp)
  have s30 := spoke 3 (by omega) (x + 1) (by omega) (by simp)
  have s31 := spoke 3 (by omega) (x + 2) (by omega) (by simp)
  have l0 : ∀ c < P.W, Q.Linked (true, c, q + 1 + 0) (true, c, q + 1 + 1) := fun c hc => line 0 (by omega) c hc (by
      simp [fourI])
  have l2 : ∀ c < P.W, Q.Linked (true, c, q + 1 + 2) (true, c, q + 1 + 3) := fun c hc => line 2 (by omega) c hc (by
      simp [fourI])
  have l1 : ∀ c < P.W, c ≠ x → c ≠ x + 1 → Q.Linked (true, c, q + 1 + 1) (true, c, q + 1 + 2) := fun c hc h1 h2 =>
    line 1 (by omega) c hc (by simp [fourI]; omega)
  have l3 : ∀ c < P.W, c ≠ x + 1 → c ≠ x + 2 → Q.Linked (true, c, q + 1 + 3) (true, c, q + 1 + 4) := fun c hc h1 h2 =>
    line 3 (by omega) c hc (by simp [fourI]; omega)
  have r01 : Q.Linked (false, x + 1, q + 1 + 0) (false, x + 1, q + 1 + 1) :=
    (s00.trans (l0 _ (by omega))).trans s11.symm
  have r23 : Q.Linked (false, x + 1, q + 1 + 2) (false, x + 1, q + 1 + 3) :=
    (s21.trans (l2 _ (by omega))).trans s30.symm
  have r03 : Q.Linked (false, x + 2, q + 1 + 0) (false, x + 2, q + 1 + 3) :=
    (((s01.trans (l0 _ (by omega))).trans (l1 _ (by omega) (by omega) (by omega))).trans (l2 _ (by
        omega))).trans s31.symm
  have hub : ∀ i < 4, ∀ c < P.W, Q.Linked (false, c, q + 1 + i) (false, 0, q + 1 + 0) := fun i hi c hc => by
    have g0 := row 0 (by omega) (x + 1) (by omega) 0 (by omega)
    have g3 : Q.Linked (false, x + 2, q + 1 + 3) (false, 0, q + 1 + 0) :=
      r03.symm.trans (row 0 (by omega) (x + 2) (by omega) 0 (by omega))
    interval_cases i
    · exact row 0 (by omega) c hc 0 (by omega)
    · exact (row 1 (by omega) c hc (x + 1) (by omega)).trans (r01.symm.trans g0)
    · exact (row 2 (by omega) c hc (x + 1) (by omega)).trans
        (r23.trans ((row 3 (by omega) (x + 1) (by omega) (x + 2) (by omega)).trans g3))
    · exact (row 3 (by omega) c hc (x + 2) (by omega)).trans g3
  have down : Q.Linked (false, 0, q + 1 + 0) (true, x, q) :=
    (((foot x (by omega) (by rw [h x (by omega)]; simp; omega)).trans (l0 x (by omega))).trans
      (s10.symm.trans (hub 1 (by omega) x (by omega)))).symm
  refine hP.insert (by omega) hq (fun c hc => ?_) (fun c hc i hi => ?_) (fun c hc h1 => ?_) (fun e c hc i hi => ?_)
  · rw [h c hc]; simp [fourI]
  · rw [h c hc]
    interval_cases i <;> rcases c with _ | c <;> refine ⟨?_, ?_, ?_⟩ <;> rw [Bool.eq_iff_iff] <;>
      simp [fourO, fourI] <;> omega
  · -- the lines that cross
    rw [h c hc] at h1
    have h2 : c ≠ x + 1 ∧ c ≠ x + 2 := by simpa using h1
    rcases eq_or_ne c x with rfl | h3
    · exact ((down.symm.trans (hub 2 (by omega) c hc).symm).trans s20).trans ((l2 c hc).trans (l3 c hc h2.1 h2.2))
    · exact ((((foot c hc (by rw [h c hc]; simpa using h2)).trans (l0 c hc)).trans (l1 c hc h3 h2.1)).trans
        (l2 c hc)).trans
        (l3 c hc h2.1 h2.2)
  · have far : ∀ i < 4, ∀ c < P.W, ∃ e', ∃ c' < P.W, ∃ l < P.T, Q.Linked (true, c, q + 1 + i) (e', c', lift q 4 l) := by
      intro i hi c hc
      have via : Q.Linked (true, c, q + 1 + i) (false, 0, q + 1 + 0) →
          ∃ e', ∃ c' < P.W, ∃ l < P.T, Q.Linked (true, c, q + 1 + i) (e', c', lift q 4 l) := fun h1 =>
        ⟨true, x, by omega, q, by omega, by rw [lift_of_le le_rfl]; exact h1.trans down⟩
      by_cases h2 : c = x ∨ c = x + 1 ∨ c = x + 2
      · refine via ?_
        rcases h2 with rfl | rfl | rfl <;> interval_cases i
        · exact (l0 _ hc).trans (s10.symm.trans (hub 1 (by omega) _ hc))
        · exact s10.symm.trans (hub 1 (by omega) _ hc)
        · exact s20.symm.trans (hub 2 (by omega) _ hc)
        · exact (l2 _ hc).symm.trans (s20.symm.trans (hub 2 (by omega) _ hc))
        · exact s00.symm.trans (hub 0 (by omega) _ hc)
        · exact s11.symm.trans (hub 1 (by omega) _ hc)
        · exact s21.symm.trans (hub 2 (by omega) _ hc)
        · exact s30.symm.trans (hub 3 (by omega) _ hc)
        · exact s01.symm.trans (hub 0 (by omega) _ hc)
        · exact (l0 _ hc).symm.trans (s01.symm.trans (hub 0 (by omega) _ hc))
        · exact (l2 _ hc).trans (s31.symm.trans (hub 3 (by omega) _ hc))
        · exact s31.symm.trans (hub 3 (by omega) _ hc)
      · have f := foot c hc (by rw [h c hc]; simp; omega)
        refine ⟨true, c, hc, q, by omega, ?_⟩
        rw [lift_of_le le_rfl]
        interval_cases i
        · exact f.symm
        · exact (f.trans (l0 c hc)).symm
        · exact ((f.trans (l0 c hc)).trans (l1 c hc (by omega) (by omega))).symm
        · exact (((f.trans (l0 c hc)).trans (l1 c hc (by omega) (by omega))).trans (l2 c hc)).symm
    cases e
    · exact ⟨true, x, by omega, q, by omega, by rw [lift_of_le le_rfl]; exact (hub i hi c hc).trans down⟩
    · exact far i hi c hc

/-! ### Two rows on three columns -/

/-- **Two more rows**, on three columns. -/
theorem Good.two_rows (hP : P.Good) (hW3 : P.W = 3) {q : ℕ} (hq : q + 1 < P.T) (h : ∀ c < 3, P.I c q = decide (c = 1)) :
    (P.insert q 2 (fun c _ => c = 1) (fun c i => if i = 0 then c = 2 else c = 1)).Good := by
  set O : ℕ → ℕ → Bool := fun c _ => c = 1
  set I : ℕ → ℕ → Bool := fun c i => if i = 0 then c = 2 else c = 1
  set Q := P.insert q 2 O I with hQ
  have hT : Q.T = P.T + 2 := rfl
  have hW : Q.W = 3 := hW3
  have row : ∀ i < 2, ∀ c < 3, ∀ c' < 3, Q.Linked (false, c, q + 1 + i) (false, c', q + 1 + i) :=
    fun i hi c hc c' hc' => by
      refine linked_row (z := 1) (show q + 1 + i < P.T + 2 by omega) (insert_τ_new hi) (fun c _ h1 => ?_)
        (show c < P.W by omega) (show c' < P.W by omega)
      rw [insert_O_new _ hi] at h1
      simpa [O] using h1
  have spoke : ∀ i < 2, ∀ c < 3, c ≠ 0 → Q.Linked (false, c, q + 1 + i) (true, c, q + 1 + i) := fun i hi c hc h1 => by
    refine linked_spoke (by omega) (by omega) ?_
    unfold Ol
    rw [insert_τ'_new hi, insert_O_new _ hi, insert_O_new _ hi, insert_O_new _ hi, ite_eq_right h1]
    simp only [O, Bool.or_eq_true, decide_eq_true_eq]
    omega
  have line : ∀ i < 2, ∀ c < 3, I c i = false → Q.Linked (true, c, q + 1 + i) (true, c, q + 1 + i + 1) :=
    fun i hi c hc h1 => linked_inner (by omega) (by omega) (by rw [insert_I_new _ hi]; exact h1)
  have foot : ∀ c < 3, c ≠ 1 → Q.Linked (true, c, q) (true, c, q + 1) := fun c hc h1 =>
    linked_inner (by omega) (by omega) (by
      have h2 := insert_I_lift (P := P) (q := q) (m := 2) (O := O) (I := I) c q
      rw [lift_of_le le_rfl] at h2; exact h2.trans (by rw [h c hc]; simpa using h1))
  have f0 := foot 0 (by omega) (by omega)
  have f2 := foot 2 (by omega) (by omega)
  have a0 : Q.Linked (true, 0, q + 1 + 0) (true, 0, q + 1 + 1) := line 0 (by omega) 0 (by omega) (by simp [I])
  have a1 : Q.Linked (true, 1, q + 1 + 0) (true, 1, q + 1 + 1) := line 0 (by omega) 1 (by omega) (by simp [I])
  have b0 : Q.Linked (true, 0, q + 1 + 1) (true, 0, q + 1 + 2) := line 1 (by omega) 0 (by omega) (by simp [I])
  have b2 : Q.Linked (true, 2, q + 1 + 1) (true, 2, q + 1 + 2) := line 1 (by omega) 2 (by omega) (by simp [I])
  have s01 := spoke 0 (by omega) 1 (by omega) (by omega)
  have s02 := spoke 0 (by omega) 2 (by omega) (by omega)
  have s11 := spoke 1 (by omega) 1 (by omega) (by omega)
  have s12 := spoke 1 (by omega) 2 (by omega) (by omega)
  -- the two rows, seen from the foot of column 2
  have r0 : ∀ c < 3, Q.Linked (false, c, q + 1 + 0) (true, 2, q) := fun c hc =>
    ((row 0 (by omega) c hc 2 (by omega)).trans s02).trans f2.symm
  have r1 : ∀ c < 3, Q.Linked (false, c, q + 1 + 1) (true, 2, q) := fun c hc =>
    (((row 1 (by omega) c hc 1 (by omega)).trans s11).trans a1.symm).trans (s01.symm.trans (r0 1 (by omega)))
  refine hP.insert (by omega) hq (fun c hc => ?_) (fun c hc i hi => ?_) (fun c hc h1 => ?_) (fun e c hc i hi => ?_)
  · rw [h c (by omega)]; simp [I]
  · rw [h c (by omega), hW3]
    rw [hW3] at hc
    interval_cases c <;> interval_cases i <;> decide
  · rw [hW3] at hc
    rw [h c hc] at h1
    have h2 : c ≠ 1 := by simpa using h1
    interval_cases c
    · exact (f0.trans a0).trans b0
    · exact absurd rfl h2
    · exact (r1 2 (by omega)).symm.trans (s12.trans b2)
  · rw [hW3] at hc ⊢
    have two : ∀ {x}, Q.Linked x (true, 2, q) → ∃ e', ∃ c' < 3, ∃ l < P.T, Q.Linked x (e', c', lift q 2 l) := fun h1 =>
      ⟨true, 2, by omega, q, by omega, by rw [lift_of_le le_rfl]; exact h1⟩
    have zero : ∀ {x}, Q.Linked x (true, 0, q) → ∃ e', ∃ c' < 3, ∃ l < P.T, Q.Linked x (e', c', lift q 2 l) := fun h1 =>
      ⟨true, 0, by omega, q, by omega, by rw [lift_of_le le_rfl]; exact h1⟩
    cases e
    · interval_cases i
      · exact two (r0 c hc)
      · exact two (r1 c hc)
    · interval_cases i <;> interval_cases c
      · exact zero f0.symm
      · exact two (s01.symm.trans (r0 1 (by omega)))
      · exact two (s02.symm.trans (r0 2 (by omega)))
      · exact zero (f0.trans a0).symm
      · exact two (s11.symm.trans (r1 1 (by omega)))
      · exact two (s12.symm.trans (r1 2 (by omega)))

/-! ### Rows and columns exchanged -/

/-- Rows and columns exchanged, and the outer and the inner copy. -/
def transpose (P : GridPattern) : GridPattern where
  W := P.T
  T := P.W
  ρ := P.τ
  ρ' := P.τ'
  τ := P.ρ
  τ' := P.ρ'
  O c l := P.I l c
  I c l := P.O l c

theorem Good.transpose (hP : P.Good) : P.transpose.Good := by
  have hOl : ∀ c l, P.transpose.Ol c l = P.Id l c := fun c l => rfl
  have hId : ∀ c l, P.transpose.Id c l = P.Ol l c := fun c l => rfl
  have hlink : ∀ x y, P.Linked x y → P.transpose.Linked (!x.1, x.2.2, x.2.1) (!y.1, y.2.2, y.2.1) := by
    intro x y h
    induction h with
    | refl x => exact .refl _
    | symm x y _ h => exact Linked.symm h
    | trans x y z _ _ h h' => exact Linked.trans h h'
    | rel x y h =>
      rcases h with @⟨c, l, hc, hl, h⟩ | @⟨c, l, hc, hl, h⟩ | @⟨c, l, hc, hl, h⟩
      · have := Link.inner (P := P.transpose) hl hc h
        unfold up at this
        unfold right
        change P.transpose.Link _ (true, if c + 1 < P.W then (l, c + 1) else (P.τ l, 0)) at this
        split_ifs at this ⊢ <;> exact .rel _ _ this
      · have := Link.outer (P := P.transpose) hl hc h
        unfold right at this
        unfold up
        change P.transpose.Link _ (false, if l + 1 < P.T then (l + 1, c) else (0, P.ρ c)) at this
        split_ifs at this ⊢ <;> exact .rel _ _ this
      · refine Linked.symm (.rel _ _ (.spoke hl hc ?_))
        rw [hOl]
        change (P.I c l || P.Id c l) = true
        rw [← (hP.two c hc l hl).2.2]; exact h
  refine ⟨hP.posT, hP.posW, hP.τ_lt, hP.ρ_lt, fun c hc l hl => ?_, fun e c hc l hl => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hP.two l hl c hc
    exact ⟨h2, h1, h3.symm⟩
  · -- the corner is met from the other copy
    have h1 := hlink _ _ (hP.linked (!e) l hl c hc)
    have h2 := hlink _ _ (hP.linked true 0 hP.posW 0 hP.posT)
    rw [Bool.not_not] at h1
    exact Linked.trans h1 (Linked.symm h2)

end SimpleGraph.GridPattern
