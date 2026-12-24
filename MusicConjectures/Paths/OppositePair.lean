module

public import MusicConjectures.Paths.ColumnTours

/-!
# Two edges a given move apart, passed in opposite ways

Two steps `a` and `b`, each of which generates a finite commutative group. The multiples of `a` in
turn, and those of `b`, are two Hamilton cycles that share out the edges. Exchange the two sides
`a` of one square with its two sides `b`: both cycles stay in one piece, and an arc of the first is
now passed backwards. So a move `s`, other than 0, `a` and `-a`, takes some edge of the first cycle
to one that is passed in the opposite way (`exists_opposite`).
-/

@[expose] public section

namespace ColumnTours

open SimpleGraph SwitchedTorus ColourSwitch TourDirection

universe u

variable {A : Type u} [AddCommGroup A] {a b : A}

/-- Equal along a stretch of steps. -/
theorem const_nat {α : Type*} {g : ℕ → α} {i j : ℕ} (h : ∀ n, i ≤ n → n < j → g n = g (n + 1)) :
    ∀ n, i ≤ n → n ≤ j → g n = g i := by
  intro n h1
  induction n, h1 using Nat.le_induction with
  | base => intro _; rfl
  | succ n hn ih => intro h2; rw [← h n hn h2, ih (by omega)]

theorem exists_lt [Finite A] (ga : AddSubgroup.zmultiples a = ⊤) (x : A) :
    ∃ n < addOrderOf a, x = n • a := by
  classical
  have hx : x ∈ AddSubgroup.zmultiples a := by rw [ga]; trivial
  obtain ⟨n, hn, h⟩ := (mem_zmultiples_iff_mem_range_addOrderOf (x := a)).1 hx |> fun h => by
    simpa using h
  exact ⟨n, hn, h.symm⟩

/-- `b` as a multiple of `a`. -/
theorem exists_multiple [Finite A] (st : Steps a b) (ga : AddSubgroup.zmultiples a = ⊤) :
    ∃ q, 2 ≤ q ∧ q + 2 ≤ addOrderOf a ∧ b = q • a := by
  obtain ⟨q, hq, rfl⟩ := exists_lt ga b
  have q0 : q ≠ 0 := by rintro rfl; exact st.symm.left_ne (zero_smul _ _)
  have q1 : q ≠ 1 := by rintro rfl; exact st.ne (one_smul _ _).symm
  have q2 : q + 1 ≠ addOrderOf a := fun h => st.ne_neg (by
    rw [add_comm, ← succ_nsmul, h, addOrderOf_nsmul_eq_zero])
  exact ⟨q, by omega, by omega, rfl⟩

/-- The steps `a` that one switched square leaves alone. -/
theorem adj_multiple (st : Steps a b) {q : ℕ} (hq : q < addOrderOf a) (hb : b = q • a)
    {j : ℕ} (h0 : 0 < j) (hj : j < addOrderOf a) (h : j ≠ q) :
    (switched a b {0}).Adj (j • a) ((j + 1) • a) := by
  rw [succ_nsmul]
  refine adj_left st ?_ ?_ <;> rw [Set.mem_singleton_iff]
  · intro h'
    have := Nat.le_of_dvd h0 (addOrderOf_dvd_of_nsmul_eq_zero h')
    omega
  · rw [sub_eq_zero, hb]
    intro h'
    exact h ((nsmul_eq_nsmul_iff_modEq.1 h').eq_of_lt_of_lt hj hq)

/-- One switched square leaves the cycle of the steps `a` in one piece. -/
theorem connected_one [Finite A] (st : Steps a b) (ga : AddSubgroup.zmultiples a = ⊤) :
    (switched a b {0}).Connected := by
  obtain ⟨q, h2, hq, hb⟩ := exists_multiple st ga
  set K := switched a b {0} with hK
  let g : ℕ → K.ConnectedComponent := fun j => K.connectedComponentMk (j • a)
  have adj : ∀ {x y}, K.Adj x y → K.connectedComponentMk x = K.connectedComponentMk y :=
    fun h => ConnectedComponent.sound h.reachable
  have c1 := const_nat (g := g) (i := 1) (j := q) fun n h1 h2 =>
    adj (adj_multiple st (by omega) hb h1 (by omega) h2.ne)
  have c2 := const_nat (g := g) (i := q + 1) (j := addOrderOf a) fun n h1 h2 =>
    adj (adj_multiple st (by omega) hb (by omega) h2 (by omega))
  have e1 : g 0 = g q := by
    simp only [g, zero_smul, ← hb]
    have := adj (adj_right st (S := {0}) (x := 0) (Or.inl rfl))
    rwa [zero_add] at this
  have e2 : g 1 = g (q + 1) := by
    simp only [g, one_smul, succ_nsmul, ← hb]
    rw [add_comm b a]
    exact adj (adj_right st (S := {0}) (x := a) (Or.inr (by simp)))
  have e3 : g (addOrderOf a) = g 0 := by simp only [g, addOrderOf_nsmul_eq_zero, zero_smul]
  have c3 := c1 q (by omega) le_rfl
  have c4 := c2 (addOrderOf a) (by omega) le_rfl
  have all : ∀ x, K.connectedComponentMk x = g 0 := by
    intro x
    obtain ⟨n, hn, rfl⟩ := exists_lt ga x
    change g n = g 0
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · rfl
    rcases Nat.lt_or_ge q n with h | h
    · rw [c2 n h hn.le, ← c4, e3]
    · rw [c1 n h0 h, ← c3, e1]
  exact (connected_iff _).2 ⟨fun x y => ConnectedComponent.exact ((all x).trans (all y).symm), ⟨0⟩⟩

/-- **A pair of edges passed in opposite ways.** -/
theorem exists_opposite [Finite A] (st : Steps a b) (ga : AddSubgroup.zmultiples a = ⊤)
    (gb : AddSubgroup.zmultiples b = ⊤) {s : A} (s0 : s ≠ 0) (s1 : s ≠ a) (s2 : s ≠ -a) :
    ∃ C : Bool → SimpleGraph A,
      (∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {a, b}) (C r)) ∧
      Disjoint (C false) (C true) ∧ C false ⊔ C true = circulantGraph {a, b} ∧
      ∃ f N u v, IsRun (C false) f N ∧ Dir f N u v ∧ Dir f N (v + s) (u + s) := by
  have valid : Valid a b {0} := by
    rintro x rfl
    exact ⟨by simpa using st.left_ne, by simpa using st.symm.left_ne⟩
  have e := sup_switched (S := {0}) st
  have key : ∀ {K}, K ≤ circulantGraph {a, b} → (∀ x, (K.neighborSet x).encard = 2) →
      K.Connected → PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {a, b}) K :=
    fun h1 h2 h3 =>
      PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
      ⟨‹_›, inferInstance, ⟨h1, h2⟩, h3⟩
  have k1 := key (e ▸ le_sup_left) (encard_neighborSet st valid) (connected_one st ga)
  have k2 := key (e ▸ le_sup_right) (encard_neighborSet st.symm valid.symm)
    (connected_one st.symm gb)
  obtain ⟨f, N, R⟩ := exists_isRun k1
  refine ⟨fun r => bif r then switched b a {0} else switched a b {0}, ?_, disjoint_switched st, e,
    f, N, ?_⟩
  · rintro (_ | _)
    exacts [k1, k2]
  obtain ⟨q, h2, hq, hb⟩ := exists_multiple st ga
  obtain ⟨M, hM⟩ : ∃ M, addOrderOf a = M := ⟨_, rfl⟩
  have M0 : M • a = 0 := by rw [← hM]; exact addOrderOf_nsmul_eq_zero a
  -- an edge of the arc below `b`, and one of the arc above
  have opp : ∀ i k, 0 < i → i < q → q < k → k < M →
      (Dir f N (i • a) ((i + 1) • a) ∧ Dir f N ((k + 1) • a) (k • a)) ∨
      (Dir f N ((i + 1) • a) (i • a) ∧ Dir f N (k • a) ((k + 1) • a)) := by
    intro i k h3 h4 h5 h6
    have ei := adj_multiple st (by omega) hb h3 (by omega) h4.ne
    have ek := adj_multiple st (by omega) hb (by omega) (by omega) h5.ne'
    have small : ∀ {x y}, x < M → y < M → x • a = y • a → x = y := fun h h' h'' =>
      (nsmul_eq_nsmul_iff_modEq.1 h'').eq_of_lt_of_lt (by omega) (by omega)
    have edge : ∀ {x y}, 0 < x → x < M → 0 < y → y < M → x ≠ y →
        s(x • a, (x + 1) • a) ≠ s(y • a, (y + 1) • a) := by
      intro x y hx hx' hy hy' hxy h
      rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, h'⟩
      · exact hxy (small hx' hy' h)
      · have : a + a = 0 := by
          rw [succ_nsmul] at h h'
          have := congrArg (· + a) h
          rw [h', add_assoc, left_eq_add] at this
          exact this
        exact st.left this
    refine R.dir_of_piece ei ek.symm (fun h => ?_) fun F hF => ?_
    · exact edge h3 (by omega) (by omega) h6 (by omega) (h.trans Sym2.eq_swap)
    have c1 := const_nat (g := fun n => F (n • a)) (i := i + 1) (j := q) fun n h7 h8 =>
      propext (hF _ _ (adj_multiple st (by omega) hb (by omega) (by omega) h8.ne)
        (edge (by omega) (by omega) h3 (by omega) (by omega))
        (by rw [Sym2.eq_swap (a := (k + 1) • a)]
            exact edge (by omega) (by omega) (by omega) h6 (by omega)))
    have c2 := const_nat (g := fun n => F (n • a)) (i := k + 1) (j := M) fun n h7 h8 =>
      propext (hF _ _ (adj_multiple st (by omega) hb (by omega) (by omega) (by omega))
        (edge (by omega) (by omega) h3 (by omega) (by omega))
        (by rw [Sym2.eq_swap (a := (k + 1) • a)]
            exact edge (by omega) (by omega) (by omega) h6 (by omega)))
    have c3 := c1 q h4 le_rfl
    have c4 := c2 M h6 le_rfl
    have off : ∀ x y : A, s(x, x + b) ≠ s(y, y + a) := fun x y h => by
      rcases Sym2.eq_iff.1 h with ⟨h7, h8⟩ | ⟨h7, h8⟩
      · rw [h7] at h8; exact st.ne (add_left_cancel h8).symm
      · rw [h7, add_assoc, add_eq_left] at h8; exact st.ne_neg h8
    have j1 := hF 0 (0 + b) (adj_right st (Or.inl rfl)) (by rw [succ_nsmul]; exact off _ _)
      (by rw [Sym2.eq_swap (a := (k + 1) • a), succ_nsmul]; exact off _ _)
    rw [zero_add, hb] at j1
    simp only [M0] at c4
    exact iff_of_eq (by rw [← c3, ← propext j1, c4])
  -- the move is a multiple of `a`
  obtain ⟨w, hw, rfl⟩ := exists_lt ga s
  have w0 : w ≠ 0 := by rintro rfl; exact s0 (zero_smul _ _)
  have w1 : w ≠ 1 := by rintro rfl; exact s1 (one_smul _ _)
  have w2 : w + 1 ≠ M := fun h => s2 (by
    rw [eq_neg_iff_add_eq_zero, ← succ_nsmul, h, M0])
  have shift : ∀ {i k : ℕ}, (i + w = k ∨ i + w = k + M) → i • a + w • a = k • a ∧
      (i + 1) • a + w • a = (k + 1) • a := by
    intro i k h
    have : i • a + w • a = k • a := by
      rw [← add_smul]
      rcases h with h | h <;> rw [h]
      rw [add_smul, M0, add_zero]
    exact ⟨this, by rw [succ_nsmul, succ_nsmul, ← this]; abel⟩
  have find : ∃ i k, 0 < i ∧ i < q ∧ q < k ∧ k < M ∧
      ((i + w = k ∨ i + w = k + M) ∨ (k + w = i ∨ k + w = i + M)) := by
    by_cases h3 : q ≤ w
    · exact ⟨1, 1 + w, by omega⟩
    by_cases h4 : q + w ≤ M
    · exact ⟨q - 1, q - 1 + w, by omega⟩
    by_cases h5 : M ≤ w + q
    · exact ⟨q + 1 + w - M, q + 1, by omega⟩
    · exact ⟨w - 1, M - 1, by omega⟩
  obtain ⟨i, k, h3, h4, h5, h6, h | h⟩ := find
  · obtain ⟨e1, e2⟩ := shift h
    rcases opp i k h3 h4 h5 h6 with ⟨d1, d2⟩ | ⟨d1, d2⟩
    · exact ⟨_, _, R, d1, by rwa [e1, e2]⟩
    · exact ⟨_, _, R, d1, by rwa [e1, e2]⟩
  · obtain ⟨e1, e2⟩ := shift h
    rcases opp i k h3 h4 h5 h6 with ⟨d1, d2⟩ | ⟨d1, d2⟩
    · exact ⟨_, _, R, d2, by rwa [e1, e2]⟩
    · exact ⟨_, _, R, d2, by rwa [e1, e2]⟩

end ColumnTours
