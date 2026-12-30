module

public import MusicConjectures.Paths.HostWrap

/-!
# Two long cycles that join a grid of layers

The layers lie in a grid of `m₁` places by `m₂` rows. The step `a` goes from one place of a row to
the next, and the step `b` from one row to the next. One colour follows `a` almost everywhere, and
another follows `b`. The first joins the layers of each row (`Core.line_or` in `HostWrap.lean`), one
row after the other. Then the second joins the rows, in the same way.

* `Grid`: what is asked of the layers.
* `GridRoom`: how large the layers have to be.
* **`exists_one_grid`**: the two long cycles and the two colours of the layers are one cycle each.
-/

@[expose] public section

namespace HostLayers

open SimpleGraph EdgeColours Strands

variable {A ι : Type*} [AddCommGroup A] {G : SimpleGraph A} {κ₀ κ : Sym2 A → ι}
  {p p' q r : ι} {a b : A} {m₁ m₂ N w w₁ w₂ s : ℕ} {i k : A → ℕ} {U : Finset A}
  {σ σ' : A × Bool → A × Bool} {F W W' V : Finset A} {X : ι → SimpleGraph A}

/-- `i x` is the place of the layer of `x` in its row, and `k x` is the row. -/
structure Grid (G : SimpleGraph A) (κ₀ : Sym2 A → ι) (p p' q r : ι) (a b : A) (m₁ m₂ : ℕ)
    (i k : A → ℕ) (U : Finset A) : Prop where
  out : p ≠ q ∧ p ≠ r ∧ p' ≠ q ∧ p' ≠ r ∧ p ≠ p' ∧ q ≠ r
  step : a + a ≠ 0 ∧ b + b ≠ 0
  far : ∀ u ∈ U, (u ≠ 0 ∧ u ≠ a ∧ u + a ≠ 0) ∧ u ≠ 0 ∧ u ≠ b ∧ u + b ≠ 0
  four : U.card ≤ 4
  fair : Fair G κ₀
  lt : ∀ x, i x < m₁ ∧ k x < m₂
  up : ∀ x, i x + 1 < m₁ → i (x + a) = i x + 1 ∧ k (x + a) = k x
  up' : ∀ x, k x + 1 < m₂ → k (x + b) = k x + 1
  flat : ∀ u ∈ U, ∀ x, i (x + u) = i x ∧ k (x + u) = k x
  two : ∀ c ∈ ({q, r} : Set ι), ∀ x, ∃ f ∈ U, ∃ h ∈ U, f ≠ h ∧ (part G κ₀ c).Adj x (x + f) ∧
    (part G κ₀ c).Adj x (x + h)
  lift : ∀ c ∈ ({q, r} : Set ι), ∀ u ∈ U, ∀ x, i x + 1 < m₁ → (part G κ₀ c).Adj x (x + u) →
    (part G κ₀ c).Adj (x + a) (x + a + u)
  lift' : ∀ c ∈ ({q, r} : Set ι), ∀ u ∈ U, ∀ x, k x + 1 < m₂ → (part G κ₀ c).Adj x (x + u) →
    (part G κ₀ c).Adj (x + b) (x + b + u)
  round : ∀ x, i (x + m₁ • a) = i x ∧ k (x + m₁ • a) = k x
  round' : ∀ x, k x = 0 → k (x + m₂ • b) = 0

/-- The layers have at least `N` points. At most `w₁` strands of a row are cut at the start in the
first long cycle, and at most `w₂` strands in the second. Of an even number of layers, one of two
things is asked. Either a step that goes round does not end at the difference of two elements of
`D`, that is of `0` and of the steps of the layers. Or some step of the layers has the same colour
everywhere but at `v` points of each layer, and there is room for that. -/
def GridRoom (a b : A) (m₁ m₂ : ℕ) (D : Set A) (N w₁ w₂ v : ℕ) : Prop :=
  ((m₁ ≤ 2 ∨ 3 * w₁ + 28 < N) ∧
    (m₁ % 2 = 1 ∨ (10 * w₁ < N ∧ ∀ u ∈ D, ∀ v ∈ D, m₁ • a + u ≠ v) ∨ 4 * w₁ + 2 * v + 8 < N)) ∧
  (m₂ ≤ 2 ∨ 3 * w₂ + 24 * m₁ + 28 < N * m₁) ∧
    (m₂ % 2 = 1 ∨ (10 * w₂ + 32 * m₁ < N * m₁ ∧ ∀ u ∈ D, ∀ v ∈ D, m₂ • b + u ≠ v) ∨
      4 * w₂ + 24 * m₁ + 2 * (v * m₁) + 8 < N * m₁)

/-- The numbers of the layers when the rows before `j` are joined: the row `j` comes first. -/
def label (m₁ m₂ : ℕ) (i k : A → ℕ) (j : ℕ) (x : A) : ℕ :=
  if k x = j then i x else if k x < j then m₁ + k x else m₁ + m₂ + (i x + m₁ * k x)

theorem cell_inj {i i' k k' : ℕ} (h : i < m₁) (h' : i' < m₁) (e : i + m₁ * k = i' + m₁ * k') :
    i = i' ∧ k = k' := by
  have m0 : 0 < m₁ := by omega
  have h1 : (i + m₁ * k) / m₁ = (i' + m₁ * k') / m₁ := by rw [e]
  rw [Nat.add_mul_div_left _ _ m0, Nat.add_mul_div_left _ _ m0, Nat.div_eq_of_lt h,
    Nat.div_eq_of_lt h', zero_add, zero_add] at h1
  subst h1
  exact ⟨by omega, rfl⟩

omit [AddCommGroup A] in
/-- Before any row is joined, a number is for one layer only. -/
theorem label_zero (lt : ∀ x, i x < m₁ ∧ k x < m₂) {x y : A}
    (h : label m₁ m₂ i k 0 x = label m₁ m₂ i k 0 y) : i x = i y ∧ k x = k y := by
  have hx := lt x
  have hy := lt y
  have key := cell_inj (k := k x) (k' := k y) hx.1 hy.1
  unfold label at h
  generalize m₁ * k x = P, m₁ * k y = P' at key h
  split_ifs at h <;> omega

omit [AddCommGroup A] in
theorem label_lt (lt : ∀ x, i x < m₁ ∧ k x < m₂) {j : ℕ} {x : A} :
    label m₁ m₂ i k j x < m₁ ↔ k x = j := by
  have := (lt x).1
  unfold label
  split_ifs <;> omega

omit [AddCommGroup A] in
/-- Joining the row `j`. -/
theorem label_succ (lt : ∀ x, i x < m₁ ∧ k x < m₂) (j : ℕ) (x y : A) :
    label m₁ m₂ i k (j + 1) x = label m₁ m₂ i k (j + 1) y ↔
      label m₁ m₂ i k j x = label m₁ m₂ i k j y ∨
        (label m₁ m₂ i k j x + 1 ≤ m₁ ∧ label m₁ m₂ i k j y + 1 ≤ m₁) := by
  have hx := lt x
  have hy := lt y
  rw [Nat.succ_le_iff, Nat.succ_le_iff, label_lt lt, label_lt lt]
  have key : i x + m₁ * k x = i y + m₁ * k y ↔ i x = i y ∧ k x = k y :=
    ⟨cell_inj hx.1 hy.1, fun h => by rw [h.1, h.2]⟩
  unfold label
  generalize m₁ * k x = P, m₁ * k y = P' at key ⊢
  split_ifs <;> omega

/-- One row as a line of layers. -/
theorem Grid.row (B : Grid G κ₀ p p' q r a b m₁ m₂ i k U) (j : ℕ) :
    Setting G κ₀ p {q, r} a m₁ (label m₁ m₂ i k j) U := by
  have low : ∀ x, label m₁ m₂ i k j x + 1 < m₁ → k x = j ∧ i x + 1 < m₁ := fun x hx => by
    have h := (label_lt B.lt).1 (by omega : label m₁ m₂ i k j x < m₁)
    simp only [label, h, ite_true] at hx
    exact ⟨h, hx⟩
  refine ⟨by simp [B.out.1, B.out.2.1], B.step.1, fun u hu => (B.far u hu).1, B.fair,
    fun x hx => ?_,
    fun u hu x => ?_, B.two, fun c hc u hu x hx => B.lift c hc u hu x (low x hx).2⟩
  · obtain ⟨h1, h2⟩ := low x hx
    obtain ⟨h3, h4⟩ := B.up x h2
    simp [label, h3, h4, h1]
  · simp [label, (B.flat u hu x).1, (B.flat u hu x).2]

/-- The rows as a line of layers. -/
theorem Grid.rows (B : Grid G κ₀ p p' q r a b m₁ m₂ i k U) :
    Setting G κ₀ p' {q, r} b m₂ k U :=
  ⟨by simp [B.out.2.2.1, B.out.2.2.2.1], B.step.2, fun u hu => (B.far u hu).2, B.fair, B.up',
    fun u hu x => (B.flat u hu x).2, B.two, B.lift'⟩

omit [AddCommGroup A] in
/-- How many points of `F` are in the row `g`. -/
theorem count_row (lt : ∀ x, i x < m₁ ∧ k x < m₂) (F : Finset A) (g : ℕ) :
    count k F g = ∑ t ∈ Finset.range m₁, (F.filter fun v => i v = t ∧ k v = g).card := by
  rw [count, Finset.card_eq_sum_card_fiberwise (f := i) (t := Finset.range m₁)
    (fun v _ => by simpa using (lt v).1)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.filter_filter]
  congr 1
  ext v
  simp only [Finset.mem_filter]
  tauto

variable [DecidableEq A]

/-- **The rows, one after the other.** After `j` rows, only points of these rows were touched, at
most 8 in each layer. -/
theorem Grid.join_rows [Fintype A] [DecidableEq ι] (B : Grid G κ₀ p p' q r a b m₁ m₂ i k U)
    (cell : ∀ s < m₁, ∀ g < m₂, N ≤ (Finset.univ.filter fun v => i v = s ∧ k v = g).card)
    (room : GridRoom a b m₁ m₂ ↑(insert 0 U) N w₁ w₂ s) {c : A} (hc : c ∈ U)
    (hV : ∀ v ∉ V, (part G κ₀ q).Adj v (v + c))
    (cV : ∀ i' g, (V.filter fun v => i v = i' ∧ k v = g).card ≤ s)
    (hW : ∀ j, (W.filter fun v => k v = j).card ≤ w₁)
    (C : Core G κ₀ X p {q, r} a (label m₁ m₂ i k 0) κ₀ σ ∅ W fun _ => 0)
    (one : Strands.One (Equiv.addRight a) σ) :
    ∀ j ≤ m₂, ∃ κ' σ' F' W', Core G κ₀ X p {q, r} a (label m₁ m₂ i k j) κ' σ' F' W' (fun _ => 0) ∧
      Strands.One (Equiv.addRight a) σ' ∧ (∀ v ∈ F', k v < j) ∧ (∀ v ∈ W', v ∈ W ∨ k v < j) ∧
      ∀ s g, (F'.filter fun v => i v = s ∧ k v = g).card ≤ 8
  | 0, _ => ⟨κ₀, σ, ∅, W, C, one, by simp, fun v hv => Or.inl hv, by simp⟩
  | j + 1, hj => by
    obtain ⟨κ', σ', F', W', C', one', f1, f2, f3⟩ :=
      Grid.join_rows B cell room hc hV cV hW C one j (by omega)
    have low : ∀ {g v}, g < m₁ → label m₁ m₂ i k j v = g → k v = j ∧ i v = g := fun hg h => by
      have h1 := (label_lt B.lt).1 (h.trans_lt hg)
      simp only [label, h1, ite_true] at h
      exact ⟨h1, h⟩
    -- the row `j` was not touched
    have fresh : ∀ g < m₁, count (label m₁ m₂ i k j) F' g = 0 := fun g hg => by
      rw [count, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv h
      have := f1 v hv
      have := (low hg h).1
      omega
    -- the strands of this row that are cut
    have old : ∀ v ∈ W', k v = j → v ∈ W := fun v hv h => (f2 v hv).resolve_right (by omega)
    have two : ∀ g, g + 2 < m₁ → count (label m₁ m₂ i k j) W' g +
        count (label m₁ m₂ i k j) W' (g + 1) ≤ w₁ := fun g hg => by
      refine le_trans ?_ ((count_two (W.filter fun v => k v = j) g
        (ℓ := label m₁ m₂ i k j)).trans (hW j))
      refine add_le_add (Finset.card_le_card fun v hv => ?_) (Finset.card_le_card fun v hv => ?_)
      all_goals
        rw [Finset.mem_filter] at hv
        have h := (low (by omega) hv.2).1
        simp only [Finset.mem_filter]
        exact ⟨⟨old v hv.1 h, h⟩, hv.2⟩
    have line : Line a m₁ (label m₁ m₂ i k j) U F' W' N ∨
        Wrap a m₁ (label m₁ m₂ i k j) F' W' V N := by
      have m0 : 0 < m₁ := by have := (B.lt 0).1; omega
      have h1 : ∀ g, g + 2 < m₁ → 3 * (count (label m₁ m₂ i k j) W' g +
          count (label m₁ m₂ i k j) W' (g + 1)) + (count (label m₁ m₂ i k j) F' g +
          count (label m₁ m₂ i k j) F' (g + 1) + count (label m₁ m₂ i k j) F' (g + 2)) + 28 < N :=
        fun g hg => by
          have h1 := two g hg
          have h2 := room.1.1.resolve_left (by omega)
          rw [fresh g (by omega), fresh (g + 1) (by omega), fresh (g + 2) hg]
          omega
      rcases Nat.mod_two_eq_zero_or_one m₁ with even | odd
      swap
      · exact Or.inl ⟨h1, Or.inl odd⟩
      have round : ∀ x, label m₁ m₂ i k j x = 0 → label m₁ m₂ i k j (x + m₁ • a) = 0 := by
        intro x hx
        have h1 := low m0 hx
        have h2 := B.round x
        simp [label, h1.1, h1.2, h2.1, h2.2]
      rcases room.1.2.resolve_left (by omega) with h | h
      · refine Or.inl ⟨h1, Or.inr ⟨even, ?_, round, h.2⟩⟩
        have h1 : (W'.filter fun v => label m₁ m₂ i k j v < m₁).card ≤ w₁ := by
          refine (Finset.card_le_card fun v hv => ?_).trans (hW j)
          rw [Finset.mem_filter] at hv ⊢
          have h := (label_lt B.lt).1 hv.2
          exact ⟨old v hv.1 h, h⟩
        rw [fresh 0 (by omega), fresh 1 (by omega)]
        have := h.1
        omega
      · refine Or.inr ⟨h1, even, m0, round, ?_⟩
        rw [fresh (m₁ - 1) (by omega), fresh 0 (by omega), fresh 1 (by omega)]
        have h2 : count (label m₁ m₂ i k j) W' (m₁ - 1) + count (label m₁ m₂ i k j) W' 0 ≤ w₁ := by
          refine le_trans ?_ ((count_ne (W.filter fun v => k v = j)
            (ℓ := label m₁ m₂ i k j) (by omega : m₁ - 1 ≠ 0)).trans (hW j))
          refine add_le_add (Finset.card_le_card fun v hv => ?_)
            (Finset.card_le_card fun v hv => ?_)
          all_goals
            rw [Finset.mem_filter] at hv
            have h := (low (by omega) hv.2).1
            simp only [Finset.mem_filter]
            exact ⟨⟨old v hv.1 h, h⟩, hv.2⟩
        have h3 : count (label m₁ m₂ i k j) V 0 ≤ s := by
          refine (Finset.card_le_card fun v hv => ?_).trans (cV 0 j)
          rw [Finset.mem_filter] at hv ⊢
          have h := low m0 hv.2
          exact ⟨hv.1, h.2, h.1⟩
        omega
    obtain ⟨κ'', σ'', T, S, n', C'', one'', n1, n2, cT, cS⟩ :=
      C'.line_or B.out.2.2.2.2.2 (B.row j) one'
      B.four (N := N) (fun g hg => (cell g hg j (by omega)).trans
        (Finset.card_le_card fun v hv => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        simp [label, hv.1, hv.2])) hc hV line
    have row : ∀ {T : Finset A}, (∀ i', count (label m₁ m₂ i k j) T i' ≤
        if i' < m₁ then 8 else 0) → ∀ v ∈ T, k v = j := fun {T} cT v hv => by
      by_contra h
      have h1 := cT (label m₁ m₂ i k j v)
      rw [ite_eq_right (fun h' => h ((label_lt B.lt).1 h')), Nat.le_zero, count,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1
      exact h1 hv rfl
    have rowT := row cT
    refine ⟨κ'', σ'', _, _, C''.relabel ?_, one'', ?_, ?_, ?_⟩
    · rintro c (rfl | rfl) x y <;> rw [label_succ B.lt] <;> omega
    · intro v hv
      rcases Finset.mem_union.1 hv with h | h
      · have := f1 v h; omega
      · have := rowT v h; omega
    · intro v hv
      rcases Finset.mem_union.1 hv with h | h
      · exact (f2 v h).imp_right (by omega)
      · exact Or.inr (by have := row cS v h; omega)
    · intro s g
      by_cases h : g = j
      · subst h
        have e : ((F' ∪ T).filter fun v => i v = s ∧ k v = g) ⊆
            T.filter fun v => label m₁ m₂ i k g v = s := by
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_union] at hv ⊢
          refine ⟨hv.1.resolve_left fun h' => by have := f1 v h'; omega, ?_⟩
          simp [label, hv.2.1, hv.2.2]
        have h1 := cT s
        refine (Finset.card_le_card e).trans (h1.trans ?_)
        split_ifs <;> omega
      · refine (Finset.card_le_card fun v hv => ?_).trans (f3 s g)
        simp only [Finset.mem_filter, Finset.mem_union] at hv ⊢
        exact ⟨hv.1.resolve_right fun h' => h (by rw [← hv.2.2, rowT v h']), hv.2⟩

/-- **A grid of layers, two long cycles.** With enough room, the two long cycles and the two colours
of the layers are one cycle each. -/
theorem exists_one_grid [Fintype A] [DecidableEq ι] (B : Grid G κ₀ p p' q r a b m₁ m₂ i k U)
    (cell : ∀ s < m₁, ∀ g < m₂, N ≤ (Finset.univ.filter fun v => i v = s ∧ k v = g).card)
    (room : GridRoom a b m₁ m₂ ↑(insert 0 U) N w₁ w₂ s) {c : A} (hc : c ∈ U)
    (hV : ∀ v ∉ V, (part G κ₀ q).Adj v (v + c))
    (cV : ∀ i' g, (V.filter fun v => i v = i' ∧ k v = g).card ≤ s)
    (hW : ∀ j, (W.filter fun v => k v = j).card ≤ w₁) (hW' : W'.card ≤ w₂)
    (C : Core G κ₀ (part G κ₀) p {q, r} a (label m₁ m₂ i k 0) κ₀ σ ∅ W fun _ => 0)
    (one : Strands.One (Equiv.addRight a) σ)
    (join : Joining σ') (link : ∀ e, (part G κ₀ p').Adj (pt b e) (pt b (σ' e)))
    (shape : ∀ y β, σ' (y, β) = (y, !β) ∨ ∃ z, σ' (y, β) = (z, β) ∧ z ≠ y + b ∧ y ≠ z + b)
    (wh : ∀ v ∉ W', Whole σ' v) (one' : Strands.One (Equiv.addRight b) σ') :
    ∃ κ, Fair G κ ∧ EdgeColours.One G κ p ∧ EdgeColours.One G κ p' ∧ EdgeColours.One G κ q ∧
      EdgeColours.One G κ r := by
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := B.out
  obtain ⟨κ₁, σ₁, F₁, W₁, C₁, one₁, -, -, f₁⟩ := B.join_rows cell room hc hV cV hW C one m₂ le_rfl
  have m1 : 0 < m₁ := by have := (B.lt 0).1; omega
  have m2 : 0 < m₂ := by have := (B.lt 0).2; omega
  have rel : ∀ x, label m₁ m₂ i k m₂ x = m₁ + k x := fun x => by
    have := (B.lt x).2
    rw [label, ite_eq_right (by omega), ite_eq_left (by omega)]
  have host := C₁.host one₁
  have C₂ : Core G κ₀ (part G κ₁) p' {q, r} b k κ₁ σ' F₁ W' fun _ => 0 := by
    refine ⟨C₁.fair, join, fun e => ?_, shape, C₁.free, wh, fun c hc x y h => ?_,
      fun c hc β hβ x y h => C₁.glue c hc β hβ x y ?_, fun _ _ _ => rfl⟩
    · rw [C₁.rest p' o5.symm (by simp [o3, o4])]
      exact link e
    · have := C₁.across c hc x y h
      rw [rel, rel] at this
      exact Or.inl (by omega)
    · rw [rel, rel]
      exact Or.inl (by omega)
  have cF : ∀ g, count k F₁ g ≤ 8 * m₁ := fun g => by
    rw [count_row B.lt]
    refine (Finset.sum_le_card_nsmul _ _ 8 fun s _ => f₁ s g).trans ?_
    rw [Finset.card_range, smul_eq_mul, mul_comm]
  have cU : ∀ g < m₂, N * m₁ ≤ count k Finset.univ g := fun g hg => by
    rw [count_row B.lt]
    refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ N fun s hs =>
      cell s (Finset.mem_range.1 hs) g hg)
    rw [Finset.card_range, smul_eq_mul, mul_comm]
  have line : Line b m₂ k U F₁ W' (N * m₁) ∨ Wrap b m₂ k F₁ W' V (N * m₁) := by
    have h1 : ∀ g, g + 2 < m₂ → 3 * (count k W' g + count k W' (g + 1)) + (count k F₁ g +
        count k F₁ (g + 1) + count k F₁ (g + 2)) + 28 < N * m₁ := fun g hg => by
      have h1 := count_two W' g (ℓ := k)
      have h2 := room.2.1.resolve_left (by omega)
      have := cF g
      have := cF (g + 1)
      have := cF (g + 2)
      omega
    rcases Nat.mod_two_eq_zero_or_one m₂ with even | odd
    swap
    · exact Or.inl ⟨h1, Or.inl odd⟩
    have f0 := cF 0
    have f1 := cF 1
    rcases room.2.2.resolve_left (by omega) with h | h
    · have h2 := (Finset.card_filter_le W' fun v => k v < m₂).trans hW'
      exact Or.inl ⟨h1, Or.inr ⟨even, by omega, B.round', h.2⟩⟩
    · refine Or.inr ⟨h1, even, m2, B.round', ?_⟩
      have h2 := count_ne W' (ℓ := k) (by omega : m₂ - 1 ≠ 0)
      have h3 := cF (m₂ - 1)
      have h4 : count k V 0 ≤ s * m₁ := by
        rw [count_row B.lt]
        refine (Finset.sum_le_card_nsmul _ _ s fun i' _ => cV i' 0).trans ?_
        rw [Finset.card_range, smul_eq_mul, mul_comm]
      omega
  obtain ⟨κ₂, σ₂, T, S, n', C₃, one₂, n1, n2, -⟩ := C₂.line_or o6 B.rows one' B.four cU hc hV line
  refine ⟨κ₂, C₃.fair, ?_, C₃.host one₂, C₃.all (by simp) fun x => ?_, C₃.all (by simp) fun x => ?_⟩
  · intro β hβ
    rw [C₃.rest p o5 (by simp [o1, o2])] at hβ
    exact host β hβ
  · have := (B.lt x).2; omega
  · have := (B.lt x).2; omega

end HostLayers
