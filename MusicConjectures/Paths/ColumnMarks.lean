module

public import MusicConjectures.Paths.ColumnHeights
public import MusicConjectures.Paths.ColumnTree

/-!
# Directions from marks, and pairs of neighbours

The tree of `ColumnTree.lean` leaves the directions of the arcs free. Here they are given by marks,
and the choices of marks are prepared.

* `Marks`: classes `Y` and `Z` in turn around the cycle, `Y` at both ends. Each arc goes to the next
  mark if this one is in `Y`, and away from it if it is in `Z`.
* **`Marks.exists_dir`**: then at most two squares of the bundle 0 meet in a class of the path or of
  the classes reached from it, one outside `Y`, and none in `Z`.
* `Round.exists_pairs`: along a cycle, pairs of neighbours outside a set `R`, without common places.
* `card_cand`, `exists_inner`: places with some others on each side, inside a path.
* `exists_avoid`: one place in each of three sets, none of them being a given neighbour.
-/

@[expose] public section

namespace LiftedTours

variable {Q : Type*}

/-! ### Directions from marks -/

/-- The marks `Y` and `Z`. -/
structure Marks (idx : Q → ℕ) (Y Z : Finset Q) : Prop where
  dis : Disjoint Y Z
  first : ∃ y ∈ Y, ∀ z ∈ Z, idx y < idx z
  next : ∀ z ∈ Z, ∃ y ∈ Y, idx z < idx y ∧ ∀ z' ∈ Z, ¬ (idx z < idx z' ∧ idx z' < idx y)

theorem Marks.one [DecidableEq Q] {idx : Q → ℕ} (a : Q) : Marks idx {a} ∅ :=
  ⟨by simp, ⟨a, by simp⟩, by simp⟩

theorem Marks.three [DecidableEq Q] {idx : Q → ℕ} {a b c : Q} (h1 : idx a < idx b)
    (h2 : idx b < idx c) : Marks idx {a, c} {b} := by
  refine ⟨?_, ⟨a, by simp, by simpa using h1⟩, ?_⟩
  · rw [Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl) <;> omega
  · intro z hz
    rw [Finset.mem_singleton.1 hz]
    exact ⟨c, by simp, h2, by simp⟩

theorem Marks.five [DecidableEq Q] {idx : Q → ℕ} {a b c d e : Q} (h1 : idx a < idx b)
    (h2 : idx b < idx c) (h3 : idx c < idx d) (h4 : idx d < idx e) :
    Marks idx {a, c, e} {b, d} := by
  refine ⟨?_, ⟨a, by simp, ?_⟩, ?_⟩
  · rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq hq'
    rcases hq with rfl | rfl | rfl <;> rcases hq' with rfl | rfl <;> omega
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> omega
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · refine ⟨c, by simp, h2, fun z' hz' => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with rfl | rfl <;> omega
    · refine ⟨e, by simp, h4, fun z' hz' => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with rfl | rfl <;> omega

/-- **Directions from marks.** -/
theorem Marks.exists_dir [Fintype Q] [DecidableEq Q] {f : Equiv.Perm Q} {S Y Z : Finset Q} {z : Q}
    {idx : Q → ℕ} (M : Marks idx Y Z) (num : Numbered f z idx) (hz : z ∈ S) (hY : Y ⊆ S) :
    ∃ up, Dir f S z idx up ∧
      ∀ p ∈ S, endsAt f (insert (f.symm z) (arcCols f S up)) p ≤ 2 ∧
        (p ∉ Y → endsAt f (insert (f.symm z) (arcCols f S up)) p ≤ 1) ∧
        (p ∈ Z → endsAt f (insert (f.symm z) (arcCols f S up)) p = 0) := by
  classical
  let U : Q → Prop := fun q => ∃ y ∈ Y, idx q < idx y ∧
    ∀ z' ∈ Z, ¬ (idx q < idx z' ∧ idx z' < idx y)
  have ne : ∀ {q q'}, q ∉ S → q' ∈ S → idx q ≠ idx q' := fun h h' e => h (num.inj e ▸ h')
  -- the column after `p`, and the one before it
  have after : ∀ {p}, p ∈ S → U p →
      p ∉ insert (f.symm z) (arcCols f S fun q => decide (U q)) := by
    rintro p hp ⟨y, hy, h1, h2⟩ h
    have lt := num.lt y
    have e := num.succ p (by omega)
    rw [Finset.mem_insert, mem_arcCols] at h
    rcases h with rfl | ⟨h, -⟩ | ⟨h, h'⟩
    · rw [Equiv.apply_symm_apply, num.zero] at e; omega
    · exact h hp
    · refine absurd ⟨y, hy, ?_, fun z' hz' h3 => h2 z' hz' ⟨by omega, h3.2⟩⟩
        (decide_eq_false_iff_not.1 h')
      have := ne h (hY hy); omega
  have before : ∀ {p}, p ∈ S → p ∉ Y →
      f.symm p ∈ insert (f.symm z) (arcCols f S fun q => decide (U q)) → U p ∧ p ∉ Z := by
    intro p hp hpY h
    rw [Finset.mem_insert, mem_arcCols, Equiv.apply_symm_apply] at h
    rcases h with h | ⟨h, h'⟩ | ⟨h, -⟩
    · obtain rfl := f.symm.injective h
      obtain ⟨y, hy, h1⟩ := M.first
      have : idx y ≠ idx p := fun e => hpY (num.inj e ▸ hy)
      rw [num.zero] at this
      refine ⟨⟨y, hy, by rw [num.zero]; omega, fun z' hz' h2 => ?_⟩, fun h2 => ?_⟩
      · have := h1 z' hz'; omega
      · have := h1 p h2; rw [num.zero] at this; omega
    · obtain ⟨y, hy, h1, h2⟩ := of_decide_eq_true h'
      have pz : p ≠ z := by
        rintro rfl
        have := num.lt y
        have := num.succ (f.symm p) (by omega)
        rw [Equiv.apply_symm_apply, num.zero] at this; omega
      have e := num.pred pz
      have : idx y ≠ idx p := fun e => hpY (num.inj e ▸ hy)
      exact ⟨⟨y, hy, by omega, fun z' hz' h3 => h2 z' hz' ⟨by omega, h3.2⟩⟩,
        fun h3 => h2 p h3 ⟨by omega, by omega⟩⟩
    · exact absurd hp h
  refine ⟨fun q => decide (U q), ⟨num, hz, fun q hq h => ?_, fun q hq h hq' => ?_⟩,
    fun p hp => ⟨by unfold endsAt; split_ifs <;> omega, fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨y, hy, h1, h2⟩ := of_decide_eq_true h
    have lt := num.lt y
    have e := num.succ q (by omega)
    refine ⟨by omega, fun h3 => decide_eq_true ⟨y, hy, ?_, fun z' hz' h4 =>
      h2 z' hz' ⟨by omega, h4.2⟩⟩⟩
    have := ne h3 (hY hy); omega
  · refine decide_eq_false fun ⟨y, hy, h1, h2⟩ => decide_eq_false_iff_not.1 h
      ⟨y, hy, ?_, fun z' hz' h4 => h2 z' hz' ⟨?_, h4.2⟩⟩ <;>
    have e := num.pred (q := q) (by rintro rfl; exact hq hz)
    · have := ne hq (hY hy); omega
    · omega
  · unfold endsAt
    split_ifs with h1 h2
    · exact absurd h1 (after hp (before hp h h2).1)
    all_goals omega
  · have hY' : p ∉ Y := fun h' => Finset.disjoint_left.1 M.dis h' h
    unfold endsAt
    rw [ite_eq_right (after hp (M.next p h)), ite_eq_right fun h1 => (before hp hY' h1).2 h]

/-! ### Pairs of neighbours -/

/-- **Pairs of neighbours along a cycle**, outside `R`: the first ones are `X`. -/
theorem Round.exists_pairs [Fintype Q] [DecidableEq Q] {f : Equiv.Perm Q} (h : Round f)
    {R : Finset Q} (hR : R.Nonempty) {n : ℕ} (hn : 2 * R.card + 2 * n ≤ Fintype.card Q + 1) :
    ∃ X : Finset Q, X.card = n ∧ Disjoint X (X.image f) ∧ Disjoint R (X ∪ X.image f) ∧
      (∀ q ∈ X ∪ X.image f, f.symm q ∈ R ∪ (X ∪ X.image f)) ∧
      ((R ∪ (X ∪ X.image f)).filter fun q => f q ∉ R ∪ (X ∪ X.image f)).card ≤ R.card := by
  induction n with
  | zero => exact ⟨∅, by simp, by simp, by simp, by simp, by
      simpa using Finset.card_filter_le R fun q => f q ∉ R⟩
  | succ n ih =>
    obtain ⟨X, c, d1, d2, cl, few⟩ := ih (by omega)
    set T := R ∪ (X ∪ X.image f) with hT
    have cT : T.card = R.card + 2 * n := by
      rw [hT, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1,
        Finset.card_image_of_injective _ f.injective]; omega
    -- a place of `T` with two places outside after it
    obtain ⟨q, q1, q2, q3⟩ : ∃ q ∈ T, f q ∉ T ∧ f (f q) ∉ T := by
      by_contra hh
      push Not at hh
      let W := T ∪ (T.filter fun q => f q ∉ T).image f
      have cW : ∀ q ∈ W, f q ∈ W := by
        intro q hq
        rcases Finset.mem_union.1 hq with hq | hq
        · by_cases h' : f q ∈ T
          · exact Finset.mem_union_left _ h'
          · exact Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hq, h'⟩))
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
          exact Finset.mem_union_left _ (hh p h1 h2)
      obtain ⟨a, ha⟩ := hR
      have it : ∀ i : ℕ, f^[i] a ∈ W := by
        intro i
        induction i with
        | zero => exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
        | succ i ih => rw [Function.iterate_succ_apply']; exact cW _ ih
      have : W = Finset.univ := Finset.eq_univ_iff_forall.2 fun b => by
        obtain ⟨i, rfl⟩ := h a b; exact it i
      have h1 : W.card ≤ T.card + (T.filter fun q => f q ∉ T).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
      rw [this, Finset.card_univ] at h1
      omega
    have ne : f q ≠ f (f q) := fun e => q2 (f.injective e ▸ q1)
    have e : R ∪ (insert (f q) X ∪ (insert (f q) X).image f) =
        insert (f q) (insert (f (f q)) T) := by
      rw [hT, Finset.image_insert]; ext p; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have nX : f q ∉ X := fun h' => q2 (by simp [hT, h'])
    have nX' : f q ∉ X.image f := fun h' => q2 (by rw [hT]; simp only [Finset.mem_union]; tauto)
    have nX2 : f (f q) ∉ X := fun h' => q3 (by simp [hT, h'])
    have nR : f q ∉ R := fun h' => q2 (by simp [hT, h'])
    have nR2 : f (f q) ∉ R := fun h' => q3 (by simp [hT, h'])
    refine ⟨insert (f q) X, by rw [Finset.card_insert_of_notMem nX, c], ?_, ?_, ?_, ?_⟩
    · rw [Finset.image_insert, Finset.disjoint_insert_left, Finset.disjoint_insert_right,
        Finset.mem_insert, not_or]
      exact ⟨⟨ne, nX'⟩, nX2, d1⟩
    · rw [Finset.image_insert, Finset.insert_union, Finset.union_insert,
        Finset.disjoint_insert_right, Finset.disjoint_insert_right]
      exact ⟨nR, nR2, d2⟩
    · intro p hp
      have hp' : p ∈ insert (f q) (insert (f (f q)) T) := e ▸ Finset.mem_union_right _ hp
      rw [e]
      simp only [Finset.mem_insert] at hp' ⊢
      rcases hp' with rfl | rfl | hp'
      · rw [Equiv.symm_apply_apply]; tauto
      · rw [Equiv.symm_apply_apply]; tauto
      · rcases Finset.mem_union.1 hp with hp | hp
        · rcases Finset.mem_insert.1 hp with rfl | hp
          · exact absurd hp' q2
          · exact Or.inr (Or.inr (cl p (Finset.mem_union_left _ hp)))
        · rw [Finset.image_insert, Finset.mem_insert] at hp
          rcases hp with rfl | hp
          · exact absurd hp' q3
          · exact Or.inr (Or.inr (cl p (Finset.mem_union_right _ hp)))
    · rw [e]
      refine (Finset.card_le_card (t := insert (f (f q)) ((T.filter fun q => f q ∉ T).erase q))
        fun p hp => ?_).trans ?_
      · simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, not_or] at hp ⊢
        obtain ⟨rfl | rfl | h1, h2, h3, h4⟩ := hp
        · exact absurd rfl h3
        · exact Or.inl rfl
        · exact Or.inr ⟨fun h' => h2 (by rw [h']), h1, h4⟩
      · refine (Finset.card_insert_le _ _).trans ?_
        have q4 : q ∈ T.filter fun q => f q ∉ T := Finset.mem_filter.2 ⟨q1, q2⟩
        rw [Finset.card_erase_of_mem q4]
        have := Finset.card_pos.2 ⟨q, q4⟩
        omega

/-! ### Places with others on each side -/

section order

variable {idx : Q → ℕ}

theorem card_low (inj : Function.Injective idx) (T : Finset Q) (i : ℕ) :
    (T.filter fun z => (T.filter fun y => idx y < idx z).card < i).card ≤ i := by
  have key : ∀ {z z'}, z ∈ T → idx z < idx z' → (T.filter fun y => idx y < idx z).card <
      (T.filter fun y => idx y < idx z').card := fun {z z'} hz h =>
    Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun y hy => by
      rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.trans h⟩) |>.2
      ⟨z, Finset.mem_filter.2 ⟨hz, h⟩, by simp⟩)
  refine (Finset.card_le_card_of_injOn (fun z => (T.filter fun y => idx y < idx z).card)
    (t := Finset.range i) (fun z hz => ?_) fun z hz z' hz' e => ?_).trans (Finset.card_range i).le
  · exact Finset.mem_coe.2 (Finset.mem_range.2 (Finset.mem_filter.1 hz).2)
  · have h := (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).1
    have h' := (Finset.mem_filter.1 (Finset.mem_coe.1 hz')).1
    simp only at e
    rcases lt_trichotomy (idx z) (idx z') with l | l | l
    · have := key h l; omega
    · exact inj l
    · have := key h' l; omega

theorem card_high (inj : Function.Injective idx) (T : Finset Q) (i : ℕ) :
    (T.filter fun z => (T.filter fun y => idx z < idx y).card < i).card ≤ i := by
  have key : ∀ {z z'}, z' ∈ T → idx z < idx z' → (T.filter fun y => idx z' < idx y).card <
      (T.filter fun y => idx z < idx y).card := fun {z z'} hz h =>
    Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun y hy => by
      rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, h.trans hy.2⟩) |>.2
      ⟨z', Finset.mem_filter.2 ⟨hz, h⟩, by simp⟩)
  refine (Finset.card_le_card_of_injOn (fun z => (T.filter fun y => idx z < idx y).card)
    (t := Finset.range i) (fun z hz => ?_) fun z hz z' hz' e => ?_).trans (Finset.card_range i).le
  · exact Finset.mem_coe.2 (Finset.mem_range.2 (Finset.mem_filter.1 hz).2)
  · have h := (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).1
    have h' := (Finset.mem_filter.1 (Finset.mem_coe.1 hz')).1
    simp only at e
    rcases lt_trichotomy (idx z) (idx z') with l | l | l
    · have := key h' l; omega
    · exact inj l
    · have := key h l; omega

/-- The places of `T` with at least `i` others before and `j` after. -/
def cand (idx : Q → ℕ) (T : Finset Q) (i j : ℕ) : Finset Q :=
  T.filter fun z => i ≤ (T.filter fun y => idx y < idx z).card ∧
    j ≤ (T.filter fun y => idx z < idx y).card

theorem card_cand (inj : Function.Injective idx) (T : Finset Q) (i j : ℕ) :
    T.card ≤ (cand idx T i j).card + i + j := by
  classical
  have h1 := card_low inj T i
  have h2 := card_high inj T j
  have : T ⊆ cand idx T i j ∪ ((T.filter fun z => (T.filter fun y => idx y < idx z).card < i) ∪
      T.filter fun z => (T.filter fun y => idx z < idx y).card < j) := fun z hz => by
    simp only [cand, Finset.mem_union, Finset.mem_filter, hz, true_and]; omega
  have h3 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  have h4 := h3.trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
  omega

end order

/-- Three classes of a path: one of them is not an end of it. -/
theorem exists_inner {idx' : Q → ℕ} (inj : Function.Injective idx') {k : ℕ} {C : Finset Q}
    (hC : ∀ q ∈ C, idx' q < k) (h : 3 ≤ C.card) : ∃ z ∈ C, 0 < idx' z ∧ idx' z + 1 < k := by
  classical
  by_contra hh
  push Not at hh
  have : C.image idx' ⊆ {0, k - 1} := fun i hi => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hi
    have := hC q hq
    have := hh q hq
    rw [Finset.mem_insert, Finset.mem_singleton]; omega
  have h1 := (Finset.card_le_card this).trans Finset.card_le_two
  rw [Finset.card_image_of_injective _ inj] at h1
  omega

/-- One of two places, `w`, and one place in each of three sets, not `w`. -/
theorem exists_avoid [DecidableEq Q] {w₁ w₂ : Q} (hw : w₁ ≠ w₂) {P₁ P₂ P₃ : Finset Q}
    (h1 : 0 < P₁.card) (h2 : 0 < P₂.card) (h3 : 0 < P₃.card)
    (two : 2 ≤ P₁.card ∧ 2 ≤ P₂.card ∨ 2 ≤ P₁.card ∧ 2 ≤ P₃.card ∨ 2 ≤ P₂.card ∧ 2 ≤ P₃.card) :
    ∃ w, (w = w₁ ∨ w = w₂) ∧ ∃ a ∈ P₁, ∃ b ∈ P₂, ∃ c ∈ P₃, w ≠ a ∧ w ≠ b ∧ w ≠ c := by
  have pick : ∀ y : Q, ∃ w, (w = w₁ ∨ w = w₂) ∧ w ≠ y := fun y => by
    by_cases h : w₁ = y
    · exact ⟨w₂, Or.inr rfl, fun e => hw (h.trans e.symm)⟩
    · exact ⟨w₁, Or.inl rfl, h⟩
  have big : ∀ {P : Finset Q}, 2 ≤ P.card → ∀ w, ∃ a ∈ P, w ≠ a := fun {P} h w => by
    obtain ⟨a, ha, ne⟩ := Finset.exists_mem_ne (s := P) (by omega) w
    exact ⟨a, ha, ne.symm⟩
  rcases two with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · obtain ⟨y, hy⟩ := Finset.card_pos.1 h3
    obtain ⟨w, hw, n⟩ := pick y
    obtain ⟨u, u1, u2⟩ := big a w
    obtain ⟨v, v1, v2⟩ := big b w
    exact ⟨w, hw, u, u1, v, v1, y, hy, u2, v2, n⟩
  · obtain ⟨y, hy⟩ := Finset.card_pos.1 h2
    obtain ⟨w, hw, n⟩ := pick y
    obtain ⟨u, u1, u2⟩ := big a w
    obtain ⟨v, v1, v2⟩ := big b w
    exact ⟨w, hw, u, u1, y, hy, v, v1, u2, n, v2⟩
  · obtain ⟨y, hy⟩ := Finset.card_pos.1 h1
    obtain ⟨w, hw, n⟩ := pick y
    obtain ⟨u, u1, u2⟩ := big a w
    obtain ⟨v, v1, v2⟩ := big b w
    exact ⟨w, hw, y, hy, u, u1, v, v1, n, u2, v2⟩

end LiftedTours
