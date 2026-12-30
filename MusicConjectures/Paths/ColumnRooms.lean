module

public import MusicConjectures.Paths.ColumnMarks

/-!
# Room for the squares of three bundles, with one more square

The number of classes is odd and a tree on them is given by columns (`ColumnTree.lean`). Here the
path, the classes reached from it and the marks (`ColumnMarks.lean`) are chosen so that the squares
of the bundles 1 and 2 find a height (`LabelRoom` in `ColumnHeights.lean`), with one more square
on the bundle 0.

* `Few`: how many squares of the bundle 0 meet in a class, from the marks.
* `Stem.room_one`, `Stem.room_two`: as many tours in the bundle 1, or 2, as the order `m` of the
  step.
* `Stem.room_two_half`: at most half as many in the bundle 2.
* `exists_five`: the marks when both bundles have `m` tours.
* `Stem.exists_columns`: the columns from a path, the classes reached from it and the marks.
* **`exists_columns`**: the columns, when there are enough classes for the numbers of squares.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
/-- Loads up to `W`: for each value `v` some columns are below it. -/
theorem room_of_few {g W : ℕ} {E : Finset Q} {w : Q → ℕ} (card : E.card + 1 = g)
    (hW : ∀ q ∈ E, w q ≤ W)
    (h : ∀ v, 2 ≤ v → v ≤ W → v ≤ (E.filter fun q => w q < v).card + 1) : LabelRoom g E w :=
  room_of_lt card fun q hq => by
    by_cases h1 : 2 ≤ w q
    · exact h _ h1 (hW q hq)
    · omega

/-- At most two squares in a class of `S`, one outside `Y`, none in `Z`. -/
def Few (a : Q → ℕ) (S Y Z : Finset Q) : Prop :=
  ∀ p ∈ S, a p ≤ 2 ∧ (p ∉ Y → a p ≤ 1) ∧ (p ∈ Z → a p = 0)

namespace Stem

variable {μ : Fin 3 → Equiv.Perm Q} {R N : Finset Q} {o : Q} {idx' : Q → ℕ} {k : ℕ}
  (T : Stem μ R N o idx' k) {a : Q → ℕ} {Y Z : Finset Q}

omit [Fintype Q] in
theorem mem_one {q : Q} : q ∈ (R.erase o).image (μ 1).symm ↔ μ 1 q ≠ o ∧ μ 1 q ∈ R := by
  rw [Finset.mem_image]
  exact ⟨fun ⟨p, hp, e⟩ => by
    rw [← e, Equiv.apply_symm_apply]; exact Finset.mem_erase.1 hp,
    fun h => ⟨μ 1 q, Finset.mem_erase.2 h, by simp⟩⟩

omit [Fintype Q] in
theorem mem_two {q : Q} : q ∈ N.image (μ 2).symm ↔ μ 2 q ∈ N := by
  rw [Finset.mem_image]
  exact ⟨fun ⟨p, hp, e⟩ => by rwa [← e, Equiv.apply_symm_apply], fun h => ⟨μ 2 q, h, by simp⟩⟩

include T

theorem card_one (hk : k ≤ Fintype.card Q) : ((R.erase o).image (μ 1).symm).card + 1 = k := by
  have cR : R.card = k := by
    rw [← T.num'.card_lt hk]; congr 1; ext q; simp [T.mR]
  rw [Finset.card_image_of_injective _ (Equiv.injective _), Finset.card_erase_of_mem T.mem_o, cR]
  have := T.k0; omega

/-- The squares of the bundle 1 do not meet the classes of `N`. -/
theorem ends_one {p : Q} (hp : p ∈ N) : endsAt (μ 1) ((R.erase o).image (μ 1).symm) p = 0 := by
  have hR : p ∉ R := Finset.disjoint_right.1 T.dis hp
  unfold endsAt
  rw [ite_eq_right fun h => ?_, ite_eq_right fun h => ?_]
  · have := (mem_one.1 h).2
    rw [Equiv.apply_symm_apply] at this; exact hR this
  · have := T.symm_mem (mem_one.1 h).2 (mem_one.1 h).1
    rw [Equiv.symm_apply_apply] at this; exact hR this

/-- **As many tours as the order, bundle 1**: `z` is inside the path, and one of its neighbours is
not in `Y`. -/
theorem room_one (F : Few a (R ∪ N) Y Z) (h8 : 8 ≤ k) (hk : k ≤ Fintype.card Q)
    (cY : Y.card ≤ 3) {z w : Q} (hz : z ∈ Z) (z0 : 0 < idx' z) (z1 : idx' z + 1 < k)
    (hw : w = (μ 1).symm z ∨ w = μ 1 z) (wY : w ∉ Y) :
    LabelRoom k ((R.erase o).image (μ 1).symm) fun q => (a q + a (μ 1 q)) / 1 := by
  set E := (R.erase o).image (μ 1).symm with hE
  have cE : E.card + 1 = k := T.card_one hk
  have zo : z ≠ o := by rintro rfl; rw [T.num'.zero] at z0; omega
  have zR : z ∈ R := (T.mR z).2 (by omega)
  have u1 := T.num'.pred zo
  have u2 := T.num'.succ z (by omega)
  have m1 : (μ 1).symm z ∈ E := mem_one.2 (by rw [Equiv.apply_symm_apply]; exact ⟨zo, zR⟩)
  have m2 : z ∈ E := mem_one.2 ⟨fun e => by rw [e, T.num'.zero] at u2; omega,
    (T.mR _).2 (by omega)⟩
  have ne : (μ 1).symm z ≠ z := fun e => by rw [e] at u1; omega
  have mem : ∀ {q}, q ∈ E → q ∈ R ∪ N ∧ μ 1 q ∈ R ∪ N := fun {q} hq => by
    have h := mem_one.1 hq
    have := T.symm_mem h.2 h.1
    rw [Equiv.symm_apply_apply] at this
    exact ⟨Finset.mem_union_left _ this, Finset.mem_union_left _ h.2⟩
  have az : a z = 0 := (F z (Finset.mem_union_left _ zR)).2.2 hz
  have aw : a w ≤ 1 := (F w (by
    rcases hw with rfl | rfl
    · exact (mem m1).1
    · exact (mem m2).2)).2.1 wY
  have a1 := (F _ (mem m1).1).1
  have a2 := (F _ (mem m2).2).1
  have low : ∀ q ∈ E, ¬ a q + a (μ 1 q) < 4 → q ∈ Y := fun q hq h => by
    by_contra hh
    have := (F q (mem hq).1).2.1 hh
    have := (F _ (mem hq).2).1
    omega
  have c4 := Finset.card_filter_add_card_filter_not (s := E) fun q => a q + a (μ 1 q) < 4
  have c4' := (Finset.card_le_card (s := E.filter fun q => ¬ a q + a (μ 1 q) < 4) (t := Y)
    fun q hq => low q (Finset.mem_filter.1 hq).1 (Finset.mem_filter.1 hq).2).trans cY
  simp only [Nat.div_one]
  refine room_of_few (W := 4) cE (fun q hq => ?_) fun v h2 h4 => ?_
  · have := (F q (mem hq).1).1
    have := (F _ (mem hq).2).1
    omega
  rcases (by omega : v = 2 ∨ v = 3 ∨ v = 4) with rfl | rfl | rfl
  · have : 0 < (E.filter fun q => a q + a (μ 1 q) < 2).card := Finset.card_pos.2 (by
      rcases hw with rfl | rfl
      · exact ⟨_, Finset.mem_filter.2 ⟨m1, by rw [Equiv.apply_symm_apply]; omega⟩⟩
      · exact ⟨_, Finset.mem_filter.2 ⟨m2, by omega⟩⟩)
    omega
  · have : ({(μ 1).symm z, z} : Finset Q).card ≤ (E.filter fun q => a q + a (μ 1 q) < 3).card :=
      Finset.card_le_card fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact Finset.mem_filter.2 ⟨m1, by rw [Equiv.apply_symm_apply]; omega⟩
        · exact Finset.mem_filter.2 ⟨m2, by omega⟩
    rw [Finset.card_pair ne] at this
    omega
  · omega

/-- At most half as many tours as the order, bundle 1. -/
theorem room_one_half (F : Few a (R ∪ N) Y Z) (hk : k ≤ Fintype.card Q) (cY : Y.card ≤ 1)
    (move : ∀ q, μ 1 q ≠ q) :
    LabelRoom k ((R.erase o).image (μ 1).symm) fun q => (a q + a (μ 1 q)) / 2 := by
  refine room_of_few (W := 1) (T.card_one hk) (fun q hq => ?_) fun v h2 h4 => by omega
  have h := mem_one.1 hq
  have h' := T.symm_mem h.2 h.1
  rw [Equiv.symm_apply_apply] at h'
  have h1 := F q (Finset.mem_union_left _ h')
  have h2 := F _ (Finset.mem_union_left _ h.2)
  by_cases hY : q ∈ Y
  · have := h2.2.1 fun h3 => move q (Finset.card_le_one.1 cY _ h3 _ hY)
    omega
  · have := h1.2.1 hY
    omega

/-- How many squares meet at the ends of the squares of the bundle 2. -/
def load (_ : Stem μ R N o idx' k) (a : Q → ℕ) (q : Q) : ℕ :=
  a q + endsAt (μ 1) ((R.erase o).image (μ 1).symm) q +
    (a (μ 2 q) + endsAt (μ 1) ((R.erase o).image (μ 1).symm) (μ 2 q))

theorem load_le (F : Few a (R ∪ N) Y Z) {q : Q} (hq : q ∈ N.image (μ 2).symm) :
    T.load a q ≤ 6 ∧ (q ∈ N → T.load a q = a q + a (μ 2 q)) ∧
      (5 ≤ T.load a q → q ∈ Y ∩ R ∨ μ 2 q ∈ Y ∩ N) ∧ (6 ≤ T.load a q → μ 2 q ∈ Y ∩ N) := by
  have h := mem_two.1 hq
  have h' := T.cl _ h
  rw [Equiv.symm_apply_apply] at h'
  have h1 := F q h'
  have h2 := F _ (Finset.mem_union_right _ h)
  have e2 := T.ends_one h
  have e1 : endsAt (μ 1) ((R.erase o).image (μ 1).symm) q ≤ 2 := by
    unfold endsAt; split_ifs <;> omega
  have eN := fun hN : q ∈ N => T.ends_one hN
  unfold load
  refine ⟨by omega, fun hN => by rw [eN hN, e2]; omega, fun h5 => ?_, fun h6 => ?_⟩
  · by_cases y2 : μ 2 q ∈ Y
    · exact Or.inr (Finset.mem_inter.2 ⟨y2, h⟩)
    have := h2.2.1 y2
    refine Or.inl (Finset.mem_inter.2 ⟨?_, ?_⟩)
    · by_contra hh
      have := h1.2.1 hh; omega
    · refine (Finset.mem_union.1 h').resolve_right fun hN => ?_
      have := eN hN; omega
  · refine Finset.mem_inter.2 ⟨?_, h⟩
    by_contra hh
    have := h2.2.1 hh; omega

/-- Few columns with six squares at the ends. -/
theorem card_six (F : Few a (R ∪ N) Y Z) (cN : (Y ∩ N).card ≤ 1) :
    N.card ≤ ((N.image (μ 2).symm).filter fun q => T.load a q < 6).card + 1 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := N.image (μ 2).symm)
    fun q => T.load a q < 6
  have h2 := (Finset.card_le_card (s := (N.image (μ 2).symm).filter fun q => ¬ T.load a q < 6)
    (t := (Y ∩ N).image (μ 2).symm) fun q hq => by
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hq
      exact Finset.mem_image.2 ⟨_, (T.load_le F h3).2.2.2 (by omega), by simp⟩).trans
    Finset.card_image_le
  rw [Finset.card_image_of_injective N (Equiv.injective _)] at h1
  omega

/-- **At most half as many tours as the order, bundle 2.** -/
theorem room_two_half (F : Few a (R ∪ N) Y Z) (cN : (Y ∩ N).card ≤ 1) {m g : ℕ} (h8 : 8 ≤ m)
    (hg : N.card + 1 = g) (h : 2 * g = m ∧ (∃ x ∈ N, μ 2 x ∈ N ∧ x ≠ μ 2 x) ∨ 3 * g = m ∨
      4 * g ≤ m) :
    ∃ j, 0 < j ∧ j * g ≤ m ∧ LabelRoom g (N.image (μ 2).symm) fun q => T.load a q / j := by
  have cE : (N.image (μ 2).symm).card + 1 = g := by
    rw [Finset.card_image_of_injective _ (Equiv.injective _), hg]
  have six := T.card_six F cN
  rcases h with ⟨h, x, x1, x2, x3⟩ | h | h
  · refine ⟨2, by omega, by omega, room_of_few (W := 3) cE (fun q hq => ?_) fun v h2 h4 => ?_⟩
    · have := (T.load_le F hq).1; omega
    rcases (by omega : v = 2 ∨ v = 3) with rfl | rfl
    · have xE : x ∈ N.image (μ 2).symm := mem_two.2 x2
      have : 0 < ((N.image (μ 2).symm).filter fun q => T.load a q / 2 < 2).card := by
        refine Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨xE, ?_⟩⟩
        rw [(T.load_le F xE).2.1 x1]
        have h1 := F x (Finset.mem_union_right _ x1)
        have h2 := F _ (Finset.mem_union_right _ x2)
        by_cases hY : x ∈ Y
        · have := h2.2.1 fun h3 => x3 (Finset.card_le_one.1 cN _ (Finset.mem_inter.2 ⟨hY, x1⟩) _
            (Finset.mem_inter.2 ⟨h3, x2⟩))
          omega
        · have := h1.2.1 hY; omega
      omega
    · have : ∀ q, T.load a q / 2 < 3 ↔ T.load a q < 6 := fun q => by omega
      simp only [this]; omega
  · refine ⟨3, by omega, by omega, room_of_few (W := 2) cE (fun q hq => ?_) fun v h2 h4 => ?_⟩
    · have := (T.load_le F hq).1; omega
    obtain rfl : v = 2 := by omega
    have : ∀ q, T.load a q / 3 < 2 ↔ T.load a q < 6 := fun q => by omega
    simp only [this]; omega
  · refine ⟨4, by omega, by omega, room_of_few (W := 1) cE (fun q hq => ?_) fun v h2 h4 => by
      omega⟩
    have := (T.load_le F hq).1; omega

/-- **As many tours as the order, bundle 2**: three pairs of neighbours in `N`, one of them with
a class of `Z` and one that is not in `Y`. -/
theorem room_two (F : Few a (R ∪ N) Y Z) (cY : Y.card ≤ 3) (cN : (Y ∩ N).card ≤ 1) {g : ℕ}
    (h8 : 8 ≤ g) (hg : N.card + 1 = g) {X : Finset Q} (cX : X.card = 3)
    (dX : Disjoint X (X.image (μ 2))) (sX : X ∪ X.image (μ 2) ⊆ N) {x : Q} (hx : x ∈ X)
    (hz : x ∈ Z ∧ μ 2 x ∉ Y ∨ μ 2 x ∈ Z ∧ x ∉ Y) :
    LabelRoom g (N.image (μ 2).symm) fun q => T.load a q / 1 := by
  set E := N.image (μ 2).symm with hE
  have cE : E.card + 1 = g := by
    rw [Finset.card_image_of_injective _ (Equiv.injective _), hg]
  have six := T.card_six F cN
  rw [← hE] at six
  have X1 : ∀ {q}, q ∈ X → q ∈ N := fun h => sX (Finset.mem_union_left _ h)
  have X2 : ∀ {q}, q ∈ X → μ 2 q ∈ N := fun h =>
    sX (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
  have XE : ∀ {q}, q ∈ X → q ∈ E := fun h => mem_two.2 (X2 h)
  have lx : T.load a x ≤ 1 := by
    rw [(T.load_le F (XE hx)).2.1 (X1 hx)]
    have h1 := F x (Finset.mem_union_right _ (X1 hx))
    have h2 := F _ (Finset.mem_union_right _ (X2 hx))
    rcases hz with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have := h1.2.2 h3; have := h2.2.1 h4; omega
    · have := h2.2.2 h3; have := h1.2.1 h4; omega
  -- the classes of the pairs that are in `Y`
  have three : ∀ {q}, q ∈ X → ¬ T.load a q < 3 → q ∈ Y ∨ μ 2 q ∈ Y := fun {q} hq h => by
    rw [(T.load_le F (XE hq)).2.1 (X1 hq)] at h
    by_contra hh
    rw [not_or] at hh
    have := (F q (Finset.mem_union_right _ (X1 hq))).2.1 hh.1
    have := (F _ (Finset.mem_union_right _ (X2 hq))).2.1 hh.2
    omega
  have l3 : ∀ {q}, q ∈ X → T.load a q < 4 := fun {q} hq => by
    rw [(T.load_le F (XE hq)).2.1 (X1 hq)]
    have h1 := F q (Finset.mem_union_right _ (X1 hq))
    have h2 := F _ (Finset.mem_union_right _ (X2 hq))
    by_cases hY : q ∈ Y
    · have := h2.2.1 fun h3 => by
        have e := Finset.card_le_one.1 cN _ (Finset.mem_inter.2 ⟨hY, X1 hq⟩) _
          (Finset.mem_inter.2 ⟨h3, X2 hq⟩)
        exact Finset.disjoint_left.1 dX hq (Finset.mem_image.2 ⟨q, hq, e.symm⟩)
      omega
    · have := h1.2.1 hY; omega
  have c3 : (X.filter fun q => ¬ T.load a q < 3).card ≤ 1 := by
    refine (Finset.card_le_card_of_injOn (t := Y ∩ N) (fun q => if q ∈ Y then q else μ 2 q)
      (fun q hq => ?_) fun q hq q' hq' e => ?_).trans cN
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
      rw [Finset.mem_coe, Finset.mem_inter]
      beta_reduce
      by_cases hY : q ∈ Y
      · rw [ite_eq_left hY]; exact ⟨hY, X1 h1⟩
      · rw [ite_eq_right hY]; exact ⟨(three h1 h2).resolve_left hY, X2 h1⟩
    · have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).1
      have h1' := (Finset.mem_filter.1 (Finset.mem_coe.1 hq')).1
      simp only at e
      split_ifs at e
      · exact e
      · exact absurd (Finset.mem_image.2 ⟨q', h1', e.symm⟩) (Finset.disjoint_left.1 dX h1)
      · exact absurd (Finset.mem_image.2 ⟨q, h1, e⟩) (Finset.disjoint_left.1 dX h1')
      · exact (μ 2).injective e
  have c3' := Finset.card_filter_add_card_filter_not (s := X) fun q => T.load a q < 3
  have mono : ∀ v, (X.filter fun q => T.load a q < v).card ≤
      (E.filter fun q => T.load a q < v).card :=
    fun v => Finset.card_le_card (Finset.filter_subset_filter _ fun q h => XE h)
  have c5 := Finset.card_filter_add_card_filter_not (s := E) fun q => T.load a q < 5
  have c5' : (E.filter fun q => ¬ T.load a q < 5).card ≤ 3 := by
    have s1 : (E.filter fun q => ¬ T.load a q < 5) ⊆ (Y ∩ R) ∪ (Y ∩ N).image (μ 2).symm := by
      intro q hq
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
      rcases (T.load_le F h1).2.2.1 (by omega) with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h, by simp⟩)
    have s2 : ((Y ∩ R) ∪ (Y ∩ N)).card = (Y ∩ R).card + (Y ∩ N).card :=
      Finset.card_union_of_disjoint (T.dis.mono Finset.inter_subset_right Finset.inter_subset_right)
    have s3 : ((Y ∩ R) ∪ (Y ∩ N)).card ≤ Y.card := Finset.card_le_card
      (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    have s4 := (Finset.card_le_card s1).trans (Finset.card_union_le _ _)
    have s5 : ((Y ∩ N).image (μ 2).symm).card ≤ (Y ∩ N).card := Finset.card_image_le
    omega
  simp only [Nat.div_one]
  refine room_of_few (W := 6) cE (fun q hq => (T.load_le F hq).1) fun v h2 h4 => ?_
  rcases (by omega : v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6) with rfl | rfl | rfl | rfl | rfl
  · have : 0 < (E.filter fun q => T.load a q < 2).card :=
      Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨XE hx, by omega⟩⟩
    omega
  · have := mono 3; omega
  · have := mono 4
    rw [Finset.filter_true_of_mem fun q hq => l3 hq] at this
    omega
  · omega
  · omega

end Stem

/-! ### The marks when both bundles have as many tours as the order -/

/-- The marks for a class `p` of `N`, in a pair with `p'`. -/
structure FiveMarks (f : Equiv.Perm Q) (R N : Finset Q) (idx idx' : Q → ℕ) (k : ℕ) (p p' : Q)
    (Y Z : Finset Q) : Prop where
  marks : Marks idx Y Z
  sub : Y ⊆ R ∪ N
  card : Y.card ≤ 3
  few : (Y ∩ N).card ≤ 1
  inner : ∃ z ∈ Z, 0 < idx' z ∧ idx' z + 1 < k ∧ ∃ w, (w = f.symm z ∨ w = f z) ∧ w ∉ Y
  mem : p ∈ Z
  other : p' ∉ Y

section five

variable {f : Equiv.Perm Q} {R N : Finset Q} {idx idx' : Q → ℕ} {o : Q} {k : ℕ} {p p' : Q}
  {A U : Finset Q}

omit [Fintype Q] in
private theorem five_aux {u a b : Q} (dis : Disjoint R N) (hu : u ∈ R ∪ N) (ha : a ∈ R)
    (hb : b ∈ R) (hp' : p' ∈ N) (hU : u ≠ p') : ({u, a, b} : Finset Q) ⊆ R ∪ N ∧
      ({u, a, b} : Finset Q).card ≤ 3 ∧ (({u, a, b} : Finset Q) ∩ N).card ≤ 1 ∧
      p' ∉ ({u, a, b} : Finset Q) := by
  have nN : ∀ {q}, q ∈ R → q ∉ N := fun h => Finset.disjoint_left.1 dis h
  refine ⟨fun q hq => ?_, Finset.card_le_three, ?_, fun h => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    exacts [hu, Finset.mem_union_left _ ha, Finset.mem_union_left _ hb]
  · refine (Finset.card_le_card (t := {u}) fun q hq => ?_).trans (by simp)
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    obtain ⟨rfl | rfl | rfl, h⟩ := hq
    exacts [rfl, absurd h (nN ha), absurd h (nN hb)]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    exacts [hU rfl, nN ha hp', nN hb hp']

/-- One class of `U` before `p`, then two classes of `A` with one between them. -/
theorem exists_five_up (num' : Numbered f o idx') (hk : k ≤ Fintype.card Q) (dis : Disjoint R N)
    (hp' : p' ∈ N) (sA : A ⊆ R) (hA : ∀ q ∈ A, idx p < idx q) (sU : U ⊆ R ∪ N)
    (hU : ∀ u ∈ U, idx u < idx p ∧ u ≠ p') {z : Q} (z0 : 0 < idx' z)
    (z1 : idx' z + 1 < k) (h1 : 0 < (A.filter fun y => idx y < idx z).card)
    (h2 : 0 < (A.filter fun y => idx z < idx y).card) (h3 : 0 < U.card)
    (two : 2 ≤ (A.filter fun y => idx y < idx z).card ∧ 2 ≤ (A.filter fun y => idx z < idx y).card ∨
      2 ≤ (A.filter fun y => idx y < idx z).card ∧ 2 ≤ U.card ∨
      2 ≤ (A.filter fun y => idx z < idx y).card ∧ 2 ≤ U.card) :
    ∃ Y Z, FiveMarks f R N idx idx' k p p' Y Z := by
  have u1 := num'.pred (q := z) (by rintro rfl; rw [num'.zero] at z0; omega)
  have u2 := num'.succ z (by omega)
  obtain ⟨w, hw, a, ha, b, hb, u, hu, n1, n2, n3⟩ := exists_avoid (w₁ := f.symm z) (w₂ := f z)
    (fun e => by rw [e] at u1; omega) h1 h2 h3 two
  rw [Finset.mem_filter] at ha hb
  obtain ⟨s1, s2, s3, s4⟩ := five_aux dis (sU hu) (sA ha.1) (sA hb.1) hp' (hU u hu).2
  exact ⟨{u, a, b}, {p, z}, Marks.five (hU u hu).1 (hA a ha.1) ha.2 hb.2, s1, s2, s3,
    ⟨z, by simp, z0, z1, w, hw, by simp [n1, n2, n3]⟩, by simp, s4⟩

/-- Two classes of `A` with one between them, then `p`, then one class of `U`. -/
theorem exists_five_down (num' : Numbered f o idx') (hk : k ≤ Fintype.card Q) (dis : Disjoint R N)
    (hp' : p' ∈ N) (sA : A ⊆ R) (hA : ∀ q ∈ A, idx q < idx p) (sU : U ⊆ R ∪ N)
    (hU : ∀ u ∈ U, idx p < idx u ∧ u ≠ p') {z : Q} (z0 : 0 < idx' z)
    (z1 : idx' z + 1 < k) (h1 : 0 < (A.filter fun y => idx y < idx z).card)
    (h2 : 0 < (A.filter fun y => idx z < idx y).card) (h3 : 0 < U.card)
    (two : 2 ≤ (A.filter fun y => idx y < idx z).card ∧ 2 ≤ (A.filter fun y => idx z < idx y).card ∨
      2 ≤ (A.filter fun y => idx y < idx z).card ∧ 2 ≤ U.card ∨
      2 ≤ (A.filter fun y => idx z < idx y).card ∧ 2 ≤ U.card) :
    ∃ Y Z, FiveMarks f R N idx idx' k p p' Y Z := by
  have u1 := num'.pred (q := z) (by rintro rfl; rw [num'.zero] at z0; omega)
  have u2 := num'.succ z (by omega)
  obtain ⟨w, hw, a, ha, b, hb, u, hu, n1, n2, n3⟩ := exists_avoid (w₁ := f.symm z) (w₂ := f z)
    (fun e => by rw [e] at u1; omega) h1 h2 h3 two
  rw [Finset.mem_filter] at ha hb
  obtain ⟨s1, s2, s3, s4⟩ := five_aux dis (sU hu) (sA ha.1) (sA hb.1) hp' (hU u hu).2
  have e : ({a, b, u} : Finset Q) = {u, a, b} := by
    ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  exact ⟨{u, a, b}, {z, p}, e ▸ Marks.five ha.2 hb.2 (hA b hb.1) (hU u hu).1, s1, s2, s3,
    ⟨z, by simp, z0, z1, w, hw, by simp [n1, n2, n3]⟩, by simp, s4⟩

/-- **The marks when both bundles have as many tours as the order.** -/
theorem exists_five {g : Equiv.Perm Q} (num' : Numbered f o idx') (hk : k ≤ Fintype.card Q)
    (h8 : 8 ≤ k) (mR : ∀ q, q ∈ R ↔ idx' q < k) (dis : Disjoint R N)
    (inj : Function.Injective idx) {z₀ : Q} (hz : z₀ ∈ R ∪ N) (zero : idx z₀ = 0) {X : Finset Q}
    (cX : X.card = 3) (dX : Disjoint X (X.image g)) (sX : X ∪ X.image g ⊆ N) :
    ∃ Y Z, ∃ x ∈ X, FiveMarks f R N idx idx' k x (g x) Y Z ∨
      FiveMarks f R N idx idx' k (g x) x Y Z := by
  have cR : R.card = k := by
    rw [← num'.card_lt hk]; congr 1; ext q; simp [mR]
  have X1 : ∀ {q}, q ∈ X → q ∈ N := fun h => sX (Finset.mem_union_left _ h)
  have X2 : ∀ {q}, q ∈ X → g q ∈ N := fun h =>
    sX (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
  have nR : ∀ {q}, q ∈ N → q ∉ R := fun h => Finset.disjoint_right.1 dis h
  have inner : ∀ C ⊆ R, 3 ≤ C.card → ∃ z ∈ C, 0 < idx' z ∧ idx' z + 1 < k := fun C hC h =>
    exists_inner num'.inj (fun q hq => (mR q).1 (hC hq)) h
  have sum : ∀ {A : Finset Q} {z}, z ∈ A → (A.filter fun y => idx y < idx z).card +
      (A.filter fun y => idx z < idx y).card + 1 = A.card := by
    intro A z hz
    have h1 := Finset.card_filter_add_card_filter_not (s := A.erase z) fun y => idx y < idx z
    have e1 : (A.erase z).filter (fun y => idx y < idx z) = A.filter fun y => idx y < idx z := by
      ext q; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by rintro rfl; omega, h.1⟩, h.2⟩⟩
    have e2 : (A.erase z).filter (fun y => ¬ idx y < idx z) = A.filter fun y => idx z < idx y := by
      ext q; simp only [Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun h => ⟨h.1.2, ?_⟩, fun h => ⟨⟨by rintro rfl; omega, h.1⟩, by omega⟩⟩
      have : idx q ≠ idx z := fun e => h.1.1 (inj e)
      omega
    have := Finset.card_pos.2 ⟨z, hz⟩
    rw [e1, e2, Finset.card_erase_of_mem hz] at h1
    omega
  have sc : ∀ (A : Finset Q) i j, cand idx A i j ⊆ A := fun A i j => Finset.filter_subset _ _
  -- a class of the pairs with classes of `R` on both sides
  have both : ∀ {p p'}, p ∈ N → p' ∈ N → (∃ r ∈ R, idx r < idx p) → (∃ r ∈ R, idx p < idx r) →
      ∃ Y Z, FiveMarks f R N idx idx' k p p' Y Z := by
    rintro p p' hp hp' ⟨r, r1, r2⟩ ⟨r', r1', r2'⟩
    let A := R.filter fun q => idx p < idx q
    let B := R.filter fun q => idx q < idx p
    have sA : A ⊆ R := Finset.filter_subset _ _
    have sB : B ⊆ R := Finset.filter_subset _ _
    have mA : ∀ q ∈ A, idx p < idx q := fun q hq => (Finset.mem_filter.1 hq).2
    have mB : ∀ q ∈ B, idx q < idx p := fun q hq => (Finset.mem_filter.1 hq).2
    have a0 : 0 < A.card := Finset.card_pos.2 ⟨r', Finset.mem_filter.2 ⟨r1', r2'⟩⟩
    have b0 : 0 < B.card := Finset.card_pos.2 ⟨r, Finset.mem_filter.2 ⟨r1, r2⟩⟩
    have ne : ∀ q ∈ R, q ≠ p' := fun q hq e => nR hp' (e ▸ hq)
    have c : B.card + A.card = k := by
      have := Finset.card_filter_add_card_filter_not (s := R) fun q => idx q < idx p
      rw [cR] at this
      have e : R.filter (fun q => ¬ idx q < idx p) = A := by
        ext q; simp only [A, Finset.mem_filter]
        refine and_congr_right fun hq => ⟨fun h => ?_, fun h => by omega⟩
        have : idx q ≠ idx p := fun e => nR hp (inj e ▸ hq)
        omega
      rwa [e] at this
    have up : ∀ {z}, z ∈ A → 0 < idx' z → idx' z + 1 < k →
        0 < (A.filter fun y => idx y < idx z).card → 0 < (A.filter fun y => idx z < idx y).card →
        (2 ≤ (A.filter fun y => idx y < idx z).card ∧
          2 ≤ (A.filter fun y => idx z < idx y).card ∨ 2 ≤ B.card ∧ 4 ≤ A.card) →
        ∃ Y Z, FiveMarks f R N idx idx' k p p' Y Z := fun {z} hz z0 z1 h1 h2 two =>
      exists_five_up num' hk dis hp' sA mA (sB.trans Finset.subset_union_left)
        (fun u hu => ⟨mB u hu, ne u (sB hu)⟩) z0 z1 h1 h2 b0 (by have := sum hz; omega)
    have down : ∀ {z}, z ∈ B → 0 < idx' z → idx' z + 1 < k →
        0 < (B.filter fun y => idx y < idx z).card → 0 < (B.filter fun y => idx z < idx y).card →
        (2 ≤ (B.filter fun y => idx y < idx z).card ∧
          2 ≤ (B.filter fun y => idx z < idx y).card ∨ 2 ≤ A.card ∧ 4 ≤ B.card) →
        ∃ Y Z, FiveMarks f R N idx idx' k p p' Y Z := fun {z} hz z0 z1 h1 h2 two =>
      exists_five_down num' hk dis hp' sB mB (sA.trans Finset.subset_union_left)
        (fun u hu => ⟨mA u hu, ne u (sA hu)⟩) z0 z1 h1 h2 a0 (by have := sum hz; omega)
    have cA := card_cand inj A
    have cB := card_cand inj B
    by_cases a5 : 5 ≤ A.card
    · by_cases b2 : 2 ≤ B.card
      · obtain ⟨z, hz, z0, z1⟩ := inner _ ((sc A 1 1).trans sA) (by have := cA 1 1; omega)
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hz
        exact up h1 z0 z1 h2 h3 (Or.inr ⟨b2, by omega⟩)
      · obtain ⟨z, hz, z0, z1⟩ := inner _ ((sc A 2 2).trans sA) (by have := cA 2 2; omega)
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hz
        exact up h1 z0 z1 (by omega) (by omega) (Or.inl ⟨h2, h3⟩)
    by_cases b5 : 5 ≤ B.card
    · by_cases a2 : 2 ≤ A.card
      · obtain ⟨z, hz, z0, z1⟩ := inner _ ((sc B 1 1).trans sB) (by have := cB 1 1; omega)
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hz
        exact down h1 z0 z1 h2 h3 (Or.inr ⟨a2, by omega⟩)
      · obtain ⟨z, hz, z0, z1⟩ := inner _ ((sc B 2 2).trans sB) (by have := cB 2 2; omega)
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hz
        exact down h1 z0 z1 (by omega) (by omega) (Or.inl ⟨h2, h3⟩)
    obtain ⟨z, hz, z0, z1⟩ := inner (cand idx A 1 1 ∪ cand idx B 1 1)
      (Finset.union_subset ((sc A 1 1).trans sA) ((sc B 1 1).trans sB)) (by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun q h h' => by
          have := mA q (sc _ _ _ h); have := mB q (sc _ _ _ h'); omega)]
        have := cA 1 1; have := cB 1 1; omega)
    rcases Finset.mem_union.1 hz with hz | hz <;> obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hz
    · exact up h1 z0 z1 h2 h3 (Or.inr (by omega))
    · exact down h1 z0 z1 h2 h3 (Or.inr (by omega))
  by_cases hb : ∃ x ∈ X, (∃ r ∈ R, idx r < idx x) ∧ (∃ r ∈ R, idx x < idx r) ∨
      (∃ r ∈ R, idx r < idx (g x)) ∧ ∃ r ∈ R, idx (g x) < idx r
  · obtain ⟨x, hx, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hb
    · obtain ⟨Y, Z, h⟩ := both (X1 hx) (X2 hx) h1 h2
      exact ⟨Y, Z, x, hx, Or.inl h⟩
    · obtain ⟨Y, Z, h⟩ := both (X2 hx) (X1 hx) h1 h2
      exact ⟨Y, Z, x, hx, Or.inr h⟩
  -- else a pair without the first and the last class
  obtain ⟨l, hl, max⟩ := Finset.exists_max_image (R ∪ N) idx ⟨z₀, hz⟩
  obtain ⟨x, hx⟩ : (X \ ({z₀, l} : Finset Q).image fun v =>
      if v ∈ X then v else g.symm v).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.le_card_sdiff (({z₀, l} : Finset Q).image fun v =>
      if v ∈ X then v else g.symm v) X
    have h2 := (Finset.card_image_le (s := ({z₀, l} : Finset Q)) (f := fun v =>
      if v ∈ X then v else g.symm v)).trans Finset.card_le_two
    omega
  rw [Finset.mem_sdiff, Finset.mem_image] at hx
  obtain ⟨hx, no⟩ := hx
  have n1 : ∀ v ∈ ({z₀, l} : Finset Q), v ≠ x ∧ v ≠ g x := fun v hv =>
    ⟨fun e => no ⟨v, hv, by rw [e, ite_eq_left hx]⟩, fun e => no ⟨v, hv, by
      rw [e, ite_eq_right fun h => Finset.disjoint_left.1 dX h (Finset.mem_image_of_mem _ hx),
        Equiv.symm_apply_apply]⟩⟩
  have nz := n1 z₀ (by simp)
  have nl := n1 l (by simp)
  obtain ⟨z, hz', z0, z1⟩ := inner _ (sc R 2 2) (by have := card_cand inj R 2 2; omega)
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hz'
  by_cases hr : ∃ r ∈ R, idx r < idx x
  · obtain ⟨Y, Z, h⟩ := exists_five_down (p := x) (p' := g x) (U := {l}) num' hk dis (X2 hx)
      subset_rfl (fun q hq => by
        have h4 : ¬ idx x < idx q := fun h => hb ⟨x, hx, Or.inl ⟨hr, q, hq, h⟩⟩
        have : idx q ≠ idx x := fun e => nR (X1 hx) (inj e ▸ hq)
        omega) (Finset.singleton_subset_iff.2 hl) (fun u hu => by
        rw [Finset.mem_singleton.1 hu]
        have := max x (Finset.mem_union_right _ (X1 hx))
        have : idx l ≠ idx x := fun e => nl.1 (inj e)
        exact ⟨by omega, nl.2⟩) z0 z1 (by omega) (by omega) (by simp) (Or.inl ⟨h2, h3⟩)
    exact ⟨Y, Z, x, hx, Or.inl h⟩
  · obtain ⟨Y, Z, h⟩ := exists_five_up (p := x) (p' := g x) (U := {z₀}) num' hk dis (X2 hx)
      subset_rfl (fun q hq => by
        have h4 : ¬ idx q < idx x := fun h => hr ⟨q, hq, h⟩
        have : idx q ≠ idx x := fun e => nR (X1 hx) (inj e ▸ hq)
        omega) (Finset.singleton_subset_iff.2 hz) (fun u hu => by
        rw [Finset.mem_singleton.1 hu]
        have : idx z₀ ≠ idx x := fun e => nz.1 (inj e)
        exact ⟨by omega, nz.2⟩) z0 z1 (by omega) (by omega) (by simp) (Or.inl ⟨h2, h3⟩)
    exact ⟨Y, Z, x, hx, Or.inl h⟩

end five

/-! ### The columns -/

/-- **The columns from the marks.** If marks can be chosen, for any first class, such that `P` holds
for the numbers of squares of the bundle 0 in each class, then there are a tree `K` and one more
column `q₀` of the bundle 0 with `P`. -/
theorem Stem.exists_columns {μ : Fin 3 → Equiv.Perm Q} {R N : Finset Q} {o : Q} {idx' : Q → ℕ}
    {k : ℕ} (T : Stem μ R N o idx' k) (round : Round (μ 0)) (move : ∀ r q, μ r q ≠ q)
    (hk : k ≤ Fintype.card Q) {P : (Q → ℕ) → Prop}
    (marks : ∀ z₀ ∈ R ∪ N, ∀ idx, Numbered (μ 0) z₀ idx → ∃ Y Z, Marks idx Y Z ∧ Y ⊆ R ∪ N ∧
      ∀ a, Few a (R ∪ N) Y Z → P a) :
    ∃ (K : Fin 3 → Finset Q) (q₀ : Q), q₀ ∉ K 0 ∧
      (⨆ r, cols (μ r) (K r)).IsTree ∧ ∑ r, (K r).card + 1 = Fintype.card Q ∧
      (Odd (Fintype.card Q) → ∃ κ : Q → Bool,
        (∀ r, ∀ q ∈ K r, κ q ≠ κ (μ r q)) ∧ κ q₀ = κ (μ 0 q₀)) ∧
      K 1 = (R.erase o).image (μ 1).symm ∧ K 2 = N.image (μ 2).symm ∧
      (K 1).card + 1 = k ∧ (K 2).card = N.card ∧
      (∀ q ∈ K 1, q ∈ R ∪ N ∧ μ 1 q ∈ R ∪ N) ∧ (∀ q ∈ K 2, q ∈ R ∪ N ∧ μ 2 q ∈ R ∪ N) ∧
      P (endsAt (μ 0) (insert q₀ (K 0))) := by
  obtain ⟨z₀, hz, all⟩ : ∃ z ∈ R ∪ N, Odd (Fintype.card Q) → ∀ (idx : Q → ℕ) (up : Q → Bool),
      Dir (μ 0) (R ∪ N) z idx up → ∃ κ : Q → Bool,
        (∀ r, ∀ q ∈ colSet μ R N o up r, κ q ≠ κ (μ r q)) ∧ κ ((μ 0).symm z) = κ z := by
    by_cases odd : Odd (Fintype.card Q)
    · obtain ⟨z, hz, h⟩ := T.exists_same_ends round odd hk move
      exact ⟨z, hz, fun _ idx up D => (h idx up D).2⟩
    · exact ⟨o, Finset.mem_union_left _ T.mem_o, fun h => absurd h odd⟩
  obtain ⟨idx, num⟩ := round.exists_numbered z₀
  obtain ⟨Y, Z, M, sY, ok⟩ := marks z₀ hz idx num
  obtain ⟨up, D, F⟩ := M.exists_dir num hz sY
  obtain ⟨tree, sum⟩ := T.isTree D hk move
  obtain ⟨-, c1, c2⟩ := T.card_colSet D hk
  have n0 : (μ 0).symm z₀ ∉ colSet μ R N o up 0 := fun h => by
    have last : ∀ q, μ 0 q = z₀ → ¬ idx q + 1 < Fintype.card Q := fun q e h => by
      have := num.succ q h
      rw [e, num.zero] at this; omega
    rcases mem_arcCols.1 h with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact last _ (by simp) (D.next _ h1 h2).1
    · exact h1 (by simpa using hz)
  refine ⟨colSet μ R N o up, (μ 0).symm z₀, n0, tree, sum, fun odd => ?_, rfl, rfl, c1, c2,
    fun q hq => ?_, fun q hq => ?_, ok _ F⟩
  · obtain ⟨κ, prop, same⟩ := all odd idx up D
    exact ⟨κ, prop, by rw [Equiv.apply_symm_apply]; exact same⟩
  · have h := Stem.mem_one.1 hq
    have h' := T.symm_mem h.2 h.1
    rw [Equiv.symm_apply_apply] at h'
    exact ⟨Finset.mem_union_left _ h', Finset.mem_union_left _ h.2⟩
  · have h := Stem.mem_two.1 hq
    have h' := T.cl _ h
    rw [Equiv.symm_apply_apply] at h'
    exact ⟨h', Finset.mem_union_right _ h⟩
/-- **The columns**: a tree `K`, and one more column `q₀` of the bundle 0, between two classes of
the same colour if the number of classes is odd. The bundles 1 and 2 get `g₁ - 1` and `g₂ - 1`
columns, with room for squares with `g₁` and `g₂` labels, and `j` places for each label. All of
them are between classes of a small set `S`. -/
theorem exists_columns {μ : Fin 3 → Equiv.Perm Q} (round : ∀ r, Round (μ r))
    (move : ∀ r q, μ r q ≠ q) {m g₁ g₂ : ℕ} (h8 : 8 ≤ m) (p1 : 0 < g₁) (p2 : 0 < g₂)
    (hm : 2 * g₁ + 5 ≤ Fintype.card Q) (hm' : g₁ + g₂ ≤ Fintype.card Q + 1)
    (le : g₂ ≤ g₁) (d1 : g₁ < 8 → 2 * g₁ ≤ m)
    (d2 : g₂ < 8 → 2 * g₂ = m ∨ 3 * g₂ = m ∨ 4 * g₂ ≤ m) :
    ∃ (K : Fin 3 → Finset Q) (q₀ : Q) (S : Finset Q), q₀ ∉ K 0 ∧
      (⨆ r, cols (μ r) (K r)).IsTree ∧ ∑ r, (K r).card + 1 = Fintype.card Q ∧
      (Odd (Fintype.card Q) → ∃ κ : Q → Bool,
        (∀ r, ∀ q ∈ K r, κ q ≠ κ (μ r q)) ∧ κ q₀ = κ (μ 0 q₀)) ∧
      (K 1).card + 1 = g₁ ∧ (K 2).card + 1 = g₂ ∧
      (S.card + 1 = g₁ + g₂ ∧ (∀ q ∈ K 1, q ∈ S ∧ μ 1 q ∈ S) ∧ ∀ q ∈ K 2, q ∈ S ∧ μ 2 q ∈ S) ∧
      (∃ j, 0 < j ∧ (j = 1 ∨ g₁ < 8 ∧ j * g₁ ≤ m) ∧ LabelRoom g₁ (K 1) fun q =>
        (endsAt (μ 0) (insert q₀ (K 0)) q + endsAt (μ 0) (insert q₀ (K 0)) (μ 1 q)) / j) ∧
      ∃ j, 0 < j ∧ (j = 1 ∨ g₂ < 8 ∧ j * g₂ ≤ m) ∧ LabelRoom g₂ (K 2) fun q =>
        (endsAt (μ 0) (insert q₀ (K 0)) q + endsAt (μ 1) (K 1) q +
          (endsAt (μ 0) (insert q₀ (K 0)) (μ 2 q) + endsAt (μ 1) (K 1) (μ 2 q))) / j := by
  have ne : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨o⟩ := ne
  obtain ⟨idx', num'⟩ := (round 1).exists_numbered o
  have hk : g₁ ≤ Fintype.card Q := by omega
  let R : Finset Q := Finset.univ.filter fun q => idx' q < g₁
  have mR : ∀ q, q ∈ R ↔ idx' q < g₁ := fun q => by simp [R]
  have cR : R.card = g₁ := num'.card_lt hk
  have oR : o ∈ R := (mR o).2 (by rw [num'.zero]; exact p1)
  -- pairs of neighbours, and then the classes `N`
  obtain ⟨n, n1, n2, n3⟩ : ∃ n, 2 * n + 1 ≤ g₂ ∧ 2 * g₁ + 2 * n ≤ Fintype.card Q + 1 ∧
      ((8 ≤ g₁ ∧ 8 ≤ g₂ ∧ n = 3) ∨
        g₂ < 8 ∧ ((2 * g₂ = m ∧ n = 1) ∨ 3 * g₂ = m ∨ 4 * g₂ ≤ m)) := by
    by_cases h' : 8 ≤ g₂
    · exact ⟨3, by omega, by omega, by omega⟩
    rcases d2 (by omega) with h | h | h
    · exact ⟨1, by omega, by omega, by omega⟩
    · exact ⟨0, by omega, by omega, by omega⟩
    · exact ⟨0, by omega, by omega, by omega⟩
  obtain ⟨X, cX, dX, dR, clX, -⟩ := (round 2).exists_pairs ⟨o, oR⟩ (n := n) (by omega)
  obtain ⟨N, sX, cN, dis, cl⟩ := (round 2).exists_grow ⟨o, oR⟩ dR clX (k := g₂ - 1) (by
    rw [Finset.card_union_of_disjoint dX, Finset.card_image_of_injective _ (μ 2).injective]
    omega) (by omega)
  have T : Stem μ R N o idx' g₁ := ⟨round 2, num', p1, mR, dis, cl⟩
  -- the marks
  have marks : ∀ z₀ ∈ R ∪ N, ∀ idx, Numbered (μ 0) z₀ idx → ∃ Y Z, Marks idx Y Z ∧ Y ⊆ R ∪ N ∧
      ∀ a, Few a (R ∪ N) Y Z → (∃ j, 0 < j ∧ (j = 1 ∨ g₁ < 8 ∧ j * g₁ ≤ m) ∧
        LabelRoom g₁ ((R.erase o).image (μ 1).symm) fun q => (a q + a (μ 1 q)) / j) ∧
      ∃ j, 0 < j ∧ (j = 1 ∨ g₂ < 8 ∧ j * g₂ ≤ m) ∧
        LabelRoom g₂ (N.image (μ 2).symm) fun q => T.load a q / j := by
    intro z₀ hz idx num
    have hN : N.card + 1 = g₂ := by omega
    have X1 : ∀ {q}, q ∈ X → q ∈ N := fun h => sX (Finset.mem_union_left _ h)
    have X2 : ∀ {q}, q ∈ X → μ 2 q ∈ N := fun h =>
      sX (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
    rcases n3 with ⟨h8', h8'', rfl⟩ | ⟨h8'', n3⟩
    · obtain ⟨Y, Z, x, hx, h⟩ := exists_five (g := μ 2) num' hk h8' mR dis num.inj hz num.zero cX dX
        sX
      rcases h with h | h <;> obtain ⟨z, hz, z0, z1, w, hw, wY⟩ := h.inner
      · exact ⟨Y, Z, h.marks, h.sub, fun a F =>
          ⟨⟨1, by omega, Or.inl rfl, T.room_one F h8' hk h.card hz z0 z1 hw wY⟩, 1, by omega,
            Or.inl rfl, T.room_two F h.card h.few h8'' hN cX dX sX hx
              (Or.inl ⟨h.mem, h.other⟩)⟩⟩
      · exact ⟨Y, Z, h.marks, h.sub, fun a F =>
          ⟨⟨1, by omega, Or.inl rfl, T.room_one F h8' hk h.card hz z0 z1 hw wY⟩, 1, by omega,
            Or.inl rfl, T.room_two F h.card h.few h8'' hN cX dX sX hx
              (Or.inr ⟨h.mem, h.other⟩)⟩⟩
    have half : 2 * g₂ = m ∧ (∃ x ∈ N, μ 2 x ∈ N ∧ x ≠ μ 2 x) ∨ 3 * g₂ = m ∨ 4 * g₂ ≤ m := by
      refine n3.imp_left fun ⟨h1, h2⟩ => ⟨h1, ?_⟩
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < X.card)
      exact ⟨x, X1 hx, X2 hx, (move 2 x).symm⟩
    have weak : ∀ {P : ℕ → Prop}, (∃ j, 0 < j ∧ j * g₂ ≤ m ∧ P j) →
        ∃ j, 0 < j ∧ (j = 1 ∨ g₂ < 8 ∧ j * g₂ ≤ m) ∧ P j :=
      fun ⟨j, h1, h2, h3⟩ => ⟨j, h1, Or.inr ⟨h8'', h2⟩, h3⟩
    rcases Nat.lt_or_ge g₁ 8 with h1 | h8'
    rotate_left
    · -- one class of `Z`, inside the path
      obtain ⟨z, hz1, z0, z1⟩ := exists_inner (C := cand idx (R.erase z₀) 0 2) num'.inj
        (fun q hq => (mR q).1 (Finset.mem_of_mem_erase (Finset.filter_subset _ _ hq))) (by
          have := card_cand num.inj (R.erase z₀) 0 2
          have := Finset.pred_card_le_card_erase (s := R) (a := z₀)
          omega)
      obtain ⟨h1, -, h3⟩ := Finset.mem_filter.1 hz1
      have u1 := num'.pred (q := z) (by rintro rfl; rw [num'.zero] at z0; omega)
      have u2 := num'.succ z (by omega)
      obtain ⟨w, hw, wz⟩ : ∃ w, (w = (μ 1).symm z ∨ w = μ 1 z) ∧ w ≠ z₀ := by
        by_cases h : μ 1 z = z₀
        · exact ⟨_, Or.inl rfl, fun e => by rw [e, ← h] at u1; omega⟩
        · exact ⟨_, Or.inr rfl, h⟩
      obtain ⟨y, hy, yw⟩ := Finset.exists_mem_ne
        (s := (R.erase z₀).filter fun y => idx z < idx y) (by omega) w
      obtain ⟨y1, y2⟩ := Finset.mem_filter.1 hy
      have yR := Finset.mem_of_mem_erase y1
      have z2 : idx z₀ < idx z := by
        have : idx z ≠ idx z₀ := fun e => Finset.ne_of_mem_erase h1 (num.inj e)
        rw [num.zero] at this ⊢; omega
      have few : (({z₀, y} : Finset Q) ∩ N).card ≤ 1 := by
        refine (Finset.card_le_card (t := {z₀}) fun q hq => ?_).trans (by simp)
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        obtain ⟨rfl | rfl, h⟩ := hq
        exacts [rfl, absurd h (Finset.disjoint_left.1 dis yR)]
      refine ⟨{z₀, y}, {z}, Marks.three z2 y2, fun q hq => ?_, fun a F =>
        ⟨⟨1, by omega, Or.inl rfl, T.room_one F h8' hk (Finset.card_le_two.trans (by omega))
          (z := z) (by simp) z0 z1 hw (by simp [wz, yw.symm])⟩,
          weak (T.room_two_half F few h8 hN half)⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      exacts [hz, Finset.mem_union_left _ yR]
    · refine ⟨{z₀}, ∅, Marks.one z₀, Finset.singleton_subset_iff.2 hz, fun a F =>
        ⟨⟨2, by omega, Or.inr ⟨h1, d1 h1⟩, T.room_one_half F hk (by simp) (move 1)⟩,
          weak (T.room_two_half F ((Finset.card_le_card Finset.inter_subset_left).trans (by simp))
            h8 hN half)⟩⟩
  obtain ⟨K, q₀, n0, tree, sum, ring, e1, e2, c1, c2, S1, S2, r1, r2⟩ :=
    T.exists_columns (round 0) move hk marks
  rw [← e1] at r1
  rw [← e2] at r2
  refine ⟨K, q₀, R ∪ N, n0, tree, sum, ring, c1, by omega,
    ⟨by rw [Finset.card_union_of_disjoint dis]; omega, S1, S2⟩, r1, ?_⟩
  rw [e1]
  exact r2

end LiftedTours
