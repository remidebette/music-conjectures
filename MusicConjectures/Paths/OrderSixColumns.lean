module

public import MusicConjectures.Paths.ColumnRooms
public import MusicConjectures.Paths.TowerBundles

/-!
# Room for the squares of three bundles modulo a step of order 6

`ColumnRooms.lean` chooses a tree on the classes for a step of order 8 or more. For a step of order
6 there are fewer heights, and the marks are chosen in another way: the classes reached from the
path are in a row along the bundle 2, and the marks are five among six given classes.

* `Six.exists_marks`: for each order of these six classes around the bundle 0, one of them can be
  left out so that the five others, in turn in `Y` and `Z`, leave room. A finite check.
* `Round.exists_free`: a place of a small set with the next five outside.
* **`exists_columns_six`**: the columns, for more than 30 classes.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph

/-! ### The finite check

The classes are numbered: 0 to 5 are the path `r₀, …, r₅`, and 6 to 10 are the classes `n₁, …, n₅`
in a row after `u = r_k`. -/

namespace Six

/-- The most squares of the bundle 0 in a class, from the marks. -/
def val (y z : List ℕ) (i : ℕ) : ℕ := if i ∈ z then 0 else if i ∈ y then 2 else 1

/-- Room for five squares with six labels. -/
def Room (a b c d e : ℕ) : Prop := ∀ x ∈ [a, b, c, d, e], ((if x ≤ a then 1 else 0) +
  (if x ≤ b then 1 else 0) + (if x ≤ c then 1 else 0) + (if x ≤ d then 1 else 0) +
  if x ≤ e then 1 else 0) + x ≤ 6

instance (a b c d e : ℕ) : Decidable (Room a b c d e) := by unfold Room; infer_instance

/-- Room for the bundle 1. -/
def One (v : ℕ → ℕ) : Prop := Room (v 0 + v 1) (v 1 + v 2) (v 2 + v 3) (v 3 + v 4) (v 4 + v 5)

/-- Room for the bundle 2. -/
def Two (k : ℕ) (v : ℕ → ℕ) : Prop :=
  Room (v k + 2 + v 6) (v 6 + v 7) (v 7 + v 8) (v 8 + v 9) (v 9 + v 10)

instance (v : ℕ → ℕ) : Decidable (One v) := by unfold One; infer_instance

instance (k : ℕ) (v : ℕ → ℕ) : Decidable (Two k v) := by unfold Two; infer_instance

/-- Five classes in turn in `Y` and in `Z` leave room for both bundles. -/
def Good (k : ℕ) : List ℕ → Prop
  | [a, b, c, d, e] => One (val [a, c, e] [b, d]) ∧ Two k (val [a, c, e] [b, d])
  | _ => False

instance (k : ℕ) : ∀ l, Decidable (Good k l)
  | [_, _, _, _, _] => by unfold Good; infer_instance
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    isFalse fun h => h

/-- Three classes of the path in turn in `Y` and in `Z` leave room for the bundle 1. -/
def Good' : List ℕ → Prop
  | [a, b, c] => One (val [a, c] [b])
  | _ => False

instance : ∀ l, Decidable (Good' l)
  | [_, _, _] => by unfold Good'; infer_instance
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => isFalse fun h => h

/-- **The finite check**: 6 classes `u` and 720 orders. -/
theorem exists_marks : ∀ k < 6, ∀ l ∈ List.permutations' [0, 2, 5, 7, 8, 9],
    ∃ i < 6, Good k (l.eraseIdx i) := by
  decide +kernel

theorem exists_marks' : ∀ l ∈ List.permutations' [0, 2, 5], Good' l := by
  decide +kernel

end Six

/-- Room for five squares, from the loads. -/
theorem Six.Room.labelRoom {Q : Type*} [DecidableEq Q] {E : Finset Q} {w : Q → ℕ} {c : ℕ → Q}
    (inj : ∀ i < 5, ∀ j < 5, c i = c j → i = j) (hE : E = (Finset.range 5).image c) {l : ℕ → ℕ}
    (le : ∀ i < 5, w (c i) ≤ l i) (h : Six.Room (l 0) (l 1) (l 2) (l 3) (l 4)) :
    LabelRoom 6 E w := by
  have key : ∀ i < 5, ((Finset.range 5).filter fun j => l i ≤ l j).card + l i ≤ 6 := by
    intro i hi
    rw [Finset.card_filter]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    refine h (l i) ?_
    interval_cases i <;> simp
  classical
  let b : Q → ℕ := fun q => if h : ∃ i < 5, c i = q then l h.choose else 0
  have hb : ∀ i < 5, b (c i) = l i := fun i hi => by
    have hh : ∃ j < 5, c j = c i := ⟨i, hi, rfl⟩
    simp only [b, dite_eq_left hh]
    rw [inj _ hh.choose_spec.1 i hi hh.choose_spec.2]
  refine LabelRoom.mono (b' := b) (fun q hq => ?_) fun q hq => ?_
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (hE ▸ hq)
    rw [Finset.mem_range] at hi
    rw [hb i hi]
    refine le_trans (Nat.add_le_add_right ?_ _) (key i hi)
    rw [hE, Finset.filter_image]
    refine Finset.card_image_le.trans (Finset.card_le_card fun j hj => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
    rw [hb j (Finset.mem_range.1 h1)] at h2
    exact Finset.mem_filter.2 ⟨h1, h2⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (hE ▸ hq)
    rw [Finset.mem_range] at hi
    rw [hb i hi]; exact le i hi

/-- Some numbers in the order of their classes. -/
theorem exists_sorted {Q : Type*} {idx : Q → ℕ} {cl : ℕ → Q} {l : List ℕ} (nd : l.Nodup)
    (inj : ∀ i ∈ l, ∀ j ∈ l, idx (cl i) = idx (cl j) → i = j) :
    ∃ l' ∈ List.permutations' l, l'.Pairwise fun i j => idx (cl i) < idx (cl j) := by
  let r : ℕ → ℕ → Prop := fun i j => idx (cl i) ≤ idx (cl j)
  have : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  have : IsTrans ℕ r := ⟨fun _ _ _ h h' => le_trans h h'⟩
  have p := List.perm_insertionSort r l
  refine ⟨_, List.mem_permutations'.2 p, ?_⟩
  refine ((List.pairwise_insertionSort r l).and (p.nodup_iff.2 nd)).imp_of_mem ?_
  intro i j hi hj h
  have : idx (cl i) ≠ idx (cl j) := fun e => h.2 (inj i (p.mem_iff.1 hi) j (p.mem_iff.1 hj) e)
  exact lt_of_le_of_ne h.1 this

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- **A place of a small set with the next five outside.** -/
theorem Round.exists_free {f : Equiv.Perm Q} (h : Round f) {R : Finset Q} (hR : R.Nonempty)
    (hn : 5 * R.card < Fintype.card Q) : ∃ u ∈ R, ∀ j, 0 < j → j ≤ 5 → f^[j] u ∉ R := by
  by_contra hh
  push Not at hh
  let W := (Finset.range 5 ×ˢ R).image fun x => f^[x.1] x.2
  have mem : ∀ {q}, q ∈ W ↔ ∃ j < 5, ∃ u ∈ R, f^[j] u = q := fun {q} => by
    simp only [W, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    exact ⟨fun ⟨j, u, h1, h2⟩ => ⟨j, h1.1, u, h1.2, h2⟩,
      fun ⟨j, h1, u, h2, h3⟩ => ⟨j, u, ⟨h1, h2⟩, h3⟩⟩
  have cW : ∀ q ∈ W, f q ∈ W := by
    intro q hq
    obtain ⟨j, hj, u, hu, rfl⟩ := mem.1 hq
    rw [← Function.iterate_succ_apply' f j u]
    by_cases h5 : j + 1 < 5
    · exact mem.2 ⟨_, h5, u, hu, rfl⟩
    obtain ⟨i, i0, i5, hi⟩ := hh u hu
    refine mem.2 ⟨j + 1 - i, by omega, _, hi, ?_⟩
    rw [← Function.iterate_add_apply]; congr 1; omega
  obtain ⟨a, ha⟩ := hR
  have it : ∀ i : ℕ, f^[i] a ∈ W := by
    intro i
    induction i with
    | zero => exact mem.2 ⟨0, by omega, a, ha, rfl⟩
    | succ i ih => rw [Function.iterate_succ_apply']; exact cW _ ih
  have : W = Finset.univ := Finset.eq_univ_iff_forall.2 fun b => by
    obtain ⟨i, rfl⟩ := h a b; exact it i
  have h1 : W.card ≤ (Finset.range 5 ×ˢ R).card := Finset.card_image_le
  rw [this, Finset.card_univ, Finset.card_product, Finset.card_range] at h1
  omega

/-- **The columns, for a step of order 6**, as in `exists_columns`. -/
theorem exists_columns_six {μ : Fin 3 → Equiv.Perm Q} (round : ∀ r, Round (μ r))
    (move : ∀ r q, μ r q ≠ q) {g₁ g₂ : ℕ} (h1 : g₁ = 6 ∨ 0 < g₁ ∧ g₁ ≤ 3)
    (h2 : g₂ = 6 ∨ 0 < g₂ ∧ g₂ ≤ 3) (le : g₂ ≤ g₁) (hn : 30 < Fintype.card Q) :
    ∃ (K : Fin 3 → Finset Q) (q₀ : Q) (S : Finset Q), q₀ ∉ K 0 ∧
      (⨆ r, cols (μ r) (K r)).IsTree ∧ ∑ r, (K r).card + 1 = Fintype.card Q ∧
      (Odd (Fintype.card Q) → ∃ κ : Q → Bool,
        (∀ r, ∀ q ∈ K r, κ q ≠ κ (μ r q)) ∧ κ q₀ = κ (μ 0 q₀)) ∧
      (K 1).card + 1 = g₁ ∧ (K 2).card + 1 = g₂ ∧
      (S.card + 1 = g₁ + g₂ ∧ (∀ q ∈ K 1, q ∈ S ∧ μ 1 q ∈ S) ∧ ∀ q ∈ K 2, q ∈ S ∧ μ 2 q ∈ S) ∧
      (∃ j, 0 < j ∧ (j = 1 ∨ g₁ < 8 ∧ j * g₁ ≤ 6) ∧ LabelRoom g₁ (K 1) fun q =>
        (endsAt (μ 0) (insert q₀ (K 0)) q + endsAt (μ 0) (insert q₀ (K 0)) (μ 1 q)) / j) ∧
      ∃ j, 0 < j ∧ (j = 1 ∨ g₂ < 8 ∧ j * g₂ ≤ 6) ∧ LabelRoom g₂ (K 2) fun q =>
        (endsAt (μ 0) (insert q₀ (K 0)) q + endsAt (μ 1) (K 1) q +
          (endsAt (μ 0) (insert q₀ (K 0)) (μ 2 q) + endsAt (μ 1) (K 1) (μ 2 q))) / j := by
  obtain ⟨o⟩ : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨idx', num'⟩ := (round 1).exists_numbered o
  have hk : g₁ ≤ Fintype.card Q := by omega
  let R : Finset Q := Finset.univ.filter fun q => idx' q < g₁
  have mR : ∀ q, q ∈ R ↔ idx' q < g₁ := fun q => by simp [R]
  have cR : R.card = g₁ := num'.card_lt hk
  have oR : o ∈ R := (mR o).2 (by rw [num'.zero]; omega)
  -- the classes in a row after `u`
  obtain ⟨u, uR, free⟩ := (round 2).exists_free ⟨o, oR⟩ (by omega)
  let n : ℕ → Q := fun j => (μ 2)^[j] u
  have ns : ∀ j, μ 2 (n j) = n (j + 1) := fun j => (Function.iterate_succ_apply' (μ 2) j u).symm
  have nlt : ∀ {i j}, i < j → j ≤ 5 → n i ≠ n j := fun {i j} h h5 e => by
    refine free (j - i) (by omega) (by omega) ?_
    have : (μ 2)^[i] ((μ 2)^[j - i] u) = (μ 2)^[i] u := by
      rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact e.symm
    rw [(μ 2).injective.iterate i this]; exact uR
  have ninj : ∀ {i j}, i ≤ 5 → j ≤ 5 → n i = n j → i = j := fun {i j} hi hj e => by
    rcases lt_trichotomy i j with h | h | h
    exacts [absurd e (nlt h hj), h, absurd e.symm (nlt h hi)]
  let N : Finset Q := (Finset.range (g₂ - 1)).image fun j => n (j + 1)
  have mN : ∀ q, q ∈ N ↔ ∃ j, 0 < j ∧ j < g₂ ∧ n j = q := fun q => by
    simp only [N, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨j, h, e⟩ => ⟨j + 1, by omega, by omega, e⟩,
      fun ⟨j, h, h', e⟩ => ⟨j - 1, by omega, by rw [← e]; congr 1; omega⟩⟩
  have cN : N.card = g₂ - 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj e
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have := ninj (by omega) (by omega) e; omega
  have dis : Disjoint R N := Finset.disjoint_right.2 fun q hq => by
    obtain ⟨j, j0, j1, rfl⟩ := (mN q).1 hq
    exact free j j0 (by omega)
  have T : Stem μ R N o idx' g₁ := ⟨round 2, num', by omega, mR, dis, fun q hq => by
    obtain ⟨j, j0, j1, rfl⟩ := (mN q).1 hq
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [← ns, Equiv.symm_apply_apply]
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact Finset.mem_union_left _ uR
    · exact Finset.mem_union_right _ ((mN _).2 ⟨i, h, by omega, rfl⟩)⟩
  have E2 : N.image (μ 2).symm = (Finset.range (g₂ - 1)).image n := by
    ext q
    rw [Stem.mem_two, mN]
    simp only [Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨j, j0, j1, e⟩ => ⟨j - 1, by omega, (μ 2).injective ?_⟩, fun ⟨j, h, e⟩ =>
      ⟨j + 1, by omega, by omega, by rw [← e, ns]⟩⟩
    rw [ns, ← e]; congr 1; omega
  have load0 : 2 ≤ g₂ → ∀ a, T.load a (n 0) ≤ a u + 2 + a (n 1) := fun h a => by
    have e : endsAt (μ 1) ((R.erase o).image (μ 1).symm) u ≤ 2 := by
      unfold endsAt; split_ifs <;> omega
    have e' := T.ends_one ((mN (n 1)).2 ⟨1, by omega, by omega, rfl⟩)
    unfold Stem.load
    rw [ns, e']
    change a u + endsAt (μ 1) ((R.erase o).image (μ 1).symm) u + (a (n 1) + 0) ≤ _
    omega
  have load1 : ∀ j, 0 < j → j + 1 < g₂ → ∀ a, T.load a (n j) = a (n j) + a (n (j + 1)) :=
    fun j j0 h a => by
      have e := T.ends_one ((mN (n j)).2 ⟨j, by omega, by omega, rfl⟩)
      have e' := T.ends_one ((mN (n (j + 1))).2 ⟨j + 1, by omega, by omega, rfl⟩)
      unfold Stem.load
      rw [ns, e, e']; omega
  -- few tours in the bundle 2
  have short : g₂ ≤ 3 → ∀ a : Q → ℕ, a u + a (n 1) ≤ 3 → (g₂ = 3 → a (n 1) + a (n 2) ≤ 3) →
      ∃ j, 0 < j ∧ (j = 1 ∨ g₂ < 8 ∧ j * g₂ ≤ 6) ∧
        LabelRoom g₂ (N.image (μ 2).symm) fun q => T.load a q / j := by
    intro h3 a a1 a2
    rw [E2]
    rcases (by omega : g₂ = 1 ∨ g₂ = 2 ∨ g₂ = 3) with h | h | h
    · refine ⟨1, one_pos, Or.inl rfl, fun q hq => ?_⟩
      rw [h] at hq; simp at hq
    · have l0 := load0 (by omega) a
      refine ⟨3, by omega, Or.inr (by omega), fun q hq => ?_⟩
      have : q = n 0 := by rw [h] at hq; simpa using hq
      have c : ((Finset.range (g₂ - 1)).image n).card ≤ 1 := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_range]; omega
      have := (Finset.card_filter_le ((Finset.range (g₂ - 1)).image n)
        fun q' => T.load a q / 3 ≤ T.load a q' / 3).trans c
      subst q
      simp only at this ⊢
      omega
    · have l0 := load0 (by omega) a
      have l1 : T.load a (n 1) = a (n 1) + a (n 2) := load1 1 one_pos (by omega) a
      have a2 := a2 h
      have c : ((Finset.range (g₂ - 1)).image n).card = 2 := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        · omega
        intro i hi j hj e
        rw [Finset.mem_coe, Finset.mem_range] at hi hj
        exact ninj (by omega) (by omega) e
      have l1 : T.load a (n 1) / 2 ≤ 1 := by rw [l1]; omega
      refine ⟨2, by omega, Or.inr (by omega), room_of_lt (by omega) fun q hq => ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
      rw [Finset.mem_range] at hi
      by_cases big : T.load a (n i) / 2 ≤ 1
      · omega
      have i0 : i = 0 := by
        by_contra i0
        rw [show i = 1 by omega] at big; exact big l1
      subst i0
      have : 0 < (((Finset.range (g₂ - 1)).image n).filter fun q' =>
          T.load a q' / 2 < T.load a (n 0) / 2).card := Finset.card_pos.2 ⟨n 1,
        Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)), by omega⟩⟩
      omega
  -- the marks
  have marks : ∀ z₀ ∈ R ∪ N, ∀ idx, Numbered (μ 0) z₀ idx → ∃ Y Z, Marks idx Y Z ∧ Y ⊆ R ∪ N ∧
      ∀ a, Few a (R ∪ N) Y Z → (∃ j, 0 < j ∧ (j = 1 ∨ g₁ < 8 ∧ j * g₁ ≤ 6) ∧
        LabelRoom g₁ ((R.erase o).image (μ 1).symm) fun q => (a q + a (μ 1 q)) / j) ∧
      ∃ j, 0 < j ∧ (j = 1 ∨ g₂ < 8 ∧ j * g₂ ≤ 6) ∧
        LabelRoom g₂ (N.image (μ 2).symm) fun q => T.load a q / j := by
    intro z₀ hz idx num
    rcases h1 with h1 | ⟨-, h1⟩
    rotate_left
    · -- few tours in both bundles
      refine ⟨{z₀}, ∅, Marks.one z₀, Finset.singleton_subset_iff.2 hz, fun a F =>
        ⟨⟨2, by omega, Or.inr (by omega), T.room_one_half F hk (by simp) (move 1)⟩, ?_⟩⟩
      have two : ∀ i j, i < j → j ≤ 5 → n i ∈ R ∪ N → n j ∈ R ∪ N → a (n i) + a (n j) ≤ 3 := by
        intro i j h h5 hi hj
        have fi := F _ hi
        have fj := F _ hj
        by_cases e : n i = z₀
        · have := fj.2.1 (by rw [Finset.mem_singleton]; exact fun e' => nlt h h5 (e.trans e'.symm))
          omega
        · have := fi.2.1 (by rwa [Finset.mem_singleton])
          omega
      have u' : n 0 ∈ R ∪ N := Finset.mem_union_left _ uR
      have inN : ∀ j, 0 < j → j < g₂ → n j ∈ R ∪ N := fun j j0 h =>
        Finset.mem_union_right _ ((mN _).2 ⟨j, j0, h, rfl⟩)
      rcases (by omega : g₂ = 1 ∨ 1 < g₂) with h | h
      · refine ⟨1, one_pos, Or.inl rfl, fun q hq => ?_⟩
        rw [E2, h] at hq; simp at hq
      · exact short (by omega) a (two 0 1 (by omega) (by omega) u' (inN 1 (by omega) h))
          fun h3 => two 1 2 (by omega) (by omega) (inN 1 (by omega) h) (inN 2 (by omega) (by omega))
    -- the path
    let r : ℕ → Q := fun j => (μ 1)^[j] o
    have rs : ∀ j, μ 1 (r j) = r (j + 1) := fun j => (Function.iterate_succ_apply' (μ 1) j o).symm
    have ri : ∀ j, j < 6 → idx' (r j) = j := by
      intro j
      induction j with
      | zero => exact fun _ => num'.zero
      | succ j ih =>
        intro h
        have := ih (by omega)
        rw [← rs, num'.succ _ (by omega), this]
    have rinj : ∀ i < 6, ∀ j < 6, r i = r j → i = j := fun i hi j hj e => by
      rw [← ri i hi, e, ri j hj]
    have rR : ∀ i < 6, r i ∈ R := fun i hi => (mR _).2 (by rw [ri i hi]; omega)
    have E1 : (R.erase o).image (μ 1).symm = (Finset.range 5).image r := by
      ext q
      rw [Stem.mem_one]
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨q0, qR⟩
        have q1 := (mR _).1 qR
        have q2 : idx' (μ 1 q) ≠ 0 := fun e => q0 (num'.inj (e.trans num'.zero.symm))
        refine ⟨idx' (μ 1 q) - 1, by omega, (μ 1).injective (num'.inj ?_)⟩
        rw [rs, ri _ (by omega)]; omega
      · rintro ⟨j, hj, rfl⟩
        rw [rs]
        refine ⟨fun e => ?_, rR _ (by omega)⟩
        have := ri (j + 1) (by omega)
        rw [e, num'.zero] at this; omega
    have room1 : ∀ {a : Q → ℕ} {v : ℕ → ℕ}, (∀ i < 6, a (r i) ≤ v i) → Six.One v →
        ∃ j, 0 < j ∧ (j = 1 ∨ g₁ < 8 ∧ j * g₁ ≤ 6) ∧
          LabelRoom g₁ ((R.erase o).image (μ 1).symm) fun q => (a q + a (μ 1 q)) / j := by
      intro a v hv h
      refine ⟨1, one_pos, Or.inl rfl, ?_⟩
      rw [E1, h1]
      refine Six.Room.labelRoom (c := r) (l := fun i => v i + v (i + 1))
        (fun i hi j hj => rinj i (by omega) j (by omega)) rfl (fun i hi => ?_) h
      rw [Nat.div_one, rs]
      exact add_le_add (hv i (by omega)) (hv _ (by omega))
    rcases h2 with h2 | ⟨h2, h2'⟩
    rotate_left
    · -- few tours in the bundle 2 only
      obtain ⟨l, hl, sorted⟩ := exists_sorted (idx := idx) (cl := r) (l := [0, 2, 5]) (by decide)
        fun i hi j hj e => rinj i (by simp at hi; omega) j (by simp at hj; omega) (num.inj e)
      have good := Six.exists_marks' l hl
      have lt : ∀ i ∈ l, i < 6 := fun i hi => by
        have := (List.mem_permutations'.1 hl).mem_iff.1 hi
        simp at this; omega
      match l, good with
      | [a, b, c], good =>
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq] at sorted
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lt
        have sY : ({r a, r c} : Finset Q) ⊆ R := by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          exacts [rR _ lt.1, rR _ lt.2.2]
        refine ⟨{r a, r c}, {r b}, Marks.three sorted.1.1 sorted.2.1,
          sY.trans Finset.subset_union_left, fun w F => ⟨room1 (fun i hi => ?_) good, ?_⟩⟩
        · have f := F _ (Finset.mem_union_left _ (rR i hi))
          unfold Six.val
          split_ifs with i1 i2
          · rw [f.2.2 (by simp at i1; simp [i1])]
          · exact f.1
          · refine f.2.1 fun h => i2 ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h
            · simp [rinj i hi a lt.1 h]
            · simp [rinj i hi c lt.2.2 h]
        · have inN : ∀ j, 0 < j → j < g₂ → w (n j) ≤ 1 := fun j j0 h =>
            (F _ (Finset.mem_union_right _ ((mN _).2 ⟨j, j0, h, rfl⟩))).2.1 fun h' =>
              free j j0 (by omega) (sY h')
          have := (F u (Finset.mem_union_left _ uR)).1
          rcases (by omega : g₂ = 1 ∨ 1 < g₂) with h | h
          · refine ⟨1, one_pos, Or.inl rfl, fun q hq => ?_⟩
            rw [E2, h] at hq; simp at hq
          · have := inN 1 one_pos h
            exact short h2' w (by omega) fun h3 => by have := inN 2 (by omega) (by omega); omega
    -- six tours in both bundles
    let cl : ℕ → Q := fun i => if i < 6 then r i else n (i - 5)
    have clR : ∀ i < 6, cl i = r i := fun i hi => ite_eq_left hi
    have clN : ∀ j, 0 < j → cl (j + 5) = n j := fun j hj => by
      simp only [cl]; rw [ite_eq_right (by omega)]; congr 1
    have cS : ∀ i < 11, cl i ∈ R ∪ N := fun i hi => by
      by_cases h : i < 6
      · rw [clR i h]; exact Finset.mem_union_left _ (rR i h)
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 5 := ⟨i - 5, by omega⟩
        rw [clN j (by omega)]
        exact Finset.mem_union_right _ ((mN _).2 ⟨j, by omega, by omega, rfl⟩)
    have cinj : ∀ i < 11, ∀ j < 11, cl i = cl j → i = j := by
      have mixed : ∀ i < 6, ∀ j, 0 < j → j ≤ 5 → r i ≠ n j := fun i hi j j0 j5 e =>
        free j j0 j5 (by have := rR i hi; rw [e] at this; exact this)
      intro i hi j hj e
      simp only [cl] at e
      split_ifs at e with a b b
      · exact rinj i a j b e
      · exact absurd e (mixed i a _ (by omega) (by omega))
      · exact absurd e.symm (mixed j b _ (by omega) (by omega))
      · have := ninj (by omega) (by omega) e; omega
    have uk : r (idx' u) = u := num'.inj (ri _ (by have := (mR u).1 uR; omega))
    have hu : idx' u < 6 := by have := (mR u).1 uR; omega
    obtain ⟨l, hl, sorted⟩ := exists_sorted (idx := idx) (cl := cl) (l := [0, 2, 5, 7, 8, 9])
      (by decide) fun i hi j hj e =>
        cinj i (by simp at hi; omega) j (by simp at hj; omega) (num.inj e)
    obtain ⟨i, -, good⟩ := Six.exists_marks _ hu l hl
    have sorted := sorted.sublist (List.eraseIdx_sublist l i)
    have lt : ∀ j ∈ l.eraseIdx i, j < 11 := fun j hj => by
      have := (List.mem_permutations'.1 hl).mem_iff.1 ((List.eraseIdx_sublist l i).mem hj)
      simp at this; omega
    generalize l.eraseIdx i = l' at good sorted lt
    match l', good with
    | [a, b, c, d, e], good =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at sorted
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lt
      obtain ⟨la, lb, lc, ld, le'⟩ := lt
      refine ⟨{cl a, cl c, cl e}, {cl b, cl d}, Marks.five sorted.1.1 sorted.2.1.1 sorted.2.2.1.1
        sorted.2.2.2.1, fun q hq => ?_, fun w F => ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        exacts [cS _ la, cS _ lc, cS _ le']
      have hv : ∀ i < 11, w (cl i) ≤ Six.val [a, c, e] [b, d] i := fun i hi => by
        have f := F _ (cS i hi)
        unfold Six.val
        split_ifs with i1 i2
        · rw [f.2.2 (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at i1
            rcases i1 with rfl | rfl <;> simp)]
        · exact f.1
        · refine f.2.1 fun h => i2 ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h
          · simp [cinj i hi a la h]
          · simp [cinj i hi c lc h]
          · simp [cinj i hi e le' h]
      refine ⟨room1 (fun i hi => clR i hi ▸ hv i (by omega)) good.1, 1, one_pos, Or.inl rfl, ?_⟩
      rw [E2, h2]
      refine Six.Room.labelRoom (c := n) (l := fun i => if i = 0 then
          Six.val [a, c, e] [b, d] (idx' u) + 2 + Six.val [a, c, e] [b, d] 6 else
            Six.val [a, c, e] [b, d] (i + 5) + Six.val [a, c, e] [b, d] (i + 6))
        (fun i hi j hj => ninj (by omega) (by omega)) rfl (fun i hi => ?_) good.2
      rw [Nat.div_one]
      split_ifs with i0
      · subst i0
        have v1 := hv (idx' u) (by omega)
        have v2 := hv 6 (by omega)
        rw [clR _ hu, uk] at v1
        rw [show cl 6 = n 1 from clN 1 one_pos] at v2
        have := load0 (by omega) w
        exact this.trans (by omega)
      · rw [load1 i (by omega) (by omega) w]
        have v1 := hv (i + 5) (by omega)
        have v2 := hv (i + 1 + 5) (by omega)
        rw [clN _ (by omega)] at v1 v2
        exact add_le_add v1 v2
  obtain ⟨K, q₀, n0, tree, sum, ring, e1, e2, c1, c2, S1, S2, r1, r2⟩ :=
    T.exists_columns (round 0) move hk marks
  rw [← e1] at r1
  rw [← e2] at r2
  refine ⟨K, q₀, R ∪ N, n0, tree, sum, ring, c1, by omega,
    ⟨by rw [Finset.card_union_of_disjoint dis]; omega, S1, S2⟩, r1, ?_⟩
  rw [e1]
  exact r2

end LiftedTours
