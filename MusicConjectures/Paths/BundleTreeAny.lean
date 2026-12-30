module

public import MusicConjectures.Paths.BundleEven

/-!
# A tree in three Hamilton cycles, for a step of any order

`BundleTree.lean` gives each class but one a parent, when the numbers of tours of the bundles are
the order `m` of the step or a third of it at most. Here they can also be `m / 2`, and the bundle 2
can get one square more (`e = 1`).

* `Skeleton.load_far`: in the bundle 2, three squares at most meet at a class whose parent is in the
  bundle 2 too.
* **`exists_tree_any`**: the parents, with all that `Frame.exists_heights_any` asks for.
-/

@[expose] public section

namespace LiftedTours

variable {A : Type*} [AddCommGroup A] {s : A}
  [Fintype (A ⧸ AddSubgroup.zmultiples s)] [DecidableEq (A ⧸ AddSubgroup.zmultiples s)]
  {μ : Fin 3 → Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)}

namespace Skeleton

variable {R N : Finset (A ⧸ AddSubgroup.zmultiples s)} {o z y : A ⧸ AddSubgroup.zmultiples s}
  {idx idx' : A ⧸ AddSubgroup.zmultiples s → ℕ} {k : ℕ} (S : Skeleton μ R N o z y idx idx' k)
include S

theorem load_five {q : A ⧸ AddSubgroup.zmultiples s} (hq : q ∈ N) :
    load μ (treeCol R N) (treeUp R N idx (idx y)) (treeSet R N o 0 ∪ treeSet R N o 1) q ≤ 5 := by
  have ne : q ≠ (μ 2).symm q := by
    rw [← S.par_two hq]
    exact S.par_ne fun e => Finset.disjoint_left.1 S.dis S.mem_o (e ▸ hq)
  have := S.two_ends (Finset.mem_union_right _ hq) (S.cl q hq) ne
  exact (S.load_two hq).trans (by omega)

/-- The parent of `q` is in the bundle 2 too: no square of the bundle 1 is near. -/
theorem load_far {q : A ⧸ AddSubgroup.zmultiples s} (hq : q ∈ N) (hq' : (μ 2).symm q ∈ N) :
    load μ (treeCol R N) (treeUp R N idx (idx y)) (treeSet R N o 0 ∪ treeSet R N o 1) q ≤ 3 := by
  have ne : q ≠ (μ 2).symm q := by
    rw [← S.par_two hq]
    exact S.par_ne fun e => Finset.disjoint_left.1 S.dis S.mem_o (e ▸ hq)
  have h1 := S.two_ends (Finset.mem_union_right _ hq) (Finset.mem_union_right _ hq') ne
  refine (load_union _ _ q).trans ?_
  rw [load, load, S.par_two hq, (S.meet_one q).2 hq, (S.meet_one _).2 hq']
  exact h1

end Skeleton

open Skeleton

/-- **The parents**, for a step of any order `m ≥ 8`. Three permutations of the classes, each going
all round, and at least `3 m - 2` classes. The bundle 2 gets one square less than it has tours
(`e = 0`), or as many (`e = 1`). -/
theorem exists_tree_any (round : ∀ r, Round (μ r)) {m e : ℕ} {g : Fin 3 → ℕ} (h8 : 8 ≤ m)
    (hn : 3 * m ≤ Fintype.card (A ⧸ AddSubgroup.zmultiples s) + 2) (pos : ∀ r, 0 < g r)
    (g1 : g 1 = m ∨ 2 * g 1 ≤ m)
    (g2 : e = 0 ∧ ((g 0 = m ∧ g 1 = m ∧ g 2 = m) ∨ 2 * g 2 = m ∨ 3 * g 2 ≤ m) ∨
      e = 1 ∧ (2 * g 2 = m ∨ 4 * g 2 = m ∨ 6 * g 2 ≤ m)) :
    ∃ (o : A ⧸ AddSubgroup.zmultiples s) (col : A ⧸ AddSubgroup.zmultiples s → Fin 3)
      (up : A ⧸ AddSubgroup.zmultiples s → Bool) (ρ : A ⧸ AddSubgroup.zmultiples s → ℕ)
      (E : Fin 3 → Finset (A ⧸ AddSubgroup.zmultiples s)),
      (∀ q, q ≠ o → ρ (par μ col up q) < ρ q) ∧ (∀ r q, q ∈ E r ↔ q ≠ o ∧ col q = r) ∧
      (E 1).card + 1 = g 1 ∧ (E 2).card + 1 = g 2 + e ∧
      (Loose m (g 1) (E 1) (load μ col up (E 0)) ∨
        5 ≤ g 1 ∧ ∃ Y z, Y ⊆ E 1 ∧ Y.card ≤ 2 ∧ z ∈ E 1 ∧ z ∉ Y ∧ load μ col up (E 0) z ≤ 1 ∧
          (∀ q ∈ Y, load μ col up (E 0) q ≤ 3) ∧ ∀ q ∈ E 1, q ∉ Y → load μ col up (E 0) q ≤ 2) ∧
      (Loose m (g 2) (E 2) (load μ col up (E 0 ∪ E 1)) ∨
        (g 0 = m ∧ g 2 = m ∧ e = 0 ∧ (∀ q ∈ E 2, load μ col up (E 0 ∪ E 1) q ≤ 4) ∧
          ∃ v w u, v ∈ E 2 ∧ w ∈ E 2 ∧ u ∈ E 2 ∧ v ≠ w ∧ v ≠ u ∧ w ≠ u ∧ u ≠ par μ col up w ∧
            load μ col up (E 0 ∪ E 1) v ≤ 3 ∧
            ∀ p, p = w ∨ p = par μ col up w ∨ p = u ∨ p = par μ col up u → p ∈ E 2 ∧
              (∀ q ∈ E 1, par μ col up q ≠ p) ∧
              ((E 0).filter fun q => par μ col up q = p).card ≤ 1) ∨
        (2 * g 2 = m ∧ e = 1 ∧ (∀ q ∈ E 2, load μ col up (E 0 ∪ E 1) q ≤ 5) ∧
          ∃ w u, w ∈ E 2 ∧ u ∈ E 2 ∧ w ≠ u ∧ load μ col up (E 0 ∪ E 1) u ≤ 3 ∧
            ∀ p, p = w ∨ p = par μ col up w → p ∈ E 2 ∧ (∀ q ∈ E 1, par μ col up q ≠ p) ∧
              ((E 0).filter fun q => par μ col up q = p).card ≤ 1)) := by
  by_cases all : e = 0 ∧ g 0 = m ∧ g 1 = m ∧ g 2 = m
  · -- as many tours as heights in all three bundles
    obtain ⟨rfl, a0, a1, a2⟩ := all
    obtain ⟨o, col, up, ρ, E, dec, hE, -, c1, c2, k1, k2⟩ := exists_tree round (g := g)
      (by omega) hn pos a0.le (by omega) (by omega) (fun r => Or.inl (by
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> assumption))
    refine ⟨o, col, up, ρ, E, dec, hE, c1, c2, Or.inr (k1.resolve_left (by omega)),
      Or.inr (Or.inl ?_)⟩
    obtain ⟨-, -, k3, k4⟩ := k2.resolve_left (by omega)
    exact ⟨a0, a2, rfl, k3, k4⟩
  replace g2 : e = 0 ∧ (2 * g 2 = m ∨ 3 * g 2 ≤ m) ∨
      e = 1 ∧ (2 * g 2 = m ∨ 4 * g 2 = m ∨ 6 * g 2 ≤ m) := by
    rcases g2 with ⟨a, b | b⟩ | b
    exacts [absurd ⟨a, b⟩ all, Or.inl ⟨a, b⟩, Or.inr b]
  have g2' : 2 * g 2 ≤ m := by omega
  clear all
  set n := Fintype.card (A ⧸ AddSubgroup.zmultiples s) with hn'
  obtain ⟨o⟩ : Nonempty (A ⧸ AddSubgroup.zmultiples s) := ⟨0⟩
  obtain ⟨idx', num'⟩ := (round 1).exists_numbered o
  let R := Finset.univ.filter fun q => idx' q < g 1
  have cR : R.card = g 1 := num'.card_lt (by omega)
  have mR : ∀ q, q ∈ R ↔ idx' q < g 1 := fun q => by simp [R]
  have oR : o ∈ R := (mR o).2 (by rw [num'.zero]; exact pos 1)
  have p2 := pos 2
  obtain ⟨idx, num⟩ := (round 0).exists_numbered o
  -- a class `y` that is right for the bundle 1, whatever the classes of the bundle 2
  obtain ⟨y, yR, hy⟩ : ∃ y ∈ R, ∀ N, Skeleton μ R N o o y idx idx' (g 1) →
      (treeSet R N o 1).card + 1 = g 1 →
      Loose m (g 1) (treeSet R N o 1)
        (load μ (treeCol R N) (treeUp R N idx (idx y)) (treeSet R N o 0)) ∨
      5 ≤ g 1 ∧ ∃ Y z, Y ⊆ treeSet R N o 1 ∧ Y.card ≤ 2 ∧ z ∈ treeSet R N o 1 ∧ z ∉ Y ∧
        load μ (treeCol R N) (treeUp R N idx (idx y)) (treeSet R N o 0) z ≤ 1 ∧
        (∀ q ∈ Y, load μ (treeCol R N) (treeUp R N idx (idx y)) (treeSet R N o 0) q ≤ 3) ∧
        ∀ q ∈ treeSet R N o 1, q ∉ Y →
          load μ (treeCol R N) (treeUp R N idx (idx y)) (treeSet R N o 0) q ≤ 2 := by
    by_cases h1 : 2 * g 1 ≤ m
    · refine ⟨o, oR, fun N S c1 => Or.inl ⟨2, 3, 3, by omega, h1, fun q hq => S.load_one hq,
        by omega, by omega, ?_⟩⟩
      rcases (treeSet R N o 1).eq_empty_or_nonempty with h | ⟨w, hw⟩
      exacts [Or.inl h, Or.inr ⟨w, hw, S.load_one hw⟩]
    have e1 : g 1 = m := g1.resolve_right h1
    have a1 := num'.succ o (by rw [num'.zero]; omega)
    rw [num'.zero] at a1
    have eR : μ 1 o ∈ R := (mR _).2 (by omega)
    have eo : μ 1 o ≠ o := fun e => by rw [e, num'.zero] at a1; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < ((R.erase o).erase (μ 1 o)).card by
      have := Finset.pred_card_le_card_erase (s := R.erase o) (a := μ 1 o)
      have := Finset.pred_card_le_card_erase (s := R) (a := o)
      omega)
    simp only [Finset.mem_erase] at hy
    exact ⟨y, hy.2.2, fun N S _ => Or.inr ⟨by omega,
      S.tight hy.2.1.symm eR eo (Or.inr ⟨rfl, by simp⟩) hy.1⟩⟩
  -- what does not depend on the choice of the classes of the bundle 2
  have make : ∀ N₀ : Finset (A ⧸ AddSubgroup.zmultiples s), Disjoint R N₀ →
      (∀ q ∈ N₀, (μ 2).symm q ∈ R ∪ N₀) → N₀.card + 1 ≤ g 2 + e →
      ∃ N, N₀ ⊆ N ∧ Skeleton μ R N o o y idx idx' (g 1) ∧ (treeSet R N o 1).card + 1 = g 1 ∧
        (treeSet R N o 2).card + 1 = g 2 + e ∧ ∃ ρ : A ⧸ AddSubgroup.zmultiples s → ℕ, ∀ q, q ≠ o →
          ρ (par μ (treeCol R N) (treeUp R N idx (idx y)) q) < ρ q := by
    intro N₀ d0 l0 c0
    obtain ⟨N, sN, cN, dis, cl⟩ := (round 2).exists_grow ⟨o, oR⟩ d0 l0 (k := g 2 + e - 1)
      (by omega) (by omega)
    have S : Skeleton μ R N o o y idx idx' (g 1) := ⟨round 2, num, num', pos 1, mR, dis, cl,
      Finset.mem_union_left _ oR, Finset.mem_union_left _ yR, by omega⟩
    refine ⟨N, sN, S, ?_, ?_, S.exists_rank⟩
    · have e1 : treeSet R N o 1 = R.erase o := by ext q; rw [mem_one, Finset.mem_erase, and_comm]
      rw [e1, Finset.card_erase_of_mem oR, cR]; have := pos 1; omega
    · have e2 : treeSet R N o 2 = N := by ext q; exact S.mem_two
      rw [e2, cN]; omega
  by_cases h2 : e = 0 ∧ 3 * g 2 ≤ m ∨ e = 1 ∧ 6 * g 2 ≤ m
  · -- few tours: any classes will do
    obtain ⟨N, -, S, c1, c2, ρ, hρ⟩ := make ∅ (Finset.disjoint_empty_right R) (by simp)
      (by rw [Finset.card_empty]; omega)
    have five : ∀ q ∈ treeSet R N o 2, load μ (treeCol R N) (treeUp R N idx (idx y))
        (treeSet R N o 0 ∪ treeSet R N o 1) q ≤ 5 := fun q hq => S.load_five (S.mem_two.1 hq)
    have ex : treeSet R N o 2 = ∅ ∨ ∃ w ∈ treeSet R N o 2, load μ (treeCol R N)
        (treeUp R N idx (idx y)) (treeSet R N o 0 ∪ treeSet R N o 1) w ≤ 5 := by
      rcases (treeSet R N o 2).eq_empty_or_nonempty with h | ⟨w, hw⟩
      exacts [Or.inl h, Or.inr ⟨w, hw, five w hw⟩]
    refine ⟨o, treeCol R N, treeUp R N idx (idx y), ρ, treeSet R N o, hρ, fun r q => mem_treeSet,
      c1, c2, hy N S c1, Or.inl ?_⟩
    rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨3, 5, 5, by omega, b, five, by omega, by omega, ex⟩
    · exact ⟨6, 5, 5, by omega, b, five, by omega, by omega, ex⟩
  obtain ⟨v, w, u, N₀, c4, d0, l0, vN, wN, uN, uN', vR, wv, n1, n2, n3⟩ :=
    (round 2).exists_start cR (pos 1) (by omega)
  by_cases h3 : e = 1 ∧ 2 * g 2 = m
  · obtain ⟨N, sN, S, c1, c2, ρ, hρ⟩ := make N₀ d0 l0 (by omega)
    have Ny : ∀ {p}, p ∈ N → p ≠ y := fun h h' => Finset.disjoint_left.1 S.dis yR (h' ▸ h)
    refine ⟨o, treeCol R N, treeUp R N idx (idx y), ρ, treeSet R N o, hρ, fun r q => mem_treeSet,
      c1, c2, hy N S c1, Or.inr (Or.inr ⟨h3.2, h3.1,
      fun q hq => S.load_five (S.mem_two.1 hq), w, u, S.mem_two.2 (sN wN), S.mem_two.2 (sN uN), n3,
      S.load_far (sN uN) (sN uN'), ?_⟩)⟩
    rw [S.par_two (sN wN), wv]
    intro p hp
    have pN : p ∈ N := by
      rcases hp with rfl | rfl
      exacts [sN wN, sN vN]
    refine ⟨S.mem_two.2 pN, fun q hq h => ?_, (S.arcs p).2.1 (Ny pN)⟩
    obtain ⟨h3, h4⟩ := mem_one.1 hq
    rw [par_one h3] at h
    exact Finset.disjoint_left.1 S.dis (S.symm_mem h3 h4) (h ▸ pN)
  · -- one class with its parent in the bundle 2
    obtain ⟨N, sN, S, c1, c2, ρ, hρ⟩ := make {v, w}
      (by
        rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
        exact ⟨Finset.disjoint_right.1 d0 vN, Finset.disjoint_right.1 d0 wN⟩)
      (by
        intro q hq
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact Finset.mem_union_left _ vR
        · rw [Finset.mem_singleton.1 hq, wv]; simp)
      (by have := Finset.card_le_two (a := v) (b := w); omega)
    have wN : w ∈ N := sN (by simp)
    have low := S.load_far wN (by rw [wv]; exact sN (by simp))
    have five : ∀ q ∈ treeSet R N o 2, load μ (treeCol R N) (treeUp R N idx (idx y))
        (treeSet R N o 0 ∪ treeSet R N o 1) q ≤ 5 := fun q hq => S.load_five (S.mem_two.1 hq)
    have ex : treeSet R N o 2 = ∅ ∨ ∃ w ∈ treeSet R N o 2, load μ (treeCol R N)
        (treeUp R N idx (idx y)) (treeSet R N o 0 ∪ treeSet R N o 1) w ≤ 3 :=
      Or.inr ⟨w, S.mem_two.2 wN, low⟩
    refine ⟨o, treeCol R N, treeUp R N idx (idx y), ρ, treeSet R N o, hρ, fun r q => mem_treeSet,
      c1, c2, hy N S c1, Or.inl ?_⟩
    rcases g2 with ⟨a, b | b⟩ | ⟨a, b | b | b⟩
    · exact ⟨2, 5, 3, by omega, by omega, five, by omega, by omega, ex⟩
    · exact absurd (Or.inl ⟨a, b⟩) h2
    · exact absurd ⟨a, b⟩ h3
    · exact ⟨4, 5, 3, by omega, by omega, five, by omega, by omega, ex⟩
    · exact absurd (Or.inr ⟨a, b⟩) h2

end LiftedTours
