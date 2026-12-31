module

public import MusicConjectures.Paths.ColumnHeights
public import MusicConjectures.Paths.TowerSquares

/-!
# Bundles with squares in separate columns and a stack

A bundle has `g` tours. Some of them are joined by squares in different columns. The others get a
stack of squares with gaps between three classes in a row (`TowerSquares.lean`).

* **`Strands.Bundle.one_of_tower`**: squares on different tours, `g - 1` of them or, if `g` is
  odd, `g`, leave one tour, with a stack among them.
* **`exists_first_tower`**: the bundle with a square in most columns. There are enough of them for
  all tours, or else a stack takes the tours that are left.
* `exists_start`: three pairs of neighbouring tours are in few pairs of a row of pairs, if this row
  begins at the right tour.
* **`exists_tower_off`**: another bundle. In each of the three classes of the stack, a given set of
  places meets at most two tours, and these are neighbours. The stack leaves out these and a few
  more, `labelsKept g` in all.
* `exists_pick_in`: squares on given tours.
* **`StepOne.exists_three_towers`**: a stack for each of three bundles, in different classes.
-/

@[expose] public section

namespace LiftedTours

open Strands

variable {A : Type*} [AddCommGroup A] {s : A}

section one

variable [Finite A] [DecidableEq A] {ν : Equiv.Perm A} {g : ℕ} [NeZero g] {L : A → ZMod g}

/-- **Separate squares and a stack leave one tour.** -/
theorem _root_.Strands.Bundle.one_of_tower (H : Bundle s ν g L) (s0 : s ≠ 0) (gm : g ≤ addOrderOf s)
    {B : Finset A} (free : Free s B) (inj : Set.InjOn L B) {a : A} (nab : cls s a ≠ cls s (ν a))
    {I : Finset ℕ} {h : ℕ → Bool} (lt : ∀ i ∈ I, i < g)
    (wrap : ∀ i ∈ I, i + 1 = addOrderOf s → 0 ∉ I)
    (alt : ∀ i ∈ I, i + 1 ∈ I → h i ≠ h (i + 1)) (new : ∀ i ∈ I, ∀ y ∈ B, L y ≠ L a + i)
    (touch : ∀ i ∈ I, ∀ y ∈ B, cls s y = cls s a ∨ cls s y = cls s (ν a) →
      L y + 1 ≠ L a + i ∧ L y ≠ L a + i + 1)
    (card : B.card + I.card + 1 = g ∨ B.card + I.card = g ∧ Odd g) :
    Free s (B ∪ tower s a (ν a) I h) ∧ One ν (sw s (B ∪ tower s a (ν a) I h)) := by
  have lab : ∀ i, L ((if h i then a else ν a) + i • s) = L a + i := fun i => by
    rw [H.add_nsmul]; split_ifs <;> simp [H.next]
  have cl : ∀ i, cls s ((if h i then a else ν a) + i • s) = cls s a ∨
      cls s ((if h i then a else ν a) + i • s) = cls s (ν a) := fun i => by
    rw [cls_height]; split_ifs <;> simp
  have cs : ∀ x : A, cls s (x + s) = cls s x := fun x => by
    simp
  have hinj : ∀ i ∈ I, ∀ j ∈ I, L a + (i : ZMod g) = L a + j → i = j := fun i hi j hj e => by
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (add_left_cancel e)
    rwa [Nat.mod_eq_of_lt (lt i hi), Nat.mod_eq_of_lt (lt j hj)] at this
  have f : Free s (B ∪ tower s a (ν a) I h) := by
    intro x hx hx'
    rcases Finset.mem_union.1 hx with h1 | h1 <;> rcases Finset.mem_union.1 hx' with h2 | h2
    · exact free x h1 h2
    · obtain ⟨i, hi, e⟩ := mem_tower.1 h2
      refine (touch i hi x h1 ?_).1 (by rw [← H.add, ← e, lab])
      rw [← cs x, ← e]; exact cl i
    · obtain ⟨i, hi, rfl⟩ := mem_tower.1 h1
      refine (touch i hi _ h2 ?_).2 (by rw [H.add, lab])
      rw [cs]; exact cl i
    · obtain ⟨i, hi, rfl⟩ := mem_tower.1 h1
      obtain ⟨j, hj, e⟩ := mem_tower.1 h2
      have e' := congrArg (cls s) e
      rw [cs, cls_height, cls_height] at e'
      have same : h j = h i := by
        cases h1 : h i <;> cases h2 : h j <;>
          simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true] at e'
        · rfl
        · exact absurd e' nab
        · exact absurd e'.symm nab
        · rfl
      rw [same, add_assoc, ← succ_nsmul] at e
      have li := lt i hi
      have lj := lt j hj
      by_cases w : i + 1 = addOrderOf s
      · rw [w, addOrderOf_nsmul_eq_zero, ← zero_nsmul s] at e
        have := height_inj (by omega) (by omega) e
        exact wrap i hi w (this ▸ hj)
      · have := height_inj (by omega) (by omega) e
        subst this
        exact alt i hi hj same.symm
  have ij : Set.InjOn L (B ∪ tower s a (ν a) I h : Finset A) := by
    intro x hx y hy e
    rcases Finset.mem_union.1 hx with h1 | h1 <;> rcases Finset.mem_union.1 hy with h2 | h2
    · exact inj h1 h2 e
    · obtain ⟨i, hi, rfl⟩ := mem_tower.1 h2
      exact absurd (e.trans (lab i)) (new i hi x h1)
    · obtain ⟨i, hi, rfl⟩ := mem_tower.1 h1
      exact absurd (e.symm.trans (lab i)) (new i hi y h2)
    · obtain ⟨i, hi, rfl⟩ := mem_tower.1 h1
      obtain ⟨j, hj, rfl⟩ := mem_tower.1 h2
      rw [lab, lab] at e
      rw [hinj i hi j hj e]
  have c : (B ∪ tower s a (ν a) I h).card = B.card + I.card := by
    rw [Finset.card_union_of_disjoint, tower, Finset.card_image_of_injOn]
    · intro i hi j hj e
      have := congrArg L e
      simp only [lab] at this
      exact hinj i hi j hj this
    · rw [Finset.disjoint_right]
      intro x hx hB
      obtain ⟨i, hi, rfl⟩ := mem_tower.1 hx
      exact new i hi _ hB (lab i)
  refine ⟨f, ?_⟩
  rcases card with e | ⟨e, odd⟩
  · exact H.one_of_injOn s0 f ij (by omega)
  · exact H.one_of_full s0 f ij (by omega) odd

end one

/-- Places for the columns of `K`, and any place in the other classes. -/
theorem exists_everywhere {K : Finset (A ⧸ AddSubgroup.zmultiples s)}
    {x : A ⧸ AddSubgroup.zmultiples s → A} (hx : ∀ q ∈ K, cls s (x q) = q) :
    ∃ x' : A ⧸ AddSubgroup.zmultiples s → A, (∀ q, cls s (x' q) = q) ∧ ∀ q ∈ K, x' q = x q := by
  classical
  refine ⟨fun q => if q ∈ K then x q else q.out, fun q => ?_, fun q hq => by simp [hq]⟩
  simp only
  split_ifs with h
  exacts [hx q h, Quotient.out_eq q]

/-- A numbering of `K` where two given elements are neither first nor last. -/
theorem exists_numbering {Q : Type*} [DecidableEq Q] {K : Finset Q} (four : 4 ≤ K.card)
    (u v : Q) : ∃ e : Q → ℕ, Set.InjOn e K ∧ (∀ q ∈ K, e q < K.card) ∧
      ∀ q ∈ K, q = u ∨ q = v → e q ≠ 0 ∧ e q + 1 ≠ K.card := by
  have h1 := Finset.pred_card_le_card_erase (s := K) (a := u)
  have h2 := Finset.pred_card_le_card_erase (s := K.erase u) (a := v)
  obtain ⟨c, hc, c', hc', ne⟩ := Finset.one_lt_card.1 (by omega : 1 < ((K.erase u).erase v).card)
  simp only [Finset.mem_erase] at hc hc'
  let R := (K.erase c).erase c'
  have cR : R.card + 2 = K.card := by
    have := Finset.card_erase_add_one hc.2.2
    have := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨ne.symm, hc'.2.2⟩)
    simp only [R]; omega
  let f : Q → ℕ := fun q => if h : q ∈ R then R.equivFin ⟨q, h⟩ else 0
  have fl : ∀ q ∈ R, f q < R.card := fun q h => by
    simp only [f, h, dite_true]; exact Fin.is_lt _
  have fi : ∀ q ∈ R, ∀ q' ∈ R, f q = f q' → q = q' := fun q h q' h' e => by
    simp only [f, h, h', dite_true] at e
    simpa using R.equivFin.injective (Fin.ext e)
  let e : Q → ℕ := fun q => if q = c then 0 else if q = c' then R.card + 1 else f q + 1
  have cases : ∀ q ∈ K, q = c ∧ e q = 0 ∨ q = c' ∧ e q = R.card + 1 ∨
      q ≠ c ∧ q ≠ c' ∧ q ∈ R ∧ e q = f q + 1 := fun q hq => by
    by_cases q1 : q = c
    · exact Or.inl ⟨q1, by simp [e, q1]⟩
    by_cases q2 : q = c'
    · exact Or.inr (Or.inl ⟨q2, by simp [e, q2, ne.symm]⟩)
    · exact Or.inr (Or.inr ⟨q1, q2, by simp [R, q1, q2, hq], by simp [e, q1, q2]⟩)
  refine ⟨e, fun q hq q' hq' h => ?_, fun q hq => ?_, fun q hq h => ?_⟩
  · rcases cases q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨-, -, h1, h2⟩ <;>
      rcases cases q' hq' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨-, -, h3, h4⟩
    · rw [h1, h3]
    · omega
    · omega
    · omega
    · rw [h1, h3]
    · have := fl _ h3; omega
    · omega
    · have := fl _ h1; omega
    · exact fi q h1 q' h3 (by omega)
  · rcases cases q hq with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, -, h1, h2⟩
    · omega
    · omega
    · have := fl _ h1; omega
  · rcases cases q hq with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, h1, h2⟩
    · subst h1
      rcases h with h | h
      exacts [absurd h hc.2.1, absurd h hc.1]
    · subst h1
      rcases h with h | h
      exacts [absurd h hc'.2.1, absurd h hc'.1]
    · have := fl _ h1; omega

theorem mem_all {k i : ℕ} : i ∈ twoByTwo 0 (fun _ => true) k ↔ i < 2 * k := by
  simp [mem_twoByTwo]

section first

variable [Finite A] [DecidableEq A] [DecidableEq (A ⧸ AddSubgroup.zmultiples s)]
  {ν : Equiv.Perm A} {μ : Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)} {g : ℕ} [NeZero g]
  {L : A → ZMod g}

/-- **The bundle with a square in most columns.** One square in each column of `K` and a stack above
`a`, maybe empty, leave one tour. -/
theorem exists_first_tower (H : Bundle s ν g L) (hm : 3 ≤ addOrderOf s) (gm : g ≤ addOrderOf s)
    (hμ : ∀ a, cls s (ν a) = μ (cls s a)) (round : Round μ) (move : ∀ q, μ q ≠ q)
    {K : Finset (A ⧸ AddSubgroup.zmultiples s)} (four : 4 ≤ K.card)
    (par : 2 ≤ g ∧ Odd (K.card + g) ∨ Odd g ∧ Odd K.card) (p : A ⧸ AddSubgroup.zmultiples s) :
    ∃ (x : A ⧸ AddSubgroup.zmultiples s → A) (a : A) (k : ℕ), cls s a = p ∧
      2 * k < addOrderOf s ∧ (∀ q, cls s (x q) = q) ∧
      (∀ i < 2 * k, ∀ q ∈ K, L (x q) ≠ L a + i) ∧
      ∀ h : ℕ → Bool, (∀ i, i + 1 < 2 * k → h i ≠ h (i + 1)) →
        Free s (K.image x ∪ tower s a (ν a) (twoByTwo 0 (fun _ => true) k) h) ∧
        One ν (sw s (K.image x ∪ tower s a (ν a) (twoByTwo 0 (fun _ => true) k) h)) := by
  have g0 := NeZero.pos g
  have s0 : s ≠ 0 := by rintro rfl; simp at hm
  have s2 : s + s ≠ 0 := fun h => by
    have := addOrderOf_dvd_of_nsmul_eq_zero (x := s) (n := 2) (by rw [two_nsmul, h])
    have := Nat.le_of_dvd (by omega) this
    omega
  -- the number of squares
  obtain ⟨c, c1, hc, ev⟩ : ∃ c, 1 ≤ c ∧ (c + 1 = g ∨ c = g ∧ Odd g) ∧ Even (K.card + c) := by
    rcases par with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨g - 1, by omega, Or.inl (by omega), ?_⟩
      rw [Nat.odd_iff] at h2; rw [Nat.even_iff]; omega
    · exact ⟨g, g0, Or.inr ⟨rfl, h1⟩, h2.add_odd h1⟩
  rcases Nat.lt_or_ge K.card c with lt | le
  · -- a stack
    obtain ⟨k, hk⟩ : ∃ k, K.card + 2 * k = c := by
      rw [Nat.even_iff] at ev; exact ⟨(c - K.card) / 2, by omega⟩
    obtain ⟨a, ha, la⟩ := exists_lift H p (K.card : ZMod g)
    obtain ⟨e, ei, el, en⟩ := exists_numbering four (cls s a) (cls s (ν a))
    choose x x1 x2 using fun q => exists_lift H q (e q : ZMod g)
    have cast : ∀ {i j : ℕ}, i < g → j < g → (i : ZMod g) = j → i = j := fun hi hj h => by
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
      rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
    have kg : K.card + 2 * k ≤ g := by omega
    have new : ∀ i < 2 * k, ∀ q ∈ K, L (x q) ≠ L a + i := fun i hi q hq h => by
      rw [x2, la, ← Nat.cast_add] at h
      have := el q hq
      have := cast (by omega) (by omega) h
      omega
    refine ⟨x, a, k, ha, by omega, x1, new, fun h alt => ?_⟩
    refine H.one_of_tower s0 gm (free_image s0 x1) (fun y hy y' hy' h => ?_)
      (by rw [hμ]; exact (move _).symm) (fun i hi => ?_) (fun i hi => ?_)
      (fun i _ hi => alt i (mem_all.1 hi)) (fun i hi y hy => ?_) (fun i hi y hy hc => ?_) ?_
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hy'
      rw [x2, x2] at h
      have := el q hq
      have := el q' hq'
      rw [ei hq hq' (cast (by omega) (by omega) h)]
    · have := mem_all.1 hi; omega
    · have := mem_all.1 hi; omega
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
      exact new i (mem_all.1 hi) q hq
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
      have hi := mem_all.1 hi
      rw [x1] at hc
      obtain ⟨n1, n2⟩ := en q hq hc
      have := el q hq
      rw [x2, la]
      constructor <;> intro h
      · have := cast (i := e q + 1) (j := K.card + i) (by omega) (by omega) (by push_cast; exact h)
        omega
      · have h' : (e q : ZMod g) = ((K.card + i + 1 : ℕ) : ZMod g) := by push_cast; exact h
        by_cases w : K.card + i + 1 = g
        · rw [w, ZMod.natCast_self, ← Nat.cast_zero] at h'
          exact n1 (cast (by omega) g0 h')
        · have := cast (by omega) (by omega) h'
          omega
    · have c1 : (K.image x).card = K.card := Finset.card_image_of_injective _ fun q q' h => by
        rw [← x1 q, h, x1]
      have c2 : (twoByTwo 0 (fun _ => true) k).card = 2 * k := by
        rw [show twoByTwo 0 (fun _ => true) k = Finset.range (2 * k) by
          ext i; rw [mem_all, Finset.mem_range], Finset.card_range]
      rw [c1, c2]
      rcases hc with hc | ⟨hc, odd⟩
      exacts [Or.inl (by omega), Or.inr ⟨by omega, odd⟩]
  · -- two squares at a time
    obtain ⟨S, -, cS, gr⟩ := round.exists_grown (Finset.empty_subset K) c1 le ev (by simp)
    obtain ⟨x, a, -⟩ := (Pick.empty (L := L) (F := fun _ => ∅)
      (x := fun _ : A ⧸ AddSubgroup.zmultiples s => (0 : A))).extend
      (Finset.disjoint_empty_left S) fun q _ => by
        have := card_blocked_le H q ∅
        rw [Finset.card_empty] at this ⊢; omega
    rw [Finset.empty_union] at a
    have free := (sep_image a.cls).free s0
    have inj : Set.InjOn L (S.image x : Finset A) := fun u hu v hv e => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hv
      rw [a.inj hq hq' e]
    have card : (S.image x).card = S.card :=
      Finset.card_image_of_injOn fun q hq q' hq' e => a.inj hq hq' (congrArg L e)
    have one : One ν (sw s (S.image x)) := by
      rcases hc with hc | ⟨hc, odd⟩
      exacts [H.one_of_injOn s0 free inj (by omega), H.one_of_full s0 free inj (by omega) odd]
    obtain ⟨z, z1, z2, -⟩ := gr.exists_heights H.comm hμ move s0 s2 a.cls one
    obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective p
    obtain ⟨z', z3, z4⟩ := exists_everywhere z1
    refine ⟨z', b, 0, hb, by omega, z3, by simp, fun h _ => ?_⟩
    rw [show tower s b (ν b) (twoByTwo 0 (fun _ => true) 0) h = ∅ by simp [tower, twoByTwo],
      Finset.union_empty, Finset.image_congr z4]
    exact ⟨(sep_image z1).free s0, z2⟩

end first

/-- How many tours of a bundle with `g` tours are kept for squares in separate columns. -/
def labelsKept (g : ℕ) : ℕ := min g (8 + g % 2)

/-- **Where a row of pairs begins.** On a cycle of `g` tours, one or two tours are left out from
`l₀` on, and the others go in pairs. Three given pairs of neighbours meet at most three of these
pairs, or four if `g` is odd. -/
theorem exists_start {g : ℕ} [NeZero g] (l₁ l₂ l₃ : ZMod g) :
    ∃ (l₀ : ZMod g) (E : Finset ℕ), E.card ≤ 3 + g % 2 ∧ ∀ i < g, 2 - g % 2 ≤ i →
      (∃ l ∈ ({l₁, l₂, l₃} : Finset (ZMod g)), l₀ + i = l ∨ l₀ + i = l + 1) →
        (i - (2 - g % 2)) / 2 ∈ E := by
  have g0 := NeZero.pos g
  have key : ∀ {a b : ℕ}, a < 2 * g → b < 2 * g → (a : ZMod g) = b →
      a = b ∨ a = b + g ∨ a + g = b := fun {a b} ha hb h => by
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
    have h1 := Nat.div_add_mod a g
    have h2 := Nat.div_add_mod b g
    have h3 := Nat.mod_lt a g0
    have h4 := (Nat.div_lt_iff_lt_mul g0).2 ha
    have h5 := (Nat.div_lt_iff_lt_mul g0).2 hb
    generalize a / g = x at h1 h4
    generalize b / g = y at h2 h5
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
      rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> omega
  obtain ⟨u, ug, rfl⟩ : ∃ u < g, l₂ = l₁ + (u : ℕ) :=
    ⟨(l₂ - l₁).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; ring⟩
  obtain ⟨w, wg, rfl⟩ : ∃ w < g, l₃ = l₁ + (w : ℕ) :=
    ⟨(l₃ - l₁).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; ring⟩
  -- in numbers
  suffices h : ∃ c < g, ∃ E : Finset ℕ, E.card ≤ 3 + g % 2 ∧ ∀ i < g, 2 - g % 2 ≤ i →
      (∃ v, (v = 0 ∨ v = u ∨ v = w) ∧ ∃ ε < 2, c + i = v + ε ∨ c + i = v + ε + g ∨
        c + i + g = v + ε) → (i - (2 - g % 2)) / 2 ∈ E by
    obtain ⟨c, hc, E, cE, h⟩ := h
    refine ⟨l₁ + c, E, cE, fun i hi hi' ⟨l, hl, e⟩ => h i hi hi' ?_⟩
    obtain ⟨v, hv, rfl⟩ : ∃ v : ℕ, (v = 0 ∨ v = u ∨ v = w) ∧ l = l₁ + v := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      exacts [⟨0, by simp, by simp⟩, ⟨u, by simp, rfl⟩, ⟨w, by simp, rfl⟩]
    refine ⟨v, hv, ?_⟩
    rcases e with e | e
    · exact ⟨0, by omega, key (by omega) (by omega) (add_left_cancel (a := l₁) (by
        push_cast; rw [← add_assoc, e, add_zero]))⟩
    · exact ⟨1, by omega, key (by omega) (by omega) (add_left_cancel (a := l₁) (by
        push_cast; rw [← add_assoc, e, ← add_assoc]))⟩
  have three : ∀ a b c : ℕ, ({a, b, c} : Finset ℕ).card ≤ 3 := fun a b c => Finset.card_le_three
  have four : ∀ a b c d : ℕ, ({a, b, c, d} : Finset ℕ).card ≤ 4 := fun a b c d =>
    Finset.card_le_four
  rcases Nat.mod_two_eq_zero_or_one g with par | par <;> rw [par]
  · by_cases hu : u % 2 = 0
    · refine ⟨0, g0, {(u - 2) / 2, (w - 2) / 2, (w - 1) / 2}, three _ _ _, ?_⟩
      rintro i hi hi' ⟨v, hv, ε, hε, h⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    by_cases hw : w % 2 = 0
    · refine ⟨0, g0, {(w - 2) / 2, (u - 2) / 2, (u - 1) / 2}, three _ _ _, ?_⟩
      rintro i hi hi' ⟨v, hv, ε, hε, h⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    rcases Nat.lt_or_ge w u with lt | le
    · refine ⟨u, ug, {(w + g - u - 2) / 2, (g - u - 2) / 2, (g - u - 1) / 2}, three _ _ _, ?_⟩
      rintro i hi hi' ⟨v, hv, ε, hε, h⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · refine ⟨u, ug, {(w - u - 2) / 2, (g - u - 2) / 2, (g - u - 1) / 2}, three _ _ _, ?_⟩
      rintro i hi hi' ⟨v, hv, ε, hε, h⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · by_cases hu : u % 2 = 1 ∨ u = 0
    · refine ⟨0, g0, {0, (u - 1) / 2, (w - 1) / 2, w / 2}, four _ _ _ _, ?_⟩
      rintro i hi hi' ⟨v, hv, ε, hε, h⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · refine ⟨1, by omega, {(g - 2) / 2, (u - 2) / 2, (w - 2) / 2, (w - 1) / 2}, four _ _ _ _, ?_⟩
      rintro i hi hi' ⟨v, hv, ε, hε, h⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega

section off

variable {ν : Equiv.Perm A} {μ : Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)} {g : ℕ} [NeZero g]
  {L : A → ZMod g}

/-- **The heights of a stack off given places.** In each of three classes in a row, the places of
the set `W` are on at most two tours, and these are neighbours. The stack is on all tours but those
of `T`. -/
theorem exists_tower_off [DecidableEq A] (H : Bundle s ν g L) (gm : g ≤ addOrderOf s) {W : Finset A}
    {p : A ⧸ AddSubgroup.zmultiples s} (hμ : ∀ a, cls s (ν a) = μ (cls s a))
    (two : ∀ q ∈ ({p, μ p, μ (μ p)} : Set _), ∃ l, ∀ a ∈ W, cls s a = q → L a = l ∨ L a = l + 1) :
    ∃ (a : A) (δ n : ℕ) (φ : ℕ → Bool) (T : Finset (ZMod g)), cls s a = p ∧
      2 * n < addOrderOf s ∧ T.card = labelsKept g ∧ (twoByTwo δ φ n).card + T.card = g ∧
      0 < δ ∧ ∀ i ∈ twoByTwo δ φ n, i < g ∧ L a + i ∉ T ∧
        a + i • s ∉ W ∧ ν a + i • s ∉ W ∧ ν (ν a) + i • s ∉ W := by
  have g0 := NeZero.pos g
  obtain ⟨l₁, hl₁⟩ := two p (by simp)
  obtain ⟨l₂, hl₂⟩ := two (μ p) (by simp)
  obtain ⟨l₃, hl₃⟩ := two (μ (μ p)) (by simp)
  obtain ⟨l₀, E', cE', hE'⟩ := exists_start l₁ l₂ l₃
  obtain ⟨a, ha, la⟩ := exists_lift H p l₀
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 - g % 2 := ⟨_, rfl⟩
  rw [← hδ] at hE'
  obtain ⟨n, hn⟩ : ∃ n, δ + 2 * n = g := ⟨(g - δ) / 2, by omega⟩
  let E₀ := E'.filter fun j => j < n
  have cE₀ : E₀.card ≤ min n (3 + g % 2) := by
    refine le_min ((Finset.card_le_card (t := Finset.range n) fun j hj => ?_).trans (by simp))
      ((Finset.card_filter_le _ _).trans cE')
    exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
  obtain ⟨E, h1, h2, cE⟩ := Finset.exists_subsuperset_card_eq (s := E₀) (t := Finset.range n)
    (fun j hj => Finset.mem_range.2 (Finset.mem_filter.1 hj).2) cE₀ (by simp)
  let φ : ℕ → Bool := fun j => decide (j ∉ E)
  have mI : ∀ i, i ∈ twoByTwo δ φ n ↔ i < δ + 2 * n ∧ δ ≤ i ∧ (i - δ) / 2 ∉ E := fun i => by
    rw [mem_twoByTwo]; simp [φ]
  have cI : (twoByTwo δ φ n).card + 2 * min n (3 + g % 2) = 2 * n := by
    have : twoByTwo δ φ n =
        ((Finset.range n \ E) ×ˢ Finset.range 2).image fun u => δ + 2 * u.1 + u.2 := by
      ext i
      simp only [mI, Finset.mem_image, Finset.mem_product, Finset.mem_sdiff, Finset.mem_range,
        Prod.exists]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨(i - δ) / 2, (i - δ) % 2, ⟨⟨by omega, h3⟩, by omega⟩, by omega⟩
      · rintro ⟨j, b, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
        exact ⟨by omega, by omega, by rwa [show (δ + 2 * j + b - δ) / 2 = j by omega]⟩
    rw [this, Finset.card_image_of_injOn, Finset.card_product, Finset.card_sdiff_of_subset h2, cE,
      Finset.card_range, Finset.card_range]
    · omega
    · rintro ⟨j, b⟩ h ⟨j', b'⟩ h' e
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at h h' e
      exact Prod.ext (by simp only; omega) (by simp only; omega)
  have inj : Set.InjOn (fun i : ℕ => l₀ + (i : ZMod g)) (twoByTwo δ φ n) := fun i hi j hj e => by
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (add_left_cancel e)
    have h3 := ((mI i).1 (Finset.mem_coe.1 hi)).1
    have h4 := ((mI j).1 (Finset.mem_coe.1 hj)).1
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  let T : Finset (ZMod g) :=
    Finset.univ \ (twoByTwo δ φ n).image fun i : ℕ => l₀ + (i : ZMod g)
  have cT : (twoByTwo δ φ n).card + T.card = g := by
    have := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ ((twoByTwo δ φ n).image fun i : ℕ => l₀ + (i : ZMod g)))
    rw [Finset.card_univ, ZMod.card, Finset.card_image_of_injOn inj] at this
    simp only [T]; omega
  refine ⟨a, δ, n, φ, T, ha, by omega, by simp only [labelsKept]; omega, cT, by omega,
    fun i hi => ?_⟩
  obtain ⟨i1, i2, i3⟩ := (mI i).1 hi
  have off : ∀ l ∈ ({l₁, l₂, l₃} : Finset (ZMod g)), ∀ b, L b = l₀ + i →
      ¬ (L b = l ∨ L b = l + 1) := fun l hl b hb h => by
    rw [hb] at h
    exact i3 (h1 (Finset.mem_filter.2 ⟨hE' i (by omega) i2 ⟨l, hl, h⟩, by omega⟩))
  refine ⟨by omega, ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    rw [la]; exact Finset.mem_image_of_mem _ hi
  · exact off l₁ (by simp) _ (by rw [H.add_nsmul, la]) (hl₁ _ h (by rw [cls_height, ha]))
  · exact off l₂ (by simp) _ (by rw [H.add_nsmul, H.next, la])
      (hl₂ _ h (by rw [cls_height, hμ, ha]))
  · exact off l₃ (by simp) _ (by rw [H.add_nsmul, H.next, H.next, la])
      (hl₃ _ h (by rw [cls_height, hμ, hμ, ha]))

variable [DecidableEq (A ⧸ AddSubgroup.zmultiples s)]

/-- Squares on the tours of `T`. -/
theorem exists_pick_in {F : A ⧸ AddSubgroup.zmultiples s → Finset A}
    {E : Finset (A ⧸ AddSubgroup.zmultiples s)} {b : A ⧸ AddSubgroup.zmultiples s → ℕ}
    [Finite A] {T : Finset (ZMod g)}
    (hF : ∀ q ∈ E, (blocked L q (F q)).card ≤ b q) (room : LabelRoom T.card E b) :
    ∃ x : A ⧸ AddSubgroup.zmultiples s → A, (∀ q, cls s (x q) = q) ∧ Pick L F E x ∧
      ∀ q ∈ E, L (x q) ∈ T := by
  classical
  have := Fintype.ofFinite A
  let F' : A ⧸ AddSubgroup.zmultiples s → Finset A := fun q =>
    F q ∪ Finset.univ.filter fun a => L a ∉ T
  have cT : T.card + Tᶜ.card = g := by rw [Finset.card_add_card_compl, ZMod.card]
  obtain ⟨x, a⟩ := exists_pick_of_room (L := L) (F := F') (E := E) (b := fun q => b q + Tᶜ.card)
    (fun q hq => by
      refine (Finset.card_le_card (t := blocked L q (F q) ∪ Tᶜ) fun l hl => ?_).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (hF q hq) _))
      by_cases h : l ∈ T
      · refine Finset.mem_union_left _ (mem_blocked.2 fun a h1 h2 => ?_)
        rcases Finset.mem_union.1 (mem_blocked.1 hl a h1 h2) with h3 | h3
        · exact h3
        · exact absurd (h2 ▸ h) (Finset.mem_filter.1 h3).2
      · exact Finset.mem_union_right _ (Finset.mem_compl.2 h))
    (fun q hq => by
      have := room q hq
      simp only [Nat.add_le_add_iff_right]; omega)
  obtain ⟨x', h1, h2⟩ := exists_everywhere a.cls
  refine ⟨x', h1, ⟨fun q _ => h1 q,
    fun q hq h => a.free q hq (Finset.mem_union_left _ (h2 q hq ▸ h)),
    fun q hq q' hq' h => a.inj hq hq' (by simpa only [h2 q hq, h2 q' hq'] using h)⟩,
    fun q hq => ?_⟩
  rw [h2 q hq]
  by_contra h
  exact a.free q hq (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))

omit [DecidableEq (A ⧸ AddSubgroup.zmultiples s)] in
/-- **One tour of a bundle**: the squares on the tours of `T` in the columns of `E`, and a stack on
the other tours. -/
theorem _root_.Strands.Bundle.one_of_pick [DecidableEq A] [Finite A] (H : Bundle s ν g L)
    (s0 : s ≠ 0) (gm : g ≤ addOrderOf s) (hμ : ∀ a, cls s (ν a) = μ (cls s a)) (move : ∀ q, μ q ≠ q)
    {F : A ⧸ AddSubgroup.zmultiples s → Finset A} {E : Finset (A ⧸ AddSubgroup.zmultiples s)}
    {x : A ⧸ AddSubgroup.zmultiples s → A} (hx : ∀ q, cls s (x q) = q) (pick : Pick L F E x)
    {T : Finset (ZMod g)} (on : ∀ q ∈ E, L (x q) ∈ T) {t : ℕ} (cE : E.card + 1 = t)
    (cT : T.card = t) {b : A} {δ n : ℕ} {φ : ℕ → Bool} (cI : (twoByTwo δ φ n).card + T.card = g)
    (d0 : 0 < δ) (lab : ∀ i ∈ twoByTwo δ φ n, i < g ∧ L b + i ∉ T)
    (out : ∀ q ∈ E, q ≠ cls s b ∧ q ≠ μ (cls s b)) {h : ℕ → Bool}
    (alt : ∀ i ∈ twoByTwo δ φ n, i + 1 ∈ twoByTwo δ φ n → h i ≠ h (i + 1)) :
    Free s (E.image x ∪ tower s b (ν b) (twoByTwo δ φ n) h) ∧
      One ν (sw s (E.image x ∪ tower s b (ν b) (twoByTwo δ φ n) h)) := by
  refine H.one_of_tower s0 gm (free_image s0 hx) (fun u hu v hv e => ?_)
    (by rw [hμ]; exact (move _).symm) (fun i hi => (lab i hi).1)
    (fun i _ _ h => ?_) alt (fun i hi y hy e => ?_) (fun i hi y hy hc => ?_) (Or.inl ?_)
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hv
    rw [pick.inj hq hq' e]
  · have := (mem_twoByTwo.1 h).2.1; omega
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    exact (lab i hi).2 (e ▸ on q hq)
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    rw [hx, hμ] at hc
    exact (hc.elim (out q hq).1 (out q hq).2).elim
  · rw [Finset.card_image_of_injective _ fun q q' e => by rw [← hx q, e, hx]]
    omega

end off

section three

variable [Finite A] [DecidableEq A] {ν : Fin 3 → Equiv.Perm A} {B : Fin 3 → Finset A}

/-- **Three stacks**, in different classes, leave one tour of `s`. -/
theorem StepOne.exists_three_towers (one : StepOne s ν B) (ns : NoShared ν B) {b : Fin 3 → A}
    {δ n : Fin 3 → ℕ} {φ : Fin 3 → ℕ → Bool} (lt : ∀ r, 2 * n r < addOrderOf s)
    (site : ∀ r, Site s ν B r (b r) (ν r (b r)) (ν r (ν r (b r))) (twoByTwo (δ r) (φ r) (n r)))
    (ap : ∀ r r', r < r' → ∀ y y', (y = b r ∨ y = ν r (b r) ∨ y = ν r (ν r (b r))) →
      (y' = b r' ∨ y' = ν r' (b r') ∨ y' = ν r' (ν r' (b r'))) → cls s y' ≠ cls s y) :
    ∃ h : Fin 3 → ℕ → Bool,
      StepOne s ν (fun r => B r ∪ tower s (b r) (ν r (b r)) (twoByTwo (δ r) (φ r) (n r)) (h r)) ∧
      NoShared ν (fun r => B r ∪ tower s (b r) (ν r (b r)) (twoByTwo (δ r) (φ r) (n r)) (h r)) ∧
      ∀ r, ∀ i ∈ twoByTwo (δ r) (φ r) (n r), i + 1 ∈ twoByTwo (δ r) (φ r) (n r) →
        h r i ≠ h r (i + 1) := by
  have next : ∀ {B' : Fin 3 → Finset A} {r r' : Fin 3} {h : ℕ → Bool}, r < r' →
      Site s ν B' r (b r) (ν r (b r)) (ν r (ν r (b r))) (twoByTwo (δ r) (φ r) (n r)) →
      Site s ν B' r' (b r') (ν r' (b r')) (ν r' (ν r' (b r'))) (twoByTwo (δ r') (φ r') (n r')) →
      Site s ν (put B' r (tower s (b r) (ν r (b r)) (twoByTwo (δ r) (φ r) (n r)) h)) r' (b r')
        (ν r' (b r')) (ν r' (ν r' (b r'))) (twoByTwo (δ r') (φ r') (n r')) := by
    intro B' r r' h hr W W'
    have ne : ∀ {y y'} {i j : ℕ}, (y = b r ∨ y = ν r (b r) ∨ y = ν r (ν r (b r))) →
        (y' = b r' ∨ y' = ν r' (b r') ∨ y' = ν r' (ν r' (b r'))) → y' + i • s ≠ y + j • s :=
      fun h1 h2 e => ap r r' hr _ _ h1 h2 (by simpa only [cls_height] using congrArg (cls s) e)
    refine { W' with off := fun i hi => ?_ }
    obtain ⟨o1, o2, o3⟩ := W'.off i hi
    exact ⟨o1.tower W fun j _ => ⟨ne (by simp) (by simp), ne (by simp) (by simp),
        ne (by simp) (by simp)⟩,
      o2.tower W fun j _ => ⟨ne (by simp) (by simp), ne (by simp) (by simp),
        ne (by simp) (by simp)⟩,
      o3.tower W fun j _ => ⟨ne (by simp) (by simp), ne (by simp) (by simp),
        ne (by simp) (by simp)⟩⟩
  obtain ⟨h0, z0, alt0⟩ := one.exists_tower ns (lt 0) (site 0)
  have ns0 := (site 0).noShared (h := h0) ns
  have site1 := next (h := h0) (by decide) (site 0) (site 1)
  have site2 := next (h := h0) (by decide) (site 0) (site 2)
  obtain ⟨h1, z1, alt1⟩ := z0.exists_tower ns0 (lt 1) site1
  have ns1 := site1.noShared (h := h1) ns0
  have site2' := next (h := h1) (by decide) site1 site2
  obtain ⟨h2, z2, alt2⟩ := z1.exists_tower ns1 (lt 2) site2'
  have ns2 := site2'.noShared (h := h2) ns1
  have e : put (put (put B 0 (tower s (b 0) (ν 0 (b 0)) (twoByTwo (δ 0) (φ 0) (n 0)) h0)) 1
      (tower s (b 1) (ν 1 (b 1)) (twoByTwo (δ 1) (φ 1) (n 1)) h1)) 2
      (tower s (b 2) (ν 2 (b 2)) (twoByTwo (δ 2) (φ 2) (n 2)) h2) = fun r =>
        B r ∪ tower s (b r) (ν r (b r)) (twoByTwo (δ r) (φ r) (n r)) ((![h0, h1, h2] : _) r) := by
    funext r
    revert r
    refine forall_fin_three.2 ⟨?_, ?_, ?_⟩ <;> ext y <;> simp [mem_put]
  rw [e] at z2 ns2
  exact ⟨![h0, h1, h2], z2, ns2, forall_fin_three.2 ⟨alt0, alt1, alt2⟩⟩

end three

/-- Fewer labels blocked leave more room. -/
theorem LabelRoom.mono {Q : Type*} {g : ℕ} {E : Finset Q} {b b' : Q → ℕ} (room : LabelRoom g E b')
    (le : ∀ q ∈ E, b q ≤ b' q) : LabelRoom g E b := by
  intro q hq
  obtain ⟨p, hp, min⟩ := (E.filter fun q' => b q ≤ b q').exists_min_image b'
    ⟨q, Finset.mem_filter.2 ⟨hq, le_rfl⟩⟩
  obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp
  have h1 := room p p1
  have h2 : (E.filter fun q' => b q ≤ b q').card ≤ (E.filter fun q' => b' p ≤ b' q').card :=
    Finset.card_le_card fun q' h => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h).1, min q' h⟩
  have := le p p1
  omega

end LiftedTours
