module

public import MusicConjectures.Paths.WrapDouble

/-!
# Three switched squares, and a pair of edges for a move inside both halves

Two steps `a` and `b` of a finite commutative group; the multiples of each are half of the group,
and not the same half. `OppositePair.lean` treats a move `s` out of the half of `a`, with one
switched square. Here `s` is in both halves.

Switch the squares at `0`, at `s + a`, which is an odd multiple of `a`, and at an odd multiple `y`
of `b`. The first square joins the two tours of each step. The second cuts each of them in two
again, and the third joins the pieces if it stands between them, for the tours of `a` and for those
of `b`. Such a `y` exists: go through the odd multiples of `b` from one side of the second square to
the other. They start in one piece of the tours of `a` and end in the other, so two in a row are in
different pieces (`exists_step`).

* `exists_three`: the three squares, for a second one at any odd multiple of `a` but `a` and `-a`.
* `hasOpposite_of_mem`: then `s` takes an edge of the first cycle to one passed in the opposite way.
* `isHamiltonDecomposableInto_of_layers_double_even`: six neighbours, an even number `x` of layers,
  and up to `2 x` steep tours.

The preprint of Q. Peng and P. Wu (December 2026, zenodo.25071137), unconfirmed, claims these
cases.
-/

@[expose] public section

namespace ColumnTours

open SimpleGraph SwitchedTorus ColourSwitch TourDirection

universe u

/-! ### Two columns with three cuts each -/

section arcs

variable {α : Type*} {f g : ℕ → α} {L k k' h : ℕ}

/-- The pieces of two columns of `L` steps, cut at 0 and `h`, and at `k'` in the first, `k` in the
second, where `h` is between `k` and `k'`. -/
theorem arcs (hk : 0 < k) (hk' : 0 < k') (hL : k < L) (hL' : k' < L)
    (hf : ∀ j, 0 < j → j < L → j ≠ h → j ≠ k' → f j = f (j + 1))
    (hg : ∀ j, 0 < j → j < L → j ≠ h → j ≠ k → g j = g (j + 1)) (f0 : f L = f 0) (g0 : g L = g 0)
    (hh : k < h ∧ h < k' ∨ k' < h ∧ h < k) :
    ((∀ j, 0 < j → j ≤ min h k' → f j = f 1) ∧
      (∀ j, min h k' < j → j ≤ max h k' → f j = f (max h k')) ∧
      (∀ j, max h k' < j → j ≤ L → f j = f 0)) ∧
    ((∀ j, 0 < j → j ≤ min h k → g j = g 1) ∧
      (∀ j, min h k < j → j ≤ max h k → g j = g (max h k)) ∧
      (∀ j, max h k < j → j ≤ L → g j = g 0)) := by
  have key : ∀ {f : ℕ → α} {l : ℕ}, 0 < l → l < L → h < L → 0 < h →
      (∀ j, 0 < j → j < L → j ≠ h → j ≠ l → f j = f (j + 1)) → f L = f 0 →
      (∀ j, 0 < j → j ≤ min h l → f j = f 1) ∧
      (∀ j, min h l < j → j ≤ max h l → f j = f (max h l)) ∧
      (∀ j, max h l < j → j ≤ L → f j = f 0) := by
    intro f l h1 h2 h3 h4 hf f0
    refine ⟨fun j h5 h6 => ?_, fun j h5 h6 => ?_, fun j h5 h6 => ?_⟩
    · exact const_nat (i := 1) (j := min h l)
        (fun n _ _ => hf n (by omega) (by omega) (by omega) (by omega)) j h5 h6
    · have := const_nat (g := f) (i := min h l + 1) (j := max h l)
        fun n _ _ => hf n (by omega) (by omega) (by omega) (by omega)
      rw [this j h5 h6, this _ (by omega) le_rfl]
    · have := const_nat (g := f) (i := max h l + 1) (j := L)
        fun n _ _ => hf n (by omega) (by omega) (by omega) (by omega)
      rw [this j h5 h6, ← f0, this L (by omega) le_rfl]
  exact ⟨key hk' hL' (by omega) (by omega) hf f0, key hk hL (by omega) (by omega) hg g0⟩

/-- With the six joins of three squares, the two columns are one piece. -/
theorem arcs_all (hk : 0 < k) (hk' : 0 < k') (hL : k < L) (hL' : k' < L)
    (hf : ∀ j, 0 < j → j < L → j ≠ h → j ≠ k' → f j = f (j + 1))
    (hg : ∀ j, 0 < j → j < L → j ≠ h → j ≠ k → g j = g (j + 1)) (f0 : f L = f 0) (g0 : g L = g 0)
    (hh : k < h ∧ h < k' ∨ k' < h ∧ h < k) (j0 : f 0 = g 0) (j1 : f 1 = g 1) (jh : f h = g h)
    (jh1 : f (h + 1) = g (h + 1)) (jk : g k = f k') (jk1 : g (k + 1) = f (k' + 1)) :
    ∀ j < L, f j = f 0 ∧ g j = f 0 := by
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := arcs hk hk' hL hL' hf hg f0 g0 hh
  have all : f 1 = f 0 ∧ f (max h k') = f 0 ∧ g 1 = f 0 ∧ g (max h k) = f 0 := by
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [max_eq_right h2.le, min_eq_left h2.le] at *
      rw [max_eq_left h1.le, min_eq_right h1.le] at *
      have e1 := a1 h (by omega) le_rfl
      have e2 := a2 (h + 1) (by omega) (by omega)
      have e3 := a3 (k' + 1) (by omega) (by omega)
      have e4 := b1 k hk le_rfl
      have e5 := b2 (k + 1) (by omega) (by omega)
      have e6 := b3 (h + 1) (by omega) (by omega)
      grind
    · rw [max_eq_left h1.le, min_eq_right h1.le] at *
      rw [max_eq_right h2.le, min_eq_left h2.le] at *
      have e1 := a1 k' hk' le_rfl
      have e2 := a2 (k' + 1) (by omega) (by omega)
      have e3 := a3 (h + 1) (by omega) (by omega)
      have e4 := b1 h (by omega) le_rfl
      have e5 := b2 (h + 1) (by omega) (by omega)
      have e6 := b3 (k + 1) (by omega) (by omega)
      grind
  obtain ⟨c1, c2, c3, c4⟩ := all
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · exact ⟨rfl, j0.symm⟩
  constructor
  · by_cases h1 : j ≤ min h k'
    · rw [a1 j h0 h1, c1]
    by_cases h2 : j ≤ max h k'
    · rw [a2 j (by omega) h2, c2]
    · exact a3 j (by omega) hj.le
  · by_cases h1 : j ≤ min h k
    · rw [b1 j h0 h1, c3]
    by_cases h2 : j ≤ max h k
    · rw [b2 j (by omega) h2, c4]
    · rw [b3 j (by omega) hj.le, j0]

/-- Without the joins at 1 and at `h`, the second column still leads from 1 to `h`. -/
theorem arcs_link (hk : 0 < k) (hk' : 0 < k') (hL : k < L) (hL' : k' < L)
    (hf : ∀ j, 0 < j → j < L → j ≠ h → j ≠ k' → f j = f (j + 1))
    (hg : ∀ j, 0 < j → j < L → j ≠ h → j ≠ k → g j = g (j + 1)) (f0 : f L = f 0) (g0 : g L = g 0)
    (hh : k < h ∧ h < k' ∨ k' < h ∧ h < k) (j0 : f 0 = g 0) (jh1 : f (h + 1) = g (h + 1))
    (jk : g k = f k') (jk1 : g (k + 1) = f (k' + 1)) : g 1 = g h := by
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := arcs hk hk' hL hL' hf hg f0 g0 hh
  rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [max_eq_right h2.le, min_eq_left h2.le] at *
    rw [max_eq_left h1.le, min_eq_right h1.le] at *
    have e2 := a2 (h + 1) (by omega) (by omega)
    have e3 := a3 (k' + 1) (by omega) (by omega)
    have e4 := b1 k hk le_rfl
    have e5 := b2 (k + 1) (by omega) (by omega)
    have e6 := b3 (h + 1) (by omega) (by omega)
    grind
  · exact (b1 h (by omega) (by omega)).symm

/-- A property that holds at `p` and not at `q` changes at some step between them. -/
theorem exists_step {P : ℕ → Prop} {p q : ℕ} (hp : P p) (hq : ¬ P q) :
    ∃ i, (p ≤ i ∧ i < q ∨ q ≤ i ∧ i < p) ∧ (P i ∧ ¬ P (i + 1) ∨ ¬ P i ∧ P (i + 1)) := by
  by_contra h
  push Not at h
  have step : ∀ i, (p ≤ i ∧ i < q ∨ q ≤ i ∧ i < p) → P i = P (i + 1) := fun i hi => by
    have := h i hi
    exact propext (by tauto)
  rcases Nat.le_total p q with h1 | h1
  · have := const_nat (g := P) (i := p) (j := q) (fun n h2 h3 => step n (Or.inl ⟨h2, h3⟩)) q h1
      le_rfl
    exact hq (this ▸ hp)
  · have := const_nat (g := P) (i := q) (j := p) (fun n h2 h3 => step n (Or.inr ⟨h2, h3⟩)) p h1
      le_rfl
    exact hq (this ▸ hp)

end arcs

variable {A : Type u} [AddCommGroup A] {a b : A}

/-! ### The three squares -/

/-- The multiples of `a`, `L` of them, and their translates by `b` are the whole group; the squares
are at `0`, `b + k a` and `h a`, and `2 b + k a = k' a`. -/
structure Three (a b : A) (L k k' h : ℕ) : Prop where
  st : Steps a b
  inj : ∀ i < L, ∀ j < L, i • a = j • a → i = j
  period : L • a = 0
  cover : ∀ x, ∃ j < L, x = j • a ∨ x = b + j • a
  cross : ∀ i j : ℕ, i • a ≠ b + j • a
  wrap : b + k • a + b = k' • a
  k_pos : 0 < k
  k_pos' : 0 < k'
  k_lt : k < L
  k_lt' : k' < L
  between : k < h ∧ h < k' ∨ k' < h ∧ h < k

/-- The three switched squares. -/
def three (a b : A) (k h : ℕ) : Set A := {0, b + k • a, h • a}

variable {L k k' h : ℕ}

namespace Three

variable (T : Three a b L k k' h)
include T

theorem adj_first {j : ℕ} (h0 : 0 < j) (hj : j < L) (h1 : j ≠ h) (h2 : j ≠ k') :
    (switched a b (three a b k h)).Adj (j • a) ((j + 1) • a) := by
  have hh := T.between
  have := T.k_lt
  have := T.k_lt'
  rw [succ_nsmul]
  refine adj_left T.st ?_ ?_ <;>
    simp only [three, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  · refine ⟨fun e => ?_, T.cross _ _, fun e => h1 (T.inj _ hj _ (by omega) e)⟩
    exact h0.ne' (T.inj _ hj 0 (by omega) (by rw [e, zero_smul]))
  · refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · exact T.cross j 0 (by rw [zero_smul, add_zero]; exact sub_eq_zero.1 e)
    · exact h2 (T.inj _ hj _ T.k_lt' (by rw [← T.wrap, ← e, sub_add_cancel]))
    · exact T.cross j h (by rw [← e]; abel)

theorem adj_second {j : ℕ} (h0 : 0 < j) (hj : j < L) (h1 : j ≠ h) (h2 : j ≠ k) :
    (switched a b (three a b k h)).Adj (b + j • a) (b + (j + 1) • a) := by
  have hh := T.between
  have := T.k_lt
  have := T.k_lt'
  rw [succ_nsmul, ← add_assoc]
  refine adj_left T.st ?_ ?_ <;>
    simp only [three, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, add_sub_cancel_left]
  · refine ⟨fun e => T.cross 0 j (by rw [e, zero_smul]), fun e => ?_, fun e => T.cross h j e.symm⟩
    exact h2 (T.inj _ hj _ T.k_lt (add_left_cancel e))
  · refine ⟨fun e => ?_, T.cross _ _, fun e => h1 (T.inj _ hj _ (by omega) e)⟩
    exact h0.ne' (T.inj _ hj 0 (by omega) (by rw [e, zero_smul]))

/-- The six edges `b` of the squares. -/
theorem joins : (switched a b (three a b k h)).Adj (0 • a) (0 • a + b) ∧
    (switched a b (three a b k h)).Adj (1 • a) (1 • a + b) ∧
    (switched a b (three a b k h)).Adj (h • a) (h • a + b) ∧
    (switched a b (three a b k h)).Adj ((h + 1) • a) ((h + 1) • a + b) ∧
    (switched a b (three a b k h)).Adj (b + k • a) (b + k • a + b) ∧
    (switched a b (three a b k h)).Adj (b + (k + 1) • a) (b + (k + 1) • a + b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine adj_right T.st ?_
  · exact Or.inl (by simp [three])
  · exact Or.inr (by simp [three])
  · exact Or.inl (by simp [three])
  · exact Or.inr (by simp [three, succ_nsmul])
  · exact Or.inl (by simp [three])
  · exact Or.inr (by rw [succ_nsmul, ← add_assoc, add_sub_cancel_right]; simp [three])

theorem wrap_succ : b + (k + 1) • a + b = (k' + 1) • a := by
  rw [succ_nsmul, succ_nsmul, ← T.wrap]; abel

theorem connected : (switched a b (three a b k h)).Connected := by
  set K := switched a b (three a b k h) with hK
  have adj : ∀ {x y}, K.Adj x y → K.connectedComponentMk x = K.connectedComponentMk y :=
    fun h => ConnectedComponent.sound h.reachable
  obtain ⟨j0, j1, jh, jh1, jk, jk1⟩ := T.joins
  rw [T.wrap] at jk
  rw [T.wrap_succ] at jk1
  have all := arcs_all (f := fun j => K.connectedComponentMk (j • a))
    (g := fun j => K.connectedComponentMk (b + j • a)) T.k_pos T.k_pos' T.k_lt T.k_lt'
    (fun j h1 h2 h3 h4 => adj (T.adj_first h1 h2 h3 h4))
    (fun j h1 h2 h3 h4 => adj (T.adj_second h1 h2 h3 h4)) (by simp only [T.period, zero_smul])
    (by simp only [T.period, zero_smul]) T.between
    (by rw [add_comm b]; exact adj j0) (by rw [add_comm b]; exact adj j1)
    (by rw [add_comm b]; exact adj jh) (by rw [add_comm b]; exact adj jh1) (adj jk) (adj jk1)
  have one : ∀ x, K.connectedComponentMk x = K.connectedComponentMk (0 • a) := fun x => by
    obtain ⟨j, hj, rfl | rfl⟩ := T.cover x
    exacts [(all j hj).1, (all j hj).2]
  exact (connected_iff _).2 ⟨fun x y => ConnectedComponent.exact ((one x).trans (one y).symm), ⟨0⟩⟩

/-- The edges `b` at `a` and at `h a` are passed in opposite ways. -/
theorem dir {f : ℕ → A} {N : ℕ} (R : IsRun (switched a b (three a b k h)) f N) (h1 : h ≠ 1) :
    (Dir f N a (a + b) ∧ Dir f N (h • a + b) (h • a)) ∨
      (Dir f N (a + b) a ∧ Dir f N (h • a) (h • a + b)) := by
  have hh := T.between
  have l1 := T.k_lt
  have l2 := T.k_lt'
  have p1 := T.k_pos
  have p2 := T.k_pos'
  obtain ⟨j0, j1, jh, jh1, jk, jk1⟩ := T.joins
  rw [one_smul] at j1
  -- edges `b` are different when they start at different places
  have off : ∀ {x y : A}, x ≠ y → s(x, x + b) ≠ s(y, y + b) := fun {x y} hxy e => by
    rcases Sym2.eq_iff.1 e with ⟨e, -⟩ | ⟨e, e'⟩
    · exact hxy e
    · rw [e, add_assoc, add_eq_left] at e'; exact T.st.right e'
  have small : ∀ {i j}, i < L → j < L → i ≠ j → i • a ≠ j • a := fun h1 h2 h3 e =>
    h3 (T.inj _ h1 _ h2 e)
  have one : (1 : ℕ) • a = a := one_smul _ _
  have ne1 : ∀ {i}, i < L → i ≠ 1 → i • a ≠ a := fun h2 h3 e =>
    small h2 (by omega) h3 (e.trans one.symm)
  have side : ∀ j : ℕ, s(j • a, (j + 1) • a) ≠ s(a, a + b) ∧
      s(j • a, (j + 1) • a) ≠ s(h • a + b, h • a) := fun j => by
    rw [succ_nsmul, Sym2.eq_swap (a := h • a + b)]
    exact ⟨(edge_ne T.st _ _).symm, (edge_ne T.st _ _).symm⟩
  have side' : ∀ j : ℕ, s(b + j • a, b + (j + 1) • a) ≠ s(a, a + b) ∧
      s(b + j • a, b + (j + 1) • a) ≠ s(h • a + b, h • a) := fun j => by
    rw [succ_nsmul, ← add_assoc, Sym2.eq_swap (a := h • a + b)]
    exact ⟨(edge_ne T.st _ _).symm, (edge_ne T.st _ _).symm⟩
  have join : ∀ {x : A}, x ≠ a → x ≠ h • a → s(x, x + b) ≠ s(a, a + b) ∧
      s(x, x + b) ≠ s(h • a + b, h • a) := fun h1 h2 => by
    rw [Sym2.eq_swap (a := h • a + b)]
    exact ⟨off h1, off h2⟩
  have cr : ∀ j : ℕ, b + j • a ≠ a := fun j e => T.cross 1 j (by rw [one, e])
  refine R.dir_of_piece j1 jh.symm (fun e => ?_) fun F hF => ?_
  · rw [Sym2.eq_swap (a := h • a + b)] at e
    exact off (ne1 (by omega) h1).symm e
  have hF' : ∀ {t t'}, (switched a b (three a b k h)).Adj t t' →
      (s(t, t') ≠ s(a, a + b) ∧ s(t, t') ≠ s(h • a + b, h • a)) → F t = F t' :=
    fun h1 h2 => propext (hF _ _ h1 h2.1 h2.2)
  have k0 := hF' j0 (join (ne1 (by omega) zero_ne_one)
    (small (by omega) (by omega) (show 0 ≠ h by omega)))
  have kh1 := hF' jh1 (join (fun e => by
      rw [succ_nsmul, add_eq_right] at e
      exact small (i := h) (j := 0) (by omega) (by omega) (by omega) (by rw [e, zero_smul]))
    (fun e => T.st.left_ne (by rwa [succ_nsmul, add_eq_left] at e)))
  have kk := hF' jk (join (cr _) (T.cross _ _).symm)
  have kk1 := hF' jk1 (join (cr _) (T.cross _ _).symm)
  rw [T.wrap] at kk
  rw [T.wrap_succ] at kk1
  have := arcs_link (f := fun j => F (j • a)) (g := fun j => F (b + j • a)) T.k_pos T.k_pos' T.k_lt
    T.k_lt' (fun j h1 h2 h3 h4 => hF' (T.adj_first h1 h2 h3 h4) (side j))
    (fun j h1 h2 h3 h4 => hF' (T.adj_second h1 h2 h3 h4) (side' j))
    (by simp only [T.period, zero_smul]) (by simp only [T.period, zero_smul]) T.between
    (by rw [add_comm b]; exact k0) (by rw [add_comm b]; exact kh1) kk kk1
  simp only [one] at this
  rw [add_comm a, add_comm (h • a)]
  exact iff_of_eq this

/-- The squares do not touch. -/
theorem valid (h1 : 1 < h) (h2 : h + 1 < L) : Valid a b (three a b k h) := by
  have hh := T.between
  have l1 := T.k_lt
  have l2 := T.k_lt'
  have p1 := T.k_pos
  have p2 := T.k_pos'
  have a0 := T.st.left_ne
  have b0 := T.st.symm.left_ne
  have small : ∀ {i j}, i < L → j < L → i ≠ j → i • a ≠ j • a := fun h1 h2 h3 e =>
    h3 (T.inj _ h1 _ h2 e)
  have zero : ∀ {i}, i < L → i ≠ 0 → i • a ≠ 0 := fun h1 h2 e =>
    small h1 (by omega) h2 (e.trans (zero_smul ℕ a).symm)
  have cr : ∀ j : ℕ, b + j • a ≠ 0 := fun j e => T.cross 0 j (by rw [e, zero_smul])
  rintro x (rfl | rfl | rfl) <;>
    simp only [three, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, zero_add]
  · refine ⟨⟨a0, fun e => T.cross 1 k (by rw [one_smul, ← e]), fun e => ?_⟩, b0, fun e => ?_,
      fun e => T.cross h 0 (by rw [zero_smul, add_zero, ← e])⟩
    · exact small (i := 1) (j := h) (by omega) (by omega) (by omega) (by rw [one_smul, ← e])
    · exact zero l1 p1.ne' (by simpa using e.symm)
  · rw [T.wrap, add_assoc, ← succ_nsmul]
    refine ⟨⟨cr _, fun e => ?_, (T.cross _ _).symm⟩, zero l2 p2.ne', T.cross _ _,
      small l2 (by omega) (by omega)⟩
    exact a0 (by rwa [succ_nsmul, ← add_assoc, add_eq_left] at e)
  · rw [add_comm (h • a) b, ← succ_nsmul]
    refine ⟨⟨zero h2 (by omega), T.cross _ _, fun e => ?_⟩, cr _, fun e => ?_, (T.cross _ _).symm⟩
    · exact a0 (by rwa [succ_nsmul, add_eq_left] at e)
    · exact small (i := h) (j := k) (by omega) l1 (by omega) (add_left_cancel e)

end Three

/-! ### The third square -/

/-- If the multiples of `b` are half of the group and `a` is outside, only even multiples of `a` are
multiples of `b`. -/
theorem even_of_mem (hb : (AddSubgroup.zmultiples b).index = 2) (na : a ∉ AddSubgroup.zmultiples b)
    {j : ℕ} (hj : j • a ∈ AddSubgroup.zmultiples b) : j % 2 = 0 := by
  by_contra h
  refine na ?_
  have h2 : (j / 2) • (2 • a) ∈ AddSubgroup.zmultiples b :=
    AddSubgroup.nsmul_mem _ (AddSubgroup.two_smul_mem_of_index_two hb a) _
  have h3 : j • a = (j / 2) • (2 • a) + a := by
    rw [smul_smul, ← succ_nsmul]; congr 1; omega
  rw [h3] at hj
  exact (AddSubgroup.add_mem_cancel_left _ h2).1 hj

/-- Multiples of `b` in the half of `a`, as even multiples of `a`. -/
theorem exists_even [Finite A] {M : ℕ} (hM : addOrderOf a = 2 * M)
    (hb : (AddSubgroup.zmultiples b).index = 2) (na : a ∉ AddSubgroup.zmultiples b) {x : A}
    (hx : x ∈ AddSubgroup.zmultiples a) (hx' : x ∈ AddSubgroup.zmultiples b) :
    ∃ n < M, x = (2 * n) • a := by
  classical
  obtain ⟨j, hj, rfl⟩ : ∃ j < addOrderOf a, j • a = x := by
    simpa using (mem_zmultiples_iff_mem_range_addOrderOf (x := a)).1 hx
  have := even_of_mem hb na hx'
  exact ⟨j / 2, by omega, by congr 1; omega⟩

/-- The multiples of `a` are even in number when those of `b` are half of the group, without `a`. -/
theorem exists_order [Finite A] (hb : (AddSubgroup.zmultiples b).index = 2)
    (na : a ∉ AddSubgroup.zmultiples b) : ∃ M, addOrderOf a = 2 * M := by
  have := even_of_mem hb na (j := addOrderOf a) (by
    rw [addOrderOf_nsmul_eq_zero]; exact zero_mem _)
  exact ⟨addOrderOf a / 2, by omega⟩

/-- **The third square.** The multiples of each step are half of the group, not the same half. With
squares at `0` and at an odd multiple of `a`, other than `a` and `-a`, there is a third one that
leaves each colour in one tour. -/
theorem exists_three [Finite A] (st : Steps a b)
    (ha : (AddSubgroup.zmultiples a).index = 2) (hb : (AddSubgroup.zmultiples b).index = 2)
    (na : a ∉ AddSubgroup.zmultiples b) (nb : b ∉ AddSubgroup.zmultiples a) {M e : ℕ}
    (hM : addOrderOf a = 2 * M) (e0 : 0 < e) (e1 : e + 1 < M) :
    ∃ k k', Three a b (2 * M) k k' (2 * e + 1) ∧ Valid a b (three a b k (2 * e + 1)) ∧
      (switched a b (three a b k (2 * e + 1))).Connected ∧
      (switched b a (three a b k (2 * e + 1))).Connected := by
  have ord : addOrderOf b = addOrderOf a := by
    have h1 := AddSubgroup.card_mul_index (AddSubgroup.zmultiples a)
    have h2 := AddSubgroup.card_mul_index (AddSubgroup.zmultiples b)
    rw [Nat.card_zmultiples, ha] at h1
    rw [Nat.card_zmultiples, hb] at h2
    omega
  have hM' : addOrderOf b = 2 * M := ord.trans hM
  have pa : (2 * M) • a = 0 := by rw [← hM]; exact addOrderOf_nsmul_eq_zero a
  have pb : (2 * M) • b = 0 := by rw [← hM']; exact addOrderOf_nsmul_eq_zero b
  have ia : ∀ i < 2 * M, ∀ j < 2 * M, i • a = j • a → i = j := fun i hi j hj h =>
    nsmul_injOn_Iio_addOrderOf (show i < _ by omega) (show j < _ by omega) h
  have ib : ∀ i < 2 * M, ∀ j < 2 * M, i • b = j • b → i = j := fun i hi j hj h =>
    nsmul_injOn_Iio_addOrderOf (show i < _ by omega) (show j < _ by omega) h
  have two_a : ∀ n : ℕ, (2 * n) • a ∈ AddSubgroup.zmultiples b := fun n => by
    rw [mul_comm, mul_smul]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.two_smul_mem_of_index_two hb a) _
  have two_b : ∀ n : ℕ, (2 * n) • b ∈ AddSubgroup.zmultiples a := fun n => by
    rw [mul_comm, mul_smul]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.two_smul_mem_of_index_two ha b) _
  have mul_a := fun n : ℕ => AddSubgroup.nsmul_mem_zmultiples a n
  have mul_b := fun n : ℕ => AddSubgroup.nsmul_mem_zmultiples b n
  -- the group, as two columns
  have cover : ∀ {a b : A}, (AddSubgroup.zmultiples a).index = 2 → b ∉ AddSubgroup.zmultiples a →
      addOrderOf a = 2 * M → ∀ x, ∃ j < 2 * M, x = j • a ∨ x = b + j • a := by
    classical
    intro a b ha nb hM x
    have get : ∀ {y}, y ∈ AddSubgroup.zmultiples a → ∃ j < 2 * M, j • a = y := fun hy => by
      rw [← hM]; simpa using (mem_zmultiples_iff_mem_range_addOrderOf (x := a)).1 hy
    by_cases h : x ∈ AddSubgroup.zmultiples a
    · obtain ⟨j, hj, h⟩ := get h
      exact ⟨j, hj, Or.inl h.symm⟩
    · obtain ⟨j, hj, h⟩ := get (y := x - b) (by
        rw [sub_eq_add_neg, AddSubgroup.add_mem_iff_of_index_two ha, neg_mem_iff]
        exact iff_of_false h nb)
      exact ⟨j, hj, Or.inr (by rw [h]; abel)⟩
  have cross : ∀ {a b : A}, b ∉ AddSubgroup.zmultiples a → ∀ i j : ℕ, i • a ≠ b + j • a :=
    fun {a b} nb i j h => nb (by
      rw [← sub_eq_iff_eq_add] at h
      rw [← h]
      exact sub_mem (AddSubgroup.nsmul_mem_zmultiples a i) (AddSubgroup.nsmul_mem_zmultiples a j))
  obtain ⟨p, hp, ep⟩ := exists_even hM' ha nb (two_a e) (mul_a _)
  obtain ⟨q, hq, eq⟩ := exists_even hM' ha nb (two_a (e + 1)) (mul_a _)
  have p0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with rfl | h
    · have := ia (2 * e) (by omega) 0 (by omega) (by rw [ep]; simp)
      omega
    · exact h
  have q0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | h
    · have := ia (2 * (e + 1)) (by omega) 0 (by omega) (by rw [eq]; simp)
      omega
    · exact h
  -- the third square, at `(2 i + 1) b`
  have get := fun i : ℕ => exists_even hM hb na (two_b i) (mul_b _)
  choose ρ hρ eρ using get
  have r1 : ρ p = e := by
    have := ia (2 * ρ p) (by have := hρ p; omega) (2 * e) (by omega) (by rw [← eρ, ep])
    omega
  have r2 : ρ q = e + 1 := by
    have := ia (2 * ρ q) (by have := hρ q; omega) (2 * (e + 1)) (by omega) (by rw [← eρ, eq])
    omega
  obtain ⟨i, hi, hi'⟩ := exists_step (P := fun i => ρ i ≤ e) (p := p) (q := q) r1.le
    (by rw [r2]; omega)
  have pos : ∀ i, 0 < i → i < M → 0 < ρ i := fun i h1 h2 => by
    rcases Nat.eq_zero_or_pos (ρ i) with h | h
    · have := ib (2 * i) (by omega) 0 (by omega) (by rw [eρ, h]; simp)
      omega
    · exact h
  have T : Three a b (2 * M) (2 * ρ i) (2 * ρ (i + 1)) (2 * e + 1) :=
    { st := st
      inj := ia
      period := pa
      cover := cover ha nb hM
      cross := cross nb
      wrap := by rw [← eρ, ← eρ, mul_add, add_smul, mul_one, two_nsmul b]; abel
      k_pos := by have := pos i (by omega) (by omega); omega
      k_pos' := by have := pos (i + 1) (by omega) (by omega); omega
      k_lt := by have := hρ i; omega
      k_lt' := by have := hρ (i + 1); omega
      between := by omega }
  have T' : Three b a (2 * M) (2 * p) (2 * q) (2 * i + 1) :=
    { st := st.symm
      inj := ib
      period := pb
      cover := cover hb na hM'
      cross := cross na
      wrap := by rw [← ep, ← eq, mul_add, add_smul, mul_one, two_nsmul a]; abel
      k_pos := by omega
      k_pos' := by omega
      k_lt := by omega
      k_lt' := by omega
      between := by omega }
  have same : three b a (2 * p) (2 * i + 1) = three a b (2 * ρ i) (2 * e + 1) := by
    have h1 : a + (2 * p) • b = (2 * e + 1) • a := by rw [← ep, succ_nsmul, add_comm]
    have h2 : (2 * i + 1) • b = b + (2 * ρ i) • a := by rw [← eρ, succ_nsmul, add_comm]
    rw [three, three, h1, h2, Set.pair_comm]
  have k1 := T.connected
  have k2 := T'.connected
  rw [same] at k2
  exact ⟨_, _, T, T.valid (by omega) (by omega), k1, k2⟩

/-- **A pair of edges passed in opposite ways**, when the multiples of each step are half of the
group, not the same half, and `s`, other than `0` and `-2 a`, is in both. -/
theorem hasOpposite_of_mem' [Finite A] (st : Steps a b)
    (ha : (AddSubgroup.zmultiples a).index = 2) (hb : (AddSubgroup.zmultiples b).index = 2)
    (na : a ∉ AddSubgroup.zmultiples b) (nb : b ∉ AddSubgroup.zmultiples a) {s : A}
    (sa : s ∈ AddSubgroup.zmultiples a) (sb : s ∈ AddSubgroup.zmultiples b) (s0 : s ≠ 0)
    (s2 : s + 2 • a ≠ 0) : HasOpposite a b s := by
  obtain ⟨M, hM⟩ := exists_order hb na
  -- the second square, at `s + a`
  obtain ⟨e, he, rfl⟩ := exists_even hM hb na sa sb
  have e0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · simp at s0
    · exact h
  have e1 : e + 1 < M := by
    by_contra h
    refine s2 ?_
    rw [← add_smul, show 2 * e + 2 = 2 * M by omega, ← hM]
    exact addOrderOf_nsmul_eq_zero a
  obtain ⟨k, k', T, valid, k1, k2⟩ := exists_three st ha hb na nb hM e0 e1
  have e₁ := sup_switched (S := three a b k (2 * e + 1)) st
  have key : ∀ {K}, K ≤ circulantGraph {a, b} → (∀ x, (K.neighborSet x).encard = 2) →
      K.Connected → PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {a, b}) K :=
    fun h1 h2 h3 =>
      PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
      ⟨‹_›, inferInstance, ⟨h1, h2⟩, h3⟩
  have c1 := key (e₁ ▸ le_sup_left) (encard_neighborSet st valid) k1
  have c2 := key (e₁ ▸ le_sup_right) (encard_neighborSet st.symm valid.symm) k2
  obtain ⟨f, N, R⟩ := exists_isRun c1
  refine ⟨fun r => bif r then switched b a (three a b k (2 * e + 1)) else
    switched a b (three a b k (2 * e + 1)), ?_, disjoint_switched st, e₁, f, N, ?_⟩
  · rintro (_ | _)
    exacts [c1, c2]
  have g1 : a + (2 * e) • a = (2 * e + 1) • a := by rw [succ_nsmul, add_comm]
  have g2 : a + b + (2 * e) • a = (2 * e + 1) • a + b := by rw [← g1]; abel
  rcases T.dir R (by omega) with ⟨d1, d2⟩ | ⟨d1, d2⟩
  · exact ⟨_, _, R, d1, by rwa [g1, g2]⟩
  · exact ⟨_, _, R, d1, by rwa [g1, g2]⟩

/-- **A pair of edges passed in opposite ways**, when the multiples of each step are half of the
group, not the same half, and `s`, of order 3 or more, is in both. -/
theorem hasOpposite_of_mem [Finite A] (st : Steps a b)
    (ha : (AddSubgroup.zmultiples a).index = 2) (hb : (AddSubgroup.zmultiples b).index = 2)
    (na : a ∉ AddSubgroup.zmultiples b) (nb : b ∉ AddSubgroup.zmultiples a) {s : A}
    (sa : s ∈ AddSubgroup.zmultiples a) (sb : s ∈ AddSubgroup.zmultiples b)
    (hs : 3 ≤ addOrderOf s) : HasOpposite a b s := by
  have s0 : s ≠ 0 := by rintro rfl; rw [addOrderOf_zero] at hs; omega
  by_cases h : s + 2 • a = 0
  · have neg : AddSubgroup.zmultiples (-a) = AddSubgroup.zmultiples a :=
      AddSubgroup.zmultiples_neg
    refine (hasOpposite_of_mem' (a := -a) (b := b) st.symm.neg.symm (by rwa [neg]) hb
      (by rwa [neg_mem_iff]) (by rwa [neg]) (by rwa [neg]) sb s0 fun h' => ?_).of_eq
      (by rw [Set.pair_comm, circulantGraph_neg, Set.pair_comm])
    have h2 : 2 • s = 0 := by
      have := congrArg₂ (· + ·) h h'
      simp only [add_zero] at this
      rw [← this, smul_neg, two_nsmul s]; abel
    have := Nat.le_of_dvd two_pos (addOrderOf_dvd_of_nsmul_eq_zero h2)
    omega
  · exact hasOpposite_of_mem' st ha hb na nb sa sb s0 h

end ColumnTours

namespace LayerStages

open SimpleGraph Layers ColourSwitch

universe u

/-- **Six neighbours, an even number of layers, up to `2 x` steep tours.** `a`, `b`, `c` generate a
finite commutative group; `b` and `c` reach a subgroup `H` with an even number `x` of classes. In
`H`, the multiples of `b` are one half and those of `c` another, `x a` is in both, and a
homomorphism to `ZMod 2` sends `b` and `c` to 1. The multiples of `x a` have at most `2 x` classes
in `H`, and are three or more. `H` has 17 elements or more, unless there are `2 x` classes. Then the
graph splits into three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_layers_double_even {A : Type u} [AddCommGroup A] [Finite A]
    {a b c : A} {H : AddSubgroup A} (st : Steps b c) (hH : AddSubgroup.closure {b, c} = H)
    (hg : AddSubgroup.closure {a, b, c} = ⊤) (hx : Even H.index)
    (hN : 17 ≤ Nat.card H ∨ (AddSubgroup.zmultiples (H.index • a)).relIndex H = 2 * H.index)
    (hb : (AddSubgroup.zmultiples b).relIndex H = 2)
    (hc : (AddSubgroup.zmultiples c).relIndex H = 2)
    (hφ : ∃ φ : H →+ ZMod 2, ∀ t : H, (t : A) = b ∨ (t : A) = c → φ t = 1)
    (sb : H.index • a ∈ AddSubgroup.zmultiples b) (sc : H.index • a ∈ AddSubgroup.zmultiples c)
    (hs : 3 ≤ addOrderOf (H.index • a))
    (hnx : (AddSubgroup.zmultiples (H.index • a)).relIndex H ≤ 2 * H.index) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  obtain ⟨φ, f1⟩ := hφ
  have hx0 : 0 < H.index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have hx2 : 2 ≤ H.index := by rw [Nat.even_iff] at hx; omega
  obtain ⟨b', c', s, eb, ec, es, st', cl, hidx, ⟨ψ⟩⟩ := exists_layers st hH hg (by omega)
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  rw [← es, hidx] at hnx hN
  rw [← eb, hidx] at hb
  rw [← ec, hidx] at hc
  have mem : ∀ {t y : H}, (y : A) ∈ AddSubgroup.zmultiples (t : A) →
      y ∈ AddSubgroup.zmultiples t := by
    rintro t y ⟨k, hk⟩
    exact ⟨k, Subtype.ext (by simpa using hk)⟩
  have sb' : s ∈ AddSubgroup.zmultiples b' := mem (by rwa [es, eb])
  have sc' : s ∈ AddSubgroup.zmultiples c' := mem (by rwa [es, ec])
  have hs' : 3 ≤ addOrderOf s := by rwa [← AddSubgroup.addOrderOf_coe, es]
  have φb := f1 b' (Or.inl eb)
  have φc := f1 c' (Or.inr ec)
  -- neither half is the other
  have half : ∀ {p q : H}, AddSubgroup.closure {p, q} = ⊤ → (AddSubgroup.zmultiples q).index = 2 →
      p ∉ AddSubgroup.zmultiples q := by
    intro p q cl hq h
    have : AddSubgroup.closure {p, q} ≤ AddSubgroup.zmultiples q := by
      rw [AddSubgroup.closure_le]
      rintro x (rfl | rfl)
      exacts [h, AddSubgroup.mem_zmultiples _]
    rw [cl, top_le_iff] at this
    rw [this, AddSubgroup.index_top] at hq
    omega
  have nb := half cl hc
  have nc := half (by rwa [Set.pair_comm]) hb
  have φs : φ s = 0 := by
    have : Finite H := inferInstance
    classical
    obtain ⟨j, -, hj⟩ : ∃ j < addOrderOf b', j • b' = s := by
      simpa using (mem_zmultiples_iff_mem_range_addOrderOf (x := b')).1 sb'
    have h2 := ColumnTours.even_of_mem hc nb (j := j) (by rwa [hj])
    rw [← hj, map_nsmul, φb, nsmul_one]
    exact (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero h2)
  have le : AddSubgroup.zmultiples s ≤ AddSubgroup.zmultiples b' := AddSubgroup.zmultiples_le.2 sb'
  have h3 := AddSubgroup.relIndex_mul_index le
  rw [hb] at h3
  have n0 := AddSubgroup.index_ne_zero_of_finite (H := AddSubgroup.zmultiples s)
  have h4 : (AddSubgroup.zmultiples s).relIndex (AddSubgroup.zmultiples b') ≠ 1 := fun h => by
    obtain ⟨k, hk⟩ := AddSubgroup.relIndex_eq_one.1 h (AddSubgroup.mem_zmultiples b')
    have hk : k • s = b' := hk
    have := congrArg φ hk
    rw [map_zsmul, φs, smul_zero, φb] at this
    exact absurd this (by decide)
  exact layered_wrap_double hx2
    (Or.inr ⟨hx, ColumnTours.hasOpposite_of_mem st' hb hc nb nc sb' sc' hs'⟩) hN φb φc φs hs'
    (by rw [← h3]; exact even_two.mul_left _) (by omega) hnx

end LayerStages
