module

public import MusicConjectures.Paths.IndexTwo
public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic.Module

/-!
# Three steps of index two

**`IndexTwo.isHamiltonDecomposableInto_of_three`**: in a finite commutative group, each of three
steps `s`, `a`, `b` alone makes two tours, `b` is not a multiple of `a`, and the six neighbours are
different. The graph splits into three Hamilton cycles. Nothing else is asked; the group need not be
that of a note clock.

As in `IndexTwo.lean` it is enough to share the edges of `a` and `b` between two Hamilton cycles so
that `s` moves an edge of one of them to an edge passed the same way round. The colours of `a` and
`b` are exchanged on three squares, at `0`, `u • b` and `j • a` (`Three`). Each colour is then made
of six arcs, three on each tour, joined in a ring (`Three.arcs`). The rings close because `j` lies
between the places of `u • b - b` and `u • b + b` on the multiples of `a`, and `u` between those of
`j • a - a` and `j • a + a` on the multiples of `b`. For each `u` there is such a `j`: along the
even multiples of `a` between the first two places, the place on the multiples of `b` goes from
`u - 1` to `u + 1`, and must pass `u` at some moment (`exists_third_square`).

This is a case of E. E. Westlund, Discrete Math. 312 (2012) 3228–3235, Main result p. 3229; the
choice of the squares is ours.
-/

@[expose] public section

namespace IndexTwo

open SimpleGraph ColourSwitch TourDirection

universe u

variable {A : Type u} [AddCommGroup A] {a b s : A}

/-- Three squares, at `0`, `u • b` and `j • a`, and the places of their corners. -/
structure Three (a b : A) (L M u j k k' e e' : ℤ) : Prop where
  oa : ∀ z : ℤ, z • a = 0 ↔ L ∣ z
  ob : ∀ z : ℤ, z • b = 0 ↔ M ∣ z
  ba : b ∉ AddSubgroup.zmultiples a
  ab : a ∉ AddSubgroup.zmultiples b
  ca : ∀ x, x ∈ AddSubgroup.zmultiples a ∨ x - b ∈ AddSubgroup.zmultiples a
  cb : ∀ x, x ∈ AddSubgroup.zmultiples b ∨ x - a ∈ AddSubgroup.zmultiples b
  hk : (u - 1) • b = k • a
  hk' : (u + 1) • b = k' • a
  he : (j - 1) • a = e • b
  he' : (j + 1) • a = e' • b
  k0 : 0 < k ∧ k < L
  k0' : 0 < k' ∧ k' < L
  e0 : 0 < e ∧ e < M
  e0' : 0 < e' ∧ e' < M
  hj : k < j ∧ j < k' ∨ k' < j ∧ j < k
  hu : e < u ∧ u < e' ∨ e' < u ∧ u < e

/-- The three corners. -/
def three (a b : A) (u j : ℤ) : Set A := {x | x = 0 ∨ x = u • b ∨ x = j • a}

namespace Three

variable {L M u j k k' e e' : ℤ}

theorem symm (T : Three a b L M u j k k' e e') : Three b a M L j u e e' k k' where
  oa := T.ob
  ob := T.oa
  ba := T.ab
  ab := T.ba
  ca := T.cb
  cb := T.ca
  hk := T.he
  hk' := T.he'
  he := T.hk
  he' := T.hk'
  k0 := T.e0
  k0' := T.e0'
  e0 := T.k0
  e0' := T.k0'
  hj := T.hu
  hu := T.hj

theorem three_comm : three b a j u = three a b u j := by
  ext x; simp only [three, Set.mem_ofPred_eq]; tauto

variable (T : Three a b L M u j k k' e e')
include T

theorem eq_iff {i i' : ℤ} : i • a = i' • a ↔ L ∣ i - i' := by
  rw [← sub_eq_zero, ← sub_smul, T.oa]

theorem ne_of {i i' : ℤ} (h0 : 0 < i) (h1 : i ≤ L) (h2 : 0 < i') (h3 : i' < L) (h : i ≠ i') :
    i • a ≠ i' • a := fun h' => by
  have := Int.eq_zero_of_abs_lt_dvd (T.eq_iff.1 h') (abs_lt.2 ⟨by omega, by omega⟩)
  omega

theorem ne_zero {i : ℤ} (h0 : 0 < i) (h1 : i < L) : i • a ≠ 0 := fun h => by
  have := Int.le_of_dvd h0 ((T.oa i).1 h); omega

theorem ub : u • b = b + k • a := by rw [← T.hk]; module

theorem ub' : u • b + b = k' • a := by rw [← T.hk']; module

theorem notMem (i i' : ℤ) : b + i • a ≠ i' • a := fun h => T.ba
  (AddSubgroup.mem_zmultiples_iff.2 ⟨i' - i, by rw [sub_smul, ← h, add_sub_cancel_right]⟩)

theorem notMem' (i : ℤ) : b + i • a ≠ 0 := by simpa using T.notMem i 0

theorem mem_low {i : ℤ} (h0 : 0 < i) (h1 : i < L) (h : i ≠ j) : i • a ∉ three a b u j := by
  have := T.k0; have := T.k0'; have := T.hj
  rintro (h' | h' | h')
  · exact T.ne_zero h0 h1 h'
  · rw [T.ub] at h'; exact T.notMem _ _ h'.symm
  · exact T.ne_of h0 h1.le (by omega) (by omega) h h'

theorem mem_low' {i : ℤ} (h0 : 0 < i) (h1 : i < L) (h : i ≠ k') : i • a - b ∉ three a b u j := by
  rintro (h' | h' | h')
  · exact T.notMem 0 i (by rw [zero_smul, add_zero]; exact (sub_eq_zero.1 h').symm)
  · rw [sub_eq_iff_eq_add, T.ub'] at h'
    exact T.ne_of h0 h1.le T.k0'.1 T.k0'.2 h h'
  · exact T.notMem j i (by rw [← h']; abel)

theorem mem_high {i : ℤ} (h0 : 0 < i) (h1 : i < L) (h : i ≠ k) :
    b + i • a ∉ three a b u j := by
  rintro (h' | h' | h')
  · exact T.notMem' _ h'
  · rw [T.ub, add_right_inj] at h'
    exact T.ne_of h0 h1.le T.k0.1 T.k0.2 h h'
  · exact T.notMem _ _ h'

theorem valid : Valid a b (three a b u j) := by
  have := T.k0; have := T.k0'; have := T.e0; have := T.e0'; have := T.hj; have := T.hu
  have a1 : (1 : ℤ) • a = a := one_smul _ _
  have b1 : b + (0 : ℤ) • a = b := by simp
  rintro x (rfl | rfl | rfl)
  · rw [zero_add, zero_add]
    refine ⟨by simpa using T.mem_low one_pos (by omega) (by omega), ?_⟩
    have := T.symm.mem_low (i := 1) one_pos (by omega) (by omega)
    rwa [one_smul, three_comm] at this
  · constructor
    · rw [T.ub, show b + k • a + a = b + (k + 1) • a by module]
      rintro (h | h | h)
      · exact T.notMem' _ h
      · rw [T.ub, add_right_inj, T.eq_iff, add_sub_cancel_left] at h
        have := Int.le_of_dvd one_pos h; omega
      · exact T.notMem _ _ h
    · rw [T.ub']; exact T.mem_low T.k0'.1 T.k0'.2 (by omega)
  · constructor
    · rw [show j • a + a = (j + 1) • a by module]
      exact T.mem_low (by omega) (by omega) (by omega)
    · rw [add_comm]; exact T.mem_high (by omega) (by omega) (by omega)

/-- A function that keeps its value along the arcs and the links but for some of the six: its values
on the six arcs. The arcs of the multiples of `a` are cut at `0`, `j`, `k'`, the others at `0`, `j`,
`k`. -/
theorem arcs {α : Type*} {G : A → α}
    (low : ∀ i, 0 < i → i < L → i ≠ j → i ≠ k' → G (i • a) = G ((i + 1) • a))
    (high : ∀ i, 0 < i → i < L → i ≠ j → i ≠ k → G (b + i • a) = G (b + (i + 1) • a)) :
    (∀ i, 0 < i → i ≤ L → G (i • a) = G a ∨ G (i • a) = G ((j + 1) • a) ∨
      G (i • a) = G ((k' + 1) • a)) ∧
    (∀ i, 0 < i → i ≤ L → G (b + i • a) = G (b + a) ∨ G (b + i • a) = G (b + (j + 1) • a) ∨
      G (b + i • a) = G (b + (k + 1) • a)) ∧
    (k < j → G a = G (j • a) ∧ G ((j + 1) • a) = G (k' • a) ∧ G ((k' + 1) • a) = G 0 ∧
      G (b + a) = G (b + k • a) ∧ G (b + (k + 1) • a) = G (b + j • a) ∧
        G (b + (j + 1) • a) = G b) ∧
    (j < k → G a = G (k' • a) ∧ G ((k' + 1) • a) = G (j • a) ∧ G ((j + 1) • a) = G 0 ∧
      G (b + a) = G (b + j • a) ∧ G (b + (j + 1) • a) = G (b + k • a) ∧
        G (b + (k + 1) • a) = G b) := by
  have h1 := T.k0; have h2 := T.k0'; have h3 := T.hj
  have run : ∀ (g : ℤ → α) (p q : ℤ), (∀ i, p ≤ i → i < q → g i = g (i + 1)) →
      ∀ i, p ≤ i → i ≤ q → g i = g p := by
    intro g p q h i hi hq
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = p + n := ⟨(i - p).toNat, by omega⟩
    clear hi
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih (by push_cast at hq; omega), h (p + n) (by omega) (by push_cast at hq; omega)]
      congr 1; push_cast; ring
  have zL : L • a = 0 := (T.oa L).2 dvd_rfl
  have a1 : (1 : ℤ) • a = a := one_smul _ _
  have lo := fun p q (hp : 0 < p) (hq : q ≤ L) (h : ∀ i, p ≤ i → i < q → i ≠ j ∧ i ≠ k') =>
    run (fun i => G (i • a)) p q fun i h1 h2 => low i (by omega) (by omega) (h i h1 h2).1
      (h i h1 h2).2
  have hi := fun p q (hp : 0 < p) (hq : q ≤ L) (h : ∀ i, p ≤ i → i < q → i ≠ j ∧ i ≠ k) =>
    run (fun i => G (b + i • a)) p q fun i h1 h2 => high i (by omega) (by omega) (h i h1 h2).1
      (h i h1 h2).2
  rcases h3 with h3 | h3
  · have l1 := lo 1 j one_pos (by omega) fun i _ _ => by omega
    have l2 := lo (j + 1) k' (by omega) (by omega) fun i _ _ => by omega
    have l3 := lo (k' + 1) L (by omega) le_rfl fun i _ _ => by omega
    have u1 := hi 1 k one_pos (by omega) fun i _ _ => by omega
    have u2 := hi (k + 1) j (by omega) (by omega) fun i _ _ => by omega
    have u3 := hi (j + 1) L (by omega) le_rfl fun i _ _ => by omega
    rw [a1] at l1 u1
    refine ⟨fun i i0 iL => ?_, fun i i0 iL => ?_, fun _ => ⟨(l1 j (by omega) le_rfl).symm,
      (l2 k' (by omega) le_rfl).symm, ?_, (u1 k (by omega) le_rfl).symm,
      (u2 j (by omega) le_rfl).symm, ?_⟩, fun _ => by omega⟩
    · rcases le_or_gt i j with h | h
      · exact Or.inl (l1 i (by omega) h)
      rcases le_or_gt i k' with h' | h'
      · exact Or.inr (Or.inl (l2 i (by omega) h'))
      · exact Or.inr (Or.inr (l3 i (by omega) iL))
    · rcases le_or_gt i k with h | h
      · exact Or.inl (u1 i (by omega) h)
      rcases le_or_gt i j with h' | h'
      · exact Or.inr (Or.inr (u2 i (by omega) h'))
      · exact Or.inr (Or.inl (u3 i (by omega) iL))
    · rw [← l3 L (by omega) le_rfl, zL]
    · rw [← u3 L (by omega) le_rfl, zL, add_zero]
  · have l1 := lo 1 k' one_pos (by omega) fun i _ _ => by omega
    have l2 := lo (k' + 1) j (by omega) (by omega) fun i _ _ => by omega
    have l3 := lo (j + 1) L (by omega) le_rfl fun i _ _ => by omega
    have u1 := hi 1 j one_pos (by omega) fun i _ _ => by omega
    have u2 := hi (j + 1) k (by omega) (by omega) fun i _ _ => by omega
    have u3 := hi (k + 1) L (by omega) le_rfl fun i _ _ => by omega
    rw [a1] at l1 u1
    refine ⟨fun i i0 iL => ?_, fun i i0 iL => ?_, fun _ => by omega,
      fun _ => ⟨(l1 k' (by omega) le_rfl).symm, (l2 j (by omega) le_rfl).symm, ?_,
      (u1 j (by omega) le_rfl).symm, (u2 k (by omega) le_rfl).symm, ?_⟩⟩
    · rcases le_or_gt i k' with h | h
      · exact Or.inl (l1 i (by omega) h)
      rcases le_or_gt i j with h' | h'
      · exact Or.inr (Or.inr (l2 i (by omega) h'))
      · exact Or.inr (Or.inl (l3 i (by omega) iL))
    · rcases le_or_gt i j with h | h
      · exact Or.inl (u1 i (by omega) h)
      rcases le_or_gt i k with h' | h'
      · exact Or.inr (Or.inl (u2 i (by omega) h'))
      · exact Or.inr (Or.inr (u3 i (by omega) iL))
    · rw [← l3 L (by omega) le_rfl, zL]
    · rw [← u3 L (by omega) le_rfl, zL, add_zero]

variable (st : Steps a b)
include st

theorem adj_low {i : ℤ} (h0 : 0 < i) (h1 : i < L) (h2 : i ≠ j) (h3 : i ≠ k') :
    (switched a b (three a b u j)).Adj (i • a) ((i + 1) • a) := by
  rw [show (i + 1) • a = i • a + a by module]
  exact adj_left st (T.mem_low h0 h1 h2) (T.mem_low' h0 h1 h3)

theorem adj_high {i : ℤ} (h0 : 0 < i) (h1 : i < L) (h2 : i ≠ j) (h3 : i ≠ k) :
    (switched a b (three a b u j)).Adj (b + i • a) (b + (i + 1) • a) := by
  rw [show b + (i + 1) • a = b + i • a + a by module]
  exact adj_left st (T.mem_high h0 h1 h3) (by rw [add_sub_cancel_left]; exact T.mem_low h0 h1 h2)

/-- The six links. -/
theorem links : (switched a b (three a b u j)).Adj 0 b ∧
    (switched a b (three a b u j)).Adj a (b + a) ∧
    (switched a b (three a b u j)).Adj (j • a) (b + j • a) ∧
    (switched a b (three a b u j)).Adj ((j + 1) • a) (b + (j + 1) • a) ∧
    (switched a b (three a b u j)).Adj (b + k • a) (k' • a) ∧
    (switched a b (three a b u j)).Adj (b + (k + 1) • a) ((k' + 1) • a) := by
  have m1 : (0 : A) ∈ three a b u j := Or.inl rfl
  have m2 : u • b ∈ three a b u j := Or.inr (Or.inl rfl)
  have m3 : j • a ∈ three a b u j := Or.inr (Or.inr rfl)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using adj_right st (x := 0) (Or.inl m1)
  · rw [add_comm b]; exact adj_right st (Or.inr (by rwa [sub_self]))
  · rw [add_comm b]; exact adj_right st (Or.inl m3)
  · rw [add_comm b]
    exact adj_right st (Or.inr (by rwa [show (j + 1) • a - a = j • a by module]))
  · rw [← T.ub, ← T.ub']; exact adj_right st (Or.inl m2)
  · rw [show (k' + 1) • a = b + (k + 1) • a + b by
      rw [add_smul, ← T.ub', T.ub]; module]
    refine adj_right st (Or.inr ?_)
    rwa [show b + (k + 1) • a - a = b + k • a by module, ← T.ub]

theorem connected : (switched a b (three a b u j)).Connected := by
  have hL : 0 < L := T.k0.1.trans T.k0.2
  have sound := fun {x y} (h : (switched a b (three a b u j)).Adj x y) =>
    ConnectedComponent.sound h.reachable
  obtain ⟨c1, c2, c3, c4⟩ := T.arcs (G := (switched a b (three a b u j)).connectedComponentMk)
    (fun i h0 h1 h2 h3 => sound (T.adj_low st h0 h1 h2 h3))
    (fun i h0 h1 h2 h3 => sound (T.adj_high st h0 h1 h2 h3))
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := T.links st
  have l1 := sound l1; have l2 := sound l2; have l3 := sound l3
  have l4 := sound l4; have l5 := sound l5; have l6 := sound l6
  have place : ∀ x ∈ AddSubgroup.zmultiples a, ∃ i : ℤ, 0 < i ∧ i ≤ L ∧ x = i • a := by
    intro x hx
    obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
    have h0 := Int.emod_nonneg (z - 1) hL.ne'
    have h1 := Int.emod_lt_of_pos (z - 1) hL
    refine ⟨(z - 1) % L + 1, by omega, by omega, T.eq_iff.2 ?_⟩
    have := Int.dvd_self_sub_emod (x := z - 1) (m := L)
    convert this using 1; ring
  have all : ∀ x, (switched a b (three a b u j)).connectedComponentMk x =
      (switched a b (three a b u j)).connectedComponentMk a := by
    have six : (switched a b (three a b u j)).connectedComponentMk ((j + 1) • a) =
        (switched a b (three a b u j)).connectedComponentMk a ∧
      (switched a b (three a b u j)).connectedComponentMk ((k' + 1) • a) =
        (switched a b (three a b u j)).connectedComponentMk a ∧
      (switched a b (three a b u j)).connectedComponentMk (b + (j + 1) • a) =
        (switched a b (three a b u j)).connectedComponentMk a ∧
      (switched a b (three a b u j)).connectedComponentMk (b + (k + 1) • a) =
        (switched a b (three a b u j)).connectedComponentMk a := by
      rcases T.hj with h | h
      · obtain ⟨d1, d2, d3, d4, d5, d6⟩ := c3 h.1
        refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
      · obtain ⟨d1, d2, d3, d4, d5, d6⟩ := c4 h.2
        refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
    intro x
    rcases T.ca x with h | h <;> obtain ⟨i, h0, h1, hx⟩ := place _ h
    · rw [hx]; rcases c1 i h0 h1 with h | h | h <;> rw [h]
      exacts [six.1, six.2.1]
    · rw [show x = b + i • a by rw [← hx]; abel]
      rcases c2 i h0 h1 with h | h | h <;> rw [h]
      exacts [l2.symm, six.2.2.1, six.2.2.2]
  exact (connected_iff _).2
    ⟨fun x y => ConnectedComponent.exact ((all x).trans (all y).symm), ⟨0⟩⟩

/-- The places where the links start. -/
def Start (a b : A) (u j : ℤ) (x : A) : Prop :=
  x = 0 ∨ x = a ∨ x = j • a ∨ x = (j + 1) • a ∨ x = u • b ∨ x = u • b + a

omit T st in
theorem adj_start (st : Steps a b) {x : A} (h : Start a b u j x) :
    (switched a b (three a b u j)).Adj x (x + b) := by
  have m1 : (0 : A) ∈ three a b u j := Or.inl rfl
  have m2 : u • b ∈ three a b u j := Or.inr (Or.inl rfl)
  have m3 : j • a ∈ three a b u j := Or.inr (Or.inr rfl)
  refine adj_right st ?_
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl m1
  · exact Or.inr (by rwa [sub_self])
  · exact Or.inl m3
  · exact Or.inr (by rwa [show (j + 1) • a - a = j • a by module])
  · exact Or.inl m2
  · exact Or.inr (by rwa [add_sub_cancel_right])

/-- Two of the links are passed the same way round, if the rest of the ring says so. -/
theorem same {f : ℕ → A} {N : ℕ} (R : IsRun (switched a b (three a b u j)) f N) {p p' : A}
    (h : Start a b u j p) (h' : Start a b u j p') (hne : p ≠ p')
    (ring : ∀ F : A → Prop, (∀ i, 0 < i → i < L → i ≠ j → i ≠ k' → F (i • a) = F ((i + 1) • a)) →
      (∀ i, 0 < i → i < L → i ≠ j → i ≠ k → F (b + i • a) = F (b + (i + 1) • a)) →
      (∀ x, Start a b u j x → x ≠ p → x ≠ p' → F x = F (x + b)) → F (p + b) = F p') :
    (Dir f N p (p + b) ∧ Dir f N p' (p' + b)) ∨ (Dir f N (p + b) p ∧ Dir f N (p' + b) p') := by
  have cross : ∀ {x y z : A}, y - x ∈ AddSubgroup.zmultiples a → s(x, y) ≠ s(z, z + b) := by
    rintro x y z h e
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact T.ba (by simpa using h)
    · exact T.ba (by simpa using neg_mem h)
  have link : ∀ {x z : A}, x ≠ z → s(x, x + b) ≠ s(z, z + b) := by
    rintro x z h e
    rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact h h1
    · rw [h1, add_assoc, add_eq_left] at h2
      exact st.right (by simpa using h2)
  refine R.dir_of_piece (adj_start st h) (adj_start st h') (link hne) fun F hF =>
    iff_of_eq (ring F ?_ ?_ fun x hx h1 h2 =>
      propext (hF _ _ (adj_start st hx) (link h1) (link h2)))
  · intro i h0 h1 h2 h3
    have : (i + 1) • a - i • a ∈ AddSubgroup.zmultiples a :=
      AddSubgroup.mem_zmultiples_iff.2 ⟨1, by module⟩
    exact propext (hF _ _ (T.adj_low st h0 h1 h2 h3) (cross this) (cross this))
  · intro i h0 h1 h2 h3
    have : b + (i + 1) • a - (b + i • a) ∈ AddSubgroup.zmultiples a :=
      AddSubgroup.mem_zmultiples_iff.2 ⟨1, by module⟩
    exact propext (hF _ _ (T.adj_high st h0 h1 h2 h3) (cross this) (cross this))

/-- The step `s` may be `j • a`, `u • b + a` or `u • b - a`. -/
theorem hasCross [Finite A] {φ : A →+ ZMod 2} (hb : φ b = 1)
    (hs : s = j • a ∨ s = u • b + a ∨ s = u • b - a) : HasCross a b s φ := by
  have g1 := T.k0; have g2 := T.k0'; have g3 := T.e0; have g4 := T.e0'
  have g5 := T.hj; have g6 := T.hu
  have c' := T.symm.connected st.symm
  rw [three_comm] at c'
  refine hasCross_of_switched st T.valid (T.connected st) c' fun f N R => ?_
  have two : ∀ z : ZMod 2, z ≠ z + 1 := by decide
  -- it is enough to find a link that `s` moves to a link
  suffices h : ∃ p, (Dir f N p (p + b) ∧ Dir f N (p + s) (p + s + b)) ∨
      (Dir f N (p + b) p ∧ Dir f N (p + s + b) (p + s)) by
    obtain ⟨p, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
    · exact ⟨p, p + b, h1, by rwa [add_right_comm], by rw [map_add, hb]; exact two _⟩
    · exact ⟨p + b, p, h1, by rwa [add_right_comm], by rw [map_add, hb]; exact (two _).symm⟩
  have a1 : (1 : ℤ) • a = a := one_smul _ _
  have hub := T.ub
  have hub' := T.ub'
  have ub1 : u • b + a = b + (k + 1) • a := by rw [hub]; module
  have ub2 : u • b + a + b = (k' + 1) • a := by rw [add_right_comm, hub']; module
  -- the six places are different
  have low : ∀ {i i' : ℤ}, 0 < i → i ≤ L → 0 < i' → i' < L → i ≠ i' → i • a ≠ i' • a := T.ne_of
  have za : (0 : A) ≠ a := fun h => T.ne_zero one_pos (by omega) (by rw [a1, h])
  have zj : (0 : A) ≠ j • a := (T.ne_zero (by omega) (by omega)).symm
  have zj' : (0 : A) ≠ (j + 1) • a := (T.ne_zero (by omega) (by omega)).symm
  have aj : a ≠ j • a := by
    have := low (i := 1) (i' := j) one_pos (by omega) (by omega) (by omega) (by omega)
    rwa [a1] at this
  have aj' : a ≠ (j + 1) • a := by
    have := low (i := 1) (i' := j + 1) one_pos (by omega) (by omega) (by omega) (by omega)
    rwa [a1] at this
  have jj : j • a ≠ (j + 1) • a := low (by omega) (by omega) (by omega) (by omega) (by omega)
  have up : ∀ i : ℤ, u • b ≠ i • a := fun i h => T.notMem k i (by rw [← hub, h])
  have up' : ∀ i : ℤ, u • b + a ≠ i • a := fun i h => T.notMem (k + 1) i (by rw [← ub1, h])
  have uz : u • b ≠ 0 := by simpa using up 0
  have uz' : u • b + a ≠ 0 := by simpa using up' 0
  have ua : u • b ≠ a := by simpa using up 1
  have ua' : u • b + a ≠ a := by simpa using up' 1
  have uu : u • b ≠ u • b + a := fun h => za (left_eq_add.1 h).symm
  have s1 : Start a b u j 0 := Or.inl rfl
  have s2 : Start a b u j a := Or.inr (Or.inl rfl)
  have s3 : Start a b u j (j • a) := Or.inr (Or.inr (Or.inl rfl))
  have s4 : Start a b u j ((j + 1) • a) := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have s5 : Start a b u j (u • b) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have s6 : Start a b u j (u • b + a) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rcases hs with rfl | rfl | rfl
  · refine ⟨0, ?_⟩
    rw [zero_add (j • a)]
    refine T.same st R s1 s3 zj fun F hl hh hF => ?_
    obtain ⟨-, -, c3, c4⟩ := T.arcs hl hh
    have l2 := hF _ s2 za.symm aj
    have l4 := hF _ s4 zj'.symm jj.symm
    have l5 := hF _ s5 uz (up _)
    have l6 := hF _ s6 uz' (up' _)
    rw [hub'] at l5; rw [ub2, ub1] at l6; rw [hub] at l5
    rw [add_comm a] at l2; rw [add_comm _ b] at l4
    rw [zero_add]
    rcases g5 with h | h
    · obtain ⟨d1, d2, d3, d4, d5, d6⟩ := c3 h.1; clear hF; grind
    · obtain ⟨d1, d2, d3, d4, d5, d6⟩ := c4 h.2; clear hF; grind
  · refine ⟨0, ?_⟩
    rw [zero_add (u • b + a)]
    refine T.same st R s1 s6 uz'.symm fun F hl hh hF => ?_
    obtain ⟨-, -, c3, c4⟩ := T.arcs hl hh
    have l2 := hF _ s2 za.symm ua'.symm
    have l3 := hF _ s3 zj.symm (up' _).symm
    have l4 := hF _ s4 zj'.symm (up' _).symm
    have l5 := hF _ s5 uz uu
    rw [hub', hub] at l5
    rw [add_comm a] at l2; rw [add_comm _ b] at l3 l4
    rw [zero_add, ub1]
    rcases g5 with h | h
    · obtain ⟨d1, d2, d3, d4, d5, d6⟩ := c3 h.1; clear hF; grind
    · obtain ⟨d1, d2, d3, d4, d5, d6⟩ := c4 h.2; clear hF; grind
  · refine ⟨a, ?_⟩
    rw [show a + (u • b - a) = u • b by abel]
    refine T.same st R s2 s5 ua.symm fun F hl hh hF => ?_
    obtain ⟨-, -, c3, c4⟩ := T.arcs hl hh
    have l1 := hF _ s1 za uz.symm
    have l3 := hF _ s3 aj.symm (up _).symm
    have l4 := hF _ s4 aj'.symm (up _).symm
    have l6 := hF _ s6 ua' uu.symm
    rw [ub2, ub1] at l6
    rw [zero_add] at l1; rw [add_comm _ b] at l3 l4
    rw [add_comm a, hub]
    rcases g5 with h | h
    · obtain ⟨d1, d2, d3, d4, d5, d6⟩ := c3 h.1; clear hF; grind
    · obtain ⟨d1, d2, d3, d4, d5, d6⟩ := c4 h.2; clear hF; grind

end Three

/-- **The third square.** For each `u` with `u • b` not a multiple of `a`, but for the ends. -/
theorem exists_third_square {L M u : ℤ} (hL : 0 < L) (oa : ∀ z : ℤ, z • a = 0 ↔ L ∣ z)
    (ob : ∀ z : ℤ, z • b = 0 ↔ M ∣ z) (ba : b ∉ AddSubgroup.zmultiples a)
    (ab : a ∉ AddSubgroup.zmultiples b)
    (ca : ∀ x, x ∈ AddSubgroup.zmultiples a ∨ x - b ∈ AddSubgroup.zmultiples a)
    (cb : ∀ x, x ∈ AddSubgroup.zmultiples b ∨ x - a ∈ AddSubgroup.zmultiples b)
    (u0 : 1 < u) (u1 : u + 1 < M) (hu : u • b ∉ AddSubgroup.zmultiples a) :
    ∃ j k k' e e', Three a b L M u j k k' e e' := by
  have hM : 0 < M := by omega
  -- the place of a multiple that is not 0
  have place : ∀ {c : A} {K : ℤ}, 0 < K → (∀ z : ℤ, z • c = 0 ↔ K ∣ z) →
      ∀ x ∈ AddSubgroup.zmultiples c, x ≠ 0 → ∃ i : ℤ, 0 < i ∧ i < K ∧ x = i • c := by
    intro c K hK oc x hx x0
    obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
    have h0 := Int.emod_nonneg z hK.ne'
    have h1 := Int.emod_lt_of_pos z hK
    have h2 : z • c = (z % K) • c := by
      rw [← sub_eq_zero, ← sub_smul, oc]; exact Int.dvd_self_sub_emod
    refine ⟨z % K, lt_of_le_of_ne h0 fun h => x0 ?_, h1, h2⟩
    rw [h2, ← h, zero_smul]
  have uniq : ∀ {i i' : ℤ}, 0 < i → i < M → 0 < i' → i' < M → i • b = i' • b → i = i' := by
    intro i i' h1 h2 h3 h4 h
    rw [← sub_eq_zero, ← sub_smul, ob] at h
    have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  have a2 : a + a ∈ AddSubgroup.zmultiples b := (cb (a + a)).resolve_right (by simpa using ab)
  have b2' : b + b ∈ AddSubgroup.zmultiples a := (ca (b + b)).resolve_right (by simpa using ba)
  have even : ∀ i : ℤ, i • a ∈ AddSubgroup.zmultiples b ↔ i % 2 = 0 := by
    intro i
    have h1 : (i / 2) • (a + a) ∈ AddSubgroup.zmultiples b := zsmul_mem a2 _
    have h2 : i • a = (i / 2) • (a + a) + (i % 2) • a := by
      conv_lhs => rw [← Int.mul_ediv_add_emod i 2]
      module
    rw [h2, AddSubgroup.add_mem_cancel_left _ h1]
    rcases Int.emod_two_eq_zero_or_one i with h | h <;> simp [h, ab]
  have m1 : (u - 1) • b ∈ AddSubgroup.zmultiples a := by
    rw [show (u - 1) • b = u • b - b by module]; exact (ca _).resolve_left hu
  have m2 : (u + 1) • b ∈ AddSubgroup.zmultiples a := by
    rw [show (u + 1) • b = (u - 1) • b + (b + b) by module]; exact add_mem m1 b2'
  have nz : ∀ {i : ℤ}, 0 < i → i < M → i • b ≠ 0 := fun h0 h1 h => by
    have := Int.le_of_dvd h0 ((ob _).1 h); omega
  obtain ⟨k, k0, k1, hk⟩ := place hL oa _ m1 (nz (by omega) (by omega))
  obtain ⟨k', k0', k1', hk'⟩ := place hL oa _ m2 (nz (by omega) (by omega))
  have ek := (even k).1 (hk ▸ AddSubgroup.zsmul_mem_zmultiples b _)
  have ek' := (even k').1 (hk' ▸ AddSubgroup.zsmul_mem_zmultiples b _)
  -- the places of the even multiples of `a` on the multiples of `b`
  have ex : ∀ i : ℤ, ∃ η : ℤ, i % 2 = 0 → 0 < i → i < L →
      0 < η ∧ η < M ∧ i • a = η • b ∧ η ≠ u := by
    intro i
    by_cases h : i % 2 = 0 ∧ 0 < i ∧ i < L
    · obtain ⟨η, h0, h1, h2⟩ := place hM ob _ ((even i).2 h.1) fun h' => by
        have := Int.le_of_dvd h.2.1 ((oa i).1 h'); omega
      exact ⟨η, fun _ _ _ => ⟨h0, h1, h2, fun h' => hu
        (h' ▸ h2 ▸ AddSubgroup.zsmul_mem_zmultiples a i)⟩⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose η hη using ex
  have ηk : η k = u - 1 := by
    obtain ⟨h0, h1, h2, -⟩ := hη k ek k0 k1
    exact uniq h0 h1 (by omega) (by omega) (by rw [← h2, hk])
  have ηk' : η k' = u + 1 := by
    obtain ⟨h0, h1, h2, -⟩ := hη k' ek' k0' k1'
    exact uniq h0 h1 (by omega) (by omega) (by rw [← h2, hk'])
  have pass : ∀ (lo : ℤ) (n : ℕ), ¬ (η lo < u ↔ η (lo + 2 * n) < u) →
      ∃ m : ℕ, m < n ∧ ¬ (η (lo + 2 * m) < u ↔ η (lo + 2 * m + 2) < u) := by
    intro lo n
    induction n with
    | zero => intro h; simp at h
    | succ n ih =>
      intro h
      by_cases h' : η lo < u ↔ η (lo + 2 * n) < u
      · refine ⟨n, by omega, fun h'' => h (h'.trans (h''.trans ?_))⟩
        rw [show lo + 2 * ((n + 1 : ℕ) : ℤ) = lo + 2 * n + 2 by push_cast; ring]
      · obtain ⟨m, hm, h''⟩ := ih h'
        exact ⟨m, by omega, h''⟩
  -- the moment when the place passes `u`
  have main : ∃ j : ℤ, (k < j ∧ j < k' ∨ k' < j ∧ j < k) ∧ j % 2 = 1 ∧
      ¬ (η (j - 1) < u ↔ η (j + 1) < u) := by
    rcases lt_trichotomy k k' with h | h | h
    · obtain ⟨m, hm, h1⟩ := pass k ((k' - k) / 2).toNat (by
        rw [show k + 2 * (((k' - k) / 2).toNat : ℤ) = k' by omega, ηk, ηk']; omega)
      exact ⟨k + 2 * m + 1, by omega, by omega, by
        rwa [add_sub_cancel_right, show k + 2 * m + 1 + 1 = k + 2 * (m : ℤ) + 2 by ring]⟩
    · rw [h, ηk'] at ηk; omega
    · obtain ⟨m, hm, h1⟩ := pass k' ((k - k') / 2).toNat (by
        rw [show k' + 2 * (((k - k') / 2).toNat : ℤ) = k by omega, ηk, ηk']; omega)
      exact ⟨k' + 2 * m + 1, by omega, by omega, by
        rwa [add_sub_cancel_right, show k' + 2 * m + 1 + 1 = k' + 2 * (m : ℤ) + 2 by ring]⟩
  obtain ⟨j, hj, oj, h⟩ := main
  obtain ⟨p0, p1, p2, p3⟩ := hη (j - 1) (by omega) (by omega) (by omega)
  obtain ⟨q0, q1, q2, q3⟩ := hη (j + 1) (by omega) (by omega) (by omega)
  exact ⟨j, k, k', η (j - 1), η (j + 1), ⟨oa, ob, ba, ab, ca, cb, hk, hk', p2, q2, ⟨k0, k1⟩,
    ⟨k0', k1'⟩, ⟨p0, p1⟩, ⟨q0, q1⟩, hj, by omega⟩⟩

/-- **Three steps of index two.** Each of `s`, `a` and `b` alone makes two tours, `b` is not a
multiple of `a`, and the six neighbours are different. -/
theorem isHamiltonDecomposableInto_of_three [Finite A] (st : Steps a b)
    (hs : (AddSubgroup.zmultiples s).index = 2) (ha : (AddSubgroup.zmultiples a).index = 2)
    (hb : (AddSubgroup.zmultiples b).index = 2) (ba : b ∉ AddSubgroup.zmultiples a)
    (hs2 : s + s ≠ 0) (h1 : s ≠ a) (h2 : s ≠ b) (h3 : s + a ≠ 0) (h4 : s + b ≠ 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b}) 3 := by
  classical
  -- subgroups of index two that contain one another are equal
  have eq_of : ∀ {x y : A}, (AddSubgroup.zmultiples x).index = 2 →
      (AddSubgroup.zmultiples y).index = 2 → x ∈ AddSubgroup.zmultiples y →
        AddSubgroup.zmultiples x = AddSubgroup.zmultiples y := by
    intro x y hx hy h
    have le : AddSubgroup.zmultiples x ≤ AddSubgroup.zmultiples y := by
      rwa [AddSubgroup.zmultiples_le]
    have h5 := AddSubgroup.relIndex_mul_index le
    rw [hx, hy] at h5
    exact le_antisymm le (AddSubgroup.relIndex_eq_one.1 (by omega))
  have ab : a ∉ AddSubgroup.zmultiples b := fun h =>
    ba (eq_of ha hb h ▸ AddSubgroup.mem_zmultiples b)
  have sub : ∀ {x y z : A}, (AddSubgroup.zmultiples x).index = 2 → y ∉ AddSubgroup.zmultiples x →
      z ∈ AddSubgroup.zmultiples x ∨ z - y ∈ AddSubgroup.zmultiples x := by
    intro x y z hx hy
    by_cases h : z ∈ AddSubgroup.zmultiples x
    · exact Or.inl h
    · right
      rw [sub_eq_add_neg, AddSubgroup.add_mem_iff_of_index_two hx, neg_mem_iff]
      tauto
  let φ : A →+ ZMod 2 := AddMonoidHom.mk' (fun x => if x ∈ AddSubgroup.zmultiples s then 0 else 1)
    fun x y => by
      have := AddSubgroup.add_mem_iff_of_index_two (a := x) (b := y) hs
      by_cases hx : x ∈ AddSubgroup.zmultiples s <;> by_cases hy : y ∈ AddSubgroup.zmultiples s <;>
        simp [this, hx, hy]
      decide
  have φv : ∀ x, φ x = if x ∈ AddSubgroup.zmultiples s then 0 else 1 := fun _ => rfl
  have order : ∀ x : A, ∀ z : ℤ, z • x = 0 ↔ (addOrderOf x : ℤ) ∣ z := fun x z =>
    addOrderOf_dvd_iff_zsmul_eq_zero.symm
  have pos : ∀ x : A, 0 < (addOrderOf x : ℤ) := fun x => by exact_mod_cast addOrderOf_pos x
  -- a multiple of `y` that is not one of `x`, neither `y` nor `-y`
  have get : ∀ {x y w : A}, Steps x y → (AddSubgroup.zmultiples x).index = 2 →
      (AddSubgroup.zmultiples y).index = 2 → y ∉ AddSubgroup.zmultiples x →
      x ∉ AddSubgroup.zmultiples y → w ∈ AddSubgroup.zmultiples y →
      w ∉ AddSubgroup.zmultiples x → w ≠ y → w + y ≠ 0 →
      ∃ L M u j k k' e e', Three x y L M u j k k' e e' ∧ w = u • y := by
    intro x y w st hx hy yx xy hw hw' w1 w2
    obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hw
    have m0 := pos y
    obtain ⟨u, hu⟩ : ∃ u : ℤ, u = z % addOrderOf y := ⟨_, rfl⟩
    have e0 : 0 ≤ u := hu ▸ Int.emod_nonneg z m0.ne'
    have e1 : u < addOrderOf y := hu ▸ Int.emod_lt_of_pos z m0
    have e2 : z • y = u • y := by
      rw [← sub_eq_zero, ← sub_smul, order, hu]; exact Int.dvd_self_sub_emod
    rw [e2] at hw' w1 w2 ⊢
    have u0 : u ≠ 0 := by rintro rfl; exact hw' (by simp)
    have u1 : u ≠ 1 := by rintro rfl; exact w1 (one_smul _ _)
    have u2 : u + 1 ≠ addOrderOf y := fun h => w2 (by
      rw [show u • y + y = (u + 1) • y by module, h, order])
    obtain ⟨j, k, k', e, e', T⟩ := exists_third_square (pos x) (order x) (order y) yx xy
      (fun _ => sub hx yx) (fun _ => sub hy xy)
      (by omega) (by omega) hw'
    exact ⟨_, _, u, j, k, k', e, e', T, rfl⟩
  have ones : ∀ {x : A}, x ∉ AddSubgroup.zmultiples s → φ x = 1 := fun h => by simp [φv, h]
  have cross : HasCross a b s φ := by
    by_cases sa : s ∈ AddSubgroup.zmultiples a
    · have e := eq_of hs ha sa
      have sb : s ∉ AddSubgroup.zmultiples b := fun h =>
        ab (eq_of hs hb h ▸ e ▸ AddSubgroup.mem_zmultiples a)
      obtain ⟨L, M, u, j, k, k', e1, e2, T, hw⟩ := get st.symm hb ha ab ba sa sb h1 h3
      exact T.symm.hasCross st (ones (by rwa [e])) (Or.inl hw)
    by_cases sb : s ∈ AddSubgroup.zmultiples b
    · have e := eq_of hs hb sb
      obtain ⟨L, M, u, j, k, k', e1, e2, T, hw⟩ := get st ha hb ba ab sb sa h2 h4
      exact (T.symm.hasCross st.symm (ones (by rwa [e])) (Or.inl hw)).symm
    have bs : b ∉ AddSubgroup.zmultiples s := fun h =>
      sb (eq_of hb hs h ▸ AddSubgroup.mem_zmultiples s)
    have m1 : s - a ∈ AddSubgroup.zmultiples b := (sub hb ab).resolve_left sb
    have m2 : s + a ∈ AddSubgroup.zmultiples b := by
      rw [AddSubgroup.add_mem_iff_of_index_two hb]; tauto
    have n1 : s - a ∉ AddSubgroup.zmultiples a := fun h =>
      sa (by simpa using add_mem h (AddSubgroup.mem_zmultiples a))
    have n2 : s + a ∉ AddSubgroup.zmultiples a := fun h =>
      sa (by simpa using sub_mem h (AddSubgroup.mem_zmultiples a))
    by_cases g : s - a ≠ b ∧ s - a + b ≠ 0
    · obtain ⟨L, M, u, j, k, k', e1, e2, T, hw⟩ := get st ha hb ba ab m1 n1 g.1 g.2
      exact T.hasCross st (ones bs) (Or.inr (Or.inl (by rw [← hw]; abel)))
    -- otherwise `s = a ± b`, and `s + a` will do
    have g' : s = a + b ∨ s = a - b := by
      by_cases g1 : s - a = b
      · exact Or.inl (by rw [← g1]; abel)
      · have g2 : s - a + b = 0 := by tauto
        exact Or.inr (by rw [← sub_eq_zero, ← g2]; abel)
    have g3 : s + a ≠ b ∧ s + a + b ≠ 0 := by
      rcases g' with rfl | rfl
      · exact ⟨fun h => st.left (by rw [← sub_eq_zero.2 h]; abel), fun h => hs2 (by
          rw [← h]; abel)⟩
      · exact ⟨fun h => hs2 (by rw [← sub_eq_zero.2 h]; abel), fun h => st.left (by
          rw [← h]; abel)⟩
    obtain ⟨L, M, u, j, k, k', e1, e2, T, hw⟩ := get st ha hb ba ab m2 n2 g3.1 g3.2
    exact T.hasCross st (ones bs) (Or.inr (Or.inr (by rw [← hw]; abel)))
  exact cross.isHamiltonDecomposableInto (by simp [φv]) (fun x hx => by
    by_contra h; rw [ones h] at hx; exact one_ne_zero hx) hs2 h1 h2 h3 h4

end IndexTwo
