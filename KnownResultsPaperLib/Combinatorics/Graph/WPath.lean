module

public import KnownResultsPaperLib.Combinatorics.Graph.FourNeighbours
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.IntervalCases

/-!
# W-paths in the split of a graph with four neighbours

A *W-path* for two steps, one long and one short, is a path of four edges: from its middle, the
long step both ways in one colour, and then the short step back towards the middle in the other
colour (`WAt`). The name and the idea are those of M. Dean, *On Hamilton cycle decomposition of
6-regular circulant graphs*, Graphs Combin. 22 (2006) 331–340, section 2 pp. 332–336: with such a
path the split of a layer can be repeated on many layers and joined (`Layers.lean`).

**`Grid.allW_of_shape`**: the switches of `FourNeighbours.lean` always leave W-paths of all four
types, except when a step has order 3 and the group at most 12 elements. Dean reads the path off
the switches of Fan, Lick and Liu; ours are other switches, so the proof is ours: columns of 7
notes or more have a note far from every switch (`allW_of_ncard`, by counting); short columns with
a long zigzag have one in the zigzag (`test_zigzag`); what is left is a finite table
(`tableOpen_eq`, `tableWrap_eq`, checked by the kernel).
-/

@[expose] public section

namespace ColourSwitch

open SimpleGraph SwitchedTorus

universe u

variable {A : Type u} [AddCommGroup A] {a b : A}

/-- **A W-path** at `z`, for a long step `u` and a short step `v`: the edges from `z` to `z + u`
and `z - u` are in `C`, those from `z + u` to `z + u - v` and from `z - u` to `z - u + v` in `D`. -/
def WAt (C D : SimpleGraph A) (u v z : A) : Prop :=
  C.Adj z (z + u) ∧ C.Adj z (z - u) ∧ D.Adj (z + u) (z + u - v) ∧ D.Adj (z - u) (z - u + v)

/-- A W-path in one order of the two colours or the other. -/
def HasW (C D : SimpleGraph A) (u v : A) : Prop := ∃ z, WAt C D u v z ∨ WAt D C u v z

/-- W-paths of all four types: either step long, and either way round. -/
def AllW (C D : SimpleGraph A) (a b : A) : Prop :=
  HasW C D a b ∧ HasW C D a (-b) ∧ HasW C D b a ∧ HasW C D b (-a)

theorem HasW.symm {C D : SimpleGraph A} {u v : A} (h : HasW C D u v) : HasW D C u v :=
  let ⟨z, h⟩ := h; ⟨z, h.symm⟩

theorem HasW.neg {C D : SimpleGraph A} {u v : A} (h : HasW C D u v) : HasW C D (-u) (-v) := by
  obtain ⟨z, h⟩ := h
  refine ⟨z, ?_⟩
  simp only [WAt, sub_neg_eq_add, ← sub_eq_add_neg] at h ⊢
  tauto

theorem AllW.symm {C D : SimpleGraph A} (h : AllW C D a b) : AllW D C b a :=
  ⟨h.2.2.1.symm, h.2.2.2.symm, h.1.symm, h.2.1.symm⟩

theorem AllW.neg {C D : SimpleGraph A} (h : AllW C D a (-b)) : AllW C D a b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [neg_neg] at h2
  exact ⟨h2, h1, by simpa using h4.neg, by simpa using h3.neg⟩

/-- The edge of step `b` at `x` is in the second colour. -/
theorem adj_left' {S : Set A} (st : Steps a b) {x : A} (h1 : x ∉ S) (h2 : x - a ∉ S) :
    (switched b a S).Adj x (x + b) := adj_left st.symm h1 h2

/-- Few switches leave room for a W-path: some note is far from all of them. -/
theorem hasW_of_ncard [Finite A] (st : Steps a b) {S : Set A} (hS : 6 * S.ncard < Nat.card A) :
    HasW (switched a b S) (switched b a S) a b := by
  obtain ⟨z, hz⟩ : ∃ z, ∀ y ∈ ({0, b, a, a + b, b - a, a + a} : Set A), z - y ∉ S := by
    by_contra! h
    have cov : (Set.univ : Set A) ⊆ ((S ∪ (· + b) '' S) ∪ ((· + a) '' S ∪ (· + (a + b)) '' S)) ∪
        ((· + (b - a)) '' S ∪ (· + (a + a)) '' S) := fun z _ => by
      obtain ⟨y, hy, h'⟩ := h z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      simp only [Set.mem_union, Set.mem_image]
      rcases hy with hy | hy | hy | hy | hy | hy <;> rw [hy] at h'
      · rw [sub_zero] at h'; tauto
      · exact Or.inl (Or.inl (Or.inr ⟨_, h', by abel⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨_, h', by abel⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨_, h', by abel⟩))
      · exact Or.inr (Or.inl ⟨_, h', by abel⟩)
      · exact Or.inr (Or.inr ⟨_, h', by abel⟩)
    have h1 := Set.ncard_le_ncard cov (Set.toFinite _)
    rw [Set.ncard_univ] at h1
    have im : ∀ y : A, ((· + y) '' S).ncard ≤ S.ncard := fun y =>
      Set.ncard_image_le (Set.toFinite _)
    have u1 := fun X Y : Set A => Set.ncard_union_le X Y
    have := im b; have := im a; have := im (a + b); have := im (b - a); have := im (a + a)
    linarith [u1 ((S ∪ (· + b) '' S) ∪ ((· + a) '' S ∪ (· + (a + b)) '' S))
      ((· + (b - a)) '' S ∪ (· + (a + a)) '' S), u1 (S ∪ (· + b) '' S)
      ((· + a) '' S ∪ (· + (a + b)) '' S), u1 S ((· + b) '' S),
      u1 ((· + a) '' S) ((· + (a + b)) '' S), u1 ((· + (b - a)) '' S) ((· + (a + a)) '' S)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] at hz
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hz
  rw [sub_zero] at h1
  refine ⟨z, Or.inl ⟨adj_left st h1 h2, ?_, ?_, ?_⟩⟩
  · have := adj_left st h3 (by rwa [sub_sub])
    rw [sub_add_cancel] at this; exact this.symm
  · have := adj_left' st (x := z + a - b) (by rwa [show z + a - b = z - (b - a) by abel])
      (by rwa [show z + a - b - a = z - b by abel])
    rw [sub_add_cancel] at this; exact this.symm
  · exact adj_left' st h3 (by rwa [sub_sub])

theorem switched_neg (st : Steps a b) (S : Set A) :
    switched a (-b) S = switched a b {x | x + b ∈ S} ∧
      switched (-b) a S = switched b a {x | x + b ∈ S} := by
  constructor
  · ext x y
    rw [switched_adj st, switched_adj st.neg]
    simp only [Set.mem_ofPred_eq, sub_neg_eq_add, sub_add_cancel, ← sub_eq_add_neg]
    rw [show x - a + b = x + b - a by abel, show x - b - a + b = x - a by abel]
    tauto
  · ext x y
    rw [switched_adj st.symm, switched_adj st.neg.symm]
    simp only [Set.mem_ofPred_eq, sub_neg_eq_add, sub_add_cancel, ← sub_eq_add_neg]
    rw [show x - a + b = x + b - a by abel, show x - b - a + b = x - a by abel]
    tauto

theorem allW_of_ncard [Finite A] (st : Steps a b) {S : Set A} (hS : 6 * S.ncard < Nat.card A) :
    AllW (switched a b S) (switched b a S) a b := by
  have half : ∀ {a b : A} {S : Set A}, Steps a b → 6 * S.ncard < Nat.card A →
      HasW (switched a b S) (switched b a S) a (-b) := fun {a b S} st hS => by
    have e := switched_neg st ((· + b) '' S)
    have e' : {x | x + b ∈ (· + b) '' S} = S := by ext x; simp
    rw [e'] at e
    rw [← e.1, ← e.2]
    exact hasW_of_ncard st.neg
      (lt_of_le_of_lt (Nat.mul_le_mul_left 6 (Set.ncard_image_le (Set.toFinite _))) hS)
  exact ⟨hasW_of_ncard st hS, half st hS, (hasW_of_ncard st.symm hS).symm, (half st.symm hS).symm⟩

/-! ### Reading a W-path off the heights of the switches -/

section table

/-- One column to the right. -/
def nx (H : ℕ) (c : ℤ) (x : ℕ × ℤ) : ℕ × ℤ := if x.1 = H then (0, x.2 + c) else (x.1 + 1, x.2)

/-- One column to the left. -/
def pv (H : ℕ) (c : ℤ) (x : ℕ × ℤ) : ℕ × ℤ := if x.1 = 0 then (H, x.2 - c) else (x.1 - 1, x.2)

/-- One note up. -/
def up (x : ℕ × ℤ) : ℕ × ℤ := (x.1, x.2 + 1)

/-- One note down. -/
def dn (x : ℕ × ℤ) : ℕ × ℤ := (x.1, x.2 - 1)

variable (L : ℤ) (H : ℕ) (c : ℤ) (N : ℕ) (w : ℕ → ℤ)

/-- A switched square starts here. -/
def isCorner (x : ℕ × ℤ) : Bool := decide (x.1 < N) && decide ((x.2 - w x.1) % L = 0)

/-- The edge of step `a` up from here has kept its colour. -/
def keepA (x : ℕ × ℤ) : Bool := !isCorner L N w x && !isCorner L N w (pv H c x)

/-- The edge of step `b` to the right from here has kept its colour. -/
def keepB (x : ℕ × ℤ) : Bool := !isCorner L N w x && !isCorner L N w (dn x)

/-- The four tests at `x`, one for each type of W-path. -/
def testW (t : Fin 4) (x : ℕ × ℤ) : Bool :=
  match t with
  | 0 => keepA L H c N w x == keepA L H c N w (dn x) &&
      keepB L N w (pv H c (up x)) == keepA L H c N w x && keepB L N w (dn x) == keepA L H c N w x
  | 1 => keepA L H c N w x == keepA L H c N w (dn x) &&
      keepB L N w (up x) == keepA L H c N w x && keepB L N w (pv H c (dn x)) == keepA L H c N w x
  | 2 => keepB L N w x == keepB L N w (pv H c x) &&
      keepA L H c N w (dn (nx H c x)) == keepB L N w x &&
      keepA L H c N w (pv H c x) == keepB L N w x
  | 3 => keepB L N w x == keepB L N w (pv H c x) &&
      keepA L H c N w (nx H c x) == keepB L N w x &&
      keepA L H c N w (dn (pv H c x)) == keepB L N w x

end table

namespace Grid

variable {L c : ℤ} {H : ℕ} (G : Grid a b L H c)

/-- The note at a place of the table. -/
def pl (a b : A) (x : ℕ × ℤ) : A := place a b x.1 x.2

theorem nx_le {x : ℕ × ℤ} (h : x.1 ≤ H) : (nx H c x).1 ≤ H := by
  rw [nx]; split_ifs <;> simp only <;> omega

theorem pv_le {x : ℕ × ℤ} (h : x.1 ≤ H) : (pv H c x).1 ≤ H := by
  rw [pv]; split_ifs <;> simp only <;> omega

theorem pl_up (x : ℕ × ℤ) : pl a b (up x) = pl a b x + a := (place_add_left _ _).symm

theorem pl_dn (x : ℕ × ℤ) : pl a b (dn x) = pl a b x - a := (place_sub_left _ _).symm

include G

theorem pl_nx (x : ℕ × ℤ) : pl a b (nx H c x) = pl a b x + b := by
  rw [nx]
  split_ifs with h
  · simp only [pl, h]; exact (G.place_wrap _).symm
  · exact (place_add_right _ _).symm

theorem pl_pv (x : ℕ × ℤ) : pl a b (pv H c x) = pl a b x - b := by
  rw [pv]
  split_ifs with h
  · simp only [pl, h]; exact (G.place_zero_sub _).symm
  · obtain ⟨i, j⟩ := x
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero h)
    exact (place_sub_right _ _).symm

variable {N : ℕ} (hN : N ≤ H + 1) {w : ℕ → ℤ} (st : Steps a b)
include hN

theorem isCorner_iff {x : ℕ × ℤ} (hx : x.1 ≤ H) :
    isCorner L N w x = true ↔ pl a b x ∈ corners a b N w := by
  rw [pl, G.mem_corners hN hx, isCorner, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    Int.dvd_iff_emod_eq_zero]

include st

theorem keepA_adj {x : ℕ × ℤ} (hx : x.1 ≤ H) :
    (if keepA L H c N w x then switched a b (corners a b N w) else
      switched b a (corners a b N w)).Adj (pl a b x) (pl a b x + a) := by
  have h1 := G.isCorner_iff hN (w := w) hx
  have h2 := G.isCorner_iff hN (w := w) (pv_le (c := c) hx)
  rw [G.pl_pv] at h2
  split_ifs with h <;> simp only [keepA, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    h1, h2] at h
  · exact adj_left st h.1 h.2
  · exact adj_right st.symm (by tauto)

theorem keepB_adj {x : ℕ × ℤ} (hx : x.1 ≤ H) :
    (if keepB L N w x then switched b a (corners a b N w) else
      switched a b (corners a b N w)).Adj (pl a b x) (pl a b x + b) := by
  have h1 := G.isCorner_iff hN (w := w) hx
  have h2 := G.isCorner_iff hN (w := w) (x := dn x) hx
  rw [pl_dn] at h2
  split_ifs with h <;> simp only [keepB, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    h1, h2] at h
  · exact adj_left st.symm h.1 h.2
  · exact adj_right st (by tauto)

/-- If the four tests succeed somewhere, there are W-paths of all four types. -/
theorem allW_of_test (h : ∀ t, ∃ x : ℕ × ℤ, x.1 ≤ H ∧ testW L H c N w t x = true) :
    AllW (switched a b (corners a b N w)) (switched b a (corners a b N w)) a b := by
  have kA := fun {x} hx => G.keepA_adj hN (w := w) st (x := x) hx
  have kB := fun {x} hx => G.keepB_adj hN (w := w) st (x := x) hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, h⟩ := h 0
    simp only [testW, Bool.and_eq_true, beq_iff_eq] at h
    have e1 := kA hx
    have e2 := kA (x := dn x) hx
    have e3 := kB (x := pv H c (up x)) (pv_le hx)
    have e4 := kB (x := dn x) hx
    rw [← h.1.1, pl_dn, sub_add_cancel] at e2
    rw [h.1.2, G.pl_pv, pl_up, sub_add_cancel] at e3
    rw [h.2, pl_dn] at e4
    refine ⟨pl a b x, ?_⟩
    split_ifs at e1 e2 e3 e4
    · exact Or.inl ⟨e1, e2.symm, e3.symm, e4⟩
    · exact Or.inr ⟨e1, e2.symm, e3.symm, e4⟩
  · obtain ⟨x, hx, h⟩ := h 1
    simp only [testW, Bool.and_eq_true, beq_iff_eq] at h
    have e1 := kA hx
    have e2 := kA (x := dn x) hx
    have e3 := kB (x := up x) hx
    have e4 := kB (x := pv H c (dn x)) (pv_le hx)
    rw [← h.1.1, pl_dn, sub_add_cancel] at e2
    rw [h.1.2, pl_up] at e3
    rw [h.2, G.pl_pv, pl_dn, sub_add_cancel] at e4
    refine ⟨pl a b x, ?_⟩
    simp only [WAt, sub_neg_eq_add, ← sub_eq_add_neg]
    split_ifs at e1 e2 e3 e4
    · exact Or.inl ⟨e1, e2.symm, e3, e4.symm⟩
    · exact Or.inr ⟨e1, e2.symm, e3, e4.symm⟩
  · obtain ⟨x, hx, h⟩ := h 2
    simp only [testW, Bool.and_eq_true, beq_iff_eq] at h
    have e1 := kB hx
    have e2 := kB (x := pv H c x) (pv_le hx)
    have e3 := kA (x := dn (nx H c x)) (nx_le hx)
    have e4 := kA (x := pv H c x) (pv_le hx)
    rw [← h.1.1, G.pl_pv, sub_add_cancel] at e2
    rw [h.1.2, pl_dn, G.pl_nx, sub_add_cancel] at e3
    rw [h.2, G.pl_pv] at e4
    refine ⟨pl a b x, ?_⟩
    split_ifs at e1 e2 e3 e4
    · exact Or.inr ⟨e1, e2.symm, e3.symm, e4⟩
    · exact Or.inl ⟨e1, e2.symm, e3.symm, e4⟩
  · obtain ⟨x, hx, h⟩ := h 3
    simp only [testW, Bool.and_eq_true, beq_iff_eq] at h
    have e1 := kB hx
    have e2 := kB (x := pv H c x) (pv_le hx)
    have e3 := kA (x := nx H c x) (nx_le hx)
    have e4 := kA (x := dn (pv H c x)) (pv_le (x := x) hx)
    rw [← h.1.1, G.pl_pv, sub_add_cancel] at e2
    rw [h.1.2, G.pl_nx] at e3
    rw [h.2, pl_dn, G.pl_pv, sub_add_cancel] at e4
    refine ⟨pl a b x, ?_⟩
    simp only [WAt, sub_neg_eq_add, ← sub_eq_add_neg]
    split_ifs at e1 e2 e3 e4
    · exact Or.inr ⟨e1, e2.symm, e3, e4.symm⟩
    · exact Or.inl ⟨e1, e2.symm, e3, e4.symm⟩

end Grid

/-! ### The tests succeed -/

section tests

variable {L : ℤ} {H : ℕ} {c c' : ℤ} {N : ℕ} {w w' : ℕ → ℤ}

/-- The tests only see the heights and the offset up to multiples of the height `L`. -/
theorem testW_congr (hc : L ∣ c - c') (hw : ∀ i, L ∣ w i - w' i) (t : Fin 4) (x : ℕ × ℤ) :
    testW L H c N w t x = testW L H c' N w' t x := by
  have hC : ∀ {x y : ℕ × ℤ}, x.1 = y.1 ∧ L ∣ x.2 - y.2 →
      isCorner L N w x = isCorner L N w' y := fun {x y} h => by
    have e : L ∣ (x.2 - w x.1) - (y.2 - w' y.1) := by
      rw [h.1, show (x.2 - w y.1) - (y.2 - w' y.1) = (x.2 - y.2) - (w y.1 - w' y.1) by ring]
      exact Int.dvd_sub h.2 (hw _)
    have e' : (x.2 - w x.1) % L = 0 ↔ (y.2 - w' y.1) % L = 0 := by
      rw [← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero]
      exact ⟨fun h' => (Int.dvd_iff_dvd_of_dvd_sub e).1 h', fun h' =>
        (Int.dvd_iff_dvd_of_dvd_sub e).2 h'⟩
    rw [isCorner, isCorner, h.1]
    rw [h.1] at e'
    simp only [e']
  have hp : ∀ {x y : ℕ × ℤ}, x.1 = y.1 ∧ L ∣ x.2 - y.2 →
      (pv H c x).1 = (pv H c' y).1 ∧ L ∣ (pv H c x).2 - (pv H c' y).2 := fun {x y} h => by
    rw [pv, pv, h.1]
    split_ifs
    · exact ⟨rfl, by
        have := Int.dvd_sub h.2 hc
        simp only; convert this using 1; ring⟩
    · exact ⟨rfl, h.2⟩
  have hn : ∀ {x y : ℕ × ℤ}, x.1 = y.1 ∧ L ∣ x.2 - y.2 →
      (nx H c x).1 = (nx H c' y).1 ∧ L ∣ (nx H c x).2 - (nx H c' y).2 := fun {x y} h => by
    rw [nx, nx, h.1]
    split_ifs
    · exact ⟨rfl, by
        have := Int.dvd_add h.2 hc
        simp only; convert this using 1; ring⟩
    · exact ⟨rfl, h.2⟩
  have hu : ∀ {x y : ℕ × ℤ}, x.1 = y.1 ∧ L ∣ x.2 - y.2 →
      (up x).1 = (up y).1 ∧ L ∣ (up x).2 - (up y).2 := fun h => ⟨h.1, by simpa [up] using h.2⟩
  have hd : ∀ {x y : ℕ × ℤ}, x.1 = y.1 ∧ L ∣ x.2 - y.2 →
      (dn x).1 = (dn y).1 ∧ L ∣ (dn x).2 - (dn y).2 := fun h => ⟨h.1, by simpa [dn] using h.2⟩
  have hA : ∀ {x y : ℕ × ℤ}, x.1 = y.1 ∧ L ∣ x.2 - y.2 →
      keepA L H c N w x = keepA L H c' N w' y := fun h => by rw [keepA, keepA, hC h, hC (hp h)]
  have hB : ∀ {x y : ℕ × ℤ}, x.1 = y.1 ∧ L ∣ x.2 - y.2 →
      keepB L N w x = keepB L N w' y := fun h => by rw [keepB, keepB, hC h, hC (hd h)]
  have r : x.1 = x.1 ∧ L ∣ x.2 - x.2 := ⟨rfl, by simp⟩
  fin_cases t <;> simp only [testW]
  · rw [hA r, hA (hd r), hB (hp (hu r)), hB (hd r)]
  · rw [hA r, hA (hd r), hB (hu r), hB (hp (hd r))]
  · rw [hB r, hB (hp r), hA (hd (hn r)), hA (hp r)]
  · rw [hB r, hB (hp r), hA (hn r), hA (hd (hp r))]

set_option linter.unusedSimpArgs false in
/-- A long zigzag at the start is enough. -/
theorem test_zigzag (hL : 3 ≤ L) (hL6 : L ≤ 6) (hN : 6 ≤ N) (hH : 6 ≤ H)
    (hw : ∀ i < 6, w i = (i % 2 : ℕ)) (t : Fin 4) :
    ∃ x : ℕ × ℤ, x.1 ≤ H ∧ testW L H c N w t x = true := by
  have w0 := hw 0 (by omega)
  have w1 := hw 1 (by omega)
  have w2 := hw 2 (by omega)
  have w3 := hw 3 (by omega)
  have w4 := hw 4 (by omega)
  simp only [Nat.zero_mod, Nat.one_mod, Nat.reduceMod, Nat.cast_zero, Nat.cast_one]
    at w0 w1 w2 w3 w4
  have n0 : 0 < N := by omega
  have n1 : 1 < N := by omega
  have n2 : 2 < N := by omega
  have n3 : 3 < N := by omega
  have n4 : 4 < N := by omega
  have h2 : ¬ 2 = H := by omega
  have h3 : ¬ 3 = H := by omega
  fin_cases t
  · refine ⟨(2, 1), by simp only; omega, ?_⟩
    interval_cases L <;>
      simp [testW, keepA, keepB, isCorner, nx, pv, up, dn, w0, w1, w2, w3, n0, n1, n2, n3, h2]
  · refine ⟨(3, 1), by simp only; omega, ?_⟩
    interval_cases L <;>
      simp [testW, keepA, keepB, isCorner, nx, pv, up, dn, w1, w2, w3, w4, n1, n2, n3, n4, h3]
  · refine ⟨(2, 1), by simp only; omega, ?_⟩
    interval_cases L <;>
      simp [testW, keepA, keepB, isCorner, nx, pv, up, dn, w0, w1, w2, w3, n0, n1, n2, n3, h2]
  · refine ⟨(2, 1), by simp only; omega, ?_⟩
    interval_cases L <;>
      simp [testW, keepA, keepB, isCorner, nx, pv, up, dn, w0, w1, w2, w3, n0, n1, n2, n3, h2]

/-- All four tests succeed somewhere in the table. -/
def testAll (L H c N : ℕ) (w : ℕ → ℤ) : Bool :=
  (List.finRange 4).all fun t => (List.range (H + 1)).any fun i => (List.range L).any fun j =>
    testW L H c N w t (i, j)

theorem testAll_spec {L H c N : ℕ} {w : ℕ → ℤ} (h : testAll L H c N w = true) (t : Fin 4) :
    ∃ x : ℕ × ℤ, x.1 ≤ H ∧ testW L H c N w t x = true := by
  simp only [testAll, List.all_eq_true, List.any_eq_true, List.mem_range, List.mem_finRange,
    true_implies] at h
  obtain ⟨i, hi, j, -, h⟩ := h t
  exact ⟨(i, j), by simp only; omega, h⟩

/-- The table behind `test_open`. -/
def tableOpen : Bool :=
  (List.range 7).all fun L => (List.range 3).all fun r => (List.range L).all fun k =>
    (List.range L).all fun c => (List.range 2).all fun e =>
      !decide (3 ≤ L ∧ 1 ≤ k ∧ ((e = 0 ∧ (k = 2 ∨ k + 1 ∣ c ∧ k + 1 ∣ L ∨ (k % 2 = 1 ∧ k ∣ L)) ∨
      (e = 1 ∧ c = 0 ∧ L % 2 = 1 ∧ k + 1 = L)) ∧ ¬ (L = 3 ∧ 2 * r + k + e ≤ 3))) ||
        testAll L (2 * r + k + e) c (2 * r + k + e) (word r)

theorem tableOpen_eq : tableOpen = true := by decide +kernel

/-- Short columns, no switch on the wrap: a finite check. -/
theorem test_open : ∀ L : ℕ, L < 7 → ∀ r : ℕ, r < 3 → ∀ k : ℕ, k < L → ∀ c : ℕ, c < L →
    ∀ e : ℕ, e < 2 → 3 ≤ L → 1 ≤ k →
    (e = 0 ∧ (k = 2 ∨ k + 1 ∣ c ∧ k + 1 ∣ L ∨ (k % 2 = 1 ∧ k ∣ L)) ∨
      (e = 1 ∧ c = 0 ∧ L % 2 = 1 ∧ k + 1 = L)) →
    ¬ (L = 3 ∧ 2 * r + k + e ≤ 3) →
      testAll L (2 * r + k + e) c (2 * r + k + e) (word r) = true := by
  intro L hL r hr k hk c hc e he h1 h2 h3 h4
  have h := tableOpen_eq
  simp only [tableOpen, List.all_eq_true, List.mem_range] at h
  have := h L hL r hr k hk c hc e he
  rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
  exact this.resolve_left fun h => h ⟨h1, h2, h3, h4⟩

/-- The table behind `test_wrap`. -/
def tableWrap : Bool :=
  (List.range 7).all fun L => (List.range 3).all fun r => (List.range L).all fun k =>
    (List.range L).all fun c => (List.range 2).all fun e =>
      !decide (3 ≤ L ∧ 1 ≤ k ∧ ((e = 0 ∧ k = 2 ∨ (e = 1 ∧ k % 2 = 0 ∧ 1 ≤ r ∧ L % 2 = 0)) ∧
      ¬ (L = 3 ∧ 2 * r + k ≤ 3))) ||
        testAll L (2 * r + k) c (2 * r + k + 1)
        (fun i => if i = 2 * r + k then (if e = 0 then 1 - (c : ℤ) else k) else word r i)

theorem tableWrap_eq : tableWrap = true := by decide +kernel

/-- Short columns with a switch on the wrap: a finite check. -/
theorem test_wrap : ∀ L : ℕ, L < 7 → ∀ r : ℕ, r < 3 → ∀ k : ℕ, k < L → ∀ c : ℕ, c < L →
    ∀ e : ℕ, e < 2 → 3 ≤ L → 1 ≤ k →
    (e = 0 ∧ k = 2 ∨ (e = 1 ∧ k % 2 = 0 ∧ 1 ≤ r ∧ L % 2 = 0)) →
    ¬ (L = 3 ∧ 2 * r + k ≤ 3) → testAll L (2 * r + k) c (2 * r + k + 1)
      (fun i => if i = 2 * r + k then (if e = 0 then 1 - (c : ℤ) else k) else word r i) = true := by
  intro L hL r hr k hk c hc e he h1 h2 h3 h4
  have h := tableWrap_eq
  simp only [tableWrap, List.all_eq_true, List.mem_range] at h
  have := h L hL r hr k hk c hc e he
  rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
  exact this.resolve_left fun h => h ⟨h1, h2, h3, h4⟩

end tests

namespace Grid

variable {L c : ℤ} {H : ℕ} (G : Grid a b L H c)
include G

omit G in
theorem ncard_corners_le (N : ℕ) (w : ℕ → ℤ) : (corners a b N w).ncard ≤ N := by
  have : corners a b N w = (fun i => place a b i (w i)) '' (Finset.range N : Set ℕ) := by
    ext x; simp [corners, eq_comm]
  rw [this]
  exact (Set.ncard_image_le (Finset.finite_toSet _)).trans
    (by rw [Set.ncard_coe_finset, Finset.card_range])

theorem mul_le_card [Finite A] (m : ℕ) (hm : (m : ℤ) ≤ L) : m * (H + 1) ≤ Nat.card A := by
  have : Function.Injective fun x : Fin m × Fin (H + 1) => place a b x.2 (x.1 : ℕ) := by
    rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ ⟨⟨j', hj'⟩, ⟨i', hi'⟩⟩ h
    obtain ⟨h1, h2⟩ := G.inj i (by omega) i' (by omega) _ _ h
    simp only at h1 h2
    have : (j : ℤ) - j' = 0 :=
      Int.eq_zero_of_abs_lt_dvd h2 (abs_lt.2 ⟨by omega, by omega⟩)
    ext <;> simp only <;> omega
  have := Nat.card_le_card_of_injective _ this
  simpa [Nat.card_prod] using this

/-- **Every shape has W-paths of all four types**, unless the layer has 3, 6, 9 or 12 notes with
a step of order 3. -/
theorem allW_of_shape [Finite A] (st : Steps a b) (hsm : ¬ (L = 3 ∧ H ≤ 3)) {N : ℕ} {w : ℕ → ℤ}
    (S : Shape L H c N w) :
    AllW (switched a b (corners a b N w)) (switched b a (corners a b N w)) a b := by
  have hL := G.three_le
  have hN : N ≤ H + 1 := by rcases S with S | S | S <;> omega
  have few := ncard_corners_le (a := a) (b := b) N w
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · exact allW_of_ncard st (by have := Nat.card_pos (α := A); omega)
  rcases le_or_gt 7 L with h7 | h7
  · exact allW_of_ncard st (by have := G.mul_le_card 7 h7; omega)
  -- the columns are short
  refine G.allW_of_test hN st fun t => ?_
  obtain ⟨c0, c1, c2⟩ := emod_facts (L := L) (by omega) c
  lift L to ℕ using by omega
  generalize hc' : c % (L : ℤ) = c' at c0 c1 c2
  lift c' to ℕ using c0
  rcases S with S | ⟨rfl, r, k, rfl, hk, hkL, S⟩ | ⟨rfl, r, k, y, rfl, hkL, rfl, S⟩
  · omega
  · by_cases hr : r < 3
    · have key : ∀ e < 2, N = 2 * r + k + e →
          (e = 0 ∧ (k = 2 ∨ k + 1 ∣ c' ∧ k + 1 ∣ L ∨ (k % 2 = 1 ∧ k ∣ L)) ∨
          (e = 1 ∧ c' = 0 ∧ L % 2 = 1 ∧ k + 1 = L)) → ∃ x : ℕ × ℤ, x.1 ≤ N ∧
            testW L N c N (word r) t x = true := by
        rintro e he rfl h
        obtain ⟨x, hx, h⟩ := testAll_spec (test_open L (by omega) r hr k (by omega) c' (by omega)
          e he (by omega) hk h (by omega)) t
        exact ⟨x, hx, by rw [testW_congr (c' := c') (w' := word r) c2 (fun _ => by simp)]; exact h⟩
      rcases S with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
      · refine key 0 (by omega) h1 (Or.inl ⟨rfl, ?_⟩)
        rcases h2 with h2 | h2 | ⟨h2, h3⟩
        · exact Or.inl h2
        · have := Int.dvd_sub h2.1 (h2.2.trans c2)
          rw [sub_sub_cancel] at this
          exact Or.inr (Or.inl ⟨Int.natCast_dvd_natCast.1 this, Int.natCast_dvd_natCast.1 h2.2⟩)
        · exact Or.inr (Or.inr ⟨h2, Int.natCast_dvd_natCast.1 h3⟩)
      · refine key 1 (by omega) h1 (Or.inr ⟨rfl, ?_, by omega, by omega⟩)
        have := Int.dvd_sub h2 c2
        rw [sub_sub_cancel] at this
        exact Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 this) (by omega)
    · refine test_zigzag (by omega) (by omega) (by omega) (by omega) (fun i hi => ?_) t
      rw [word, ite_eq_left (by omega)]
  · by_cases hr : r < 3
    · have key : ∀ e < 2, (e = 0 ∧ k = 2 ∨ (e = 1 ∧ k % 2 = 0 ∧ 1 ≤ r ∧ L % 2 = 0)) →
          (L : ℤ) ∣ y - (if e = 0 then 1 - (c' : ℤ) else k) → 1 ≤ k → ∃ x : ℕ × ℤ,
            x.1 ≤ 2 * r + k ∧ testW L (2 * r + k) c (2 * r + k + 1)
              (fun i => if i = 2 * r + k then y else word r i) t x = true := by
        intro e he h hy hk
        obtain ⟨x, hx, h⟩ := testAll_spec (test_wrap L (by omega) r hr k (by omega) c' (by omega)
          e he (by omega) hk h (by omega)) t
        refine ⟨x, hx, ?_⟩
        rw [testW_congr (c' := c') c2 (fun i => ?_)]
        · exact h
        · split_ifs with h1 h2 <;> simp_all
      rcases S with ⟨rfl, rfl⟩ | ⟨rfl, h1, h2, h3, h4⟩
      · refine key 0 (by omega) (Or.inl ⟨rfl, rfl⟩) ?_ (by omega)
        rw [ite_eq_left rfl, ← Int.dvd_neg]; convert c2 using 1; ring
      · exact key 1 (by omega) (Or.inr ⟨rfl, h2, h3, by omega⟩) (by simp) (by omega)
    · refine test_zigzag (by omega) (by omega) (by omega) (by omega) (fun i hi => ?_) t
      rw [ite_eq_right (by omega), word, ite_eq_left (by omega)]

end Grid

end ColourSwitch
