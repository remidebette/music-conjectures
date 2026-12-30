module

public import MusicConjectures.Paths.BackbiteCrossing
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.Twin

/-!
# Backbites on a necklace of pairs, and two steps that add up to half the octave

A **necklace of `m` pairs** (`Backbite.IsNecklace`) has two vertices at each of `m` places on a
ring; two vertices are joined when their places are neighbours on the ring. The two vertices of a
place are false twins: not joined, and with the same neighbours (`SimpleGraph.IsFalseTwin`, PaperLib;
AI-written, agent-reviewed). **For `m ≥ 3`, backbites link all its Hamiltonian paths**
(`IsNecklace.backbiteLinked`, `backbiteLinked_necklace`).

On `2 m` notes, steps `a` and `b` with `a + b = m` or `a - b = m` give such a necklace as soon as
there is a row through all the notes: the notes `v` and `v + m` are the twins. So backbites link all
rows for these steps (`backbiteLinked_zmod_add_half`), for every even number of notes from 6 on. Up
to multiplying the notes by a unit, these are the steps `1` and `m - 1`.

A backbite and the question come from A. Kazazi, *Connectivity of the reconfiguration graph of
Hamiltonian paths*, arXiv:2610.05068, p. 1. The proof is ours, in two steps. A **climb** is a run of
the path that goes up by one place at each step (`Up`).

* **Every row leads to a climb** (`exists_up`). Among all rows linked to the given one, take one
  with a longest climb, and among those one with as little as possible after it. A longest climb at
  an end of a row is the whole row (`climb_end`, `climb_front`): otherwise a backbite makes it
  longer. If it is inside the row (`not_middle`), the row turns back on both sides of it. Each place
  holds two vertices only, so this decides much of the row: the first vertex is not joined to
  anything after the climb, the climb has four vertices, and what follows it either ends too early
  or holds another climb of four with less after it.
* **Climbs are linked.** A block at the front of a row whose first and last vertices are false
  twins can be turned round (`linked_twin_front`, in every graph). With it the two passes of a climb
  change places from any place on (`linked_swap`, in every graph with such twins), so two
  climbs through the same places are linked (`IsNecklace.linked_same`).
-/

@[expose] public section

namespace Backbite

open List SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Turning a block between twins -/

/-- False twins are joined to the same vertices. -/
theorem twin_adj {x y : V} (h : G.IsFalseTwin x y) (w : V) :
    G.Adj x w ↔ G.Adj y w := by
  obtain ⟨-, h2, h3⟩ := h
  by_cases hx : w = x
  · subst hx
    exact ⟨fun h => absurd h (G.loopless.irrefl _), fun h => absurd h.symm h2⟩
  by_cases hy : w = y
  · subst hy
    exact ⟨fun h => absurd h h2, fun h => absurd h (G.loopless.irrefl _)⟩
  exact h3 w hx hy

/-- **The twin move, at the front of a row.** A block at the front whose first and last vertices
are false twins may be turned round. No closing edge is needed. -/
theorem linked_twin_front {M W : List V} {x y : V} (hl : IsHamPath G (M ++ W))
    (hx : M.head? = some x) (hy : M.getLast? = some y) (h : G.IsFalseTwin x y) :
    Linked G (M ++ W) (M.reverse ++ W) := by
  rcases W with _ | ⟨w, W⟩
  · simpa using Linked.reverse (G := G) M
  · refine linked_front hx rfl ((twin_adj h w).mpr ?_)
    exact (isChain_append.mp hl.2.2).2.2 y hy w rfl

/-! ### Necklaces of pairs -/

/-- A **necklace of `m` pairs**: each vertex `v` has a place `lev v` on a ring of `m` places, each
place holds two vertices, `v` and `tw v`, and two vertices are joined when their places are
neighbours on the ring. -/
structure IsNecklace (m : ℕ) (G : SimpleGraph V) (lev : V → ZMod m) (tw : V → V) : Prop where
  adj : ∀ x y, G.Adj x y ↔ lev y = lev x + 1 ∨ lev x = lev y + 1
  tw_ne : ∀ x, tw x ≠ x
  pair : ∀ x y, lev x = lev y ↔ y = x ∨ y = tw x
  surj : ∀ i, ∃ x, lev x = i

/-- A list of vertices that goes up by one place at each step. -/
def Up {m : ℕ} (lev : V → ZMod m) (l : List V) : Prop :=
  l.IsChain fun x y => lev y = lev x + 1

variable {m : ℕ} {lev : V → ZMod m} {tw : V → V}

/-- Two numbers that differ by less than `m` are different modulo `m`. -/
theorem cast_ne {i j : ℕ} (h1 : i < j) (h2 : j < i + m) : (i : ZMod m) ≠ j := by
  rw [Ne, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' h1.le]
  intro h3
  have := Nat.le_of_dvd (by omega) h3
  omega

/-- Two places that differ by less than the length of the ring. -/
theorem add_ne (a : ZMod m) {i j : ℕ} (h1 : i < j) (h2 : j < i + m) : a + i ≠ a + j :=
  fun h => cast_ne h1 h2 (add_left_cancel h)

/-- Along a climb the place is the first place plus the position. -/
theorem Up.lev_getElem {l : List V} (h : Up lev l) :
    ∀ (i : ℕ) (hi : i < l.length), lev l[i] = lev (l[0]'(by omega)) + i
  | 0, _ => by simp
  | i + 1, hi => by
    rw [isChain_iff_getElem.mp h i hi, h.lev_getElem i (by omega)]
    push_cast; ring

namespace IsNecklace

variable (h : IsNecklace m G lev tw)
include h

/-- No three vertices share a place. -/
theorem three {x y z : V} (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) (h4 : lev x = lev y)
    (h5 : lev x = lev z) : False := by
  rcases (h.pair _ _).mp h4 with e | e
  · exact h1 e.symm
  · rcases (h.pair _ _).mp h5 with e' | e'
    · exact h2 e'.symm
    · exact h3 (e.trans e'.symm)

theorem lev_tw (x : V) : lev (tw x) = lev x := ((h.pair _ _).mpr (Or.inr rfl)).symm

theorem tw_tw (x : V) : tw (tw x) = x := by
  rcases (h.pair (tw x) x).mp (h.lev_tw x) with e | e
  · exact absurd e.symm (h.tw_ne x)
  · exact e.symm

/-- The two vertices of a place are false twins. -/
theorem isFalseTwin (hm : 3 ≤ m) (x : V) : G.IsFalseTwin x (tw x) := by
  refine ⟨(h.tw_ne x).symm, ?_, fun w _ _ => by rw [h.adj, h.adj, h.lev_tw]⟩
  rw [h.adj, h.lev_tw]
  have := add_ne (lev x) (i := 0) (j := 1) (by omega) (by omega)
  simp only [Nat.cast_zero, add_zero, Nat.cast_one] at this
  tauto

/-- A Hamiltonian path has `2 m` vertices. -/
theorem length_eq (hm : 3 ≤ m) {l : List V} (hl : IsHamPath G l) : l.length = 2 * m := by
  classical
  have : NeZero m := ⟨by omega⟩
  choose σ hσ using h.surj
  have hinj : Function.Injective σ := fun i j e => by rw [← hσ i, e, hσ]
  have hp : l ~ (Finset.univ.toList.map σ) ++ (Finset.univ.toList.map (tw ∘ σ)) := by
    refine (perm_ext_iff_of_nodup hl.1 (nodup_append'.mpr ⟨?_, ?_, ?_⟩)).mpr fun v => ?_
    · exact (Finset.nodup_toList _).map hinj
    · refine (Finset.nodup_toList _).map fun i j e => ?_
      have := congrArg lev e
      simpa [h.lev_tw, hσ] using this
    · intro v h1 h2
      obtain ⟨i, -, rfl⟩ := mem_map.mp h1
      obtain ⟨j, -, e⟩ := mem_map.mp h2
      have := congrArg lev e
      simp only [Function.comp, h.lev_tw, hσ] at this
      subst this
      exact h.tw_ne _ e
    · simp only [hl.2.1 v, mem_append, mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
        true_iff, Function.comp]
      rcases (h.pair (σ (lev v)) v).mp (hσ _) with e | e
      · exact Or.inl ⟨_, e.symm⟩
      · exact Or.inr ⟨_, e.symm⟩
  rw [hp.length_eq]
  simp [ZMod.card]; omega

end IsNecklace

/-! ### The longest climb -/

/-- A set of rows closed under backbites. -/
structure Family (G : SimpleGraph V) (C : List V → Prop) : Prop where
  ham : ∀ {l}, C l → IsHamPath G l
  move : ∀ {l l'}, C l → Linked G l l' → C l'

namespace Family

variable {C : List V → Prop} (hC : Family G C)
include hC

theorem rev {l : List V} (h : C l) : C l.reverse := hC.move h (Linked.reverse l)

theorem front {U W : List V} {u w : V} (h : C (U ++ W)) (hu : U.head? = some u)
    (hw : W.head? = some w) (huw : G.Adj u w) : C (U.reverse ++ W) :=
  hC.move h (linked_front hu hw huw)

theorem back {U W : List V} {u w : V} (h : C (U ++ W)) (hu : U.getLast? = some u)
    (hw : W.getLast? = some w) (huw : G.Adj w u) : C (U ++ W.reverse) :=
  hC.move h (linked_back hu hw huw)

end Family

section Climb

variable {C : List V → Prop} {K : ℕ}

/-- No climb inside a row of the family is longer than `K`. -/
def Longest (lev : V → ZMod m) (C : List V → Prop) (K : ℕ) : Prop :=
  ∀ P M Q, C (P ++ M ++ Q) → Up lev M → M.length ≤ K

variable (h : IsNecklace m G lev tw) (hC : Family G C) (hK : Longest lev C K)
include h hC hK

/-- A longest climb at the end of a row is the whole row. -/
theorem climb_end (hm : 3 ≤ m) {P M : List V} (hl : C (P ++ M)) (hM : Up lev M)
    (hMK : M.length = K) (hne : M ≠ []) : P = [] := by
  obtain ⟨q, hq⟩ := exists_last hne
  have hpos : 0 < M.length := length_pos_iff.mpr hne
  obtain ⟨v, hv⟩ := h.surj (lev q + 1)
  have hv' : lev (tw v) = lev q + 1 := by rw [h.lev_tw, hv]
  have key : ∀ v, lev v = lev q + 1 → v ∉ P := by
    intro v hv hP
    obtain ⟨P1, P2, rfl⟩ := append_of_mem hP
    have h1 := hC.back (U := P1 ++ [v]) (W := P2 ++ M) (u := v) (w := q) (by simpa using hl)
      (by simp) (by simp [getLast?_append, hq]) ((h.adj _ _).mpr (Or.inl hv))
    have h2 := hC.rev h1
    have h3 := hK P2 (M ++ [v]) P1.reverse (by simpa using h2) (by
      refine isChain_append.mpr ⟨hM, by simp, fun x hx y hy => ?_⟩
      simp only [hq, Option.mem_def, Option.some.injEq] at hx
      simp only [head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx; subst hy; exact hv)
    simp at h3; omega
  have hham := hC.ham hl
  have hmem : ∀ v, lev v = lev q + 1 → v ∈ M := fun v hv =>
    (mem_append.mp (hham.2.1 v)).resolve_left (key v hv)
  obtain ⟨i, hi, e1⟩ := getElem_of_mem (hmem v hv)
  obtain ⟨j, hj, e2⟩ := getElem_of_mem (hmem _ hv')
  have hqe : lev q = lev M[0] + (M.length - 1 : ℕ) := by
    rw [← hM.lev_getElem _ (by omega)]
    rw [getLast?_eq_getElem?, getElem?_eq_getElem (by omega)] at hq
    rw [Option.some.inj hq]
  have hlast : lev q + (1 : ZMod m) = lev M[0] + ((M.length : ℕ) : ZMod m) := by
    conv_rhs => rw [← Nat.sub_add_cancel hpos]
    rw [hqe]; push_cast; ring
  have a1 : ∀ (i : ℕ) (hi : i < M.length), lev M[i] = lev q + 1 → i + m ≤ M.length := by
    intro i hi e
    by_contra hcon
    rw [hM.lev_getElem _ hi, hlast] at e
    exact add_ne _ hi (by omega) e
  have b1 := a1 i hi (by rw [e1, hv])
  have b2 := a1 j hj (by rw [e2, hv'])
  have hij : i ≠ j := by rintro rfl; exact h.tw_ne v (e2.symm.trans e1)
  have b3 : ∀ i j (hi : i < M.length) (hj : j < M.length), i < j → lev M[i] = lev M[j] →
      i + m ≤ j := by
    intro i j hi hj hlt e
    by_contra hcon
    rw [hM.lev_getElem _ hi, hM.lev_getElem _ hj] at e
    exact add_ne _ hlt (by omega) e
  have b4 : 2 * m ≤ M.length := by
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · have := b3 i j hi hj hlt (by rw [e1, e2, hv, hv']); omega
    · have := b3 j i hj hi hlt (by rw [e1, e2, hv, hv']); omega
  have := h.length_eq hm hham
  rw [length_append] at this
  exact length_eq_zero_iff.mp (by omega)

/-- A longest climb at the front of a row is the whole row. -/
theorem climb_front (hm : 3 ≤ m) {M Q : List V} (hl : C (M ++ Q)) (hM : Up lev M)
    (hMK : M.length = K) (hne : M ≠ []) : Q = [] := by
  by_contra hQ
  -- read the ring the other way
  have h' : IsNecklace m G (fun v => -lev v) tw :=
    ⟨fun x y => by
      rw [h.adj]
      constructor <;> rintro (e | e)
      · exact Or.inr (by rw [e]; ring)
      · exact Or.inl (by rw [e]; ring)
      · exact Or.inr (by linear_combination e)
      · exact Or.inl (by linear_combination e), h.tw_ne,
      fun x y => by rw [neg_inj, h.pair], fun i => by
        obtain ⟨x, hx⟩ := h.surj (-i); exact ⟨x, by rw [hx, neg_neg]⟩⟩
  have up : ∀ l : List V, Up (fun v => -lev v) l ↔ Up lev l.reverse := by
    intro l
    simp only [Up, isChain_reverse]
    refine ⟨fun hc => hc.imp fun x y e => ?_, fun hc => hc.imp fun x y e => ?_⟩
    · linear_combination e
    · rw [e]; ring
  have := climb_end (P := Q.reverse) (M := M.reverse) h' hC
    (fun P M Q hl hu => by
      have := hK Q.reverse M.reverse P.reverse (by simpa using hC.rev hl) ((up _).mp hu)
      simpa using this) hm (by simpa using hC.rev hl) ((up _).mpr (by simpa using hM))
    (by simpa using hMK) (by simpa using hne)
  exact hQ (by simpa using this)

end Climb

/-! ### A longest climb is a whole row -/

/-- A row `P ++ M ++ Q` read by its positions `s 0, s 1, …`, where `M` climbs from the place `a`. -/
structure Pos (lev : V → ZMod m) (a : ZMod m) (P M Q : List V) (s : ℕ → V) : Prop where
  inj : ∀ i j, i < j → j < P.length + M.length + Q.length → s i ≠ s j
  step : ∀ i, i + 1 < P.length + M.length + Q.length →
    lev (s (i + 1)) = lev (s i) + 1 ∨ lev (s i) = lev (s (i + 1)) + 1
  surj : ∀ v, ∃ i, i < P.length + M.length + Q.length ∧ s i = v
  climb : ∀ i, i < M.length → lev (s (P.length + i)) = a + i
  left : ∀ i, i < P.length → P[i]? = some (s i)
  mid : ∀ i, i < M.length → M[i]? = some (s (P.length + i))
  right : ∀ i, i < Q.length → Q[i]? = some (s (P.length + M.length + i))

/-- A row can be read by its positions. -/
theorem exists_pos (h : IsNecklace m G lev tw) {P M Q : List V} {x : V}
    (hl : IsHamPath G (P ++ M ++ Q)) (hM : Up lev M) (hx : M.head? = some x) :
    ∃ s, Pos lev (lev x) P M Q s := by
  have hlen : (P ++ M ++ Q).length = P.length + M.length + Q.length := by
    simp [add_assoc]
  have hs : ∀ i (hi : i < (P ++ M ++ Q).length), (P ++ M ++ Q).getD i x = (P ++ M ++ Q)[i] :=
    fun i hi => by rw [getD_eq_getElem?_getD, getElem?_eq_getElem hi]; rfl
  have hm' : ∀ i, i < M.length →
      M[i]? = some ((P ++ M ++ Q).getD (P.length + i) x) := fun i hi => by
    rw [hs _ (by omega), getElem_append_left (by simp; omega), getElem_append_right (by omega)]
    simp [getElem?_eq_getElem hi]
  refine ⟨fun i => (P ++ M ++ Q).getD i x, ⟨?_, ?_, ?_, ?_, ?_, hm', ?_⟩⟩
  · intro i j hij hj e
    rw [hs _ (by omega), hs _ (by omega)] at e
    exact absurd (hl.1.getElem_inj_iff.mp e) (by omega)
  · intro i hi
    rw [hs _ (by omega), hs _ (by omega), ← h.adj]
    exact isChain_iff_getElem.mp hl.2.2 i (by omega)
  · intro v
    obtain ⟨i, hi, e⟩ := getElem_of_mem (hl.2.1 v)
    exact ⟨i, by omega, by rw [hs _ hi, e]⟩
  · intro i hi
    have h1 := hm' i hi
    rw [getElem?_eq_getElem hi, Option.some.injEq] at h1
    rw [← h1, hM.lev_getElem i hi]
    rw [head?_eq_getElem?, getElem?_eq_getElem (by omega), Option.some.injEq] at hx
    rw [hx]
  · intro i hi
    rw [hs _ (by omega), getElem_append_left (by simp; omega), getElem_append_left hi,
      getElem?_eq_getElem hi]
  · intro i hi
    rw [hs _ (by omega), getElem_append_right (by simp), getElem?_eq_getElem hi]
    simp

section Middle

variable {C : List V → Prop} (h : IsNecklace m G lev tw) (hC : Family G C)
  {M Q : List V} {x : V}

omit hC in
/-- No three positions hold vertices of one place. -/
theorem Pos.three {h : IsNecklace m G lev tw} {a : ZMod m} {P : List V} {s : ℕ → V}
    (hs : Pos lev a P M Q s) {i j k : ℕ}
    (h1 : i < j) (h2 : j < k) (h3 : k < P.length + M.length + Q.length)
    (h4 : lev (s i) = lev (s j)) (h5 : lev (s i) = lev (s k)) : False :=
  h.three (hs.inj i j h1 (by omega)) (hs.inj i k (by omega) h3) (hs.inj j k h2 h3) h4 h5

include h hC

omit h hC in
/-- Both turns next to a longest climb. -/
theorem turns (hK : Longest lev C M.length) (hM : Up lev M) (h2 : 2 ≤ M.length) {P : List V}
    {a : ZMod m} {s : ℕ → V} (hl : C (P ++ M ++ Q)) (hs : Pos lev a P M Q s) :
    (1 ≤ P.length → lev (s (P.length - 1)) = a + (1 : ℕ)) ∧
      (1 ≤ Q.length → lev (s (P.length + M.length)) = a + (M.length - 2 : ℕ)) := by
  constructor
  · intro hP
    have h0 := hs.climb 0 (by omega)
    rcases hs.step (P.length - 1) (by omega) with e | e
    · exfalso
      rw [show P.length - 1 + 1 = P.length + 0 by omega] at e
      have hw := hs.left (P.length - 1) (by omega)
      obtain ⟨P1, w, rfl⟩ : ∃ P1 w, P = P1 ++ [w] :=
        ⟨P.dropLast, P.getLast (by rintro rfl; simp at hP), (dropLast_append_getLast _).symm⟩
      simp only [length_append, length_cons, length_nil, zero_add, Nat.add_sub_cancel,
        getElem?_concat_length, Option.some.injEq] at hw e
      have := hK P1 (w :: M) Q (by simpa using hl) (isChain_cons.mpr ⟨fun y hy => ?_, hM⟩)
      · simp at this
      · have h1 := hs.mid 0 (by omega)
        rw [head?_eq_getElem?, h1, Option.mem_def, Option.some.injEq] at hy
        rw [← hy, hw]
        simpa using e
    · rw [show P.length - 1 + 1 = P.length + 0 by omega, h0] at e
      rw [e]; push_cast; ring
  · intro hQ
    have h0 := hs.climb (M.length - 1) (by omega)
    rcases hs.step (P.length + M.length - 1) (by omega) with e | e
    · exfalso
      rw [show P.length + M.length - 1 + 1 = P.length + M.length + 0 by omega] at e
      have hw := hs.right 0 (by omega)
      obtain ⟨r, Q, rfl⟩ : ∃ r Q', Q = r :: Q' := by
        cases Q with
        | nil => simp at hQ
        | cons r Q => exact ⟨r, Q, rfl⟩
      have := hK P (M ++ [r]) Q (by simpa using hl) (isChain_append.mpr ⟨hM, by simp,
        fun y hy z hz => ?_⟩)
      · simp at this
      · have h1 := hs.mid (M.length - 1) (by omega)
        rw [getLast?_eq_getElem?, h1, Option.mem_def, Option.some.injEq] at hy
        simp only [getElem?_cons_zero, Option.some.injEq] at hw
        simp only [head?_cons, Option.mem_def, Option.some.injEq] at hz
        rw [← hz, ← hy, hw, e]
        congr 3; omega
    · rw [show P.length + M.length - 1 = P.length + (M.length - 1) by omega, h0,
        show P.length + (M.length - 1) + 1 = P.length + M.length by omega] at e
      rw [show M.length - 1 = M.length - 2 + 1 by omega] at e
      push_cast at e
      linear_combination -e

omit h in
/-- The first vertex of `P` is not joined to a vertex of `Q`, when no `Q` is shorter. -/
theorem no_right
    (hQ : ∀ P' Q', C (P' ++ M ++ Q') → Q.length ≤ Q'.length) {P : List V}
    {a : ZMod m} {s : ℕ → V} (hl : C (P ++ M ++ Q)) (hs : Pos lev a P M Q s) (hP : 1 ≤ P.length)
    {j : ℕ} (hj : P.length + M.length ≤ j) (hj' : j < P.length + M.length + Q.length) :
    ¬G.Adj (s 0) (s j) := by
  intro hadj
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hi : i < Q.length := by omega
  have h1 := hs.right i hi
  have h0 := hs.left 0 hP
  have h2 := hC.front (U := P ++ M ++ Q.take i) (W := Q.drop i) (u := s 0)
    (w := s (P.length + M.length + i)) (by simpa using hl)
    (by rw [append_assoc, head?_append, head?_eq_getElem?, h0]; rfl)
    (by rw [head?_drop, h1]) hadj
  have h3 := hC.rev h2
  have h4 := hQ ((Q.drop i).reverse ++ P) (Q.take i) (by simpa using h3)
  simp at h4; omega

/-- **The row before the climb goes round the climb's first pair**: it ends with a vertex at the
climb's first place and one at its second place. -/
theorem before (hK : Longest lev C M.length) (hM : Up lev M) (h4 : 4 ≤ M.length)
    (hKm : M.length ≤ m + 1) (hQ : ∀ P' Q', C (P' ++ M ++ Q') → Q.length ≤ Q'.length)
    (hQ1 : 1 ≤ Q.length) {P : List V}
    {a : ZMod m} {s : ℕ → V} (hl : C (P ++ M ++ Q)) (hs : Pos lev a P M Q s) (hP : 1 ≤ P.length) :
    2 ≤ P.length ∧ lev (s (P.length - 2)) = a := by
  obtain ⟨tl, tr⟩ := turns hK hM (by omega) hl hs
  by_contra hcon
  have key : ∀ i, i + 2 ≤ M.length - 1 → i + 1 ≤ P.length ∧
      ∀ j ≤ i, lev (s (P.length - (j + 1))) = a + (j + 1 : ℕ) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨hP, fun j hj => by obtain rfl : j = 0 := by omega
                                                 exact tl hP⟩
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := h2 i le_rfl
      rcases Nat.eq_or_lt_of_le h1 with e | hlt
      · -- the row starts here
        exfalso
        rw [← e, Nat.sub_self] at h3
        have hv := hs.climb (i + 2) (by omega)
        obtain ⟨j, hj, hjv⟩ := hs.surj (tw (s (P.length + (i + 2))))
        have hlj : lev (s j) = a + (i + 2 : ℕ) := by rw [hjv, h.lev_tw, hv]
        have hne : j ≠ P.length + (i + 2) := by
          rintro rfl; exact h.tw_ne _ hjv.symm
        rcases Nat.lt_or_ge j P.length with h5 | h5
        · have h6 := h2 (P.length - 1 - j) (by omega)
          rw [show P.length - (P.length - 1 - j + 1) = j by omega, hlj] at h6
          exact add_ne a (i := P.length - 1 - j + 1) (j := i + 2) (by omega) (by omega) h6.symm
        rcases Nat.lt_or_ge j (P.length + M.length) with h6 | h6
        · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h5
          have h7 := hs.climb t (by omega)
          rw [hlj] at h7
          rcases Nat.lt_or_gt_of_ne (show t ≠ i + 2 by omega) with h8 | h8
          · exact add_ne a h8 (by omega) h7.symm
          · exact add_ne a h8 (by omega) h7
        · refine no_right hC hQ hl hs hP h6 hj ((h.adj _ _).mpr (Or.inl ?_))
          rw [hlj, h3]; push_cast; ring
      · have h5 : lev (s (P.length - (i + 1 + 1))) = a + (i + 1 + 1 : ℕ) := by
          have h6 := hs.step (P.length - (i + 1 + 1)) (by omega)
          rw [show P.length - (i + 1 + 1) + 1 = P.length - (i + 1) by omega, h3] at h6
          rcases h6 with e | e
          · exfalso
            have e' : lev (s (P.length - (i + 1 + 1))) = a + (i : ℕ) := by
              push_cast at e; linear_combination -e
            rcases i with _ | i
            · exact hcon ⟨by omega, by simpa using e'⟩
            · exact hs.three (h := h) (i := P.length - (i + 1 + 1 + 1))
                (j := P.length - (i + 1)) (k := P.length + (i + 1)) (by omega) (by omega)
                (by omega) (by rw [e', h2 i (by omega)]) (by rw [e', hs.climb _ (by omega)])
          · rw [e]; push_cast; ring
        refine ⟨by omega, fun j hj => ?_⟩
        rcases Nat.lt_or_ge j (i + 1) with h7 | h7
        · exact h2 j (by omega)
        · obtain rfl : j = i + 1 := by omega
          exact h5
  obtain ⟨h1, h2⟩ := key (M.length - 3) (by omega)
  have h3 := h2 _ le_rfl
  rw [show M.length - 3 + 1 = M.length - 2 by omega] at h3 h1
  exact hs.three (h := h) (i := P.length - (M.length - 2)) (j := P.length + (M.length - 2))
    (k := P.length + M.length) (by omega) (by omega) (by omega)
    (by rw [h3, hs.climb _ (by omega)]) (by rw [h3, tr hQ1])

/-- The row does not start at the climb's first place, nor two places above it. -/
theorem first_ne (hm : 3 ≤ m) (hK : Longest lev C M.length) (hM : Up lev M) (h4 : 4 ≤ M.length)
    (hKm : M.length ≤ m + 1) (hQ : ∀ P' Q', C (P' ++ M ++ Q') → Q.length ≤ Q'.length)
    (hQ1 : 1 ≤ Q.length) (hx : M.head? = some x) {P : List V}
    {s : ℕ → V} (hl : C (P ++ M ++ Q)) (hs : Pos lev (lev x) P M Q s)
    (hP : 1 ≤ P.length) : lev (s 0) ≠ lev x ∧ lev (s 0) ≠ lev x + (2 : ℕ) := by
  set a := lev x with ha
  have F : ∀ (P : List V) (s : ℕ → V), C (P ++ M ++ Q) → Pos lev a P M Q s → 1 ≤ P.length →
      lev (s 0) ≠ a := by
    intro P s hl hs hP e
    obtain ⟨h2, hz⟩ := before h hC hK hM h4 hKm hQ hQ1 hl hs hP
    have h0 := hs.climb 0 (by omega)
    simp only [Nat.cast_zero, add_zero] at h0
    rcases Nat.eq_or_lt_of_le h2 with h3 | h3
    · obtain ⟨tl, -⟩ := turns hK hM (by omega) hl hs
      have h1 := tl hP
      -- the two vertices below would both be on the climb
      have low : ∀ v, lev v + 1 = a → ∃ i, i < M.length ∧ s (P.length + i) = v ∧ m ≤ i + 1 := by
        intro v hv
        obtain ⟨j, hj, rfl⟩ := hs.surj v
        rcases Nat.lt_or_ge j P.length with h5 | h5
        · exfalso
          have : j = 0 ∨ j = 1 := by omega
          rcases this with rfl | rfl
          · exact add_ne a (i := 0) (j := 1) (by omega) (by omega)
              (by push_cast; linear_combination -hv + e)
          · rw [show P.length - 1 = 1 by omega] at h1
            rw [h1] at hv
            exact add_ne a (i := 0) (j := 2) (by omega) (by omega)
              (by push_cast at hv ⊢; linear_combination -hv)
        rcases Nat.lt_or_ge j (P.length + M.length) with h6 | h6
        · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h5
          refine ⟨t, by omega, rfl, ?_⟩
          by_contra h7
          rw [hs.climb t (by omega)] at hv
          exact add_ne a (i := 0) (j := t + 1) (by omega) (by omega)
            (by push_cast; linear_combination -hv)
        · exact absurd ((h.adj _ _).mpr (Or.inr (by rw [hv, e]))) (no_right hC hQ hl hs hP h6 hj)
      obtain ⟨v, hv⟩ := h.surj (a - 1)
      obtain ⟨i, hi, e1, hi'⟩ := low v (by rw [hv]; ring)
      obtain ⟨j, hj, e2, hj'⟩ := low (tw v) (by rw [h.lev_tw, hv]; ring)
      have hij : i ≠ j := by rintro rfl; exact h.tw_ne v (e2.symm.trans e1)
      have e3 : a + (i : ZMod m) = a + (j : ZMod m) := by
        rw [← hs.climb i hi, ← hs.climb j hj, e1, e2, h.lev_tw]
      rcases Nat.lt_or_gt_of_ne hij with h8 | h8
      · exact add_ne a h8 (by omega) e3
      · exact add_ne a h8 (by omega) e3.symm
    · exact hs.three (h := h) (i := 0) (j := P.length - 2) (k := P.length + 0) (by omega) (by omega)
        (by omega) (by rw [e, hz]) (by rw [e, add_zero, h0])
  refine ⟨F P s hl hs hP, fun e => ?_⟩
  obtain ⟨h2, hz⟩ := before h hC hK hM h4 hKm hQ hQ1 hl hs hP
  obtain ⟨tl, -⟩ := turns hK hM (by omega) hl hs
  have h1 := tl hP
  have hn := hs.left (P.length - 1) (by omega)
  have hn2 := hs.left (P.length - 2) (by omega)
  have hn0 := hs.left 0 (by omega)
  have hU : (P.take (P.length - 1)).getLast? = some (s (P.length - 2)) := by
    rw [getLast?_take, ite_eq_right (by omega), show P.length - 1 - 1 = P.length - 2 by omega,
      hn2]; rfl
  have h3 := hC.front (U := P.take (P.length - 1)) (W := P.drop (P.length - 1) ++ M ++ Q)
    (u := s 0) (w := s (P.length - 1)) (by
      rw [← append_assoc, ← append_assoc, take_append_drop]; exact hl)
    (by rw [head?_take, ite_eq_right (by omega), head?_eq_getElem?, hn0])
    (by rw [append_assoc, head?_append, head?_drop, hn]; rfl)
    ((h.adj _ _).mpr (Or.inr (by rw [e, h1]; push_cast; ring)))
  have h5 : C ((P.take (P.length - 1)).reverse ++ P.drop (P.length - 1) ++ M ++ Q) := by
    simpa using h3
  obtain ⟨s', hs'⟩ := exists_pos h (hC.ham h5) hM hx
  have hlen : 1 ≤ ((P.take (P.length - 1)).reverse ++ P.drop (P.length - 1)).length := by
    simp; omega
  refine F _ s' h5 hs' hlen ?_
  have h6 := hs'.left 0 hlen
  rw [← head?_eq_getElem?, head?_append, head?_reverse, hU] at h6
  simp only [Option.some_or, Option.some.injEq] at h6
  rw [← h6, hz]

omit h hC in
/-- The vertex at each position. -/
theorem Pos.get {a : ZMod m} {P : List V} {s : ℕ → V} (hs : Pos lev a P M Q s) {i : ℕ}
    (hi : i < P.length + M.length + Q.length) : (P ++ M ++ Q)[i]? = some (s i) := by
  rcases Nat.lt_or_ge i P.length with h1 | h1
  · rw [append_assoc, getElem?_append_left h1, hs.left i h1]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  rcases Nat.lt_or_ge j M.length with h2 | h2
  · rw [append_assoc, getElem?_append_right h1, getElem?_append_left (by omega),
      Nat.add_sub_cancel_left, hs.mid j h2]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2
  rw [getElem?_append_right (by simp), length_append, ← Nat.add_assoc,
    Nat.add_sub_cancel_left, hs.right j (by omega)]

omit h hC in
/-- A climb seen at the positions `i, …, i + L - 1` of a row is a block of it. -/
theorem climb_at {l : List V} {s : ℕ → V} (hs : ∀ i < l.length, l[i]? = some (s i)) {i L : ℕ}
    (hi : i + L ≤ l.length) (hup : ∀ t, t + 1 < L → lev (s (i + t + 1)) = lev (s (i + t)) + 1) :
    ∃ P M Q, l = P ++ M ++ Q ∧ Up lev M ∧ M.length = L ∧ Q.length = l.length - (i + L) := by
  refine ⟨l.take i, (l.drop i).take L, l.drop (i + L), ?_, ?_, by simp; omega, by simp⟩
  · rw [append_assoc, ← drop_drop, take_append_drop, take_append_drop]
  · refine isChain_iff_getElem.mpr fun t ht => ?_
    have h1 : t + 1 < L := by simp at ht; omega
    have e : ∀ j (hj : i + j < l.length), l[i + j] = s (i + j) := fun j hj => by
      have := hs _ hj
      rwa [getElem?_eq_getElem hj, Option.some.injEq] at this
    simp only [getElem_take, getElem_drop]
    rw [e _ (by omega), e _ (by omega), ← hup t h1]; rfl

include hC in
omit h in
/-- No descent is longer than the longest climb. -/
theorem descent_le {K : ℕ} (hK : Longest lev C K) {l : List V} (hl : C l) {s : ℕ → V}
    (hs : ∀ i < l.length, l[i]? = some (s i)) {i L : ℕ} (hi : i + L ≤ l.length)
    (hdown : ∀ t, t + 1 < L → lev (s (i + t)) = lev (s (i + t + 1)) + 1) : L ≤ K := by
  obtain ⟨P, M, Q, e, hM, rfl, -⟩ := climb_at (lev := lev) (l := l.reverse)
    (s := fun j => s (l.length - 1 - j)) (i := l.length - (i + L)) (L := L)
    (fun j hj => by
      rw [length_reverse] at hj
      rw [getElem?_reverse hj, hs _ (by omega)]) (by simp; omega) (fun t ht => by
      have := hdown (L - 2 - t) (by omega)
      rw [show i + (L - 2 - t) = l.length - 1 - (l.length - (i + L) + t + 1) by omega,
        show l.length - 1 - (l.length - (i + L) + t + 1) + 1
          = l.length - 1 - (l.length - (i + L) + t) by omega] at this
      exact this)
  exact hK P M Q (e ▸ hC.rev hl) hM

/-- **A longest climb, with as little as possible after it, is not inside a row.** -/
theorem not_middle (hm : 3 ≤ m) (hK : Longest lev C M.length) (hM : Up lev M)
    (h2 : 2 ≤ M.length)
    (hQ : ∀ P' M' Q', C (P' ++ M' ++ Q') → Up lev M' → M'.length = M.length →
      Q.length ≤ Q'.length) {P : List V} (hl : C (P ++ M ++ Q))
    (hP : 1 ≤ P.length) (hQ1 : 1 ≤ Q.length) : False := by
  obtain ⟨x, hx⟩ := exists_head (l := M) (by rintro rfl; simp at h2)
  obtain ⟨s, hs⟩ := exists_pos h (hC.ham hl) hM hx
  have hN := h.length_eq hm (hC.ham hl)
  have hget : ∀ i < (P ++ M ++ Q).length, (P ++ M ++ Q)[i]? = some (s i) := fun i hi =>
    hs.get (by simp at hi; omega)
  have hN' : P.length + M.length + Q.length = 2 * m := by simp at hN; omega
  obtain ⟨tl, tr⟩ := turns hK hM h2 hl hs
  have tl := tl hP
  have tr := tr hQ1
  have cl := hs.climb
  have st := hs.step
  -- the climb goes round the ring at most once
  have hKm : M.length ≤ m + 1 := by
    by_contra hcon
    exact hs.three (h := h) (i := P.length - 1) (j := P.length + 1) (k := P.length + (1 + m))
      (by omega) (by omega) (by omega) (by rw [tl, cl 1 (by omega)])
      (by rw [tl, cl (1 + m) (by omega)]; simp)
  -- one step up from a place, or one step down
  have around : ∀ (i j c : ℕ), (i = j + 1 ∨ j = i + 1) → i < 2 * m → j < 2 * m →
      lev (s j) = lev x + (c + 1 : ℕ) →
      lev (s i) = lev x + (c : ℕ) ∨ lev (s i) = lev x + (c + 2 : ℕ) := by
    intro i j c hij hi hj e
    rcases hij with rfl | rfl
    · rcases st j (by omega) with e' | e'
      · right; rw [e', e]; push_cast; ring
      · left; rw [e] at e'; push_cast at e'; linear_combination -e'
    · rcases st i (by omega) with e' | e'
      · left; rw [e] at e'; push_cast at e'; linear_combination -e'
      · right; rw [e', e]; push_cast; ring
  rcases Nat.lt_or_ge M.length 4 with h4 | h4
  · rcases (show M.length = 2 ∨ M.length = 3 by omega) with hM2 | hM3
    · rw [hM2] at tr
      have hP1 : P.length = 1 := by
        by_contra hcon
        rcases around (P.length - 2) (P.length - 1) 0 (by omega) (by omega) (by omega)
          (by simpa using tl) with e | e
        · exact hs.three (h := h) (i := P.length - 2) (j := P.length + 0) (k := P.length + M.length)
            (by omega) (by omega) (by omega) (by rw [e, cl 0 (by omega)]) (by rw [e, hM2, tr])
        · have := descent_le hC hK hl hget (i := P.length - 2) (L := 3) (by rw [hN]; omega)
            (fun t ht => by
              rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
              · rw [show P.length - 2 + 0 + 1 = P.length - 1 by omega, tl]
                rw [show P.length - 2 + 0 = P.length - 2 by omega, e]; push_cast; ring
              · rw [show P.length - 2 + 1 + 1 = P.length + 0 by omega, cl 0 (by omega),
                  show P.length - 2 + 1 = P.length - 1 by omega, tl]; push_cast; ring)
          omega
      have hQ1' : Q.length = 1 := by
        by_contra hcon
        rcases st (P.length + M.length) (by omega) with e | e
        · exact hs.three (h := h) (i := P.length - 1) (j := P.length + 1)
            (k := P.length + M.length + 1) (by omega) (by omega) (by omega)
            (by rw [tl, cl 1 (by omega)]) (by rw [tl, e, hM2, tr]; simp)
        · have := descent_le hC hK hl hget (i := P.length + 1) (L := 3) (by rw [hN]; omega)
            (fun t ht => by
              rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
              · rw [show P.length + 1 + 0 + 1 = P.length + M.length by omega, add_zero,
                  cl 1 (by omega), hM2, tr]; push_cast; ring
              · rw [show P.length + 1 + 1 = P.length + M.length by omega]; exact e)
          omega
      omega
    · exact hs.three (h := h) (i := P.length - 1) (j := P.length + 1) (k := P.length + M.length)
        (by omega) (by omega) (by omega) (by rw [tl, cl 1 (by omega)]) (by rw [tl, tr, hM3])
  -- where the row starts and ends
  have hQ' : ∀ P' Q', C (P' ++ M ++ Q') → Q.length ≤ Q'.length := fun P' Q' hl' =>
    hQ P' M Q' hl' hM rfl
  obtain ⟨-, f2⟩ := first_ne h hC hm hK hM h4 hKm hQ' hQ1 hx hl hs hP
  have hend : lev (s (2 * m - 1)) ≠ lev x + (2 : ℕ) := by
    intro e
    have h1 := hs.left (P.length - 1) (by omega)
    have h3 := hs.right (Q.length - 1) (by omega)
    rw [show P.length + M.length + (Q.length - 1) = 2 * m - 1 by omega] at h3
    have h5 := hC.back (U := P) (W := M ++ Q) (u := s (P.length - 1)) (w := s (2 * m - 1))
      (by simpa using hl) (by rw [getLast?_eq_getElem?, h1])
      (by rw [getLast?_append, getLast?_eq_getElem?, h3]; rfl)
      ((h.adj _ _).mpr (Or.inr (by rw [e, tl]; push_cast; ring)))
    have h6 := climb_front (M := M) (Q := Q ++ P.reverse) h hC hK hm (by simpa using hC.rev h5)
      hM rfl (by rintro rfl; simp at h2)
    have h7 := congrArg List.length h6
    simp only [length_append, length_reverse, length_nil] at h7; omega
  rcases Nat.lt_or_ge M.length 5 with h5 | h5
  swap
  · -- the twin of the climb's third vertex has no two neighbours left
    obtain ⟨j, hj, hjv⟩ := hs.surj (tw (s (P.length + 2)))
    have hlj : lev (s j) = lev x + (1 + 1 : ℕ) := by rw [hjv, h.lev_tw, cl 2 (by omega)]
    have hj2 : j ≠ P.length + 2 := by rintro rfl; exact h.tw_ne _ hjv.symm
    have hj0 : j ≠ 0 := by rintro rfl; exact f2 hlj
    have hj1 : j ≠ 2 * m - 1 := by rintro rfl; exact hend hlj
    have hjP : j ≠ P.length + 0 := by
      rintro rfl
      rw [cl 0 (by omega)] at hlj
      exact add_ne _ (i := 0) (j := 1 + 1) (by omega) (by omega) hlj
    have hj4 : j ≠ P.length + 4 := by
      rintro rfl
      rw [cl 4 (by omega)] at hlj
      exact add_ne _ (i := 1 + 1) (j := 4) (by omega) (by omega) hlj.symm
    have hjz : j + 2 ≠ P.length := by
      intro e
      obtain ⟨-, hz⟩ := before h hC hK hM h4 hKm hQ' hQ1 hl hs hP
      rw [show P.length - 2 = j by omega, hlj] at hz
      exact add_ne (lev x) (i := 0) (j := 1 + 1) (by omega) (by omega)
        (by rw [hz]; simp)
    have nb : ∀ i, (i = j + 1 ∨ j = i + 1) → i ≠ P.length + 3 ∧ lev (s i) = lev x + (3 : ℕ) := by
      intro i hi
      refine ⟨by omega, ?_⟩
      rcases around i j 1 hi (by omega) (by omega) hlj with e | e
      · exfalso
        have e1 := cl 1 (by omega)
        rcases Nat.lt_trichotomy i (P.length - 1) with h6 | h6 | h6
        · exact hs.three (h := h) (i := i) (j := P.length - 1) (k := P.length + 1) h6 (by omega)
            (by omega) (by rw [e, tl]) (by rw [e, e1])
        · omega
        rcases Nat.lt_trichotomy i (P.length + 1) with h7 | h7 | h7
        · exact hs.three (h := h) (i := P.length - 1) (j := i) (k := P.length + 1) h6 h7
            (by omega) (by rw [e, tl]) (by rw [tl, e1])
        · omega
        · exact hs.three (h := h) (i := P.length - 1) (j := P.length + 1) (k := i) (by omega) h7
            (by omega) (by rw [tl, e1]) (by rw [e, tl])
      · exact e
    obtain ⟨n1, l1⟩ := nb (j - 1) (by omega)
    obtain ⟨n2, l2⟩ := nb (j + 1) (by omega)
    have l3 := cl 3 (by omega)
    rcases Nat.lt_or_ge (j - 1) (P.length + 3) with h6 | h6
    · rcases Nat.lt_or_ge (j + 1) (P.length + 3) with h7 | h7
      · exact hs.three (h := h) (i := j - 1) (j := j + 1) (k := P.length + 3) (by omega) h7
          (by omega) (by rw [l1, l2]) (by rw [l1, l3])
      · exact hs.three (h := h) (i := j - 1) (j := P.length + 3) (k := j + 1) h6 (by omega)
          (by omega) (by rw [l1, l3]) (by rw [l1, l2])
    · exact hs.three (h := h) (i := P.length + 3) (j := j - 1) (k := j + 1) (by omega) (by omega)
        (by omega) (by rw [l1, l3]) (by rw [l3, l2])
  -- a climb of four: follow the row after it
  have hM4 : M.length = 4 := by omega
  rw [hM4] at tr
  have q1 : Q.length ≠ 1 := fun e => hend (by
    rw [show 2 * m - 1 = P.length + 4 by omega, tr])
  have r1 : lev (s (P.length + 5)) = lev x + (3 : ℕ) := by
    rcases around (P.length + 5) (P.length + 4) 1 (by omega) (by omega) (by omega) tr with e | e
    · exact (hs.three (h := h) (i := P.length - 1) (j := P.length + 1) (k := P.length + 5)
        (by omega) (by omega) (by omega) (by rw [tl, cl 1 (by omega)]) (by rw [tl, e])).elim
    · exact e
  rcases Nat.eq_or_lt_of_le (show 2 ≤ Q.length by omega) with hQ2 | hQ2
  · -- the row ends next to the climb: then both vertices of the place above miss a neighbour
    have side : ∀ v, lev v = lev x + (4 : ℕ) → ∃ j, 1 ≤ j ∧ j + 1 < 2 * m ∧ s j = v ∧
        lev (s (j - 1)) = lev x + (5 : ℕ) ∧ lev (s (j + 1)) = lev x + (5 : ℕ) := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := hs.surj v
      have hj0 : j ≠ 0 := by
        rintro rfl
        exact no_right hC hQ' hl hs hP (j := P.length + 5) (by omega) (by omega)
          ((h.adj _ _).mpr (Or.inr (by rw [hv, r1]; push_cast; ring)))
      have ne : ∀ i c : ℕ, c = 2 ∨ c = 3 → lev (s i) = lev x + (c : ℕ) → j ≠ i := by
        rintro i c hc e rfl
        rw [hv] at e
        exact add_ne (lev x) (i := c) (j := 4) (by omega) (by omega) e.symm
      have n1 := ne _ 2 (by omega) (cl 2 (by omega))
      have n2 := ne _ 2 (by omega) tr
      have n3 := ne _ 3 (by omega) r1
      have n4 := ne _ 3 (by omega) (cl 3 (by omega))
      have nb : ∀ i, (i = j + 1 ∨ j = i + 1) → i < 2 * m → lev (s i) = lev x + (5 : ℕ) := by
        intro i hi hi'
        rcases around i j 3 hi hi' (by omega) hv with e | e
        · exfalso
          have l3 := cl 3 (by omega)
          rcases Nat.lt_or_ge i (P.length + 3) with h6 | h6
          · exact hs.three (h := h) (i := i) (j := P.length + 3) (k := P.length + 5) h6 (by omega)
              (by omega) (by rw [e, l3]) (by rw [e, r1])
          · omega
        · exact e
      exact ⟨j, by omega, by omega, rfl, nb _ (by omega) (by omega), nb _ (by omega) (by omega)⟩
    obtain ⟨v, hv⟩ := h.surj (lev x + (4 : ℕ))
    obtain ⟨i, i1, i2, i3, i4, i5⟩ := side v hv
    obtain ⟨j, j1, j2, j3, j4, j5⟩ := side (tw v) (by rw [h.lev_tw, hv])
    have hij : i ≠ j := by rintro rfl; exact h.tw_ne v (j3.symm.trans i3)
    rcases Nat.lt_or_gt_of_ne hij with h6 | h6
    · exact hs.three (h := h) (i := i - 1) (j := i + 1) (k := j + 1) (by omega) (by omega)
        (by omega) (by rw [i4, i5]) (by rw [i4, j5])
    · exact hs.three (h := h) (i := j - 1) (j := j + 1) (k := i + 1) (by omega) (by omega)
        (by omega) (by rw [j4, j5]) (by rw [j4, i5])
  have r2 : lev (s (P.length + 6)) = lev x + (4 : ℕ) := by
    rcases around (P.length + 6) (P.length + 5) 2 (by omega) (by omega) (by omega) r1 with e | e
    · exact (hs.three (h := h) (i := P.length + 2) (j := P.length + 4) (k := P.length + 6)
        (by omega) (by omega) (by omega) (by rw [tr, cl 2 (by omega)])
        (by rw [e, cl 2 (by omega)])).elim
    · exact e
  rcases Nat.eq_or_lt_of_le (show 3 ≤ Q.length by omega) with hQ3 | hQ3
  · have h1 := hs.mid 3 (by omega)
    have h3 := hs.right 2 (by omega)
    rw [show P.length + M.length + 2 = P.length + 6 by omega] at h3
    have hlast : M.getLast? = some (s (P.length + 3)) := by
      rw [getLast?_eq_getElem?, hM4, h1]
    have hQl : Q.getLast? = some (s (P.length + 6)) := by
      rw [getLast?_eq_getElem?, ← hQ3, h3]
    have h5 := hC.back (U := P ++ M) (W := Q) (u := s (P.length + 3)) (w := s (P.length + 6)) hl
      (by rw [getLast?_append, hlast]; rfl) hQl
      ((h.adj _ _).mpr (Or.inr (by rw [r2, cl 3 (by omega)]; push_cast; ring)))
    obtain ⟨Q0, z, rfl⟩ : ∃ Q0 z, Q = Q0 ++ [z] :=
      ⟨Q.dropLast, Q.getLast (by rintro rfl; simp at hQ1), (dropLast_append_getLast _).symm⟩
    have hz : z = s (P.length + 6) := by simpa using hQl
    have h7 := hK P (M ++ [z]) Q0.reverse (by simpa using h5)
      (isChain_append.mpr ⟨hM, by simp, fun y hy w hw => by
        simp only [hlast, Option.mem_def, Option.some.injEq] at hy
        simp only [head?_cons, Option.mem_def, Option.some.injEq] at hw
        rw [← hy, ← hw, hz, r2, cl 3 (by omega)]; push_cast; ring⟩)
    simp at h7
  have r3 : lev (s (P.length + 7)) = lev x + (5 : ℕ) := by
    rcases around (P.length + 7) (P.length + 6) 3 (by omega) (by omega) (by omega) r2 with e | e
    · exact (hs.three (h := h) (i := P.length + 3) (j := P.length + 5) (k := P.length + 7)
        (by omega) (by omega) (by omega) (by rw [r1, cl 3 (by omega)])
        (by rw [e, cl 3 (by omega)])).elim
    · exact e
  obtain ⟨P', M', Q', e, hM', hL, hQl⟩ := climb_at (lev := lev) hget (i := P.length + 4) (L := 4)
    (by rw [hN]; omega) (fun t ht => by
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · rw [show P.length + 4 + 0 + 1 = P.length + 5 by omega, r1, add_zero, tr]
        push_cast; ring
      · rw [show P.length + 4 + 1 + 1 = P.length + 6 by omega, r2,
          show P.length + 4 + 1 = P.length + 5 by omega, r1]; push_cast; ring
      · rw [show P.length + 4 + 2 + 1 = P.length + 7 by omega, r3,
          show P.length + 4 + 2 = P.length + 6 by omega, r2]; push_cast; ring)
  have := hQ P' M' Q' (e ▸ hl) hM' (by omega)
  rw [hN] at hQl
  omega

end Middle

/-- **Every row leads to a climb.** -/
theorem exists_up (h : IsNecklace m G lev tw) (hm : 3 ≤ m) {l : List V} (hl : IsHamPath G l) :
    ∃ l', Linked G l l' ∧ Up lev l' := by
  classical
  have hC : Family G (Linked G l) := ⟨fun hc => hc.isHamPath hl, fun a b => a.trans b⟩
  -- a longest climb
  let S : ℕ → Prop := fun k => ∃ P M Q, Linked G l (P ++ M ++ Q) ∧ Up lev M ∧ M.length = k
  have hb : ∀ k, S k → k ≤ 2 * m := by
    rintro k ⟨P, M, Q, h1, -, rfl⟩
    have := h.length_eq hm (hC.ham h1)
    simp at this; omega
  have h0 : S 0 := ⟨[], [], l, Relation.ReflTransGen.refl, by simp [Up], rfl⟩
  have hS := Nat.findGreatest_spec (P := S) (n := 2 * m) (Nat.zero_le _) h0
  have hmax : ∀ k, S k → k ≤ Nat.findGreatest S (2 * m) := fun k hk =>
    Nat.le_findGreatest (hb k hk) hk
  set K := Nat.findGreatest S (2 * m)
  have hK : Longest lev (Linked G l) K := fun P M Q h1 h2 => hmax _ ⟨P, M, Q, h1, h2, rfl⟩
  have hK2 : 2 ≤ K := by
    have hlen := h.length_eq hm hl
    obtain ⟨x, y, l0, rfl⟩ : ∃ x y l0, l = x :: y :: l0 := by
      match l, hlen with
      | [], hlen => simp at hlen; omega
      | [_], hlen => simp at hlen; omega
      | x :: y :: l0, _ => exact ⟨x, y, l0, rfl⟩
    rcases (h.adj x y).mp (isChain_cons_cons.mp hl.2.2).1 with e | e
    · exact hmax 2 ⟨[], [x, y], l0, Relation.ReflTransGen.refl,
        by simp [Up, e], rfl⟩
    · exact hmax 2 ⟨l0.reverse, [y, x], [],
        by simpa using Linked.reverse (G := G) (x :: y :: l0), by simp [Up, e], rfl⟩
  -- with as little as possible after it
  have hR : ∃ r P M Q, Linked G l (P ++ M ++ Q) ∧ Up lev M ∧ M.length = K ∧ Q.length = r := by
    obtain ⟨P, M, Q, h1, h2, h3⟩ := hS
    exact ⟨_, P, M, Q, h1, h2, h3, rfl⟩
  obtain ⟨P, M, Q, h1, h2, h3, h4⟩ := Nat.find_spec hR
  have hmin := fun r => Nat.find_min' hR (m := r)
  rw [← h4] at hmin
  have hne : M ≠ [] := by rintro rfl; simp at h3; omega
  rcases P with _ | ⟨p, P⟩
  · obtain rfl := climb_front h hC hK hm (by simpa using h1) h2 h3 hne
    exact ⟨M, by simpa using h1, h2⟩
  rcases Q with _ | ⟨q, Q⟩
  · exact absurd (climb_end (P := p :: P) h hC hK hm (by simpa using h1) h2 h3 hne) (by simp)
  refine (not_middle h hC hm (h3 ▸ hK) h2 (by omega) ?_ h1 (by simp) (by simp)).elim
  intro P' M' Q' h5 h6 h7
  exact hmin _ ⟨P', M', Q', h5, h6, h7.trans h3, rfl⟩

/-! ### Two climbs -/

/-- **Changing the upper part of a climb** `Y ++ Z ++ Y' ++ Z'` (`Y'`, `Z'` the twins of `Y`, `Z`):
`Z` and `Z'` change places. Three turns of blocks between twins and two turns of closed rows. -/
theorem linked_swap {t : V → V} (ht : ∀ x, t (t x) = x) (hf : ∀ x, G.IsFalseTwin x (t x))
    {x : V} {Y Z : List V} (hZ : Z ≠ []) (hl : IsHamPath G ((x :: Y ++ Z) ++ (x :: Y ++ Z).map t)) :
    Linked G ((x :: Y ++ Z) ++ (x :: Y ++ Z).map t)
      ((x :: Y ++ Z.map t) ++ (x :: Y ++ Z.map t).map t) := by
  obtain ⟨z, hz⟩ := exists_head hZ
  obtain ⟨y, hy⟩ := exists_last hZ
  have adj : ∀ u v, G.Adj (t u) v ↔ G.Adj u v := fun u v => (twin_adj (hf u) v).symm
  have adj' : ∀ u v, G.Adj u (t v) ↔ G.Adj u v := fun u v => by
    rw [G.adj_comm, adj, G.adj_comm]
  have htt : (Z.map t).map t = Z := by simp [Function.comp_def, ht]
  -- the last vertex of a list `x :: Y` or of its twin
  have hzx : G.Adj z ((x :: Y).getLast (by simp)) := by
    have h1 : (x :: Y ++ Z).IsChain G.Adj := (isChain_append.mp hl.2.2).1
    exact ((isChain_append.mp h1).2.2 _ (getLast?_eq_getLast_of_ne_nil (by simp)) z hz).symm
  have hyx : G.Adj x y := by
    have h1 := (isChain_append.mp hl.2.2).2.2 y
      (by simp [getLast?_cons, getLast?_append, hy]) (t x) (by simp)
    rw [adj'] at h1
    exact h1.symm
  set Y' := Y.map t with hY'
  set Z' := Z.map t with hZ'
  have hz' : Z'.head? = some (t z) := by simp [hZ', hz]
  have hy' : Z'.getLast? = some (t y) := by simp [hZ', hy]
  -- turn the block from `x` to its twin
  have s1 : Linked G ((x :: Y ++ Z) ++ (x :: Y ++ Z).map t)
      ((t x :: Z.reverse ++ Y.reverse ++ [x] ++ Y') ++ Z') := by
    have := linked_twin_front (G := G) (M := x :: Y ++ Z ++ [t x]) (W := Y' ++ Z') (x := x)
      (y := t x) (by simpa [hY', hZ'] using hl) (by simp)
      (by simp [getLast?_cons, getLast?_append]) (hf x)
    simpa [hY', hZ'] using this
  have a1 := s1.isHamPath hl
  have s2 := linked_rot a1 (x := t x) (y := t y) (by simp)
    (by simp [getLast?_cons, getLast?_append, hy'])
    (by rw [adj, adj']; exact hyx)
  have a2 := s2.isHamPath a1
  -- turn the block from the twin of `z` to `z`
  have s3 : Linked G (Z' ++ (t x :: Z.reverse ++ Y.reverse ++ [x] ++ Y'))
      (Z ++ (t x :: Z'.reverse ++ Y.reverse ++ [x] ++ Y')) := by
    have := linked_twin_front (G := G) (M := Z' ++ [t x] ++ Z.reverse)
      (W := Y.reverse ++ [x] ++ Y') (x := t z) (y := z) (by simpa using a2)
      (by simp [head?_append, hz']) (by simp [getLast?_cons, getLast?_append, hz])
      (by have := hf (t z); rwa [ht] at this)
    simpa using this
  have a3 := s3.isHamPath a2
  have hlast : (t x :: Z'.reverse ++ Y.reverse ++ [x] ++ Y').getLast? =
      some (if Y = [] then x else t ((x :: Y).getLast (by simp))) := by
    rcases eq_nil_or_concat Y with e | ⟨Y0, w, e⟩
    · simp [hY', e, getLast?_cons, getLast?_append]
    · simp [hY', e, getLast?_cons, getLast?_append]
  have s4 := linked_rot a3 (x := z) (by simp [head?_append, hz])
    (by rw [getLast?_append, hlast]; rfl) (by
      split_ifs with e
      · subst e; simpa using hzx
      · rw [adj']; exact hzx)
  have a4 := s4.isHamPath a3
  have s5 : Linked G ((t x :: Z'.reverse ++ Y.reverse ++ [x] ++ Y') ++ Z)
      ((x :: Y ++ Z') ++ (x :: Y ++ Z').map t) := by
    have := linked_twin_front (G := G) (M := t x :: Z'.reverse ++ Y.reverse ++ [x])
      (W := Y' ++ Z) (x := t x) (y := x) (by simpa using a4) (by simp)
      (by simp [getLast?_cons, getLast?_append])
      (by have := hf (t x); rwa [ht] at this)
    have e : (x :: Y ++ Z').map t = t x :: (Y' ++ Z) := by
      rw [map_append, hZ', htt]; simp [hY']
    rw [e]
    simpa using this
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

namespace IsNecklace

/-- A closed climb of `2 m` vertices goes twice round, the second time through the twins. -/
theorem up_eq (h : IsNecklace m G lev tw) (hm : 3 ≤ m) {l : List V} (hl : IsHamPath G l)
    (hu : Up lev l) : l = l.take m ++ (l.take m).map tw := by
  have hlen := h.length_eq hm hl
  refine ext_getElem (by simp; omega) fun i h1 h2 => ?_
  rcases Nat.lt_or_ge i m with h3 | h3
  · rw [getElem_append_left (by simp; omega), getElem_take]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h3
    have hmin : min m l.length = m := by omega
    rw [getElem_append_right (by simp)]
    simp only [length_take, hmin, Nat.add_sub_cancel_left, getElem_map, getElem_take]
    refine ((h.pair _ _).mp ?_).resolve_left fun e => ?_
    · rw [hu.lev_getElem _ h1, hu.lev_getElem j (by omega)]; simp
    · have := hl.1.getElem_inj_iff.mp e; omega

/-- A climb through all vertices is closed: its ends are joined. -/
theorem up_closed (h : IsNecklace m G lev tw) (hm : 3 ≤ m) {l : List V} (hl : IsHamPath G l)
    (hu : Up lev l) {x y : V} (hx : l.head? = some x) (hy : l.getLast? = some y) :
    lev x = lev y + 1 := by
  have hlen := h.length_eq hm hl
  rw [head?_eq_getElem?, getElem?_eq_getElem (by omega), Option.some.injEq] at hx
  rw [getLast?_eq_getElem?, getElem?_eq_getElem (by omega), Option.some.injEq] at hy
  have h1 : ((l.length : ℕ) : ZMod m) = 0 := by rw [hlen]; simp
  have h2 : l.length = l.length - 1 + 1 := by omega
  rw [h2] at h1
  rw [← hx, ← hy, hu.lev_getElem (l.length - 1) (by omega)]
  push_cast at h1
  linear_combination -h1

/-- Two climbs through the same places are linked. -/
theorem linked_same (h : IsNecklace m G lev tw) (hm : 3 ≤ m) :
    ∀ (Z Z' Y : List V), Z.map lev = Z'.map lev →
      IsHamPath G ((Y ++ Z) ++ (Y ++ Z).map tw) →
      Linked G ((Y ++ Z) ++ (Y ++ Z).map tw) ((Y ++ Z') ++ (Y ++ Z').map tw)
  | [], [], _, _, _ => Relation.ReflTransGen.refl
  | [], _ :: _, _, e, _ => by simp at e
  | _ :: _, [], _, e, _ => by simp at e
  | z :: Z, z' :: Z', Y, e, hl => by
    simp only [map_cons, cons.injEq] at e
    have hf := h.isFalseTwin hm
    rcases (h.pair _ _).mp e.1 with rfl | rfl
    · have := linked_same h hm Z Z' (Y ++ [z']) e.2 (by simpa using hl)
      simpa using this
    · have h1 : Linked G ((Y ++ z :: Z) ++ (Y ++ z :: Z).map tw)
          ((Y ++ (z :: Z).map tw) ++ (Y ++ (z :: Z).map tw).map tw) := by
        rcases Y with _ | ⟨x, Y⟩
        · have e1 : ((z :: Z).map tw).map tw = z :: Z := by simp [Function.comp_def, h.tw_tw]
          simp only [nil_append] at hl ⊢
          rw [e1]
          obtain ⟨y, hy⟩ := exists_last (l := z :: Z) (by simp)
          have h2 := (isChain_append.mp hl.2.2).2.2 y hy (tw z) (by simp)
          refine linked_rot hl (x := z) (y := tw y) (by simp)
            (by rw [getLast?_append, getLast?_map, hy]; rfl) ?_
          rw [G.adj_comm, ← twin_adj (hf y), G.adj_comm, twin_adj (hf z), G.adj_comm]
          exact h2
        · exact linked_swap h.tw_tw hf (by simp) hl
      have := linked_same h hm (Z.map tw) Z' (Y ++ [tw z])
        (by rw [← e.2]; simp [Function.comp_def, h.lev_tw]) (by simpa using h1.isHamPath hl)
      exact h1.trans (by simpa using this)

/-- **Backbites link all Hamiltonian paths of a necklace of at least three pairs.** -/
theorem backbiteLinked (h : IsNecklace m G lev tw) (hm : 3 ≤ m) : BackbiteLinked G := by
  intro l₁ l₂ h₁ h₂
  obtain ⟨u, hu, uu⟩ := exists_up h hm h₁
  obtain ⟨w, hw, uw⟩ := exists_up h hm h₂
  have hu1 := hu.isHamPath h₁
  have hw1 := hw.isHamPath h₂
  have lu := h.length_eq hm hu1
  have lw := h.length_eq hm hw1
  -- turn the second climb until it starts at the place where the first one starts
  obtain ⟨w', hww, uw', e0⟩ : ∃ w', Linked G w w' ∧ Up lev w' ∧
      w'.head?.map lev = u.head?.map lev := by
    obtain ⟨x, hx⟩ := exists_head (l := u) (by rintro rfl; simp at lu; omega)
    obtain ⟨A, B, rfl⟩ := append_of_mem (hw1.2.1 x)
    obtain ⟨p, hp⟩ := exists_head (l := A ++ x :: B) (by simp)
    obtain ⟨q, hq⟩ := exists_last (l := A ++ x :: B) (by simp)
    have hc := h.up_closed hm hw1 uw hp hq
    refine ⟨x :: B ++ A, linked_rot hw1 hp hq ((h.adj _ _).mpr (Or.inr hc)), ?_, by simp [hx]⟩
    obtain ⟨c1, c2, -⟩ := isChain_append.mp uw
    refine isChain_append.mpr ⟨c2, c1, fun y hy z hz => ?_⟩
    rw [head?_append, hz] at hp
    rw [getLast?_append, hy] at hq
    simp only [Option.some_or, Option.some.injEq] at hp hq
    rw [hp, hq]; exact hc
  have hw2 := hww.isHamPath hw1
  have lw' := h.length_eq hm hw2
  have e1 := h.up_eq hm hu1 uu
  have e2 := h.up_eq hm hw2 uw'
  have e3 : (u.take m).map lev = (w'.take m).map lev := by
    refine ext_getElem (by simp; omega) fun i h3 h4 => ?_
    simp only [length_map, length_take] at h3 h4
    simp only [getElem_map, getElem_take]
    rw [uu.lev_getElem i (by omega), uw'.lev_getElem i (by omega)]
    rw [head?_eq_getElem?, head?_eq_getElem?, getElem?_eq_getElem (by omega),
      getElem?_eq_getElem (by omega)] at e0
    simp only [Option.map_some, Option.some.injEq] at e0
    rw [e0]
  have h5 := h.linked_same hm (u.take m) (w'.take m) [] e3 
    (by rw [nil_append, ← e1]; exact hu1)
  simp only [nil_append, ← e1, ← e2] at h5
  exact hu.trans (h5.trans ((hw.trans hww).symm h₂))

end IsNecklace

/-- The graph with `m` pairs of vertices on a ring, neighbouring pairs completely joined. -/
theorem backbiteLinked_necklace {m : ℕ} (hm : 3 ≤ m) :
    BackbiteLinked ((circulantGraph ({1} : Set (ZMod m))).comap
      (Prod.fst : ZMod m × Bool → ZMod m)) := by
  refine IsNecklace.backbiteLinked (m := m) (lev := Prod.fst) (tw := fun x => (x.1, !x.2))
    ⟨fun x y => ?_, fun x e => ?_, fun x y => ?_, fun i => ⟨(i, true), rfl⟩⟩ hm
  · have h1 : ∀ c : ZMod m, c ≠ c + 1 := fun c => by
      have := add_ne c (i := 0) (j := 1) (by omega) (by omega)
      simpa using this
    simp only [comap_adj, circulantGraph_adj, Set.mem_singleton_iff, sub_eq_iff_eq_add,
      add_comm (1 : ZMod m)]
    constructor
    · rintro ⟨-, e | e⟩
      · exact Or.inr e
      · exact Or.inl e
    · rintro (e | e)
      · exact ⟨fun e' => h1 x.1 (by rw [← e, e']), Or.inr e⟩
      · exact ⟨fun e' => h1 y.1 (by rw [← e, e']), Or.inl e⟩
  · have := congrArg Prod.snd e
    simp at this
  · obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    cases x2 <;> cases y2 <;> simp [eq_comm]

/-! ### Two steps that add up to half the octave -/

/-- Along a row, the notes modulo half the octave move by multiples of the step. -/
theorem exists_mul {n : ℕ} {S : Set (ZMod n)} {R : Type*} [CommRing R] (φ : ZMod n →+* R) {a : R}
    (hS : ∀ s ∈ S, φ s = a ∨ φ s = -a) :
    ∀ (l : List (ZMod n)) (x : ZMod n), (x :: l).IsChain (circulantGraph S).Adj →
      ∀ v ∈ x :: l, ∃ k : ℤ, φ v = φ x + k * a
  | [], x, _, v, hv => ⟨0, by rw [mem_singleton.mp hv]; simp⟩
  | y :: l, x, hc, v, hv => by
    rcases mem_cons.mp hv with rfl | hv
    · exact ⟨0, by simp⟩
    obtain ⟨h1, h2⟩ := isChain_cons_cons.mp hc
    obtain ⟨k, hk⟩ := exists_mul φ hS l y h2 v hv
    obtain ⟨j, hj⟩ : ∃ j : ℤ, φ y = φ x + j * a := by
      rcases ((circulantGraph_adj ..).mp h1).2 with e | e <;> rcases hS _ e with e | e <;>
        rw [map_sub] at e
      · exact ⟨-1, by push_cast; linear_combination -e⟩
      · exact ⟨1, by push_cast; linear_combination -e⟩
      · exact ⟨1, by push_cast; linear_combination e⟩
      · exact ⟨-1, by push_cast; linear_combination e⟩
    exact ⟨j + k, by rw [hk, hj]; push_cast; ring⟩

/-- **Two steps that add up to half the octave, or differ by it.** On `2 m` notes, `m ≥ 3`,
backbites link all rows of notes that move by `a` or by `b`. -/
theorem backbiteLinked_zmod_add_half {m : ℕ} (hm : 3 ≤ m) {a b : ZMod (2 * m)}
    (hab : a + b = (m : ZMod (2 * m)) ∨ a - b = (m : ZMod (2 * m))) :
    BackbiteLinked (circulantGraph ({a, b} : Set (ZMod (2 * m)))) := by
  intro l₁ l₂ h₁ h₂
  have : NeZero (2 * m) := ⟨by omega⟩
  set M : ZMod (2 * m) := (m : ZMod (2 * m)) with hM
  have hMM : M + M = 0 := by
    have := ZMod.natCast_self (2 * m)
    push_cast at this; linear_combination this
  let φ : ZMod (2 * m) →+* ZMod m := ZMod.castHom (Dvd.intro_left 2 rfl) (ZMod m)
  have hφM : φ M = 0 := by rw [hM, map_natCast, ZMod.natCast_self]
  have ker : ∀ d, φ d = 0 → d = 0 ∨ d = M := by
    intro d hd
    rw [← ZMod.natCast_zmod_val d, map_natCast, ZMod.natCast_eq_zero_iff] at hd
    have hlt := ZMod.val_lt d
    obtain ⟨k, hk⟩ := hd
    have hk2 : k < 2 := by
      by_contra hcon
      have : m * 2 ≤ m * k := Nat.mul_le_mul_left m (by omega)
      omega
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · left; rw [← ZMod.natCast_zmod_val d, hk]; simp
    · right; rw [← ZMod.natCast_zmod_val d, hk]; simp [hM]
  have hM0 : M ≠ 0 := by
    rw [hM, Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hS : ∀ s ∈ ({a, b} : Set (ZMod (2 * m))), φ s = φ a ∨ φ s = -φ a := by
    rintro s (rfl | rfl)
    · exact Or.inl rfl
    · rcases hab with e | e
      · right; have := congrArg φ e; rw [map_add, hφM] at this; linear_combination this
      · left; have := congrArg φ e; rw [map_sub, hφM] at this; linear_combination -this
  -- a row reaches the notes 0 and 1, so the step has an inverse modulo half the octave
  obtain ⟨c, hc⟩ : ∃ c : ZMod m, c * φ a = 1 := by
    rcases l₁ with _ | ⟨x, l⟩
    · exact absurd (h₁.2.1 0) (by simp)
    obtain ⟨i, hi⟩ := exists_mul φ hS l x h₁.2.2 1 (h₁.2.1 1)
    obtain ⟨j, hj⟩ := exists_mul φ hS l x h₁.2.2 0 (h₁.2.1 0)
    rw [map_one] at hi
    rw [map_zero] at hj
    exact ⟨i - j, by linear_combination hj - hi⟩
  have hlev : ∀ d, c * φ d = 1 → d = a ∨ d = a + M := by
    intro d hd
    rcases ker (d - a) (by rw [map_sub]; linear_combination φ a * hd - φ d * hc) with e | e
    · left; linear_combination e
    · right; linear_combination e
  have hb : ∀ d, d = a + M → d = b ∨ -d = b := by
    rintro d rfl
    rcases hab with e | e
    · right; linear_combination -e - hMM
    · left; linear_combination e + hMM
  have hbφ : c * φ b = 1 ∨ c * φ b = -1 := by
    rcases hS b (by simp) with e | e <;> rw [e]
    · exact Or.inl hc
    · right; linear_combination -hc
  refine IsNecklace.backbiteLinked (m := m) (lev := fun v => c * φ v) (tw := fun v => v + M)
    ⟨fun x y => ?_, fun x e => hM0 (by linear_combination e), fun x y => ?_, fun i => ?_⟩ hm
    l₁ l₂ h₁ h₂
  · rw [circulantGraph_adj]
    have h01 : (1 : ZMod m) ≠ 0 := by
      have := add_ne (0 : ZMod m) (i := 0) (j := 1) (by omega) (by omega)
      simpa using this.symm
    constructor
    · rintro ⟨-, e⟩
      have key : ∀ d ∈ ({a, b} : Set (ZMod (2 * m))), c * φ d = 1 ∨ c * φ d = -1 := by
        rintro d (rfl | rfl)
        · exact Or.inl hc
        · exact hbφ
      rcases e with e | e <;> rcases key _ e with e | e <;> rw [map_sub] at e
      · right; linear_combination e
      · left; linear_combination -e
      · left; linear_combination e
      · right; linear_combination -e
    · have key : ∀ x y, c * φ y = c * φ x + 1 → x ≠ y ∧
          (x - y ∈ ({a, b} : Set (ZMod (2 * m))) ∨ y - x ∈ ({a, b} : Set (ZMod (2 * m)))) := by
        intro x y e
        refine ⟨fun e' => h01 (by rw [e'] at e; linear_combination -e), ?_⟩
        rcases hlev (y - x) (by rw [map_sub]; linear_combination e) with e' | e'
        · right; rw [e']; simp
        · rcases hb _ e' with e' | e'
          · right; rw [e']; simp
          · left; rw [neg_sub] at e'; rw [e']; simp
      rintro (e | e)
      · exact key x y e
      · obtain ⟨h1, h2⟩ := key y x e
        exact ⟨h1.symm, h2.symm⟩
  · constructor
    · intro e
      rcases ker (y - x) (by rw [map_sub]; linear_combination (φ x - φ y) * hc - φ a * e) with e | e
      · left; linear_combination e
      · right; linear_combination e
    · rintro (rfl | rfl)
      · rfl
      · simp only [map_add, hφM, add_zero]
  · obtain ⟨v, hv⟩ := ZMod.castHom_surjective (Dvd.intro_left 2 rfl : m ∣ 2 * m) (φ a * i)
    exact ⟨v, by rw [show φ v = φ a * i from hv]; linear_combination i * hc⟩

end Backbite
