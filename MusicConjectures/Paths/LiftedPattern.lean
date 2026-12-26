module

public import Mathlib.Algebra.Module.BigOperators
public import MusicConjectures.Paths.LiftedThree

/-!
# Three tours given by a pattern on a finite quotient

`LiftedThree.lean` gives three tours that a translation `g` keeps, when the three steps are in one
class modulo `g`. Here the classes are any finite group `Q`, and the three tours are three walks on
`Q` found by a search.

* `Pattern Q e`: `e i` is the class of the step `i`. The tour `i` leaves the class `X` by the step
  `next i X`, taken forwards or backwards. `Pattern.Ok d` is what the kernel checks: each walk meets
  the `d` classes once and closes, and each edge is in one walk.
* **`Pattern.isHamiltonDecomposableInto`**: a homomorphism `φ` from a finite commutative group onto
  `Q` whose kernel is the multiples of `g`. If each walk comes back `c i` times `g` higher, with
  `c i` prime to the order of `g`, there are three Hamilton cycles.

So one pattern serves infinitely many groups. The method is our own. The file has three patterns on
`ZMod 2 × ZMod 4` and one on `ZMod 2 × ZMod 12`.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers

universe v

/-- A step `i`, forwards (`true`) or backwards. -/
abbrev Move := Fin 3 × Bool

/-- The move as an element, for the steps `u`. -/
def Move.val {A : Type*} [AddCommGroup A] (u : Fin 3 → A) (k : Move) : A :=
  bif k.2 then u k.1 else -u k.1

/-- The move of each of three tours from each class. -/
structure Pattern (Q : Type*) [AddCommGroup Q] where
  /-- The classes of the three steps. -/
  e : Fin 3 → Q
  /-- The move that each tour makes from each class. -/
  next : Fin 3 → Q → Move

namespace Pattern

variable {Q : Type*} [AddCommGroup Q] (K : Pattern Q)

/-- The class where the tour `i` is after `n` moves. -/
def walk (i : Fin 3) : ℕ → Q
  | 0 => 0
  | n + 1 => walk i n + (K.next i (walk i n)).val K.e

/-- What the kernel checks. -/
def Ok [Fintype Q] [DecidableEq Q] (d : ℕ) : Prop :=
  Fintype.card Q = d ∧ (∀ i, K.walk i d = 0) ∧
    (∀ i, ∀ n < d, ∀ n' < d, K.walk i n = K.walk i n' → n = n') ∧
    (∀ i j, i ≠ j → ∀ X, K.next i X ≠ K.next j X ∧
      K.next j (X + (K.next i X).val K.e) ≠ ((K.next i X).1, !(K.next i X).2)) ∧
    ∀ X k, ∃ i, K.next i X = (k, true) ∨ K.next i (X + K.e k) = (k, false)

instance [Fintype Q] [DecidableEq Q] (d : ℕ) : Decidable (K.Ok d) := by
  unfold Ok; infer_instance

/-- The place of the tour `i` after `n` moves, for the steps `u`. -/
def place {A : Type*} [AddCommGroup A] (u : Fin 3 → A) (i : Fin 3) (n : ℕ) : A :=
  ∑ j ∈ Finset.range n, (K.next i (K.walk i j)).val u

/-- How often a move takes the step `j`: 1, -1 or 0. -/
def _root_.LiftedTours.Move.count (k : Move) (j : Fin 3) : ℤ :=
  if k.1 = j then bif k.2 then 1 else -1 else 0

/-- How often the tour `i` takes the step `j` in `d` moves, forwards less backwards. -/
def count (d : ℕ) (i j : Fin 3) : ℤ := ∑ n ∈ Finset.range d, (K.next i (K.walk i n)).count j

variable {K} {A : Type v} [AddCommGroup A] {g : A}

theorem place_eq (u : Fin 3 → A) (d : ℕ) (i : Fin 3) :
    K.place u i d = ∑ j, K.count d i j • u j := by
  have one : ∀ k : Move, k.val u = ∑ j, k.count j • u j := by
    rintro ⟨i, _ | _⟩ <;> simp [Move.val, Move.count, ite_smul]
  simp only [place, count, Finset.sum_smul, one]
  exact Finset.sum_comm

theorem _root_.LiftedTours.Move.map_val {B : Type*} [AddCommGroup B] (φ : A →+ B) (u : Fin 3 → A)
    (k : Move) : φ (k.val u) = k.val fun i => φ (u i) := by
  rcases k with ⟨i, _ | _⟩ <;> simp [Move.val]

/-- **Three tours from a pattern.** -/
theorem isHamiltonDecomposableInto [Finite A] [Fintype Q] [DecidableEq Q] {d : ℕ} (ok : K.Ok d)
    (d3 : 3 ≤ d) (φ : A →+ Q) (ker : ∀ x, φ x = 0 ↔ x ∈ AddSubgroup.zmultiples g) {u : Fin 3 → A}
    (hu : ∀ i, φ (u i) = K.e i) (inj : Function.Injective u) (opp : ∀ i k, u i + u k ≠ 0)
    {c : Fin 3 → ℤ} (hc : ∀ i, ∑ j, K.count d i j • u j = c i • g)
    (co : ∀ i, Int.gcd (c i) (addOrderOf g) = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (Set.range u)) 3 := by
  obtain ⟨hcard, -, once, apart, cover⟩ := ok
  have same : ∀ x y, cls g x = cls g y ↔ φ x = φ y := fun x y => by
    rw [cls, cls, QuotientAddGroup.eq, ← ker, map_add, map_neg, neg_add_eq_zero]
  have hv : ∀ k : Move, φ (k.val u) = k.val K.e := fun k => by
    rw [Move.map_val]; congr 1; exact funext hu
  have minj : ∀ k k' : Move, k.val u = k'.val u → k = k' := by
    rintro ⟨i, _ | _⟩ ⟨k, _ | _⟩ h <;> simp only [Move.val, Bool.cond_true, Bool.cond_false] at h
    · rw [inj (neg_injective h)]
    · exact absurd (by rw [← h, add_neg_cancel]) (opp i k)
    · exact absurd (by rw [h, neg_add_cancel]) (opp i k)
    · rw [inj h]
  have mback : ∀ k k' : Move, k.val u + k'.val u = 0 → k' = (k.1, !k.2) := by
    intro k k' h
    refine minj _ _ ?_
    rw [eq_neg_of_add_eq_zero_right h]
    rcases k with ⟨i, _ | _⟩ <;> simp [Move.val]
  -- the class as an element of `Q`
  let ψ : A ⧸ AddSubgroup.zmultiples g → Q := fun X => φ X.out
  have hψ : ∀ x, ψ (cls g x) = φ x := fun x => (same _ _).1 (QuotientAddGroup.out_eq' _)
  let σ : Fin 3 → A ⧸ AddSubgroup.zmultiples g → A := fun i X => (K.next i (ψ X)).val u
  have cP : ∀ i n, φ (K.place u i n) = K.walk i n := by
    intro i n
    induction n with
    | zero => simp [place, walk]
    | succ n ih => rw [place, Finset.sum_range_succ, map_add, ← place, ih, hv]; rfl
  have tour : ∀ i, ∃ p, Tour g (addOrderOf g) d p (c i) ∧
      ∀ x w, (graph g p).Adj x w ↔ w = x + σ i (cls g x) ∨ x = w + σ i (cls g w) := fun i =>
    exists_tour_of_steps (P := K.place u i) d3 (Finset.sum_range_zero _)
      (fun n hn => by
        simp only [σ, hψ, cP]
        exact Finset.sum_range_succ _ _) ((place_eq u d i).trans (hc i))
      (fun x => by
        have f : Function.Bijective fun n : Fin d => K.walk i n := by
          refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun n n' h => ?_, ?_⟩
          · exact Fin.ext (once i n n.2 n' n'.2 h)
          · rw [Fintype.card_fin, hcard]
        obtain ⟨n, hn⟩ := f.2 (φ x)
        exact ⟨n, n.2, (same _ _).2 (by rw [cP]; exact hn.symm)⟩)
      fun n hn n' hn' h => once i n hn n' hn' (by rw [← cP, ← cP]; exact (same _ _).1 h)
  choose p T G using tour
  have σv : ∀ i x, σ i (cls g x) = (K.next i (φ x)).val u := fun i x => by simp only [σ, hψ]
  simp only [σv] at G
  have back : ∀ i k, i ≠ k → ∀ x w, w = x + (K.next i (φ x)).val u →
      x ≠ w + (K.next k (φ w)).val u := fun i k hik x w h h' => by
    have h1 : (K.next i (φ x)).val u + (K.next k (φ w)).val u = 0 := by
      rwa [h, add_assoc, left_eq_add, ← h] at h'
    have h2 := mback _ _ h1
    rw [show φ w = φ x + (K.next i (φ x)).val K.e by rw [h, map_add, hv]] at h2
    exact (apart i k hik (φ x)).2 h2
  have D : ∀ i k, i ≠ k → Disjoint (graph g (p i)) (graph g (p k)) := by
    intro i k hik
    rw [disjoint_left]
    intro x w h h'
    rw [G] at h h'
    have one : ∀ x, x + (K.next i (φ x)).val u ≠ x + (K.next k (φ x)).val u := fun x h =>
      (apart i k hik (φ x)).1 (minj _ _ (add_left_cancel h))
    rcases h with h | h <;> rcases h' with h' | h'
    exacts [one x (h.symm.trans h'), back i k hik _ _ h h', back k i hik.symm _ _ h' h,
      one w (h.symm.trans h')]
  have u0 : ∀ i, u i ≠ 0 := fun i h => opp i i (by rw [h, add_zero])
  refine isHamiltonDecomposableInto_three (encard_graph (T 0) d3) (encard_graph (T 1) d3)
    (encard_graph (T 2) d3) (D 0 1 (by decide)) (D 0 2 (by decide)) (D 1 2 (by decide))
    (fun x w => ?_) (connected_graph (T 0) d3 (co 0)) (connected_graph (T 1) d3 (co 1))
    (connected_graph (T 2) d3 (co 2))
  have adj : (circulantGraph (Set.range u)).Adj x w ↔ ∃ i, w = x + u i ∨ x = w + u i := by
    rw [circulantGraph_adj]
    constructor
    · rintro ⟨-, ⟨i, h⟩ | ⟨i, h⟩⟩
      exacts [⟨i, Or.inr (by rw [h]; abel)⟩, ⟨i, Or.inl (by rw [h]; abel)⟩]
    · rintro ⟨i, rfl | rfl⟩
      exacts [⟨fun h => u0 i (by rwa [left_eq_add] at h), Or.inr ⟨i, by abel⟩⟩,
        ⟨fun h => u0 i (by rwa [add_eq_left] at h), Or.inl ⟨i, by abel⟩⟩]
  have step : ∀ x w i, w = x + (K.next i (φ x)).val u → ∃ k, w = x + u k ∨ x = w + u k := by
    intro x w i h
    rcases hk : K.next i (φ x) with ⟨k, _ | _⟩ <;> rw [hk] at h
    · exact ⟨k, Or.inr (by rw [h]; simp [Move.val])⟩
    · exact ⟨k, Or.inl h⟩
  have edge : ∀ x k, ∃ i, x + u k = x + (K.next i (φ x)).val u ∨
      x = x + u k + (K.next i (φ (x + u k))).val u := by
    intro x k
    obtain ⟨i, h | h⟩ := cover (φ x) k
    · exact ⟨i, Or.inl (by rw [h]; rfl)⟩
    · exact ⟨i, Or.inr (by rw [map_add, hu, h]; simp [Move.val])⟩
  have all : (∃ i, (graph g (p i)).Adj x w) ↔ ∃ i, w = x + u i ∨ x = w + u i := by
    simp only [G]
    constructor
    · rintro ⟨i, h | h⟩
      · exact step x w i h
      · exact (step w x i h).imp fun _ h => h.symm
    · rintro ⟨k, rfl | rfl⟩
      · exact edge x k
      · exact (edge w k).imp fun _ h => h.symm
  rw [adj, ← all, Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_one]
  rfl

/-- The same when the three differences of height generate the multiples of `g`. -/
theorem isHamiltonDecomposableInto_of_mem [Finite A] [Fintype Q] [DecidableEq Q] {d : ℕ}
    (ok : K.Ok d) (d3 : 3 ≤ d) (φ : A →+ Q) (ker : ∀ x, φ x = 0 ↔ x ∈ AddSubgroup.zmultiples g)
    {s r t : A} (hu : ∀ i, φ (![s, r, t] i) = K.e i) (s2 : s + s ≠ 0) (r2 : r + r ≠ 0)
    (t2 : t + t ≠ 0) (sr : s ≠ r) (st : s ≠ t) (rt : r ≠ t) (sr' : s + r ≠ 0) (st' : s + t ≠ 0)
    (rt' : r + t ≠ 0)
    (hg : ∀ i, g ∈ AddSubgroup.zmultiples (∑ j, K.count d i j • ![s, r, t] j)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have mem : ∀ i, ∃ c : ℤ, ∑ j, K.count d i j • ![s, r, t] j = c • g := by
    intro i
    have h : φ (K.place ![s, r, t] i d) = 0 := by
      rw [← ok.2.1 i]
      generalize d = n
      induction n with
      | zero => simp [place, walk]
      | succ n ih =>
        rw [place, Finset.sum_range_succ, map_add, ← place, ih, Move.map_val]
        simp only [walk]
        congr 2; exact funext hu
    obtain ⟨c, hc⟩ := (ker _).1 h
    exact ⟨c, by rw [← place_eq]; exact hc.symm⟩
  choose c hc using mem
  have e : ({s, r, t} : Set A) = Set.range ![s, r, t] := by
    ext x
    simp [eq_comm]
    tauto
  rw [e]
  refine isHamiltonDecomposableInto ok d3 φ ker hu (fun i k h => ?_) (fun i k => ?_) hc fun i => ?_
  · fin_cases i <;> fin_cases k <;> first | rfl | (simp at h; tauto)
  · fin_cases i <;> fin_cases k
    exacts [s2, sr', st', by rwa [add_comm] at sr', r2, rt', by rwa [add_comm] at st',
      by rwa [add_comm] at rt', t2]
  · obtain ⟨k, hk⟩ := hg i
    simp only at hk
    rw [hc i, smul_smul] at hk
    have h1 : ((addOrderOf g : ℕ) : ℤ) ∣ k * c i - 1 := by
      rw [addOrderOf_dvd_iff_zsmul_eq_zero, sub_smul, hk, one_smul, sub_self]
    have h2 := Int.dvd_sub (Dvd.dvd.mul_left (Int.gcd_dvd_left (c i) (addOrderOf g)) k)
      ((Int.gcd_dvd_right (c i) (addOrderOf g)).trans h1)
    rw [sub_sub_cancel] at h2
    exact Int.natAbs_dvd_natAbs.2 h2 |> Nat.dvd_one.1

/-! ### Three patterns on `ZMod 2 × ZMod 4` -/

/-- The moves listed for the classes `(0, 0)`, `(0, 1)`, …, `(1, M - 1)`. -/
def table {M : ℕ} (L : Fin 3 → List Move) (i : Fin 3) (X : ZMod 2 × ZMod M) : Move :=
  (L i).getD (M * X.1.val + X.2.val) (0, true)

/-- The steps in the classes `(0, 1)`, `(1, 0)`, `(1, 2)` of `ZMod 2 × ZMod 4`. -/
def one : Pattern (ZMod 2 × ZMod 4) where
  e := ![(0, 1), (1, 0), (1, 2)]
  next := table
    ![[(0, true), (0, true), (1, true), (1, true), (1, false), (2, false), (0, false), (0, true)],
      [(2, true), (1, false), (2, false), (0, false), (1, true), (2, true), (0, true), (2, true)],
      [(0, false), (1, true), (1, false), (1, false), (2, false), (0, false), (2, true),
        (2, false)]]

/-- The steps in the classes `(0, 1)`, `(0, 2)`, `(1, 1)` of `ZMod 2 × ZMod 4`. -/
def two : Pattern (ZMod 2 × ZMod 4) where
  e := ![(0, 1), (0, 2), (1, 1)]
  next := table
    ![[(0, true), (0, true), (0, true), (2, true), (1, true), (2, false), (0, true), (1, true)],
      [(1, true), (1, false), (2, true), (0, true), (1, false), (0, false), (2, false), (1, false)],
      [(1, false), (2, false), (2, false), (1, false), (0, false), (0, true), (2, true), (2, true)]]

/-- The steps in the classes `(0, 1)`, `(0, 1)`, `(1, 1)` of `ZMod 2 × ZMod 4`. -/
def three : Pattern (ZMod 2 × ZMod 4) where
  e := ![(0, 1), (0, 1), (1, 1)]
  next := table
    ![[(0, true), (0, true), (0, true), (2, true), (0, true), (0, true), (1, true), (2, true)],
      [(1, true), (1, true), (2, false), (0, true), (0, false), (1, false), (2, true), (0, false)],
      [(2, true), (2, false), (1, true), (1, true), (1, false), (1, true), (2, false), (2, false)]]

theorem ok_one : one.Ok 8 := by decide +kernel

theorem ok_two : two.Ok 8 := by decide +kernel

theorem ok_three : three.Ok 8 := by decide +kernel

/-- **The pattern `one`**: the multiples of `g` have index 8, and modulo them the steps are `(0,
1)`, `(1, 0)`, `(1, 2)` in `ZMod 2 × ZMod 4`. `2 s + r - t`, `2 t` and `2 s + r + t` must generate
the multiples of `g`. -/
theorem isHamiltonDecomposableInto_one [Finite A] (φ : A →+ ZMod 2 × ZMod 4)
    (ker : ∀ x, φ x = 0 ↔ x ∈ AddSubgroup.zmultiples g) {s r t : A} (hs : φ s = (0, 1))
    (hr : φ r = (1, 0)) (ht : φ t = (1, 2)) (s2 : s + s ≠ 0) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0)
    (sr : s ≠ r) (st : s ≠ t) (rt : r ≠ t) (sr' : s + r ≠ 0) (st' : s + t ≠ 0) (rt' : r + t ≠ 0)
    (h0 : g ∈ AddSubgroup.zmultiples ((2 : ℤ) • s + r - t))
    (h1 : g ∈ AddSubgroup.zmultiples ((2 : ℤ) • t))
    (h2 : g ∈ AddSubgroup.zmultiples ((2 : ℤ) • s + r + t)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have cnt : ∀ i j, one.count 8 i j =
      (![![2, 1, -1], ![0, 0, 2], ![-2, -1, -1]] : Fin 3 → Fin 3 → ℤ) i j := by
    decide +kernel
  refine isHamiltonDecomposableInto_of_mem ok_one (by omega) φ ker (fun i => ?_) s2 r2 t2 sr st rt
    sr' st' rt' fun i => ?_
  · fin_cases i
    exacts [hs, hr, ht]
  · simp only [cnt, Fin.sum_univ_three]
    fin_cases i
    · convert h0 using 2; simp; module
    · convert h1 using 2; simp
    · rw [← AddSubgroup.zmultiples_neg]
      convert h2 using 2; simp; module

/-- **The pattern `two`**: the multiples of `g` have index 8, and modulo them the steps are `(0,
1)`, `(0, 2)`, `(1, 1)` in `ZMod 2 × ZMod 4`. `4 s + 2 r` and `2 r` must generate the multiples of
`g`. -/
theorem isHamiltonDecomposableInto_two [Finite A] (φ : A →+ ZMod 2 × ZMod 4)
    (ker : ∀ x, φ x = 0 ↔ x ∈ AddSubgroup.zmultiples g) {s r t : A} (hs : φ s = (0, 1))
    (hr : φ r = (0, 2)) (ht : φ t = (1, 1)) (s2 : s + s ≠ 0) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0)
    (sr : s ≠ r) (st : s ≠ t) (rt : r ≠ t) (sr' : s + r ≠ 0) (st' : s + t ≠ 0) (rt' : r + t ≠ 0)
    (h0 : g ∈ AddSubgroup.zmultiples ((4 : ℤ) • s + (2 : ℤ) • r))
    (h1 : g ∈ AddSubgroup.zmultiples ((2 : ℤ) • r)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have cnt : ∀ i j, two.count 8 i j =
      (![![4, 2, 0], ![0, -2, 0], ![0, -2, 0]] : Fin 3 → Fin 3 → ℤ) i j := by
    decide +kernel
  refine isHamiltonDecomposableInto_of_mem ok_two (by omega) φ ker (fun i => ?_) s2 r2 t2 sr st rt
    sr' st' rt' fun i => ?_
  · fin_cases i
    exacts [hs, hr, ht]
  · simp only [cnt, Fin.sum_univ_three]
    fin_cases i
    · convert h0 using 2; simp
    · rw [← AddSubgroup.zmultiples_neg]
      convert h1 using 2; simp
    · rw [← AddSubgroup.zmultiples_neg]
      convert h1 using 2; simp

/-- **The pattern `three`**: the multiples of `g` have index 8, and modulo them the steps are `(0,
1)`, `(0, 1)`, `(1, 1)` in `ZMod 2 × ZMod 4`. `5 s + r + 2 t`, `r - s` and `2 (r - t)` must
generate the multiples of `g`. -/
theorem isHamiltonDecomposableInto_three [Finite A] (φ : A →+ ZMod 2 × ZMod 4)
    (ker : ∀ x, φ x = 0 ↔ x ∈ AddSubgroup.zmultiples g) {s r t : A} (hs : φ s = (0, 1))
    (hr : φ r = (0, 1)) (ht : φ t = (1, 1)) (s2 : s + s ≠ 0) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0)
    (sr : s ≠ r) (st : s ≠ t) (rt : r ≠ t) (sr' : s + r ≠ 0) (st' : s + t ≠ 0) (rt' : r + t ≠ 0)
    (h0 : g ∈ AddSubgroup.zmultiples ((5 : ℤ) • s + r + (2 : ℤ) • t))
    (h1 : g ∈ AddSubgroup.zmultiples (r - s))
    (h2 : g ∈ AddSubgroup.zmultiples ((2 : ℤ) • (r - t))) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have cnt : ∀ i j, three.count 8 i j =
      (![![5, 1, 2], ![-1, 1, 0], ![0, 2, -2]] : Fin 3 → Fin 3 → ℤ) i j := by
    decide +kernel
  refine isHamiltonDecomposableInto_of_mem ok_three (by omega) φ ker (fun i => ?_) s2 r2 t2 sr st rt
    sr' st' rt' fun i => ?_
  · fin_cases i
    exacts [hs, hr, ht]
  · simp only [cnt, Fin.sum_univ_three]
    fin_cases i
    · convert h0 using 2; simp
    · convert h1 using 2; simp; module
    · convert h2 using 2; simp; module

/-! ### A pattern on `ZMod 2 × ZMod 12` -/

/-- The steps in the classes `(0, 1)`, `(0, 2)`, `(1, 1)` of `ZMod 2 × ZMod 12`. -/
def four : Pattern (ZMod 2 × ZMod 12) where
  e := ![(0, 1), (0, 2), (1, 1)]
  next := table
    ![
      [(2, true), (2, true), (0, false), (1, true), (1, false), (1, true), (1, false), (0,
       true), (0, true), (0, true), (2, true), (2, false), (2, false), (0, false), (2, true), (1,
       true), (0, false), (2, true), (1, false), (0, true), (1, false), (1, false), (0, false),
       (2, true)],
      [(0, true), (2, false), (2, false), (0, false), (2, true), (2, false), (0, true), (1,
       true), (1, false), (1, true), (1, true), (0, false), (1, true), (1, false), (0, true), (2,
       true), (2, false), (1, true), (2, false), (0, false), (0, true), (2, false), (1, false),
       (0, false)],
      [(0, false), (1, true), (1, false), (0, true), (0, true), (0, true), (2, true), (2,
       false), (1, true), (2, false), (2, false), (1, true), (1, false), (1, true), (0, false),
       (2, false), (1, false), (0, false), (0, false), (2, true), (2, false), (1, true), (2,
       false), (0, true)]]

theorem ok_four : four.Ok 24 := by decide +kernel

/-- **The pattern `four`**: the multiples of `g` have index 24, and modulo them the steps are `(0,
1)`, `(0, 2)`, `(1, 1)` in `ZMod 2 × ZMod 12`. `2 r - 4 t` must generate the multiples of `g`. The
steps `(0, 1)`, `(2, 2)`, `(3, 1)` of `ZMod 6 × ZMod 12` are an example. -/
theorem isHamiltonDecomposableInto_four [Finite A] (φ : A →+ ZMod 2 × ZMod 12)
    (ker : ∀ x, φ x = 0 ↔ x ∈ AddSubgroup.zmultiples g) {s r t : A} (hs : φ s = (0, 1))
    (hr : φ r = (0, 2)) (ht : φ t = (1, 1)) (s2 : s + s ≠ 0) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0)
    (sr : s ≠ r) (st : s ≠ t) (rt : r ≠ t) (sr' : s + r ≠ 0) (st' : s + t ≠ 0) (rt' : r + t ≠ 0)
    (h : g ∈ AddSubgroup.zmultiples ((2 : ℤ) • r - (4 : ℤ) • t)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have cnt : ∀ i j, four.count 24 i j =
      (![![0, -2, 4], ![0, 2, -4], ![0, 2, -4]] : Fin 3 → Fin 3 → ℤ) i j := by
    decide +kernel
  refine isHamiltonDecomposableInto_of_mem ok_four (by omega) φ ker (fun i => ?_) s2 r2 t2 sr st rt
    sr' st' rt' fun i => ?_
  · fin_cases i
    exacts [hs, hr, ht]
  · simp only [cnt, Fin.sum_univ_three]
    fin_cases i
    · rw [← AddSubgroup.zmultiples_neg]
      convert h using 2; simp; module
    · convert h using 2; simp; module
    · convert h using 2; simp; module

end Pattern

end LiftedTours
