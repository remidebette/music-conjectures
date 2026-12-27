module

public import Mathlib.Algebra.Module.BigOperators
public import MusicConjectures.Paths.LiftedThree

/-!
# Patterns on a finite quotient, with two steps equal to their own opposite

`LiftedPattern.lean` and `QuotientPattern.lean` turn three closed walks on a finite group `Q`
into three Hamilton cycles on each group that maps onto `Q`, for three ordinary steps. Here the
neighbours are `s`, `-s`, `r`, `-r`, `a` and `b`, with `2 a = 2 b = 0`.

* `OwnPattern`: from each class, the move of each of three walks. The moves have the numbers 0
  to 5, in the order above.
* `OwnPattern.isHamiltonDecomposableInto`: the kernel is the multiples of `g`, and each walk
  comes back `c i` times `g` higher, with `c i` prime to the order of `g`.
* `Sheet`, `Sheet.Good`: a pattern on a product of four note clocks as numbers, and what the
  kernel checks.
* **`Sheet.Good.isHamiltonDecomposableInto`**: a homomorphism onto that product, with the
  multiples of `g` as kernel. Each walk closes with a sum of moves; if each of the three sums
  generates the multiples of `g`, there are three Hamilton cycles.

The sheets are in `OwnSheets1.lean` and the next ones. The method is our own.
-/

@[expose] public section

namespace OwnPatterns

open SimpleGraph Layers LiftedTours

universe v

/-- The six moves, for the steps `s`, `r`, `a`, `b`. -/
def val {A : Type*} [AddCommGroup A] (u : Fin 4 → A) : Fin 6 → A :=
  ![u 0, -u 0, u 1, -u 1, u 2, u 3]

/-- The move back. -/
def back : Fin 6 → Fin 6 := ![1, 0, 3, 2, 4, 5]

/-- How often a move takes each step. -/
def times : Fin 6 → Fin 4 → ℤ :=
  ![![1, 0, 0, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem val_eq {A : Type*} [AddCommGroup A] (u : Fin 4 → A) (k : Fin 6) :
    val u k = ∑ j, times k j • u j := by
  fin_cases k <;> simp [val, times, Fin.sum_univ_four]

theorem map_val {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (u : Fin 4 → A)
    (k : Fin 6) : φ (val u k) = val (fun i => φ (u i)) k := by
  fin_cases k <;> simp [val]

/-- The move of each of three walks from each class. -/
structure OwnPattern (Q : Type*) [AddCommGroup Q] where
  /-- The classes of the four steps. -/
  e : Fin 4 → Q
  /-- The move that each walk makes from each class. -/
  next : Fin 3 → Q → Fin 6

namespace OwnPattern

variable {Q : Type*} [AddCommGroup Q] (K : OwnPattern Q)

/-- The class where the walk `i` is after `n` moves. -/
def walk (i : Fin 3) : ℕ → Q
  | 0 => 0
  | n + 1 => walk i n + val K.e (K.next i (walk i n))

/-- Each walk meets the `d` classes once and closes, and each edge is in one walk. -/
def Ok [Fintype Q] (d : ℕ) : Prop :=
  Fintype.card Q = d ∧ (∀ i, K.walk i d = 0) ∧
    (∀ i, ∀ n < d, ∀ n' < d, K.walk i n = K.walk i n' → n = n') ∧
    (∀ i j, i ≠ j → ∀ X, K.next i X ≠ K.next j X ∧
      K.next j (X + val K.e (K.next i X)) ≠ back (K.next i X)) ∧
    ∀ X k, ∃ i, K.next i X = k ∨ K.next i (X + val K.e k) = back k

/-- The place of the walk `i` after `n` moves, for the steps `u`. -/
def place {A : Type*} [AddCommGroup A] (u : Fin 4 → A) (i : Fin 3) (n : ℕ) : A :=
  ∑ j ∈ Finset.range n, val u (K.next i (K.walk i j))

/-- How often the walk `i` takes the step `j` in `d` moves, forwards less backwards. -/
def count (d : ℕ) (i : Fin 3) (j : Fin 4) : ℤ :=
  ∑ n ∈ Finset.range d, times (K.next i (K.walk i n)) j

variable {K} {A : Type v} [AddCommGroup A] {g : A}

theorem place_eq (u : Fin 4 → A) (d : ℕ) (i : Fin 3) :
    K.place u i d = ∑ j, K.count d i j • u j := by
  simp only [place, count, Finset.sum_smul, val_eq]
  exact Finset.sum_comm

/-- **Three tours from a pattern.** -/
theorem isHamiltonDecomposableInto [Finite A] [Fintype Q] [DecidableEq Q] {d : ℕ} (ok : K.Ok d)
    (d3 : 3 ≤ d) (φ : A →+ Q) (ker : ∀ x, φ x = 0 ↔ x ∈ AddSubgroup.zmultiples g) {u : Fin 4 → A}
    (hu : ∀ i, φ (u i) = K.e i) (minj : Function.Injective (val u)) (nz : ∀ k, val u k ≠ 0)
    (opp : ∀ k, val u k + val u (back k) = 0)
    {c : Fin 3 → ℤ} (hc : ∀ i, ∑ j, K.count d i j • u j = c i • g)
    (co : ∀ i, Int.gcd (c i) (addOrderOf g) = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (Set.range (val u))) 3 := by
  obtain ⟨hcard, -, once, apart, cover⟩ := ok
  have same : ∀ x y, cls g x = cls g y ↔ φ x = φ y := fun x y => by
    rw [cls, cls, QuotientAddGroup.eq, ← ker, map_add, map_neg, neg_add_eq_zero]
  have hv : ∀ k, φ (val u k) = val K.e k := fun k => by
    rw [map_val]; congr 1; exact funext hu
  have mback : ∀ k k', val u k + val u k' = 0 → k' = back k := fun k k' h =>
    minj (add_left_cancel (h.trans (opp k).symm))
  -- the class as an element of `Q`
  let ψ : A ⧸ AddSubgroup.zmultiples g → Q := fun X => φ X.out
  have hψ : ∀ x, ψ (cls g x) = φ x := fun x => (same _ _).1 (QuotientAddGroup.out_eq' _)
  let σ : Fin 3 → A ⧸ AddSubgroup.zmultiples g → A := fun i X => val u (K.next i (ψ X))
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
  have σv : ∀ i x, σ i (cls g x) = val u (K.next i (φ x)) := fun i x => by simp only [σ, hψ]
  simp only [σv] at G
  have rev : ∀ i k, i ≠ k → ∀ x w, w = x + val u (K.next i (φ x)) →
      x ≠ w + val u (K.next k (φ w)) := fun i k hik x w h h' => by
    have h1 : val u (K.next i (φ x)) + val u (K.next k (φ w)) = 0 := by
      rwa [h, add_assoc, left_eq_add, ← h] at h'
    have h2 := mback _ _ h1
    rw [show φ w = φ x + val K.e (K.next i (φ x)) by rw [h, map_add, hv]] at h2
    exact (apart i k hik (φ x)).2 h2
  have D : ∀ i k, i ≠ k → Disjoint (graph g (p i)) (graph g (p k)) := by
    intro i k hik
    rw [disjoint_left]
    intro x w h h'
    rw [G] at h h'
    have one : ∀ x, x + val u (K.next i (φ x)) ≠ x + val u (K.next k (φ x)) := fun x h =>
      (apart i k hik (φ x)).1 (minj (add_left_cancel h))
    rcases h with h | h <;> rcases h' with h' | h'
    exacts [one x (h.symm.trans h'), rev i k hik _ _ h h', rev k i hik.symm _ _ h' h,
      one w (h.symm.trans h')]
  refine isHamiltonDecomposableInto_three (encard_graph (T 0) d3) (encard_graph (T 1) d3)
    (encard_graph (T 2) d3) (D 0 1 (by decide)) (D 0 2 (by decide)) (D 1 2 (by decide))
    (fun x w => ?_) (connected_graph (T 0) d3 (co 0)) (connected_graph (T 1) d3 (co 1))
    (connected_graph (T 2) d3 (co 2))
  have adj : (circulantGraph (Set.range (val u))).Adj x w ↔ ∃ k, w = x + val u k := by
    rw [circulantGraph_adj]
    constructor
    · rintro ⟨-, ⟨k, h⟩ | ⟨k, h⟩⟩
      · refine ⟨back k, ?_⟩
        rw [eq_neg_of_add_eq_zero_right (opp k), h]
        abel
      · exact ⟨k, by rw [h]; abel⟩
    · rintro ⟨k, rfl⟩
      exact ⟨fun h => nz k (by rwa [left_eq_add] at h), Or.inr ⟨k, by abel⟩⟩
  have turn : ∀ {x w k}, x = w + val u k → w = x + val u (back k) := fun {x w k} h => by
    rw [h, add_assoc, opp, add_zero]
  have edge : ∀ x k, ∃ i, x + val u k = x + val u (K.next i (φ x)) ∨
      x = x + val u k + val u (K.next i (φ (x + val u k))) := by
    intro x k
    obtain ⟨i, h | h⟩ := cover (φ x) k
    · exact ⟨i, Or.inl (by rw [h])⟩
    · exact ⟨i, Or.inr (by rw [map_add, hv, h, add_assoc, opp, add_zero])⟩
  have all : (∃ i, (graph g (p i)).Adj x w) ↔ ∃ k, w = x + val u k := by
    simp only [G]
    constructor
    · rintro ⟨i, h | h⟩
      · exact ⟨_, h⟩
      · exact ⟨_, turn h⟩
    · rintro ⟨k, rfl⟩
      exact edge x k
  rw [adj, ← all, Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_one]
  rfl

/-- The same when the three differences of height generate the multiples of `g`. -/
theorem isHamiltonDecomposableInto_of_mem [Finite A] [Fintype Q] [DecidableEq Q] {d : ℕ}
    (ok : K.Ok d) (d3 : 3 ≤ d) (φ : A →+ Q) (ker : ∀ x, φ x = 0 ↔ x ∈ AddSubgroup.zmultiples g)
    {s r a b : A} (hu : ∀ i, φ (![s, r, a, b] i) = K.e i) (ha : a + a = 0) (hb : b + b = 0)
    (a0 : a ≠ 0) (b0 : b ≠ 0) (six : [s, -s, r, -r, a, b].Nodup)
    (hg : ∀ i, g ∈ AddSubgroup.zmultiples (∑ j, K.count d i j • ![s, r, a, b] j)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  have mem : ∀ i, ∃ c : ℤ, ∑ j, K.count d i j • ![s, r, a, b] j = c • g := by
    intro i
    have h : φ (K.place ![s, r, a, b] i d) = 0 := by
      rw [← ok.2.1 i]
      generalize d = n
      induction n with
      | zero => simp [place, walk]
      | succ n ih =>
        rw [place, Finset.sum_range_succ, map_add, ← place, ih, map_val]
        simp only [walk]
        congr 2; exact funext hu
    obtain ⟨c, hc⟩ := (ker _).1 h
    exact ⟨c, by rw [← place_eq]; exact hc.symm⟩
  choose c hc using mem
  have s0 : s ≠ 0 := by rintro rfl; simp at six
  have r0 : r ≠ 0 := by rintro rfl; simp at six
  have e : circulantGraph ({s, r, a, b} : Set A) =
      circulantGraph (Set.range (val ![s, r, a, b])) := by
    have : Set.range (val ![s, r, a, b]) = {s, -s, r, -r, a, b} := by
      ext x
      simp only [val, Matrix.range_cons, Matrix.range_empty, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_union, Set.mem_empty_iff_false, or_false]
      rfl
    rw [this]
    ext x y
    have n1 : ∀ t, x - y = -t ↔ y - x = t := fun t => by rw [← neg_sub, neg_inj]
    have n2 : ∀ t, y - x = -t ↔ x - y = t := fun t => by rw [← neg_sub, neg_inj]
    simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff, n1, n2]
    tauto
  rw [e]
  refine isHamiltonDecomposableInto ok d3 φ ker hu ?_ (fun k => ?_) (fun k => ?_) hc fun i => ?_
  · exact List.nodup_ofFn.1 (by simpa [List.ofFn_succ, val] using six)
  · fin_cases k
    exacts [s0, neg_ne_zero.2 s0, r0, neg_ne_zero.2 r0, a0, b0]
  · fin_cases k
    exacts [add_neg_cancel s, neg_add_cancel s, add_neg_cancel r, neg_add_cancel r, ha, hb]
  · obtain ⟨k, hk⟩ := hg i
    simp only at hk
    rw [hc i, smul_smul] at hk
    have h1 : ((addOrderOf g : ℕ) : ℤ) ∣ k * c i - 1 := by
      rw [addOrderOf_dvd_iff_zsmul_eq_zero, sub_smul, hk, one_smul, sub_self]
    have h2 := Int.dvd_sub (Dvd.dvd.mul_left (Int.gcd_dvd_left (c i) (addOrderOf g)) k)
      ((Int.gcd_dvd_right (c i) (addOrderOf g)).trans h1)
    rw [sub_sub_cancel] at h2
    exact Int.natAbs_dvd_natAbs.2 h2 |> Nat.dvd_one.1

/-- One pass along the walk `i`: `m` moves from the class `X`, met at the time `n`, with the counts
of the four steps so far. `pos` tells when the walk meets a class. -/
def follow [DecidableEq Q] (pos : Fin 3 → Q → ℕ) (v : Fin 3 → Fin 4 → ℤ) (i : Fin 3) :
    ℕ → ℕ → Q → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, _, X, x, y, z, w => decide (X = 0) && decide (x = v i 0) && decide (y = v i 1) &&
      decide (z = v i 2) && decide (w = v i 3)
  | m + 1, n, X, x, y, z, w => decide (pos i X = n) &&
      follow pos v i m (n + 1) (X + val K.e (K.next i X)) (x + times (K.next i X) 0)
        (y + times (K.next i X) 1) (z + times (K.next i X) 2) (w + times (K.next i X) 3)

theorem of_follow [DecidableEq Q] {pos : Fin 3 → Q → ℕ} {v : Fin 3 → Fin 4 → ℤ} {i : Fin 3}
    {m n : ℕ} (h : follow (K := K) pos v i m n (K.walk i n) (K.count n i 0) (K.count n i 1)
      (K.count n i 2) (K.count n i 3)) :
    K.walk i (n + m) = 0 ∧ (∀ j, K.count (n + m) i j = v i j) ∧
      ∀ l, n ≤ l → l < n + m → pos i (K.walk i l) = l := by
  induction m generalizing n with
  | zero =>
    simp only [follow, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    refine ⟨h1, fun j => ?_, fun l h5 h6 => by omega⟩
    fin_cases j
    exacts [h2, h3, h4, h5]
  | succ m ih =>
    simp only [follow, Bool.and_eq_true, decide_eq_true_eq] at h
    have c : ∀ j, K.count (n + 1) i j = K.count n i j + times (K.next i (K.walk i n)) j := fun j =>
      Finset.sum_range_succ _ _
    obtain ⟨h1, h2, h3⟩ := ih (n := n + 1) (by rw [c, c, c, c]; exact h.2)
    rw [show n + 1 + m = n + (m + 1) by omega] at h1 h2 h3
    refine ⟨h1, h2, fun l h5 h6 => ?_⟩
    rcases h5.eq_or_lt with rfl | h5
    exacts [h.1, h3 l h5 h6]

end OwnPattern

/-- A pattern on a product of four note clocks, as numbers. -/
structure Sheet where
  /-- One less than the sizes of the note clocks. -/
  sizes : ℕ × ℕ × ℕ × ℕ
  /-- The classes of the four steps. -/
  e : Fin 4 → ℕ × ℕ × ℕ × ℕ
  /-- What each walk comes back higher by, in the four steps. -/
  v : Fin 3 → Fin 4 → ℤ
  /-- For each walk, the move from each class. -/
  next : Fin 3 → List ℕ
  /-- For each walk, when it meets each class. -/
  pos : Fin 3 → List ℕ

namespace Sheet

variable (T : Sheet)

/-- The classes. -/
abbrev Q : Type := ZMod (T.sizes.1 + 1) × ZMod (T.sizes.2.1 + 1) × ZMod (T.sizes.2.2.1 + 1) ×
  ZMod (T.sizes.2.2.2 + 1)

/-- The number of a class in the lists. -/
def index (X : T.Q) : ℕ :=
  ((X.1.val * (T.sizes.2.1 + 1) + X.2.1.val) * (T.sizes.2.2.1 + 1) + X.2.2.1.val) *
    (T.sizes.2.2.2 + 1) + X.2.2.2.val

/-- The class of the step `i`. -/
def step (i : Fin 4) : T.Q := ((T.e i).1, (T.e i).2.1, (T.e i).2.2.1, (T.e i).2.2.2)

/-- The sheet as a pattern. -/
def pattern : OwnPattern T.Q where
  e := T.step
  next i X := Fin.ofNat 6 ((T.next i).getD (T.index X) 0)

/-- The number of classes. -/
def size : ℕ := (T.sizes.1 + 1) * ((T.sizes.2.1 + 1) * ((T.sizes.2.2.1 + 1) * (T.sizes.2.2.2 + 1)))

/-- What the kernel checks. -/
def Good : Prop :=
  3 ≤ T.size ∧
    (∀ i, OwnPattern.follow (K := T.pattern) (fun i X => (T.pos i).getD (T.index X) 0) T.v i
      T.size 0 0 0 0 0 0) ∧
    (∀ i j, i ≠ j → ∀ X, T.pattern.next i X ≠ T.pattern.next j X ∧
      T.pattern.next j (X + val T.step (T.pattern.next i X)) ≠ back (T.pattern.next i X)) ∧
    ∀ X k, ∃ i, T.pattern.next i X = k ∨ T.pattern.next i (X + val T.step k) = back k

instance : Decidable T.Good := by unfold Good; infer_instance

variable {T}

theorem Good.ok (h : T.Good) :
    T.pattern.Ok T.size ∧ ∀ i j, T.pattern.count T.size i j = T.v i j := by
  obtain ⟨-, h1, h2, h3⟩ := h
  have key := fun i => OwnPattern.of_follow (K := T.pattern) (n := 0) (i := i) (h1 i)
  simp only [zero_add] at key
  refine ⟨⟨by simp [size, ZMod.card], fun i => (key i).1, fun i n hn n' hn' h => ?_, h2, h3⟩,
    fun i => (key i).2.1⟩
  rw [← (key i).2.2 n (Nat.zero_le _) hn, ← (key i).2.2 n' (Nat.zero_le _) hn', h]

/-- **A sheet serves every group above it.** `φ` sends `s`, `r`, `a`, `b` to the steps of the sheet,
and the multiples of `g` are its kernel. If the sum of moves of each walk generates them, the graph
splits into three Hamilton cycles. -/
theorem Good.isHamiltonDecomposableInto {A : Type v} [AddCommGroup A] [Finite A] {g s r a b : A}
    (h : T.Good) (φ : A →+ T.Q) (ker : ∀ x, φ x = 0 ↔ x ∈ AddSubgroup.zmultiples g)
    (hs : φ s = T.step 0) (hr : φ r = T.step 1) (h2 : φ a = T.step 2) (h3 : φ b = T.step 3)
    (ha : a + a = 0) (hb : b + b = 0) (a0 : a ≠ 0) (b0 : b ≠ 0) (six : [s, -s, r, -r, a, b].Nodup)
    (hg : ∀ i, g ∈
      AddSubgroup.zmultiples (T.v i 0 • s + T.v i 1 • r + T.v i 2 • a + T.v i 3 • b)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  obtain ⟨ok, cnt⟩ := h.ok
  refine OwnPattern.isHamiltonDecomposableInto_of_mem ok h.1 φ ker (fun i => ?_) ha hb a0 b0 six
    fun i => ?_
  · fin_cases i
    exacts [hs, hr, h2, h3]
  · simp only [cnt, Fin.sum_univ_four]
    exact hg i

end Sheet

end OwnPatterns
