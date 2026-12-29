module

public import MusicConjectures.Paths.LiftedPattern

/-!
# Three tours given by a pattern on a product of three note clocks

`LiftedPattern.lean` turns three closed walks on a finite group `Q` into three Hamilton cycles on
every finite commutative group that maps onto `Q`, when the multiples of one element `g` are the
kernel. Its check compares the places of a walk two by two. Here the pattern also lists when each
walk meets each class, so that one pass along the walk is enough, and patterns on 64 or 72 classes
are quick to check.

* `Sheet`: a pattern on `ZMod k × ZMod m × ZMod n`, as lists of numbers, with the three walks `v`
  higher when they close: each takes the step `j` forwards `v j` times more than backwards.
* `Sheet.Good`: what the kernel checks.
* **`Sheet.Good.isHamiltonDecomposableInto`**: a homomorphism onto the product that sends the steps
  to those of the sheet, with the multiples of `g` as kernel. If `v 0 s + v 1 r + v 2 t` generates
  the multiples of `g`, there are three Hamilton cycles.
* `Sheet.Good.isHamiltonDecomposableInto_of_equiv`: the same for an isomorphism, with no
  condition on `v`.

The sheets are in `QuotientSheets1.lean` and `QuotientSheets3.lean`. The method is our own.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph

universe v

namespace Pattern

variable {Q : Type*} [AddCommGroup Q] (K : Pattern Q)

/-- One pass along the walk `i`: `m` moves from the class `X`, met at the time `n`, with the counts
of the three steps so far. `pos` tells when the walk meets a class. -/
def follow [DecidableEq Q] (pos : Fin 3 → Q → ℕ) (v : Fin 3 → ℤ) (i : Fin 3) :
    ℕ → ℕ → Q → ℤ → ℤ → ℤ → Bool
  | 0, _, X, x, y, z => decide (X = 0) && decide (x = v 0) && decide (y = v 1) && decide (z = v 2)
  | m + 1, n, X, x, y, z => decide (pos i X = n) &&
      follow pos v i m (n + 1) (X + (K.next i X).val K.e) (x + (K.next i X).count 0)
        (y + (K.next i X).count 1) (z + (K.next i X).count 2)

variable {K}

theorem of_follow [DecidableEq Q] {pos : Fin 3 → Q → ℕ} {v : Fin 3 → ℤ} {i : Fin 3} {m n : ℕ}
    (h : K.follow pos v i m n (K.walk i n) (K.count n i 0) (K.count n i 1) (K.count n i 2)) :
    K.walk i (n + m) = 0 ∧ (∀ j, K.count (n + m) i j = v j) ∧
      ∀ l, n ≤ l → l < n + m → pos i (K.walk i l) = l := by
  induction m generalizing n with
  | zero =>
    simp only [follow, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨h1, fun j => ?_, fun l h5 h6 => by omega⟩
    fin_cases j
    exacts [h2, h3, h4]
  | succ m ih =>
    simp only [follow, Bool.and_eq_true, decide_eq_true_eq] at h
    have c : ∀ j, K.count (n + 1) i j = K.count n i j + (K.next i (K.walk i n)).count j := fun j =>
      Finset.sum_range_succ _ _
    obtain ⟨h1, h2, h3⟩ := ih (n := n + 1) (by rw [c, c, c]; exact h.2)
    rw [show n + 1 + m = n + (m + 1) by omega] at h1 h2 h3
    refine ⟨h1, h2, fun l h5 h6 => ?_⟩
    rcases h5.eq_or_lt with rfl | h5
    exacts [h.1, h3 l h5 h6]

end Pattern

/-- A pattern on `ZMod (k + 1) × ZMod (m + 1) × ZMod (n + 1)`, as numbers. -/
structure Sheet where
  /-- One less than the size of the first note clock. -/
  k : ℕ
  /-- One less than the size of the second. -/
  m : ℕ
  /-- One less than the size of the third. -/
  n : ℕ
  /-- The classes of the three steps. -/
  e : Fin 3 → ℕ × ℕ × ℕ
  /-- What each walk comes back higher by, in the three steps. -/
  v : Fin 3 → ℤ
  /-- For each walk, the move from each class: `2 j` for the step `j`, `2 j + 1` for its
  opposite. -/
  next : Fin 3 → List ℕ
  /-- For each walk, when it meets each class. -/
  pos : Fin 3 → List ℕ

namespace Sheet

variable (T : Sheet)

/-- The classes. -/
abbrev Q : Type := ZMod (T.k + 1) × ZMod (T.m + 1) × ZMod (T.n + 1)

/-- The number of a class in the lists. -/
def index (X : T.Q) : ℕ := (X.1.val * (T.m + 1) + X.2.1.val) * (T.n + 1) + X.2.2.val

/-- The class of the step `i`. -/
def step (i : Fin 3) : T.Q := ((T.e i).1, (T.e i).2.1, (T.e i).2.2)

/-- A move from its number. -/
def move : ℕ → Move
  | 0 => (0, true)
  | 1 => (0, false)
  | 2 => (1, true)
  | 3 => (1, false)
  | 4 => (2, true)
  | _ => (2, false)

/-- The sheet as a pattern. -/
def pattern : Pattern T.Q where
  e := T.step
  next i X := move ((T.next i).getD (T.index X) 0)

/-- The number of classes. -/
def size : ℕ := (T.k + 1) * ((T.m + 1) * (T.n + 1))

/-- What the kernel checks. -/
def Good : Prop :=
  3 ≤ T.size ∧
    (∀ i, T.pattern.follow (fun i X => (T.pos i).getD (T.index X) 0) T.v i T.size 0 0 0 0 0) ∧
    (∀ i j, i ≠ j → ∀ X, T.pattern.next i X ≠ T.pattern.next j X ∧
      T.pattern.next j (X + (T.pattern.next i X).val T.step) ≠
        ((T.pattern.next i X).1, !(T.pattern.next i X).2)) ∧
    ∀ X k, ∃ i, T.pattern.next i X = (k, true) ∨ T.pattern.next i (X + T.step k) = (k, false)

instance : Decidable T.Good := by unfold Good; infer_instance

variable {T}

theorem Good.ok (h : T.Good) : T.pattern.Ok T.size ∧ ∀ i j, T.pattern.count T.size i j = T.v j := by
  obtain ⟨-, h1, h2, h3⟩ := h
  have key := fun i => Pattern.of_follow (K := T.pattern) (n := 0) (i := i) (h1 i)
  simp only [zero_add] at key
  refine ⟨⟨by simp [size, ZMod.card], fun i => (key i).1, fun i n hn n' hn' h => ?_, h2, h3⟩,
    fun i => (key i).2.1⟩
  rw [← (key i).2.2 n (Nat.zero_le _) hn, ← (key i).2.2 n' (Nat.zero_le _) hn', h]

variable {A : Type v} [AddCommGroup A] [Finite A] {g s r t : A}

/-- **A sheet serves every group above it.** `φ` sends `s`, `r`, `t` to the steps of the sheet, the
multiples of `g` are its kernel, and `v 0 s + v 1 r + v 2 t` generates them. If `±s`, `±r`, `±t` are
six different elements, the graph splits into three Hamilton cycles. -/
theorem Good.isHamiltonDecomposableInto (h : T.Good) (φ : A →+ T.Q)
    (ker : ∀ x, φ x = 0 ↔ x ∈ AddSubgroup.zmultiples g) (hs : φ s = T.step 0) (hr : φ r = T.step 1)
    (ht : φ t = T.step 2) (s2 : s + s ≠ 0) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (sr : s ≠ r)
    (st : s ≠ t) (rt : r ≠ t) (sr' : s + r ≠ 0) (st' : s + t ≠ 0) (rt' : r + t ≠ 0)
    (hg : g ∈ AddSubgroup.zmultiples (T.v 0 • s + T.v 1 • r + T.v 2 • t)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  obtain ⟨ok, cnt⟩ := h.ok
  refine Pattern.isHamiltonDecomposableInto_of_mem ok h.1 φ ker (fun i => ?_) s2 r2 t2 sr st rt sr'
    st' rt' fun i => ?_
  · fin_cases i
    exacts [hs, hr, ht]
  · simp only [cnt, Fin.sum_univ_three]
    exact hg

/-- The same when `φ` is an isomorphism. -/
theorem Good.isHamiltonDecomposableInto_of_equiv (h : T.Good) (φ : A ≃+ T.Q) (hs : φ s = T.step 0)
    (hr : φ r = T.step 1) (ht : φ t = T.step 2) (s2 : s + s ≠ 0) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0)
    (sr : s ≠ r) (st : s ≠ t) (rt : r ≠ t) (sr' : s + r ≠ 0) (st' : s + t ≠ 0) (rt' : r + t ≠ 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 :=
  h.isHamiltonDecomposableInto (g := 0) φ.toAddMonoidHom (fun x => by simp) hs hr ht s2 r2 t2 sr st
    rt sr' st' rt' (zero_mem _)

end Sheet

end LiftedTours
