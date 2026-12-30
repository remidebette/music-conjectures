module

public import MusicConjectures.Paths.SixOwnStocks

/-!
# Six neighbours, all six their own opposites

**`isHamiltonDecomposableInto_of_six_own_opposites`**: `a`, `b`, `c`, `d`, `e` and `f` are six
different elements, none 0, that generate a commutative group, and twice each of them is 0. The
graph splits into three Hamilton cycles.

The group has 8, 16, 32 or 64 elements. Some of the six generate it with no relation between
them, and the others are sums of these. For each choice of the others the kernel has checked
three tours (`SixOwnStocks.lean`).
-/

@[expose] public section

namespace SixOwn

open SimpleGraph

universe v

/-- Six different steps, none 0, are those of a piece of the list. -/
def Fits (ps : List Piece) (L : List ℕ) : Prop :=
  L.Nodup ∧ 0 ∉ L → ∃ T ∈ ps, (∀ j, T.step j ∈ L) ∧ ∀ w ∈ L, ∃ j, T.step j = w

instance (ps : List Piece) (L : List ℕ) : Decidable (Fits ps L) := by unfold Fits; infer_instance

theorem cover3 : ∀ x < 8, ∀ y < 8, ∀ z < 8, Fits pieces3 [1, 2, 4, x, y, z] := by
  decide +kernel

theorem cover4 : ∀ x < 16, ∀ y < 16, Fits pieces4 [1, 2, 4, 8, x, y] := by
  decide +kernel

theorem cover5 : ∀ x < 32, Fits pieces5 [1, 2, 4, 8, 16, x] := by
  decide +kernel

theorem cover6 : Fits pieces6 [1, 2, 4, 8, 16, 32] := by
  decide +kernel

variable {A : Type v} [AddCommGroup A]

/-- The six elements in the order `σ`. -/
def order (a : Fin 6 → A) (σ : Equiv.Perm (Fin 6)) (i : ℕ) : A :=
  if h : i < 6 then a (σ ⟨i, h⟩) else 0

/-- The first `k` have no relation between them. -/
def Free (a : Fin 6 → A) (k : ℕ) (σ : Equiv.Perm (Fin 6)) : Prop :=
  ∀ n < 2 ^ k, sum (order a σ) k n = 0 → n = 0

theorem sum_mod (v : ℕ → A) (k n : ℕ) : sum v k (n % 2 ^ k) = sum v k n :=
  Finset.sum_congr rfl fun i hi => by
    rw [Nat.testBit_mod_two_pow, decide_eq_true (Finset.mem_range.1 hi), Bool.true_and]

theorem sum_congr {v v' : ℕ → A} {k : ℕ} (h : ∀ i < k, v i = v' i) (n : ℕ) :
    sum v k n = sum v' k n :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

theorem Free.inj {a : Fin 6 → A} {k : ℕ} {σ : Equiv.Perm (Fin 6)} (h : Free a k σ)
    (two : ∀ x : A, x + x = 0) {m n : ℕ} (hm : m < 2 ^ k) (hn : n < 2 ^ k)
    (e : sum (order a σ) k m = sum (order a σ) k n) : m = n := by
  have := h (m ^^^ n) (Nat.xor_lt_two_pow hm hn) (by rw [sum_xor two, e, two])
  rw [← Nat.xor_zero m, ← Nat.xor_self n, ← Nat.xor_assoc, this, Nat.zero_xor]

/-- If `x + y = 0` and `2 y = 0` then `x = y`. -/
theorem eq_of_sum {x y : A} (two : y + y = 0) (h : x + y = 0) : x = y :=
  add_right_cancel (h.trans two.symm)

/-- Some of the six, with no relation between them, give the others as sums. -/
theorem exists_free (a : Fin 6 → A) (two : ∀ x : A, x + x = 0) : ∃ k ≤ 6, ∃ σ : Equiv.Perm (Fin 6),
    Free a k σ ∧ ∀ j, ∃ n < 2 ^ k, sum (order a σ) k n = a (σ j) := by
  classical
  let k := Nat.findGreatest (fun k => ∃ σ, Free a k σ) 6
  have hk : ∃ σ, Free a k σ := Nat.findGreatest_spec (P := fun k => ∃ σ, Free a k σ) (Nat.zero_le 6)
    ⟨1, fun n hn _ => by simpa using hn⟩
  obtain ⟨σ, h⟩ := hk
  refine ⟨k, Nat.findGreatest_le 6, σ, h, fun j => ?_⟩
  by_cases hj : j.1 < k
  · refine ⟨2 ^ j.1, Nat.pow_lt_pow_right (by omega) hj, ?_⟩
    rw [sum_two_pow hj, order, dite_eq_left j.2]
  by_contra no
  push Not at no
  have k6 : k < 6 := by omega
  refine Nat.findGreatest_is_greatest (P := fun k => ∃ σ, Free a k σ) (n := 6) (k := k + 1)
    (Nat.lt_succ_self k) k6 ⟨(Equiv.swap j ⟨k, k6⟩).trans σ, fun n hn hs => ?_⟩
  have old : ∀ i < k, order a ((Equiv.swap j ⟨k, k6⟩).trans σ) i = order a σ i := fun i hi => by
    rw [order, order, dite_eq_left (hi.trans k6), dite_eq_left (hi.trans k6), Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne]
    · rintro rfl; exact hj hi
    · intro e; exact absurd (congrArg Fin.val e) hi.ne
  have new : order a ((Equiv.swap j ⟨k, k6⟩).trans σ) k = a (σ j) := by
    rw [order, dite_eq_left k6, Equiv.trans_apply, Equiv.swap_apply_right]
  rw [sum, Finset.sum_range_succ, ← sum, sum_congr old, new, ← sum_mod] at hs
  have small : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  cases hb : n.testBit k
  · rw [hb] at hs
    have h0 := h _ small (by simpa using hs)
    have : n < 2 ^ k := by
      by_contra hge
      have := Nat.testBit_two_pow_add_eq (n - 2 ^ k) k
      rw [Nat.add_sub_cancel' (by omega), hb] at this
      have h1 : (n - 2 ^ k).testBit k = false :=
        Nat.testBit_lt_two_pow (by rw [pow_succ] at hn; omega)
      simp [h1] at this
    rwa [Nat.mod_eq_of_lt this] at h0
  · rw [hb] at hs
    exact absurd (eq_of_sum (two _) (by simpa using hs)) (no _ small)

/-- **Six steps equal to their own opposite**: three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_six [Finite A] {a : Fin 6 → A} (ha : ∀ j, a j + a j = 0)
    (nz : ∀ j, a j ≠ 0) (inj : Function.Injective a)
    (gen : AddSubgroup.closure (Set.range a) = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (Set.range a)) 3 := by
  have two : ∀ x : A, x + x = 0 := fun x => by
    have hx : x ∈ AddSubgroup.closure (Set.range a) := gen ▸ AddSubgroup.mem_top x
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact ha j
    | zero => exact add_zero 0
    | add x y _ _ h1 h2 => rw [add_add_add_comm, h1, h2, add_zero]
    | neg x _ h => rw [← neg_add, h, neg_zero]
  obtain ⟨k, k6, σ, free, all⟩ := exists_free a two
  choose x x_lt hx using all
  have x_inj : Function.Injective x := fun i j h => σ.injective (inj (by rw [← hx, ← hx, h]))
  have x_nz : ∀ j, x j ≠ 0 := fun j h => nz (σ j) (by rw [← hx, h, sum_zero])
  have x_pow : ∀ j : Fin 6, j.1 < k → x j = 2 ^ j.1 := fun j hj =>
    free.inj two (x_lt j) (Nat.pow_lt_pow_right (by omega) hj) (by
      rw [hx, sum_two_pow hj, order, dite_eq_left j.2])
  have sur : ∀ y, ∃ n < 2 ^ k, sum (order a σ) k n = y := fun y => by
    have hy : y ∈ AddSubgroup.closure (Set.range a) := gen ▸ AddSubgroup.mem_top y
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact ⟨x (σ.symm j), x_lt _, by rw [hx, Equiv.apply_symm_apply]⟩
    | zero => exact ⟨0, by positivity, sum_zero k⟩
    | add y z _ _ h1 h2 =>
      obtain ⟨m, hm, rfl⟩ := h1
      obtain ⟨n, hn, rfl⟩ := h2
      exact ⟨m ^^^ n, Nat.xor_lt_two_pow hm hn, sum_xor two k m n⟩
    | neg y _ h => rwa [neg_eq_of_add_eq_zero_left (two y)]
  have k3 : 3 ≤ k := by
    have : Fintype.card (Fin 6) ≤ Fintype.card (Fin (2 ^ k)) :=
      Fintype.card_le_of_injective (fun j => (⟨x j, x_lt j⟩ : Fin (2 ^ k)))
        fun i j h => x_inj (congrArg Fin.val h)
    rw [Fintype.card_fin, Fintype.card_fin] at this
    by_contra h
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show k ≤ 2 by omega)
    omega
  suffices ∃ T : Piece, T.Ok k ∧ (∀ j, T.step j ∈ [x 0, x 1, x 2, x 3, x 4, x 5]) ∧
      ∀ w ∈ [x 0, x 1, x 2, x 3, x 4, x 5], ∃ j, T.step j = w by
    obtain ⟨T, ok, t1, t2⟩ := this
    have e : Set.range a = Set.range fun j => sum (order a σ) k (T.step j) := by
      ext y
      constructor
      · rintro ⟨j, rfl⟩
        obtain ⟨i, hi⟩ := t2 (x (σ.symm j)) (by
          generalize σ.symm j = j; fin_cases j <;> simp)
        exact ⟨i, by simp only [hi, hx, Equiv.apply_symm_apply]⟩
      · rintro ⟨j, rfl⟩
        have := t1 j
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with h | h | h | h | h | h <;> exact ⟨_, by simp only [h, hx]; rfl⟩
    rw [e]
    exact ok.isHamiltonDecomposableInto two sur fun m hm n hn h => free.inj two hm hn h
  have nodup : [x 0, x 1, x 2, x 3, x 4, x 5].Nodup := by
    have := List.nodup_ofFn.2 x_inj
    simpa [List.ofFn_succ] using this
  have no : 0 ∉ [x 0, x 1, x 2, x 3, x 4, x 5] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(x_nz 0).symm, (x_nz 1).symm, (x_nz 2).symm, (x_nz 3).symm, (x_nz 4).symm,
      (x_nz 5).symm⟩
  obtain rfl | rfl | rfl | rfl : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  · have p := fun j h => x_pow j h
    rw [p 0 (by decide), p 1 (by decide), p 2 (by decide)] at nodup no ⊢
    obtain ⟨T, hT, t⟩ := cover3 (x 3) (x_lt 3) (x 4) (x_lt 4) (x 5) (x_lt 5) ⟨nodup, no⟩
    exact ⟨T, pieces3_ok T hT, t⟩
  · have p := fun j h => x_pow j h
    rw [p 0 (by decide), p 1 (by decide), p 2 (by decide),
      p 3 (by decide)] at nodup no ⊢
    obtain ⟨T, hT, t⟩ := cover4 (x 4) (x_lt 4) (x 5) (x_lt 5) ⟨nodup, no⟩
    exact ⟨T, pieces4_ok T hT, t⟩
  · have p := fun j h => x_pow j h
    rw [p 0 (by decide), p 1 (by decide), p 2 (by decide),
      p 3 (by decide), p 4 (by decide)] at nodup no ⊢
    obtain ⟨T, hT, t⟩ := cover5 (x 5) (x_lt 5) ⟨nodup, no⟩
    exact ⟨T, pieces5_ok T hT, t⟩
  · have p := fun j h => x_pow j h
    rw [p 0 (by decide), p 1 (by decide), p 2 (by decide),
      p 3 (by decide), p 4 (by decide), p 5 (by decide)] at nodup no ⊢
    obtain ⟨T, hT, t⟩ := cover6 ⟨nodup, no⟩
    exact ⟨T, pieces6_ok T hT, t⟩

/-- **Six neighbours, all their own opposites**: three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_six_own_opposites [Finite A] {a b c d e f : A}
    (two : a + a = 0 ∧ b + b = 0 ∧ c + c = 0 ∧ d + d = 0 ∧ e + e = 0 ∧ f + f = 0)
    (six : [0, a, b, c, d, e, f].Nodup) (gen : AddSubgroup.closure {a, b, c, d, e, f} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c, d, e, f}) 3 := by
  have r : ({a, b, c, d, e, f} : Set A) = Set.range ![a, b, c, d, e, f] := by
    ext y
    simp only [Matrix.range_cons, Matrix.range_empty, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_union, Set.mem_empty_iff_false, or_false]
  obtain ⟨h0, six⟩ := List.nodup_cons.1 six
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h0
  rw [r] at gen ⊢
  refine isHamiltonDecomposableInto_of_six (fun j => ?_) (fun j => ?_) ?_ gen
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := two
    fin_cases j <;> assumption
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h0
    fin_cases j
    exacts [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6]
  · exact List.nodup_ofFn.1 (by simpa [List.ofFn_succ] using six)

end SixOwn
