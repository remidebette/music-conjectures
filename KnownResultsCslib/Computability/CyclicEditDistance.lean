module

public import CslibFrontier.Algorithms.Lean.EditDistance.TraceEquivalence
public import Mathlib.Data.List.Cycle

/-!
# Cyclic edit distance

The *cyclic edit distance* between two words is the least edit distance between a rotation of the
first and a rotation of the second. It compares loops, which have no first letter. This file shows
that rotating one side is enough: the least edit distance from a rotation of `x` to `y` itself is
already the least over rotations of both (`cyclicEditDist_le_editDist`,
`exists_isRotated_editDist_eq_left`, `exists_isRotated_editDist_eq_right`). The reason is that an
edit script, cut where the target word is cut, can be put back together the other way round: its
two halves then turn a rotation of the source into the target uncut, at the same cost.

It follows that the cyclic edit distance depends only on the two words up to rotation
(`cyclicEditDist_congr`), so it is a function on Mathlib's `Cycle` (`cycleEditDist`). For letter
costs that satisfy the triangle inequality it satisfies it too (`cyclicEditDist_triangle`). It is
symmetric for symmetric costs (`cyclicEditDist_comm`), and it is zero exactly on rotations of
each other when every operation other than keeping a letter costs something
(`cyclicEditDist_eq_zero_iff`). So on cycles it is a metric (`cycleEditDist_comm`,
`cycleEditDist_triangle`, `cycleEditDist_eq_zero_iff`).

The edit distance, its scripts and its metric laws are cslib-frontier's
(`CslibFrontier/Algorithms/Lean/EditDistance/Basic.lean`, `TraceEquivalence.lean`).

## References

* P. Charalampopoulos, S. P. Pissis, J. Radoszewski, W. Rytter, T. Waleń, W. Zuba, *Approximate
  Circular Pattern Matching Under Edit Distance*, STACS 2024, https://ir.cwi.nl/pub/34041/34041.pdf,
  p. 24:2: the edit distance up to rotation, and that rotating one of the two words is enough.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.EditDistance

open EditScript List

variable {α : Type*} (C : Costs α)

/-- A script whose letters, read by `F`, spell `u ++ v` splits into a part spelling `u` and a part
spelling `v`, when every operation contributes at most one letter. -/
private theorem exists_split {F : EditScript α → List α} {f : EditOp α → List α}
    (hnil : F [] = []) (hcons : ∀ o s, F (o :: s) = f o ++ F s) (hf : ∀ o, (f o).length ≤ 1) :
    ∀ (s : EditScript α) (u v : List α), F s = u ++ v →
      ∃ s₁ s₂, s = s₁ ++ s₂ ∧ F s₁ = u ∧ F s₂ = v := by
  intro s
  induction s with
  | nil =>
    intro u v h
    rw [hnil, eq_comm, List.append_eq_nil_iff] at h
    exact ⟨[], [], rfl, by rw [hnil, h.1], by rw [hnil, h.2]⟩
  | cons o s ih =>
    intro u v h
    rw [hcons] at h
    cases u with
    | nil => exact ⟨[], o :: s, rfl, hnil, by rw [hcons]; simpa using h⟩
    | cons b u =>
      have hlen := hf o
      match hfo : f o with
      | [] =>
        rw [hfo, List.nil_append] at h
        obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ := ih (b :: u) v h
        exact ⟨o :: s₁, s₂, rfl, by rw [hcons, hfo, h₁, List.nil_append], h₂⟩
      | [c] =>
        rw [hfo, List.singleton_append, List.cons_append, List.cons.injEq] at h
        obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ := ih u v h.2
        exact ⟨o :: s₁, s₂, rfl, by rw [hcons, hfo, h₁, h.1, List.singleton_append], h₂⟩
      | _ :: _ :: _ => rw [hfo] at hlen; simp at hlen

private theorem length_src_le (o : EditOp α) : o.src.length ≤ 1 := by
  cases o <;> simp [EditOp.src]

private theorem length_tgt_le (o : EditOp α) : o.tgt.length ≤ 1 := by
  cases o <;> simp [EditOp.tgt]

/-- Rotating the target can be traded for rotating the source, at no extra cost. -/
theorem exists_isRotated_editDist_le_rotate_right (x y : List α) (n : ℕ) :
    ∃ x', x' ~r x ∧ editDist C x' y ≤ editDist C x (y.rotate n) := by
  have hsrc := src_optScript C x (y.rotate n)
  have htgt := tgt_optScript C x (y.rotate n)
  have hcost := cost_optScript C x (y.rotate n)
  generalize optScript C x (y.rotate n) = s at hsrc htgt hcost
  rw [rotate_eq_drop_append_take_mod] at htgt
  obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ :=
    exists_split tgt_nil tgt_cons length_tgt_le s _ _ htgt
  refine ⟨(s₂ ++ s₁).src, ?_, ?_⟩
  · rw [src_append, ← hsrc, src_append]
    exact isRotated_append
  · calc editDist C (s₂ ++ s₁).src y = editDist C (s₂ ++ s₁).src (s₂ ++ s₁).tgt := by
          rw [tgt_append, h₁, h₂, take_append_drop]
      _ ≤ (s₂ ++ s₁).cost C := editDist_le_cost C _
      _ = editDist C x (y.rotate n) := by rw [← hcost, cost_append, cost_append, add_comm]

/-- Rotating the source can be traded for rotating the target, at no extra cost. -/
theorem exists_isRotated_editDist_le_rotate_left (x y : List α) (n : ℕ) :
    ∃ y', y' ~r y ∧ editDist C x y' ≤ editDist C (x.rotate n) y := by
  have hsrc := src_optScript C (x.rotate n) y
  have htgt := tgt_optScript C (x.rotate n) y
  have hcost := cost_optScript C (x.rotate n) y
  generalize optScript C (x.rotate n) y = s at hsrc htgt hcost
  rw [rotate_eq_drop_append_take_mod] at hsrc
  obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ :=
    exists_split src_nil src_cons length_src_le s _ _ hsrc
  refine ⟨(s₂ ++ s₁).tgt, ?_, ?_⟩
  · rw [tgt_append, ← htgt, tgt_append]
    exact isRotated_append
  · calc editDist C x (s₂ ++ s₁).tgt = editDist C (s₂ ++ s₁).src (s₂ ++ s₁).tgt := by
          rw [src_append, h₁, h₂, take_append_drop]
      _ ≤ (s₂ ++ s₁).cost C := editDist_le_cost C _
      _ = editDist C (x.rotate n) y := by rw [← hcost, cost_append, cost_append, add_comm]

/-- The cyclic edit distance: the least edit distance from a rotation of `x` to `y`. By
`cyclicEditDist_le_editDist` it is also the least over rotations of both words. -/
def cyclicEditDist (x y : List α) : ℕ :=
  (Finset.range (x.length + 1)).inf' ⟨0, by simp⟩ fun i => editDist C (x.rotate i) y

private theorem exists_mem_range_rotate_eq {x x' : List α} (h : x' ~r x) :
    ∃ i ∈ Finset.range (x.length + 1), x.rotate i = x' := by
  obtain ⟨n, hn⟩ := h.symm
  cases x with
  | nil => exact ⟨0, by simp, by simpa using hn⟩
  | cons a x =>
    refine ⟨n % (a :: x).length, Finset.mem_range.2 ?_, by rw [rotate_mod, hn]⟩
    exact (Nat.mod_lt _ (by simp)).trans (Nat.lt_succ_self _)

theorem cyclicEditDist_le_editDist {x x' y y' : List α} (hx : x' ~r x) (hy : y' ~r y) :
    cyclicEditDist C x y ≤ editDist C x' y' := by
  obtain ⟨n, rfl⟩ := hy.symm
  obtain ⟨x'', hx'', hle⟩ := exists_isRotated_editDist_le_rotate_right C x' y n
  obtain ⟨i, hi, hrot⟩ := exists_mem_range_rotate_eq (hx''.trans hx)
  exact (Finset.inf'_le _ hi).trans (by rw [hrot]; exact hle)

theorem exists_isRotated_editDist_eq_left (x y : List α) :
    ∃ x', x' ~r x ∧ cyclicEditDist C x y = editDist C x' y := by
  obtain ⟨i, -, he⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (x.length + 1)) ⟨0, by simp⟩
    fun i => editDist C (x.rotate i) y
  exact ⟨x.rotate i, IsRotated.symm (⟨i, rfl⟩ : x ~r x.rotate i), he⟩

theorem exists_isRotated_editDist_eq_right (x y : List α) :
    ∃ y', y' ~r y ∧ cyclicEditDist C x y = editDist C x y' := by
  obtain ⟨x', hx', he⟩ := exists_isRotated_editDist_eq_left C x y
  obtain ⟨n, rfl⟩ := hx'.symm
  obtain ⟨y', hy', hle⟩ := exists_isRotated_editDist_le_rotate_left C x y n
  exact ⟨y', hy', le_antisymm (cyclicEditDist_le_editDist C (IsRotated.refl x) hy')
    (hle.trans he.symm.le)⟩

/-- The cyclic edit distance depends only on the words up to rotation. -/
theorem cyclicEditDist_congr {x x₂ y y₂ : List α} (hx : x ~r x₂) (hy : y ~r y₂) :
    cyclicEditDist C x y = cyclicEditDist C x₂ y₂ := by
  apply le_antisymm
  · obtain ⟨x', hx', he⟩ := exists_isRotated_editDist_eq_left C x₂ y₂
    rw [he]
    exact cyclicEditDist_le_editDist C (hx'.trans hx.symm) hy.symm
  · obtain ⟨x', hx', he⟩ := exists_isRotated_editDist_eq_left C x y
    rw [he]
    exact cyclicEditDist_le_editDist C (hx'.trans hx) hy

theorem cyclicEditDist_comm (hC : C.IsSymmetric) (x y : List α) :
    cyclicEditDist C x y = cyclicEditDist C y x := by
  have key (x y : List α) : cyclicEditDist C y x ≤ cyclicEditDist C x y := by
    obtain ⟨x', hx', he⟩ := exists_isRotated_editDist_eq_left C x y
    rw [he, editDist_comm C hC]
    exact cyclicEditDist_le_editDist C (IsRotated.refl y) hx'
  exact le_antisymm (key y x) (key x y)

theorem cyclicEditDist_triangle (hC : C.IsMetric) (x y z : List α) :
    cyclicEditDist C x z ≤ cyclicEditDist C x y + cyclicEditDist C y z := by
  obtain ⟨x', hx', h₁⟩ := exists_isRotated_editDist_eq_left C x y
  obtain ⟨z', hz', h₂⟩ := exists_isRotated_editDist_eq_right C y z
  rw [h₁, h₂]
  exact (cyclicEditDist_le_editDist C hx' hz').trans (editDist_triangle C hC x' y z')

theorem cyclicEditDist_eq_zero_iff (hsub_self : ∀ a, C.sub a a = 0)
    (hdel : ∀ a, 0 < C.del a) (hins : ∀ b, 0 < C.ins b)
    (hsub_pos : ∀ {a b}, a ≠ b → 0 < C.sub a b) {x y : List α} :
    cyclicEditDist C x y = 0 ↔ x ~r y := by
  constructor
  · intro h
    obtain ⟨x', hx', he⟩ := exists_isRotated_editDist_eq_left C x y
    rw [he, editDist_eq_zero_iff C hsub_self hdel hins hsub_pos] at h
    exact (h ▸ hx').symm
  · intro h
    refine Nat.eq_zero_of_le_zero ?_
    exact (cyclicEditDist_le_editDist C h.symm (IsRotated.refl y)).trans_eq
      (editDist_self_eq_zero C hsub_self y)

/-- The cyclic edit distance between two cycles. -/
def cycleEditDist : Cycle α → Cycle α → ℕ :=
  Quotient.lift₂ (s₁ := IsRotated.setoid α) (s₂ := IsRotated.setoid α) (cyclicEditDist C)
    fun _ _ _ _ hx hy => cyclicEditDist_congr C hx hy

@[simp] theorem cycleEditDist_coe (x y : List α) :
    cycleEditDist C (x : Cycle α) (y : Cycle α) = cyclicEditDist C x y := rfl

theorem cycleEditDist_comm (hC : C.IsSymmetric) (c₁ c₂ : Cycle α) :
    cycleEditDist C c₁ c₂ = cycleEditDist C c₂ c₁ :=
  Quotient.inductionOn₂ (s₁ := IsRotated.setoid α) (s₂ := IsRotated.setoid α) c₁ c₂
    fun x y => cyclicEditDist_comm C hC x y

theorem cycleEditDist_triangle (hC : C.IsMetric) (c₁ c₂ c₃ : Cycle α) :
    cycleEditDist C c₁ c₃ ≤ cycleEditDist C c₁ c₂ + cycleEditDist C c₂ c₃ :=
  Quotient.inductionOn₃ (s₁ := IsRotated.setoid α) (s₂ := IsRotated.setoid α)
    (s₃ := IsRotated.setoid α) c₁ c₂ c₃ fun x y z => cyclicEditDist_triangle C hC x y z

theorem cycleEditDist_eq_zero_iff (hsub_self : ∀ a, C.sub a a = 0)
    (hdel : ∀ a, 0 < C.del a) (hins : ∀ b, 0 < C.ins b)
    (hsub_pos : ∀ {a b}, a ≠ b → 0 < C.sub a b) {c₁ c₂ : Cycle α} :
    cycleEditDist C c₁ c₂ = 0 ↔ c₁ = c₂ :=
  Quotient.inductionOn₂ (s₁ := IsRotated.setoid α) (s₂ := IsRotated.setoid α)
    (motive := fun c₁ c₂ => cycleEditDist C c₁ c₂ = 0 ↔ c₁ = c₂) c₁ c₂ fun x y => by
      change cyclicEditDist C x y = 0 ↔ (x : Cycle α) = (y : Cycle α)
      rw [Cycle.coe_eq_coe, cyclicEditDist_eq_zero_iff C hsub_self hdel hins hsub_pos]

end Cslib.Algorithms.Lean.EditDistance
