module

public import MusicConjectures.Paths.OwnOppositeFour
public import MusicConjectures.Paths.StepSetLayers

/-!
# Two steps equal to their own opposite: layers of any size

The six neighbours are `±s`, `±r`, `a` and `b`, with `2 a = 0` and `2 b = 0`. `r`, `a` and `b`
reach a subgroup `H` of 17 elements or more, with `x ≥ 3` classes, and `s` leads from each class
to the next. Each layer splits into two tours (`OwnOppositeFour.lean`), and exchanges with the
steps `s` make three (`StepSetLayers.lean`). `s` and `r` may reach `a` and `b`.

**`isHamiltonDecomposableInto_of_own_opposite_layers`**: alone, `s` makes `n` tours. The graph
splits into three Hamilton cycles if `n` is odd and `n ≤ x`, or `n ≤ 2 x - 1` when `x s` has
order 3 or more; and if `n` is even and `n < x`, or `n ≤ 2 x - 2` when `x s` has order 5 or
more, unless a homomorphism from `H` to `ZMod 2` sends `r`, `a` and `b` to 1 and `x s` to 0.
-/

@[expose] public section

namespace TurnBlocks

open SimpleGraph

universe v

variable {A : Type v} [AddCommGroup A]

/-- Two different elements of order 2 are not multiples of one element. -/
theorem two_le_index [Finite A] {a b : A} (ha : a + a = 0) (hb : b + b = 0) (a0 : a ≠ 0)
    (b0 : b ≠ 0) (ab : a ≠ b) (t : A) : 2 ≤ (AddSubgroup.zmultiples t).index := by
  classical
  have := Fintype.ofFinite A
  have h0 := AddSubgroup.index_ne_zero_of_finite (H := AddSubgroup.zmultiples t)
  by_contra h
  have h1 : AddSubgroup.zmultiples t = ⊤ := AddSubgroup.index_eq_one.1 (by omega)
  have : IsAddCyclic A := ⟨t, fun x => by
    have : x ∈ AddSubgroup.zmultiples t := by rw [h1]; exact AddSubgroup.mem_top x
    exact this⟩
  have h2 := IsAddCyclic.card_nsmul_eq_zero_le (α := A) (n := 2) two_pos
  have h3 : ({0, a, b} : Finset A) ⊆ Finset.univ.filter fun x : A => 2 • x = 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [two_nsmul, ha, hb]
  have h4 := (Finset.card_le_card h3).trans h2
  rw [Finset.card_eq_three.2 ⟨0, a, b, a0.symm, b0.symm, ab, rfl⟩] at h4
  omega

/-- **Two steps equal to their own opposite, layers of any size**: see the head of the file. -/
theorem isHamiltonDecomposableInto_of_own_opposite_layers [Finite A] {s r a b : A}
    {H : AddSubgroup A} (ha : a + a = 0) (hb : b + b = 0) (a0 : a ≠ 0) (b0 : b ≠ 0) (ab : a ≠ b)
    (r2 : r + r ≠ 0) (hH : AddSubgroup.closure {r, a, b} = H)
    (hg : AddSubgroup.closure {s, r, a, b} = ⊤)
    (hx : 3 ≤ H.index) (hN : 17 ≤ Nat.card H) (t : H) (ht : (t : A) = H.index • s)
    (h : (Odd (AddSubgroup.zmultiples t).index ∧ (AddSubgroup.zmultiples t).index ≤ H.index) ∨
      ((AddSubgroup.zmultiples t).index < H.index ∧ ¬ ∃ φ : H →+ ZMod 2,
        (∀ p : H, (p : A) ∈ ({r, a, b} : Set A) → φ p = 1) ∧ φ t = 0) ∨
      (Odd (AddSubgroup.zmultiples t).index ∧ (AddSubgroup.zmultiples t).index ≤ 2 * H.index - 1 ∧
        3 ≤ addOrderOf t) ∨
      (Even (AddSubgroup.zmultiples t).index ∧ (AddSubgroup.zmultiples t).index ≤ 2 * H.index - 2 ∧
        5 ≤ addOrderOf t ∧ ¬ ∃ φ : H →+ ZMod 2,
          (∀ p : H, (p : A) ∈ ({r, a, b} : Set A) → φ p = 1) ∧ φ t = 0)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  have mem : ∀ y ∈ ({r, a, b} : Set A), y ∈ H := fun y hy => hH ▸ AddSubgroup.subset_closure hy
  let r' : H := ⟨r, mem r (by simp)⟩
  let a' : H := ⟨a, mem a (by simp)⟩
  let b' : H := ⟨b, mem b (by simp)⟩
  have e : {t : H | (t : A) ∈ ({r, a, b} : Set A)} = {r', a', b'} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff, r',
      a', b']
  have ha' : a' + a' = 0 := Subtype.ext ha
  have hb' : b' + b' = 0 := Subtype.ext hb
  have a0' : a' ≠ 0 := fun h => a0 (congrArg Subtype.val h)
  have b0' : b' ≠ 0 := fun h => b0 (congrArg Subtype.val h)
  have ab' : a' ≠ b' := fun h => ab (congrArg Subtype.val h)
  refine LayerStages.isHamiltonDecomposableInto_of_layers_set ?_ hH hg hx hN ?_ t ht
    (two_le_index ha' hb' a0' b0' ab' t) h
  · rintro (h | h | h)
    exacts [r2 (by rw [← h, add_zero]), a0 h.symm, b0 h.symm]
  · rw [e]
    refine isHamiltonDecomposableInto_two_of_own_opposites ha' hb' a0' b0' ab'
      (fun h => r2 (congrArg Subtype.val h)) ?_
    rw [← e]
    exact LayerStages.closure_preimage hH

end TurnBlocks
