module

public import MusicConjectures.Paths.EightNeighboursLongTours
public import MusicConjectures.Paths.StackTours

/-!
# Eight neighbours: a step with long tours, and any number of tours for the others

`S` is a set of eight elements of a finite commutative group, with the opposite of each element, and
without 0. One of them is `s`; the others are `u 0`, `u 1`, `u 2` and their opposites. Each `u r`
generates the group together with `s`. Several of them may be in one class modulo `s`.

* **`EightSteps.isHamiltonDecomposableInto_of_stacks`**: the graph splits into four Hamilton cycles
  if there is room for some exchanges (`Stacked`, in `StackTours.lean`). This is a condition on
  numbers alone.
* **`EightSteps.isHamiltonDecomposableInto_of_many_tours`**: it holds if `s` makes `d` tours, the
  three others together at least `d + 2`, where `d` is odd or the sum is even, and the order of `s` is
  at least `d + 12` times the number of tours of each of them.

`EightNeighboursLongTours.lean` stops at `d + 5` tours. On 270 notes, the steps 5, 3, 6 and 9 are
such a set for the first theorem: 5 makes five tours of 54 notes, and 3, 6 and 9 make 3, 6 and 9
tours. For the second theorem: the steps 5, 2, 4 and 8 on 680 notes.

These are parts of the case of eight neighbours of a question of B. Alspach (Research problem 59,
*Discrete Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4); `EightNeighbours.lean` says
what else is claimed. The method is that of `StackTours.lean`.
-/

@[expose] public section

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph LiftedTours

variable {A : Type*} [AddCommGroup A] [Finite A]

/-- The numbers of the steps 5, 3, 6 and 9 on 270 notes. -/
example : Stacked 5 54 ![3, 6, 9] ![0, 2, 8] ![2, 3, 0] := by decide

/-- **Eight neighbours, one step with long tours.** Each of the three others generates the group
together with `s`, and there is room for the exchanges: `n r` along a tree on the classes and a
stack of `k r`, for the step `u r`. The graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_stacks [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) {s : A} (hs : s ∈ S) {u : Fin 3 → A}
    (hu : ∀ r, u r ∈ S) (us : ∀ r, u r ≠ s ∧ u r ≠ -s)
    (ne : ∀ r r', r ≠ r' → u r ≠ u r' ∧ u r ≠ -u r')
    (gen : ∀ r, AddSubgroup.closure {s, u r} = ⊤) (hd : 3 ≤ (AddSubgroup.zmultiples s).index)
    (hm : 3 ≤ addOrderOf s) {k n : Fin 3 → ℕ}
    (room : Stacked (AddSubgroup.zmultiples s).index (addOrderOf s)
      (fun r => (AddSubgroup.zmultiples (u r)).index) k n) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 :=
  isHamiltonDecomposableInto_of_stacked_tours hd hm gen ne room
    (adj_iff_of_closure eight neg hs hu us ne gen hd hm)

/-- **Eight neighbours, the numbers of tours.** The step `s` makes `d ≥ 3` tours, the three others
together at least `d + 2`; `d` is odd, or the sum is even. Each of them generates the group together
with `s`, and makes at most `m / (d + 12)` tours, where `m` is the order of `s`. The graph splits
into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_many_tours [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) {s : A} (hs : s ∈ S) {u : Fin 3 → A}
    (hu : ∀ r, u r ∈ S) (us : ∀ r, u r ≠ s ∧ u r ≠ -s)
    (ne : ∀ r r', r ≠ r' → u r ≠ u r' ∧ u r ≠ -u r')
    (gen : ∀ r, AddSubgroup.closure {s, u r} = ⊤) {d : ℕ}
    (index : (AddSubgroup.zmultiples s).index = d) (hd : 3 ≤ d)
    (sum : d + 2 ≤ ∑ r, (AddSubgroup.zmultiples (u r)).index)
    (par : Odd d ∨ Even (∑ r, (AddSubgroup.zmultiples (u r)).index))
    (room : ∀ r, (d + 12) * (AddSubgroup.zmultiples (u r)).index ≤ addOrderOf s) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  subst index
  have pos : ∀ r, 0 < (AddSubgroup.zmultiples (u r)).index := fun r =>
    Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  obtain ⟨k, n, h⟩ := stacked_of_le hd pos sum (by
    rcases par with h | h
    · exact Or.inl h
    · rcases Nat.even_or_odd (AddSubgroup.zmultiples s).index with h' | h'
      exacts [Or.inr (h'.add h), Or.inl h']) room
  refine isHamiltonDecomposableInto_of_stacks eight neg hs hu us ne gen hd ?_ h
  have := (Nat.le_mul_of_pos_right _ (pos 0)).trans (room 0)
  omega

end EightSteps
