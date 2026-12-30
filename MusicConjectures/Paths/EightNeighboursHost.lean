module

public import MusicConjectures.Paths.HostSwitches

/-!
# Eight neighbours: two steps that generate, and room in the layers

`S` is a set of eight elements of a finite commutative group, with the opposite of each element.
Four of them, `a`, `b`, `c`, `d`, give the others by taking opposites. Two of them, `a` and `b`,
generate the group. The two others generate a subgroup `K`. The classes of `K` lie in rows: `a` goes
from class to class in a row, of `m₁` classes, and `b` from row to row, with `m₂` rows.

**`EightSteps.isHamiltonDecomposableInto_of_large`**: if each of the four steps makes at most `t`
tours, and the group has more than `t (12 t + 52)` elements, the graph splits into four Hamilton
cycles.

**`EightSteps.isHamiltonDecomposableInto_of_room`**: the same if `K` is large enough
(`HostLayers.Room`). Let `N` be the number of elements of `K`, `s` the larger number of tours of `a`
and of `b`, and `t` the larger number of tours that `c` and `d` make in `K`. Let `w` be `2 s` if
there is one row, and `s` if there are more.

* If `m₁` is more than 2, `N` is more than `3 w + 28`. If `m₁` is even, `N` is more than
  `4 w + 4 t + 8`.
* If `m₂` is more than 2, `m₁ N` is more than `6 s + 24 m₁ + 28`. If `m₂` is even, `m₁ N` is more
  than `8 s + (4 t + 24) m₁ + 8`.
* For even numbers there is another choice: `N` is more than `10 w` (`m₁ N` is more than
  `20 s + 32 m₁` for the rows), and `m₁ a` (or `m₂ b`) is not the difference of two of `0`, `±c`,
  `±d`.

The steps 2, 4, 5 and 8 are such a set on every multiple of 20 from 140 notes on, with 5 as `a` and
4 as `b`: one row of two classes. Here twice 5 is the sum of 2 and 8. The steps 4, 9, 6 and
30 on 900 notes, with 4 as `a` and 9 as `b`, have two rows of three classes. There only 4 and 9
generate together, and neither of them alone meets all the classes of
the two others.

This is part of the case of eight neighbours of a question of B. Alspach (Research problem 59,
*Discrete Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4); `EightNeighbours.lean` says
what else is claimed. The method is that of `HostLayers.lean`, `HostWrap.lean`
and `HostGrid.lean`.
-/

@[expose] public section

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph ColourSwitch HostLayers

variable {A : Type*} [AddCommGroup A] [Finite A]

/-- **Eight neighbours, two steps that generate, and room.** -/
theorem isHamiltonDecomposableInto_of_room [DecidableEq A] {S : Finset A} (eight : S.card = 8)
    (neg : ∀ x ∈ S, -x ∈ S) {a b c d : A} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (ab : Steps a b) (cd : Steps c d) (ac : Steps a c) (ad : Steps a d) (bc : Steps b c)
    (bd : Steps b d) (gen : AddSubgroup.closure {a, b} = ⊤)
    (room : Room a b c d (max (AddSubgroup.zmultiples a).index (AddSubgroup.zmultiples b).index)
      (max ((AddSubgroup.zmultiples c).relIndex (AddSubgroup.closure {c, d}))
        ((AddSubgroup.zmultiples d).relIndex (AddSubgroup.closure {c, d})))) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  rw [EdgeColours.circulantGraph_eq eight neg ha hb hc hd ab cd ac ad bc bd]
  exact isHamiltonDecomposableInto_of_pair ab cd ac ad bc bd gen room

/-- **Large classes for the numbers of tours.** Each of the four steps makes at most `t` tours, and
two of them generate the group. The two others generate a subgroup of more than `12 t + 52`
elements. -/
theorem isHamiltonDecomposableInto_of_size [DecidableEq A] {S : Finset A} (eight : S.card = 8)
    (neg : ∀ x ∈ S, -x ∈ S) {a b c d : A} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (ab : Steps a b) (cd : Steps c d) (ac : Steps a c) (ad : Steps a d) (bc : Steps b c)
    (bd : Steps b d) (gen : AddSubgroup.closure {a, b} = ⊤) {t : ℕ}
    (tours : ∀ u ∈ ({a, b, c, d} : Finset A), (AddSubgroup.zmultiples u).index ≤ t)
    (size : 12 * t + 52 < Nat.card (AddSubgroup.closure {c, d})) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  refine isHamiltonDecomposableInto_of_room eight neg ha hb hc hd ab cd ac ad bc bd gen ?_
  set K := AddSubgroup.closure {c, d} with hK
  have rel : ∀ u ∈ ({a, b, c, d} : Finset A), (AddSubgroup.zmultiples u).relIndex K ≤ t :=
    fun u hu => (Nat.le_of_dvd (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite)
      (AddSubgroup.relIndex_dvd_index_of_normal _ _)).trans (tours u hu)
  refine Room.mono (s' := t) (t' := t) ?_ (max_le (tours a (by simp)) (tours b (by simp)))
    (max_le (rel c (by simp)) (rel d (by simp)))
  have m1 : 0 < addOrderOf (a : A ⧸ K) := addOrderOf_pos _
  rw [Room, RoomOf, ← hK]
  generalize addOrderOf (a : A ⧸ K) = m₁ at m1
  generalize addOrderOf (b : A ⧸ (K ⊔ AddSubgroup.zmultiples a)) = m₂
  generalize Nat.card K = N at size
  have h1 := Nat.mul_le_mul_right m₁ (Nat.succ_le_of_lt size)
  have h2 := Nat.le_mul_of_pos_right t m1
  have e : (12 * t + 52).succ * m₁ = 12 * (t * m₁) + 53 * m₁ := by rw [Nat.succ_eq_add_one]; ring
  have e' : 2 * t * m₁ = 2 * (t * m₁) := by ring
  rw [e] at h1
  refine ⟨⟨Or.inr ?_, Or.inr (Or.inr ?_)⟩, Or.inr ?_, Or.inr (Or.inr ?_)⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  · omega
  · rw [e']; omega

/-- **Large groups for the numbers of tours.** Each of the four steps makes at most `t` tours, and
two of them generate the group. If the group has more than `t (12 t + 52)` elements, nothing else is
asked. -/
theorem isHamiltonDecomposableInto_of_large [DecidableEq A] {S : Finset A} (eight : S.card = 8)
    (neg : ∀ x ∈ S, -x ∈ S) {a b c d : A} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (ab : Steps a b) (cd : Steps c d) (ac : Steps a c) (ad : Steps a d) (bc : Steps b c)
    (bd : Steps b d) (gen : AddSubgroup.closure {a, b} = ⊤) {t : ℕ}
    (tours : ∀ u ∈ ({a, b, c, d} : Finset A), (AddSubgroup.zmultiples u).index ≤ t)
    (large : t * (12 * t + 52) < Nat.card A) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  refine isHamiltonDecomposableInto_of_size eight neg ha hb hc hd ab cd ac ad bc bd gen tours ?_
  set K := AddSubgroup.closure {c, d} with hK
  have cK : AddSubgroup.zmultiples c ≤ K := by
    rw [AddSubgroup.zmultiples_le]
    exact AddSubgroup.subset_closure (by simp)
  by_contra h
  have h1 := K.card_mul_index
  have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite)
    (AddSubgroup.index_dvd_of_le cK)
  have h3 := Nat.mul_le_mul (not_lt.1 h) (h2.trans (tours c (by simp)))
  rw [h1, mul_comm] at h3
  omega

end EightSteps
