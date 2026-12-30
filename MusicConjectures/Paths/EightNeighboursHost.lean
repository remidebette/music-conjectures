module

public import MusicConjectures.Paths.HostSwitches

/-!
# Eight neighbours: two steps that generate, and room in the layers

`S` is a set of eight elements of a finite commutative group, with the opposite of each element.
Four of them, `a`, `b`, `c`, `d`, give the others by taking opposites. Two of them, `a` and `b`,
generate the group. The two others generate a subgroup `K`. The classes of `K` lie in rows: `a` goes
from class to class in a row, of `m₁` classes, and `b` from row to row, with `m₂` rows.

**`EightSteps.isHamiltonDecomposableInto_of_room`**: the graph splits into four Hamilton cycles if
`K` is large enough for the numbers of tours of `a` and of `b` (`HostLayers.Room`). Let `s` be the
larger of these two numbers, and `N` the number of elements of `K`.

* If `m₁` is odd and not 1, `N` is more than `10 s + 105`. If `m₁` is even, `N` is more than `20 s`,
  and also more than `10 s + 145` if `m₁` is not 2.
* If `m₂` is odd and not 1, `N` is more than `10 s + 405`. If `m₂` is even, `N` is more than
  `20 s + 80`, and also more than `10 s + 445` if `m₂` is not 2.
* If `m₁` is even, `m₁ a` is not the difference of two of `0`, `±c`, `±d`; the same for `m₂ b` if
  `m₂` is even.

Nothing else is asked of `m₁` and `m₂`, so for given `s`, `m₁` and `m₂` only finitely many groups
are left out by the size. The steps 2, 4, 5 and 16 are such a set on every multiple of 20 from 220
notes on, with 5 as `a` and 4 as `b`: one row of two classes. So are the steps 8, 9, 60 and 234 on
1800 notes, with 8 as `a` and 9 as `b`: two rows of three classes. There only 8 and 9 generate
together, and neither of them alone meets all the classes of the two others.

This is part of the case of eight neighbours of a question of B. Alspach (Research problem 59,
*Discrete Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4); `EightNeighbours.lean` says
what else is claimed. The method is that of `HostLayers.lean` and `HostGrid.lean`.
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
    (room : Room a b c d (max (AddSubgroup.zmultiples a).index (AddSubgroup.zmultiples b).index)) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  rw [EdgeColours.circulantGraph_eq eight neg ha hb hc hd ab cd ac ad bc bd]
  exact isHamiltonDecomposableInto_of_pair ab cd ac ad bc bd gen room

end EightSteps
