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
  -- the four steps and their opposites are all of `S`
  let f : Fin 4 → A := ![a, b, c, d]
  have own : ∀ i, f i ≠ -f i := by
    have : ∀ {x : A}, x + x ≠ 0 → x ≠ -x := fun h h' => h (eq_neg_iff_add_eq_zero.1 h')
    intro i
    fin_cases i
    exacts [this ab.left, this ab.right, this cd.left, this cd.right]
  have two : ∀ i j, i ≠ j → f i ≠ f j ∧ f i ≠ -f j := by
    have : ∀ {x y : A}, Steps x y → (x ≠ y ∧ x ≠ -y) ∧ y ≠ x ∧ y ≠ -x := fun h =>
      ⟨⟨h.ne, fun h' => h.ne_neg (eq_neg_iff_add_eq_zero.1 h')⟩,
        h.ne.symm, fun h' => h.symm.ne_neg (eq_neg_iff_add_eq_zero.1 h')⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact (this ‹_›).1
      | exact (this ‹_›).2
  have inj : Function.Injective f := fun i j h => by_contra fun hij => (two i j hij).1 h
  have inj' : Function.Injective fun i => -f i := fun i j h => inj (neg_injective h)
  have all : Finset.univ.image f ∪ Finset.univ.image (fun i => -f i) = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · have fS : ∀ i, f i ∈ S := by intro i; fin_cases i <;> assumption
      intro x hx
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      exacts [fS i, neg _ (fS i)]
    · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ inj,
        Finset.card_image_of_injective _ inj', eight]
      · simp
      · simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_univ, true_and]
        rintro x ⟨i, rfl⟩ ⟨j, h⟩
        by_cases hij : i = j
        · subst hij; exact own i h.symm
        · exact (two i j hij).2 h.symm
  have e : circulantGraph (S : Set A) = circulantGraph {a, b, c, d} := by
    have m : ∀ x, x ∈ (S : Set A) ↔ (x = a ∨ x = b ∨ x = c ∨ x = d) ∨
        (-x = a ∨ -x = b ∨ -x = c ∨ -x = d) := fun x => by
      rw [← all]
      simp only [f, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
        Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false,
        Matrix.cons_val_zero, Matrix.cons_val_succ, neg_eq_iff_eq_neg, eq_comm (a := x)]
    ext x y
    simp only [circulantGraph_adj, m, neg_sub, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [e]
  exact isHamiltonDecomposableInto_of_pair ab cd ac ad bc bd gen room

end EightSteps
