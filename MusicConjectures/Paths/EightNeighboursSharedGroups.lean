module

public import MusicConjectures.Paths.EightNeighboursShared

/-!
# Eight neighbours in any finite commutative group: three statements made for note clocks

`EightNeighboursShared.lean` states its theorems on a note clock. Some of them use the note clock
for two facts only: no step is its own opposite, and of two subgroups that generate together one
has an odd number of classes. With these as conditions they hold in any finite commutative group;
the theorems behind them were stated for any group already.

* **`EightSteps.isHamiltonDecomposableInto_of_two_in_class_group`**: two steps in one class modulo
  a third (`TwoInOneClass.lean`).
* **`EightSteps.isHamiltonDecomposableInto_of_fillsLongLayers_group`**: a step that fills alone the
  long layers of another one (`FillingStep.lean`).
* **`EightSteps.isHamiltonDecomposableInto_of_shortLayers_group`**: a step with short layers
  (`ShortLayers.lean`, `TwoZigzags.lean`).
-/

@[expose] public section

namespace EightSteps
open SimpleGraph PaperLib.SimpleGraph

variable {A : Type*} [AddCommGroup A]

/-- **Eight neighbours, two steps in one class modulo a third.** The conditions are those of
`LiftedTours.isHamiltonDecomposableInto_of_two_in_class`: the numbers of classes of the subgroup of
`s` and `b` and of that of `s` and `a` are not both even. -/
theorem isHamiltonDecomposableInto_of_two_in_class_group [Finite A] [DecidableEq A]
    {S : Finset A} {s a b c : A} (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (hs : s ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (three : 3 ≤ addOrderOf s)
    (index : LiftedTours.EnoughClasses (addOrderOf s) (AddSubgroup.zmultiples s).index)
    (large : 13 ≤ (AddSubgroup.zmultiples s).index)
    (small : (AddSubgroup.zmultiples s).index ∉ [14, 15, 25])
    (gen : AddSubgroup.closure {s, a, b} = ⊤)
    (a2 : a + a ∉ AddSubgroup.zmultiples s) (b2 : b + b ∉ AddSubgroup.zmultiples s)
    (ab : a - b ∉ AddSubgroup.zmultiples s) (ab' : a + b ∉ AddSubgroup.zmultiples s)
    (bc : b - c ∈ AddSubgroup.zmultiples s) (ne : b ≠ c)
    (odd : Odd (AddSubgroup.closure {s, b}).index ∨ Odd (AddSubgroup.closure {s, a}).index)
    (four' : addOrderOf (LiftedTours.cls s b) ≠ 4 ∨
      Odd (AddSubgroup.closure {s, b}).index ∧ Odd (AddSubgroup.closure {s, a}).index) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have s2 : s + s ≠ 0 := fun h => by
    have := addOrderOf_le_of_nsmul_eq_zero two_pos (by rwa [two_nsmul] : 2 • s = 0)
    omega
  rw [circulantGraph_eq_of_doubled_class eight neg hs ha hb hc s2 a2 b2 ab ab' bc ne]
  exact LiftedTours.isHamiltonDecomposableInto_of_two_in_class three index large small gen a2 b2 ab
    ab' bc ne odd four'

/-- **Eight neighbours, a step that fills alone the long layers of another one** gives the four
cycles, even if there are two layers only. No step is its own opposite, and `y` or `b` has an odd
number of classes. -/
theorem isHamiltonDecomposableInto_of_fillsLongLayers_group [Finite A] [DecidableEq A]
    {S : Finset A} (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (own : ∀ x ∈ S, x + x ≠ 0) (gen : AddSubgroup.closure (S : Set A) = ⊤) {y b : A} (hy : y ∈ S)
    (hb : b ∈ S) (fills : FillsLongLayers S y b)
    (par : Odd (AddSubgroup.zmultiples y).index ∨ Odd (AddSubgroup.zmultiples b).index) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨ne, ne', three, eq, index, size, size'⟩ := fills
  obtain ⟨card, zeroL, negL, graph⟩ := rest_two eight zero neg own hy hb ne ne'
  have genL := closure_insert_two gen y b
  rw [graph]
  exact LayerStages.isHamiltonDecomposableInto_of_filled_layers_group
    (fun h => zeroL (Finset.mem_coe.1 h)) eq.symm rfl ⟨by simp, by simp⟩ genL index three
    par size size'
    (eq ▸ isHamiltonDecomposableInto_closure two_ne_zero (by omega) card zeroL negL)

/-- **Eight neighbours, a step with short layers.** This gives the four cycles if no step is its
own opposite and no other step is a multiple of `y`. The other steps may share classes modulo `y`,
if there are enough of these (`ManyForShared`). -/
theorem isHamiltonDecomposableInto_of_shortLayers_group [Finite A] [DecidableEq A]
    {S : Finset A} (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (own : ∀ x ∈ S, x + x ≠ 0) (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S)
    (short : ShortLayers S y)
    (out : ∀ x ∈ S, x ≠ y → x ≠ -y → x ∉ AddSubgroup.zmultiples y)
    (many : SharesClass S y → ManyForShared S y (Odd (AddSubgroup.zmultiples y).index ∧
        Odd (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)).index ∨
      Even (AddSubgroup.zmultiples y).index ∧
        65 ≤ Nat.card (AddSubgroup.closure ((S \ {y, -y} : Finset A) : Set A)))) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨size, gaps⟩ := short
  obtain ⟨six, zeroL, negL, cycles⟩ := rest eight zero neg hy fun h =>
    own y hy (eq_neg_iff_add_eq_zero.1 h)
  have mem : ∀ x, x ∈ S \ {y, -y} ↔ x ∈ S ∧ x ≠ y ∧ x ≠ -y := fun x => by simp
  rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
  refine LayerStages.isHamiltonDecomposableInto_of_short_layers_group
    (fun h => zeroL (Finset.mem_coe.1 h)) negL rfl (closure_insert_rest gen y) size gaps
    (fun x hx => ?_) ?_ cycles
  · obtain ⟨h1, h2, h3⟩ := (mem x).1 hx
    exact out x h1 h2 h3
  by_cases h : SharesClass S y
  · obtain ⟨D, F, d3, d5⟩ := (many h).exists_fewClasses h six neg own out
      fun x hx => AddSubgroup.subset_closure (Finset.mem_coe.2 hx)
    exact Or.inr ⟨D, F, d3, or_assoc.1 d5⟩
  · refine Or.inl fun x hx x' hx' e h' => ?_
    obtain ⟨h1, h2, h3⟩ := (mem x).1 hx
    obtain ⟨g1, g2, g3⟩ := (mem x').1 hx'
    by_cases e' : x' = -x
    · exact h ⟨x, h1, h2, h3, Or.inr (Or.inl (by rwa [e', sub_neg_eq_add] at h'))⟩
    · exact h ⟨x, h1, h2, h3, Or.inr (Or.inr ⟨x', g1, g2, g3, Ne.symm e, e', h'⟩)⟩

end EightSteps
