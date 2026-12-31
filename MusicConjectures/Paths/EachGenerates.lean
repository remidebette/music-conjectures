module

public import MusicConjectures.Paths.DoubledClass

/-!
# Three steps that each generate the quotient by a fourth

Four steps `s`, `a`, `b`, `c` of a finite commutative group, such that `s` and `a` generate the
group, and so do `s` and `b`, and `s` and `c`. The classes of `a`, `b` and `c` modulo `s` may be the
same.

* **`LiftedTours.isHamiltonDecomposableInto_of_each_generates`**, and
  `EightSteps.isHamiltonDecomposableInto_of_each_generates` for a set of eight steps: four Hamilton
  cycles, if `s` has order 4 or more and 88 classes or more.
  On 1408 notes, the steps 88, 1, 89 and 177 are such a set, with 88 as `s`.

The multiples of `a` go once around the classes before they come back to the first one, and so do
those of `b` and `c`. This gives three bundles of tours, without a common edge. They are joined as
for six steps in six different classes: `OrderFourStep.lean`, `OddOrderStep.lean` and
`ManyClasses.lean`. These files need no common edge in the group, and allow one in the quotient.

If `s` has order 3, the squares of `OrderThreeStep.lean` need a place where the bundles pass through
different classes. There is none here if the three classes are the same.
-/

@[expose] public section

namespace LiftedTours
open SimpleGraph Layers ColourSwitch

variable {A : Type*} [AddCommGroup A] {s a b c : A}

/-- The graphs of two steps that are neither equal nor opposite have no common edge. -/
theorem disjoint_steps (h : a ≠ b) (h' : a ≠ -b) :
    Disjoint (circulantGraph {a}) (circulantGraph {b}) := by
  have h2 : -b ≠ a := h'.symm
  refine (disjoint_pair_step (a := a) (b := a) h.symm h2 h.symm h2).mono_left ?_
  rw [Set.pair_eq_singleton]

/-- **Three steps that each generate the quotient by a fourth.** `s` has order 4 or more and 88
classes or more, and `s` generates the group with `a`, with `b` and with `c`. The graph of the four
steps splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_each_generates [Finite A] (four : 4 ≤ addOrderOf s)
    (index : 88 ≤ (AddSubgroup.zmultiples s).index) (ga : AddSubgroup.closure {s, a} = ⊤)
    (gb : AddSubgroup.closure {s, b} = ⊤) (gc : AddSubgroup.closure {s, c} = ⊤)
    (ab : a ≠ b) (ab' : a ≠ -b) (ac : a ≠ c) (ac' : a ≠ -c) (bc : b ≠ c) (bc' : b ≠ -c) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b, c}) 4 := by
  have key : ∀ {x : A}, AddSubgroup.closure {s, x} = ⊤ → ∃ k,
      Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index (fun i => i • x) k ∧
        graph s (fun i => i • x) = circulantGraph {x} := by
    intro x gx
    have top := zmultiples_cls_eq_top gx
    obtain ⟨k, T⟩ := exists_tour_multiples top
    refine ⟨k, T, graph_multiples (fun h => ?_) (by omega) T⟩
    have := addOrderOf_cls top
    rw [h, show cls s (0 : A) = 0 from rfl, addOrderOf_zero] at this
    omega
  obtain ⟨k, T, G⟩ := key ga
  obtain ⟨k', T', G'⟩ := key gb
  obtain ⟨k'', T'', G''⟩ := key gc
  have d1 := disjoint_steps ab ab'
  have d2 := disjoint_steps ac ac'
  have d3 := disjoint_steps bc bc'
  rw [← G, ← G'] at d1
  rw [← G, ← G''] at d2
  rw [← G', ← G''] at d3
  have T3 : ∀ r, Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index
      ((![fun i => i • a, fun i => i • b, fun i => i • c] : Fin 3 → ℤ → A) r)
      ((![k, k', k''] : Fin 3 → ℤ) r) := forall_fin_three.2 ⟨T, T', T''⟩
  have dis : ∀ r r', r ≠ r' → Disjoint
      (graph s ((![fun i => i • a, fun i => i • b, fun i => i • c] : Fin 3 → ℤ → A) r))
      (graph s ((![fun i => i • a, fun i => i • b, fun i => i • c] : Fin 3 → ℤ → A) r')) :=
    forall_fin_three.2 ⟨forall_fin_three.2 ⟨fun h => absurd rfl h, fun _ => d1, fun _ => d2⟩,
      forall_fin_three.2 ⟨fun _ => d1.symm, fun h => absurd rfl h, fun _ => d3⟩,
      forall_fin_three.2 ⟨fun _ => d2.symm, fun _ => d3.symm, fun h => absurd rfl h⟩⟩
  have hG : ∀ v w, (circulantGraph {s, a, b, c}).Adj v w ↔
      (∃ r, (graph s ((![fun i => i • a, fun i => i • b, fun i => i • c] :
        Fin 3 → ℤ → A) r)).Adj v w) ∨ (circulantGraph {s}).Adj v w := by
    intro v w
    rw [Fin.exists_fin_succ, Fin.exists_fin_two]
    change _ ↔ ((graph s fun i => i • a).Adj v w ∨ (graph s fun i => i • b).Adj v w ∨
      (graph s fun i => i • c).Adj v w) ∨ _
    rw [G, G', G'']
    simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hN : Nat.card (A ⧸ AddSubgroup.zmultiples s) = (AddSubgroup.zmultiples s).index := rfl
  generalize (AddSubgroup.zmultiples s).index = d at *
  generalize addOrderOf s = m at *
  rcases (by omega : m = 4 ∨ m = 5 ∨ m = 7 ∨ (m = 6 ∨ 8 ≤ m)) with rfl | rfl | rfl | h
  · exact isHamiltonDecomposableInto_of_four_bundles hN (by omega) T3 dis (Or.inl (by omega)) hG
  · exact isHamiltonDecomposableInto_of_odd_bundles (by decide) (by omega) hN (by omega) T3 dis hG
  · exact isHamiltonDecomposableInto_of_odd_bundles (by decide) (by omega) hN (by omega) T3 dis hG
  · exact isHamiltonDecomposableInto_of_bundles_many_classes h hN index T3 dis hG

end LiftedTours

namespace EightSteps
open SimpleGraph ColourSwitch

variable {A : Type*} [AddCommGroup A] {s a b c : A}

/-- **Eight neighbours, three steps that each generate the quotient by a fourth.** `s` has order 4
or more and 88 classes or more, `a`, `b` and `c` are three steps, no two of them equal or opposite,
and `s` generates the group with each of them. The graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_each_generates [Finite A] [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (hs : s ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (four : 4 ≤ addOrderOf s) (index : 88 ≤ (AddSubgroup.zmultiples s).index)
    (ga : AddSubgroup.closure {s, a} = ⊤) (gb : AddSubgroup.closure {s, b} = ⊤)
    (gc : AddSubgroup.closure {s, c} = ⊤) (ab : a ≠ b) (ab' : a ≠ -b) (ac : a ≠ c) (ac' : a ≠ -c)
    (bc : b ≠ c) (bc' : b ≠ -c) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have s2 : s + s ≠ 0 := fun h => by
    have := addOrderOf_le_of_nsmul_eq_zero (x := s) two_pos (by rw [two_nsmul, h])
    omega
  have s1 := AddSubgroup.mem_zmultiples s
  -- twice such a step is no multiple of `s`
  have two : ∀ {x : A}, AddSubgroup.closure {s, x} = ⊤ → x + x ∉ AddSubgroup.zmultiples s := by
    intro x gx h
    have ord := LiftedTours.addOrderOf_cls (LiftedTours.zmultiples_cls_eq_top gx)
    have := addOrderOf_le_of_nsmul_eq_zero (x := LiftedTours.cls s x) two_pos (by
      rw [two_nsmul]; exact (QuotientAddGroup.eq_zero_iff (x + x)).2 h)
    omega
  have z : ∀ {x : A}, x ∉ AddSubgroup.zmultiples s → x ≠ 0 := fun h h' => h (h' ▸ zero_mem _)
  have st : ∀ {x : A}, x + x ∉ AddSubgroup.zmultiples s → Steps s x := fun {x} h =>
    ⟨s2, z h, fun e => h (e ▸ add_mem s1 s1), fun e => h (by
      rw [← neg_eq_iff_add_eq_zero.2 e]; exact add_mem (neg_mem s1) (neg_mem s1))⟩
  rw [EdgeColours.circulantGraph_eq eight neg hs ha hb hc (st (two ga))
    ⟨z (two gb), z (two gc), bc, fun e => bc' (eq_neg_iff_add_eq_zero.2 e)⟩
    (st (two gb)) (st (two gc))
    ⟨z (two ga), z (two gb), ab, fun e => ab' (eq_neg_iff_add_eq_zero.2 e)⟩
    ⟨z (two ga), z (two gc), ac, fun e => ac' (eq_neg_iff_add_eq_zero.2 e)⟩]
  exact LiftedTours.isHamiltonDecomposableInto_of_each_generates four index ga gb gc ab ab' ac ac'
    bc bc'

end EightSteps
