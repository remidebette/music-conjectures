module

public import MusicConjectures.Paths.LiftedSameClass

/-!
# A step of odd order, in any finite commutative group

**`LiftedTours.isHamiltonDecomposableInto_of_step_odd_order`**: three steps `s`, `r`, `t` that
generate a finite commutative group, `s ≠ 0` of odd order, its multiples of index `d ≥ 7`, and `r`,
`-r`, `t`, `-t` different modulo `s`. The graph splits into three Hamilton cycles. Nothing is asked
of the group: it may be a product of note clocks. When `r = t` or `r = -t` modulo `s`, `d ≥ 6` is
enough (`isHamiltonDecomposableInto_of_step_odd_order_same`).

For `s` of odd order each bundle has an odd number of tours, whatever the two lifted tours are, so
no parity has to be counted: `LiftedOdd.lean` for an odd `d`, `LiftedTwoOdd.lean` for an even one.

For a group of even order the first is a case of E. E. Westlund, Discrete Math. 331 (2014) 117–132,
Theorem 3.4 p. 119; the proof here is ours.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph ColourSwitch

universe v

variable {A : Type v} [AddCommGroup A]

theorem three_le_order {s : A} (hs : addOrderOf s % 2 = 1) (s0 : s ≠ 0) : 3 ≤ addOrderOf s := by
  have : addOrderOf s ≠ 1 := fun h => s0 (AddMonoid.addOrderOf_eq_one_iff.1 h)
  omega

/-- **A step of odd order**, with four different neighbours modulo it. -/
theorem isHamiltonDecomposableInto_of_step_odd_order [Finite A] {s r t : A}
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (hs : addOrderOf s % 2 = 1) (s0 : s ≠ 0)
    (d7 : 7 ≤ (AddSubgroup.zmultiples s).index) (hr : r + r ∉ AddSubgroup.zmultiples s)
    (ht : t + t ∉ AddSubgroup.zmultiples s) (h1 : r - t ∉ AddSubgroup.zmultiples s)
    (h2 : r + t ∉ AddSubgroup.zmultiples s) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have z := zero_mem (AddSubgroup.zmultiples s)
  have n1 : r ≠ t := fun h => h1 (by rw [h, sub_self]; exact z)
  have n2 : r + t ≠ 0 := fun h => h2 (h ▸ z)
  rcases Nat.mod_two_eq_zero_or_one (AddSubgroup.zmultiples s).index with hd | hd
  swap
  · exact isHamiltonDecomposableInto_of_odd_index gen hs hd d7 s0 (fun h => hr (add_mem h h))
      (fun h => ht (add_mem h h)) n1 n2
  rw [circulantGraph_split]
  obtain ⟨p, c, q, c', T, T', D, hG⟩ := exists_tours gen (by omega) hr ht n1 n2
  exact isHamiltonDecomposableInto_of_two_odd T T' hd (by omega) (three_le_order hs s0)
    (gcd_odd (Or.inl hs)) (gcd_odd (Or.inl hs)) D (apart_of_steps D hG hr ht h1 h2) (by rw [hG])

/-- **A step of odd order**, the two others equal or opposite modulo it. -/
theorem isHamiltonDecomposableInto_of_step_odd_order_same [Finite A] {s r t : A}
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (hs : addOrderOf s % 2 = 1) (s0 : s ≠ 0)
    (d6 : 6 ≤ (AddSubgroup.zmultiples s).index) (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (n1 : r ≠ t)
    (n2 : r + t ≠ 0) (same : r - t ∈ AddSubgroup.zmultiples s ∨ r + t ∈ AddSubgroup.zmultiples s) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have hm := three_le_order hs s0
  rcases Nat.mod_two_eq_zero_or_one (AddSubgroup.zmultiples s).index with hd | hd
  · rcases same with h | h
    · exact isHamiltonDecomposableInto_of_same_class_group gen hd d6 hm r2 t2 n1 n2 h
        fun h => absurd h (by omega)
    · exact isHamiltonDecomposableInto_of_opposite_class_group gen hd d6 hm r2 t2 n1 n2 h
        fun h => absurd h (by omega)
  -- if one of `r`, `t` is a multiple of `s`, so is the other, and `s` generates the group
  have both : r ∈ AddSubgroup.zmultiples s ↔ t ∈ AddSubgroup.zmultiples s := by
    rcases same with h | h
    · exact ⟨fun hr => by simpa using sub_mem hr h, fun ht => by simpa using add_mem h ht⟩
    · exact ⟨fun hr => by simpa using sub_mem h hr, fun ht => by simpa using sub_mem h ht⟩
  have hr : r ∉ AddSubgroup.zmultiples s := fun hr => by
    have : AddSubgroup.zmultiples s = ⊤ := top_unique (gen ▸ (AddSubgroup.closure_le _).2 (by
      rintro x (rfl | rfl | rfl)
      exacts [AddSubgroup.mem_zmultiples _, hr, both.1 hr]))
    rw [this, AddSubgroup.index_top] at d6
    omega
  exact isHamiltonDecomposableInto_of_odd_index gen hs hd (by omega) s0 hr (fun h => hr (both.2 h))
    n1 n2

end LiftedTours
