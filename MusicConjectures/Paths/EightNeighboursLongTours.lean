module

public import MusicConjectures.Paths.EightNeighbours
public import MusicConjectures.Paths.FewTours

/-!
# Eight neighbours: a step with few, long tours

`S` is a set of eight elements of a finite commutative group, with the opposite of each element, and
without 0. One of them is `s`; the others are `u 0`, `u 1`, `u 2` and their opposites. Each `u r`
generates the group together with `s`. Several of them may be in one class modulo `s`.

* **`EightSteps.isHamiltonDecomposableInto_of_long_tours`**: the graph splits into four Hamilton
  cycles if the numbers of tours of the four steps, and the order of `s`, leave room for some
  exchanges (`LongTours`, in `FewTours.lean`). This is a condition on five numbers.
* **`EightSteps.isHamiltonDecomposableInto_of_sum_tours`**: it holds if `s` makes `d` tours, the
  three others together `d + 2` or `d + 4`, or, for odd `d`, `d + 3` or `d + 5`, and the order of
  `s` is at least `d + 3` times the number of tours of each of them.

On 56 notes, the steps 7, 2, 4 and 12 are such a set for the first theorem: 7 makes seven tours of
8 notes, and 2, 4 and 12 make 2, 4 and 4 tours. The steps 2 and -12 are in one class modulo 7. For
the second theorem: the steps 5, 2, 6 and 4 on 160 notes.

These are parts of the case of eight neighbours of a question of B. Alspach (Research problem 59,
*Discrete Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4); `EightNeighbours.lean` says
what else is claimed. The method is that of `FewTours.lean`.
-/

@[expose] public section

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph LiftedTours

variable {A : Type*} [AddCommGroup A] [Finite A]

/-- The numbers of the steps 7, 2, 4 and 12 on 56 notes. -/
example : LongTours 7 8 ![2, 4, 4] :=
  Or.inl ⟨[1, 1, 1, 2, 2, 2], some 0, by decide⟩

/-- The graph of the eight elements is that of the four steps. -/
theorem adj_iff_of_closure [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) {s : A} (hs : s ∈ S) {u : Fin 3 → A}
    (hu : ∀ r, u r ∈ S) (us : ∀ r, u r ≠ s ∧ u r ≠ -s)
    (ne : ∀ r r', r ≠ r' → u r ≠ u r' ∧ u r ≠ -u r')
    (gen : ∀ r, AddSubgroup.closure {s, u r} = ⊤) (hd : 3 ≤ (AddSubgroup.zmultiples s).index)
    (hm : 3 ≤ addOrderOf s) : ∀ v w, (circulantGraph (S : Set A)).Adj v w ↔
      (∃ r, (circulantGraph {u r}).Adj v w) ∨ (circulantGraph {s}).Adj v w := by
  have own : ∀ {x : A}, x + x ≠ 0 → x ≠ -x := fun h h' => h (eq_neg_iff_add_eq_zero.1 h')
  have ss : s ≠ -s := own fun h => by
    have := addOrderOf_le_of_nsmul_eq_zero (x := s) two_pos (by rw [two_nsmul, h])
    omega
  have uu : ∀ r, u r ≠ -u r := fun r => own (add_self_ne_zero hd (gen r))
  -- the four steps and their opposites are all of `S`
  let f : Fin 4 → A := Fin.cons s u
  have fS : ∀ i, f i ∈ S := Fin.cases hs hu
  have fne : ∀ i j, f i = -f j → False := fun i j => by
    refine Fin.cases ?_ (fun r => ?_) i <;> refine Fin.cases ?_ (fun r' => ?_) j <;>
      simp only [f, Fin.cons_zero, Fin.cons_succ]
    · exact ss
    · exact fun h => (us r').2 (by rw [h, neg_neg])
    · exact (us r).2
    · by_cases h : r = r'
      · subst h; exact uu r
      · exact (ne r r' h).2
  have finj : Function.Injective f := fun i j => by
    refine Fin.cases ?_ (fun r => ?_) i <;> refine Fin.cases ?_ (fun r' => ?_) j <;>
      simp only [f, Fin.cons_zero, Fin.cons_succ]
    · simp
    · exact fun h => ((us r').1 h.symm).elim
    · exact fun h => ((us r).1 h).elim
    · exact fun h => congrArg Fin.succ (by_contra fun h' => (ne r r' h').1 h)
  have all : Finset.univ.image f ∪ Finset.univ.image (fun i => -f i) = S := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rcases Finset.mem_union.1 hx with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exacts [fS i, neg _ (fS i)]
    · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ finj,
        Finset.card_image_of_injective _ fun i j h => finj (neg_injective h), eight]
      · simp
      · refine Finset.disjoint_left.2 fun x h1 h2 => ?_
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨j, -, h⟩ := Finset.mem_image.1 h2
        exact fne i j h.symm
  have mem : ∀ x, x ∈ S ↔ (∃ r, x = u r ∨ x = -u r) ∨ x = s ∨ x = -s := fun x => by
    rw [← all]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      f, Fin.cons_zero, Fin.cons_succ, exists_or, @eq_comm _ x]
    tauto
  intro v w
  have s0 : s ≠ 0 := fun h => ss (by simp [h])
  have u0 : ∀ r, u r ≠ 0 := fun r h => uu r (by simp [h])
  have zero : (0 : A) ∉ S := fun h => by
    rcases (mem 0).1 h with ⟨r, h | h⟩ | h | h
    exacts [u0 r h.symm, u0 r (neg_eq_zero.1 h.symm), s0 h.symm, s0 (neg_eq_zero.1 h.symm)]
  have e1 : (circulantGraph (S : Set A)).Adj v w ↔ w - v ∈ S := by
    rw [ColourSwitch.circulantGraph_adj' (by simpa using zero), Finset.mem_coe, Finset.mem_coe,
      or_iff_right_of_imp]
    exact fun h => by simpa using neg _ h
  simp only [e1, mem, step_adj s0, step_adj (u0 _), sub_eq_iff_eq_add']
  simp only [sub_eq_add_neg]

/-- **Eight neighbours, one step with few, long tours.** Each of the three others generates the
group together with `s`, and there is room for the exchanges. The graph splits into four Hamilton
cycles. -/
theorem isHamiltonDecomposableInto_of_long_tours [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) {s : A} (hs : s ∈ S) {u : Fin 3 → A}
    (hu : ∀ r, u r ∈ S) (us : ∀ r, u r ≠ s ∧ u r ≠ -s)
    (ne : ∀ r r', r ≠ r' → u r ≠ u r' ∧ u r ≠ -u r')
    (gen : ∀ r, AddSubgroup.closure {s, u r} = ⊤) (hd : 3 ≤ (AddSubgroup.zmultiples s).index)
    (hm : 4 ≤ addOrderOf s)
    (long : LongTours (AddSubgroup.zmultiples s).index (addOrderOf s)
      fun r => (AddSubgroup.zmultiples (u r)).index) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 :=
  LiftedTours.isHamiltonDecomposableInto_of_long_tours hd hm gen ne long
    (adj_iff_of_closure eight neg hs hu us ne gen hd (by omega))

/-- **Eight neighbours, the numbers of tours.** The step `s` makes `d` tours, the three others
together `d + 2` or `d + 4`, or, for odd `d`, `d + 3` or `d + 5`. Each of them generates the group
together with `s`, and makes at most `m / (d + 3)` tours, where `m` is the order of `s`. The graph
splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_sum_tours [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) {s : A} (hs : s ∈ S) {u : Fin 3 → A}
    (hu : ∀ r, u r ∈ S) (us : ∀ r, u r ≠ s ∧ u r ≠ -s)
    (ne : ∀ r r', r ≠ r' → u r ≠ u r' ∧ u r ≠ -u r')
    (gen : ∀ r, AddSubgroup.closure {s, u r} = ⊤) {d : ℕ}
    (index : (AddSubgroup.zmultiples s).index = d) (hd : 3 ≤ d)
    (sum : ∑ r, (AddSubgroup.zmultiples (u r)).index = d + 2 ∨
      ∑ r, (AddSubgroup.zmultiples (u r)).index = d + 4 ∨
      Odd d ∧ (∑ r, (AddSubgroup.zmultiples (u r)).index = d + 3 ∨
        ∑ r, (AddSubgroup.zmultiples (u r)).index = d + 5))
    (room : ∀ r, (d + 3) * (AddSubgroup.zmultiples (u r)).index ≤ addOrderOf s) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  subst index
  have pos : ∀ r, 0 < (AddSubgroup.zmultiples (u r)).index := fun r =>
    Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  refine isHamiltonDecomposableInto_of_long_tours eight neg hs hu us ne gen hd ?_
    (longTours_of_le hd pos sum room)
  have := (Nat.le_mul_of_pos_right _ (pos 0)).trans (room 0)
  omega

end EightSteps
