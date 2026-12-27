module

public import MusicConjectures.Paths.FourOwnOpposites
public import MusicConjectures.Paths.IndexFour
public import MusicConjectures.Paths.SixOwnOpposites
public import MusicConjectures.Paths.SquareBundleAll

/-!
# Six neighbours in a finite commutative group: three Hamilton cycles, always

* **`AlspachSix.isHamiltonDecomposableInto_of_three_steps`**: `±a`, `±b`, `±c` are six different
  elements that generate a finite commutative group. The edges of the graph that joins `x` with
  `x ± a`, `x ± b` and `x ± c` split into three Hamilton cycles.
* **`AlspachSix.isHamiltonDecomposableInto`**: the same for any set of six elements, without 0,
  that holds the opposite of each of its elements and generates the group. Some of them may be their
  own opposites.

This is the case of six neighbours of a question of B. Alspach (Research problem 59, *Discrete
Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4): does every connected Cayley graph with
`2 k` neighbours on a finite commutative group split into Hamilton cycles?

**Three ordinary steps.** Draw an arrow from a step to another when the double of the second is a
multiple of the first. A step without an arrow serves by itself, and so does one of index 1 or 2
(`IndexFour.of_not`). If every step has an arrow, there are two arrows in a row through the three
steps, `a → c → b`. Then the index of `a` divides 4, so it is 4, and `2 b` is an even or an odd
multiple of `c`: the two theorems of `IndexFour.lean`.

**Steps that are their own opposites** come in even number: two (`SquareBundleAll.lean`), four
(`FourOwnOpposites.lean`) or six (`SixOwnOpposites.lean`).

The preprint of Q. Peng and P. Wu (December 2026, zenodo.25071137), not refereed and of which we
know no confirmation, claims the case of six neighbours. `SquareBundleAll.lean` and
`ThreeOfIndexThree.lean` say what they take from it, and the files on lifted tours what they take
from J. Liu and from E. E. Westlund. The way the cases are joined here is ours.
-/

@[expose] public section

namespace AlspachSix

open SimpleGraph ColourSwitch WindowTours IndexFour

universe v

variable {A : Type v} [AddCommGroup A] [Finite A] {a b c : A}

/-- Adding a step whose double is in a subgroup divides the index by 1 or 2. -/
theorem index_dvd {K : AddSubgroup A} (hc : c + c ∈ K) :
    K.index ∣ 2 * (K ⊔ AddSubgroup.zmultiples c).index := by
  rw [← AddSubgroup.relIndex_mul_index (le_sup_left : K ≤ K ⊔ AddSubgroup.zmultiples c),
    sup_comm, AddSubgroup.relIndex_sup_right]
  refine mul_dvd_mul_right ((AddSubgroup.relIndex_dvd_of_le_left (AddSubgroup.zmultiples c)
    (AddSubgroup.zmultiples_le.2 hc)).trans ?_) _
  have le : AddSubgroup.zmultiples (c + c) ≤ AddSubgroup.zmultiples c :=
    AddSubgroup.zmultiples_le.2 (add_mem (AddSubgroup.mem_zmultiples c)
      (AddSubgroup.mem_zmultiples c))
  have h := AddSubgroup.relIndex_mul_card (AddSubgroup.zmultiples (c + c))
    (AddSubgroup.zmultiples c)
  rw [inf_eq_left.2 le, Nat.card_zmultiples, Nat.card_zmultiples,
    ← Nat.div_mul_cancel (Nat.gcd_dvd_left (addOrderOf c) 2), ← addOrderOf_nsmul, two_nsmul,
    mul_comm] at h
  rw [Nat.eq_of_mul_eq_mul_left (addOrderOf_pos _) h]
  exact Nat.gcd_dvd_right _ _

/-- **Two arrows in a row**: `2 c` is a multiple of `a`, and `2 b` one of `c`. -/
theorem isHamiltonDecomposableInto_of_chain (six : SixSteps a b c)
    (gen : AddSubgroup.closure {a, b, c} = ⊤) (hc : c + c ∈ AddSubgroup.zmultiples a)
    (hb : b + b ∈ AddSubgroup.zmultiples c) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  by_contra no
  have a3 := (of_not six gen no).1
  have top :
      AddSubgroup.zmultiples a ⊔ AddSubgroup.zmultiples c ⊔ AddSubgroup.zmultiples b = ⊤ := by
    rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
    rintro y (rfl | rfl | rfl)
    exacts [AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples y)),
      AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples y),
      AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples y))]
  have h1 := index_dvd (K := AddSubgroup.zmultiples a ⊔ AddSubgroup.zmultiples c)
    (AddSubgroup.mem_sup_right hb)
  rw [top, AddSubgroup.index_top] at h1
  have h2 : (AddSubgroup.zmultiples a).index ∣ 4 :=
    (index_dvd hc).trans (mul_dvd_mul_left 2 h1)
  have a4 : (AddSubgroup.zmultiples a).index = 4 := by
    have := Nat.le_of_dvd (by decide) h2
    interval_cases (AddSubgroup.zmultiples a).index <;> omega
  obtain ⟨k, hk⟩ := hb
  have hk : k • c = b + b := hk
  rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
  · refine no (isHamiltonDecomposableInto_of_klein six gen a4 ?_ hc)
    rw [← hk, show (2 * l) • c = l • (c + c) by module]
    exact AddSubgroup.zsmul_mem _ hc _
  · refine no (isHamiltonDecomposableInto_of_cyclic six gen a4 hc ?_)
    rw [← hk, show (2 * l + 1) • c - c = l • (c + c) by module]
    exact AddSubgroup.zsmul_mem _ hc _

/-- **Three steps in a finite commutative group.** `±a`, `±b`, `±c` are six different elements that
generate the group. The graph splits into three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_three_steps (six : SixSteps a b c)
    (gen : AddSubgroup.closure {a, b, c} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  by_contra no
  have e1 : ({a, b, c} : Set A) = {b, c, a} := IndexThree.insert_turn a b c
  have e2 : ({a, b, c} : Set A) = {c, a, b} := (IndexThree.insert_turn c a b).symm
  have e3 : ({a, b, c} : Set A) = {a, c, b} := by rw [Set.pair_comm]
  have e4 : ({a, b, c} : Set A) = {b, a, c} := Set.insert_comm _ _ _
  have e5 : ({a, b, c} : Set A) = {c, b, a} := by rw [e2, Set.pair_comm]
  have ga := (of_not six gen no).2
  have gb := (of_not six.turn (e1 ▸ gen) (e1 ▸ no)).2
  have gc := (of_not six.turn.turn (e2 ▸ gen) (e2 ▸ no)).2
  have c1 := isHamiltonDecomposableInto_of_chain six gen
  have c2 := isHamiltonDecomposableInto_of_chain six.swap (e3 ▸ gen)
  have c3 := isHamiltonDecomposableInto_of_chain six.turn (e1 ▸ gen)
  have c4 := isHamiltonDecomposableInto_of_chain six.turn.swap (e4 ▸ gen)
  have c5 := isHamiltonDecomposableInto_of_chain six.turn.turn (e2 ▸ gen)
  have c6 := isHamiltonDecomposableInto_of_chain six.turn.turn.swap (e5 ▸ gen)
  rw [← e3] at c2
  rw [← e1] at c3
  rw [← e4] at c4
  rw [← e2] at c5
  rw [← e5] at c6
  tauto

/-! ### Any six neighbours -/

omit [Finite A] in
/-- Only the steps and their opposites count. -/
theorem circulantGraph_congr {S T : Set A} (h : ∀ x, x ∈ S ∨ -x ∈ S ↔ x ∈ T ∨ -x ∈ T) :
    circulantGraph S = circulantGraph T := by
  ext x y
  have := h (x - y)
  rw [neg_sub] at this
  rw [circulantGraph_adj, circulantGraph_adj, this]

omit [Finite A] in
/-- A set with the opposites of its elements either has a step that is not its own opposite, and
then what is left without the step and its opposite is again such a set, or has none. -/
theorem exists_pair [DecidableEq A] {S : Finset A} (neg : ∀ x ∈ S, -x ∈ S) :
    (∀ x ∈ S, x + x = 0) ∨ ∃ s, ∃ T : Finset A, s + s ≠ 0 ∧ s ∉ T ∧ -s ∉ T ∧
      S = insert s (insert (-s) T) ∧ (∀ x ∈ T, -x ∈ T) ∧ S.card = T.card + 2 := by
  by_cases h : ∀ x ∈ S, x + x = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨s, hs, s2⟩ := h
  have ne : s ≠ -s := fun h => s2 (by nth_rw 2 [h]; exact add_neg_cancel s)
  have hT : S = insert s (insert (-s) ((S.erase s).erase (-s))) := by
    rw [Finset.insert_erase (Finset.mem_erase.2 ⟨ne.symm, neg s hs⟩), Finset.insert_erase hs]
  refine Or.inr ⟨s, (S.erase s).erase (-s), s2, by simp, by simp, hT, fun x hx => ?_, ?_⟩
  · simp only [Finset.mem_erase] at hx ⊢
    exact ⟨fun h => hx.2.1 (neg_inj.1 h), fun h => hx.1 (by rw [← h, neg_neg]), neg x hx.2.2⟩
  · conv_lhs => rw [hT]
    rw [Finset.card_insert_of_notMem (by simp [ne]), Finset.card_insert_of_notMem (by simp)]

/-- The elements of a finite set in a row. -/
theorem exists_list {α : Type*} [DecidableEq α] {T : Finset α} {n : ℕ} (h : T.card = n) :
    ∃ l : List α, l.Nodup ∧ l.length = n ∧ T = l.toFinset :=
  ⟨T.toList, T.nodup_toList, T.length_toList.trans h, T.toList_toFinset.symm⟩

/-- **Six neighbours in a finite commutative group**: a set of six elements, without 0, that holds
the opposite of each of its elements and generates the group. The graph that joins `x` with `x + s`
for each `s` of the set splits into three Hamilton cycles. -/
theorem isHamiltonDecomposableInto {S : Finset A} (six : S.card = 6) (zero : 0 ∉ S)
    (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set A) = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 3 := by
  classical
  -- the generators without the opposites
  have move : ∀ {T : Set A}, T ⊆ S → (∀ x ∈ S, x ∈ T ∨ -x ∈ T) →
      circulantGraph (S : Set A) = circulantGraph T ∧ AddSubgroup.closure T = ⊤ := by
    intro T h1 h2
    refine ⟨circulantGraph_congr fun x => ⟨?_, Or.imp (@h1 _) (@h1 _)⟩, ?_⟩
    · rintro (h | h)
      · exact h2 x h
      · simpa [or_comm] using h2 _ h
    · rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
      intro x hx
      rcases h2 x hx with h | h
      · exact AddSubgroup.subset_closure h
      · exact neg_mem_iff.1 (AddSubgroup.subset_closure h)
  have ne : ∀ {x : A}, x + x ≠ 0 → x ≠ -x := fun h h' => h (by
    nth_rw 2 [h']; exact add_neg_cancel _)
  rcases exists_pair neg with own | ⟨s, T, s2, sT, sT', rfl, neg, card⟩
  · obtain ⟨l, nd, len, rfl⟩ := exists_list six
    match l, len with
    | [a, b, c, d, e, f], _ =>
      obtain ⟨h1, h2⟩ := move (T := {a, b, c, d, e, f}) (by simp) (by simp)
      rw [h1]
      exact SixOwn.isHamiltonDecomposableInto_of_six_own_opposites (by simpa using own)
        (List.nodup_cons.2 ⟨by simpa using zero, nd⟩) h2
  rcases exists_pair neg with own | ⟨r, T, r2, rT, rT', rfl, neg, card'⟩
  · obtain ⟨l, nd, len, rfl⟩ := exists_list (T := T) (n := 4) (by omega)
    match l, len with
    | [a, b, c, d], _ =>
      obtain ⟨h1, h2⟩ := move (T := {s, a, b, c, d})
        (by rintro x (rfl | rfl | rfl | rfl | rfl) <;> simp) (by simp)
      rw [h1]
      have h3 : [s, -s, a, b, c, d].Nodup := List.nodup_cons.2 ⟨by simpa [ne s2] using sT,
        List.nodup_cons.2 ⟨by simpa using sT', nd⟩⟩
      simp only [List.mem_toFinset, Finset.mem_insert, List.mem_cons, List.not_mem_nil, or_false,
        not_or, forall_eq_or_imp, forall_eq] at own zero
      obtain ⟨ha, hb, hc, hd⟩ := own
      obtain ⟨-, -, a0, b0, c0, d0⟩ := zero
      exact TurnBlocks.isHamiltonDecomposableInto_of_four_own_opposites ha hb hc hd (Ne.symm a0)
        (Ne.symm b0) (Ne.symm c0) (Ne.symm d0) h3 h2
  rcases exists_pair neg with own | ⟨t, T, t2, tT, tT', rfl, neg, card''⟩
  · obtain ⟨l, nd, len, rfl⟩ := exists_list (T := T) (n := 2) (by omega)
    match l, len with
    | [a, b], _ =>
      obtain ⟨h1, h2⟩ := move (T := {s, r, a, b})
        (by rintro x (rfl | rfl | rfl | rfl) <;> simp) (by simp)
      rw [h1]
      have h3 : [s, -s, r, -r, a, b].Nodup := List.nodup_cons.2 ⟨by simpa [ne s2] using sT,
        List.nodup_cons.2 ⟨by simpa using sT', List.nodup_cons.2 ⟨by simpa [ne r2] using rT,
          List.nodup_cons.2 ⟨by simpa using rT', nd⟩⟩⟩⟩
      simp only [List.mem_toFinset, Finset.mem_insert, List.mem_cons, List.not_mem_nil, or_false,
        not_or, forall_eq_or_imp, forall_eq] at own zero
      exact FibreSwitches.isHamiltonDecomposableInto_of_nodup own.1 own.2
        (Ne.symm zero.2.2.2.2.1) (Ne.symm zero.2.2.2.2.2) h3 h2
  · obtain rfl : T = ∅ := Finset.card_eq_zero.1 (by omega)
    obtain ⟨h1, h2⟩ := move (T := {s, r, t}) (by rintro x (rfl | rfl | rfl) <;> simp) (by simp)
    rw [h1]
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false, not_or] at sT rT
    have opp : ∀ {x y : A}, x ≠ -y → x + y ≠ 0 := fun h h' => h (eq_neg_of_add_eq_zero_left h')
    exact isHamiltonDecomposableInto_of_three_steps ⟨s2, r2, t2, sT.1, sT.2.2.1, rT.1, opp sT.2.1,
      opp sT.2.2.2, opp rT.2⟩ h2

end AlspachSix
