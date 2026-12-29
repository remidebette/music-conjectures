module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.NthRewrite

/-!
# A set of steps that holds the opposite of each step

`circulantGraph S` joins `x` and `y` when `x - y` or `y - x` is in `S` (Mathlib's name; the group
need not be cyclic). So one step out of each pair `s`, `-s` is enough.

* `circulantGraph_congr`: only the steps and their opposites count.
* `half`: a part of `S` that has one of `s`, `-s` for each `s` of `S` gives the same graph and
  generates the same group.
* `exists_pair`: `S` is a pair `s`, `-s` and a smaller such set, unless each step is its own
  opposite.
* `exists_list`: the elements of a finite set in a row.

These serve to pass from a set of four or six steps to three, four, five or six named ones
(`FourNeighboursAll.lean`, and `SixNeighboursAll.lean` in `MusicConjectures/Paths/`).
-/

@[expose] public section

namespace SymmetricSteps

open SimpleGraph

variable {A : Type*} [AddCommGroup A]

/-- Only the steps and their opposites count. -/
theorem circulantGraph_congr {S T : Set A} (h : ∀ x, x ∈ S ∨ -x ∈ S ↔ x ∈ T ∨ -x ∈ T) :
    circulantGraph S = circulantGraph T := by
  ext x y
  have := h (x - y)
  rw [neg_sub] at this
  rw [circulantGraph_adj, circulantGraph_adj, this]

/-- One step out of each pair `s`, `-s` is enough. -/
theorem half {S T : Set A} (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure S = ⊤)
    (h1 : T ⊆ S) (h2 : ∀ x ∈ S, x ∈ T ∨ -x ∈ T) :
    circulantGraph S = circulantGraph T ∧ AddSubgroup.closure T = ⊤ := by
  refine ⟨circulantGraph_congr fun x => ⟨?_, Or.imp (@h1 _) (@h1 _)⟩, ?_⟩
  · rintro (h | h)
    · exact h2 x h
    · simpa using h2 _ (neg _ h)
  · rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
    intro x hx
    rcases h2 x hx with h | h
    · exact AddSubgroup.subset_closure h
    · exact neg_mem_iff.1 (AddSubgroup.subset_closure h)

theorem ne_neg {s : A} (h : s + s ≠ 0) : s ≠ -s := fun h' => h (by
  nth_rw 2 [h']; exact add_neg_cancel s)

/-- A set with the opposites of its elements either has a step that is not its own opposite, and
then what is left without the step and its opposite is again such a set, or has none. -/
theorem exists_pair [DecidableEq A] {S : Finset A} (neg : ∀ x ∈ S, -x ∈ S) :
    (∀ x ∈ S, x + x = 0) ∨ ∃ s, ∃ T : Finset A, s + s ≠ 0 ∧ s ∉ T ∧ -s ∉ T ∧
      S = insert s (insert (-s) T) ∧ (∀ x ∈ T, -x ∈ T) ∧ S.card = T.card + 2 := by
  by_cases h : ∀ x ∈ S, x + x = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨s, hs, s2⟩ := h
  have ne := ne_neg s2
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

end SymmetricSteps
