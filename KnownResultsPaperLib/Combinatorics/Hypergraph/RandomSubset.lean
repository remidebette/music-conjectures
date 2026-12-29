module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import PaperLib.Combinatorics.Hypergraph.Uniform

/-!
# A random subset, minus one element of each unwanted set

The deletion method: to find a large set that contains none of the sets of a family `F` and few
of the sets of a family `E`, take a random subset, each element kept independently at the rate
`q`, and remove one element of each set of `F` that it contains. The averages are finite sums
with PaperLib's weights of a random subset, and some subset does at least as well as the
average.

* `Finset.exists_subset_avoiding`: there is a set `X` containing no set of `F` with
  `q |V| - ∑ A ∈ F, q ^ |A| - w ∑ e ∈ E, q ^ |e| ≤ |X| - w * (number of sets of E inside X)`.

## Sources

* N. Alon, J. H. Spencer, *The Probabilistic Method*, 2nd ed., Wiley, 2000: chapter 3
  (alterations).
* The weights and their sums are PaperLib's, `TauCeti.UniformHypergraph.bernoulliWeight`,
  `sum_bernoulliWeight_superset`, `sum_bernoulliWeight_mul_card`
  (`PaperLib/Combinatorics/Hypergraph/Uniform.lean`, AI-written and agent-reviewed).
-/

@[expose] public section

open TauCeti.UniformHypergraph

namespace Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The average, over a random subset `Q`, of the number of sets of a family that `Q` contains. -/
private lemma sum_bernoulliWeight_mul_card_filter (F : Finset (Finset V)) (q : ℝ) :
    (∑ Q : Finset V, bernoulliWeight q Q * (#(F.filter (· ⊆ Q)) : ℝ)) = ∑ A ∈ F, q ^ #A := by
  have h1 : ∀ Q : Finset V,
      (#(F.filter (· ⊆ Q)) : ℝ) = ∑ A ∈ F, if A ⊆ Q then (1 : ℝ) else 0 := fun Q => by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← sum_bernoulliWeight_superset A q, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Q _ => ?_
  split_ifs <;> simp

/-- Some subset does at least as well as the average. -/
private lemma exists_le_of_bernoulliWeight {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (f : Finset V → ℝ) : ∃ Q₀ : Finset V, (∑ Q : Finset V, bernoulliWeight q Q * f Q) ≤ f Q₀ := by
  obtain ⟨Q₀, -, hmax⟩ := Finset.exists_max_image (univ : Finset (Finset V)) f ⟨∅, mem_univ _⟩
  refine ⟨Q₀, ?_⟩
  calc (∑ Q : Finset V, bernoulliWeight q Q * f Q)
      ≤ ∑ Q : Finset V, bernoulliWeight q Q * f Q₀ :=
        Finset.sum_le_sum fun Q _ =>
          mul_le_mul_of_nonneg_left (hmax Q (mem_univ Q)) (bernoulliWeight_nonneg hq0 hq1 Q)
    _ = f Q₀ := by rw [← Finset.sum_mul, sum_bernoulliWeight_eq_one, one_mul]

/-- **The sampling step.** Let `F` be a family of nonempty sets to avoid and `E` a family of sets
to keep few. For a rate `q` in `[0, 1]` and a weight `w ≥ 0` there is a set `X` containing no set
of `F` with
`q |V| - ∑ A ∈ F, q ^ |A| - w ∑ e ∈ E, q ^ |e| ≤ |X| - w * (number of sets of E inside X)`. -/
theorem exists_subset_avoiding (F E : Finset (Finset V)) (hF : ∀ A ∈ F, A.Nonempty) {q w : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hw : 0 ≤ w) :
    ∃ X : Finset V, (∀ A ∈ F, ¬ A ⊆ X) ∧
      q * (Fintype.card V : ℝ) - ∑ A ∈ F, q ^ #A - (∑ e ∈ E, q ^ #e) * w ≤
        (#X : ℝ) - (#(E.filter (· ⊆ X)) : ℝ) * w := by
  obtain ⟨Q₀, hQ₀⟩ := exists_le_of_bernoulliWeight hq0 hq1 fun Q : Finset V =>
    (#Q : ℝ) - (#(F.filter (· ⊆ Q)) : ℝ) - (#(E.filter (· ⊆ Q)) : ℝ) * w
  have hexp : (∑ Q : Finset V, bernoulliWeight q Q *
      ((#Q : ℝ) - (#(F.filter (· ⊆ Q)) : ℝ) - (#(E.filter (· ⊆ Q)) : ℝ) * w)) =
      q * (Fintype.card V : ℝ) - ∑ A ∈ F, q ^ #A - (∑ e ∈ E, q ^ #e) * w := by
    have h2 : ∀ Q : Finset V, bernoulliWeight q Q *
        ((#Q : ℝ) - (#(F.filter (· ⊆ Q)) : ℝ) - (#(E.filter (· ⊆ Q)) : ℝ) * w) =
        bernoulliWeight q Q * (#Q : ℝ) - bernoulliWeight q Q * (#(F.filter (· ⊆ Q)) : ℝ) -
          bernoulliWeight q Q * (#(E.filter (· ⊆ Q)) : ℝ) * w := fun Q => by ring
    simp_rw [h2]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_bernoulliWeight_mul_card, sum_bernoulliWeight_mul_card_filter,
      sum_bernoulliWeight_mul_card_filter]
  have hQ₀' : q * (Fintype.card V : ℝ) - ∑ A ∈ F, q ^ #A - (∑ e ∈ E, q ^ #e) * w ≤
      (#Q₀ : ℝ) - (#(F.filter (· ⊆ Q₀)) : ℝ) - (#(E.filter (· ⊆ Q₀)) : ℝ) * w :=
    le_of_eq_of_le hexp.symm hQ₀
  -- one element of each set of `F` inside `Q₀`
  let g : Finset V → Finset V := fun A => if h : A.Nonempty then {h.choose} else ∅
  have hg : ∀ A, #(g A) ≤ 1 := fun A => by
    dsimp only [g]
    split_ifs <;> simp
  let D : Finset V := (F.filter (· ⊆ Q₀)).biUnion g
  have hD : #D ≤ #(F.filter (· ⊆ Q₀)) :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun A _ => hg A).trans (by simp))
  refine ⟨Q₀ \ D, fun A hA hsub => ?_, ?_⟩
  · have hAQ : A ⊆ Q₀ := hsub.trans Finset.sdiff_subset
    have hne : A.Nonempty := hF A hA
    have hmem : hne.choose ∈ D := by
      refine Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hAQ⟩, ?_⟩
      simp only [g, hne, ↓reduceDIte, Finset.mem_singleton]
    exact (Finset.mem_sdiff.mp (hsub hne.choose_spec)).2 hmem
  · have h1 := Finset.le_card_sdiff D Q₀
    have h2 : #Q₀ ≤ #(Q₀ \ D) + #(F.filter (· ⊆ Q₀)) := by omega
    have h3 : (#Q₀ : ℝ) ≤ (#(Q₀ \ D) : ℝ) + (#(F.filter (· ⊆ Q₀)) : ℝ) := by exact_mod_cast h2
    have h4 : #(E.filter (· ⊆ Q₀ \ D)) ≤ #(E.filter (· ⊆ Q₀)) :=
      Finset.card_le_card fun e he => by
        rw [Finset.mem_filter] at he ⊢
        exact ⟨he.1, he.2.trans Finset.sdiff_subset⟩
    have h5 : (#(E.filter (· ⊆ Q₀ \ D)) : ℝ) * w ≤ (#(E.filter (· ⊆ Q₀)) : ℝ) * w :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h4) hw
    linarith

end Finset
