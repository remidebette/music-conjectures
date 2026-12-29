module

public import KnownResultsPaperLib.Combinatorics.Graph.SymmetricSteps
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import PaperLib.Combinatorics.SimpleGraph.HamiltonDecomposition.Basic

/-!
# Hamilton decompositions side by side

Two graphs on the same places, with no common edge, split into `h` and `k` Hamilton cycles. Then
their union splits into `h + k`.

* **`PaperLib.SimpleGraph.IsHamiltonDecomposableInto.sup`**: this, for any two graphs.
* `SymmetricSteps.isHamiltonDecomposableInto_union`: the same for two sets of steps of a commutative
  group with no common element, each holding the opposites of its elements.
* `SymmetricSteps.isHamiltonDecomposableInto_one`: two steps that generate a finite commutative
  group (`s` and `-s`, or two steps that are their own opposites) give one Hamilton cycle.
* **`SymmetricSteps.isHamiltonDecomposableInto_of_forall`**: `2 n` steps, each of which generates
  the group by itself, give `n` Hamilton cycles.
* **`SymmetricSteps.isHamiltonDecomposableInto_of_prime`**: so do any `2 n` steps when the number of
  elements is prime.

These are elementary cases of a question of B. Alspach (Research problem 59, *Discrete Math.* 50
(1984) p. 115, doi:10.1016/0012-365X(84)90041-4). J. Liu, *Discrete Math.* 131 (1994) 163–171,
Remark 1.1 p. 163, notes the edges of one step.
-/

@[expose] public section

namespace PaperLib.SimpleGraph

/-- **Two graphs with no common edge**, split into `h` and `k` Hamilton cycles: their union splits
into `h + k`. -/
theorem IsHamiltonDecomposableInto.sup {V : Type*} {G G' : SimpleGraph V} {h k : ℕ}
    (hG : IsHamiltonDecomposableInto G h) (hG' : IsHamiltonDecomposableInto G' k)
    (d : Disjoint G G') : IsHamiltonDecomposableInto (G ⊔ G') (h + k) := by
  classical
  obtain ⟨H, hH⟩ := isHamiltonDecomposableInto_iff.1 hG
  obtain ⟨H', hH'⟩ := isHamiltonDecomposableInto_iff.1 hG'
  obtain ⟨c, p, u⟩ := isHamiltonDecomposition_iff.1 hH
  obtain ⟨c', p', u'⟩ := isHamiltonDecomposition_iff.1 hH'
  have mono : ∀ {G₁ G₂ C : SimpleGraph V}, G₁ ≤ G₂ → IsHamiltonianCycleSubgraph G₁ C →
      IsHamiltonianCycleSubgraph G₂ C := fun le hC => by
    rw [isHamiltonianCycleSubgraph_iff] at hC ⊢
    exact ⟨hC.1.trans le, hC.2⟩
  have D : IsHamiltonDecomposition (G ⊔ G') (Sum.elim H H') := by
    refine isHamiltonDecomposition_iff.2 ⟨?_, ?_, ?_⟩
    · rintro (i | i)
      · exact mono le_sup_left (c i)
      · exact mono le_sup_right (c' i)
    · rintro (i | i) (j | j) ij
      · exact p fun e => ij (congrArg _ e)
      · exact d.mono (c i).le (c' j).le
      · exact (d.mono (c j).le (c' i).le).symm
      · exact p' fun e => ij (congrArg _ e)
    · rw [iSup_sum, ← u, ← u']
      rfl
  exact isHamiltonDecomposableInto_iff.2 ⟨_, D.comp_equiv finSumFinEquiv.symm⟩

/-- A graph that is a Hamilton cycle splits into one. -/
theorem IsHamiltonDecomposableInto.one {V : Type*} {G : SimpleGraph V}
    (h : IsHamiltonianCycleSubgraph G G) : IsHamiltonDecomposableInto G 1 :=
  isHamiltonDecomposableInto_iff.2 ⟨fun _ => G, isHamiltonDecomposition_iff.2
    ⟨fun _ => h, fun i j ij => absurd (Subsingleton.elim i j) ij, ciSup_const⟩⟩

end PaperLib.SimpleGraph

namespace SymmetricSteps

open SimpleGraph PaperLib.SimpleGraph

variable {A : Type*} [AddCommGroup A]

/-- **Two sets of steps with no common element**, each with the opposites of its elements. -/
theorem isHamiltonDecomposableInto_union {S T : Set A} {h k : ℕ} (neg : ∀ x ∈ S, -x ∈ S)
    (d : Disjoint S T) (hS : IsHamiltonDecomposableInto (circulantGraph S) h)
    (hT : IsHamiltonDecomposableInto (circulantGraph T) k) :
    IsHamiltonDecomposableInto (circulantGraph (S ∪ T)) (h + k) := by
  have e : circulantGraph (S ∪ T) = circulantGraph S ⊔ circulantGraph T := by
    ext x y
    simp only [circulantGraph_adj, sup_adj, Set.mem_union]
    tauto
  rw [e]
  refine hS.sup hT (disjoint_left.2 fun x y h1 h2 => ?_)
  rw [circulantGraph_adj] at h1 h2
  have h1' : x - y ∈ S ∧ y - x ∈ S := by
    rcases h1.2 with h | h
    · exact ⟨h, by simpa using neg _ h⟩
    · exact ⟨by simpa using neg _ h, h⟩
  rcases h2.2 with h | h
  · exact Set.disjoint_left.1 d h1'.1 h
  · exact Set.disjoint_left.1 d h1'.2 h

/-- Steps that generate the group join all its elements. -/
theorem circulantGraph_connected {S : Set A} (gen : AddSubgroup.closure S = ⊤) :
    (circulantGraph S).Connected := by
  have step : ∀ x, ∀ s ∈ S, (circulantGraph S).Reachable x (x + s) := fun x s hs => by
    by_cases s0 : s = 0
    · rw [s0, add_zero]
    · exact Adj.reachable (by
        rw [circulantGraph_adj]
        exact ⟨by simpa using s0, Or.inr (by simpa using hs)⟩)
  have all : ∀ z ∈ AddSubgroup.closure S, ∀ x, (circulantGraph S).Reachable x (x + z) := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem s hs => exact fun x => step x s hs
    | zero => exact fun x => by rw [add_zero]
    | add y z _ _ hy hz => exact fun x => by rw [← add_assoc]; exact (hy x).trans (hz _)
    | neg z _ hz => exact fun x => by simpa using (hz (x + -z)).symm
  exact ⟨fun x y => by simpa using all (y - x) (gen ▸ AddSubgroup.mem_top _) x⟩

/-- **Two steps that generate**: one Hamilton cycle. They are `s` and `-s`, or two steps that are
their own opposites. -/
theorem isHamiltonDecomposableInto_one [Finite A] {S : Finset A} (two : S.card = 2) (zero : 0 ∉ S)
    (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set A) = ⊤) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 1 := by
  have near : ∀ x, (circulantGraph (S : Set A)).neighborSet x = (x + ·) '' (S : Set A) := by
    intro x
    ext y
    simp only [mem_neighborSet, circulantGraph_adj, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨-, h | h⟩
      · exact ⟨y - x, by simpa using neg _ h, add_sub_cancel x y⟩
      · exact ⟨y - x, h, add_sub_cancel x y⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨fun h => zero (by rwa [left_eq_add.1 h] at hs), Or.inr (by simpa using hs)⟩
  exact .one (isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2 ⟨inferInstance, ⟨0⟩,
    ⟨le_rfl, fun x => by
      rw [near, (add_right_injective x).encard_image, Set.encard_coe_eq_coe_finsetCard, two]⟩,
    circulantGraph_connected gen⟩)

/-- No step, no edge, no cycle. -/
theorem isHamiltonDecomposableInto_empty :
    IsHamiltonDecomposableInto (circulantGraph ((∅ : Finset A) : Set A)) 0 := by
  refine isHamiltonDecomposableInto_iff.2 ⟨fun i => i.elim0, isHamiltonDecomposition_iff.2
    ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩⟩
  rw [iSup_of_empty]
  ext x y
  simp

/-- **`2 n` steps, each of which generates the group by itself**: `n` Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_forall [Finite A] (three : 3 ≤ Nat.card A) {n : ℕ} :
    ∀ {S : Finset A}, S.card = 2 * n → (∀ x ∈ S, -x ∈ S) →
      (∀ x ∈ S, AddSubgroup.zmultiples x = ⊤) →
      IsHamiltonDecomposableInto (circulantGraph (S : Set A)) n := by
  classical
  -- a step that generates is not its own opposite
  have ord : ∀ x : A, AddSubgroup.zmultiples x = ⊤ → x + x ≠ 0 := fun x hx h => by
    have h1 : addOrderOf x ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul, h])
    have h2 : addOrderOf x = Nat.card A := by
      rw [← Nat.card_zmultiples, hx, AddSubgroup.card_top]
    have := Nat.le_of_dvd two_pos h1
    omega
  induction n with
  | zero =>
    intro S card _ _
    obtain rfl : S = ∅ := Finset.card_eq_zero.1 (by omega)
    exact isHamiltonDecomposableInto_empty
  | succ n ih =>
    intro S card neg gen
    rcases exists_pair neg with own | ⟨s, T, s2, sT, sT', rfl, neg', card'⟩
    · obtain ⟨x, hx⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
      exact absurd (own x hx) (ord x (gen x hx))
    · have one : IsHamiltonDecomposableInto (circulantGraph (({s, -s} : Finset A) : Set A)) 1 := by
        refine isHamiltonDecomposableInto_one (Finset.card_pair (ne_neg s2)) ?_ (by simp) ?_
        · have s0 : s ≠ 0 := fun h => s2 (by rw [h, add_zero])
          simpa [eq_comm] using s0
        · rw [eq_top_iff, ← gen s (by simp), AddSubgroup.zmultiples_le]
          exact AddSubgroup.subset_closure (by simp)
      have := isHamiltonDecomposableInto_union (S := (({s, -s} : Finset A) : Set A))
        (T := (T : Set A)) (by simp) (by simp [sT, sT']) one
        (ih (by omega) neg' fun x hx => gen x (by simp [hx]))
      rw [add_comm]
      convert this using 2
      ext x
      simp [or_assoc]

/-- **A prime number of elements**: any `2 n` steps give `n` Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_prime (p : (Nat.card A).Prime) {n : ℕ} {S : Finset A}
    (card : S.card = 2 * n) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) n := by
  classical
  have : Finite A := Nat.finite_of_card_ne_zero p.ne_zero
  have : Fact (Nat.card A).Prime := ⟨p⟩
  have gen : ∀ x ∈ S, AddSubgroup.zmultiples x = ⊤ := fun x hx =>
    zmultiples_eq_top_of_prime_card rfl fun h => zero (h ▸ hx)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : S = ∅ := Finset.card_eq_zero.1 (by omega)
    exact isHamiltonDecomposableInto_empty
  refine isHamiltonDecomposableInto_of_forall ?_ card neg gen
  have h1 : (insert 0 S).card = S.card + 1 := Finset.card_insert_of_notMem zero
  have h2 : ((insert 0 S : Finset A) : Set A).ncard ≤ Nat.card A := Set.ncard_le_card _
  rw [Set.ncard_coe_finset] at h2
  omega

end SymmetricSteps
