module

public import MusicConjectures.Paths.SixNeighboursAll

/-!
# Three bundles from six steps in different classes

* **`LiftedTours.exists_three_bundles`**: `s` is an element of a finite commutative group. Six
  elements, with the opposite of each, are in six different classes modulo the multiples of `s`,
  none in the class of 0, and with `s` they generate the group. The six classes split the graph of
  the quotient into three Hamilton cycles (`SixNeighboursAll.lean`), and each lifts to a bundle of
  tours (`LiftedOdd.lean`).

The lifting of Hamilton cycles of a quotient is that of C. Fan, D. R. Lick and J. Liu,
*Pseudo-cartesian product and hamiltonian decompositions of Cayley graphs on abelian groups*,
Discrete Math. 158 (1996) 49–62, Section 3 pp. 55–61.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers

variable {A : Type*} [AddCommGroup A] {s : A} {m : ℕ}

/-- Six steps in different classes modulo `s` make three bundles of tours, over three Hamilton
cycles of the quotient without a common edge. -/
theorem exists_three_bundles [Finite A] {L : Finset A} (six : L.card = 6)
    (neg : ∀ x ∈ L, -x ∈ L) (order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y)
    (zero : ∀ x ∈ L, x ∉ AddSubgroup.zmultiples s)
    (sep : ∀ x ∈ L, ∀ y ∈ L, x - y ∈ AddSubgroup.zmultiples s → x = y)
    (gen : AddSubgroup.closure (insert s (L : Set A)) = ⊤) :
    7 ≤ Nat.card (A ⧸ AddSubgroup.zmultiples s) ∧
      ∃ (C : Fin 3 → SimpleGraph (A ⧸ AddSubgroup.zmultiples s)) (p : Fin 3 → ℤ → A)
        (c : Fin 3 → ℤ), (∀ r, Tour s m (Nat.card (A ⧸ AddSubgroup.zmultiples s)) (p r) (c r)) ∧
        (∀ r r', r ≠ r' → ∀ {v w}, (C r).Adj v w → ¬ (C r').Adj v w) ∧
        (∀ r v w, (graph s (p r)).Adj v w → (C r).Adj (cls s v) (cls s w)) ∧
        ∀ v w, (circulantGraph (insert s (L : Set A))).Adj v w ↔
          (∃ r, (graph s (p r)).Adj v w) ∨ (circulantGraph {s}).Adj v w := by
  classical
  have c0 : ∀ {x : A}, cls s x = 0 ↔ x ∈ AddSubgroup.zmultiples s := fun {x} =>
    QuotientAddGroup.eq_zero_iff x
  have zero' : ∀ x ∈ (L : Set A), cls s x ≠ 0 := fun x hx h => zero x hx (c0.1 h)
  have sep' : ∀ {x y : A}, x ∈ (L : Set A) → y ∈ (L : Set A) → cls s x = cls s y → x = y :=
    fun {x y} hx hy h => sep x hx y hy (c0.1 (sub_eq_zero.2 h))
  -- the six classes
  let L' := L.image (cls s)
  have coe : (L' : Set (A ⧸ AddSubgroup.zmultiples s)) = cls s '' (L : Set A) := Finset.coe_image
  have six' : L'.card = 6 := by
    rw [Finset.card_image_of_injOn fun x hx y hy h => sep' hx hy h, six]
  have n0 : 0 ∉ L' := fun h => by
    obtain ⟨x, hx, h⟩ := Finset.mem_image.1 h
    exact zero' x hx h
  have neg' : ∀ x ∈ L', -x ∈ L' := fun x h => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
    exact Finset.mem_image.2 ⟨-u, neg u hu, rfl⟩
  have gen' : AddSubgroup.closure (L' : Set (A ⧸ AddSubgroup.zmultiples s)) = ⊤ := by
    have h := congrArg (AddSubgroup.map (QuotientAddGroup.mk' (AddSubgroup.zmultiples s))) gen
    rw [AddMonoidHom.map_closure, AddSubgroup.map_top_of_surjective _
      (QuotientAddGroup.mk'_surjective _), Set.image_insert_eq] at h
    have h4 : (QuotientAddGroup.mk' (AddSubgroup.zmultiples s)) s = 0 :=
      c0.2 (AddSubgroup.mem_zmultiples s)
    rw [h4, AddSubgroup.closure_insert_zero] at h
    rw [coe]; exact h
  have hd : 7 ≤ Nat.card (A ⧸ AddSubgroup.zmultiples s) := by
    have := Fintype.ofFinite (A ⧸ AddSubgroup.zmultiples s)
    rw [Nat.card_eq_fintype_card]
    have := Finset.card_lt_univ_of_notMem n0
    omega
  obtain ⟨C, hC⟩ := PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.1
    (AlspachSix.isHamiltonDecomposableInto six' n0 neg' gen')
  obtain ⟨h1, h2, h3⟩ := PaperLib.SimpleGraph.isHamiltonDecomposition_iff.1 hC
  rw [coe] at h1 h3
  choose p c T hT using fun r =>
    exists_tour_of_sep order (by omega) rfl neg sep' zero' (h1 r)
  have apart : ∀ r r', r ≠ r' → ∀ {v w}, (C r).Adj v w → ¬ (C r').Adj v w :=
    fun r r' hr v w => disjoint_left.1 (h2 hr) v w
  refine ⟨hd, C, p, c, T, apart, fun r v w h => ((hT r v w).1 h).2, fun v w => ?_⟩
  simp only [hT, exists_and_left]
  have k : (circulantGraph (L : Set A)).Adj v w → ∃ r, (C r).Adj (cls s v) (cls s w) :=
    fun h => by
      rw [← iSup_adj, h3, circulantGraph_adj]
      rw [circulantGraph_adj] at h
      have h4 := h.2.imp (fun h => (⟨_, h, rfl⟩ : cls s v - cls s w ∈ cls s '' (L : Set A)))
        fun h => (⟨_, h, rfl⟩ : cls s w - cls s v ∈ cls s '' (L : Set A))
      refine ⟨fun h5 => ?_, h4⟩
      rw [h5, sub_self, or_self] at h4
      obtain ⟨u, hu, h4⟩ := h4
      exact zero' u hu h4
  constructor
  · intro h
    rw [circulantGraph_adj] at h
    by_cases h5 : (circulantGraph (L : Set A)).Adj v w
    · exact Or.inl ⟨h5, k h5⟩
    · refine Or.inr ?_
      rw [circulantGraph_adj] at h5 ⊢
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
      tauto
  · simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

end LiftedTours
