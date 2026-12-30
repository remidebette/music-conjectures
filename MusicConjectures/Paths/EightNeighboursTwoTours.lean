module

public import MusicConjectures.Paths.EightNeighbours
public import MusicConjectures.Paths.TwoTourStep

/-!
# Eight neighbours: a step with two tours, when the other steps generate the whole group

`S` is a set of eight elements of a finite commutative group that generates it, with the opposite
of each element, and without 0. The multiples of one of them, `y`, have index 2; call this subgroup
`E`. Another one, `z`, is outside `E`, its multiples have odd index and it has order 6 or more. The
four others are in `E` and generate `E`.

* **`EightSteps.isHamiltonDecomposableInto_of_two_tours`**: then the graph splits into four Hamilton
  cycles (`TwoTourStep.lean`).

On 30 notes, the steps 2, 4, 5 and 6 are such a set, with `y = 2` and `z = 5`: the steps 4 and 6
generate the even notes, 2 makes two tours, and 5 makes five tours of 6 notes. The three steps
other than `y` generate the whole group here, so there are no layers for `y`.
Only note clocks have such steps: a cyclic subgroup of index 2 and another of odd index make the
group cyclic.

These are parts of the case of eight neighbours of a question of B. Alspach (Research problem 59,
*Discrete Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4); `EightNeighbours.lean` says
what else is claimed. The method is our own.
-/

@[expose] public section

namespace EightSteps

open SimpleGraph SymmetricSteps PaperLib.SimpleGraph

variable {A : Type*} [AddCommGroup A] [Finite A]

/-- **Eight neighbours, one step makes two tours**, another one is outside its multiples, with odd
index and order 6 or more, and the four others generate the multiples of the first. The graph splits
into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_two_tours [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S) {y z : A} (hy : y ∈ S)
    (hz : z ∈ S) (two : (AddSubgroup.zmultiples y).index = 2) (out : z ∉ AddSubgroup.zmultiples y)
    (odd : Odd (AddSubgroup.zmultiples z).index) (big : 6 ≤ addOrderOf z)
    (gen : AddSubgroup.closure ((S \ {y, -y, z, -z} : Finset A) : Set A) =
      AddSubgroup.zmultiples y) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  by_cases one : (AddSubgroup.zmultiples z).index = 1
  · exact isHamiltonDecomposableInto_of_generator eight zero neg hz (AddSubgroup.index_eq_one.1 one)
  have three : 3 ≤ (AddSubgroup.zmultiples z).index := by
    obtain ⟨k, hk⟩ := odd
    omega
  have hyE := AddSubgroup.mem_zmultiples y
  have yz : ∀ {w}, w ∈ AddSubgroup.zmultiples y → w ≠ z ∧ w ≠ -z := fun h =>
    ⟨fun h' => out (h' ▸ h), fun h' => out (neg_mem_iff.1 (h' ▸ h))⟩
  have zz : z ≠ -z := fun h => by
    have := addOrderOf_le_of_nsmul_eq_zero (x := z) two_pos
      (by rw [two_nsmul]; nth_rw 2 [h]; exact add_neg_cancel z)
    omega
  have yy : y ≠ -y := fun h => by
    have := Fintype.ofFinite A
    have h1 := addOrderOf_le_of_nsmul_eq_zero (x := y) two_pos
      (by rw [two_nsmul]; nth_rw 2 [h]; exact add_neg_cancel y)
    have h2 := (AddSubgroup.zmultiples y).index_mul_card
    rw [two, Nat.card_zmultiples, Nat.card_eq_fintype_card] at h2
    have := Finset.card_lt_univ_of_notMem zero
    omega
  set F := S \ {y, -y, z, -z} with hF
  have memF : ∀ {x}, x ∈ F ↔ x ∈ S ∧ x ≠ y ∧ x ≠ -y ∧ x ≠ z ∧ x ≠ -z := fun {x} => by
    simp [hF]
  have sub : ({y, -y, z, -z} : Finset A) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hy, neg y hy, hz, neg z hz⟩
  have four : F.card = 4 := by
    have := yz hyE
    have := yz (neg_mem hyE)
    rw [hF, Finset.card_sdiff_of_subset sub, eight]
    rw [Finset.card_insert_of_notMem (by simp; tauto),
      Finset.card_insert_of_notMem (by simp; tauto), Finset.card_pair zz]
  have negF : ∀ x ∈ F, -x ∈ F := fun x hx => by
    have h := memF.1 hx
    refine memF.2 ⟨neg x h.1, ?_, ?_, ?_, ?_⟩
    exacts [fun h' => h.2.2.1 (by rw [← h', neg_neg]), fun h' => h.2.1 (neg_inj.1 h'),
      fun h' => h.2.2.2.2 (by rw [← h', neg_neg]), fun h' => h.2.2.2.1 (neg_inj.1 h')]
  have inE : ∀ x ∈ F, x ∈ AddSubgroup.zmultiples y := fun x hx =>
    gen ▸ AddSubgroup.subset_closure hx
  have zeroF : 0 ∉ F := fun h => zero (memF.1 h).1
  -- the four steps split the even places into two cycles
  have coe : {t : AddSubgroup.zmultiples y | (t : A) ∈ (F : Set A)} =
      ((F.subtype (· ∈ AddSubgroup.zmultiples y) : Finset _) : Set _) := by
    ext t; simp
  have cycles := FourSteps.isHamiltonDecomposableInto
    (S := F.subtype (· ∈ AddSubgroup.zmultiples y))
    (by rw [Finset.card_subtype, Finset.filter_true_of_mem inE, four])
    (by simpa using zeroF) (fun x hx => by simpa using negF _ (Finset.mem_subtype.1 hx))
    (by rw [← coe]; exact LayerStages.closure_preimage gen)
  obtain ⟨D, hD⟩ := isHamiltonDecomposableInto_iff.1 cycles
  obtain ⟨cyc, dis, sup⟩ := isHamiltonDecomposition_iff.1 hD
  have fac := fun r => isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1 (cyc r)
  have adjD : ∀ {u u' : AddSubgroup.zmultiples y}, (∃ r, (D r).Adj u u') ↔ u ≠ u' ∧
      ((u : A) - u' ∈ F ∨ (u' : A) - u ∈ F) := fun {u u'} => by
    rw [← iSup_adj, sup, circulantGraph_adj]
    simp
  refine TwoTourStep.isHamiltonDecomposableInto_of_double rfl two out odd three big (D := D)
    (fun r u => ?_) (fun r => ?_) (dis (by decide)) (fun r u u' h h' => ?_) ?_ fun v w => ?_
  · exact (fac r).2.2.1.2 u
  · exact (fac r).2.2.2
  · have := (adjD.1 ⟨r, h⟩).2
    rcases this with h1 | h1
    · exact (memF.1 h1).2.2.1 (by rw [← neg_sub, h'])
    · exact (memF.1 h1).2.1 h'
  · -- one of the four steps changes the class modulo `z`
    obtain ⟨c, hc, cz⟩ : ∃ c ∈ F, c ∉ AddSubgroup.zmultiples z := by
      by_contra no
      push Not at no
      have h1 : AddSubgroup.zmultiples y ≤ AddSubgroup.zmultiples z := by
        rw [← gen, AddSubgroup.closure_le]
        exact fun x hx => no x hx
      refine one ?_
      have h2 := AddSubgroup.relIndex_mul_index h1
      rw [two] at h2
      rcases (Nat.dvd_prime Nat.prime_two).1 (Dvd.intro_left _ h2) with h3 | h3
      · exact h3
      · omega
    have ne : ∀ {u u' : AddSubgroup.zmultiples y},
        (u' : A) = u + c ∨ (u' : A) = u - c → u ≠ u' := by
      rintro u _ h rfl
      have : c = 0 := by
        rcases h with h | h
        · simpa using h
        · rwa [eq_comm, sub_eq_self] at h
      exact zeroF (this ▸ hc)
    refine ⟨c, cz, fun u => ⟨?_, ?_⟩⟩
    · obtain ⟨r, hr⟩ := (adjD (u := u) (u' := ⟨u + c, add_mem u.2 (inE c hc)⟩)).2
        ⟨ne (Or.inl rfl), Or.inr (by simpa using hc)⟩
      exact ⟨r, _, hr, rfl⟩
    · obtain ⟨r, hr⟩ := (adjD (u := u) (u' := ⟨u - c, sub_mem u.2 (inE c hc)⟩)).2
        ⟨ne (Or.inr rfl), Or.inl (by simpa using hc)⟩
      exact ⟨r, _, hr, rfl⟩
  · have y0 : y ≠ 0 := fun h => zero (h ▸ hy)
    have z0 : z ≠ 0 := fun h => zero (h ▸ hz)
    have memS : ∀ x, x ∈ S ↔ x = y ∨ x = -y ∨ x = z ∨ x = -z ∨ x ∈ F := fun x => by
      rw [memF]
      constructor
      · tauto
      · rintro (rfl | rfl | rfl | rfl | h)
        exacts [hy, neg _ hy, hz, neg _ hz, h.1]
    have cov : ∀ a, a ∈ AddSubgroup.zmultiples y ∨ a - z ∈ AddSubgroup.zmultiples y := fun a => by
      by_cases h : a ∈ AddSubgroup.zmultiples y
      · exact Or.inl h
      · refine Or.inr ?_
        rw [sub_eq_add_neg, AddSubgroup.add_mem_iff_of_index_two two, neg_mem_iff]
        tauto
    have dbl : (∃ r, (TwoTourStep.double z (D r)).Adj v w) ↔ v - w ∈ F ∨ w - v ∈ F := by
      constructor
      · rintro ⟨r, u, u', h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact (adjD.1 ⟨r, h⟩).2
        · simpa using (adjD.1 ⟨r, h⟩).2
      · intro h
        have hE : w - v ∈ AddSubgroup.zmultiples y := by
          rcases h with h | h
          · rw [← neg_sub]; exact neg_mem (inE _ h)
          · exact inE _ h
        have ne : v ≠ w := fun h' => by
          rw [h', sub_self, or_self] at h
          exact zeroF h
        rcases cov v with hv | hv
        · have hw : w ∈ AddSubgroup.zmultiples y := by simpa using add_mem hE hv
          obtain ⟨r, hr⟩ := (adjD (u := ⟨v, hv⟩) (u' := ⟨w, hw⟩)).2
            ⟨fun h' => ne (congrArg Subtype.val h'), h⟩
          exact ⟨r, _, _, hr, Or.inl ⟨rfl, rfl⟩⟩
        · have hw : w - z ∈ AddSubgroup.zmultiples y := by
            rw [show w - z = w - v + (v - z) by abel]; exact add_mem hE hv
          obtain ⟨r, hr⟩ := (adjD (u := ⟨v - z, hv⟩) (u' := ⟨w - z, hw⟩)).2
            ⟨fun h' => ne (sub_left_injective (congrArg Subtype.val h')), by simpa using h⟩
          exact ⟨r, _, _, hr, Or.inr ⟨(sub_add_cancel _ _).symm, (sub_add_cancel _ _).symm⟩⟩
    rw [dbl, LiftedTours.step_adj y0, LiftedTours.step_adj z0, ColourSwitch.circulantGraph_adj'
      (by simpa using zero), Finset.mem_coe, Finset.mem_coe, memS, memS]
    have e1 : ∀ x : A, w - v = x ↔ w = v + x := fun x => by rw [sub_eq_iff_eq_add']
    have e2 : ∀ x : A, w - v = -x ↔ w = v - x := fun x => by rw [e1, sub_eq_add_neg]
    have e3 : ∀ x : A, v - w = x ↔ w = v - x := fun x => by
      rw [← e2, ← neg_sub w v, neg_eq_iff_eq_neg]
    have e4 : ∀ x : A, v - w = -x ↔ w = v + x := fun x => by rw [e3, sub_neg_eq_add]
    rw [e1 y, e2 y, e1 z, e2 z, e3 y, e4 y, e3 z, e4 z]
    generalize (w = v + y) = P₁, (w = v - y) = P₂, (w = v + z) = P₃, (w = v - z) = P₄,
      (v - w ∈ F) = P₅, (w - v ∈ F) = P₆
    clear * -
    tauto

end EightSteps
