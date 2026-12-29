module

public import MusicConjectures.Chords.BCIChevalleyLie
public import CFSG.HardMathSupport.Solomon.Coordinator.SporOrders
public import CFSG.HardMathSupport.Timmesfeld.Proving.SporadicOuterLeTwo
public import CFSG.Shared.Sporadic.Bridge.BBound
import all TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Sporadic.Order

/-!
# The two facts on the sporadic groups, from Axiom Math's formalisation

`SporadicOrders` is a hypothesis of `bciNoteClockConjecture_of_classification`: the orders of the
26 sporadic groups, and at most twice as many automorphisms. Axiom Math's CFSG
(github.com/AxiomMath/CFSG, Apache-2.0, commit a41915e0) proves both: the orders for Tau Ceti's
groups (`sporadicOrdersTable_holds`), and at most two classes of outer automorphisms for its own
copies of them (`card_outer_carrier_dvd_two`), which are isomorphic to Tau Ceti's
(`nonempty_carrier_mulEquiv_group`). Here the two are put in our form.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open CFSG.HardMathSupport.Solomon.Coordinator CFSG.ComponentClassification.OuterAutomorphisms

/-- The number of automorphisms divides the number of outer ones times the order. -/
theorem card_mulAut_dvd (G : Type*) [Group G] :
    Nat.card (MulAut G) ∣ Nat.card (Outer G) * Nat.card G := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (inner G)]
  exact mul_dvd_mul_left _ (Subgroup.card_range_dvd (MulAut.conj : G →* MulAut G))

/-- Axiom's table of orders is Tau Ceti's. -/
theorem sporOrd_eq (s : TauCeti.SporadicName) : sporOrd s = TauCeti.sporadicOrder s := by
  cases s <;> decide +kernel

/-- **The hypothesis on the sporadic groups holds.** -/
theorem sporadicOrders : SporadicOrders := fun s => by
  have hs : Nat.card s.Group = TauCeti.sporadicOrder s :=
    (sporadicOrdersTable_holds s).trans (sporOrd_eq s)
  refine ⟨hs, ?_⟩
  obtain ⟨e⟩ := CFSG.RankThree.PartOne.TCB.nonempty_carrier_mulEquiv_group s
  have h := CFSG.AGLEmbedding.card_outer_carrier_dvd_two CFSG.Milestones.fam_m_simplicity s
  have h1 := (card_mulAut_dvd (CFSG.Blueprint.NativeSporadic.Carrier s)).trans
    (mul_dvd_mul_right h _)
  rw [Nat.card_congr (MulAut.congr e).toEquiv, Nat.card_congr e.toEquiv, hs] at h1
  exact h1

/-- **The conjecture from the classification and Maróti's bound.** -/
theorem bciNoteClockConjecture_of_classification' (hC : TauCeti.ClassificationStatement.{0})
    (hB : TwoTransitiveOrderBound) : BCINoteClockConjecture :=
  bciNoteClockConjecture_of_classification hC sporadicOrders hB

end OrbitCover.Squarefree
