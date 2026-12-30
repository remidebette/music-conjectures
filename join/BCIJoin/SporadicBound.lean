module

public import BCIJoin.Sporadic
import CFSG.Sporadic.Bridge.Converse
import CFSG.Milestones.FAM_M_finiteness
import Maroti.Sporadic.J2
import Maroti.Sporadic.HS
import Maroti.Sporadic.McL
import Maroti.Sporadic.He
import Maroti.Sporadic.Ru
import Maroti.Sporadic.Th
import Maroti.Sporadic.Co1
import Maroti.Sporadic.J4
import Maroti.Sporadic.Fi24
import Maroti.Sporadic.J1BM

/-!
# The bound on the orders of 2-transitive groups, for eleven sporadic groups

`SporadicOrderBound` is the last hypothesis of `bciNoteClockConjecture_of_classification` besides
the classification. It is a part of A. Maróti, *On the orders of primitive groups*, J. Algebra 258
(2002), 631–640, Theorem 1.1 (Section 2, Step 2, p. 634), which M. JafariRaviz proved in Lean
(github.com/mahdi-jfri/MarotiOrdersOfPrimitiveGroups, Apache-2.0). Only his files on these eleven
groups are used, and they do not need the classification.
-/

public section

namespace OrbitCover.Squarefree

/-- A sporadic group is simple. -/
theorem isSimpleGroup_sporadic (s : TauCeti.SporadicName) : IsSimpleGroup s.Group :=
  (CFSG.Sporadic.Bridge.tauCeti_finite_simple CFSG.Milestones.fam_m_finiteness
    CFSG.Milestones.fam_m_simplicity s).2

/-- **The bound of A. Maróti for the eleven groups holds.** -/
theorem sporadicOrderBound : SporadicOrderBound := by
  intro X _ _ G S h2 hS hcent s hs ⟨e⟩
  have : MulAction.IsPreprimitive G X := MulAction.isPreprimitive_of_is_two_pretransitive h2
  have := isSimpleGroup_sporadic s
  have hsimple : IsSimpleGroup S := e.isSimpleGroup
  have hA : Maroti.IsAlmostSimpleWith G s.Group := by
    let f : S ≃* S.map G.subtype := S.equivMapOfInjective G.subtype G.subtype_injective
    refine ⟨S.map G.subtype, Subgroup.map_subtype_le S, ?_, f.symm.isSimpleGroup, ?_, ?_,
      ⟨f.symm.trans e⟩⟩
    · rintro g hg _ ⟨t, ht, rfl⟩
      exact ⟨⟨g, hg⟩ * t * ⟨g, hg⟩⁻¹, hS.conj_mem t ht ⟨g, hg⟩, rfl⟩
    · by_contra! hcomm
      obtain ⟨a, ha⟩ := exists_ne (1 : S)
      refine ha (Subtype.ext (Subgroup.mem_bot.1 (hcent ▸ Subgroup.mem_centralizer_iff.2 ?_)))
      intro b hb
      have := congrArg (fun x => ((f.symm x : S) : G)) (hcomm (f ⟨b, hb⟩) (f a))
      simpa using this
    · intro g hg hcomm
      have : (⟨g, hg⟩ : G) ∈ Subgroup.centralizer (S : Set G) :=
        Subgroup.mem_centralizer_iff.2 fun t ht =>
          Subtype.ext (hcomm t ⟨t, ht, rfl⟩).symm
      rw [hcent, Subgroup.mem_bot] at this
      exact congrArg Subtype.val this
  obtain ⟨c⟩ := CFSG.RankThree.PartOne.TCB.nonempty_carrier_mulEquiv_group s
  have he : Nonempty (s.Group ≃* CFSG.Blueprint.NativeSporadic.Carrier s) := ⟨c.symm⟩
  refine .inr (.inr (?_ : Nat.card G ≤ Maroti.bound (Nat.card X)))
  simp only [boundedSporadic, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Maroti.sporadicCase_J2 G _ hA he
  · exact Maroti.sporadicCase_HS G _ hA he
  · exact Maroti.sporadicCase_McL G _ hA he
  · exact Maroti.sporadicCase_He G _ hA he
  · exact Maroti.sporadicCase_Ru G _ hA he
  · exact Maroti.sporadicCase_Th G _ hA he
  · exact Maroti.sporadicCase_Co1 G _ hA he
  · exact Maroti.sporadicCase_J4 G _ hA he
  · exact Maroti.sporadicCase_Fi24Prime G _ hA he
  · exact Maroti.sporadicCase_B G _ hA he
  · exact Maroti.sporadicCase_M G _ hA he

/-- **The conjecture from the classification of finite simple groups alone.** -/
theorem bciNoteClockConjecture_of_classificationStatement
    (hC : TauCeti.ClassificationStatement.{0}) : BCINoteClockConjecture :=
  bciNoteClockConjecture_of_classification hC sporadicOrders sporadicOrderBound

end OrbitCover.Squarefree
