module

public import KnownResultsPaperLib.Algebra.SchurRing.CyclicPrime

/-!
# Dense Schur rings over a cyclic group: the basic sets are orbits

A Schur ring is *dense* when every subgroup is a union of basic sets. **Over a finite cyclic group,
each basic set of a dense Schur ring is one orbit of the group of automorphisms that keep it**
(`Algebra.SchurRing.mem_basicSet_iff_of_isDense`). This group may change from one basic set to
another, so the ring need not be an orbit ring.

**Sources.** K. H. Leung and S. H. Man, "On Schur rings over cyclic groups, II", J. Algebra 183
(1996) 273–285, Proposition 2.2, p. 275. The Lean rests on PaperLib's Schur rings
(`PaperLib/Algebra/SchurRing/`, release v4.36.0; PaperLib is AI-written and agent-reviewed).
-/

@[expose] public section

namespace Algebra.SchurRing

variable {F G : Type*} [Field F] [CommGroup G]

/-- A Schur ring is dense when every subgroup is a union of basic sets. -/
def IsDense (A : SchurRing F G) : Prop := ∀ H : Subgroup G, A.IsASubgroup H

/-- The elements of a basic set of a dense Schur ring generate the same subgroup. -/
theorem zpowers_eq_of_mem_basicSet (A : SchurRing F G) (hA : A.IsDense) {g h : G}
    (hh : h ∈ A.basicSet g) : Subgroup.zpowers h = Subgroup.zpowers g := by
  refine le_antisymm ?_ ?_
  · exact Subgroup.zpowers_le.mpr (hA (Subgroup.zpowers g) g (Subgroup.mem_zpowers g) hh)
  · exact Subgroup.zpowers_le.mpr
      (hA (Subgroup.zpowers h) h (Subgroup.mem_zpowers h) (A.mem_basicSet_comm.mp hh))

theorem orderOf_eq_of_mem_basicSet (A : SchurRing F G) (hA : A.IsDense) {g h : G}
    (hh : h ∈ A.basicSet g) : orderOf h = orderOf g := by
  rw [← Nat.card_zpowers, ← Nat.card_zpowers, A.zpowers_eq_of_mem_basicSet hA hh]

/-- The automorphisms that keep the basic set of `g`. -/
def basicSetStabilizer (A : SchurRing F G) (g : G) : Subgroup (MulAut G) where
  carrier := {σ | ∀ y, σ y ∈ A.basicSet g ↔ y ∈ A.basicSet g}
  one_mem' _ := Iff.rfl
  mul_mem' hσ hτ y := (hσ _).trans (hτ y)
  inv_mem' {σ} hσ y := by rw [← hσ, MulAut.apply_inv_self]

/-- **Each basic set of a dense Schur ring over a finite cyclic group is the orbit of any of its
elements by the automorphisms that keep it.** -/
theorem mem_basicSet_iff_of_isDense [CharZero F] [Finite G] [IsCyclic G] (A : SchurRing F G)
    (hA : A.IsDense) {g h x : G} (hh : h ∈ A.basicSet g) :
    x ∈ A.basicSet g ↔ ∃ σ ∈ A.basicSetStabilizer g, σ h = x := by
  constructor
  · intro hx
    have e : A.basicSet h = A.basicSet g := A.basicSet_eq_of_mem (A.basicSet_mem g) hh
    obtain ⟨σ, hσ, hk⟩ := A.exists_mulAut_of_mem_basicSet (g := h) (e ▸ hx)
      ((A.orderOf_eq_of_mem_basicSet hA hh).trans (A.orderOf_eq_of_mem_basicSet hA hx).symm)
    exact ⟨σ, fun y => by rw [← e]; exact hk y, hσ⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact (hσ h).mpr hh

end Algebra.SchurRing
