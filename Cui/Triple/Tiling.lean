module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Data.Set.Function

/-! Additive tilings by unique ordered representations. -/

@[expose] public section

namespace TriplePriority

variable {G H : Type*} [AddGroup G] [AddGroup H]

/-- Every element has exactly one ordered representation as a sum. -/
def Tiles (A T : Set G) : Prop :=
  ∀ x : G, ∃! ab : G × G, ab.1 ∈ A ∧ ab.2 ∈ T ∧ ab.1 + ab.2 = x

/-- Pull a fixed complement back along an additive homomorphism.
Only injectivity on A is required, even if the map is not surjective. -/
theorem lift_tiles (π : G →+ H) (A : Set G) (T : Set H)
    (hi : Set.InjOn π A) (ht : Tiles (π '' A) T) :
    Tiles A (π ⁻¹' T) := by
  intro x
  obtain ⟨⟨y, z⟩, h, unique⟩ := ht (π x)
  change y ∈ π '' A ∧ z ∈ T ∧ y + z = π x at h
  obtain ⟨⟨a, ha, rfl⟩, hz, hyz⟩ := h
  let b := -a + x
  have hab : a + b = x := add_neg_cancel_left a x
  have hb : π b = z := by
    apply add_left_cancel (a := π a)
    rw [← map_add, hab, hyz]
  refine ⟨(a, b), ⟨ha, show π b ∈ T from hb.symm ▸ hz, hab⟩, ?_⟩
  rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
  change u + v = x at huv
  have he : (π u, π v) = (π a, z) := by
    apply unique
    exact ⟨⟨u, hu, rfl⟩, hv, (map_add π u v).symm.trans (congrArg π huv)⟩
  have hua : u = a := hi hu ha (congrArg Prod.fst he)
  subst u
  exact Prod.ext rfl (add_left_cancel (huv.trans hab.symm))

/-- The family can be all partners of a single spectrum. Both π and the
projected witness T must be independent of the member A. -/
theorem lift_common (π : G →+ H) (family : Set (Set G))
    (hi : ∀ A ∈ family, Set.InjOn π A)
    (ht : ∃ T : Set H, ∀ A ∈ family, Tiles (π '' A) T) :
    ∃ S : Set G, ∀ A ∈ family, Tiles A S := by
  obtain ⟨T, hT⟩ := ht
  exact ⟨π ⁻¹' T, fun A hA ↦ lift_tiles π A T (hi A hA) (hT A hA)⟩

end TriplePriority
