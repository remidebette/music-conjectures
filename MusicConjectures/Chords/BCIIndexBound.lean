module

public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# A lower bound for the number of points, by characters

Let a finite commutative group `E` act on `n` points. A character `χ` of `E` *occurs* if it is
trivial on the stabiliser of some point.

* `MulAction.card_characters_le`: at most `n` characters occur.
* `MulAction.card_le_of_forall_exists_conj`: so `n` is at least the order of `E`, if `E` moves a
  point and the permutations of the points that normalise `E` permute transitively the characters
  of `E` other than the trivial one.

This is the count of the constituents of a permutation character. For the unipotent radical `E` of
the stabiliser of a point in `PSL(d, q)`, of order `q ^ (d - 1)`, it bounds below the number of
points of an action of `PSL(d, q)`, with no list of subgroups.
-/

@[expose] public section

namespace MulAction

variable {E X M : Type*} [CommGroup E] [Finite E] [MulAction E X] [Finite X] [CommMonoid M]
  [HasEnoughRootsOfUnity M (Monoid.exponent E)]

/-- A finite commutative group that acts on `n` points has at most `n` characters that are trivial
on the stabiliser of some point. -/
theorem card_characters_le :
    Nat.card {χ : E →* Mˣ // ∃ x : X, stabilizer E x ≤ χ.ker} ≤ Nat.card X := by
  classical
  let Q := fun ω : orbitRel.Quotient E X => E ⧸ stabilizer E ω.out
  have hQ : ∀ ω, HasEnoughRootsOfUnity M (Monoid.exponent (Q ω)) := fun ω =>
    HasEnoughRootsOfUnity.of_dvd M (Group.exponent_quotient_dvd _)
  have h1 : ∀ ω, Nonempty ((Q ω →* Mˣ) ≃ Q ω) := fun ω =>
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Q ω) M).map MulEquiv.toEquiv
  let e : (Σ ω, Q ω →* Mˣ) ≃ X := (Equiv.sigmaCongrRight fun ω => (h1 ω).some).trans
    (selfEquivSigmaOrbitsQuotientStabilizer E X).symm
  rw [← Nat.card_congr e]
  have : Finite (Σ ω, Q ω →* Mˣ) := Finite.of_equiv _ e.symm
  let F : (Σ ω, Q ω →* Mˣ) → {χ : E →* Mˣ // ∃ x : X, stabilizer E x ≤ χ.ker} := fun p =>
    ⟨p.2.comp (QuotientGroup.mk' _), p.1.out, fun g hg => by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff g).2 hg, map_one]⟩
  refine Nat.card_le_card_of_surjective F ?_
  rintro ⟨χ, x, hx⟩
  let ω : orbitRel.Quotient E X := Quotient.mk _ x
  have hs : stabilizer E ω.out ≤ χ.ker := fun g hg => hx (by
    obtain ⟨k, hk⟩ : x ∈ orbit E ω.out :=
      (orbitRel E X).symm (Quotient.mk_out (s := orbitRel E X) x)
    change k • ω.out = x at hk
    rw [mem_stabilizer_iff] at hg ⊢
    rw [← hk, smul_smul, mul_comm, mul_smul, hg])
  exact ⟨⟨ω, QuotientGroup.lift _ χ hs⟩, Subtype.ext (MonoidHom.ext fun g => rfl)⟩

/-- Let a finite commutative group `E` act on `n` points and move one of them. If the permutations
of the points that normalise `E` permute transitively the characters of `E` other than the trivial
one, then `n` is at least the order of `E`. -/
theorem card_le_of_forall_exists_conj (M : Type*) [CommMonoid M]
    [HasEnoughRootsOfUnity M (Monoid.exponent E)] {e : E} {x : X} (he : e • x ≠ x)
    (h : ∀ χ ψ : E →* Mˣ, χ ≠ 1 → ψ ≠ 1 → ∃ (g : Equiv.Perm X) (α : E ≃* E),
      (∀ a y, g (a • y) = α a • g y) ∧ χ = ψ.comp α.toMonoidHom) :
    Nat.card E ≤ Nat.card X := by
  -- a character trivial on the stabiliser of `x`, and not on `e`
  obtain ⟨χ, hχe, hχ⟩ : ∃ χ : E →* Mˣ, χ e ≠ 1 ∧ stabilizer E x ≤ χ.ker := by
    have h1 := (CommGroup.forall_monoidHom_apply_eq_one_iff M (stabilizer E x) e).not.2 he
    push Not at h1
    obtain ⟨χ, h2, h3⟩ := h1
    exact ⟨χ, h3, h2⟩
  have hall : ∀ ψ : E →* Mˣ, ∃ y : X, stabilizer E y ≤ ψ.ker := fun ψ => by
    by_cases hψ : ψ = 1
    · exact ⟨x, fun a _ => by rw [hψ]; rfl⟩
    obtain ⟨g, α, hg, hα⟩ := h χ ψ (fun h1 => hχe (by rw [h1]; rfl)) hψ
    refine ⟨g x, fun a ha => ?_⟩
    obtain ⟨b, rfl⟩ := α.surjective a
    have h2 : b • x = x := g.injective ((hg b x).trans ha)
    have h3 : χ b = 1 := hχ h2
    rwa [hα] at h3
  rw [← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity E M]
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv hall)).symm.le.trans card_characters_le

end MulAction
