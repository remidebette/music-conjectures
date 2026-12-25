module

public import KnownResults.RingTheory.Regular.LinkageTwo

/-!
# H₂: the step for `𝔹` as a statement about a regular pair

Proposition 1 of `notes/problems/sandpile-h2-pairs.md` (and torus §3 of
`notes/problems/sandpile-h2-torus.md`) has three ingredients: the ideals `I_L′ = (x₁′, x₂′)` and
`J = (x₁′, Φ x₂′)` of a step, with `Φ = 3 + 3x₂ + x₂²`; their regularity; and Lemma 2, which
puts `Φ` in `3ε + J` with `ε` a unit. Given those, the linkage of complete intersections
(`RingTheory.Sequence.IsWeaklyRegular.colon_span_pair_insert_det`, Simon–Strooker, Prop. 1.2
p. 4) gives `(J : 3) = I_L′`. This file is that last deduction, in any commutative ring:

* `Sandpile.colon_three_eq_of_isWeaklyRegular`: if `x₁, Φ x₂` is a regular pair and
  `Φ = 3ε + j₁ x₁ + j₂ Φ x₂` with `ε` a unit, then `(x₁, Φ x₂) : 3 = (x₁, x₂)`.

What remains of Proposition 1 is about the ring `𝔹 = ℤ₃⟦u, v⟧/(uv − 6)`: the regularity of the
pair and Lemma 2 (`notes/problems/sandpile-h2-lean.md`, rows D and E1). Ours (an elementary
consequence of the linkage).
-/

@[expose] public section

namespace Sandpile

open RingTheory.Sequence

/-- **The step for `𝔹`, given its inputs**: if `x₁, Φ x₂` is a regular pair and
`Φ ≡ 3ε (mod (x₁, Φ x₂))` with `ε` a unit, then the elements whose triple lies in `(x₁, Φ x₂)`
are those of `(x₁, x₂)`. -/
theorem colon_three_eq_of_isWeaklyRegular {R : Type*} [CommRing R] {x₁ x₂ Φ ε j₁ j₂ : R}
    (h : IsWeaklyRegular R [x₁, Φ * x₂]) (hε : IsUnit ε)
    (hΦ : Φ = 3 * ε + j₁ * x₁ + j₂ * (Φ * x₂)) :
    (Ideal.span {x₁, Φ * x₂}).colon ({3} : Set R) = Ideal.span {x₁, x₂} := by
  rw [← h.colon_span_pair_insert_det (x₁ := x₁) (x₂ := x₂) (a := 1) (b := 0)
    (c := 0) (d := Φ) (by ring) (by ring),
    Ideal.colon_span]
  set J := Ideal.span {x₁, Φ * x₂}
  have hx₁ : x₁ ∈ J := Ideal.subset_span (by simp)
  have hx₂ : Φ * x₂ ∈ J := Ideal.subset_span (by simp)
  have hj : j₁ * x₁ + j₂ * (Φ * x₂) ∈ J :=
    J.add_mem (J.mul_mem_left _ hx₁) (J.mul_mem_left _ hx₂)
  ext r
  simp only [Submodule.mem_colon, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, smul_eq_mul, one_mul, mul_zero, sub_zero]
  constructor
  · intro h3
    refine ⟨J.mul_mem_left _ hx₁, J.mul_mem_left _ hx₂, ?_⟩
    rw [hΦ, show r * (3 * ε + j₁ * x₁ + j₂ * (Φ * x₂)) =
      ε * (r * 3) + r * (j₁ * x₁ + j₂ * (Φ * x₂)) by ring]
    exact J.add_mem (J.mul_mem_left _ h3) (J.mul_mem_left _ hj)
  · rintro ⟨-, -, hrΦ⟩
    obtain ⟨e, rfl⟩ := hε
    have : (e⁻¹ : Rˣ) * (r * Φ - r * (j₁ * x₁ + j₂ * (Φ * x₂))) ∈ J :=
      J.mul_mem_left _ (J.sub_mem hrΦ (J.mul_mem_left _ hj))
    convert this using 1
    have ue : ((e⁻¹ : Rˣ) : R) * e = 1 := Units.inv_mul e
    linear_combination (-((e⁻¹ : Rˣ) : R) * r) * hΦ - 3 * r * ue

end Sandpile
