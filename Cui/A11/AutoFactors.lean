module

public import Cui.A11.Tree

/-!
# Factorization at every visited node

The root column y supplies the common row factor. When a new column
first enters a piece, the phase rule gives its multiplier on each
child separately. Existing multipliers restrict unchanged.
-/

@[expose] public section

namespace A11.Tree
open Finset

variable {X Y 𝕜 : Type*} [Field 𝕜] [Fintype Y] {K : Matrix X Y 𝕜} {y : Y}
    {U A : Finset X} {V B : Finset Y}

private theorem Node.proportional (t : Node K y U V) (h : t.visits A B)
    (start : ∀ z ∈ V, ∃ c : 𝕜, ∀ x ∈ U, K x z = K x y * c) :
    ∀ z ∈ B, ∃ c : 𝕜, ∀ x ∈ A, K x z = K x y * c := by
  induction t with
  | leaf x =>
    rw [visits] at h
    rcases h with ⟨rfl, rfl⟩
    exact start
  | split U V W n hn d hs hp ch ih =>
    rw [visits] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨i, hi⟩
    · exact start
    apply ih i hi
    intro z hz
    by_cases hv : z ∈ V
    · obtain ⟨c, hc⟩ := start z hv
      exact ⟨c, fun x hx => hc x (mem_filter.mp hx).1⟩
    · obtain ⟨c, ω, _, _, hc⟩ := hp z hz hv
      refine ⟨c * ω ^ i.val, ?_⟩
      intro x hx
      obtain ⟨hu, hd⟩ := mem_filter.mp hx
      rw [hc x hu, hd]

/-- A visited rectangle factors even over an arbitrary field. This uses
neither division by matrix entries nor any orthogonality assumption. -/
theorem Node.factors [Fintype X] (t : Node K y univ {y}) (h : t.visits U V) : Factors K U V := by
  classical
  have hs : ∀ z ∈ ({y} : Finset Y), ∃ c : 𝕜, ∀ x ∈ (univ : Finset X), K x z = K x y * c := by
    intro z hz
    rw [mem_singleton.mp hz]
    exact ⟨1, fun _ _ => (mul_one _).symm⟩
  have hp (z : Y) : ∃ c : 𝕜, ∀ x ∈ U, z ∈ V → K x z = K x y * c := by
    by_cases hz : z ∈ V
    · obtain ⟨c, hc⟩ := t.proportional h hs z hz
      exact ⟨c, fun x hx _ => hc x hx⟩
    · exact ⟨0, fun _ _ h' => (hz h').elim⟩
  choose b hb using hp
  exact ⟨fun x => K x y, b, fun x hx z hz => hb z x hx hz⟩

end A11.Tree
