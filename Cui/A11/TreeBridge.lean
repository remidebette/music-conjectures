module

public import Cui.A11.Tree
public import Cui.A11.Rectangle

/-!
# Transfer from the character field to the coefficient ring

The inverse is supplied over A. Only the phase tests, factorizations and
trees are checked in the characteristic-zero field. The conclusions use
neither division nor conjugation in A.
-/

@[expose] public section

namespace A11.Tree

open Finset Matrix A11.Lift

variable {X Y A 𝕜 : Type*} [Fintype Y] [Field 𝕜]

/-- Both pieces of an actual visit are nonempty. For columns we use the
initial membership of y and monotonicity, not any cardinality formula. -/
theorem Node.visit_nonempty {K : Matrix X Y 𝕜} {y : Y} {U U' : Finset X} {V V' : Finset Y}
    (t : Node K y U V) (h : t.visits U' V') (hy : y ∈ V) : U'.Nonempty ∧ y ∈ V' := by
  have hn {P : Finset X} {Q : Finset Y} (s : Node K y P Q) : P.Nonempty := by
    induction s with
    | leaf x => exact ⟨x, mem_singleton_self x⟩
    | split _ _ _ n hn _ _ _ _ ih =>
      obtain ⟨x, hx⟩ := ih ⟨0, Nat.pos_of_ne_zero hn⟩
      exact ⟨x, (mem_filter.mp hx).1⟩
  induction t with
  | leaf x =>
    rw [visits] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨⟨x, mem_singleton_self x⟩, hy⟩
  | split U V W n hd d hs hp ch ih =>
    rw [visits] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨i, hi⟩
    · exact ⟨hn (.split _ _ _ _ hd d hs hp ch), hy⟩
    · exact ih i hi (hs hy)

variable [CommRing A]

private theorem map_bit {ι : Type*} [DecidableEq ι] (φ : A →+* 𝕜) (U : Finset ι) :
    (diagonal (bit A U)).map φ = cut 𝕜 U := by
  ext i j
  by_cases h : i = j
  · subst j
    by_cases hi : i ∈ U <;> simp [bit, cut, hi]
  · simp [cut, diagonal_apply_ne _ h]

variable [Fintype X] [DecidableEq X] [DecidableEq Y] [CharZero 𝕜]

/-- At every visited node transfer commutation and trace one by injectivity.
The leaf identity d·(Lᵧₓ Kₓᵧ) = 1 is in A, usable in arbitrary quotients. -/
theorem descend (φ : A →+* 𝕜) (hφ : Function.Injective φ)
    (K : Matrix X Y A) (L : Matrix Y X A) (hl : L * K = 1) (hr : K * L = 1)
    (hK : ∀ x y, K x y ≠ 0) (trees : ∀ y, Node (K.map φ) y univ {y})
    (hc : ∀ y U V, (trees y).visits U V →
      Factors (K.map φ) U V ∧ Through (K.map φ) U V ∧ Through (K.map φ)ᵀ V U) :
    (∀ x y, ((trees y).denom x : A) * (L y x * K x y) = 1) ∧
      ∀ y U V, (trees y).visits U V →
        Commute (diagonal (bit A U)) (transport K L (bit A V)) ∧
        trace (diagonal (bit A U) * transport K L (bit A V)) = 1 := by
  have hkr : K.map φ * L.map φ = 1 := by
    rw [← Matrix.map_mul, hr, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hrk : L.map φ * K.map φ = 1 := by
    rw [← Matrix.map_mul, hl, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hk : ∀ x y, K.map φ x y ≠ 0 := fun x y hz ↦
    hK x y (hφ (hz.trans (map_zero φ).symm))
  constructor
  · intro x y
    apply hφ
    rw [map_mul, map_natCast, map_mul, map_one]
    change ((trees y).denom x : 𝕜) * (L.map φ y x * K.map φ x y) = 1
    rw [← (trees y).weight_eq (fun i ↦ hk i y) hkr x, Node.weight]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr ((trees y).denom_ne x))
  · intro y U V hv
    obtain ⟨hu, hy⟩ := (trees y).visit_nonempty hv (mem_singleton_self _)
    obtain ⟨hf, ht, ht'⟩ := hc y U V hv
    obtain ⟨he, htr⟩ := commute_trace hk hkr hrk hu ⟨y, hy⟩ hf ht ht'
    constructor
    · rw [commute_iff_eq]
      apply Matrix.map_injective hφ
      simpa only [transport, Matrix.map_mul, map_bit] using he
    · apply hφ
      simpa only [transport, AddMonoidHom.map_trace, Matrix.map_mul, map_bit, map_one] using htr

end A11.Tree
